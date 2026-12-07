from posix import listdir, open as op, read, write, close, O_WRONLY, O_CREAT, O_TRUNC


def main():
  for nm in listdir('/input'):
    if nm.endswith('.in'):
      break
  fd = op('/input/' + nm, 0)
  ls = (read(fd, 65536).lstrip(b'\xef\xbb\xbf') + b'\n\n').splitlines()
  close(fd)
  n = int(ls[0])
  n2 = n + n
  M = [(1 << i) - 1 for i in range(n + 2)]
  F = M[n]
  cl = []
  dp = {0: 0, n: 0}
  for li, x in enumerate(ls[1:n2 + 1]):
    r = [*map(int, x.split())]
    cl.append(r)
    if not r or max(r) + sum(r) + len(r) > n + 1:
      dp[(li >= n) * n] |= 1 << (li % n)
  G = [0] * n2
  E = [0] * n2
  bl = int.bit_length
  sd = 0
  while dp[0] or dp[n]:
    o = n - sd
    d = dp[sd]
    dp[sd] = 0
    while d:
      b = d & -d
      d ^= b
      li = sd + bl(b) - 1
      f = G[li]
      e = E[li]
      if (f | e) < F:
        c = cl[li]
        nf, ne = 0, F
        if c:
          g = F ^ f
          st = []
          rc = (g + 1) ^ g
          for L in c:
            se = e
            if se:
              for _ in range(L - 1):
                se |= se >> 1
            v = M[n - L + 1] & ~(se | (f << 1) | (f >> L)) & rc
            p = v << L
            gf = (((p + g) ^ g) | p) & g
            st.append((L, v, gf))
            rc = gf << 1
          st.pop()
          v &= -(1 << max(0, bl(f) - L))
          af = 0
          ae = F ^ (((v & -v) << L) - 1)
          while 1:
            s = v >> 1
            for _ in range(L - 1):
              v |= v << 1
            af |= v
            if not st:
              break
            L, fv, pg = st.pop()
            gb = 0
            while s:
              u = bl(s)
              am = M[bl(f & M[u - 1])]
              gb |= M[u] ^ am
              s &= am
            v = fv & (gb >> L)
            ae |= pg & gb
          nf = F ^ (ae | M[bl(v) - L])
          ne = F ^ af
        for A, nv in ((G, nf), (E, ne)):
          dl = nv ^ A[li]
          A[li] = nv
          dp[o] |= dl
          while dl:
            j = dl & -dl
            A[o + bl(j) - 1] |= b
            dl ^= j
    sd = o
  fd = op('/output/' + nm[:-3] + '.out', O_WRONLY | O_CREAT | O_TRUNC, 0o666)
  write(fd, bytes(10 if j == n else 46 - 11 * (x >> j & 1) for x in G[:n] for j in range(n + 1)))
  close(fd)


if __name__ == '__main__':
  from posix import _exit
  main()
  _exit(0)
