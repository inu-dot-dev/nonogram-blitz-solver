import posix


def _propagate(n, full, clues, bounds_all, sh_tbl, rf, re, cf, ce, rd, cd, M):
  fwd = [0] * 14
  gap = [0] * 14
  bl = int.bit_length
  dp = [rd, cd]
  side = 0

  while dp[0] or dp[1]:
    dirty = dp[side]
    if not dirty:
      side ^= 1
      continue
    dp[side] = 0
    mf, me, of, oe, base = (rf, re, cf, ce, 0) if side == 0 else (cf, ce, rf, re, n)
    nd = 0

    while dirty:
      bit = dirty & -dirty
      i = bl(bit) - 1
      dirty ^= bit
      f, e = mf[i], me[i]
      if (f | e) == full:
        continue

      li = base + i
      clue = clues[li]
      bounds = bounds_all[li]
      k = len(clue)
      g = full ^ f
      f1 = f << 1
      e2 = e | (e >> 1) if e else 0

      v = prev_L = 0
      for j in range(k):
        if j:
          p = v << prev_L
          gf = (((p + g) ^ g) | p) & g
          gap[j - 1] = gf
          reach = gf << 1
        else:
          reach = (((g & 1) + g) ^ g) | 1
        Lj = clue[j]
        se = 0
        if e:
          se = e if Lj == 1 else e2
          if Lj > 2:
            for sh in sh_tbl[Lj]:
              se |= se >> sh
        v = bounds[j] & ~(se | f1 | (f >> Lj)) & reach
        if not v:
          return False
        fwd[j] = v
        prev_L = Lj

      if f:
        ml = bl(f) - prev_L
        if ml > 0:
          v = (v >> ml) << ml
          if not v:
            return False
      bounds[k - 1] = v
      any_f = v if prev_L == 1 else (v | (v << 1))
      if prev_L > 2:
        for sh in sh_tbl[prev_L]:
          any_f |= any_f << sh
      any_e = full ^ (((v & -v) << prev_L) - 1)

      for j in range(k - 2, -1, -1):
        u = bl(v) - 2
        lf = f & M[u]
        if not lf:
          gb = M[u + 1]
        else:
          am = M[bl(lf)]
          gb = M[u + 1] ^ am
          s = (v >> 1) & am
          while s:
            u = bl(s) - 1
            lf = f & M[u]
            am = M[bl(lf)] if lf else 0
            gb |= M[u + 1] ^ am
            s &= am
        Lj = clue[j]
        v = fwd[j] & (gb >> Lj)
        if not v:
          return False
        bounds[j] = v
        any_e |= gap[j] & gb
        af = v if Lj == 1 else (v | (v << 1))
        if Lj > 2:
          for sh in sh_tbl[Lj]:
            af |= af << sh
        any_f |= af

      any_e |= M[bl(v) - 1]
      nf, ne = full ^ any_e, full ^ any_f
      df, de = nf ^ f, ne ^ e
      if df:
        mf[i] = nf
        nd |= df
        while df:
          ob = df & -df
          j = bl(ob) - 1
          if oe[j] & bit:
            return False
          of[j] |= bit
          df ^= ob
      if de:
        me[i] = ne
        nd |= de
        while de:
          ob = de & -de
          j = bl(ob) - 1
          if of[j] & bit:
            return False
          oe[j] |= bit
          de ^= ob

    side ^= 1
    dp[side] |= nd

  return True


def main():
  name = next(x for x in posix.listdir('/input') if x.endswith('.in'))
  fd = posix.open('/input/' + name, posix.O_RDONLY)
  raw = posix.read(fd, 65536)
  posix.close(fd)
  if raw.startswith(b'\xef\xbb\xbf'):
    raw = raw[3:]
  lines = raw.replace(b'\r\n', b'\n').replace(b'\r', b'\n').split(b'\n')
  n = int(lines[0])
  clues = [tuple(map(int, x.split())) for x in lines[1:n + n + 1]]

  M = tuple((1 << i) - 1 for i in range(n + 2))
  full = M[n]
  rf, re, cf, ce = [0] * n, [0] * n, [0] * n, [0] * n
  bounds_all = [None] * (n + n)
  sh_tbl = [()] * (n + 1)
  for L in range(3, n + 1):
    sh, cov = [], 2
    while cov < L:
      step = cov if cov <= L - cov else L - cov
      sh.append(step)
      cov += step
    sh_tbl[L] = tuple(sh)

  dp = [0, 0]
  for li, clue in enumerate(clues):
    is_r = li < n
    idx = li if is_r else li - n
    bit = 1 << idx
    if not clue:
      (re if is_r else ce)[idx] = full
      oth = ce if is_r else re
      for j in range(n):
        oth[j] |= bit
      dp[1 if is_r else 0] = full
      continue
    pos = 0
    ms = []
    for L in clue:
      ms.append(pos)
      pos += L + 1
    slack = n - (pos - 1)
    span = M[slack + 1]
    bounds_all[li] = [span << s for s in ms]
    if slack < max(clue):
      dp[0 if is_r else 1] |= bit

  if dp[0] or dp[1]:
    _propagate(n, full, clues, bounds_all, sh_tbl, rf, re, cf, ce, dp[0], dp[1], M)

  tr = bytes.maketrans(b'01', b'.#')
  out = b'\n'.join(f'{x:0{n}b}'.encode()[::-1].translate(tr) for x in rf) + b'\n'
  fd = posix.open('/output/' + name[:-3] + '.out', posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC, 0o666)
  posix.write(fd, out)
  posix.close(fd)


if __name__ == '__main__':
  main()
  posix._exit(0)
