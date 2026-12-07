import posix


def _propagate(n, full, clues, bounds_all, shifts_all, rf, re, cf, ce, rd, cd, M, idx_bits):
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

        for i, bit in idx_bits:
            if not (dirty & bit):
                continue
            f, e = mf[i], me[i]
            if (f | e) == full:
                continue

            li = base + i
            clue, bounds, shifts = clues[li], bounds_all[li], shifts_all[li]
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
                if e:
                    se = e if Lj == 1 else e2
                    shs = shifts[j]
                    if shs:
                        for sh in shs:
                            se |= se >> sh
                    v = bounds[j] & ~(se | f1 | (f >> Lj)) & reach
                else:
                    v = bounds[j] & ~(f1 | (f >> Lj)) & reach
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
            shs = shifts[k - 1]
            if shs:
                for sh in shs:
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
                        if lf:
                            am = M[bl(lf)]
                            gb |= M[u + 1] ^ am
                            s &= am
                        else:
                            gb |= M[u + 1]
                            break
                Lj = clue[j]
                v = fwd[j] & (gb >> Lj)
                if not v:
                    return False
                bounds[j] = v
                any_e |= gap[j] & gb
                af = v if Lj == 1 else (v | (v << 1))
                shs = shifts[j]
                if shs:
                    for sh in shs:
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


def solve(n, clues):
    M = tuple((1 << i) - 1 for i in range(n + 2))
    full = M[n]
    rf, re, cf, ce = [0] * n, [0] * n, [0] * n, [0] * n
    n2 = n + n
    bounds_all, shifts_all = [None] * n2, [None] * n2
    sh_tbl = [()] * (n + 1)
    for L in range(3, n + 1):
        sh, cov = [], 2
        while cov < L:
            step = cov if cov <= L - cov else L - cov
            sh.append(step)
            cov += step
        sh_tbl[L] = tuple(sh)

    rd = cd = 0
    for li, clue in enumerate(clues):
        is_r = li < n
        idx = li if is_r else li - n
        bit = 1 << idx
        if not clue:
            (re if is_r else ce)[idx] = full
            oth = ce if is_r else re
            for j in range(n):
                oth[j] |= bit
            if is_r:
                cd = full
            else:
                rd = full
            continue
        pos = 0
        ms = []
        for L in clue:
            ms.append(pos)
            pos += L + 1
        slack = n - (pos - 1)
        span = M[slack + 1]
        bounds_all[li] = [span << s for s in ms]
        shifts_all[li] = [sh_tbl[L] for L in clue]
        if slack < max(clue):
            if is_r:
                rd |= bit
            else:
                cd |= bit

    if rd or cd:
        idx_bits = tuple((i, 1 << i) for i in range(n))
        _propagate(n, full, clues, bounds_all, shifts_all, rf, re, cf, ce, rd, cd, M, idx_bits)
    return rf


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
    tr = bytes.maketrans(b'01', b'.#')
    out = b'\n'.join(f'{x:0{n}b}'.encode()[::-1].translate(tr) for x in solve(n, clues)) + b'\n'
    fd = posix.open('/output/' + name[:-3] + '.out', posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC, 0o666)
    posix.write(fd, out)
    posix.close(fd)


if __name__ == '__main__':
    main()
