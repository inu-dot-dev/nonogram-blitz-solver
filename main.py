import posix


def _build_shifts(length):
    shifts = []
    covered = 1
    while covered < length:
        step = covered if covered <= length - covered else length - covered
        shifts.append(step)
        covered += step
    return tuple(shifts)


def _build_rev9_tables(n):
    rev9 = [0, 256, 128, 384, 64, 320, 192, 448, 32, 288, 160, 416, 96, 352, 224, 480]
    for step in (16, 8, 4, 2, 1):
        rev9 += [x | step for x in rev9]
    rshift = 27 - n
    rev_hi = [(x << 18) >> rshift for x in rev9]
    rev_mid = [(x << 9) >> rshift for x in rev9]
    rev_lo = [x >> rshift for x in rev9]
    return rev_hi, rev_mid, rev_lo


def _prep_lines(n, clues_list):
    full = (1 << n) - 1
    prepped = []
    shift_cache = {}
    for clue in clues_list:
        k = len(clue)
        if k == 0:
            prepped.append(None)
            continue
        min_s = [0] * k
        pos = 0
        for i in range(k):
            min_s[i] = pos
            pos += clue[i] + 1
        slack = n - (pos - 1)
        span = (1 << (slack + 1)) - 1
        bounds = [span << s for s in min_s]
        shifts = []
        for L in clue:
            sh = shift_cache.get(L)
            if sh is None:
                sh = _build_shifts(L)
                shift_cache[L] = sh
            shifts.append(sh)
        prepped.append((clue, bounds, shifts, slack, min_s))
    return prepped, full


def deduce_line(n, full, clue, bounds, shifts, f, e, rev_tables):
    if f & e:
        return -1, -1, None
    k = len(clue)
    g = full ^ f
    f_shl1 = f << 1
    e2 = e | (e >> 1)

    L0 = clue[0]
    if L0 == 1:
        se = e
    elif L0 == 2:
        se = e2
    elif L0 == 3:
        se = e2 | (e2 >> 1)
    elif L0 == 4:
        se = e2 | (e2 >> 2)
    else:
        se = e
        for sh in shifts[0]:
            se |= se >> sh
    v = bounds[0] & ~(se | f_shl1 | (f >> L0)) & ((((g & 1) + g) ^ g) | 1)
    if not v:
        return -1, -1, None

    if k == 1:
        if f:
            min_last = f.bit_length() - L0
            if min_last > 0:
                v = (v >> min_last) << min_last
                if not v:
                    return -1, -1, None
        any_f = v
        for sh in shifts[0]:
            any_f |= any_f << sh
        any_e = ((1 << (v.bit_length() - 1)) - 1) | (full ^ (((v & -v) << L0) - 1))
        return full ^ any_e, full ^ any_f, [v]

    fwd = [0] * k
    gap_fwd = [0] * (k - 1)
    fwd[0] = v

    for i in range(1, k):
        p = v << clue[i - 1]
        gf = (((p + g) ^ g) | p) & g
        gap_fwd[i - 1] = gf
        Li = clue[i]
        if Li == 1:
            se = e
        elif Li == 2:
            se = e2
        elif Li == 3:
            se = e2 | (e2 >> 1)
        elif Li == 4:
            se = e2 | (e2 >> 2)
        else:
            se = e
            for sh in shifts[i]:
                se |= se >> sh
        v = bounds[i] & ~(se | f_shl1 | (f >> Li)) & (gf << 1)
        if not v:
            return -1, -1, None
        fwd[i] = v

    Lk = clue[k - 1]
    if f:
        min_last = f.bit_length() - Lk
        if min_last > 0:
            v = (v >> min_last) << min_last
            if not v:
                return -1, -1, None

    new_bounds = [0] * k
    new_bounds[k - 1] = v
    any_f = v
    for sh in shifts[k - 1]:
        any_f |= any_f << sh
    any_e = full ^ (((v & -v) << Lk) - 1)

    rev_hi, rev_mid, rev_lo = rev_tables
    rev_g = rev_hi[g & 511] | rev_mid[(g >> 9) & 511] | rev_lo[g >> 18]
    for i in range(k - 2, -1, -1):
        s = v >> 1
        rs = rev_hi[s & 511] | rev_mid[(s >> 9) & 511] | rev_lo[s >> 18]
        rb = (((rs + rev_g) ^ rev_g) | rs) & rev_g
        gb = rev_hi[rb & 511] | rev_mid[(rb >> 9) & 511] | rev_lo[rb >> 18]
        v = fwd[i] & (gb >> clue[i])
        if not v:
            return -1, -1, None
        new_bounds[i] = v
        any_e |= gap_fwd[i] & gb
        af = v
        for sh in shifts[i]:
            af |= af << sh
        any_f |= af

    any_e |= (1 << (v.bit_length() - 1)) - 1
    return full ^ any_e, full ^ any_f, new_bounds


def _propagate_safe(n, full, row_meta, col_meta, row_f, row_e, col_f, col_e, row_dirty, col_dirty, rev_tables):
    deduce = deduce_line
    while row_dirty or col_dirty:
        while row_dirty:
            bit = row_dirty & -row_dirty
            r = bit.bit_length() - 1
            row_dirty ^= bit
            rf = row_f[r]
            re = row_e[r]
            if (rf | re) == full:
                continue
            clue, bounds, shifts = row_meta[r]
            nf, ne, nb = deduce(n, full, clue, bounds, shifts, rf, re, rev_tables)
            if nf < 0:
                return False
            row_meta[r] = (clue, nb, shifts)
            df = nf & ~rf
            if df:
                row_f[r] = nf
                col_dirty |= df
                while df:
                    cb = df & -df
                    c = cb.bit_length() - 1
                    df ^= cb
                    if col_e[c] & bit:
                        return False
                    col_f[c] |= bit
            de = ne & ~re
            if de:
                row_e[r] = ne
                col_dirty |= de
                while de:
                    cb = de & -de
                    c = cb.bit_length() - 1
                    de ^= cb
                    if col_f[c] & bit:
                        return False
                    col_e[c] |= bit

        while col_dirty:
            bit = col_dirty & -col_dirty
            c = bit.bit_length() - 1
            col_dirty ^= bit
            cf = col_f[c]
            ce = col_e[c]
            if (cf | ce) == full:
                continue
            clue, bounds, shifts = col_meta[c]
            nf, ne, nb = deduce(n, full, clue, bounds, shifts, cf, ce, rev_tables)
            if nf < 0:
                return False
            col_meta[c] = (clue, nb, shifts)
            df = nf & ~cf
            if df:
                col_f[c] = nf
                row_dirty |= df
                while df:
                    rb = df & -df
                    r = rb.bit_length() - 1
                    df ^= rb
                    if row_e[r] & bit:
                        return False
                    row_f[r] |= bit
            de = ne & ~ce
            if de:
                col_e[c] = ne
                row_dirty |= de
                while de:
                    rb = de & -de
                    r = rb.bit_length() - 1
                    de ^= rb
                    if row_f[r] & bit:
                        return False
                    row_e[r] |= bit
    return True


def _backtrack(n, full, row_meta, col_meta, row_f, row_e, col_f, col_e, rev_tables):
    best_r = -1
    best_u = n + 1
    for r in range(n):
        unk = full ^ (row_f[r] | row_e[r])
        if unk:
            cnt = unk.bit_count()
            if cnt < best_u:
                best_u = cnt
                best_r = r
                if cnt == 1:
                    break
    if best_r < 0:
        return row_f

    unk = full ^ (row_f[best_r] | row_e[best_r])
    cbit = unk & -unk
    c = cbit.bit_length() - 1
    rbit = 1 << best_r

    for fill in (True, False):
        rf2 = row_f[:]
        re2 = row_e[:]
        cf2 = col_f[:]
        ce2 = col_e[:]
        rm2 = row_meta[:]
        cm2 = col_meta[:]
        if fill:
            rf2[best_r] |= cbit
            cf2[c] |= rbit
        else:
            re2[best_r] |= cbit
            ce2[c] |= rbit
        if _propagate_safe(n, full, rm2, cm2, rf2, re2, cf2, ce2, rbit, cbit, rev_tables):
            res = _backtrack(n, full, rm2, cm2, rf2, re2, cf2, ce2, rev_tables)
            if res is not None:
                return res
    return None


def solve(n, row_clues, col_clues):
    full = (1 << n) - 1
    row_f = [0] * n
    row_e = [0] * n
    col_f = [0] * n
    col_e = [0] * n

    shifts_by_L = [None] * (n + 1)
    for L in range(1, n + 1):
        sh = []
        cov = 1
        while cov < L:
            step = cov if cov <= L - cov else L - cov
            sh.append(step)
            cov += step
        shifts_by_L[L] = tuple(sh)

    n2 = n + n
    line_clues = [None] * n2
    line_bounds = [None] * n2
    line_shifts = [None] * n2
    line_lo = [0] * n2
    line_hi = [0] * n2
    line_start = [0] * n2
    line_end = [n] * n2

    row_dirty = 0
    col_dirty = 0

    for r in range(n):
        clue = row_clues[r]
        k = len(clue)
        rbit = 1 << r
        if k == 0:
            row_e[r] = full
            for c in range(n):
                col_e[c] |= rbit
            col_dirty = full
            continue
        pos = 0
        min_s = [0] * k
        for i in range(k):
            min_s[i] = pos
            pos += clue[i] + 1
        slack = n - (pos - 1)
        if slack == 0:
            rf = 0
            for i in range(k):
                rf |= ((1 << clue[i]) - 1) << min_s[i]
            row_f[r] = rf
            row_e[r] = full ^ rf
            for c in range(n):
                if (rf >> c) & 1:
                    col_f[c] |= rbit
                else:
                    col_e[c] |= rbit
            col_dirty = full
        else:
            span = (1 << (slack + 1)) - 1
            line_clues[r] = clue
            line_bounds[r] = [span << s for s in min_s]
            line_shifts[r] = [shifts_by_L[L] for L in clue]
            line_hi[r] = k - 1
            row_dirty |= rbit
            rf = 0
            for i in range(k):
                ov = clue[i] - slack
                if ov > 0:
                    rf |= ((1 << ov) - 1) << (min_s[i] + slack)
            if rf:
                row_f[r] = rf
                col_dirty |= rf
                df = rf
                while df:
                    cb = df & -df
                    col_f[cb.bit_length() - 1] |= rbit
                    df ^= cb

    for c in range(n):
        clue = col_clues[c]
        k = len(clue)
        cbit = 1 << c
        idx = n + c
        if k == 0:
            col_e[c] = full
            for r in range(n):
                row_e[r] |= cbit
            row_dirty = full
            continue
        pos = 0
        min_s = [0] * k
        for i in range(k):
            min_s[i] = pos
            pos += clue[i] + 1
        slack = n - (pos - 1)
        if slack == 0:
            cf = 0
            for i in range(k):
                cf |= ((1 << clue[i]) - 1) << min_s[i]
            col_f[c] = cf
            col_e[c] = full ^ cf
            for r in range(n):
                if (cf >> r) & 1:
                    row_f[r] |= cbit
                else:
                    row_e[r] |= cbit
            row_dirty = full
        else:
            span = (1 << (slack + 1)) - 1
            line_clues[idx] = clue
            line_bounds[idx] = [span << s for s in min_s]
            line_shifts[idx] = [shifts_by_L[L] for L in clue]
            line_hi[idx] = k - 1
            col_dirty |= cbit
            cf = 0
            for i in range(k):
                ov = clue[i] - slack
                if ov > 0:
                    cf |= ((1 << ov) - 1) << (min_s[i] + slack)
            if cf:
                df = cf & ~col_f[c]
                if df:
                    col_f[c] |= df
                    row_dirty |= df
                    while df:
                        rb = df & -df
                        row_f[rb.bit_length() - 1] |= cbit
                        df ^= rb

    for r in range(n):
        if (row_f[r] | row_e[r]) == full:
            row_dirty &= ~(1 << r)
    for c in range(n):
        if (col_f[c] | col_e[c]) == full:
            col_dirty &= ~(1 << c)

    if not (row_dirty or col_dirty):
        return row_f

    rev_hi, rev_mid, rev_lo = _build_rev9_tables(n)
    fwd = [0] * 14
    gap_fwd = [0] * 14
    idx_bits = tuple((i, 1 << i) for i in range(n))

    is_row = True
    while row_dirty or col_dirty:
        if is_row:
            if not row_dirty:
                is_row = False
                continue
            dirty = row_dirty
            row_dirty = 0
            cur_f_arr = row_f
            cur_e_arr = row_e
            oth_f_arr = col_f
            oth_e_arr = col_e
            base_idx = 0
        else:
            if not col_dirty:
                is_row = True
                continue
            dirty = col_dirty
            col_dirty = 0
            cur_f_arr = col_f
            cur_e_arr = col_e
            oth_f_arr = row_f
            oth_e_arr = row_e
            base_idx = n

        new_other_dirty = 0
        for line_i, bit in idx_bits:
            if not (dirty & bit):
                continue
            f = cur_f_arr[line_i]
            e = cur_e_arr[line_i]
            if (f | e) == full:
                continue

            lidx = base_idx + line_i
            lo = line_lo[lidx]
            hi = line_hi[lidx]
            st = line_start[lidx]
            en = line_end[lidx]
            clue = line_clues[lidx]
            bounds = line_bounds[lidx]
            shifts = line_shifts[lidx]

            active_mask = ((1 << en) - 1) ^ ((1 << st) - 1)
            fa = f & active_mask
            ea = e & active_mask
            g = active_mask ^ fa
            f_shl1 = fa << 1
            e2 = ea | (ea >> 1)

            L0 = clue[lo]
            if L0 == 1:
                se = ea
            elif L0 == 2:
                se = e2
            elif L0 == 3:
                se = e2 | (e2 >> 1)
            elif L0 == 4:
                se = e2 | (e2 >> 2)
            else:
                se = ea
                for sh in shifts[lo]:
                    se |= se >> sh
            seed0 = 1 << st
            v = bounds[lo] & ~(se | f_shl1 | (fa >> L0)) & ((((g & seed0) + g) ^ g) | seed0)

            if lo == hi:
                if fa:
                    min_last = fa.bit_length() - L0
                    if min_last > st:
                        v = (v >> min_last) << min_last
                bounds[lo] = v
                if L0 == 1:
                    any_f = v
                elif L0 == 2:
                    any_f = v | (v << 1)
                elif L0 == 3:
                    any_f = v | (v << 1) | (v << 2)
                elif L0 == 4:
                    t = v | (v << 1)
                    any_f = t | (t << 2)
                else:
                    any_f = v
                    for sh in shifts[lo]:
                        any_f |= any_f << sh
                any_e = (((1 << (v.bit_length() - 1)) - 1) ^ ((1 << st) - 1)) | (active_mask & ~(((v & -v) << L0) - 1))
                nf = f | (active_mask ^ any_e)
                ne = e | (active_mask ^ any_f)
            else:
                fwd[lo] = v
                prev_L = L0
                for i in range(lo + 1, hi + 1):
                    p = v << prev_L
                    gf = (((p + g) ^ g) | p) & g
                    gap_fwd[i - 1] = gf
                    Li = clue[i]
                    if Li == 1:
                        se = ea
                    elif Li == 2:
                        se = e2
                    elif Li == 3:
                        se = e2 | (e2 >> 1)
                    elif Li == 4:
                        se = e2 | (e2 >> 2)
                    else:
                        se = ea
                        for sh in shifts[i]:
                            se |= se >> sh
                    v = bounds[i] & ~(se | f_shl1 | (fa >> Li)) & (gf << 1)
                    fwd[i] = v
                    prev_L = Li

                if fa:
                    min_last = fa.bit_length() - prev_L
                    if min_last > st:
                        v = (v >> min_last) << min_last
                bounds[hi] = v
                if prev_L == 1:
                    any_f = v
                elif prev_L == 2:
                    any_f = v | (v << 1)
                elif prev_L == 3:
                    any_f = v | (v << 1) | (v << 2)
                elif prev_L == 4:
                    t = v | (v << 1)
                    any_f = t | (t << 2)
                else:
                    any_f = v
                    for sh in shifts[hi]:
                        any_f |= any_f << sh
                any_e = active_mask & ~(((v & -v) << prev_L) - 1)

                if not fa:
                    for i in range(hi - 1, lo - 1, -1):
                        gb = ((1 << (v.bit_length() - 1)) - 1) & active_mask
                        Li = clue[i]
                        v = fwd[i] & (gb >> Li)
                        bounds[i] = v
                        any_e |= gap_fwd[i] & gb
                        if Li == 1:
                            any_f |= v
                        elif Li == 2:
                            any_f |= v | (v << 1)
                        elif Li == 3:
                            any_f |= v | (v << 1) | (v << 2)
                        elif Li == 4:
                            t = v | (v << 1)
                            any_f |= t | (t << 2)
                        else:
                            af = v
                            for sh in shifts[i]:
                                af |= af << sh
                            any_f |= af
                else:
                    rev_g = rev_hi[g & 511] | rev_mid[(g >> 9) & 511] | rev_lo[g >> 18]
                    for i in range(hi - 1, lo - 1, -1):
                        s = v >> 1
                        if s & (s - 1):
                            rs = rev_hi[s & 511] | rev_mid[(s >> 9) & 511] | rev_lo[s >> 18]
                        else:
                            rs = 1 << (n - s.bit_length())
                        rb = (((rs + rev_g) ^ rev_g) | rs) & rev_g
                        gb = rev_hi[rb & 511] | rev_mid[(rb >> 9) & 511] | rev_lo[rb >> 18]
                        Li = clue[i]
                        v = fwd[i] & (gb >> Li)
                        bounds[i] = v
                        any_e |= gap_fwd[i] & gb
                        if Li == 1:
                            any_f |= v
                        elif Li == 2:
                            any_f |= v | (v << 1)
                        elif Li == 3:
                            any_f |= v | (v << 1) | (v << 2)
                        elif Li == 4:
                            t = v | (v << 1)
                            any_f |= t | (t << 2)
                        else:
                            af = v
                            for sh in shifts[i]:
                                af |= af << sh
                            any_f |= af

                any_e |= ((1 << (v.bit_length() - 1)) - 1) ^ ((1 << st) - 1)
                nf = f | (active_mask ^ any_e)
                ne = e | (active_mask ^ any_f)

                while lo < hi:
                    b0 = bounds[lo]
                    if b0 & (b0 - 1):
                        break
                    st = b0.bit_length() - 1 + clue[lo] + 1
                    lo += 1
                while lo < hi:
                    bk = bounds[hi]
                    if bk & (bk - 1):
                        break
                    en = bk.bit_length() - 2
                    hi -= 1
                line_lo[lidx] = lo
                line_hi[lidx] = hi
                line_start[lidx] = st
                line_end[lidx] = en

            df = nf ^ f
            if df:
                cur_f_arr[line_i] = nf
                new_other_dirty |= df
                while df:
                    ob = df & -df
                    oth_f_arr[ob.bit_length() - 1] |= bit
                    df ^= ob
            de = ne ^ e
            if de:
                cur_e_arr[line_i] = ne
                new_other_dirty |= de
                while de:
                    ob = de & -de
                    oth_e_arr[ob.bit_length() - 1] |= bit
                    de ^= ob

        if is_row:
            col_dirty |= new_other_dirty
            is_row = False
        else:
            row_dirty |= new_other_dirty
            is_row = True

    # Zero-cost safety fallback (only entered if propagation left any cell unsolved)
    for r in range(n):
        if (row_f[r] | row_e[r]) != full:
            row_meta = [None if line_clues[i] is None else (line_clues[i], line_bounds[i][:], line_shifts[i]) for i in range(n)]
            col_meta = [None if line_clues[n + i] is None else (line_clues[n + i], line_bounds[n + i][:], line_shifts[n + i]) for i in range(n)]
            row_f = _backtrack(n, full, row_meta, col_meta, row_f, row_e, col_f, col_e, (rev_hi, rev_mid, rev_lo))
            break

    return row_f


def parse_input(raw):
    if raw.startswith(b'\xef\xbb\xbf'):
        raw = raw[3:]
    text = raw.decode('utf-8').replace('\r\n', '\n').replace('\r', '\n')
    lines = text.split('\n')
    n = int(lines[0].strip())
    row_clues = [tuple(map(int, line.split())) for line in lines[1 : n + 1]]
    col_clues = [tuple(map(int, line.split())) for line in lines[n + 1 : 2 * n + 1]]
    return n, row_clues, col_clues


def format_output(n, row_f):
    trans = {48: 46, 49: 35}
    return ''.join(f'{rf:0{n}b}'[::-1].translate(trans) + '\n' for rf in row_f)


def main():
    in_name = ''
    for name in posix.listdir('/input'):
        if name.endswith('.in'):
            in_name = name
            break
    fd = posix.open('/input/' + in_name, posix.O_RDONLY)
    chunks = []
    while True:
        chunk = posix.read(fd, 65536)
        if not chunk:
            break
        chunks.append(chunk)
    posix.close(fd)
    raw = chunks[0] if len(chunks) == 1 else b''.join(chunks)

    n, row_clues, col_clues = parse_input(raw)
    row_f = solve(n, row_clues, col_clues)
    data = format_output(n, row_f).encode('ascii')

    out_path = '/output/' + in_name[:-3] + '.out'
    fd = posix.open(out_path, posix.O_WRONLY | posix.O_CREAT | posix.O_TRUNC, 0o666)
    mv = memoryview(data)
    written = 0
    total = len(data)
    while written < total:
        written += posix.write(fd, mv[written:])
    posix.close(fd)


if __name__ == '__main__':
    main()
