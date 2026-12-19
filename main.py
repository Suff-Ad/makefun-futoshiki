import os
import sys

_STRUCT = {}


def _struct(n):
    s = _STRUCT.get(n)
    if s is not None:
        return s
    nn = n * n
    full = (1 << n) - 1
    peers = []
    cell_units = []
    for i in range(nn):
        r, c = divmod(i, n)
        ps = [r * n + cc for cc in range(n) if cc != c]
        ps += [rr * n + c for rr in range(n) if rr != r]
        peers.append(tuple(ps))
        cell_units.append((r, n + c))
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    above = [full ^ ((1 << (v + 1)) - 1) for v in range(n)]
    below = [(1 << v) - 1 for v in range(n)]
    s = (full, tuple(peers), tuple(units), tuple(cell_units), above, below)
    _STRUCT[n] = s
    return s


def _solve_one(n, grid, ineqs):
    full, peers, units, cell_units, above, below = _struct(n)
    nn = n * n
    gt = [[] for _ in range(nn)]
    lt = [[] for _ in range(nn)]
    indeg = [0] * nn
    for a, b in ineqs:
        gt[a].append(b)
        lt[b].append(a)
        indeg[b] += 1
    order = []
    stack = [i for i in range(nn) if indeg[i] == 0]
    ind = indeg[:]
    while stack:
        i = stack.pop()
        order.append(i)
        for j in gt[i]:
            ind[j] -= 1
            if ind[j] == 0:
                stack.append(j)
    lo = [0] * nn
    hi = [0] * nn
    for i in order:
        li = lo[i] + 1
        for j in gt[i]:
            if lo[j] < li:
                lo[j] = li
    for i in reversed(order):
        hii = hi[i] + 1
        for j in lt[i]:
            if hi[j] < hii:
                hi[j] = hii
    dom = [full] * nn
    for i in range(nn):
        if lo[i] or hi[i]:
            m = full
            if lo[i]:
                m &= above[lo[i] - 1]
            if hi[i]:
                m &= below[n - hi[i]]
            dom[i] = m
    for i, v in enumerate(grid):
        if v:
            dom[i] = 1 << (v - 1)
    gt = [tuple(x) for x in gt]
    lt = [tuple(x) for x in lt]
    wdeg = [1] * nn
    cell_ineqs = [[] for _ in range(nn)]
    for k, (a, b) in enumerate(ineqs):
        cell_ineqs[a].append(k)
        cell_ineqs[b].append(k)
    wcell = [2 + len(cell_ineqs[i]) for i in range(nn)]

    inq = bytearray(nn)
    queue = []
    qappend = queue.append
    qpop = queue.pop
    dirty = bytearray(2 * n)

    def propagate():
        dom_l = dom
        peers_l = peers
        gt_l = gt
        lt_l = lt
        above_l = above
        below_l = below
        cu = cell_units
        while queue:
            i = qpop()
            inq[i] = 0
            d = dom_l[i]
            if d == 0:
                wdeg[i] += 1
                r0 = i // n
                c0 = i % n
                for cc in range(n):
                    wcell[r0 * n + cc] += 1
                for rr in range(n):
                    wcell[rr * n + c0] += 1
                for k in cell_ineqs[i]:
                    a2, b2 = ineqs[k]
                    wcell[a2] += 1
                    wcell[b2] += 1
                return False
            if d & (d - 1) == 0:
                nd = ~d
                for p in peers_l[i]:
                    dp = dom_l[p]
                    if dp & d:
                        dp &= nd
                        if dp == 0:
                            wdeg[p] += 1
                            r0 = p // n
                            c0 = p % n
                            for cc in range(n):
                                wcell[r0 * n + cc] += 1
                            for rr in range(n):
                                wcell[rr * n + c0] += 1
                            for k in cell_ineqs[p]:
                                a2, b2 = ineqs[k]
                                wcell[a2] += 1
                                wcell[b2] += 1
                            return False
                        dom_l[p] = dp
                        u0, u1 = cu[p]
                        dirty[u0] = 1
                        dirty[u1] = 1
                        if not inq[p]:
                            inq[p] = 1
                            qappend(p)
            gti = gt_l[i]
            if gti:
                ab = above_l[(d & -d).bit_length() - 1]
                for j in gti:
                    dj = dom_l[j]
                    nj = dj & ab
                    if nj != dj:
                        if nj == 0:
                            wdeg[j] += 1
                            r0 = j // n
                            c0 = j % n
                            for cc in range(n):
                                wcell[r0 * n + cc] += 1
                            for rr in range(n):
                                wcell[rr * n + c0] += 1
                            for k in cell_ineqs[j]:
                                a2, b2 = ineqs[k]
                                wcell[a2] += 1
                                wcell[b2] += 1
                            return False
                        dom_l[j] = nj
                        u0, u1 = cu[j]
                        dirty[u0] = 1
                        dirty[u1] = 1
                        if not inq[j]:
                            inq[j] = 1
                            qappend(j)
            lti = lt_l[i]
            if lti:
                bl = below_l[d.bit_length() - 1]
                for j in lti:
                    dj = dom_l[j]
                    nj = dj & bl
                    if nj != dj:
                        if nj == 0:
                            wdeg[j] += 1
                            r0 = j // n
                            c0 = j % n
                            for cc in range(n):
                                wcell[r0 * n + cc] += 1
                            for rr in range(n):
                                wcell[rr * n + c0] += 1
                            for k in cell_ineqs[j]:
                                a2, b2 = ineqs[k]
                                wcell[a2] += 1
                                wcell[b2] += 1
                            return False
                        dom_l[j] = nj
                        u0, u1 = cu[j]
                        dirty[u0] = 1
                        dirty[u1] = 1
                        if not inq[j]:
                            inq[j] = 1
                            qappend(j)
        return True

    def hidden_singles(depth):
        made = False
        dom_l = dom
        cu = cell_units
        pairs_active = n >= 7 and depth >= 6
        for u in range(2 * n):
            if not dirty[u]:
                continue
            dirty[u] = 0
            unit = units[u]
            ones = 0
            twos = 0
            twos_list = [] if pairs_active else None
            for i in unit:
                d = dom_l[i]
                twos |= ones & d
                ones |= d
                if pairs_active and d.bit_count() == 2:
                    twos_list.append((d, i))
            if ones != full:
                return None
            unit_single = False
            singles = ones & ~twos
            while singles:
                bit = singles & -singles
                singles ^= bit
                for i in unit:
                    if dom_l[i] & bit:
                        if dom_l[i] != bit:
                            dom_l[i] = bit
                            u0, u1 = cu[i]
                            dirty[u0] = 1
                            dirty[u1] = 1
                            if not inq[i]:
                                inq[i] = 1
                                qappend(i)
                            made = True
                            unit_single = True
                        break
            if pairs_active and not unit_single and len(twos_list) >= 2:
                # naked pairs: two cells sharing one 2-value domain bar
                # those values from the rest of the unit
                done = []
                for a in range(len(twos_list)):
                    mask_a, ia = twos_list[a]
                    if mask_a in done:
                        continue
                    cnt = 1
                    ib = -1
                    for b in range(a + 1, len(twos_list)):
                        if twos_list[b][0] == mask_a:
                            cnt += 1
                            ib = twos_list[b][1]
                    if cnt >= 3:
                        return None
                    if cnt == 2:
                        done.append(mask_a)
                        nmask = ~mask_a
                        for j in unit:
                            if j == ia or j == ib:
                                continue
                            dj = dom_l[j]
                            nj = dj & nmask
                            if nj != dj:
                                if nj == 0:
                                    return None
                                dom_l[j] = nj
                                u0, u1 = cu[j]
                                dirty[u0] = 1
                                dirty[u1] = 1
                                if not inq[j]:
                                    inq[j] = 1
                                    qappend(j)
                                made = True
        return made

    def search(depth):
        while True:
            if not propagate():
                return False
            hs = hidden_singles(depth)
            if hs is None:
                return False
            if not hs:
                break
        bi = -1
        best = 1e18
        for i in range(nn):
            d = dom[i]
            if d & (d - 1):
                score = d.bit_count() / wcell[i]
                if score < best:
                    best = score
                    bi = i
        if bi < 0:
            return True
        saved = dom[:]
        saved_dirty = bytes(dirty)
        d = dom[bi]
        # binary branching: try the value the open inequality
        # neighbours favour, else bar it and search on
        g = 0
        for p in gt[bi]:
            if dom[p] & (dom[p] - 1):
                g += 1
        l = 0
        for p in lt[bi]:
            if dom[p] & (dom[p] - 1):
                l += 1
        bit = (d & -d) if g >= l else (1 << (d.bit_length() - 1))
        dom[bi] = bit
        u0, u1 = cell_units[bi]
        dirty[u0] = 1
        dirty[u1] = 1
        inq[bi] = 1
        qappend(bi)
        if search(depth + 1):
            return True
        dom[:] = saved
        dirty[:] = saved_dirty
        nb = d & ~bit
        if nb == 0:
            return False
        dom[bi] = nb
        u0, u1 = cell_units[bi]
        dirty[u0] = 1
        dirty[u1] = 1
        inq[bi] = 1
        qappend(bi)
        if search(depth + 1):
            return True
        dom[:] = saved
        dirty[:] = saved_dirty
        return False

    for i in range(nn):
        inq[i] = 1
        qappend(i)
        u0, u1 = cell_units[i]
        dirty[u0] = 1
        dirty[u1] = 1
    if not search(0):
        return None
    return [dom[i].bit_length() for i in range(nn)]


def _run(data):
    nums = list(map(int, data.split()))
    pos = 0
    t = nums[pos]
    pos += 1
    out = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        nn = n * n
        grid = nums[pos:pos + nn]
        pos += nn
        ineqs = []
        for _ in range(k):
            r1, c1, r2, c2 = nums[pos], nums[pos + 1], nums[pos + 2], nums[pos + 3]
            pos += 4
            ineqs.append((r1 * n + c1, r2 * n + c2))
        sol = _solve_one(n, grid, ineqs)
        for r in range(n):
            out.append(' '.join(map(str, sol[r * n:(r + 1) * n])))
    return ('\n'.join(out) + '\n').encode()


def main():
    try:
        names = [x for x in os.listdir('/input') if x.endswith('.in')]
    except OSError:
        names = []
    if names:
        name = sorted(names)[0]
        with open(os.path.join('/input', name), 'rb') as f:
            data = f.read()
        res = _run(data)
        with open(os.path.join('/output', name[:-3] + '.out'), 'wb') as f:
            f.write(res)
    else:
        sys.stdout.buffer.write(_run(sys.stdin.buffer.read()))


if __name__ == '__main__':
    main()
