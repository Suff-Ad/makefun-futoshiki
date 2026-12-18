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
    # topological order (Kahn) for static chain bounds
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

    inq = bytearray(nn)
    queue = []
    qappend = queue.append
    dirty = bytearray(2 * n)

    def mark_dirty(i):
        u0, u1 = cell_units[i]
        dirty[u0] = 1
        dirty[u1] = 1

    def propagate():
        while queue:
            i = queue.pop()
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return False
            if d & (d - 1) == 0:
                nd = ~d
                for p in peers[i]:
                    dp = dom[p]
                    if dp & d:
                        dp &= nd
                        if dp == 0:
                            return False
                        dom[p] = dp
                        mark_dirty(p)
                        if not inq[p]:
                            inq[p] = 1
                            qappend(p)
            gti = gt[i]
            lti = lt[i]
            if gti:
                ab = above[(d & -d).bit_length() - 1]
                for j in gti:
                    dj = dom[j]
                    nj = dj & ab
                    if nj != dj:
                        if nj == 0:
                            return False
                        dom[j] = nj
                        mark_dirty(j)
                        if not inq[j]:
                            inq[j] = 1
                            qappend(j)
            if lti:
                bl = below[d.bit_length() - 1]
                for j in lti:
                    dj = dom[j]
                    nj = dj & bl
                    if nj != dj:
                        if nj == 0:
                            return False
                        dom[j] = nj
                        mark_dirty(j)
                        if not inq[j]:
                            inq[j] = 1
                            qappend(j)
        return True

    def hidden_singles():
        made = False
        for u in range(2 * n):
            if not dirty[u]:
                continue
            dirty[u] = 0
            unit = units[u]
            ones = 0
            twos = 0
            for i in unit:
                d = dom[i]
                twos |= ones & d
                ones |= d
            if ones != full:
                return None
            singles = ones & ~twos
            while singles:
                bit = singles & -singles
                singles ^= bit
                for i in unit:
                    if dom[i] & bit:
                        if dom[i] != bit:
                            dom[i] = bit
                            mark_dirty(i)
                            if not inq[i]:
                                inq[i] = 1
                                qappend(i)
                            made = True
                        break
        return made

    def search():
        while True:
            if not propagate():
                return False
            hs = hidden_singles()
            if hs is None:
                return False
            if not hs:
                break
        bi = -1
        bc = 99
        for i in range(nn):
            d = dom[i]
            if d & (d - 1):
                c = d.bit_count()
                if c < bc:
                    bc = c
                    bi = i
                    if c == 2:
                        break
        if bi < 0:
            return True
        saved = dom[:]
        saved_dirty = bytes(dirty)
        d = dom[bi]
        while d:
            bit = d & -d
            d ^= bit
            dom[:] = saved
            dirty[:] = saved_dirty
            dom[bi] = bit
            mark_dirty(bi)
            inq[bi] = 1
            qappend(bi)
            if search():
                return True
        dom[:] = saved
        dirty[:] = saved_dirty
        return False

    for i in range(nn):
        inq[i] = 1
        qappend(i)
        mark_dirty(i)
    if not search():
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
