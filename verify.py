"""Exact finite checks for the infinite-dimensional torus construction, version 2.

Run with Python 3.10 or later and assertions enabled. Uses the standard library.
These checks illustrate the algebra in the paper. The limiting and topological
assertions use the proofs in paper.pdf.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product


def multiply(a, b):
    return tuple(a[i] for i in b)


def affine_actions():
    identities = no_fixed = 0
    for degree in (2, 3, 4):
        group = tuple(permutations(range(degree)))
        unit = group[0]
        mul = {(a,b):multiply(a,b) for a,b in product(group,repeat=2)}
        inv = {x:next(y for y in group if mul[x,y]==unit) for x in group}
        for a in group[1:]:
            cyclic = [unit]
            while mul[cyclic[-1],a] != unit:
                cyclic.append(mul[cyclic[-1],a])
            order = len(cyclic)
            reps = []
            table = {}
            for x in group:
                if x in table:
                    continue
                reps.append(x)
                for i,h in enumerate(cyclic):
                    table[mul[x,h]] = (x,i)
            assert len(table)==len(group)==order*len(reps)
            # (b.u)(x)=u(b^{-1}x). At the identity the a-slot changes by -1/order.
            action = {(b,x):table[mul[inv[b],x]] for b,x in product(group,reps)}
            assert action[a,unit]==(unit,order-1)
            no_fixed += 1
            for b,c,x in product(group,group,reps):
                y,i = action[b,x]
                z,j = action[c,y]
                assert action[mul[b,c],x]==(z,(i+j)%order)
                identities += 1
    print("Cyclic witnesses for a free affine action",no_fixed)
    print("Affine permutation and translation identities",identities)


def round_coordinate(x, level):
    den = 2**level
    scaled = den*x
    k = scaled.numerator//scaled.denominator
    rest = scaled-k
    if rest==0:
        return ((F(k,den), F(1)),)
    return ((F(k,den),1-rest),(F(k+1,den),rest))


def rounding(x, level):
    out = Counter()
    for row in product(*(round_coordinate(v,level) for v in x[:level])):
        weight = F(1)
        for _,w in row:
            weight *= w
        out[tuple(v for v,_ in row)] += weight
    assert sum(out.values())==1
    return out


def labels():
    total = cells = 0
    for level in range(1,11):
        n=2**level
        for i in range(n+1):
            w=F(i,n)
            assert F(i,n+1)<=w<=F(i+1,n+1)
            if i<n:
                assert w<F(i+1,n+1)
            cells += 1
    samples = [F(i,7) for i in range(8)]+[F(1,2),F(1,4)]
    for x in product(samples,repeat=3):
        law = {i:rounding(x,i) for i in (1,2,3)}
        for m,j in ((1,2),(1,3),(2,3)):
            coarse = Counter()
            for v,w in law[j].items():
                for p,q in rounding(v,m).items():
                    coarse[p] += w*q
            assert coarse==law[m]
            total += 1
    # Independent permutations and affine interpolation commute with
    # integration. Pair two grid levels and reflect the first coordinate.
    checks = 0
    for x in product(samples[:6],repeat=3):
        u,v = rounding(x,2),rounding(x,3)
        w = (1-x[0],)+x[1:]
        uu,vv = rounding(w,2),rounding(w,3)
        for t in (F(0),F(1,3),F(1,2),F(1)):
            def test(la,lb,flip):
                return sum(s*q*((1-z[0] if flip else z[0])**2+z[1])
                           for s,law in ((1-t,la),(t,lb)) for z,q in law.items())
            assert test(u,v,True)==test(uu,vv,False)
            checks+=1
    print("Equal-cell representative checks",cells)
    print("Compositions of dyadic probability projections",total)
    print("Two-block pushforward comparisons",checks)


def sup(v):
    return max(map(abs,v),default=F(0))


def cylinder_map(e,t,v,inverse=False):
    # Outer radius is one. In the common coordinates around the midpoint,
    # p and q are the gauges of the cylinder and truncated cone respectively.
    if e==1:
        return t,v
    c = (1+e)/2
    u = t-c
    vertical = abs(u)/(1-c)
    p = max(vertical,sup(v))
    q = max(vertical,(sup(v)-u)/c)
    if not p:
        assert q==0
        return t,v
    ratio = q/p if inverse else p/q
    return c+u*ratio,tuple(i*ratio for i in v)


def angular():
    total = side = top = 0
    grid = tuple(F(i,3) for i in range(-3,4))
    for dim in range(4):
        for e in (F(0),F(1,6),F(1,2),F(5,6),F(63,64),F(1)):
            for j,v in product(range(7),product(grid,repeat=dim)):
                t = e+(1-e)*F(j,6)
                s,w = cylinder_map(e,t,v)
                assert e<=s<=1 and sup(w)<=s
                assert cylinder_map(e,s,w,True)==(t,v)
                assert max(abs(t-s),sup(tuple(a-b for a,b in zip(v,w))))<=1-e
                if t==1:
                    assert s==1 and w==v
                    top += 1
                if t==e or sup(v)==1:
                    assert s==e or sup(w)==s
                    side += 1
                else:
                    assert s!=e and sup(w)<s
                total += 1
    # Determinants of the endpoint swaps, including the spare coordinate.
    signs=rotations=0
    for d in range(1,33):
        for k in (1,2):
            perm=list(range(3*d))
            for i in range(d):
                perm[i],perm[k*d+i]=perm[k*d+i],perm[i]
            inversions=sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
            assert (-1)**(inversions+d)==1
            signs+=1
    for a,b,c in ((1,0,1),(4,3,5),(3,4,5),(12,5,13),(0,1,1)):
        t=F(b,a+b)
        for x,y in product(grid,repeat=2):
            u,v=(a*x+b*y)/c,(-b*x+a*y)/c
            assert u*u+v*v==x*x+y*y
            assert u*F(c,a+b)==(1-t)*x+t*y
            rotations+=1
    print("Cylinder and truncated-cone round trips",total)
    print("Bottom or side constraints",side)
    print("Fixed top faces",top)
    print("Orientation corrections at swaps",signs)
    print("Rational rotation and interpolation identities",rotations)


def polygons():
    boundary = perturbations = 0
    for b in (F(0), F(1, 100), F(1, 2), F(1), F(2)):
        for l, k in product(range(-5, 6), repeat=2):
            if l == k == 0:
                continue
            radius = F(1) / max(2*abs(l), (abs(k)-l)/(F(1, 2)+b))
            u, z = F(1, 2)+radius*l, radius*k
            assert 0 <= u <= 1 and abs(z) <= u+b
            assert u == 0 or u == 1 or abs(z) == u+b
            boundary += 1
        for u, v in product((F(i, 8) for i in range(9)),
                            (F(i, 12) for i in range(-12, 13))):
            for r in (F(1, 8), F(1, 64), F(1, 512)):
                assert abs((u+b+r)*v-(u+b)*v) <= r
                perturbations += 1
    print("Polygon radial boundary cases", boundary)
    print("Regularized vertical coordinates", perturbations)


def phases():
    # For each speed pair, assign eight distinct entries of the finite list
    # to disjoint sets of prescribed nonzero phases on a single loop.
    pairs = assignments = 0
    speeds = tuple(i for i in range(-15, 16) if i)
    for p, q in product(speeds, repeat=2):
        seen = set()
        chosen = []
        for k in range(1, 101):
            w = F(k, 101)
            a, b = (p*w) % 1, (q*w) % 1
            if 0 in (a, b) or a in seen or b in seen or (p != q and a == b):
                continue
            chosen.append((w,a,b))
            seen.update((a, b))
            if len(chosen) == 8:
                break
        assert len(chosen) == 8 and len(seen) == (8 if p == q else 16)
        for w, a, b in chosen:
            for N in (49, 121):
                t = w/N
                assert (N*p*t) % 1 == a and (N*q*t) % 1 == b
                assignments += 1
        # This verifies the integer test for onto orbits on a FREE action.
        if p % q == 0:
            assert (q % p == 0) == (abs(p) == abs(q))
        pairs += 1
    print("Ordered speed pairs of both signs", pairs)
    print("Prescribed phases at rescaled arguments", assignments)


def match(adj):
    # Augmenting paths, independent of the Lean proof.
    back = {}
    def augment(i, seen):
        for k in sorted(adj[i]):
            if k in seen:
                continue
            seen.add(k)
            if k not in back or augment(back[k], seen):
                back[k] = i
                return True
        return False
    for i in range(len(adj)):
        assert augment(i, set())
    assert sorted(back.values()) == list(range(len(adj)))
    return {i:k for k,i in back.items()}


def tent(x):
    return 1-abs(2*x-1)


def tent_matchings():
    # R is the noninjective tent map on the first coordinate and the
    # identity elsewhere. Ignore boundary-only intersections, which
    # have zero mass. Compute exact transition weights from overlap lengths.
    subsets = witnesses = 0
    for j in range(1, 8):
        n = 2**j + 1
        grid = [F(i, n-1) for i in range(n)]
        cells = [(F(i,n), F(i+1,n)) for i in range(n)]
        adj = [dict() for _ in cells]
        mass = [Counter() for _ in cells]
        for i, (x,y) in enumerate(cells):
            for a, b in ((x,min(y,F(1,2))),(max(x,F(1,2)),y)):
                if a >= b:
                    continue
                lo, hi = sorted([tent(a),tent(b)])
                for k,(c,d) in enumerate(cells):
                    u,v = max(lo,c), min(hi,d)
                    if u < v:
                        mass[i][k] += (v-u)/2
                        target = (u+v)/2
                        witness = target/2 if b <= F(1,2) else 1-target/2
                        assert x < witness < y and c < tent(witness) < d
                        adj[i][k] = witness
        assert all(sum(row.values()) == F(1,n) for row in mass)
        assert all(sum(row[k] for row in mass) == F(1,n) for k in range(n))
        if n <= 9:
            for mask in range(1 << n):
                js = set().union(*(adj[i] for i in range(n) if mask >> i & 1))
                assert len(js) >= mask.bit_count()
                subsets += 1
        perm = match(adj)
        for i,k in perm.items():
            assert abs(tent(grid[i])-grid[k]) <= F(3,n)
            witnesses += 1
        assert tent(grid[0]) == tent(grid[-1]) and perm[0] != perm[n-1]
    print("Hall inequalities enumerated for the small grids", subsets)
    print("Matched cells for the noninjective tent map", witnesses)


def atoms(n):
    return [tuple(F(i == j) for i in range(n)) for j in range(n)]


def combine(x, y, t):
    return tuple((1-t)*a+t*b for a,b in zip(x,y))


def push(m, rule):
    return tuple(sum(p for p,i in zip(m,rule) if i == k) for k in range(1+max(rule)))


def label(m,u,v,K):
    # Total variation distance to a finite set of Dirac masses.
    b = 1-max(m[i] for i in K)
    return m, u, (u+b)*v


def fibers():
    laws = [tuple(F(i,4) for i in (a,b,4-a-b)) for a in range(5) for b in range(5-a)]
    inputs = list(product(laws, (F(0), F(1, 2), F(1)),
                          (F(-1), F(-1, 3), F(0), F(1, 2), F(1))))
    e = atoms(3)
    count = contractions = examples = 0
    for rule,K,L in (((0,0,1), {0}, {0}), ((0,1,2), {0}, {0,2}),
                     ((2,0,1), {0,1}, {0,2}), ((0,1,0), {0,2}, {0,1})):
        assert {rule[i] for i in K} <= L
        images = {}
        witness = {}
        for m,u,v in inputs:
            x, y = label(m,u,v,K), label(push(m,rule),u,v,L)
            assert images.setdefault(x, y) == y
            witness.setdefault(y,(m,u,v))
            count += 1
        assert (len(images) == len(set(images.values()))) == (
            len(set(rule)) == len(rule) and {rule[i] for i in K} == L)
        if rule[0] == rule[1]:
            segment = [combine(e[0], e[1], F(i,4)) for i in range(5)]
            assert len({images[label(m,1,0,K)] for m in segment}) == 1
            examples += 1
        if rule == (0,1,2):
            interval = [label(e[2],0,v,K) for v in (F(-1), F(0), F(1))]
            assert len(set(interval)) == 3 and len({images[x] for x in interval}) == 1
            examples += 1
        # Contract to an arbitrary chosen representative in each target fiber.
        for t in (F(i,8) for i in range(9)):
            deformation = {}
            for m,u,v in inputs:
                x = label(m,u,v,K)
                y = images[x]
                n,s,w = witness[y]
                assert u == s
                a,b = min(2*t,1),max(2*t-1,0)
                m1,v1 = combine(m,n,b),(1-a)*v+a*w
                z = label(m1,u,v1,K)
                assert deformation.setdefault(x,z) == z  # independent of representative
                assert label(push(m1,rule),u,v1,L) == y
                if not t:
                    assert z == x
                if t == 1 or x == label(n,u,w,K):
                    assert z == label(n,u,w,K)
                contractions += 1
    # Necessity of marked inclusion. A collapsed interval would split in the target.
    assert label(e[0],0,-1,{0}) == label(e[0],0,1,{0})
    assert label(e[0],0,-1,{1}) != label(e[0],0,1,{1})
    print("Quotient label comparisons", count)
    print("Types of collapsed arc exhibited", examples)
    print("Fiber contraction evaluations", contractions)


def tag(index, row):
    # The first entry is the coefficient of the diffuse background.
    # The other entries are the collected masses of the atoms, in order
    # of their names. Distinct positions may refer to the same atom.
    a = F(index, 5)
    weights = Counter()
    for k,x in enumerate(row):
        weights[x] += a*F(2**k, 7)
    return 1-a, tuple(sorted(weights.items()))


def decode(t):
    background, atoms = t
    a = 1-background
    assert a in (F(1,5),F(2,5),F(3,5),F(4,5)) and sum(w for _,w in atoms)==a
    row = [None]*3
    for x,w in atoms:
        digits = 7*w/a
        assert digits.denominator==1 and 1<=digits<=7
        for k in range(3):
            if int(digits) & (1<<k):
                assert row[k] is None
                row[k] = x
    assert None not in row
    return int(5*a),tuple(row)


def tags():
    n = 0
    for index in range(1,5):
        for row in product(range(4),repeat=3):
            bg,data = tag(index,row)
            assert decode((bg,data))==(index,row)
            # Include every possible new equality after the map.
            for rule in product(range(3),repeat=4):
                sums = Counter()
                for x,m in data:
                    sums[rule[x]] += m
                assert decode((bg,tuple(sorted(sums.items()))))==(
                    index,tuple(rule[x] for x in row))
                n += 1
    print("Tagged triples after pushforward, with collisions",n)


def graph_codes():
    from itertools import combinations
    def graphs(n):
        pairs = tuple(combinations(range(n),2))
        for bits in product((0,1),repeat=len(pairs)):
            yield {pair for pair,bit in zip(pairs,bits) if bit}

    def supports(n,edges):
        def good(mask,flag):
            used=[i for i in range(n) if mask >> i & 1]
            return all((p in edges)==flag for p in combinations(used,2))
        return tuple({mask for mask in range(1<<n) if good(mask,f)} for f in (True,False))

    tests = passes = one_sided = 0
    # A vertex embedding goes from the target (m) to the source (n).
    for n,m in ((3,3),(4,2),(4,3)):
        targets=[(d,supports(m,d)) for d in graphs(m)]
        for g in graphs(n):
            cg = supports(n,g)
            for b in permutations(range(n),m):
                def restrict(mask):
                    return sum(((mask >> k)&1)<<i for i,k in enumerate(b))
                pushed = [{restrict(mask) for mask in part} for part in cg]
                for d,cd in targets:
                    em = all(((i,j) in d)==(tuple(sorted((b[i],b[j]))) in g)
                             for i,j in combinations(range(m),2))
                    yes,no = (p<=q for p,q in zip(pushed,cd))
                    assert (yes and no)==em
                    tests += 1
                    passes += em
                    one_sided += yes and not em
    assert one_sided and 0<passes<tests
    print("Ordered graph and vertex-injection tests",tests)
    print("Induced embeddings",passes)
    print("False positives if the complement is omitted",one_sided)


def lattice_maps():
    # All scalar maps {0,1,2}^2 -> {0,1,2} that preserve the uniform law.
    from itertools import combinations
    grid = tuple(product(range(3),repeat=2))
    indices = range(len(grid))
    pairs = [(i,j,grid.index(tuple(map(min,x,y))),grid.index(tuple(map(max,x,y))))
             for i,x in enumerate(grid) for j,y in enumerate(grid)]
    hits = set()
    count = 0
    for a in combinations(indices,3):
        for b in combinations(sorted(set(indices)-set(a)),3):
            f = tuple(0 if i in a else 1 if i in b else 2 for i in indices)
            if all(f[u]==min(f[i],f[j]) and f[v]==max(f[i],f[j]) for i,j,u,v in pairs):
                hits.add(f)
            count += 1
    assert hits=={tuple(x[i] for x in grid) for i in range(2)}
    print("Uniform scalar maps tested for lattice identities",count)
    print("Uniform lattice maps (both projections)",len(hits))


def collapsed_cubes():
    count = 0
    for n in range(1,6):
        scale = 2**n-1
        weights = tuple(F(2**(n-i-1),scale) for i in range(n))
        pairs = tuple(k//2 for k in range(2*n))
        assert sum(weights)==1
        for point in product((F(0),F(1,3),F(1)),repeat=n):
            m = tuple(p*w for t,w in zip(point,weights) for p in (1-t,t))
            assert sum(m)==1 and push(m,pairs)==weights
            assert tuple(m[2*i+1]/w for i,w in enumerate(weights))==point
            count += 1
    print("Mixtures in constant-image cubes through dimension five",count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    affine_actions()
    labels()
    angular()
    polygons()
    phases()
    tent_matchings()
    fibers()
    tags()
    graph_codes()
    lattice_maps()
    collapsed_cubes()
