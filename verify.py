"""Exact finite checks for the infinite-dimensional torus construction.

Run with Python 3.10 or later and assertions enabled. Uses the standard library.
These checks illustrate the algebra in the paper. The limiting and topological
assertions use the proofs in paper.pdf.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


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


def scalar():
    polygons = arrows = collapsed = 0
    for b in (F(0),F(1,100),F(1,2),F(1),F(2)):
        for l,k in product(range(-5,6),repeat=2):
            if l==k==0:
                continue
            r = F(1)/max(2*abs(l),(abs(k)-l)/(F(1,2)+b))
            u,z = F(1,2)+r*l,r*k
            assert 0<=u<=1 and abs(z)<=u+b
            assert u==0 or u==1 or abs(z)==u+b
            polygons+=1
        for u in (F(i,8) for i in range(9)):
            d=u+b
            for v in (F(i,12) for i in range(-12,13)):
                for t in (F(0),F(1,3),F(1)):
                    phi=(1-t)*v+t*v*abs(v)
                    assert abs(phi)<=1
                    for rad in (F(1,8),F(1,64),F(1,512)):
                        assert abs((d+rad)*phi-d*phi)<=rad
                if d==0:
                    assert d*v==d*phi==0
                    collapsed+=1
                elif v and abs(v)<1:
                    assert 0<abs(d*phi)<abs(d*v)
                    assert v*phi>0
                    arrows+=1
    print("Polygon radial boundaries",polygons)
    print("Nonfixed interval motions",arrows)
    print("Collapsed interval samples",collapsed)


def powers():
    # These are sample integers for the separation argument, not rotation times.
    seq={j:factorial(j)**2 for j in range(1,24)}
    tests=matches=0
    for p,q in product(range(-12,13),repeat=2):
        if not p*q:
            continue
        for m in (15,17,22):
            n=seq[m]
            assert n%p==0
            a=q*(n//p)
            for i,j in product(range(-4,5),repeat=2):
                t=a+j-i
                assert seq[m-1]<abs(t)<seq[m+1]
                assert (abs(t)==n)==(abs(q)==abs(p) and i==j)
                if abs(t)==n:
                    # A reversed path has opposite endpoint orientations.
                    assert (t>0)==(q==p)
                    matches+=1
                tests+=1
    print("Power and visit-index comparisons",tests)
    print("Surviving signed return comparisons",matches)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    affine_actions()
    labels()
    angular()
    scalar()
    powers()
