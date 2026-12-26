"""Finite and endpoint sanity checks only. Not a proof about infinite priors."""
from fractions import Fraction as F
from itertools import combinations, product
from math import ceil
from bisect import bisect_right

def subsets(values):
    return [s for n in range(len(values)+1) for s in combinations(values,n)]

def outputs(a,t,D):
    # Attainable quantizer ranks on the entire closed interval, including ties.
    return range(bisect_right(D,a-t),bisect_right(D,a+t)+1)

def arrays(x,t,D,positive):
    # Keep one side; the full four-vector code set is the square of this set.
    levels=(0,x) if positive else (x,0)
    return set(product(*(outputs(v,t,D) for v in levels)))

def race(i,s,t,N):
    for m in range(1,N+1):
        u=t+F(1,m)
        if s>=u:return True,m
        if i>=u:return False,m
    return None

def check():
    masks=grids=runs=0
    vals=[F(j,10) for j in (1,2,3,4)]
    families=subsets(vals)
    for e in (F(0),F(1,20),F(1,10),F(3,20),F(1,5),F(1,2)):
        for D in subsets([F(0),F(1,10),F(3,20),F(1,5),F(3,10)]):
            P={x:arrays(x,e,D,True) for x in vals}
            M={x:arrays(x,e,D,False) for x in vals}
            for x,y in product(vals,repeat=2):
                assert P[x].isdisjoint(M[y])==any(e<r<=max(x,y)-e for r in D)
                masks+=1
        # Candidate menu containing all positive upper endpoints of separating gaps.
        D=sorted(x-e for x in vals if x>2*e)
        for X,Y in product(families,repeat=2):
            P=set().union(*(arrays(x,e,D,True) for x in X))
            M=set().union(*(arrays(y,e,D,False) for y in Y))
            assert P.isdisjoint(M)==(all(x>2*e for x in X) or all(y>2*e for y in Y))
            grids+=1
    for e in (F(1,10),F(1,4),F(49,100)):
        for excess in (F(1,5),F(1,20),F(1,100),F(1,1000),F(3,100)):
            x=2*e+excess
            if x>1 or x==F(1,2):continue
            m=ceil(1/excess)
            for pos in (False,True):
                a,s=(0,x) if pos else (x,0)
                vals=[race(a+j*e,s+k*e,e,m) for j,k in product((-1,0,1),repeat=2)]
                assert all(v is not None and v[0]==pos for v in vals)
                assert max(v[1] for v in vals)==m
                assert race(a-e,s-e,e,m-1) is None
                runs+=len(vals)
    # Same levels under three radii; delta=.05 and .01 include exact hits.
    assert race(F(1,10),F(15,100),F(1,10),20)==(True,20)
    assert race(F(11,100),F(11,100),F(11,100),1000) is None
    print(f'PASS: {masks} masks; {grids} finite priors/radii; {runs} race traces')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    check()
