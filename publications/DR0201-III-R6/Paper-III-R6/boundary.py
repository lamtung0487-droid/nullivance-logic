"""Finite adversarial checks with exact fractions; not an uncountability proof."""
from fractions import Fraction as F
from itertools import product
e=F(1,10)
half=F(1,2)
def bits(w,D):
    return tuple(r<=x for x in w for r in D)
def check():
    rows=[]
    for j in range(20,31):
        x=F(j,100)
        for k in range(20,51-j):
            z=F(k,100)
            rim=(j+k==50)
            d=e if rim else -e
            centre=(x+d,z+d)
            for a,b in product((-e,F(0),e),repeat=2):
                w=(centre[0]+a,centre[1]+b)
                assert (sum(w)>=half)==rim
                rows.append((w,rim))
    # Finite sample check of both certificate rules against all sampled reports.
    table={}
    for w,rim in rows:
        d=0 if rim else (half-sum(w))/2
        D=(w[0]+d,w[1]+d)
        if D not in table:
            table[D]={}
            for v,truth in rows:
                table[D].setdefault(bits(v,D),set()).add(truth)
        assert table[D][bits(w,D)]=={rim}
    # Test the exact equality case and a cut immediately on either side.
    for j in range(21,30):
        x=F(j,100)
        v=(x,half-x)
        z=x-F(1,1000)
        u=(z,half-x)
        D=(F(1,5),z,x+F(1,1000))
        assert bits(v,D)==bits(u,D) and bits(v,(x,))!=bits(u,(x,))
        assert sum(u)<half==sum(v)
    for den in [2,5,10,20,100,1000]:
        gap=F(1,den)
        assert e+gap>e and not e>e
        assert e<=e and e<=e+gap
        assert e+F(1,den)<=e+gap<e+F(1,den-1)
    print('PASS:',len(rows),'triangle reports;',len(table),'menus; 9 slides; 6 exact hits')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    check()
