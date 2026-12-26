"""Adversarial finite regression for the restricted-rim theorem. Integer hundredths."""
from itertools import product

def subsets(X):
    return [set(i for i,b in zip(X,mask) if b) for mask in product([0,1],repeat=len(X))]

def record(u,v,D):
    return tuple((u>=q,v>=q) for q in D)

def scan(u,v,F,start,end):
    for j in range(start,end):
        q=F[j]
        if (u>=q)==(v>=50-q):
            return j,u>=q
    return None

def check():
    values=[22,24,25,26,28]
    menus=subsets(values)
    # Only corners (zero reported intensities) needed to refute any menu missing a cut.
    below=[(a,b) for a in range(20,30) for b in range(20,50-a)]
    for D in menus:
        neg={record(a,b,D) for a,b in below}
        for E in menus:
            works=all(record(x,50-x,D) not in neg for x in E)
            assert works==((E|{50-x for x in E})<=D)
    F=[25,22,24,26,28]+[i/2 for i in range(41,60,2)]
    checks=0
    for a,b in below+[(x,50-x) for x in values]:
        for i,j in product([0,10,20],repeat=2):
            rim=a+b==50
            u,v=(a+i,b+j) if rim else (a-i,b-j)
            ans=scan(u,v,F,0,len(F))
            assert ans and ans[1]==rim
            for k in range(len(F)+1):
                first=scan(u,v,F,0,k)
                assert (first or scan(u,v,F,k,len(F)))==ans
                assert (first is None)==(k<=ans[0])
                checks+=1
    assert scan(23,27,F,0,len(F)) is None
    assert scan(24,25,[23]*7,0,7) is None
    assert scan(23,27,[23],0,1)==(0,True)
    print('PASS:',len(menus)**2,'menu-prior pairs;',checks,'window splits; 3 boundary controls')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    check()
