from deficits import *
def jac(a,n):
    a%=n;z=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):z=-z
        a,n=n,a
        if n%4==3 and a%4==3:z=-z
        a%=n
    return z if n==1 else 0
for F,(W,s) in zip(d['groups'],[(5*m-2,-1),(5*m+2,1)]):
    D,N=data(F);R=W//D;num=(3*(m+s)-N*R)//D
    for X,Z in [(W,3*(m+s)),(R,num)]:
        print('numeric odd rank computed from derivative',s,(X*Z-X+1+2*(1-jac(Z,X)))%8)
