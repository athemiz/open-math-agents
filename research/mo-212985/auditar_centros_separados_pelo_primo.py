from math import gcd,isqrt


def prime(p):
    return p>1 and all(p%q for q in range(2,isqrt(p)+1))


def square(n):
    return isqrt(n)**2==n


def check():
    cases=0
    norms=0
    for p in range(3,501,2):
        if not prime(p):
            continue
        for i in range(1,(p-1)//2):
            for j in range(1,(p-1)//2):
                a,b=i*(p-i),(j+1)*(p+j+1)
                x,z=i*(p+j+1),(j+1)*(p-i)
                g=gcd(x,z)
                cap=i+j+1
                assert g==gcd(i*(p-i),cap)
                cases+=1
                if square(a*b):
                    norms+=1
                    u,v=isqrt(x//g),isqrt(z//g)
                    assert u*u*g==x and v*v*g==z and gcd(u,v)==1
                    assert u*u+v*v==p*(cap//g) and p%4==1 and (cap//g)%4!=0
                    assert all((cap//g)%ell for ell in range(3,cap+1,4) if prime(ell))
                if i<j:
                    assert not square(a*j*(p-j))
                    if 4*j*(p+j)<p*p:
                        assert not square(i*(p+i)*j*(p+j))
    assert 7*4*8*19==4*28*38 and 9*2*10*21==4*45*21
    print(cases,"gcd identities and",norms,"primitive sums of squares")

if __name__=="__main__":
    check()
