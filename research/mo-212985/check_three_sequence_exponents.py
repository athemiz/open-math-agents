"""Verify the finite exponent choices in the three-sequence counting argument."""

from fractions import Fraction as Q

from check_density import exception_bound


def check():
    target = Q(1333,2000)
    cutoffs = [Q(n,1000) for n in (0,99,125,165,215,265,320)]
    scales = [Q(17,30)+Q(1,100000),Q(27,50),Q(1,2),Q(9,20),Q(2,5),Q(8,25)]
    for i, theta in enumerate(scales):
        lo,hi=cutoffs[i:i+2]
        assert lo<hi and max(theta+hi,2*hi)<target<Q(2,3)
        if i:
            assert exception_bound(theta)-min(lo,theta)<target
    theta=Q(8,25)
    assert theta+Q(1,3)<target
    assert exception_bound(theta)-theta<Q(59,100)<target

    a,b,c,f=Q(2,1000),Q(5,1000),Q(20,1000),Q(20,100)
    saving=Q(1,1000)
    assert b>a and f<Q(212579,1000000)
    assert min(a,b,c-2*b,f/2-Q(7,2)*c-a)>saving


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run the checker with assertions enabled.')
    check()
    print('Verified six regular-cell ranges, the critical mesh, and the final saving.')
