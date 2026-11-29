"""Polynomial certificates for actual prime counts at both t and b when
T(t)=C(b). The variable z is 1/log b. All comparisons use rational arithmetic.
"""
from fractions import Fraction as F
from math import factorial

from check_defects import LOW_PI, HIGH_PI, LOW_SUM, HIGH_SUM
from check_normalized import add, exp_upper, mul, positive, scale


def minus(a,b):
    return add(a,scale(b,-1))


def compose(a,b):
    value=[0]
    for c in reversed(a):
        value=add([c],mul(b,value))
    return value


def check():
    z=[0,1]
    one=[1]
    cutoff=30
    def greater(a,b):
        positive(minus(a,b),cutoff)

    # 2r-r² = 2P(b)/b² - r/b, with 0 <= r <= 1 and b^-1 < z^6.
    assert sum(F(30)**i/factorial(i) for i in range(50))>30**6
    small=[0,F(1,2),F(3,8),F(7,16),F(2,5)]
    large=[0,F(1,2),F(3,8),F(7,16),F(11,10)]
    greater(minus(LOW_SUM,[0]*6+[1]),mul(small,minus([2],small)))
    greater(mul(large,minus([2],large)),HIGH_SUM)
    greater(one,large)
    # For s=1/log(t), use r+r²/2 <= -log(1-r)
    # <= r+r²/2+r³/[3(1-r)] and s=z/(1+z*log(1-r)).
    sl=[0,1,0,F(1,2),F(12,25)]
    su=[0,1,0,F(1,2),F(3,4)]
    log_lo=add(small,scale(mul(small,small),F(1,2)))
    denom=minus(one,large)
    log_hi_num=add(mul(denom,add(large,scale(mul(large,large),F(1,2)))),
                   scale(mul(large,large,large),F(1,3)))
    upper_denom=minus(denom,mul(z,log_hi_num))
    greater(upper_denom,[0])
    greater(z,mul(sl,minus(one,mul(z,log_lo))))
    greater(mul(su,upper_denom),mul(z,denom))
    # t/b >= 1-r_upper. Both endpoint logs exceed the range of the Axler bounds.
    greater(denom,[F(9,10)])
    at_lo=mul(denom,compose(LOW_PI,sl))
    at_hi=mul(minus(one,small),compose(HIGH_PI,su))
    # R is the number of primes in (t,b], and E=pi(t)+pi(b)-4(b-t).
    r_lo,r_hi=minus(LOW_PI,at_hi),minus(HIGH_PI,at_lo)
    e_lo,e_hi=minus(add(LOW_PI,at_lo),scale(large,4)),minus(add(HIGH_PI,at_hi),scale(small,4))
    greater(r_lo,[0])
    greater(e_lo,[0,0,0,F(15,8),5])
    greater([0,0,0,F(15,8),21],e_hi)
    greater(mul(e_lo,small),scale(mul(r_hi,r_hi),F(15,4)))
    greater(scale(mul(r_lo,r_lo),F(11,2)),mul(e_hi,large))
    # (w-1) E > 15 R / 4 at the nonprime endpoint.
    greater(mul([1,-1],e_lo),scale(mul(z,r_hi),F(15,4)))

    # At the prime endpoint use z=1/y, y=log p. The same cutoff applies.
    # t>0.9b, y<2w and exp(w)/(2w)^6 increases for w>=30.
    assert sum(F(30)**i/factorial(i) for i in range(51))>F(10,9)*60**6
    greater(mul(z,minus(one,[0]*6+[1]),LOW_SUM),mul([1,-2],HIGH_PI,HIGH_PI))
    greater(mul(LOW_PI,LOW_PI),mul(z,HIGH_SUM))
    return small,large,r_lo,r_hi,e_lo,e_hi


if __name__=="__main__":
    check()
    cutoff_b = 26 * 10**12
    assert exp_upper(F(30)) < cutoff_b < sum(F(31)**i/factorial(i) for i in range(81))
    minimum_e = cutoff_b * (F(15,8) + F(5,31)) // 31**3 + 1
    print(f"Any second triple solution requires E >= {minimum_e} and 4*E*t^2 > 15*R*k^2.")
