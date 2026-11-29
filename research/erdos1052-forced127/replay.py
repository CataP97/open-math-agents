"""Check the finite terminal table and the exact rational charge margins."""
from fractions import Fraction as Q
from math import isqrt
import json


def prime(r):
    return r>1 and all(r%d for d in range(2,isqrt(r)+1))


def odd_part(n):
    while n%2==0:
        n//=2
    return n


places={53:Q(281,10000),71:Q(21,1000),107:Q(3,125),191:Q(1,125),281:Q(27,5000)}
for r,cap in places.items():
    assert prime(r) and not prime(2*r-1)
    assert Q(1,r+1)+Q(2,4*r-2)<=cap
banned={7,17,23,31,47,67,83,331,661}
leaves=[r for r in range(53,301) if r not in banned and prime(r) and 34263%odd_part(r+1)==0]
assert leaves==[53,71,107,127,191,281]
assert [r for r in leaves if (r+1)%47==0]==[281]
assert Q(2,374)<=Q(27,5000)
assert Q(2,250)==Q(1,125)
assert Q(4,125)+max(Q(41,10000),Q(1,200))==Q(37,1000)
maximum=Q(37,1000)+Q(27,5000)+Q(1,1024)+Q(1,10000)
minimum=1-Q(2**15,34263)*(1+Q(1,2**40))
assert maximum<minimum
print(json.dumps({"small_terminals":leaves,"upper":str(maximum),
                  "lower":str(minimum),"margin":str(minimum-maximum)},indent=2))
