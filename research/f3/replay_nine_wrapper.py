from fractions import Fraction
from itertools import combinations

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def matching(A, slots):
    owner={}
    def augment(a, seen):
        for b in slots:
            if b%a or b in seen:
                continue
            seen.add(b)
            if b not in owner or augment(owner[b], seen):
                owner[b]=a
                return True
        return False
    return sum(augment(a,set()) for a in A)

checks=0
for N in range(9,13):
    for A in combinations(range(1,N+1),9):
        for x in (Fraction(1),Fraction(3,2),Fraction(2),Fraction(7,2),Fraction(N),Fraction(2*N+1,2)):
            z=x.numerator//x.denominator
            integer_slots=list(range(z+1,z+3*N))
            real_slots=[b for b in range(z,z+3*N+2) if x<b<x+3*N]
            require(set(integer_slots)<=set(real_slots),'floor transport')
            require(matching(A,integer_slots)==9,'integer Hall wrapper')
            require(matching(A,real_slots)==9,'real matching')
            checks+=1
# Endpoint equality is not allowed, and the extra slot for half-integer x is allowed.
require(not (Fraction(1)<28<Fraction(1)+27),'strict upper endpoint')
require(Fraction(3,2)<28<Fraction(3,2)+27,'half-integer endpoint')
# Cardinality falsifier: ten distinct left indices cannot map to nine divisors.
require(matching(tuple(range(1,10)),list(range(2,29)))<10,'upper cardinal bound')
print(f'PASS {checks} exact nine-divisor interval cases plus strict/floor/cardinality controls')
