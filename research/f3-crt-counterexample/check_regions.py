"""Exhaustive control on integer grids for the two geometric partitions.

This is a regression check. The written proofs handle arbitrary real cuts.
"""

def check():
    trials = 0
    for n in range(2,250):
        for d in range(1,n):
            for first in range(1,d+1):
                trials += 1
                T = range(first,3*n,d)
                a = (n-first)//d+1
                b = (2*n-first)//d
                if not 0 < a <= b < len(T)-1:
                    raise ArithmeticError(('neighbors',n,d,first))
                if b > a:
                    if not 2*T[a] <= 3*n < 2*T[b]:
                        raise ArithmeticError(('halves',n,d,first))
                    h = (3*n - 2*first)//(2*d)
                    for count, i, sign in [(h-a+1,h,1),(b-h,h+1,-1)]:
                        if count >= 2:
                            if not (a <= i-sign <= b and a <= i+sign <= b and
                                    (2*T[i-sign] <= 3*n) == (sign == 1) and
                                    (2*T[i+sign] <= 3*n) == (sign == -1)):
                                raise ArithmeticError(('second triple',n,d,first))
                if len(T) <= 4:
                    if b > a:
                        if not (b == a+1 and 3*T[0] <= 2*n and 3*T[-1] >= 7*n
                                and 3*T[a] <= 4*n and 3*T[b] >= 5*n):
                            raise ArithmeticError(('four',n,d,first))
                    elif 3*T[a] <= 4*n or 3*T[a] >= 5*n:
                        if not (3*T[a-1] > 2*n or 3*T[a+1] < 7*n):
                            raise ArithmeticError(('inner',n,d,first))
                else:
                    i = (3*n - 2*first+d)//(2*d)
                    if not (2 <= i <= len(T)-3 and 2*T[i-1] < 3*n < 2*T[i+1]):
                        raise ArithmeticError(('five',n,d,first))
    print(f'{trials:,} progressions checked on grids with scales 2 through 249')

if __name__ == '__main__':
    check()
