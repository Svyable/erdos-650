"""Independent exact integer replay; no test serves as a proof premise."""
from itertools import combinations
from random import Random

def check(ok, detail):
    if not ok:
        raise AssertionError(detail)

def frame(S, N, k):
    G = {z for z in range(k+1, k+3*N) if any(z%a==0 for a in S)}
    L = {z for z in G if z<=k+N}
    M = {z for z in G if k+N<z<=k+2*N}
    R = G-L-M
    E = {(c-a,c) for a in S for c in [((k+N)//a+1)*a]}
    F = {(c-a,c) for a in S for c in [((k+2*N)//a+1)*a]}
    check(len(E)==len(F)==len(S), (S,N,k,"gap recovery"))
    check(E <= {(w,t) for w in L for t in M}, (S,N,k,"E"))
    check(F <= {(t,z) for t in M for z in R}, (S,N,k,"F"))
    check(all(2*t-w in G for w,t in E), (S,N,k,"successor"))
    check(all(2*t-z in G for t,z in F), (S,N,k,"predecessor"))
    check(all((t,2*t-w) in F for w,t in E if 2*t-w in R), (S,N,k,"forward"))
    check(all((2*t-z,t) in E for t,z in F if 2*t-z in L), (S,N,k,"backward"))
    if len(E)==len(L)*len(M) and len(M)>=len(R):
        check(len(F)<=(len(M)-1)*(len(R)-1)+1+(len(M)==len(R)),(S,N,k,"left saturation"))
    if len(F)==len(M)*len(R) and len(M)>=len(L):
        check(len(E)<=(len(L)-1)*(len(M)-1)+1+(len(M)==len(L)),(S,N,k,"right saturation"))
    if len(S)==12:
        check(len(G)>=12,(S,N,k,"regular twelve"))
    return len(G)

def main():
    count=0
    for N in range(1,10):
        for k in range(0,2*N+1):
            for mask in range(1,1<<N):
                S=[a for a in range(1,N+1) if mask>>(a-1)&1]
                if N in S and k%N==0: continue
                frame(S,N,k)
                count+=1
    rng=Random(65012)
    random_count=0
    while random_count<1500:
        N=rng.randrange(12,100)
        S=rng.sample(range(1,N+1),12)
        k=rng.randrange(0,10000)
        if N in S and k%N==0: continue
        frame(S,N,k)
        random_count+=1
    # Removing gap uniqueness genuinely admits the balanced abstract frame.
    L={0,2,4}; M={5,6,7,8,9}; R={10,12,14}; G=L|M|R
    E={(0,t) for t in (5,6,7)}|{(2,t) for t in (5,6,7,8)}|{(4,t) for t in M}
    F={(t,14) for t in (7,8,9)}|{(t,12) for t in (6,7,8,9)}|{(t,10) for t in M}
    check(len(E)==len(F)==12,"balanced control size")
    check(max(L)<min(M) and max(M)<min(R),"balanced control order")
    check(all(2*t-w in G for w,t in E),"balanced control succ")
    check(all(2*t-z in G for t,z in F),"balanced control pred")
    check(all((t,2*t-w) in F for w,t in E if 2*t-w in R),"balanced control forward")
    check(all((2*t-z,t) in E for t,z in F if 2*t-z in L),"balanced control backward")
    check(len({t-w for w,t in E})==len({z-t for t,z in F})==7,"gap uniqueness deletion")
    # Exceptional endpoint: N=2,k=2,a=2; successor 8 is outside (2,8).
    check(2*6-4==8 and not 2<8<8,"aligned endpoint control")
    print("PASS",count,"regular exhaustive frames;",random_count,"twelve-label frames; two negative controls")

if __name__=="__main__":
    main()

