from replay import rows

def frontier(L,M,R,goal1=13,goal2=13):
    curr={(0,0,(0,)*12)}
    sizes=[len(curr)]
    for t,pool in enumerate(rows(L,M,R)):
        next=set();rem=M-t-1
        for e,f,F in curr:
            for row,l,r,_,_ in pool:
                u,v=e+l,f+r
                if not (u<=goal1<=u+L*rem and v<=goal2<=v+R*rem):continue
                if any(z<=F[i] for i,_,z in row):continue
                if rem==0:
                    next.add((u,v,(0,)*12))
                    continue
                FF=list(F)
                for i,_,z in row:
                    # A point with first index i dominates candidates with first index <=i.
                    for j in range(i+1):
                        FF[j]=max(FF[j],z)
                next.add((u,v,tuple(FF)))
        curr=next
        sizes.append(len(curr))
    return sizes
if __name__ == '__main__':
    expected={
        (3,6,3): [1,165,783,631,470,223,0],
        (3,5,4): [1,164,682,539,342,1],
        (4,4,4): [1,295,323,201,1],
    }
    for profile,want in expected.items():
        got=frontier(*profile)
        if got != want:
            raise RuntimeError((profile,got,want))
        print(profile,got)
