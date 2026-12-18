// Exploratory enumeration for Window16.Coverage. C++17, libstdc++.
// An external replay, outside the Lean kernel. No stored leaf lists or LP.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <cstdint>
#include <limits>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#include <set>
#include <numeric>

namespace {
#ifndef RANKS
#define RANKS 15
#endif
constexpr int ranks = RANKS, gaps = ranks*(ranks-1)/2, capacity = 1500;
using Set = std::bitset<capacity>;
struct AP { int i, t, j; };
struct Block { AP a, b; };

// PacketRules.Ordered in both directions on each pair of endpoint triples.
bool ordered(AP a, AP b) {
    return a.i > b.i || a.j > b.j || a.t < b.t ||
           (a.t == b.t && a.i == b.i && a.j == b.j);
}

bool compatible(Block p, Block q) {
    if (p.a.i == q.a.i && p.a.t == q.a.t) return false;
    if (p.b.t == q.b.t && p.b.j == q.b.j) return false;
    for (AP a : {p.a,p.b}) for (AP b : {q.a,q.b})
        if (!ordered(a,b) || !ordered(b,a)) return false;
    return true;
}

struct Closure {
    int id[ranks][ranks], x[gaps], y[gaps], parent[gaps], count = 0;
    explicit Closure(int n) {
        for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
            id[i][j] = count;
            x[count] = i;
            y[count++] = j;
        }
    }
    int root(int a) {
        return parent[a] == a ? a : parent[a] = root(parent[a]);
    }
    bool join(int a, int b) {
        int c = root(a), d = root(b);
        if (c == d) return false;
        parent[c] = d;
        return true;
    }
    enum Result { nested, collision, unresolved };

    Result check(const Block *chosen, int depth) {
        for (int a=0; a<count; ++a) parent[a] = a;
        int first[ranks+1], last[ranks+1];
        for (int k=0; k<depth; ++k) {
            auto [a,b] = chosen[k];
            for (auto [i,t,j] : {a,b}) join(id[i][t],id[t][j]);
            first[k] = id[a.i][a.t];
            last[k] = id[b.t][b.j]; join(first[k],last[k]);
        }
        // A join strictly decreases the number of classes. Rebuild all
        // buckets on each pass. Stale buckets can only miss a new identity.
        int sums[gaps][gaps], halves[gaps];
        for (;;) {
            bool changed = false;
            int head[gaps], next[gaps];
            std::fill_n(head,count,-1);
            for (int a=0; a<count; ++a) {
                int c = root(a);
                for (int b=head[c]; b!=-1; b=next[b]) {
                    // Lexicographic order gives x[b] <= x[a]. Equal
                    // lengths force the two other endpoints to agree in order.
                    if (x[b] == x[a] || y[b] >= y[a]) return nested;
                    changed |= join(id[x[b]][x[a]],id[y[b]][y[a]]); // swap
                }
                next[a] = head[c];
                head[c] = a;
            }
            for (const int *cut : {first,last}) {
                bool seen[gaps] = {};
                for (int i=0; i<depth; ++i) {
                    int a = root(cut[i]);
                    if (seen[a]) return collision;
                    seen[a] = true;
                }
            }
            if (changed) continue;
            std::fill_n(halves,count,-1);
            for (int c=0; c<count; ++c) for (int j=x[c]+1; j<y[c]; ++j) {
                int a = root(id[x[c]][j]), b = root(id[j][y[c]]);
                if (a != b) continue;
                int &h = halves[root(c)];
                if (h == -1) h = a;
                else changed |= join(h,a); // half
            }
            if (changed) continue;
            for (int i=0; i<count; ++i) std::fill_n(sums[i],count,-1);
            for (int c=0; c<count; ++c) for (int j=x[c]+1; j<y[c]; ++j) {
                int a = root(id[x[c]][j]), b = root(id[j][y[c]]);
                int &h = sums[std::min(a,b)][std::max(a,b)];
                if (h == -1) h = c;
                else changed |= join(c,h); // add or cross
            }
            if (!changed) return unresolved;
        }
    }
};

// Work in positive adjacent gaps. Fraction-free elimination applies the
// same pivots to every step probe: equal residuals imply equal original
// steps on the row-equation kernel. A nonzero one-sign equation is
// impossible on positive gaps. Every division is checked at runtime.
struct ExactSpan {
    using Int = std::int64_t;
    using Vec = std::array<Int,ranks-1>;
    static void add(Vec &v, int a, int b, int sign) {
        for (int j=a;j<b;++j) v[j]+=sign;
    }
    static bool one_sign(const Vec& v) {
        bool p=false,m=false;
        for (Int a:v) {p |= a>0; m |= a<0;}
        return p!=m;
    }
    static Int update(Int p,Int a,Int b,Int c,Int d) {
        const __int128 z=__int128(p)*a-__int128(b)*c;
        if (z%d) throw std::logic_error("nonexact Bareiss division");
        const __int128 q=z/d;
        if(q<std::numeric_limits<Int>::min() || q>std::numeric_limits<Int>::max())
            throw std::overflow_error("Bareiss coefficient overflow");
        return static_cast<Int>(q);
    }
    static inline Vec last_steps[ranks+1];
    enum Result { pass, order, equal_step };
    static Result check(const Block* rows, int n, bool sign_cut) {
        std::array<Vec,4*(ranks+1)> eq{};
        Vec step[ranks+1]{};
        for(int i=0;i<n;++i) {
            const auto [a,b]=rows[i];
            add(step[i],a.i,a.t,1);
            int row=3*i;
            for(AP t:{a,b}) {
                auto &v=eq[row++];
                add(v,t.i,t.t,1);add(v,t.t,t.j,-1);
            }
            auto &v=eq[3*i+2];v=step[i];add(v,b.t,b.j,-1);
        }
        Int prev=1; int d=0;
        for(int j=0;j<ranks-1;++j) {
            int k=d;
            while(k<3*n && !eq[k][j]) ++k;
            if(k==3*n) continue;
            std::swap(eq[d],eq[k]);
            if(sign_cut && one_sign(eq[d])) return order;
            const Int p=eq[d][j];
            auto reduce=[&](Vec &r) {
                const Int b=r[j];
                // Do not skip a zero factor: all rows/probes share the scaling.
                for(int t=j+1;t<ranks-1;++t) r[t]=update(p,r[t],b,eq[d][t],prev);
                r[j]=0;
            };
            for(int i=d+1;i<3*n;++i) reduce(eq[i]);
            for(int i=0;i<n;++i) reduce(step[i]);
            prev=p;++d;
        }
        std::copy(step,step+n,last_steps);
        std::sort(step,step+n);
        return std::adjacent_find(step,step+n)!=step+n ? equal_step : pass;
    }
};

using Row=std::vector<int>;
struct Cut{int l,m,r,a,b;};
std::vector<Cut> cuts(const Row& p){
  std::vector<Cut> R;
  for(int i=0;i<(int)p.size();i++)for(int j=i+1;j<(int)p.size();j++)for(int k=j+1;k<(int)p.size();k++)
    R.push_back({p[i],p[j],p[k],j-i,k-i});
  return R;
}
bool fits(const std::vector<Cut>&p,const std::vector<Cut>&q){
  for(auto a:p)for(auto b:q){
    if(a.l<=b.l&&a.r<=b.r&&a.a*b.b<=b.a*a.b &&
       (a.m>b.m||(a.m==b.m&&(a.l<b.l||a.r<b.r||a.a*b.b<b.a*a.b))))return false;
    if(b.l<=a.l&&b.r<=a.r&&b.a*a.b<=a.a*b.b &&
       (b.m>a.m||(a.m==b.m&&(b.l<a.l||b.r<a.r||b.a*a.b<a.a*b.b))))return false;
  }
  return true;
}
struct Pattern{
 Row p;
 std::vector<Cut> base;
 std::vector<std::vector<Cut>> cand;
 Pattern(Row q,int n):p(q),base(cuts(q)){
   if(q.size()!=5) {cand.push_back(base);return;}
   for(int w=0;w<q.front();w++)for(int z=q.back()+1;z<n;z++){
     Row v=q; v.insert(v.begin(),w);v.push_back(z);cand.push_back(cuts(v));
   }
 }
};

double dump_p=0; std::minstd_rand dump_rng(1); bool span2=false, leafspan=false, survive=false; long long leaf_span_kills=0, leaf_crt_kills=0, leaf_own_kills=0, survivors=0; bool outer=false, count_supports=false, span=false, signs=false, own=false, crt=false;
long long node_cap=-1; long long own_cuts=0, crt_cuts=0; int only_n=-1,only_l=-1,only_h=-1,only_a=-1;
struct CapHit{};
long long span_calls=0, span_equal=0, span_order=0;
std::set<std::string> raw_conflicts, normalized_conflicts, reduced_conflicts, mirrors;
long long closure_nodes=0, color_nodes=0, color_pages=0;
std::array<long long,17> support_hist{};
std::string key(const Block *v,int n,bool compact){
 bool used[ranks]={}; int id[ranks], c=0;
 for(int k=0;k<n;k++)for(auto [a,b,d]:{v[k].a,v[k].b})used[a]=used[b]=used[d]=true;
 for(int j=0;j<ranks;j++)id[j]=compact? (used[j]?c++:-1):j;
 std::vector<std::string> rows;
 for(int k=0;k<n;k++){
  std::string s;
  for(auto [a,b,d]:{v[k].a,v[k].b})for(int x:{a,b,d})s+=char('A'+id[x]);
  rows.push_back(s);
 }
 std::sort(rows.begin(),rows.end());
 std::string out;
 for(auto &s:rows)out+=s;
 return out;
}
void log_conflict(Closure &c, const Block *v,int n){
 if (!count_supports) return;
 ++closure_nodes;
 raw_conflicts.insert(key(v,n,false));normalized_conflicts.insert(key(v,n,true));
 Block w[ranks+1];std::copy_n(v,n,w);
 for(int i=n-1;i>=0;--i){
  auto saved=w[i];
  std::move(w+i+1,w+n,w+i);
  if(c.check(w,n-1)!=Closure::unresolved) --n;
  else {std::move_backward(w+i,w+n-1,w+n);w[i]=saved;}
 }
 ++support_hist[n];
 std::string k=key(w,n,true); reduced_conflicts.insert(k);
 char top=*std::max_element(k.begin(),k.end());
 std::vector<std::string> mirror;
 for(size_t i=0;i<k.size();i+=6){
  std::string s=k.substr(i,6); std::reverse(s.begin(),s.end());
  for(char &d:s)d=char(top-(d-'A'));
  mirror.push_back(s);
 }
 std::sort(mirror.begin(),mirror.end());
 std::string reflected;
 for(const auto&s:mirror)reflected+=s;
 mirrors.insert(std::min(k,reflected));
}

// Ratio closure: if s*step_a == t*step_b is forced (gcd(s,t)=1), then a=t e, b=s e and
// the common multiples of a and b are spaced s*a = t*b. Rows record consecutive points.
bool crt2=false; long long crt2_cuts=0;
bool closureOK(const Row& pa,const Row& pb,int s,int t){
    // every A-point at an A-offset divisible by s from a shared point is a B-point at offset (d/s)*t
    for(int i0=0;i0<(int)pa.size();++i0){
        auto it=std::find(pb.begin(),pb.end(),pa[i0]); if(it==pb.end()) continue;
        int j0=it-pb.begin();
        for(int i=0;i<(int)pa.size();++i){
            int d=i-i0; if(d%s) continue;
            int jb=j0+d/s*t;
            if(jb>=0 && jb<(int)pb.size()){ if(pb[jb]!=pa[i]) return false; }
            else if(jb<0){ if(pa[i]>=pb.front()) return false; }
            else { if(pa[i]<=pb.back()) return false; }
        }
    }
    return true;
}
bool ratioClash(const Row& pa,const Row& pb,const ExactSpan::Vec& va,const ExactSpan::Vec& vb){
    for(int s=1;s<=6;++s) for(int t=1;t<=6;++t){
        if(s==t || std::gcd(s,t)!=1) continue;
        bool prop=true; bool nz=false;
        for(int k=0;k<ranks-1;++k){ if(s*va[k]!=t*vb[k]){prop=false;break;} nz|=vb[k]!=0; }
        if(!prop || !nz) continue;
        if(!closureOK(pa,pb,s,t) || !closureOK(pb,pa,t,s)) return true;
    }
    return false;
}
bool extendedCompatible(const Pattern&a,const Pattern&b){
    for(const auto& ca:a.cand)for(const auto& cb:b.cand)if(fits(ca,cb))return true;
    return false;
}
Row points(Block p){
    if(p.a.i==p.b.i)return {p.a.i,p.a.t,p.a.j};
    if(p.a.t==p.b.i)return {p.a.i,p.a.t,p.b.t,p.b.j};
    if(p.a.j==p.b.i)return {p.a.i,p.a.t,p.a.j,p.b.t,p.b.j};
    throw std::runtime_error("bad shape");
}
struct Search {
    Closure closure;
    int target;
    std::vector<Block> blocks;
    Set adj[capacity];
    Block chosen[ranks+1];
    long long totals[3] = {};
    long long nodes=0,edges=0;

    // The three alternatives of Shape. The aligned anchor at H-1
    // cannot be the first middle rank of any remaining label.
    int N_,L_,H_; bool al_;
    std::vector<std::vector<int>> pts;
    Set midmask[ranks];
    std::vector<int> midcount;
    bool ownClash(const Set& remaining,int depth){
        int cov[ranks]={};
        for(int k=0;k<depth;++k) for(int r:points(chosen[k])) if(r>=L_&&r<H_) ++cov[r];
        int left=target-depth, deficit=0;
        for(int m=L_;m<H_;++m){
            int req=(al_&&m==H_-1)?1:2;
            int need=req-cov[m]; if(need<=0) continue;
            if(need>left) return true;
            if((int)(remaining&midmask[m]).count()<need) return true;
            deficit+=need;
        }
        if(deficit>3*left) return true;
        return false;
    }
    bool crtClash(int depth){
        // uses ExactSpan::last_steps from the most recent check on chosen[0..depth)
        using Vec=ExactSpan::Vec;
        auto zero=[](const Vec&v){for(auto a:v) if(a) return false; return true;};
        for(int A=0;A<depth;++A) for(int B=0;B<depth;++B) if(A!=B){
            const Vec& va=ExactSpan::last_steps[A]; const Vec& vb=ExactSpan::last_steps[B];
            if(zero(vb)) continue;
            for(int p=2;p<=6;++p){
                bool prop=true;
                for(int t=0;t<ranks-1;++t) if(va[t]!=p*vb[t]) {prop=false;break;}
                if(!prop) continue;
                // a = p b forced: every multiple of a is a multiple of b.
                auto pa=points(chosen[A]), pb=points(chosen[B]);
                if(pa.front()>pb.front() || pa.back()<pb.back()) return true;
                std::vector<int> ma,mb;
                for(int r:pa) if(r>=L_&&r<H_) ma.push_back(r);
                for(int r:pb) if(r>=L_&&r<H_) mb.push_back(r);
                int prev=-1;
                for(int r:ma){
                    auto it=std::find(mb.begin(),mb.end(),r);
                    if(it==mb.end()) return true;
                    int pos=it-mb.begin();
                    if(prev>=0 && pos-prev!=p) return true;
                    prev=pos;
                }
            }
        }
        return false;
    }
    Search(int n, int L, int H, bool aligned, bool reverse) :
        closure(n), target(aligned ? n : n+1) {
        N_=n;L_=L;H_=H;al_=aligned;
        for (int i=0; i<L; ++i) for (int j=H; j<n; ++j)
        for (int u=L; u<H; ++u) {
            if (aligned && u==H-1) continue;
            blocks.push_back({{i,u,j},{i,u,j}});
            for (int v=u+1; v<H; ++v) {
                blocks.push_back({{i,u,v},{u,v,j}});
                if (i>0 && j+1<n) for (int t=u+1; t<v; ++t)
                    for (int s=t; s==t; ++s) blocks.push_back({{i,u,t},{s,v,j}});
            }
        }
        if (blocks.size()>capacity) throw std::runtime_error("vertex capacity");
        if (reverse) std::reverse(blocks.begin(),blocks.end());
        for(size_t b=0;b<blocks.size();++b){ pts.push_back(points(blocks[b])); for(int r:pts.back()) if(r>=L&&r<H) midmask[r].set(b);}
        std::vector<Pattern> menu;
        for(auto b:blocks)menu.emplace_back(points(b),n);
        Set all;
        for (size_t i=0; i<blocks.size(); ++i) {
            all.set(i);
            for (size_t j=0; j<blocks.size(); ++j)
                if (compatible(blocks[i],blocks[j]) && fits(menu[i].base,menu[j].base) &&
                    (!outer || extendedCompatible(menu[i],menu[j]))) {adj[i].set(j);++edges;}
        }
        visit(all,0);
    }

    void visit(Set remaining, int depth) {
        ++nodes;
        if (node_cap>0 && nodes>node_cap) throw CapHit{};
        if (depth == target) {
            auto result = closure.check(chosen,depth);
            ++totals[result];
            if(result!=Closure::unresolved) log_conflict(closure,chosen,depth);
            if (result == Closure::unresolved) {
                if(leafspan && span){
                    auto r2=ExactSpan::check(chosen,depth,signs);
                    if(r2!=ExactSpan::pass){++leaf_span_kills;return;}
                    if(crt && crtClash(depth)){++leaf_crt_kills;return;}
                    if(crt2){ for(int A=0;A<depth;++A) for(int B=A+1;B<depth;++B)
                        if(ratioClash(points(chosen[A]),points(chosen[B]),ExactSpan::last_steps[A],ExactSpan::last_steps[B])) {++leaf_crt_kills;return;} }
                }
                if(own){ Set none; if(ownClash(none,depth)){++leaf_own_kills;return;} }
                if(survive){
                    ++survivors; std::cout<<"SURV "<<N_<<' '<<L_<<' '<<H_<<' '<<int(al_)<<" :";
                    for (int k=0; k<depth; ++k) for (auto [i,t,j] : {chosen[k].a,chosen[k].b}) std::cout<<' '<<i<<','<<t<<','<<j;
                    std::cout<<std::endl; return;
                }
                for (int k=0; k<depth; ++k) {
                    for (auto [i,t,j] : {chosen[k].a,chosen[k].b})
                        std::cerr << '(' << i << ',' << t << ',' << j << ')';
                    std::cerr << ' ';
                }
                throw std::runtime_error("unresolved packet");
            }
            return;
        }
        // Each color class is independent. Every prefix of order uses
        // at most its last color, hence bounds the remaining clique size.
        int colors = 0, size = 0, order[capacity], color[capacity];
        Set uncolored = remaining;
        while (uncolored.any()) {
            ++colors;
            Set available = uncolored;
            while (available.any()) {
                int i = available._Find_first();
                uncolored.reset(i);
                available.reset(i);
                available &= ~adj[i];
                color[size] = colors;
                order[size++] = i;
            }
        }
        if (size==0 || depth+color[size-1]<target) {++color_nodes;return;}
        if (depth>=4 && closure.check(chosen,depth)!=Closure::unresolved) {log_conflict(closure,chosen,depth);return;}
        if(span && depth>=((crt||span2)?2:3)) {
            ++span_calls;
            auto result=ExactSpan::check(chosen,depth,signs);
            if(result==ExactSpan::equal_step) {++span_equal;return;}
            if(result==ExactSpan::order) {
                if(span_order++==0) {
                    std::cerr<<"sign witness";
                    for(int k=0;k<depth;++k) for(AP a:{chosen[k].a,chosen[k].b})
                        std::cerr<<' '<<a.i<<','<<a.t<<','<<a.j;
                    std::cerr<<'\n';
                }
                return;
            }
        }
        if(crt && span && depth>=2 && crtClash(depth)) {++crt_cuts;return;}
        if(crt2 && span && depth>=2){
            for(int A=0;A<depth;++A) for(int B=A+1;B<depth;++B)
                if(ratioClash(points(chosen[A]),points(chosen[B]),ExactSpan::last_steps[A],ExactSpan::last_steps[B])) {++crt2_cuts;return;}
        }
        if(own && ownClash(remaining,depth)) {++own_cuts;return;}
        if(dump_p>0 && depth>=6 && dump_rng()<dump_p*dump_rng.max()){
            std::cout<<"SURV "<<N_<<' '<<L_<<' '<<H_<<' '<<int(al_)<<" "<<depth<<":";
            for (int k=0; k<depth; ++k) for (auto [i,t,j] : {chosen[k].a,chosen[k].b}) std::cout<<' '<<i<<','<<t<<','<<j;
            std::cout<<'\n';
        }
        while (size>0) {
            --size;
            if (depth+color[size]<target) {++color_pages;return;}
            // Branch by the last vertex in the remaining prefix.
            int i = order[size];
            chosen[depth] = blocks[i];
            remaining.reset(i);
            visit(remaining & adj[i],depth+1);
        }
    }
};

void controls() {
    // Three actual APs in the increasing list 0,1,2,4,6,7,12 have
    // distinct gaps 2,5,3. The rectangle below forces a repeated gap.
    Block possible[] = {{{0,2,3},{0,2,3}},{{2,5,6},{2,5,6}},{{1,3,5},{1,3,5}}};
    Block rectangle[] = {{{0,4,10},{0,4,10}},{{0,5,11},{0,5,11}},
                         {{1,5,10},{1,5,10}},{{1,6,11},{1,6,11}}};
    if (Closure(7).check(possible,3) != Closure::unresolved ||
        Closure(13).check(rectangle,4) != Closure::collision)
        throw std::runtime_error("gap control failed");
    if(ExactSpan::check(possible,3,true)!=ExactSpan::pass ||
       ExactSpan::check(rectangle,4,false)!=ExactSpan::equal_step)
        throw std::runtime_error("span positive/negative control failed");
    // Positive geometry controls: same step across each row's endpoints,
    // distinct steps between rows. Also test relabeling by rank reflection.
    std::minstd_rand rng(650);
    for(int trial=0;trial<5000;++trial) {
        int x[ranks]={};
        for(int j=1;j<ranks;++j) x[j]=x[j-1]+1+rng()%5;
        std::vector<AP> groups[80];
        for(int i=0;i<ranks;++i) for(int t=i+1;t<ranks;++t)
        for(int j=t+1;j<ranks;++j) if(x[j]-x[t]==x[t]-x[i])
            groups[x[t]-x[i]].push_back({i,t,j});
        Block rows[ranks+1]{}, mirror[ranks+1]{};
        int n=0;
        for(auto& g:groups) if(!g.empty() && n<ranks+1) {
            auto a=g[rng()%g.size()], b=g[rng()%g.size()];
            rows[n]={a,b};
            auto flip=[](AP t) {return AP{ranks-1-t.j,ranks-1-t.t,ranks-1-t.i};};
            mirror[n++]={flip(b),flip(a)};
        }
        if(ExactSpan::check(rows,n,true)!=ExactSpan::pass ||
           ExactSpan::check(mirror,n,true)!=ExactSpan::pass)
            throw std::runtime_error("realizable distinct-step control rejected");
    }
}
} // namespace

int main(int argc, char **argv) {
    bool reverse = false;
    int lo = 14, hi = 15;
    for (int i=1; i<argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--reverse") reverse = true;
        else if (arg == "--outer") outer=true;
        else if (arg == "--span") span=true;
        else if (arg == "--signs") span=signs=true;
        else if (arg == "--supports") count_supports=true;
        else if (arg == "--14") lo = hi = 14;
        else if (arg == "--15") lo = hi = 15;
        else if (arg == "--controls") { controls(); return 0; }
        else if (arg == "--own") own=true;
        else if (arg == "--span2") span2=true;
        else if (arg == "--leafspan") leafspan=true;
        else if (arg == "--dump") dump_p=std::stod(argv[++i]);
        else if (arg == "--survive") survive=true;
        else if (arg == "--crt2") {crt2=true;span=true;span2=true;}
        else if (arg == "--crt") {crt=true;span=true;}
        else if (arg == "--cap") node_cap=std::stoll(argv[++i]);
        else if (arg == "--profile") {only_n=std::stoi(argv[++i]);only_l=std::stoi(argv[++i]);only_h=std::stoi(argv[++i]);only_a=std::stoi(argv[++i]);lo=hi=only_n;}
        else return 2;
    }
    controls();
    long long sums[3] = {};
    int profiles = 0;
    for (int n=lo; n<=hi; ++n) for (int l=1; l<n-1; ++l)
    for (int h=l+1; h<n; ++h) for (bool aligned : {false,true}) {
        if (l*(h-l-(aligned?1:0))<(aligned?n:n+1) || (h-l)*(n-h)<(aligned?n:n+1)) continue;
        if (only_n>=0 && (l!=only_l||h!=only_h||(int)aligned!=only_a)) continue;
        std::cerr << "profile " << n << ' ' << l << ' ' << h << ' ' << aligned << '\n';
        long long before_own=own_cuts, before_crt=crt_cuts, before_crt2=crt2_cuts;
        try { Search search(n,l,h,aligned,reverse);
        ++profiles;
        for (int i=0; i<3; ++i) sums[i] += search.totals[i];
        std::cout << n << ' ' << l << ' ' << h << ' ' << aligned << ' '
                  << search.totals[0] << ' ' << search.totals[1] << ' ' << search.edges/2 << ' ' << search.nodes
                  << " own=" << own_cuts-before_own << " crt=" << crt_cuts-before_crt << " crt2=" << crt2_cuts-before_crt2 << " leafspan=" << leaf_span_kills << " leafcrt=" << leaf_crt_kills << " leafown=" << leaf_own_kills << " surv=" << survivors << std::endl;
        } catch (CapHit&) { std::cout << n << ' ' << l << ' ' << h << ' ' << aligned << " CAP " << node_cap << std::endl; ++profiles; }
    }
    std::cout << "profiles=" << profiles << " nested=" << sums[0]
              << " collisions=" << sums[1] << " unresolved=" << sums[2] << '\n';
    const int expected = (lo <= 14 && 14 <= hi ? 37 : 0) + (lo <= 15 && 15 <= hi ? 48 : 0);
if (count_supports) {
 std::cerr<<"cuts "<<closure_nodes<<" raw "<<raw_conflicts.size()<<" normalized "<<normalized_conflicts.size()<<" minimized "<<reduced_conflicts.size()
 <<" mirrored "<<mirrors.size()<<" color_terminations "<<color_nodes<<" color_prefixes "<<color_pages<<'\n';
 for(int i=0;i<17;i++)if(support_hist[i])std::cerr<<i<<":"<<support_hist[i]<<" ";
 std::cerr<<'\n';
 }
    if(span) std::cerr << "exact span calls=" << span_calls << " equal=" << span_equal << " order=" << span_order << '\n';
    return profiles == expected && sums[2] == 0 ? 0 : 1;
}
