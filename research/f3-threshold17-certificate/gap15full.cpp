// Exploratory enumeration for Window16.Coverage. C++17, libstdc++.
// An external replay, outside the Lean kernel. No stored leaf lists or LP.
#include <algorithm>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int ranks = 15, gaps = ranks*(ranks-1)/2, capacity = 1500;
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

struct Search {
    Closure closure;
    int target;
    std::vector<Block> blocks;
    Set adj[capacity];
    Block chosen[ranks+1];
    long long totals[3] = {};

    // The three alternatives of Shape. The aligned anchor at H-1
    // cannot be the first middle rank of any remaining label.
    Search(int n, int L, int H, bool aligned, bool reverse) :
        closure(n), target(aligned ? n : n+1) {
        for (int i=0; i<L; ++i) for (int j=H; j<n; ++j)
        for (int u=L; u<H; ++u) {
            if (aligned && u==H-1) continue;
            blocks.push_back({{i,u,j},{i,u,j}});
            for (int v=u+1; v<H; ++v) {
                blocks.push_back({{i,u,v},{u,v,j}});
                if (i>0 && j+1<n) for (int t=u+1; t<v; ++t)
                    for (int s=t; s<v; ++s) blocks.push_back({{i,u,t},{s,v,j}});
            }
        }
        if (blocks.size()>capacity) throw std::runtime_error("vertex capacity");
        if (reverse) std::reverse(blocks.begin(),blocks.end());
        Set all;
        for (size_t i=0; i<blocks.size(); ++i) {
            all.set(i);
            for (size_t j=0; j<blocks.size(); ++j)
                if (compatible(blocks[i],blocks[j])) adj[i].set(j);
        }
        visit(all,0);
    }

    void visit(Set remaining, int depth) {
        if (depth == target) {
            auto result = closure.check(chosen,depth);
            ++totals[result];
            if (result == Closure::unresolved) {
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
        if (size==0 || depth+color[size-1]<target) return;
        if (depth>=4 && closure.check(chosen,depth)!=Closure::unresolved) return;
        while (size>0) {
            --size;
            if (depth+color[size]<target) return;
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
}
} // namespace

int main(int argc, char **argv) {
    bool reverse = false;
    int lo = 14, hi = 15;
    for (int i=1; i<argc; ++i) {
        std::string arg(argv[i]);
        if (arg == "--reverse") reverse = true;
        else if (arg == "--14") lo = hi = 14;
        else if (arg == "--15") lo = hi = 15;
        else if (arg == "--controls") { controls(); return 0; }
        else return 2;
    }
    controls();
    long long sums[3] = {};
    int profiles = 0;
    for (int n=lo; n<=hi; ++n) for (int l=1; l<n-1; ++l)
    for (int h=l+1; h<n; ++h) for (bool aligned : {false,true}) {
        if (l*(h-l-(aligned?1:0))<(aligned?n:n+1) || (h-l)*(n-h)<(aligned?n:n+1)) continue;
        std::cerr << "profile " << n << ' ' << l << ' ' << h << ' ' << aligned << '\n';
        Search search(n,l,h,aligned,reverse);
        ++profiles;
        for (int i=0; i<3; ++i) sums[i] += search.totals[i];
        std::cout << n << ' ' << l << ' ' << h << ' ' << aligned << ' '
                  << search.totals[0] << ' ' << search.totals[1] << '\n';
    }
    std::cout << "profiles=" << profiles << " nested=" << sums[0]
              << " collisions=" << sums[1] << " unresolved=" << sums[2] << '\n';
    const int expected = (lo <= 14 && 14 <= hi ? 37 : 0) + (lo <= 15 && 15 <= hi ? 48 : 0);
    return profiles == expected && sums[2] == 0 ? 0 : 1;
}

