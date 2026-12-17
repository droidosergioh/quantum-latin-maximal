// Necessary support conditions for a pair of maximal orthogonal
// quantum Latin squares at order 8.  C++17, no external libraries.
// g++ -O3 -std=c++17 obstruction8.cpp -o obstruction8
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using namespace std;
namespace {
constexpr int n=8, m=n-1, all=(1<<n)-1, sub=(1<<m)-1;
int wt(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
using Word=uint16_t;                     // two masks of length 8
int x(Word w) {return w&all;}
int y(Word w) {return w>>n;}
Word word(int a,int b) {return a|(b<<n);}
int bit(Word w,int j) {return ((x(w)>>j)&1)+2*((y(w)>>j)&1);}
bool clash(Word a,Word b) {
    return wt(x(a)&x(b))==1 || wt(y(a)&y(b))==1;
}
using Pattern=array<Word,m>;
using Line=array<Word,n>;
vector<Word> words(int size) {
    vector<Word> result;
    for(int a=0;a<(1<<size);++a) if(wt(a)>=2)
        for(int b=0;b<(1<<size);++b) if(wt(b)>=2 && !(a&b))
            result.push_back(word(a,b));
    return result;
}
template<size_t M> array<Word,M> transpose(const array<Word,M>& p) {
    array<Word,M> q{};
    for(size_t i=0;i<M;i++) for(size_t j=0;j<M;j++)
        q[j]|=word(((x(p[i])>>j)&1)<<i, ((y(p[i])>>j)&1)<<i);
    return q;
}
// A subset of rows supported in exactly as many columns spans that
// coordinate subspace. If supported in fewer columns it is impossible.
bool unitary_test(const Pattern& p) {
    Pattern t=transpose(p);
    for(int i=0;i<m;i++) {
        if(wt(x(t[i]))<2 || wt(y(t[i]))<2) return false;
        for(int j=0;j<i;j++) if(clash(t[i],t[j])) return false;
    }
    for(int d=1;d<sub;d++) {
        Word u=0,v=0;
        for(int i=0;i<m;i++) {
            if(d&(1<<i)) u|=p[i]; else v|=p[i];
        }
        for(auto get:{x,y}) {
            if(wt(get(u))<wt(d)) return false;
            if(wt(get(u))==wt(d) && (get(u)&get(v))) return false;
        }
    }
    return true;
}

// Keep one or more copies of every type up to row and column permutations.
// The selected representative can always be the lexicographically
// greatest ternary matrix in its orbit (read by rows).
int code(Word w,int ties) {
    // Sort within contiguous blocks linked by the bits of ties.
    int result=0;
    for(int i=0;i<m;) {
        int j=i;
        while(ties&(1<<j)) ++j;
        for(int a=2;a>=0;a--) for(int l=i;l<=j;l++)
            if(bit(w,l)==a) result=3*result+a;
        i=j+1;
    }
    return result;
}
struct Enumeration {
    vector<Word> list=words(m);
    vector<array<int,1<<(m-1)>> rank;
    vector<int> ascents, changes;
    Pattern p{};
    array<int,m> nx{},ny{};
    vector<Pattern> raw;
    void search(int depth,int ties,const vector<int>& options) {
        if(depth==m) {
            if(unitary_test(p)) raw.push_back(p);
            return;
        }
        for(int i:options) if(!(ascents[i]&ties)) {
            Word w=list[i];
            bool ok=true;
            for(int j=0;j<m;j++) {
                int a=nx[j]+((x(w)>>j)&1), b=ny[j]+((y(w)>>j)&1);
                if(max(0,2-a)+max(0,2-b)>m-depth-1) ok=false;
            }
            if(!ok) continue;
            vector<int> next;
            if(depth+1<m) {
                for(int l:options) if(!clash(list[l],w) &&
                        rank[l][ties]<=rank[i][0]) next.push_back(l);
                if(next.empty()) continue;
            }
            p[depth]=w;
            for(int j=0;j<m;j++){
                nx[j]+=(x(w)>>j)&1; ny[j]+=(y(w)>>j)&1;
            }
            search(depth+1,ties&~changes[i],next);
            for(int j=0;j<m;j++){
                nx[j]-=(x(w)>>j)&1; ny[j]-=(y(w)>>j)&1;
            }
        }
    }
    Enumeration() {
        int size=list.size();
        rank.resize(size);
        ascents.resize(size); changes.resize(size);
        vector<int> options(size);
        iota(options.begin(),options.end(),0);
        for(int i:options) {
            for(int t=0;t<1<<(m-1);t++) rank[i][t]=code(list[i],t);
            for(int j=0;j<m-1;j++){
                int a=bit(list[i],j),b=bit(list[i],j+1);
                if(a<b) ascents[i]|=1<<j;
                if(a!=b) changes[i]|=1<<j;
            }
        }
        search(0,sub>>1,options);
    }
};
struct PatternHash {
    size_t operator()(const Pattern& p) const {
        size_t h=0;
        for(Word v:p) h=(h^v)*1099511628211ULL;
        return h;
    }
};
Pattern swapped(Pattern p) {
    for(Word& v:p) v=word(y(v),x(v));
    return p;
}
Pattern sorted(Pattern p) { sort(p.begin(),p.end()); return p; }
struct Catalog {
    unordered_map<Pattern,int,PatternHash> index;
    vector<Pattern> reps;
    vector<vector<Pattern>> orbit;
    vector<int> tr,sw,root;
    Catalog() {
        Enumeration e;
        if (e.raw.size() != 679) throw logic_error("initial catalog size");
        cout<<"Initial normalized matrices "<<e.raw.size()<<"\n";
        // Sort rows because labels on the second column are free here.
        for(Pattern p:e.raw) {
            if(index.count(sorted(p))) continue;
            int id=reps.size();
            reps.push_back(p); orbit.emplace_back();
            array<int,m> f{};
            iota(f.begin(),f.end(),0);
            do {
                Pattern a{};
                for(int i=0;i<m;i++) for(int j=0;j<m;j++) {
                    int c=bit(p[i],f[j]);
                    a[i]|=word((c&1)<<j, (c>>1)<<j);
                }
                a=sorted(a);
                if(index.emplace(a,id).second) orbit.back().push_back(a);
            } while(next_permutation(f.begin(),f.end()));
        }
        for(Pattern p:reps) {
            tr.push_back(index.at(sorted(transpose(p))));
            sw.push_back(index.at(sorted(swapped(p))));
        }
        int count=0;
        for(int i=0;i<(int)reps.size();i++) {
            int k=min({i,sw[i],tr[i],sw[tr[i]]});
            root.push_back(k); count+=(k==i);
            if(tr[tr[i]]!=i || sw[sw[i]]!=i || tr[sw[i]]!=sw[tr[i]])
                throw logic_error("incomplete symmetry orbit");
        }
        if (index.size()!=827960 || reps.size()!=585 || count!=171)
            throw logic_error("orbit counts");
        cout<<"Row-sorted patterns "<<index.size()<<", row/column types "
            <<reps.size()<<", after swap and transpose "<<count<<"\n";
    }
};
// Encode a line of n grid cells relative to a reference row E. The
// shared cell comes first, followed by the m remaining cells.
int insert_zero(int a,int k) {
    int l=(1<<k)-1;
    return (a&l)|((a&~l)<<1);
}
Word insert_zero_word(Word w,int k) {
    return word(insert_zero(x(w),k),insert_zero(y(w),k));
}
Line extend(const Pattern& p,int k) {
    Line A{};
    A[0]=word(1<<k,1<<k);
    for(int i=1;i<n;i++) A[i]=insert_zero_word(p[i-1],k);
    return A;
}

// Is the support of a vector given in basis E consistent with its
// support in basis A? A[i] records vector i of A in basis E.
bool expansion(Word inE,Word inA,const Line& A) {
    for(int i=0;i<n;i++) {
        int cx=wt(x(inE)&x(A[i])),cy=wt(y(inE)&y(A[i]));
        if(((x(inA)>>i)&1) ? !cx : cx==1) return false;
        if(((y(inA)>>i)&1) ? !cy : cy==1) return false;
    }
    return true;
}
const auto subwords=words(m), fullwords=words(n);
using Domain=vector<Word>;
Domain options(Word r,const Line& A,const Line& AT,bool first) {
    Domain d;
    // In each direction a zero sum cannot have exactly one term.
    // The lines A and B intersect the reference row at index 0.
    for(Word v:fullwords) {
        int gap=all^(x(v)|y(v));
        if(first ? !(gap&1) : !(gap&~1)) continue;
        if(expansion(r,v,A) && expansion(v,r,AT)) d.push_back(v);
    }
    return d;
}
using Domains=array<Domain,2*n>;
// A transition has the same colors on its rows and columns. Two
// different rows (or two different columns) cannot have a singleton
// intersection in either color.
bool search(const Domains& D,unsigned done) {
    if(done==(1u<<(2*n))-1) return true;
    int i=-1;
    for(int j=0;j<2*n;j++) if(!(done>>j&1) &&
        (i<0 || D[j].size()<D[i].size())) i=j;
    for(Word a:D[i]) {
        Domains E;
        bool ok=true;
        for(int j=0;j<2*n && ok;j++) if(j!=i && !(done>>j&1)) {
            for(Word b:D[j]) {
                if((i<n)==(j<n) ? !clash(a,b) : bit(a,j%n)==bit(b,i%n))
                    E[j].push_back(b);
            }
            if(E[j].empty()) ok=false;
        }
        if(ok && search(E,done|(1u<<i))) return true;
    }
    return false;
}
struct Extension {
    Line A,AT;
    int k;
    vector<Domain> table;
    Domain first;
    Extension(const Pattern& p,int kk):A(extend(p,0)),AT(transpose(A)),k(kk),
        table(1<<(2*n)) {
        first=options(word(1<<k,1<<k),A,AT,true);
        for(Word w:subwords)
            table[w]=options(insert_zero_word(w,k),A,AT,false);
    }
    bool works(const Pattern& q) const {
        for(Word w:q) if(table[w].empty()) return false;
        Line B=extend(q,k),BT=transpose(B);
        Domains d;
        d[0]=first;
        for(int i=0;i<n;i++) {
            d[n+i]=options(A[i],B,BT,i==0);
            if(d[n+i].empty()) return false;
            if(i) d[i]=table[q[i-1]];
        }
        return search(d,0);
    }
};
bool has_neighbor(const Catalog& c,int i,int k,const set<int>& active) {
    Extension e(c.reps[i],k);
    if(e.first.empty()) return false;
    for(int j=0;j<(int)c.reps.size();j++) if(active.count(c.root[j]))
        for(const auto& q:c.orbit[j]) if(e.works(q)) return true;
    return false;
}
bool survives(const Catalog& c,int i,const set<int>& active) {
    for(int j:{i,c.tr[i]}) {
        for(int k=1;k<n;k++) if(!has_neighbor(c,j,k,active)) return false;
        if(c.tr[i]==i || c.tr[i]==c.sw[i]) break;
    }
    return true;
}
} // namespace
int main() {
    Catalog c;
    set<int> active(c.root.begin(),c.root.end());
    while(!active.empty()) {
        set<int> next;
        for(int i:active) if(survives(c,i,active)) next.insert(i);
        cout<<"Extension round "<<active.size()<<" -> "<<next.size()<<endl;
        if (next.size() != (active.size()==171 ? 1u : 0u))
            throw logic_error("unexpected extension counts");
        if(active==next) {
            cerr<<"Support conditions inconclusive\n"; return 1;
        }
        active=next;
    }
    cout<<"No admissible neighborhood at order 8.\n";
    return 0;
}
