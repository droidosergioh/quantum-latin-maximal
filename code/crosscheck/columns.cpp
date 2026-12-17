// Check individual deletions in the order-nine computation.
// Only the list of proposed deletions and the initial comparisons are inputs.
// This program does not include the search code.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iterator>
#include <cstdint>
#include <fstream>
#include <functional>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
#include <unordered_set>
#include <unordered_map>

#ifdef NDEBUG
#error "Run verification with assertions enabled"
#endif

namespace replay {
using namespace std;
using Line = array<int,9>;
using Row = array<int,4>;   // the supports in E_X, E_Y, A_X, A_Y
using Grid = array<Row,9>;
using Input = array<Line,2>;
constexpr int universe=511;
int sizeOf(int x){ return __builtin_popcount(unsigned(x)); }
int headOf(int x){ assert(x); return __builtin_ctz(unsigned(x)); }
int singleton(int i){ return 1<<i; }
bool one(int x){return x && !(x&(x-1));}
bool present(int x,int i){return (x & singleton(i))!=0;}
void insist(bool ok,const char* message){ if(!ok) throw runtime_error(message); }
Line reverseEdges(const Line& m){
    Line a{};
    for(int i=0;i<9;++i)for(int j=0;j<9;++j)if(present(m[i],j))a[j]|=singleton(i);
    return a;
}
// Hall's criterion, on exactly the indices included.
bool covers(const Line& adj,int rows=universe,int cols=universe){
    if(sizeOf(rows)!=sizeOf(cols))return false;
    for(int s=rows;s;s=(s-1)&rows){
        int seen=0;
        for(int i=s;i;i&=i-1)seen|=adj[headOf(i)];
        if(sizeOf(seen & cols)<sizeOf(s))return false;
    }
    return true;
}
// Basis support tests. The last condition is the equality case of
// the bound on the number of orthogonal nonzero restrictions.
bool dimensionTests(const Line& a){
    auto b=reverseEdges(a);
    for(int i=0;i<9;i++){
        if(!a[i])return false;
        for(int j=0;j<i;j++)if(one(a[i]&a[j]))return false;
    }
    for(int set=1;set<=universe;set++){
        int all=0,common=0;
        for(int x=set;x;x&=x-1){
            auto row=a[headOf(x)];
            common|=all&row;
            all|=row;
        }
        int slack=sizeOf(all)-sizeOf(set);
        if(slack<0)return false;
        if(!slack)for(int i=0;i<9;i++)
            if(!present(set,i)&&(a[i]&all))return false;
        if(!common||sizeOf(common)>sizeOf(set))continue;
        int linked=0;
        for(int x=common;x;x&=x-1)linked|=b[headOf(x)]&set;
        if(sizeOf(linked)>sizeOf(common))return false;
        if(sizeOf(linked)==sizeOf(common)){
            for(int x=common;x;x&=x-1)for(int y=x&(x-1);y;y&=y-1)
                if(one(b[headOf(x)]&b[headOf(y)]&set))return false;
        }
    }
    return true;
}

struct Incidence {
    Line m{};
    int hit[512]{},unique[512]{};
    void set(const Line& rows){
        m=rows;
        // First intersect each input mask with the nine explicit rows.
        // Store the union and the positions with exactly one summand.
        hit[0]=unique[0]=0;
        auto t=reverseEdges(rows);
        for(int s=1;s<=universe;s++){
            int b=t[headOf(s)],r=s&(s-1);
            hit[s]=b|hit[r];
            unique[s]=(b & ~hit[r])|(unique[r] & ~b);
        }
    }
    bool fits(int x,int a)const{
        return !(unique[x]&~a) && !(a&~hit[x]);
    }
    // A triangular minor lower-bounds the rank on rows outside a
    // and columns in x. Each pivot loses all its touched columns.
    bool room(int x,int a,int k)const{
        int excess=sizeOf(x)-k;
        if(excess<0)return false;
        int rows=hit[x]&~a;
        if(sizeOf(rows)<=excess)return true;
        while(rows){
            if(excess--<=0)return false;
            int take=x;
            for(int s=rows;s;s&=s-1){
                int y=m[headOf(s)]&x;
                if(sizeOf(y)<sizeOf(take))take=y;
            }
            x&=~take;
            rows&=hit[x];
            if(sizeOf(rows)<=excess)return true;
        }
        return true;
    }
};
// A potential vector has coordinates on a mask x in the source line
// and on a mask a in the target. Each expansion must fit in both
// directions, and two single-term expansions at one edge cannot coexist.
bool maps(const Incidence& f,const Incidence& r,int x,int a){
    if(!f.fits(x,a)||!r.fits(a,x))return false;
    int forced=r.unique[a]&x;
    for(int i=f.unique[x];i;i&=i-1){
        int mask=f.m[headOf(i)];
        if(!one(mask)&&(mask&forced))return false;
    }
    return true;
}
struct Geometry {
    Incidence z[4];
    vector<int> image[2][512];
    int used[2][512]{};
    int stamp=0;
    vector<array<int,3>> blocks;
    void set(const Input& p){
        stamp++;
        blocks.clear();
        for(int c=0;c<2;++c){
            z[c].set(p[c]);z[c+2].set(reverseEdges(p[c]));
            int leftover=universe;
            while(leftover){
                int mask=leftover&-leftover,next;
                while((next=z[c+2].hit[z[c].hit[mask]])!=mask)mask=next;
                if(mask!=universe)blocks.push_back({c,mask,z[c].hit[mask]});
                leftover &= ~mask;
            }
        }
    }
    const vector<int>& targets(int c,int x){
        if(used[c][x]!=stamp){
            auto& out=image[c][x];
            out.clear();
            used[c][x]=stamp;
            auto& f=z[c];auto& r=z[c+2];
            int need=f.unique[x],pool=f.hit[x]&~need;
            for(int take=pool;;take=(take-1)&pool){
                int a=need|take;
                if(sizeOf(a)>=2&&sizeOf(a)<=6&&maps(f,r,x,a))out.push_back(a);
                if(!take)break;
            }
        }
        return image[c][x];
    }
    bool compatible(const Row& w,const Row& v)const{
        for(int c=0;c<4;c++)if(one(w[c]&v[c]))return false;
        for(auto [c,e,a]:blocks){
            auto u=e&w[c]&v[c], t=a&w[c+2]&v[c+2];
            if((!u&&one(t))||(!t&&one(u)))return false;
        }
        return true;
    }
};
// 4 x (9 coordinates and 36 coordinate pairs), and the 2 x 81
// incidence counts for the original transition between A and E.
constexpr int features=342;
using Flags=bitset<features>;
int anchor(int c,int u){return 45*c+u;}
int both(int c,int u,int v){assert(u<v);return 45*c+9+(v*(v-1))/2+u;}
int edge(int c,int i,int j){return 180+81*c+9*i+j;}
struct Item {
    Row w;
    Flags at,repeat;
    explicit Item(const Geometry& g,const Row& v,bool endpoint=false):w(v){
        for(int c=0;c<4;c++){
            for(int s=w[c];s;s&=s-1){
                const int u=headOf(s);
                at[anchor(c,u)]=1;
                if(!endpoint||!one(w[c]))repeat[anchor(c,u)]=1;
                for(int d=s&(s-1);d;d&=d-1){
                    int t=both(c,u,headOf(d));
                    at[t]=repeat[t]=1;
                }
            }
        }
        for(int c=0;c<2;c++)for(int s=w[c];s;s&=s-1)for(int t=w[c+2];t;t&=t-1){
            int i=headOf(t),j=headOf(s),f=edge(c,i,j);
            at[f]=1;
            // A zero requires cancellation. A nonzero created by just
            // this term cannot have another unique expansion on the triangle.
            if(!present(g.z[c].m[i],j)||(!endpoint&&(
                present(g.z[c].unique[w[c]],i)||present(g.z[c+2].unique[w[c+2]],j))))
                repeat[f]=1;
        }
    }
};
struct Tally {
    Flags seen,twice,forbid;
    void take(const Item& x){
        twice |= seen & x.at;
        seen |= x.at;
        forbid |= x.repeat;
    }
    Flags pending(const Flags& required)const {
        return (required&~seen)|(forbid&~twice);
    }
};
struct Census {
    uint64_t visits=0,words=0,calls=0,leaves=0,valid=0;
    int maxsize=0;
    void join(const Census& s){
        visits+=s.visits;words+=s.words;calls+=s.calls;
        leaves+=s.leaves;valid+=s.valid;maxsize=max(maxsize,s.maxsize);
    }
};
struct Column {
    Geometry& g;
    explicit Column(Geometry& base):g(base){}
    int i=0,j=0;
    Grid fixed{};
    array<int,9> picked{};
    Tally init;
    Flags required;
    vector<Item> pool;
    vector<int> levels[10];
    Census cost;
    uint64_t cap=0,start=0;
    bool stopped=false;
    function<bool(const Row&,int)> accept;
    function<bool(const Column&,int)> partial;
    function<bool(const Column&)> finished;
    // The lines E, A meet B at indices j, i respectively.
    void prepare(int row,int col){
        i=row;j=col;
        fixed[0]={1<<j,1<<j,g.z[2].m[j],g.z[3].m[j]};
        fixed[1]={g.z[0].m[i],g.z[1].m[i],1<<i,1<<i};
        required.reset();
        for(int c=0;c<4;c++)for(int k=0;k<9;k++)required[anchor(c,k)]=1;
        for(int c=0;c<2;c++)for(int u=0;u<9;u++)
            for(int v=0;v<9;v++)if(present(g.z[c].m[u],v))required[edge(c,u,v)]=1;
        init={};
        for(int h:{0,1})init.take(Item(g,fixed[h],true));
        pool.clear();
        // Keep only masks with possible images missing the relevant anchor.
        array<vector<int>,2> alive;
        for(int c=0;c<2;c++){
            for(int x=1;x<universe;x++){
                if(present(x,j)||sizeOf(x)<2||sizeOf(x)>6||present(g.z[c].unique[x],i))continue;
                for(int a:g.targets(c,x))if(!present(a,i)){alive[c].push_back(x);break;}
            }
        }
        for(int x:alive[0])for(int y:alive[1])if(!(x&y)){
            for(int a:g.image[0][x])if(!present(a,i)){
                for(int b:g.image[1][y])if(!(b&(a|(1<<i)))){
                    Row w{x,y,a,b};
                    if(!accept||accept(w,int(pool.size())))pool.emplace_back(g,w);
                }
            }
        }
        cost.calls++;
        cost.words+=pool.size();
        cost.maxsize=max(cost.maxsize,(int)pool.size());
    }
    // Test every subset containing the newest nonanchor member of B.
    // Rank is bounded using both coordinate descriptions, in both colors.
    bool possible(int last)const{
        for(int bits=(1<<(last-2))-1;bits>=1;--bits){
            int d=sizeOf(bits)+1;
            Row all=fixed[last],twice{};
            for(int t=bits;t;t&=t-1){
                const Row& add=fixed[2+headOf(t)];
                for(int c=0;c<4;c++){
                    twice[c]|=all[c]&add[c];
                    all[c]|=add[c];
                }
            }
            for(int c=0;c<4;c++){
                if(!g.z[c].room(all[c],all[c^2],d))return false;
                if(twice[c]&&sizeOf(twice[c])<d){
                    int nr=!!(fixed[last][c]&twice[c]);
                    for(int t=bits;t;t&=t-1)
                        nr+=!!(fixed[2+headOf(t)][c]&twice[c]);
                    if(nr>sizeOf(twice[c]))return false;
                }
            }
        }
        return true;
    }
    bool complete(){
        ++cost.leaves;
        for(int c=0;c<4;c++){
            Line rows{};
            for(int r=0;r<9;++r)rows[r]=fixed[r][c];
            if(!dimensionTests(rows)||!dimensionTests(reverseEdges(rows)))return false;
        }
        // The last step can be forced by multiplicity. Recheck every
        // subset in a fixed order, including ones involving that last step.
        for(int last=3;last<=8;++last)if(!possible(last))return false;
        ++cost.valid;
        return !finished||finished(*this);
    }
    // Branch by multiplicity in a multiset. If a feature is missing, every
    // completion has a least item supplying it. Once the number of copies of
    // that item is fixed, omit it and all earlier suppliers of this feature.
    bool enumerate(int filled,const Tally& t){
        ++cost.visits;
        if(cap && cost.visits-start>cap){stopped=true;return true;}
        if(filled==9)return t.pending(required).none()&&complete();
        auto& candidates=levels[filled];
        if(candidates.empty())return false;
        const Flags need=t.pending(required);
        if(filled==8){
            for(int a:candidates){
                const auto& item=pool[a];
                if((need&~item.at).any()||(item.repeat&~t.seen).any())continue;
                fixed[8]=item.w;
                picked[8]=a;
                if(complete())return true;
            }
            return false;
        }
        if(partial&&filled>=4&&!partial(*this,filled))return false;
        int target=-1,least=int(candidates.size())+1;
        // Count suppliers in the current domain. Ties are settled by
        // preferring the last feature, independently of any search order.
        Flags available;
        for(int a:candidates)available|=pool[a].at;
        if((need&~available).any())return false;
        int tried=0;
        for(auto f=need._Find_first();f<features;f=need._Find_next(f)){
            int count=0;
            for(int a:candidates)if(pool[a].at[f]&&++count>least)break;
            if(count<=least){target=int(f);least=count;}
            if(least==1||++tried==30)break;
        }
        for(int a:candidates)if(target<0||pool[a].at[target]){
            const auto& item=pool[a];
            auto& others=levels[filled+1];
            others.clear();
            Flags can;
            for(int b:candidates){
                if(b==a||(b<a&&(target<0||pool[b].at[target])))continue;
                if(g.compatible(item.w,pool[b].w)){
                    can|=pool[b].at;
                    others.push_back(b);
                }
            }
            Tally u=t;
            int maxcopies=9-filled;
            for(int k:item.w)maxcopies=min(maxcopies,sizeOf(k));
            // Copy this list at the current depth to allow different
            // multiplicities without touching a deeper branch's working data.
            for(int d=1;d<=maxcopies;d++){
                int next=filled+d;
                fixed[next-1]=item.w;
                picked[next-1]=a;
                u.take(item);
                auto missing=u.pending(required);
                if((missing&~can&~item.at).any())break;
                if(next<9&&(missing&~can).any()){
                    if(d>=2)break;
                    continue;
                }
                if(next==9&&missing.any())break;
                if(next<9&&!possible(next-1))break;
                if(next<9 && d>1)levels[next]=others;
                if(enumerate(next,u))return true;
            }
        }
        return false;
    }
    bool solve(int row,int col,uint64_t limit=0){
        prepare(row,col);
        cap=limit;start=cost.visits;stopped=false;
        levels[2].resize(pool.size());
        iota(levels[2].begin(),levels[2].end(),0);
        return enumerate(2,init);
    }
};


struct Job{
    Input p;
    vector<int> failed;
};
vector<Job> jobs;
vector<Input> readActive(const string& filename){
    ifstream f(filename,ios::binary);
    insist(bool(f),"Cannot read binary catalog");
    vector<Input> v;
    array<uint16_t,18> a{};
    while(f.read((char*)a.data(),36)){
        Input x;
        for(int i=0;i<18;i++)x[i/9][i%9]=a[i];
        v.push_back(x);
    }
    insist(f.eof()&&f.gcount()==0,"Incomplete binary pair");
    return v;
}
vector<Input> nextRound(const vector<Input>& prior,int budget){
    vector<Input> kept;
    string name="trace-"+to_string(budget)+".dat";
    ifstream f(name);
    insist(bool(f),"Cannot read trace");
    jobs.clear();
    for(const auto& p:prior){
        int n;
        insist(bool(f>>n)&&0<=n&&n<=81,"Invalid trace length");
        if(!n){kept.push_back(p);continue;}
        Job record{p,{}};
        for(int i=0;i<n;++i){
            int pos;
            insist(bool(f>>pos)&&0<=pos&&pos<81,"Invalid position");
            record.failed.push_back(pos);
        }
        jobs.push_back(move(record));
    }
    string extra;
    insist(!(f>>extra),"Extra records");
    return kept;
}

Line zeros(const Input& p){
    Line a;
    for(int u=0;u<9;u++)a[u]=universe^(p[0][u]|p[1][u]);
    return a;
}
// An independent encoding of the signatures. Leave the two marks out
// of the histogram, so every count is between zero and seven. The two
// remaining digits specify the letters in the two opposite corners.
using Key=uint64_t;
struct Ternary {
    int x,y;
    int operator()(int i)const{return int(present(x,i))+2*int(present(y,i));}
    Ternary other()const{return {y,x};}
};
constexpr Key digit[11]={1,10,100,1000,10000,100000,1000000,10000000,100000000,
                         1000000000,10000000000ULL};
Key keyOf(Ternary a,Ternary b,int j,int k,int n=9){
    assert(a(j)==0&&b(k)==0&&j!=k);
    Key result=digit[9]*a(k)+digit[10]*b(j);
    for(int u=0;u<n;u++)if(u!=j&&u!=k)result+=digit[3*a(u)+b(u)];
    return result;
}
// Matching with distinct representatives, for small induced graphs.
// An augmenting path changes the representative of an earlier row.
bool extend(const Line& masks,Line& owner,int i,int& available){
    while(int options=masks[i]&available){
        auto j=headOf(options);
        available^=1<<j;
        if(owner[j]<0||extend(masks,owner,owner[j],available)){
            owner[j]=i;return true;
        }
    }
    return false;
}
bool assign(const Line& masks,int rows,int cols){
    assert(sizeOf(rows)==sizeOf(cols));
    Line owner;owner.fill(-1);
    for(int r=rows;r;r&=r-1){
        int open=cols;
        if(!extend(masks,owner,headOf(r),open))return false;
    }
    return true;
}
struct Signatures {
    unordered_set<Key> single,prefix;
    unordered_map<Key,unordered_set<Key>> pairings;
    void add(Key a,Key b){
        single.insert(a); single.insert(b);
        pairings[a].insert(b);pairings[b].insert(a);
    }
    void downward(Key a){
        if(!prefix.insert(a).second)return;
        for(int i=0;i<9;i++)if(a/digit[i]%10)downward(a-digit[i]);
    }
    void collect(const Input& p){
        auto g=zeros(p);
        auto u=reverseEdges(p[0]),v=reverseEdges(p[1]);
        for(int i=0;i<9;i++)for(int l=0;l<9;l++)if(i!=l){
            Ternary a{p[0][i],p[1][i]},b{p[0][l],p[1][l]};
            for(int j=0;j<9;j++)if(present(g[i],j)){
                for(int k=0;k<9;k++)if(j!=k&&present(g[l],k)){
                    if(!assign(g,universe^(1<<i)^(1<<l),universe^(1<<j)^(1<<k)))continue;
                    Ternary c{u[j],v[j]},d{u[k],v[k]};
                    add(keyOf(a,b,j,k),keyOf(c,d,i,l));
                    add(keyOf(a.other(),b.other(),j,k),keyOf(c.other(),d.other(),i,l));
                }
            }
        }
    }
    void close(){
        size_t paired=0;
        for(const auto& [a,b]:pairings){downward(a);paired+=b.size();}
        cout<<"Signatures "<<single.size()<<" paired "<<paired<<" partial "<<prefix.size()<<endl;
    }
    bool simultaneous(Key a,Key b)const{
        auto it=pairings.find(a);
        return it!=pairings.end() && it->second.count(b);
    }
};
// Extract a row of the transition from a second column to a known
// part of the first column by inspecting the appropriate coordinate.
Ternary view(const Grid& B,int filled,int source,int position){
    Ternary t{};
    for(int h=0;h<filled;h++){
        if(present(B[h][source],position))t.x|=1<<h;
        if(present(B[h][source+1],position))t.y|=1<<h;
    }
    return t;
}
Ternary rowAt(const Row& w,int c){return {w[c],w[c+1]};}
struct DoubleTest {
    const Signatures& sig;
    Column& first;
    Column second;
    Line gap{};
    Incidence toB[4],fromB[4];
    unordered_map<int,vector<int>> cache;
    vector<int> partner;
    uint64_t subcap=0;
    DoubleTest(const Signatures& s,Column& b):sig(s),first(b),second(b.g){}
    bool possible(const Column& b,int n,bool force)const{
        Line valid{};
        for(int l=0;l<9;l++)if(l!=b.i){
            for(int k=0;k<9;k++)if(k!=b.j&&present(gap[l],k)){
                if(force&&((l==first.i)!=(k==first.j)))continue;
                auto a=view(b.fixed,n,0,k),c=view(b.fixed,n,2,l);
                if(sig.prefix.count(keyOf(a,c,0,1,n)))valid[l]|=1<<k;
            }
            if(!valid[l])return false;
        }
        return assign(valid,universe^(1<<b.i),universe^(1<<b.j));
    }
    // Candidate supports of one member of B' against B. They have
    // to be obtainable both through E and through A.
    const vector<int>& images(const Row& w,int c){
        int x=w[c],a=w[c+2],idx=(c*512+x)*512+a;
        auto [it,inserted]=cache.try_emplace(idx);
        if(inserted){
            int req=toB[c].unique[x]|toB[c+2].unique[a];
            int hi=toB[c].hit[x]&toB[c+2].hit[a];
            if(!(req&~hi))for(int s=hi&~req;;s=(s-1)&hi&~req){
                int y=req|s;
                if(sizeOf(y)>=2&&sizeOf(y)<=6&&
                   maps(toB[c],fromB[c],x,y)&&maps(toB[c+2],fromB[c+2],a,y))
                    it->second.push_back(y);
                if(!s)break;
            }
        }
        return it->second;
    }
    int rowsFor(const Row& w,int l,int k,Ternary p,Ternary q){
        int candidates=0;
        for(int t=2;t<9;t++){
            auto& v=first.fixed[t];
            if(!first.g.compatible(v,w))continue;
            if(!sig.single.count(keyOf(rowAt(v,0),rowAt(w,0),first.j,k)))continue;
            if(!sig.single.count(keyOf(rowAt(v,2),rowAt(w,2),first.i,l)))continue;
            candidates|=1<<t;
        }
        if(!candidates)return 0;
        int valid=0;
        const auto& X=images(w,0);
        const auto& Y=images(w,1);
        for(int x:X)for(int y:Y)if(!(x&y)){
            for(int set=candidates&~(x|y);set;set&=set-1){
                int t=headOf(set);
                if(sig.single.count(keyOf(p,{x,y},0,t))&&
                   sig.single.count(keyOf(q,{x,y},1,t)))valid|=1<<t;
            }
            if(valid==candidates)return valid;
        }
        return valid;
    }
    bool canBuild(int l,int k){
        auto p=view(first.fixed,9,0,k),q=view(first.fixed,9,2,l);
        auto leftKey=keyOf(p,q,0,1);
        if(!sig.single.count(leftKey))return false;
        partner.clear();
        second.accept=[&](const Row& w,int idx){
            int mask=rowsFor(w,l,k,p,q);
            if(!mask)return false;
            assert(int(partner.size())==idx);
            partner.push_back(mask);return true;
        };
        second.partial=[&](const Column& b,int n){return possible(b,n,true);};
        second.finished=[&](const Column& b){
            auto a=view(b.fixed,9,0,first.j),d=view(b.fixed,9,2,first.i);
            if(!sig.simultaneous(leftKey,keyOf(a,d,0,1)))return false;
            Line match{};
            for(int t=2;t<9;t++)match[t]=partner.at(b.picked[t]);
            return assign(match,508,508);
        };
        // Any resource limit returns "possible" to the enclosing search.
        return second.solve(l,k,subcap);
    }
    bool extendFirst(const Column& b){
        if(!possible(b,9,false))return false;
        cache.clear();
        for(int c=0;c<4;c++){
            Line rows;
            for(int t=0;t<9;t++)rows[t]=b.fixed[t][c];
            toB[c].set(rows);fromB[c].set(reverseEdges(rows));
        }
        Line allowed{},done{};
        int r=universe^(1<<b.i),s=universe^(1<<b.j);
        for(int l=0;l<9;l++)if(present(r,l))for(int k=0;k<9;k++)
            if(present(s,k)&&present(gap[l],k)){
                auto a=view(b.fixed,9,0,k),d=view(b.fixed,9,2,l);
                if(sig.single.count(keyOf(a,d,0,1)))allowed[l]|=1<<k;
            }
        while(assign(allowed,r,s)){
            if(assign(done,r,s))return true;
            int row=-1,col=-1,score=1000;
            auto at=reverseEdges(allowed);
            for(int l=0;l<9;l++)for(int e=allowed[l]&~done[l];e;e&=e-1){
                int k=headOf(e);
                int price=(done[l]?50:0)+10*min(sizeOf(at[k]),sizeOf(allowed[l]))
                           +sizeOf(allowed[l])+sizeOf(at[k]);
                if(price<score)score=price,row=l,col=k;
            }
            assert(row>=0);
            if(canBuild(row,col))done[row]|=1<<col;
            else allowed[row]&=~(1<<col);
        }
        return false;
    }
    void enable(){
        first.partial=[this](const Column& b,int n){return possible(b,n,false);};
        first.finished=[this](const Column& b){return extendFirst(b);};
    }
};


void removeOrbit(Line& gap,const Input& p,int i,int j){
    int columns=universe;
    for(auto& c:p)for(auto mask:c)columns&=present(mask,j)?mask:~mask;
    for(int u=0;u<9;u++)if(p[0][u]==p[0][i]&&p[1][u]==p[1][i])gap[u]&=~columns;
}
bool replayOne(Column& tool,const Job& job,int idx,DoubleTest* pair){
    auto gap=zeros(job.p);
    tool.g.set(job.p);
    for(int x:job.failed){
        int i=x/9,j=x%9;
        if(!present(gap[i],j)){
            #pragma omp critical
            cerr<<"Invalid move "<<idx<<" "<<x<<endl;
            return false;
        }
        if(pair){pair->gap=gap;}
        if(tool.solve(i,j,3000000)){
            #pragma omp critical
            {
                cerr<<"Unverified deletion job "<<idx<<" move "<<x<<" stopped "<<tool.stopped<<" visits "<<tool.cost.visits-tool.start<<" domain "<<tool.pool.size()<<endl;
                if(!tool.stopped){
                    for(auto& row:tool.fixed){
                        for(int mask:row)cerr<<mask<<" ";
                        cerr<<endl;
                    }
                }
            }
            return false;
        }
        removeOrbit(gap,job.p,i,j);
    }
    return !covers(gap);
}
// Write the same comparison format checked by profiles.py.
string encode(const vector<Input>& residual){
    ostringstream out;
    for(const auto& p:residual){
        out<<"CASE";
        for(const auto& z:p)for(int i=0;i<9;i++)out<<(i?",":" ")<<z[i];
        out<<"\n";
    }
    out<<"END "<<residual.size()<<"\n";
    return out.str();
}
void checkSorted(const vector<Input>& catalog){
    for(size_t t=0;t<catalog.size();++t){
        const auto& p=catalog[t];
        insist(!t||catalog[t-1]<p,"Expected a sorted catalog without duplicates");
        for(int i=0;i<9;i++){
            int x=p[0][i],y=p[1][i];
            insist(x&&y&&x<=universe&&y<=universe&&!(x&y),"Illegal masks");
        }
    }
}
void verify(){
    auto active=readActive("active.dat");
    auto catalog=readActive("parallel-check.bin");
    checkSorted(catalog);checkSorted(active);
    insist(catalog.size()==1078227&&active.size()==898460,"Unexpected catalog size");
    vector<Input> reserved;
    set_difference(catalog.begin(),catalog.end(),active.begin(),active.end(),back_inserter(reserved));
    insist(reserved.size()==179767,"The active list is not the expected subset");
    catalog.clear();catalog.shrink_to_fit();
    const int budgets[]={450,1500,6500,9000,32000};
    const int remaining[]={14962,1187,432,266,242};
    int checked=0;
    uint64_t deletions=0;
    Signatures base;
    for(int stage=0;stage<5;stage++){
        const bool two=stage>=3;
        // The snapshot includes every case not excluded before this stage.
        if(stage==3)for(const auto& p:reserved)base.collect(p);
        Signatures sig=base;
        if(two){
            for(const auto& p:active)sig.collect(p);
            sig.close();
        }
        active=nextRound(active,budgets[stage]);
        insist(active.size()==size_t(remaining[stage]),"Wrong number of survivors");
        int moves=0;
        for(const auto& job:jobs)moves+=int(job.failed.size());
        cout<<"Round "<<stage+1<<", "<<jobs.size()<<" rejected pairs, "<<moves
            <<" proposed deletions, "<<active.size()<<" retained"<<endl;
        int bad=0;
        Census stats;
        #pragma omp parallel reduction(+:bad)
        {
            Geometry g;
            Column col(g);
            DoubleTest test(sig,col);
            if(two){test.subcap=8000;test.enable();}
            #pragma omp for schedule(dynamic,16)
            for(size_t j=0;j<jobs.size();j++)
                if(!replayOne(col,jobs[j],int(j),(two?&test:nullptr)))bad++;
            #pragma omp critical
            {stats.join(col.cost);stats.join(test.second.cost);}
        }
        cout<<"Searches "<<stats.calls<<", nodes "<<stats.visits
            <<", full assignments examined "<<stats.leaves<<", unconfirmed "<<bad<<endl;
        insist(!bad,"An indicated deletion or matching obstruction was not confirmed");
        checked+=int(jobs.size());
        deletions+=moves;
    }
    ifstream f("residual.txt");
    insist(bool(f),"Cannot read residual file");
    ostringstream expected;
    expected<<f.rdbuf();
    insist(encode(active)==expected.str(),"Different residual cases");
    cout<<"Verified "<<deletions<<" zero deletions in "<<checked
        <<" discarded comparisons. All 242 residual cases agree."<<endl;
}
} // namespace replay

int main(){
    try{
        replay::verify();
    }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
    return 0;
}
