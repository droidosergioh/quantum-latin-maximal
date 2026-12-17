// Necessary support conditions for orthogonal maximal quantum Latin squares.
// Parallel row comparison. Build with -std=c++17 -O3 -fopenmp.
#include <cstdlib>
#include <cstdint>
#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <map>
#include <set>
#include <cassert>
#include <cstdio>
#include <string>
#include <unordered_set>
#include <unordered_map>
#include <cstring>
#include <chrono>
#include <numeric>
using namespace std;
#include <functional>
#include <memory>
#include <iterator>
#include <omp.h>
constexpr int n=9,V=1<<n,all=V-1;

using M=array<uint16_t,n>;
struct Pair {
    M p{},q{};
    bool operator<(const Pair&x)const{return p!=x.p?p<x.p:q<x.q;}
    bool operator==(const Pair&x)const{return p==x.p&&q==x.q;}
};
struct Hasher{
    template<class T> size_t operator()(T const&a)const{
        size_t z=317;
        for(auto c:a)z=(z+c)*65599u;
        return z^(z>>17);
    }
    size_t operator()(Pair const&a)const{
        size_t z=(*this)(a.p);
        for(auto c:a.q)z=(z+c)*65599u;
        return z^(z>>17);
    }
};
int wt(int x){return __builtin_popcount(x);}
int lo(int x){return __builtin_ctz(x);}
int weight(M a){int r=0;for(int u:a)r+=wt(u);return r;}
M tr(M a){
    M b{};
    for(int i=0;i<n;i++)for(int x=a[i];x;x&=x-1)b[lo(x)]|=1<<i;
    return b;
}
// Strong quadrangularity and equality tests on each subset of rows.
bool sq(M a,M b){
    // b is the transpose
    int hits[V]={},sums[V]={};
    for(int s=1;s<all;s++){
        int r=s&(s-1),z=a[lo(s)];
        sums[s]=sums[r]|z;
        hits[s]=hits[r]|(sums[r]&z);
        int touched=sums[s],multi=hits[s];
        if(wt(touched)<wt(s))return false;
        if(wt(touched)==wt(s)){
            for(int t=touched;t;t&=t-1)if(b[lo(t)]&~s)return false;
        }
        if(!multi||wt(s)<3||wt(multi)>wt(s))continue;
        int linked=0;
        for(int x=s;x;x&=x-1)linked+=bool(multi&a[lo(x)]);
        if(linked>wt(multi))return false;
        if(linked==wt(multi)&&linked>1){
            for(int x=multi;x;x&=x-1){
                int j=lo(x);
                for(int y=x&(x-1);y;y&=y-1)if(wt(b[j]&b[lo(y)]&s)==1)return false;
            }
        }
    }
    return true;
}
bool simple(M a){
    for(int i=0;i<n;i++){
        if(wt(a[i])<2||wt(a[i])>n-3)return false;
        for(int j=0;j<i;j++)if(wt(a[i]&a[j])==1)return false;
    }
    return true;
}
bool unit(M a){M b=tr(a);return simple(a)&&simple(b)&&sq(a,b)&&sq(b,a);}
int shape(M a){
    int used=0,l[n+1]={},size=0;
    for(int x:a)if(!(used&x)){
        for(int z=0;z!=x;){z=x;for(int u:a)if(u&x)x|=u;}
        ++l[wt(x)];used|=x;
    }
    for(int j=2;j<=n;j++)for(int i=0;i<l[j];i++)size=size*10+j;
    return size;
}
void print(M a){for(int i=0;i<n;i++)cout<<(i?",":"")<<a[i];}
bool match(M& a,int rows,int cols){
    if(!rows)return true;
    int pivot=-1,num=100;
    for(int s=rows;s;s&=s-1){
        int i=lo(s),m=wt(a[i]&cols);
        if(m<num){pivot=i;num=m;}
    }
    if(!num)return false;
    int live=a[pivot]&cols;
    for(int s=live;s;s&=s-1)if(match(a,rows^(1<<pivot),cols^(s&-s)))return true;
    return false;
}
// Ordered row-by-row canonical form. At a row, column groups
// that tie on all previous rows can still be permuted internally.
// Put P entries before Q entries before common zeros in each group.
// Branch over every candidate row achieving the largest next key.
struct Canon {
    Pair p{}, best{}, value{};
    bool prior=false;
    void go(int rows,const M& groups,int r,int count){
        if(!rows){best=value;prior=true;return;}
        int choices=0,large=-1;
        for(int u=rows;u;u&=u-1){
            int i=lo(u),x=0,y=0;
            for(int l=0;l<count;l++){
                int m=groups[l],j=wt(m),a=wt(m&p.p[i]),b=wt(m&p.q[i]);
                x=(x<<j)|(((1<<a)-1)<<(j-a));
                y=(y<<j)|(((1<<b)-1)<<(j-a-b));
            }
            int v=(x<<n)+y;
            if(v>large){large=v;choices=0;}
            if(v==large)choices|=1<<i;
        }
        value.p[r]=large>>n;value.q[r]=large&all;
        if(prior)for(int j=0;j<=r;j++){
            int u=(value.p[j]<<n)+value.q[j],v=(best.p[j]<<n)+best.q[j];
            if(u<v)return;
            if(u>v)break;
        }
        for(int u=choices;u;u&=u-1){
            int i=lo(u),x=p.p[i],y=p.q[i],t=0;
            bool dup=false;
            for(int d=choices&((1<<i)-1);d;d&=d-1){
                int j=lo(d);
                if(p.p[j]==x&&p.q[j]==y){dup=true;break;}
            }
            if(dup)continue;
            M next{};
            for(int l=0;l<count;l++){
                int m=groups[l];
                if(m&x)next[t++]=m&x;
                if(m&y)next[t++]=m&y;
                if(m&~(x|y))next[t++]=m&~(x|y);
            }
            go(rows^(1<<i),next,r+1,t);
        }
    }
    Pair operator()(Pair data){
        p=data;prior=false;M g{};g[0]=all;go(all,g,0,1);
        return best;
    }

};
auto launch=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-launch).count();}

struct Catalog {
    M p{},q{},gaps{};
    int rank[V/2][V],asc[V];
    uint64_t cross[V]={},possible[n+1]={};
    uint16_t list[n][V];
    vector<int> choices[V];
    int reserve[n+1],minwt=0;
    unsigned long long nodes=0,raw=0,full=0,matchok=0,un=0,fin=0;
    int maxwt=n*(n-1)/2;
    Canon can;
    unordered_set<M,Hasher> first;
    unordered_set<Pair,Hasher> seen;
    vector<M> catalog;
    // The lighter support has weight at most 36. For equal
    // weights within a row class choose a maximal row under the
    // permutations that preserve the chosen prefix.
    void gen(int t,int tie,int one,int two,int total,int len){
        if(t==n){
            ++raw;
            M a=tr(p);
            if(!simple(a))return;
            ++full;
            if(!sq(p,a)||!sq(a,p))return;
            ++un;
            M f=min(can({p,{}}).p,can({a,{}}).p);
            if(first.insert(f).second)catalog.push_back(f);
            return;
        }
        for(int i=0;i<len;i++){
            int v=list[t][i],w=wt(v);
            if(asc[v]&tie)continue;
            if(total+w*(n-t)>maxwt)continue;
            if(t==n-2&&(one|v)!=all)continue;
            if(t==n-1&&(two|(one&v))!=all)continue;
            int k=0;
            if(t<n-1)for(int j=0;j<len;j++){
                int u=list[t][j];
                if(wt(u)<w||wt(u&v)==1)continue;
                if(wt(u)==w&&rank[tie][u]>rank[0][v])continue;
                list[t+1][k++]=u;
            }
            p[t]=v;
            gen(t+1,tie&~(v^(v>>1)),one|v,two|(one&v),total+w,k);
        }
    }
    void prepare(){
        int k=0;
        for(int x=0;x<V;x++){
            asc[x]=(x>>1)&~x;
            // Pairs of columns hit by this row mask.
            for(int i=1;i<n;i++)for(int j=0;j<i;j++)
                if((x>>i&1)&&(x>>j&1))cross[x]|=1ull<<(i*(i-1)/2+j);
            for(int t=0;t<V/2;t++){
                int a=0,c=0,z=0;
                for(int j=0;j<n;j++){
                    a+=x>>j&1;c++;
                    if(!(t>>j&1)){z=(z<<c)|(((1<<a)-1)<<(c-a));a=c=0;}
                }
                rank[t][x]=z;
            }
            if(wt(x)<2||wt(x)>n-3)continue;
            list[0][k++]=x;
            for(int y=all^x;y;y=(y-1)&~x)if(wt(y)>=2&&(x|y)!=all)choices[x].push_back(y);
        }
        gen(0,all>>1,0,0,0,k);
        cout<<sec()<<"s first matrix "<<raw<<" simple "<<full<<" SQ "<<un<<" classes "<<first.size()<<endl;
    }
    void accept(){
        ++fin;
        M b=tr(q);
        if(!simple(b))return;
        if(!match(gaps,all,all))return;
        ++matchok;
        if(!sq(q,b)||!sq(b,q))return;
        Pair data;
        if(weight(q)==minwt){
            if(can({q,{}}).p<p0 || can({b,{}}).p<p0)return;
        }
        data=can({p,q});
        if(symmetric&&can({pt,b})<data)return;
        if(minwt==weight(q)){
            if(can({q,{}}).p==p0 && can({q,p})<data)return;
            if(can({b,{}}).p==p0 && can({b,pt})<data)return;
        }
        seen.insert(data);
    }
    M pt{},p0{}; bool symmetric=false;
    // once records the column pairs meeting in exactly one placed row.
    // Every such pair still needs a second occurrence in some later row.
    void genq(int t,int tie,int one,int two,int tot,int holes,uint64_t used,uint64_t once){
        ++nodes;
        if(t==n){accept();return;}
        int least=t&&p[t-1]==p[t]?rank[0][q[t-1]]:V;
        int need=minwt-tot-reserve[t+1];
        for(int v:choices[p[t]]){
            if(wt(v)<need || (asc[v]&tie) || rank[0][v]>least)continue;
            uint64_t singles=(once&~cross[v])|(cross[v]&~used);
            if(singles&~possible[t+1])continue;
            if(t==n-2&&(one|v)!=all)continue;
            if(t==n-1&&(two|(one&v))!=all)continue;
            int gap=all^(p[t]|v),live=holes|gap;
            if(wt(live)<=t)continue;
            bool ok=true;
            for(int i=0;i<t;i++)if(wt(v&q[i])==1){ok=false;break;}
            if(!ok)continue;
            q[t]=v;gaps[t]=gap;
            genq(t+1,tie&~(v^(v>>1)),one|v,two|(one&v),tot+wt(v),live,used|cross[v],singles);
        }
    }
    void completeFirst(M a){
        p0=p=a;
        sort(p.begin(),p.end(),[](int a,int b){return wt(a)!=wt(b)?wt(a)>wt(b):a<b;});
        minwt=weight(p);
        reserve[n]=0;possible[n]=0;
        for(int i=n-1;i>=0;i--){
            reserve[i]=reserve[i+1]+n-1-wt(p[i]);
            possible[i]=possible[i+1]|cross[all^p[i]];
        }
        pt=tr(p);symmetric=(can({pt,{}}).p==p0);
        int tie=0;
        for(int j=0;j<n-1;j++)if(pt[j]==pt[j+1])tie|=1<<j;
        genq(0,tie,0,0,0,0,0,0);
    }
};
vector<Pair> allPairs(){
    auto base=make_unique<Catalog>();
    base->prepare();
    auto& order=base->catalog;
    sort(order.begin(),order.end(),[](M a,M b){
        return weight(a)!=weight(b)?weight(a)<weight(b):a<b;
    });
    vector<Pair> result;
    int count=0;
    #pragma omp parallel
    {
        auto machine=make_unique<Catalog>(*base);
        #pragma omp for schedule(dynamic,1) nowait
        for(size_t t=0;t<order.size();t++){
            machine->completeFirst(order[t]);
            #pragma omp critical
            {
                if(++count%500==0||count<=5||count==(int)order.size())
                    cout<<sec()<<"s first supports processed "<<count<<"/"<<order.size()<<endl;
            }
        }
        #pragma omp critical
        {result.insert(result.end(),machine->seen.begin(),machine->seen.end());}
    }
    sort(result.begin(),result.end());
    result.erase(unique(result.begin(),result.end()),result.end());
    cout<<sec()<<"s parallel catalog "<<result.size()<<endl;
    return result;
}

// Check whether a connected support could be the product of two
// transitions having blocks 2,2,2,3. We can safely use an overestimate.
struct Products{
    Canon can;
    M a{},q{},low{},high{},u{},v{};
    unordered_set<M,Hasher> list;
    set<array<int,n>> done;
    void finish(int t,int one,int two){
        if(t==n){
            if(shape(q)!=n||!unit(q))return;
            list.insert(can({q,{}}).p);
            return;
        }
        int last= t&&low[t]==low[t-1]&&high[t]==high[t-1]?q[t-1]:all;
        int either=high[t]^low[t];
        for(int z=either;;z=(z-1)&either){
            int x=z|low[t];bool ok=wt(x)>=2&&wt(x)<=n-3&&x<=last;
            if(t==n-2&&(one|x)!=all)ok=false;
            if(t==n-1&&(two|(one&x))!=all)ok=false;
            if(ok)for(int i=0;i<t;i++)if(wt(x&q[i])==1){ok=false;break;}
            if(ok){q[t]=x;finish(t+1,one|x,two|(one&x));}
            if(!z)break;
        }
    }
    void test(){
        array<int,n> key{};
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int z=wt(u[i]&v[j]);
            if(z)key[i]|=1<<j;
            if(z==1)key[i]|=1<<(n+j);
        }
        sort(key.begin(),key.end());
        if(!done.insert(key).second)return;
        for(int i=0;i<n;i++){low[i]=key[i]>>n;high[i]=key[i]&all;}
        if(shape(high)==n)finish(0,0,0);
    }
    void partition(int t,int free){
        if(!free){if(t!=n) abort();test();return;}
        if(t<3||t>=n-1||wt(free)!=n-t) abort();
        int f=free&-free;
        for(int z=free^f;z;z&=z-1){
            v[t]=v[t+1]=f|(z&-z);
            partition(t+2,free^v[t]);
        }
    }
    void gen(){
        if(n!=9)return;
        for(int s=0;s<2;s++){
            u[0]=7-s;u[1]=u[2]=7;
            for(int j=3;j<9;j+=2)u[j]=u[j+1]=3<<j;
            for(int x=1;x<V;x++)if(wt(x)==3){
                v[0]=v[1]=v[2]=x;
                partition(3,all^x);
                for(int y=x;y;y&=y-1){
                    v[0]=x^(y&-y);
                    partition(3,all^x);
                }
            }
        }
        cout<<"Connected products "<<list.size()<<" templates "<<done.size()<<endl;
    }
    bool generic(Pair p){
        if(n!=9)return false;
        int a=shape(p.p),b=shape(p.q);
        if(a==2223&&b==9)return !list.count(can({p.q,{}}).p);
        if(a==9&&b==2223)return !list.count(can({p.p,{}}).p);
        return false;
    }
};

// Seek a grid column through two fixed cells of two rows.
// A matrix has rows indexed by the second basis, columns by the first.
struct Transform {
    M p{},b{};
    int hit[V]={},force[V]={};
    uint64_t seen[V]={};
    uint64_t serial=0;
    vector<int> g[V];
    vector<pair<int,int>> blocks;
    void init(M first){
        p=first;b=tr(p);++serial;
        for(int x=1;x<V;x++){
            int t=x&(x-1),k=lo(x);
            force[x]=(force[t]&~b[k])|(b[k]&~hit[t]);
            hit[x]=hit[t]|b[k];
        }
        blocks.clear();
        int used=0;
        for(int x:p)if(!(used&x)){
            for(int z=0;z!=x;){z=x;for(int u:p)if(u&x)x|=u;}
            blocks.push_back({x,hit[x]});used|=x;
        }
    }
    // Possible images with no forbidden singleton contractions in either direction.
    const vector<int>& list(int x,const Transform& dual){
        if(seen[x]==serial)return g[x];
        seen[x]=serial;
        g[x].clear();
        int a=force[x],s=hit[x]^a;
        for(int t=s;;t=(t-1)&s){
            int u=t|a;
            if(wt(u)>=2&&wt(u)<=n-3 && !(dual.force[u]&~x) && !(x&~dual.hit[u])){
                // With a unique nonzero term the absolute value strictly
                // decreases, so the two directions cannot both be unique.
                bool ok=true;
                for(int v=force[x];v;v&=v-1)if(wt(p[lo(v)])>1 && (p[lo(v)]&dual.force[u]&x)){ok=false;break;}
                if(ok)g[x].push_back(u);
            }
            if(!t)break;
        }
        return g[x];
    }
    bool rankbound(int u,int x,int dim)const{
        if(dim<0)return false;
        int outside=hit[x]&~u;
        if(!outside)return true;
        if(!dim)return false;
        if(dim==1){
            int support=p[lo(outside)]&x;
            for(int v=outside&(outside-1);v;v&=v-1)if((p[lo(v)]&x)!=support)return false;
        }else if(wt(outside)>dim&&wt(x)>dim){
            // Selecting one row at a time and deleting its columns
            // constructs a triangular submatrix of nonzero determinant.
            int live=x;
            while(live){
                int pick=0,z=n+1;
                for(int t=outside;t;t&=t-1){
                    int w=p[lo(t)]&live;
                    if(w&&wt(w)<z){z=wt(w);pick=w;if(z==1)break;}
                }
                if(!pick)return true;
                if(--dim<0)return false;
                live^=pick;
            }
        }
        return true;
    }
};
constexpr int C=4*n+4*n*(n-1)/2+2*n*n,K=(C+63)/64;
struct Bits{
    uint64_t a[K]={};
    void set(int t){a[t>>6]|=1ull<<(t&63);}
    bool has(int t)const{return a[t>>6]>>(t&63)&1;}
    bool contains(const Bits&b)const{
        for(int j=0;j<K;j++)if(b.a[j]&~a[j])return false;
        return true;
    }
};
using Word=array<uint16_t,4>;
struct Choice{
    Word w;
    Bits cov{},strict{};
};
struct State{
    Bits have{},many{},strict{};
    State with(const Choice& ch)const{
        State out;
        for(int j=0;j<K;j++){
            out.have.a[j]=have.a[j]|ch.cov.a[j];
            out.many.a[j]=many.a[j]|(have.a[j]&ch.cov.a[j]);
            out.strict.a[j]=strict.a[j]|ch.strict.a[j];
        }
        return out;
    }
};
// Choose seven more members of the crossing column. A candidate
// may be used more than once because it describes only a support.
// The required incidences and co-occurrences are recorded in Bits.
struct Solver{
    Transform t[4];
    int i,j;
    M gap{};
    int calls=0;
    Bits want{},allowOne{};
    vector<Choice> words;
    Word asg[n];
    int picked[n]={};
    int keys[C],num[C];
    int visits=0,limit=25000;
    bool unknown=false;
    using Set=vector<int>;
    Set stacks[n];
    long long checked=0,total=0,totalwords=0,finished=0,valid=0;

    static int occ(int c,int u){return c*n+u;}
    static int both(int c,int u,int v){return 4*n+c*n*(n-1)/2+u*(u-1)/2+v;}
    static int pairid(int c,int u,int v){return 4*n+2*n*(n-1)+c*n*n+u*n+v;}
    void init(Pair data){
        t[0].init(data.p);t[1].init(data.q);t[2].init(t[0].b);t[3].init(t[1].b);
        for(int u=0;u<n;u++)gap[u]=all^(data.p[u]|data.q[u]);
    }
    Choice make(Word w,bool root){
        Choice z{};z.w=w;
        for(int c=0;c<4;c++){
            for(int m=w[c];m;m&=m-1){
                int u=lo(m);
                z.cov.set(occ(c,u));
                for(int r=m&(m-1);r;r&=r-1)z.cov.set(both(c,lo(r),u));
            }
        }
        for(int c=0;c<2;c++)for(int x=w[c];x;x&=x-1){
            int v=lo(x);
            for(int y=w[c+2];y;y&=y-1){
                int u=lo(y),d=pairid(c,u,v);
                z.cov.set(d);
                if(!root&&((t[c].force[w[c]]>>u&1)||(t[c+2].force[w[c+2]]>>v&1)))z.strict.set(d);
            }
        }
        return z;
    }
    void create(int row,int col){
        i=row;j=col;
        words.clear();want={};allowOne={};
        for(int c=0;c<4;c++)for(int u=0;u<n;u++){
            want.set(occ(c,u));if(u==(c<2?j:i))allowOne.set(occ(c,u));
        }
        for(int c=0;c<2;c++)for(int u=0;u<n;u++)for(int v=0;v<n;v++)if(t[c].p[u]>>v&1){
            want.set(pairid(c,u,v));allowOne.set(pairid(c,u,v));
        }
        asg[0]=Word{(uint16_t)(1<<j),(uint16_t)(1<<j),t[2].p[j],t[3].p[j]};
        asg[1]=Word{t[0].p[i],t[1].p[i],(uint16_t)(1<<i),(uint16_t)(1<<i)};
        int live=all^(1<<j);
        for(int x=live;x;x=(x-1)&live)if(wt(x)>=2&&wt(x)<=n-3){
            auto& g=t[0].list(x,t[2]);
            if(g.empty())continue;
            for(int y=live^x;y;y=(y-1)&(live^x))if(wt(y)>=2){
                auto& f=t[1].list(y,t[3]);
                for(int a:g)if(!(a>>i&1))for(int b:f)if(!(b>>i&1)&&!(a&b)){
                    Word w{(uint16_t)x,(uint16_t)y,(uint16_t)a,(uint16_t)b};
                    words.push_back(make(w,false));
                }
            }
        }
        totalwords+=words.size();
        fill_n(num,C,0);
        Set& r=stacks[2];r.clear();
        for(size_t u=0;u<words.size();u++){
            r.push_back(u);
            for(int v=0;v<K;v++){
                for(uint64_t a=words[u].cov.a[v];a;a&=a-1)num[64*v+__builtin_ctzll(a)]++;
            }
        }
        iota(keys,keys+C,0);
        sort(keys,keys+C,[&](int a,int b){return num[a]!=num[b] ? num[a]<num[b] : a<b;});
    }
    bool compat(const Word& a,const Word& b)const{
        for(int k=0;k<4;k++)if(wt(a[k]&b[k])==1)return false;
        for(int c=0;c<2;c++)if(t[c].blocks.size()>1){
            for(auto [x,y]:t[c].blocks){
                int u=x&a[c]&b[c],v=y&a[c+2]&b[c+2];
                if((!u&&wt(v)==1)||(!v&&wt(u)==1))return false;
            }
        }
        return true;
    }
    bool partial(int last){
        // Inspect every subset containing the new row. The two endpoints
        // are used separately as they are orthogonal to the column.
        for(int s=0;s<(1<<(last-2));s++){
            int size=1+wt(s);
            if(size<2)continue;
            Word dots{},live=asg[last];
            for(int r=s;r;r&=r-1){
                int k=lo(r)+2;
                for(int c=0;c<4;c++){
                    dots[c]|=live[c]&asg[k][c];live[c]|=asg[k][c];
                }
            }
            for(int c=0;c<4;c++){
                if(wt(live[c])<size)return false;
                if(!t[c].rankbound(live[c^2],live[c],wt(live[c])-size))return false;
                if(dots[c]&&wt(dots[c])<size){
                    int linked=bool(asg[last][c]&dots[c]);
                    for(int r=s;r;r&=r-1)linked+=bool(asg[lo(r)+2][c]&dots[c]);
                    if(linked>wt(dots[c]))return false;
                }
            }
        }
        return true;
    }
    function<bool()> strong;
    function<bool(int)> aspect;
    int gate=0;
    bool complete(){
        ++finished;
        for(int c=0;c<4;c++){
            M a{};
            for(int u=0;u<n;u++)a[u]=asg[u][c];
            M b=tr(a);
            if(!sq(a,b)||!sq(b,a))return false;
        }
        ++valid;++gate;
        return !strong||strong();
    }
    // A budget stop counts as possible. While branching on a required
    // feature, choose the first remaining word covering that feature.
    bool rec(int k,State now){
        if(++visits>limit){unknown=true;return true;}

        Bits need{};
        for(int v=0;v<K;v++){
            uint64_t unseen=want.a[v]&~now.have.a[v],once=now.have.a[v]&~now.many.a[v];
            need.a[v]=unseen|(once&(~allowOne.a[v]|now.strict.a[v]));
            if(k==n&&need.a[v])return false;
            if(k==n-1&&(unseen&~allowOne.a[v]))return false;
        }
        if(k>3&&aspect&&!aspect(k))return false;
        if(k==n)return complete();
        auto& avail=stacks[k];
        if(avail.empty())return false;
        if(k==n-1){
            for(int id:avail){
                const auto& z=words[id];
                if(!z.cov.contains(need))continue;
                asg[k]=z.w;picked[k]=id;
                if(rec(k+1,now.with(z)))return true;
            }
            return false;
        }
        int best=avail.size()+1,pivot=-1,tested=0;
        for(int t:keys)if(need.has(t)){
            int a=0;
            if(k==2)a=num[t];
            else for(int id:avail)if(words[id].cov.has(t)&&++a>=best)break;
            if(!a)return false;
            if(a<best){best=a;pivot=t;}
            if(best==1||++tested>12||k==2)break;
        }
        for(int id:avail)if(pivot==-1||words[id].cov.has(pivot)){
            auto& z=words[id];
            asg[k]=z.w;picked[k]=id;

            Set& next=stacks[k+1];next.clear();
            Bits reach{};
            for(int l:avail){
                if(l<id&&(pivot==-1||words[l].cov.has(pivot)))continue;
                if(!compat(words[l].w,z.w))continue;
                next.push_back(l);
                for(int v=0;v<K;v++)reach.a[v]|=words[l].cov.a[v];
            }
            if(next.empty())continue;
            State then=now.with(z);
            bool pass=true;
            for(int v=0;v<K;v++){
                auto once=then.have.a[v]&~then.many.a[v];
                auto req=(want.a[v]&~then.have.a[v])|(once&(~allowOne.a[v]|then.strict.a[v]));
                if(req&~reach.a[v]){pass=false;break;}
            }
            if(pass&&partial(k)&&rec(k+1,then))return true;
        }
        return false;
    }
    int test(int u,int v,int budget){
        assert(gap[u]>>v&1);
        visits=0;gate=0;unknown=false;limit=budget;
        create(u,v);++checked;
        State z;
        z=z.with(make(asg[0],true)).with(make(asg[1],true));
        bool win=rec(2,z);total+=visits;
        return unknown?-1:int(win);
    }
    int late=3;
    // In a cross-check run, record the failed zero positions of each
    // comparison we discard. These choices are only hints for a separate search.
#ifdef CROSSCHECK
    std::vector<int> failed;
#endif
    int assess(Pair p,int budget,int cap){
        init(p);
#ifdef CROSSCHECK
        failed.clear();
#endif
        // Remove zero edges which cannot appear in an assignment of
        // the seven other cells. Stop after cap expensive pivot tests.
        int us=0,ct=0;
        M done{},success{},unclear{};
        while(true){
            if(match(success,all,all))return 1;
            if(match(unclear,all,all))return -1;
            if(ct>=cap)return -1;
            int bi=-1,bj=-1,value=100000;
            M gt=tr(gap);
            for(int u=0;u<n;u++)for(int s=gap[u]&~done[u];s;s&=s-1){
                int v=lo(s);
                int cost=100*min(wt(gap[u]),wt(gt[v]))+5*max(wt(gap[u]),wt(gt[v]))+
                    (bool(unclear[u])?200:0)+abs(wt(p.p[u])-wt(p.q[u]));
                if(cost<value){bi=u;bj=v;value=cost;}
            }
            if(bi<0)return match(gap,all,all)?-1:0;
            int r=test(bi,bj,budget);++ct;
#ifdef CROSSCHECK
            if(!r) failed.push_back(9*bi+bj);
#endif
            int cols=0;
            for(int v=0;v<n;v++)if(t[2].p[v]==t[2].p[bj]&&t[3].p[v]==t[3].p[bj])cols|=1<<v;
            for(int u=0;u<n;u++)if(p.p[u]==p.p[bi]&&p.q[u]==p.q[bi]){
                done[u]|=cols;
                if(r==0)gap[u]&=~cols;
                else unclear[u]|=cols;
                if(r==1)success[u]|=cols;
            }
            if(r==0&&!match(gap,all,all))return 0;
            if(r==-1&&++us>=late)return -1;
        }
    }
};
// Two rows of a parallel support and the indicated matched columns j,i.
struct Two {
    int u,v,a,b;
    Two():u(0),v(0),a(0),b(0){}
    Two(int p,int q,int r,int s):u(p),v(q),a(r),b(s){}
    int first(int j)const{return (u>>j&1)+2*(v>>j&1);}
    int second(int i)const{return (a>>i&1)+2*(b>>i&1);}
    // The full 3 by 3 histogram orders the two rows. All counts
    // are at most 6 on actual supports, since each color occurs at least twice.
    uint32_t key(int j,int i)const{
        uint32_t z=0;
        for(int k=0;k<n;k++)z+=1u<<(3*(3*first(k)+second(k)));
        z|=unsigned(first(i)+3*second(j))<<27;
        return z;
    }
};
uint64_t duo(uint32_t x,uint32_t y){return (uint64_t(x)<<32)|y;}

struct Signs{
    unordered_set<uint32_t> leg;
    unordered_set<uint64_t> pairset;
    unordered_set<uint32_t> start;
    void collect(Pair p){
        M s=tr(p.p),t=tr(p.q),g{};
        for(int r=0;r<n;r++)g[r]=all^(p.p[r]|p.q[r]);
        for(int r=0;r<n;r++)for(int l=0;l<n;l++)if(r!=l){
            Two x(p.p[r],p.q[r],p.p[l],p.q[l]);
            Two xx(p.q[r],p.p[r],p.q[l],p.p[l]);
            for(int j=0;j<n;j++)if(!x.first(j))for(int i=0;i<n;i++)if(i!=j&&!x.second(i)){
                if(!match(g,all^(1<<r)^(1<<l),all^(1<<j)^(1<<i)))continue;
                Two y(s[j],t[j],s[i],t[i]);
                Two yy(t[j],s[j],t[i],s[i]);
                auto put=[&](uint32_t a,uint32_t b){
                    leg.insert(a);leg.insert(b);
                    pairset.insert(duo(a,b));pairset.insert(duo(b,a));
                };
                put(x.key(j,i),y.key(r,l));
                put(xx.key(j,i),yy.key(r,l));
            }
        }
    }
    void subkey(uint32_t key){
        if(!start.insert(key).second)return;
        for(int i=0;i<27;i+=3)if((key>>i)&7)subkey(key-(1u<<i));
    }
    void build(const vector<Pair>& active){
        // Keep all the generic signatures in memory between rounds.
        // On each update remove signatures from eliminated classes.
        for(auto p:active)collect(p);
        for(uint32_t x:leg){
            unsigned z=x>>27;
            uint32_t f=(1u<<(3*(z/3)))+(1u<<(9*(z%3)));
            subkey(x-f);
        }
        cout<<"signatures "<<leg.size()<<" "<<pairset.size()<<" partial "<<start.size()<<endl;
    }
    int mask(Two x,int j,int i)const{return leg.count(x.key(j,i));}
    int paired(Two x,int j,int i,Two y,int r,int l)const{
        return pairset.count(duo(x.key(j,i),y.key(r,l)));
    }
} signs;
// A second column must be possible through every other matched pair.
bool early(const Solver& s,int t,int extraRow=-1,int extraCol=-1) {
    // At every possible second column we know two rows of its
    // comparison with the current column, up to future entries.
    int rows=all^(1<<s.i),cols=all^(1<<s.j);
    M avail{};
    for(int u=rows;u;u&=u-1){
        int l=lo(u);
        for(int v=cols&s.gap[l];v;v&=v-1){
            int k=lo(v);
            if((l==extraRow)!=(k==extraCol))continue;
            int up=(s.asg[1][0]>>k&1)+2*(s.asg[1][1]>>k&1);
            int dn=(s.asg[0][2]>>l&1)+2*(s.asg[0][3]>>l&1);
            // Row 0 is E_k, its entry at position 1 is <E_k,A_i>.
            uint32_t key=(unsigned(up+3*dn))<<27;
            for(int i=2;i<t;i++){
                auto& w=s.asg[i];
                int x=(w[0]>>k&1)+2*(w[1]>>k&1);
                int y=(w[2]>>l&1)+2*(w[3]>>l&1);
                key+=1u<<(9*x+3*y);
            }
            if(signs.start.count(key))avail[l]|=1<<k;
        }
        if(!avail[l])return false;
    }
    return match(avail,rows,cols);
}
Two pairedwords(const Word &w,const Word &u,int c){return Two(w[c],w[c+1],u[c],u[c+1]);}
Two extracted(const Solver& s,int l,int k){
    Two a;
    for(int r=0;r<n;r++){
        a.u|=(s.asg[r][0]>>k&1)<<r;a.v|=(s.asg[r][1]>>k&1)<<r;
        a.a|=(s.asg[r][2]>>l&1)<<r;a.b|=(s.asg[r][3]>>l&1)<<r;
    }
    return a;
}
// Enumerate possible supports of one new vector in the first
// column basis, using both parallel rows as changes of basis.
struct Joint {
    Transform t[8];
    unordered_map<int,vector<int>> kept;
    void reset(const Solver& s){
        for(int c=0;c<4;c++){
            M b{};for(int u=0;u<n;u++)b[u]=s.asg[u][c];t[c].init(b);t[c+4].init(t[c].b);
        }
        kept.clear();
    }
    const vector<int>& choices(int c,int x,int a){
        int key=(c<<18)|(x<<9)|a;
        auto found=kept.find(key);
        if(found!=kept.end())return found->second;
        auto& store=kept[key];
        const auto& left=t[c].list(x,t[c+4]);
        const auto& right=t[c+2].list(a,t[c+6]);
        // The submask lists in Transform are generated in decreasing order.
        set_intersection(left.begin(),left.end(),right.begin(),right.end(),back_inserter(store),greater<int>());
        return store;
    }
};
struct Four {
    Solver left;
    unique_ptr<Solver> other[n][n];
    bool ready[n][n]={};
    Pair base{};
    int maxgates=500,subbudget=1000;
    unsigned long long probes=0,local=0,bad=0,miss=0,tries=0,expensive=0,valid=0,childvis=0,below=0,good=0;
    bool aborted=false;
    Joint extra;
    struct Options{
        int flags=0;
        int where=0;
    };
    vector<Options> can;
    int maskmatch(const Word& s,int l,int k){
        int live=0;
        for(int r=2;r<n;r++){
            const Word& t=left.asg[r];
            if(!left.compat(s,t))continue;
            int one=signs.mask(pairedwords(t,s,0),left.j,k);if(!one)continue;
            int two=signs.mask(pairedwords(t,s,2),left.i,l);if(!two)continue;
            live|=1<<r;
        }
        return live;
    }
    Options check(const Word& w,int l,int k,const Two& u,int mask){
        Options out;
        int live=maskmatch(w,l,k);
        if(!live)return out;
        const auto& g=extra.choices(0,w[0],w[2]);if(g.empty())return out;
        const auto& f=extra.choices(1,w[1],w[3]);if(f.empty())return out;
        for(int x:g)for(int y:f)if(!(x&y)){
            int labels=live&~(x|y);
            for(int z=labels;z;z&=z-1){
                int r=lo(z);
                Two a(u.u,u.v,x,y),b(u.a,u.b,x,y);
                int kept=mask&signs.mask(a,0,r)&signs.mask(b,1,r);
                out.flags|=kept;
                if(kept)out.where|=1<<r;
            }
        }
        return out;
    }
    Solver& child(int l,int k){
        auto &q=other[l][k];
        if(!q)q=make_unique<Solver>();
        if(!ready[l][k]){
            q->init(base);q->create(l,k);
            ready[l][k]=true;
        }
        return *q;
    }
    bool line(int l,int k){
        ++tries;
        auto u=extracted(left,l,k);
        int score=signs.mask(u,0,1);
        if(!score)return false;
        auto& q=child(l,k);
        auto& a=q.stacks[2];a.clear();
        can.clear();can.resize(q.words.size());
        for(size_t id=0;id<q.words.size();id++){
            auto o=check(q.words[id].w,l,k,u,score);
            if(o.flags){a.push_back(id);can[id]=o;}
        }
        if(a.empty())return false;
        ++below;
        q.aspect=[&](int size){return early(q,size,left.i,left.j);};
        q.strong=[&](){
            int flags=score;
            for(int v=2;v<n;v++)flags&=can[q.picked[v]].flags;
            if(!flags)return false;
            auto back=extracted(q,left.i,left.j);
            flags&=signs.paired(u,0,1,back,0,1);
            M choices{};
            if(!flags)return false;
            for(int v=2;v<n;v++)choices[v]=can[q.picked[v]].where;
            if(match(choices,all^3,all^3)){++good;return true;}
            return false;
        };
        State root;
        root=root.with(q.make(q.asg[0],true)).with(q.make(q.asg[1],true));
        q.visits=0;q.unknown=false;q.limit=subbudget;q.gate=0;
        bool ok=q.rec(2,root);childvis+=q.visits;
        if(q.unknown)++expensive;
        return ok;
    }
    bool probe(){
        ++probes;
        if(left.gate>maxgates){left.unknown=true;++bad;return true;}
        int rows=all^(1<<left.i),cols=all^(1<<left.j);
        M avail{},success{},done{};
        for(int x=rows;x;x&=x-1){
            int l=lo(x);
            for(int e=left.gap[l]&cols;e;e&=e-1){
                int k=lo(e);
                if(signs.mask(extracted(left,l,k),0,1))avail[l]|=1<<k;
            }
        }
        if(!match(avail,rows,cols))return false;
        ++local;extra.reset(left);
        for(;;){
            if(match(success,rows,cols)){++valid;return true;}
            int ai=-1,aj=-1,score=100000;
            M gt=tr(avail),st=tr(success);
            for(int x=rows;x;x&=x-1){
                int l=lo(x);
                for(int y=avail[l]&~done[l];y;y&=y-1){
                    int k=lo(y);
                    int cost=30*min(wt(avail[l]),wt(gt[k]))+max(wt(avail[l]),wt(gt[k]))+
                        110*(bool(success[l])+bool(st[k]));
                    if(cost<score){score=cost;ai=l;aj=k;}
                }
            }
            if(ai==-1)return false;
            bool ok=line(ai,aj);
            done[ai]|=1<<aj;
            if(ok)success[ai]|=1<<aj;
            else{
                avail[ai]^=1<<aj;
                if(!match(avail,rows,cols)){++miss;return false;}
            }
        }
    }
    int assess(Pair p,int limit,int late,int sub,int gates){
        base=p;memset(ready,0,sizeof ready);
        subbudget=sub;maxgates=gates;
        left.late=late;
        left.strong=[&](){return probe();};
        left.aspect=[&](int size){return early(left,size);};
        return left.assess(base,limit,81);
    }
};


// None of these stopping rules proves an exclusion. The Python
// checker verifies every case kept here, apart from the generic
// U,G class, which is covered directly by the graph proof.
pair<int,int> kinds(Pair d){
    int a=shape(d.p),b=shape(d.q);
    return {min(a,b),max(a,b)};
}
bool defer(Pair d){
    auto [a,b]=kinds(d);
    if(a==b&&(a==333||a==2223))return true;
    if(a==9&&b==333)return true;
    if(a==9&&b==225){
        Canon can;
        M z=shape(d.p)==225?d.p:d.q;
        M sample={480,480,400,400,96,12,12,3,3};
        if(can({z,{}}).p==can({sample,{}}).p)return true;
    }
    return false;
}
void report(const vector<Pair>& active){
    map<pair<int,int>,int> counts;
    int pending=0;
    for(auto p:active){counts[kinds(p)]++;pending+=!defer(p);}
    cout<<"  remaining "<<active.size()<<", pending "<<pending<<"."<<endl;
    for(auto [k,t]:counts)cout<<"  "<<k.first<<" / "<<k.second<<"  "<<t<<endl;
}
void reduceCases(vector<Pair>& active,int budget,int late,int sub=0,int limit=0){
    cout<<sec()<<"s input "<<active.size()<<" parameters "<<budget<<","<<late<<","<<sub<<","<<limit<<endl;
    vector<int> pass(active.size(),1);
    int completed=0;
#ifdef CROSSCHECK
    vector<vector<int>> trace(active.size());
#endif
    #pragma omp parallel
    {
        auto machine=make_unique<Four>();
        auto& solver=machine->left;
        solver.late=late;
        #pragma omp for schedule(dynamic,4)
        for(size_t u=0;u<active.size();u++){
            const Pair& p=active[u];
            if(sub==0)pass[u]=solver.assess(p,budget,n*n);
            else if(!defer(p))pass[u]=machine->assess(p,budget,late,sub,limit);
#ifdef CROSSCHECK
            if(!pass[u]){
                trace[u]=solver.failed;
                assert(!trace[u].empty());
            }
#endif
            #pragma omp critical
            {
                if(++completed%100000==0||(active.size()<1000&&completed%100==0))
                    cout<<sec()<<"s processed "<<completed<<"/"<<active.size()<<endl;
            }
        }
    }
    vector<Pair> out;
    for(size_t i=0;i<active.size();i++)if(pass[i])out.push_back(active[i]);
#ifdef CROSSCHECK
    std::ofstream dump("trace-"+std::to_string(budget)+".dat");
    assert(dump);
    size_t records=0,maxlen=0;
    for(const auto& row:trace){
        dump<<row.size();
        for(int id:row) dump<<" "<<id;
        dump<<"\n";
        records+=row.size();
        maxlen=max(maxlen,row.size());
    }
    dump.close();assert(dump);
    cout<<"Failure records "<<records<<" maximum length "<<maxlen<<endl;
#endif
    active.swap(out);
    cout<<sec()<<"s retained "<<active.size()<<endl;
}
int main(int argc,char **argv){
    if(argc>2){cerr<<"usage: ./order9 [threads] > run.log"<<endl;return 2;}
    omp_set_num_threads(argc==2?max(1,atoi(argv[1])):3);
    auto allpairs=allPairs();
    Products prod;
    prod.gen();
    vector<Pair> generic,active;
    for(auto p:allpairs)(prod.generic(p)?generic:active).push_back(p);
    cout<<"Generic U,G "<<generic.size()<<", others "<<active.size()<<endl;
    if(allpairs.size()!=1078227||generic.size()!=179767||prod.list.size()!=49){
        cerr<<"Unexpected catalog, reserved-class or product counts. No proof."<<endl;
        return 3;
    }
    // The following optional dump is for comparing implementations.
#ifdef CROSSCHECK
    ofstream data("parallel-check.bin",ios::binary);
    for(const Pair& p:allpairs)for(const auto& a:{p.p,p.q})
        data.write(reinterpret_cast<const char*>(a.data()),n*sizeof(uint16_t));
    data.close();
    if(!data)return 4;
#ifdef CATALOG_ONLY
    return 0;
#endif
#endif
    reduceCases(active,450,2);
    reduceCases(active,1500,5);
    reduceCases(active,6500,9);
    report(active);
    Signs common;
    for(auto p:generic)common.collect(p);
    for(auto params:vector<array<int,4>>{
            {9000,3,200,30},{32000,6,1000,120},{80000,4,1500,1000},
            {215000,7,3000,3500},{800000,9,18000,18000}}){
        if(all_of(active.begin(),active.end(),defer))break;
        signs=common;
        signs.build(active);
        reduceCases(active,params[0],params[1],params[2],params[3]);
        report(active);
    }
    if(!all_of(active.begin(),active.end(),defer)){
        cerr<<"Unclassified cases remain. No proof."<<endl;return 5;
    }
    for(const auto& d:active){
        cout<<"CASE ";print(d.p);cout<<" ";print(d.q);cout<<"\n";
    }
    cout<<"END "<<active.size()<<endl;
    return cout?0:6;
}
