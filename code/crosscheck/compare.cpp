#define main separate_main
// independent.cpp also includes the original file under its own #define.
// For this test use the first-support list exported by independent.cpp.
#undef main
#define SKIP_INDEPENDENT_MAIN
#include "independent.cpp"
namespace second {
using namespace independent;
using Key=std::array<uint32_t,9>;
struct KeyHash{
    size_t operator()(const Key&v) const{
        uint64_t z=0;
        for(uint64_t u:v) z=(z+u)*0x9e3779b97f4a7c15ULL;
        return z^(z>>29);
    }
};
uint64_t tags[64][2];
struct Representation{
    Key columns;
    uint64_t fingerprint[9];
    int end[9],count;
    void assign(const A& u,const A&v,const A&ut,const A&vt){
        std::fill_n(fingerprint,9,0);
        // Group columns by the degrees and colors of their neighbors.
        for(int i=0;i<9;i++){
            int t=pop(u[i])*8+pop(v[i]);
            for(int s=u[i];s;s&=s-1)fingerprint[idx(s)]+=tags[t][0];
            for(int s=v[i];s;s&=s-1)fingerprint[idx(s)]+=tags[t][1];
        }
        for(int j=0;j<9;j++){
            uint32_t mask=ut[j]|(vt[j]<<9);
            uint64_t label=fingerprint[j];
            int i=j;
            while(i>0&&(fingerprint[i-1]>label||(fingerprint[i-1]==label&&columns[i-1]>mask))){
                columns[i]=columns[i-1];fingerprint[i]=fingerprint[i-1];--i;
            }
            columns[i]=mask;fingerprint[i]=label;
        }
        count=1;
        for(int j=0,k;j<9;j=k){
            int copies=1;
            for(k=j+1;k<9&&fingerprint[k]==fingerprint[j];++k){
                if(columns[k]==columns[k-1])copies++;else copies=1;
                count=count*(k+1-j)/copies;
            }
            end[j]=k;
        }
    }
    void visit(int p,Key &best){
        while(p<9&&end[p]==p+1)++p;
        if(p==9){
            Key rows{};
            for(int col=0;col<9;col++){
                for(int s=columns[col]&511;s;s&=s-1) rows[idx(s)]|=1u<<col;
                for(int s=columns[col]>>9;s;s&=s-1) rows[idx(s)]|=1u<<(col+9);
            }
            std::sort(rows.begin(),rows.end());
            best=std::min(best,rows);return;
        }
        do visit(end[p],best);while(std::next_permutation(columns.begin()+p,columns.begin()+end[p]));
    }
};
long long normals=0,allperm=0;
Key form(const A& x,const A& y,const A& xt,const A&yt,bool sameweight){
    Representation r[4];
    r[0].assign(x,y,xt,yt);r[1].assign(xt,yt,x,y);
    int cost=std::min(r[0].count,r[1].count);
    if(sameweight){
        r[2].assign(y,x,yt,xt);r[3].assign(yt,xt,y,x);
        cost=std::min({cost,r[2].count,r[3].count});
    }
    Key best;best.fill(1<<18);
    ++normals;
    for(int i=0;i<(sameweight?4:2);i++)if(r[i].count==cost){
        allperm+=cost;
        r[i].visit(0,best);
    }
    return best;
}
using Big=unsigned __int128;
struct Domain{
    int mask[128],len=0;
    Big compatible[512]{},sorted[256]{},enough[7]{};
    void create(int p){
        for(int y=511;y>=0;--y)if(!(p&y)&&(p|y)!=511&&pop(y)>=2){
            assert(len<128);
            auto bit=Big(1)<<len;
            mask[len++]=y;
            for(int x=0;x<=511;x++)if(pop(x&y)!=1)compatible[x]|=bit;
            for(int t=0;t<256;t++)if(!(y&~(y>>1)&t))sorted[t]|=bit;
            for(int w=0;w<=pop(y);w++)enough[w]|=bit;
        }
    }
};
uint64_t together[512];
Domain all_domains[512];
std::unordered_map<Key,bool,KeyHash> index;
long long marked=0,complete=0,simple=0,invalid=0,nodes=0;
int total(A a){int sum=0;for(int u:a)sum+=pop(u);return sum;}
void accept(A p,A q,A pt,int diff){
    ++complete;
    A qt=flip(q);
    if(!basic(qt)||!matched(p,q))return;
    ++simple;
    Key code=form(p,q,pt,qt,diff==0);
    auto entry=index.find(code);
    if(entry!=index.end()){
        if(!entry->second){entry->second=true;++marked;}
        return;
    }
    if(!dimension(q,qt)||!dimension(qt,q)){++invalid;return;}
    std::cerr<<"MISSING VALID PAIR"<<std::endl;
    print(p);std::cout<<" ";print(q);std::cout<<std::endl;abort();
}
struct Generator{
    A p,pt,q;
    int tail[10],atleast1[10],atleast2[10];
    uint64_t last[9],allowed[9];
    void next(int d,int diff,int tie,int prev,int zero,int single,uint64_t used,uint64_t need){
        ++nodes;
        if(d==9){assert(!zero&&!single&&!need&&diff<=0);accept(p,q,pt,diff);return;}
        const Domain&choices=all_domains[p[d]];
        int min=std::max(2,diff-tail[d+1]);
        if(min>6)return;
        Big candidate=choices.enough[min]&choices.sorted[tie];
        if(d>0&&p[d-1]==p[d])candidate&=(~Big(0))<<prev;
        for(int h=0;h<d && candidate;h++)candidate &= choices.compatible[q[h]];
        uint64_t must=need&last[d];
        int forced=(zero&~atleast2[d+1])|(single&~atleast1[d+1]);
        for(;candidate;candidate&=candidate-1){
            auto low=(uint64_t)candidate;
            int k=low?__builtin_ctzll(low):64+__builtin_ctzll((uint64_t)(candidate>>64));
            int v=choices.mask[k];
            if(forced&~v)continue;
            uint64_t pairs=together[v];
            if((must&~pairs)||(pairs&last[d]&~used))continue;
            if(zero&~atleast1[d+1]&v)continue;
            q[d]=v;
            next(d+1,diff-pop(v),tie&~(v^(v>>1)),k,zero&~v,
                 (single&~v)|(zero&v),used|pairs,(need&~pairs)|(pairs&~used));
        }
    }
    void generate(A first){
        auto t=flip(first);
        std::sort(t.begin(),t.end());
        p=flip(t);
        std::sort(p.begin(),p.end(),[](int a,int b){return pop(a)!=pop(b)?pop(a)>pop(b):a>b;});
        pt=flip(p);
        int tie=0;
        for(int j=1;j<9;++j)if(pt[j-1]==pt[j])tie+=1<<(j-1);
        tail[9]=atleast1[9]=atleast2[9]=0;
        uint64_t used=0;
        for(int d=8;d>=0;d--){
            int open=511^p[d];
            tail[d]=tail[d+1]+pop(open)-1;
            atleast2[d]=atleast2[d+1]|(open&atleast1[d+1]);
            atleast1[d]=atleast1[d+1]|open;
            last[d]=together[open]&~used;
            used|=together[open];
        }
        next(0,total(p),tie,0,511,0,0,0);
    }
};
void run(){
    std::mt19937_64 rng(314159);
    for(auto &row:tags)for(auto &h:row)h=rng();
    for(int s=0;s<512;++s){
        int n=0;
        for(int i=0;i<9;++i)for(int j=i+1;j<9;++j){
            if((s>>i&1)&&(s>>j&1))together[s]|=1ull<<n;
            n++;
        }
        if(pop(s)>=2&&pop(s)<=6)all_domains[s].create(s);
    }
    std::ifstream input("parallel-check.bin",std::ios::binary);
    index.reserve(1100000);
    A x,y;
    while(input.read((char*)x.data(),18)){
        input.read((char*)y.data(),18);
        assert(input&&basic(x)&&basic(y)&&total(x)<=total(y));
        for(int i=0;i<9;i++)assert(!(x[i]&y[i]));
        auto xt=flip(x),yt=flip(y);
        assert(basic(xt)&&basic(yt)&&matched(x,y));
        auto shape=form(x,y,xt,yt,total(x)==total(y));
        bool unique=index.emplace(shape,false).second;
        if(!unique){std::cerr<<"DUPLICATE"<<std::endl;abort();}
        if(index.size()%200000==0)std::cout<<sec()<<"s, indexed "<<index.size()<<" permutations "<<allperm<<std::endl;
    }
    std::cout<<sec()<<"s, "<<index.size()<<" pair classes."<<std::endl;
    std::ifstream file("first-forms.txt");
    std::vector<A> supports;
    while(file>>x[0]){
        for(int j=1;j<9;j++)file>>x[j];
        supports.push_back(x);
    }
    assert(supports.size()==3858);
    std::sort(supports.begin(),supports.end(),[](A a,A b){return total(a)!=total(b)?total(a)<total(b):a<b;});
    Generator test;
    int k=0;
    for(A p:supports){
        test.generate(p);++k;
        if(k<20||k%300==0||k==3858){
            std::cout<<sec()<<"s, "<<k<<" supports, "<<nodes<<" nodes, "<<complete<<" leaves, "
                     <<simple<<" matched, "<<invalid<<" new invalid, "<<marked<<" indexed hit"<<std::endl;
        }
    }
    assert(index.size()==marked && marked==1078227);
    std::cout<<"Catalog equivalence classes agree exactly."<<std::endl;
}
}
int main(){second::run();}
