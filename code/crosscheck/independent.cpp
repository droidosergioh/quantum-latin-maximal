#define main original_entry
#include "../nine/order9.cpp"
#undef main
#include <sstream>
#include <random>
namespace independent {
using A=std::array<uint16_t,9>;
using Partition=std::vector<int>;
using Limits=std::pair<A,A>;
int pop(int x) {return __builtin_popcount(x);}
int idx(int x) {assert(x); return __builtin_ctz(x);}
A flip(A a) {
    A t{};
    for(int col=0;col<9;col++)for(int row=0;row<9;row++)
        if(a[row]&(1<<col)) t[col] += 1<<row;
    return t;
}
Partition parts(A a){
    auto b=flip(a);
    Partition result;
    int seen=0;
    for(int i=0;i<9;i++)if(!(seen>>i&1)){
        int found=1<<i, known=0;
        while(known!=found){
            int k=idx(found^known); known+=1<<k;
            for(int j=0;j<9;j++)if(b[k]>>j&1) found|=a[j];
        }
        seen|=found; result.push_back(found);
    }
    return result;
}
int sizes(Partition p){
    int sign=0;
    for(auto g:p)sign+=1<<(3*(pop(g)-1));
    return sign;
}
const int U=3*8+64,T=3*64,Five=2*8+(1<<12),H=1<<24;
char kind(Partition p){
    int x=sizes(p);
    if(x==U)return 'U';
    if(x==T)return 'T';
    if(x==Five)return 'V';
    if(x==H)return 'H';
    return '?';
}
bool basic(A a) {
    for(int j=0;j<9;j++){
        if(pop(a[j])<2 || pop(a[j])>6)return false;
        for(int i=0;i<j;i++)if(pop(a[i]&a[j])==1)return false;
    }
    return true;
}
bool dimension(A a,A b) {
    for(int s=1;s<=511;s++){
        int allcols=0, shared=0, outside=0;
        for(int i=0;i<9;i++){
            if(s>>i&1){
                shared |= allcols & a[i];
                allcols |= a[i];
            }else outside |= a[i];
        }
        const int d=pop(s);
        if(pop(allcols)<d || (pop(allcols)==d && (outside&allcols)))return false;
        int nlinked=0;
        for(int k=0;k<9;k++)if((s>>k&1) && (a[k]&shared)) nlinked++;
        if(nlinked>pop(shared))return false;
        if(nlinked && nlinked==pop(shared)){
            for(int i=0;i<9;++i)if(shared>>i&1)
                for(int j=0;j<i;++j)if((shared>>j&1)&&pop(b[i]&b[j]&s)==1)return false;
        }
    }
    return true;
}
bool allowed(A a) {
    if(!basic(a))return false;
    A b=flip(a);
    return basic(b)&&dimension(a,b)&&dimension(b,a);
}
// Independent binary normal form. All column orders respecting a fixed
// degree signature, sorting rows only at leaves, no greedy row decisions.
long long permutations=0;
struct Normal{
    A best,columns;
    std::vector<std::pair<int,int>> groups;
    Normal(A a){
        best.fill(512);
        auto b=flip(a);
        std::map<int,std::vector<int>> byNeighbours;
        for(auto col:b){
            int tag=0;
            for(int i=0;i<9;i++) if(col>>i&1) tag+=1<<(3*(pop(a[i])-2));
            byNeighbours[tag].push_back(col);
        }
        int k=0;
        for(auto &entry:byNeighbours){
            auto&v=entry.second;
            std::sort(v.begin(),v.end());
            int prev=k;
            for(int z:v)columns[k++]=z;
            groups.emplace_back(prev,k);
        }
        order(0);
    }
    void order(unsigned i){
        if(i==groups.size()){
            A x=flip(columns); std::sort(x.begin(),x.end()); best=std::min(best,x);
            ++permutations;return;
        }
        auto [start,stop]=groups[i];
        do order(i+1); while(std::next_permutation(columns.begin()+start,columns.begin()+stop));
    }
};
A normal(A a){return Normal(a).best;}
A unoriented(A a){return std::min(normal(a),normal(flip(a)));}
struct First{
    A a{};
    std::vector<int> choices[9];
    std::set<A> out;
    long long terminal=0,simple=0,survivors=0;
    First(){
        for(int w=2;w<=6;++w)for(int m=511;m>=0;--m)if(pop(m)==w)choices[0].push_back(m);
    }
    // Require doubly ordered arrays, no maximization of a future row over tied groups.
    void visit(int d,int left,int tied,int never,int once){
        for(int which=0;which<(int)choices[d].size();++which){
            int m=choices[d][which];
            if(pop(m)*(9-d)>left)break;
            if((m&~(m>>1))&tied)continue;
            int missing=never&~m, singles=(once&~m)|(never&m);
            if((d>=7&&missing)||(d==8&&singles))continue;
            a[d]=m;
            if(d==8){
                ++terminal;
                if(!basic(flip(a)))continue;
                ++simple;
                if(!allowed(a))continue;
                ++survivors;out.insert(unoriented(a));continue;
            }
            auto &below=choices[d+1];
            below.clear();
            for(size_t j=which;j<choices[d].size();++j){
                int y=choices[d][j];
                if(pop(m&y)!=1)below.push_back(y);
            }
            visit(d+1,left-pop(m),tied&~(m^(m>>1)),missing,singles);
        }
    }
};
std::vector<Partition> partitions;
void create(int free,Partition &p){
    if(!free){
        if(kind(p)!='?')partitions.push_back(p);
        return;
    }
    int start=free&-free;
    for(int sub=free;sub;sub=(sub-1)&free){
        if(!(sub&start) || (pop(sub)!=2&&pop(sub)!=3&&pop(sub)!=5))continue;
        p.push_back(sub);create(free-sub,p);p.pop_back();
    }
}
std::vector<A> supports(const Partition &p) {
    assert(kind(p)=='U');
    A x{};
    int t=-1;
    for(int m:p)for(int i=0;i<9;i++)if(m>>i&1){
        x[i]=m;
        if(pop(m)==3)t=i;
    }
    std::vector<A> ans{x};
    int triple=x[t];
    for(int c=0;c<9;c++)if(triple>>c&1){
        x[t]^=1<<c;ans.push_back(x);x[t]^=1<<c;
    }
    return ans;
}
void products(){
    std::set<Limits> templates;
    auto first=supports({7,24,96,384});
    int total=0;
    for(auto &p:partitions)if(kind(p)=='U'){
        for(auto &side:supports(p))for(int select:{0,1}){
            ++total;
            A lo{}, hi{};
            for(int r=0;r<9;r++)for(int c=0;c<9;c++){
                int k=pop(first[select][r]&side[c]);
                lo[r]|=(k==1)<<c;hi[r]|=(k!=0)<<c;
            }
            if(parts(hi).size()==1)templates.insert({lo,hi});
        }
    }
    std::set<A> seen,forms;
    long long candidates=0;
    for(auto [lo,hi]:templates){
        std::vector<std::pair<int,int>> var;
        for(int r=0;r<9;r++)for(int c=0;c<9;c++)if((lo[r]^hi[r])>>c&1)var.emplace_back(r,1<<c);
        assert(var.size()<20);
        for(int i=0;i<1<<(int)var.size();i++){
            if(i){auto [r,v]=var[idx(i)];lo[r]^=v;} // Gray order
            ++candidates;
            if(!basic(lo)||!basic(flip(lo))||parts(lo).size()!=1||!seen.insert(lo).second)continue;
            if(allowed(lo))forms.insert(normal(lo));
        }
    }
    std::cout<<"products: setups "<<total<<" connected templates before quotient "<<templates.size()
             <<" Gray candidates "<<candidates<<" distinct basic "<<seen.size()<<" forms "<<forms.size()<<std::endl;
    Products paper;paper.gen();
    std::set<A> theirs;
    for(auto a:paper.list)theirs.insert(normal(a));
    assert(forms==theirs);
    for(auto a:forms)assert(forms.count(normal(flip(a))));
    // Use this product list to partition the actual catalog for columns.cpp.
    // Keep an entry unless one support is U and its connected partner lies
    // outside all 49 possible connected product forms.
    assert(forms.size()==49);
    std::ifstream in("parallel-check.bin",std::ios::binary);
    std::ofstream out("active.dat",std::ios::binary);
    assert(in && out);
    A a{},b{};
    size_t kept=0, reserved=0;
    while(in.read(reinterpret_cast<char*>(a.data()),18)){
        in.read(reinterpret_cast<char*>(b.data()),18);
        assert(in);
        const char x=kind(parts(a)),y=kind(parts(b));
        if((x=='U'&&y=='H'&&!forms.count(normal(b)))||
           (x=='H'&&y=='U'&&!forms.count(normal(a)))){
            ++reserved;
            continue;
        }
        ++kept;
        for(const auto& z:{a,b})out.write(reinterpret_cast<const char*>(z.data()),18);
    }
    out.close();
    assert(in.eof()&&in.gcount()==0&&out);
    std::cout<<"Separate partition reserved "<<reserved<<", active "<<kept<<std::endl;
    assert(kept==898460&&reserved==179767);
}
void supports1(){
    First ref;
    ref.visit(0,36,255,511,0);
    std::cout<<"independent first ordered "<<ref.terminal<<" simple "<<ref.simple
             <<" admissible "<<ref.survivors<<" forms "<<ref.out.size()<<" permutations "<<permutations<<std::endl;
    std::ofstream output("first-forms.txt");
    for(auto a:ref.out){for(int u:a)output<<u<<" ";output<<"\n";} output.close();
    auto given=std::make_unique<Catalog>();given->prepare();
    std::set<A> theirs;
    for(A a:given->catalog){assert(allowed(a));theirs.insert(unoriented(a));}
    assert(theirs==ref.out);
    std::cout<<"All first supports coincide."<<std::endl;
}
struct Constraint {
    uint64_t same=0, must=0;
    int width=0, allowed=0,index=0;
};
std::vector<Constraint> constraints(A a){
    auto b=flip(a);
    auto block=parts(a);
    std::vector<Constraint> result;
    for(int q=0;q<int(partitions.size());q++){
        auto &p=partitions[q]; Constraint c; c.index=q;
        c.allowed=kind(p)=='V'?4:3;
        for(int z:p){
            if(pop(z)==2){
                if(std::find(block.begin(),block.end(),z)!=block.end())c.width=99;
                c.width=std::max(c.width,pop(b[idx(z)]^b[idx(z&(z-1))]));
            }
            int pairindex=0;
            for(int i=0;i<9;i++)for(int j=0;j<i;j++){
                if(z>>i&1 && z>>j&1) c.same|=1ull<<pairindex;
                if(pop(z&a[i]&a[j])==1) c.must|=1ull<<pairindex;
                ++pairindex;
            }
        }
        if(c.width<=4)result.push_back(c);
    }
    return result;
}
using Path=std::pair<int,int>;
long long pathcount=0;
std::vector<Path> paths(A x){
    auto rows=constraints(flip(x)),cols=constraints(x);
    std::vector<Path> result;
    for(const Constraint &r:rows)for(const Constraint &c:cols){
        ++pathcount;
        if((r.must&~c.same)||(c.must&~r.same)||r.width>c.allowed||c.width>r.allowed)continue;
        bool ok=true;
        for(int i:partitions[r.index])for(int j:partitions[c.index]){
            int rows=0,cols=0;
            for(int v=0;v<9;v++)if(i>>v&1)for(int w=0;w<9;w++)if((j&x[v])>>w&1){
                rows|=1<<v;cols|=1<<w;
            }
            if(pop(rows)==1||pop(cols)==1)ok=false;
        }
        if(ok)result.push_back({r.index,c.index});
    }
    return result;
}
bool matched(A x,A y){
    // Augment using successively discovered reachable columns.
    A holes;
    for(int j=0;j<9;++j)holes[j]=511^(x[j]|y[j]);
    int owner[9];std::fill_n(owner,9,-1);
    for(int newrow=0;newrow<9;++newrow){
        bool seen[9]={};
        std::function<bool(int)> enlarge=[&](int row){
            for(int k=0;k<9;k++)if((holes[row]>>k&1)&&!seen[k]){
                seen[k]=true;
                if(owner[k]==-1||enlarge(owner[k])){
                    owner[k]=row;return true;
                }
            }
            return false;
        };
        if(!enlarge(newrow))return false;
    }
    return true;
}
void profiles(){
    std::map<char,int> totals;
    for(auto &p:partitions)totals[kind(p)]++;
    for(auto entry:totals)std::cout<<"parts "<<entry.first<<" "<<entry.second<<std::endl;
    assert(partitions.size()==1918);
    auto us=supports({7,24,96,384});
    for(auto u:us)assert(paths(u).empty());
    A v={480,480,400,400,96,12,12,3,3};
    auto vp=paths(v);assert(vp.size()==16);
    std::map<std::string,int> which;
    for(auto [i,j]:vp)which[std::string{kind(partitions[i]),kind(partitions[j])}]++;
    for(auto entry:which)std::cout<<"V target "<<entry.first<<" "<<entry.second<<std::endl;
    for(bool left:{false,true})for(char t:{'V','T'}){
        std::map<int,int> occur;int count=0;
        for(auto [i,j]:vp){
            const auto &p=partitions[left?i:j];
            if(kind(p)!=t)continue;
            ++count;for(int z:p)occur[z]++;
        }
        std::cout<<(left?"rows":"columns")<<" "<<t<<":";
        for(auto [z,m]:occur)if(m==count)std::cout<<" "<<z;
        std::cout<<std::endl;
    }
    std::ifstream in("residual.txt");
    std::map<std::string,int> results;
    std::map<std::pair<std::string,int>,int> counts;
    std::set<std::pair<A,A>> seen;
    auto read=[](std::istream &in){
        A a; std::string s;in>>s;std::replace(s.begin(),s.end(),',',' ');
        std::istringstream parser(s);for(auto &u:a) {parser>>u;assert(parser);}
        return a;
    };
    for(std::string tag;in>>tag;){
        if(tag=="END"){int num;in>>num;assert(num==242&&seen.size()==242);break;}
        assert(tag=="CASE");
        A a=read(in),b=read(in);
        assert(seen.insert({a,b}).second && allowed(a) && allowed(b) && matched(a,b));
        for(int k=0;k<9;k++)assert(!(a[k]&b[k]));
        if(kind(parts(a))=='H')std::swap(a,b);
        std::string code{kind(parts(a)),kind(parts(b))};results[code]++;
        if(code=="VH")assert(normal(a)==normal(v));
        if(code[1]=='H'){
            auto sol=paths(b);
            counts[{code,sol.size()}]++;
            assert(sol.size()<=1 && (code[0]!='V'||sol.empty()));
            for(auto [i,j]:sol)assert(kind(partitions[i])=='T'&&kind(partitions[j])=='T');
        }
    }
    assert(seen.size()==242);
    for(auto [tag,n]:results)std::cout<<tag<<" count "<<n<<std::endl;
    for(auto [k,n]:counts)std::cout<<k.first<<" paths "<<k.second<<" count "<<n<<std::endl;
    std::cout<<pathcount<<" ordered partition comparisons after plane & width prefilter"<<std::endl;
}
}
#ifndef SKIP_INDEPENDENT_MAIN
int main(int argc,char **argv){
    using namespace independent;
    Partition p; create(511,p);
    for(int r=1;r<argc;r++){
        std::string key(argv[r]);
        if(key=="first")supports1();
        else if(key=="prod")products();
        else if(key=="res")profiles();
        else return 2;
        std::cout<<"time "<<sec()<<std::endl;
    }
}

#endif
