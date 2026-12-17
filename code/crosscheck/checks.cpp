#define SKIP_INDEPENDENT_MAIN
#include "independent.cpp"
namespace targeted {
using namespace independent;
long long tested=0;
void transform(const A& a){
    auto b=flip(a);assert(a==flip(b));
    Transform forward,back; forward.init(a);back.init(b);
    for(int x=0;x<512;x++){
        int req=0,hit=0;
        for(int i=0;i<9;i++){
            int t=pop(x&a[i]);req|=(t==1)<<i;hit|=(t>0)<<i;
        }
        assert(req==forward.force[x]&&hit==forward.hit[x]);
    }
    for(int x=0;x<512;x++)if(pop(x)>=2&&pop(x)<=6){
        auto &values=forward.list(x,back);
        assert(std::is_sorted(values.rbegin(),values.rend()));
        std::set<int> options(values.begin(),values.end());
        assert(options.size()==values.size());
        for(int y=0;y<512;y++){
            ++tested;
            bool ok=pop(y)>=2&&pop(y)<=6;
            for(int i=0;i<9&&ok;i++){
                int k=pop(a[i]&x),h=pop(b[i]&y);
                if((k==1&&!(y>>i&1)) || (k==0&&(y>>i&1)))ok=false;
                if((h==1&&!(x>>i&1)) || (h==0&&(x>>i&1)))ok=false;
            }
            if(ok)for(int i=0;i<9;i++)if(pop(a[i]&x)==1){
                int j=idx(a[i]&x);
                if(pop(b[j]&y)==1&&pop(a[i])>=2)ok=false;
            }
            assert(ok==(options.count(y)==1));
        }
    }
}
using Letters=std::array<std::array<unsigned,9>,9>;
using Hist=std::array<int,9>;
uint32_t encode(const Hist &h,int first,int second){
    uint32_t result=3*second+first;
    for(int i=8;i>=0;i--)result=result*8+h[i];
    return result;
}
long long testedmarks=0;
uint32_t reference(const Letters &a,int i,int k,int j,int l){
    assert(i!=k&&j!=l&&a[i][j]==0&&a[k][l]==0);
    Hist count{};
    for(int w=0;w<9;w++)++count[3*a[i][w]+a[k][w]];
    return encode(count,a[i][l],a[k][j]);
}
void allMatch(const Letters &a,std::array<int,9>&m,int d,int used,
              std::set<std::array<int,4>> &out){
    if(d==9){
        for(int i=0;i<9;i++)for(int k=0;k<9;k++)if(i!=k)out.insert({i,k,m[i],m[k]});
        return;
    }
    for(int j=0;j<9;j++)if(!(used>>j&1)&&!a[d][j]){
        m[d]=j;allMatch(a,m,d+1,used|(1<<j),out);
    }
}
long long earlycount=0;
void checkearly(const Letters &a,int i,int k,int j,int l){
    // Put the two marked cells first. Isolate key formation by giving the eight
    // prospective second matches copies of one actual signature.
    Solver s;s.i=0;s.j=0;s.asg[0]={1,1,0,0};s.asg[1]={0,0,1,1};
    for(int w=0;w<9;w++)s.gap[w]=1<<w;
    int pos=2;
    for(int w=0;w<9;w++){
        int r=w==j?0:w==l?1:pos++;
        if(r>=2)s.asg[r]={};
        if(a[i][w])s.asg[r][a[i][w]-1]=510;
        if(a[k][w])s.asg[r][a[k][w]+1]=510;
    }
    auto actual=extracted(s,1,1);assert(actual.key(0,1)==reference(a,i,k,j,l));
    for(int d=2;d<=9;d++){
        assert(early(s,d)&&early(s,d,2,2));
        ++earlycount;
    }
}
void compare_signs(std::vector<Pair> cases){
    signs=Signs{};signs.build(cases);
    std::unordered_set<uint32_t> leg,start;
    std::unordered_set<uint64_t> pairset;
    for(const Pair&p:cases)for(bool swap:{false,true}){
        Letters a{},b{};
        for(int i=0;i<9;i++)for(int j=0;j<9;j++){
            a[i][j]=b[j][i]=(p.p[i]>>j&1)?1+swap:(p.q[i]>>j&1)?2-swap:0;
        }
        std::set<std::array<int,4>> marks;
        std::array<int,9> m;
        allMatch(a,m,0,0,marks);
        for(auto [i,k,j,l]:marks){
            auto u=reference(a,i,k,j,l),v=reference(b,j,l,i,k);
            pairset.insert(((uint64_t)u<<32)+v);pairset.insert(((uint64_t)v<<32)+u);
            ++testedmarks;
            if(testedmarks%499==0){checkearly(a,i,k,j,l);checkearly(b,j,l,i,k);}
            auto add=[&](const Letters& mat,int r,int t,int c,int e,uint32_t key){
                if(!leg.insert(key).second)return;
                for(int chosen=0;chosen<128;chosen++){
                    Hist hist{};int bit=0;
                    for(int w=0;w<9;w++)if(w!=c&&w!=e){
                        if(chosen>>bit&1)hist[3*mat[r][w]+mat[t][w]]++;
                        bit++;
                    }
                    start.insert(encode(hist,mat[r][e],mat[t][c]));
                }
            };
            add(a,i,k,j,l,u);add(b,j,l,i,k,v);
        }
    }
    assert(signs.leg==leg&&signs.start==start&&signs.pairset==pairset);
    std::cout<<"Reference signatures match on "<<cases.size()<<" pairs, "<<testedmarks
             <<" ordered extendible marks, "<<earlycount<<" partial-prefix tests"<<std::endl;
}
void run(){
    std::vector<Pair> cases;
    std::ifstream in("parallel-check.bin",std::ios::binary);
    std::mt19937 rng(1933);
    std::uniform_int_distribution<int> offset(0,1078226);
    for(int i=0;i<128;i++){
        Pair p;
        in.seekg(36LL*offset(rng));
        in.read((char*)p.p.data(),18);in.read((char*)p.q.data(),18);
        assert(in);
        cases.push_back(p);
        if(i<24)for(A x:{p.p,p.q})transform(x);
    }
    A intersection1={1,6,6,24,24,480,480,480,480};
    A intersection2={2,12,12,49,49,49,448,448,448};
    for(A x:{intersection1,intersection2}){transform(x);transform(flip(x));}
    std::cout<<"Transform tests "<<tested<<std::endl;
    compare_signs(cases);
}
}
int main(){targeted::run();}
