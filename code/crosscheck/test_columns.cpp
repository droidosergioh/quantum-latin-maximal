// Positive and negative controls for both crossing-column searches.
#define main enumeration_entry
#include "../nine/order9.cpp"
#undef main
#define main verification_entry
#include "columns.cpp"
#undef main

namespace tests {
using replay::Input;
using replay::Line;
using replay::Row;

// Split E into blocks 012, 345, 678 in both colors. Use full 3 by 3
// changes of basis. A block h lives in block h of E in the first color
// and in h+1 (mod 3) in the second. B contains E_6 and A_0. Its
// remaining entries have the following three support words. In each
// color these arise by choosing general bases in the three blocks,
// restricted to the orthogonal complement of any fixed endpoint there.
// This is a feasible local configuration, with no global grid assumed.
void positive(){
    Input p={Line{7,7,7,56,56,56,448,448,448},
             Line{56,56,56,448,448,448,7,7,7}};
    const Row a{7,384,6,56},b{56,7,56,448},c{384,56,448,6};
    const std::array<Row,7> witness={a,a,b,b,b,c,c};
    auto verify=[&](const auto& words){
        std::array<Row,7> got{};
        for(int i=0;i<7;i++)for(int j=0;j<4;j++)got[i][j]=words[i+2][j];
        std::sort(got.begin(),got.end());
        return got==witness;
    };
    Pair q{};
    for(int i=0;i<9;i++){q.p[i]=p[0][i];q.q[i]=p[1][i];}
    Solver s;s.init(q);
    s.strong=[&](){return verify(s.asg);};
    assert(s.test(0,6,1)==-1 && s.unknown);
    assert(s.test(0,6,100000)==1 && verify(s.asg));
    replay::Geometry g;g.set(p);
    replay::Column z(g);
    z.accept=[&](const Row& x,int){return x==a||x==b||x==c;};
    z.finished=[&](const replay::Column& col){return verify(col.fixed);};
    assert(z.solve(0,6,1) && z.stopped);
    assert(z.solve(0,6,100000) && !z.stopped && verify(z.fixed));
    auto free=replay::zeros(p);
    assert(replay::covers(free));
    replay::removeOrbit(free,p,0,6);
    assert(!replay::covers(free));
    // The true local solution above prevents precisely this deletion.
    std::cout<<"Feasible column with multiplicities 2,3,2 found by both searches. "
               "Both node limits fail open."<<std::endl;
}
void negative(){
    Input p={Line{448,385,321,193,36,36,26,26,18},
             Line{62,60,58,38,25,25,448,192,448}};
    Pair q{};
    for(int i=0;i<9;i++){q.p[i]=p[0][i];q.q[i]=p[1][i];}
    Solver s;s.init(q);
    assert(s.test(3,4,100000)==0);
    replay::Geometry g;
    replay::Column z(g);
    // Without the indicated deletion the matching obstruction is absent.
    assert(!replay::replayOne(z,{p,{}},0,nullptr));
    assert(replay::replayOne(z,{p,{31}},0,nullptr));
    std::cout<<"Infeasible mark excluded. Omitted deletion rejected."<<std::endl;
}
void matchings(){
    for(int v=0;v<512;v++){
        Line m{};
        for(int i=0;i<3;i++)m[i]=(v>>(3*i))&7;
        for(int i=3;i<9;i++)m[i]=1<<i;
        bool exists=false;
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j){
            int k=3-i-j;
            if((m[0]>>i&1)&&(m[1]>>j&1)&&(m[2]>>k&1))exists=true;
        }
        assert(replay::covers(m)==exists);
        assert(replay::assign(m,7,7)==exists);
        M a{};
        std::copy(m.begin(),m.end(),a.begin());
        assert(match(a,511,511)==exists);
    }
    std::cout<<"All 512 three by three matching tests passed."<<std::endl;
}
}
int main(){
    tests::positive();tests::negative();tests::matchings();
    return 0;
}
