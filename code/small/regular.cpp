// Necessary support conditions for orthogonal maximal squares whose
// zero patterns admit a common regular group of row permutations.
// g++ -O3 -std=c++17 regular.cpp -o regular
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
namespace {
int weight(int x) {return __builtin_popcount(static_cast<unsigned>(x));}
constexpr int L=11;
struct Group {
    int n,div;
    bool dih;
    int a[L][L]{},neg[L]{};
    Group(int size,int m,bool d=false):n(size),div(m),dih(d) {
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
            // coordinates (i mod div, i/div)
            int r=(i%div+div+(dih && i>=div ? -1:1)*(j%div))%div;
            int s=(i/div+j/div)%(n/div);
            a[i][j]=r+div*s;
            if(!a[i][j]) neg[i]=j;
        }
    }
    int invset(int mask) const {
        int result=0;
        for(int x=0;x<n;x++) if(mask>>x&1) result|=1<<neg[x];
        return result;
    }
    // q(r) is the multiplicity of x^{-1}y = r.
    bool product(int u,int v,int w) const {
        int q[L]={};
        for(int x=0;x<n;x++) if(u>>x&1)
            for(int y=0;y<n;y++) if(v>>y&1) ++q[a[neg[x]][y]];
        for(int r=0;r<n;r++) if((w>>r&1)?q[r]==0:q[r]==1) return false;
        return true;
    }
    bool ok(int u) const {
        return weight(u)>=2 && weight(u)<=n-3 && !(u&1) &&
               product(u,u,1) && product(invset(u),invset(u),1);
    }
    bool triangle(int a,int b,int c) const {
        return product(a,b,c) && product(invset(a),c,b)
                 && product(invset(b),invset(c),a);
    }
};
using Label=array<int,2>;
struct Search {
    Group G;
    int n;
    vector<int> masks;
    vector<Label> labels;
    vector<vector<char>> adjacent;
    int column[2][L]={};
    long long survivors=0,nodes=0;
    bool check(int depth) {
        for(auto& d:column) for(int j=1;j<n;j++) {
            int w=weight(d[j]);
            if(w>n-3 || w+(n-1-depth)<2) return false;
            if(depth==n-1) for(int k=1;k<j;k++)
                if(weight(d[j]&d[k])==1) return false;
        }
        return true;
    }
    void search(int depth,const vector<int>& options) {
        ++nodes;
        if(!check(depth)) return;
        if(depth==n-1){++survivors;return;}
        for(size_t t=0;t<options.size();t++) {
            int i=options[t];
            vector<int> next;
            for(size_t j=t;j<options.size();j++)
                if(adjacent[i][options[j]]) next.push_back(options[j]);
            if(next.empty() && depth+1<n-1) continue;
            for(int d:{0,1}) for(int j=1;j<n;j++)
                column[d][j]|=((labels[i][d]>>j)&1)<<depth;
            search(depth+1,next);
            for(auto& d:column) for(int j=1;j<n;j++)
                d[j]&=(1<<depth)-1;
        }
    }
    Search(Group g):G(g),n(g.n) {
        vector<int> ids;
        for(int i=0;i<1<<n;i++) if(G.ok(i)) masks.push_back(i);
        for(int a:masks) for(int b:masks) if(!(a&b)) {
            ids.push_back(labels.size());
            labels.push_back({a,b});
        }
        size_t expected = n == 11 ? 2 : n == 9 ? (g.div==9 ? 6 : 24)
                                                 : (g.dih ? 1532 : 204);
        if(labels.size()!=expected) throw logic_error("label count");
        cout<<"n "<<n<<", "<<(g.dih?"dihedral":"abelian")<<", modulus "
            <<g.div<<", labels "<<labels.size();
        if(n==11){
            if(labels!=vector<Label>{{570,1476},{1476,570}})
                throw logic_error("unexpected order-11 support");
            cout<<", only (570,1476) and its swap\n";
            return;
        }
        // Cache possible transition masks for a single square.
        int s=1<<n;
        vector<vector<int>> next(s*s);
        for(int a:masks) for(int b:masks) for(int c:masks)
            if(G.triangle(a,b,c)) next[a*s+b].push_back(c);
        adjacent.assign(labels.size(),vector<char>(labels.size(),0));
        for(int i:ids) for(int j:ids) {
            auto a=labels[i],b=labels[j];
            if(weight(a[0]&b[0])==1 || weight(a[1]&b[1])==1) continue;
            for(int c:next[a[0]*s+b[0]]) {
                for(int d:next[a[1]*s+b[1]]) if(!(c&d)) {
                    adjacent[i][j]=1;
                    break;
                }
                if(adjacent[i][j]) break;
            }
        }
        search(0,ids);
        cout<<", nodes "<<nodes<<", survivors "<<survivors<<"\n";
        if(survivors) throw logic_error("surviving support pattern");
    }
};
} // namespace
int main() {
    for(Group g: {Group(9,9),Group(9,3),Group(10,10),
                  Group(10,5,true),Group(11,11)}) {
        Search run(g);
    }
    return 0;
}
