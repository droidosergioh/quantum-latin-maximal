#include <bits/stdc++.h>
using namespace std;
namespace original {
#define main original_main
#include "../small/regular.cpp"
#undef main
}
constexpr int L=10,N=1600,all=(1<<L)-2;
struct Edge{
 int bits,row[L]{},col[L]{};
};
struct Need{
 int zero=0,one=0;
 void add(int i,int mask){
   if(!mask)zero|=1<<i;
   if(__builtin_popcount(mask)==1)one|=1<<i;
 }
 bool ok(int w)const{return !(w&zero)&&(w&one)==one;}
};
struct Label {int a,b;};
vector<Edge> v;
vector<Label> lab;
bitset<N> nbr[N];
int t[L][L];
using BS=bitset<N>;
long long weights=0,allcovered=0;
long long nodes=0,full=0,pass=0,leaves=0;
int freq[2][L], slots[2][L];
int maxcover=0,maxd=0;
void go(BS candidates,int used=0,int depth=0,int x=0,int y=0){
  nodes++;
  if(x==all&&y==all)full++;
  maxd=max(maxd,depth);
  maxcover=max(maxcover,__builtin_popcount(x)+__builtin_popcount(y));
  if(used==L-1) {
    leaves++; if(x==all&&y==all)allcovered++;
    for(auto &d:freq)for(int j=1;j<L;++j)if(d[j]<2||d[j]>L-3)return;
    weights++;for(auto &d:slots)for(int j=1;j<L;++j)for(int k=1;k<j;k++)if(__builtin_popcount(d[j]&d[k])==1)return;
    pass++;
    return;
  }
  int ax=x,ay=y;
  for(size_t p=candidates._Find_first();p<N;p=candidates._Find_next(p)){
    ax|=v[lab[p].a].bits;ay|=v[lab[p].b].bits;
  }
  if(ax!=all || ay!=all)return;
  for(size_t p=candidates._Find_first();p<N;p=candidates._Find_first()){
    candidates.reset(p);
    int w[]={v[lab[p].a].bits,v[lab[p].b].bits};
    BS next=candidates&nbr[p];
    for(int rep=1;rep<=(nbr[p][p]?L-1-used:1);rep++){
      if(used+rep<L-1 && next.none())continue;
      int bits=((1<<rep)-1)<<used;
      for(int c=0;c<2;c++)for(int j=1;j<L;j++)if(w[c]>>j&1) {
         freq[c][j]+=rep;slots[c][j]|=bits;
      }
      go(next,used+rep,depth+1,x|w[0],y|w[1]);
      for(int c=0;c<2;c++)for(int j=1;j<L;j++)if(w[c]>>j&1){
         freq[c][j]-=rep;slots[c][j]^=bits;
      }
    }
  }
}
#ifndef QLS_NO_COMPARE_MAIN
int main(){
 int n,m;cin>>n>>m;assert(n==L&&m<N);
 for(auto &g:t)for(auto &h:g)cin>>h;
 map<int,int> ids;
 auto get=[&](int a){
   if(!ids.count(a)){
    Edge e{a};for(int i=0;i<n;++i)for(int j=0;j<n;++j)if(a>>j&1){
      e.row[i]|=1<<t[i][j]; e.col[t[i][j]]|=1<<i;
    }
    ids[a]=v.size();v.push_back(e);
   }
   return ids.at(a);
 };
 for(int i=0;i<m;++i){int a,b;cin>>a>>b; lab.push_back({get(a),get(b)});}
 int s=v.size();
 vector<BS> ca(s),cb(s);
 for(int i=0;i<m;i++){ca[lab[i].a].set(i);cb[lab[i].b].set(i);}
 vector<vector<Need>> jk(s,vector<Need>(s)),ik=jk,ij=jk;
 for(int u=0;u<s;u++)for(int w=0;w<s;w++)for(int r=0;r<n;r++){
   jk[u][w].add(r,v[u].col[0]&v[w].col[r]);
   ik[u][w].add(r,v[u].row[0]&v[w].col[r]);
   ij[u][w].add(r,v[u].row[0]&v[w].row[r]);
 }
 vector<vector<BS>> fa(s,vector<BS>(s)),fb=fa;
 for(int a=0;a<s;++a)for(int b=0;b<s;++b)for(int c=0;c<s;++c)
    if(jk[a][b].ok(v[c].bits)&&ik[a][c].ok(v[b].bits)&&ij[b][c].ok(v[a].bits)){
       fa[a][b]|=ca[c];fb[a][b]|=cb[c];
    }
 BS opts;
 long long count=0,self=0;
 for(int i=0;i<m;++i){
  opts.set(i);
  for(int j=0;j<m;++j) {
    Label x=lab[i],y=lab[j];
    if(__builtin_popcount(v[x.a].bits&v[y.a].bits)==1||__builtin_popcount(v[x.b].bits&v[y.b].bits)==1)continue;
    if((fa[x.a][y.a]&fb[x.b][y.b]).any()){
     nbr[i].set(j);count++;self+=(i==j);
    }
  }
 }
 for(int i=0;i<m;++i)for(int j=0;j<m;++j)assert(nbr[i][j]==nbr[j][i]);
 cout<<"labels "<<m<<" directed edges "<<count<<" selfloops "<<self<<endl;
 original::Search a(original::Group(10,m==204?10:5,m!=204));
 assert((int)a.labels.size()==m);
 for(int i=0;i<m;i++){
    assert(a.labels[i][0]==v[lab[i].a].bits&&a.labels[i][1]==v[lab[i].b].bits);
    for(int j=0;j<m;j++)assert(a.adjacent[i][j]==nbr[i][j]);
 }
 cout<<"Labels and ordered adjacency entries all match."<<endl;
 go(opts);
 cout<<"Complete length-9 lists covering everything at least once "<<allcovered<<", at least twice "<<weights<<endl;
 cout<<"nodes "<<nodes<<" leaves "<<leaves<<" full cover "<<full<<" maxcover "<<maxcover<<" maxD "<<maxd<<" survivors "<<pass<<endl;
 return 0;
}
#endif
