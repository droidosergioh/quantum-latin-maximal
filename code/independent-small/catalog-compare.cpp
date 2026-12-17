#include <bits/stdc++.h>
#define main other_main
#include "row-check.cpp"
namespace src {
#include "../small/obstruction8.cpp"
}
#undef main
int convert(const src::Pattern& p) {
 P u{};
 for(int j=0;j<7;j++)u[j]=128*src::x(p[j])+src::y(p[j]);
 sort(u.begin(),u.end());
 return table.at(u);
}
int main(){
 classify();
 src::Catalog c;
 assert(c.index.size()==pats.size());
 map<int,int> t,f;
 vector<char> seen(pats.size(),0);
 for(const auto &[p,id]:c.index){
   int i=convert(p);
   assert(!seen[i]);seen[i]=1;
   t.emplace(typ[i],id);f.emplace(cls[i],c.root[id]);
   assert(t.at(typ[i])==id && f.at(cls[i])==c.root[id]);
 }
 assert(t.size()==types.size()&&f.size()==classes.size());
 cout<<"All sorted patterns and both partitions agree."<<endl;
 int a=f.at(0);set<int> active(c.root.begin(),c.root.end());
 cout<<"Independent survivor is original root "<<a<<" with "<<count(cls.begin(),cls.end(),0)<<" sorted candidates."<<endl;
 assert(src::survives(c,a,active));
 cout<<"All first-round tests at this root pass."<<endl;
 cout<<"Second-round results for the original representative by k ";
 for(int k=1;k<=7;k++)cout<<src::has_neighbor(c,a,k,{a});
 cout<<endl;
 src::Pattern u{};
 for(int j=0;j<7;j++){
    auto [x,y]=decode(pats[0][j]).v;
    u[j]=src::word(x,y);
 }
 cout<<"Representative "<<printable(0)<<endl;
 for(int k=1;k<=7;k++){
   src::Extension e(u,k);
   int f=0,rf=0,win=0;
   for(int t=0;t<(int)c.root.size();t++)if(c.root[t]==a)for(const auto &q:c.orbit[t]){
     f++;
     if(any_of(q.begin(),q.end(),[&](src::Word w){return e.table[w].empty();}))continue;
     rf++; win+=e.works(q);
   }
   cout<<"k="<<k<<" trials "<<f<<", nonempty row domains "<<rf<<", wins "<<win<<endl;
 }
}
