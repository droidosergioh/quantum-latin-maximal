#include <bits/stdc++.h>
using namespace std;
using P=array<uint16_t,7>;
struct Hash {
 size_t operator()(const P& a)const noexcept{
   size_t u=0;
   for(int x:a)u=u*1315423911+x;
   return u;
 }
};
vector<P> pats;
unordered_map<P,int,Hash> table;
vector<int> typ,cls,types,classes;
struct Color{int v[2];};
struct Line{Color r[8];};
int pop(int x){return __builtin_popcount(x);}
int one(int x){return pop(x)==1;}
bool clash(Color x,Color y){
 return one(x.v[0]&y.v[0])||one(x.v[1]&y.v[1]);
}
Color decode(int w){return Color{w/128,w%128};}
int flip(int x, int b){if(((x>>b)^(x>>(b+1)))&1)return x^(3<<b);return x;}
P change(P p,int b){
 for(auto&u:p){
   auto [x,y]=decode(u).v;
   u=128*flip(x,b)+flip(y,b);
 }
 sort(p.begin(),p.end());return p;
}
int flipped(int i){
 P p=pats[i];for(auto& x:p)x=x%128*128+x/128;
 sort(p.begin(),p.end());return table.at(p);
}
int tr(int i){
 P p{};for(int u=0;u<7;u++)for(int j=0;j<7;j++)
    p[j]|=((pats[i][u]>>j)&129)<<u;
 sort(p.begin(),p.end());return table.at(p);
}
void classify(){
 ifstream f("catalog.data",ios::binary);
 P p;
 table.reserve(900000);
 while(f.read((char*)p.data(),14)){
   for(auto&x:p)x=128*(x%128)+x/128;
   assert(is_sorted(p.begin(),p.end()));
   bool ok=table.emplace(p,pats.size()).second;assert(ok);
   pats.push_back(p);
 }
 typ.assign(pats.size(),-1);cls=typ;
 for(int i=0;i<(int)pats.size();i++)if(typ[i]==-1){
   types.push_back(i);typ[i]=i;
   vector<int> orbit{i};
   for(int l=0;l<(int)orbit.size();l++)for(int b=0;b<6;b++){
      int j=table.at(change(pats[orbit[l]],b));
      if(typ[j]==-1){typ[j]=i;orbit.push_back(j);}
      else assert(typ[j]==i);
   }
 }
 for(int i:types)if(cls[i]==-1){
    classes.push_back(i);
    for(int j:{i,flipped(i),tr(i),flipped(tr(i))})cls[typ[j]]=i;
 }
 for(int u=0;u<(int)pats.size();u++)cls[u]=cls[typ[u]];
 cout<<pats.size()<<" patterns "<<types.size()<<" types "<<classes.size()<<" classes"<<endl;
}
Line trans(Line A){
 Line B{};
 for(int i=0;i<8;i++)for(int j=0;j<8;j++)for(int c:{0,1})
  B.r[j].v[c]|=((A.r[i].v[c]>>j)&1)<<i;
 return B;
}
int put(int m,int k){
 return (m&~(1<<k))|(((m>>k)&1)<<7);
}
Line expand(const P& p,int k){
 Line a{};a.r[0]=Color{1<<k,1<<k};
 for(int i=1;i<8;i++)for(int c:{0,1})a.r[i].v[c]=put(decode(p[i-1]).v[c],k);
 return a;
}
struct Range{
 int must=0,cant=0;
 void add(int b,int u){
   if(!u)cant|=1<<b;
   if(one(u))must|=1<<b;
 }
 bool ok(int x)const{return (x&must)==must&&!(x&cant);}
};
Range mul(int w,const Line& b,int c){
 Range r;
 for(int j=0;j<8;j++)r.add(j,w & b.r[j].v[c]);
 return r;
}
long long tested=0,eligible=0,branches=0,complete=0;
struct Test{
 Line A,AT,B,BT,Z;
 int k,ind[8];
 vector<Color> ds[16384];
 vector<Color>* choices[8];
 Test(int id,int k):A(expand(pats[id],0)),AT(trans(A)),k(k){
    Z.r[0]=AT.r[k];
    vector<int> single[128][2];
    for(int c:{0,1}){
     Range back[256];for(int z=0;z<256;z++)back[z]=mul(z,AT,c);
     for(int q=1;q<128;q++)if(pop(q)>=2 && pop(q)<=5){
       int b=put(q,k);Range forw=mul(b,A,c);
       for(int z=1;z<256;z++)if(pop(z)>=2&&pop(z)<=5&&
         !one(z&Z.r[0].v[c])&&forw.ok(z)&&back[z].ok(b))single[q][c].push_back(z);
     }
    }
    for(int x=1;x<128;x++)for(int y=1;y<128;y++)if(!(x&y)){
      auto &d=ds[128*x+y];
      for(int a:single[x][0])for(int b:single[y][1])if(!(a&b)&&((a|b|1)!=255))
        d.push_back({a,b});
    }
 }
 bool final(){
    complete++;
    Line zt=trans(Z);
    for(int j=0;j<8;j++){
       auto [a,b]=zt.r[j].v;
       if(j&&((a|b|1)==255))return false;
       if(min(pop(a),pop(b))<2)return false;
       for(int h=0;h<j;h++)if(clash(zt.r[j],zt.r[h]))return false;
       for(int c:{0,1})if(!mul(zt.r[j].v[c],BT,c).ok(A.r[j].v[c]))return false;
    }
    return true;
 }
 bool rows(int d){
    branches++;
    if(d==8)return final();
    int j=ind[d];
    for(auto z:*choices[j]){
       bool ok=true;
       for(int u=1;u<d;u++)if(clash(z,Z.r[ind[u]])){ok=false;break;}
       if(!ok)continue;
       Z.r[j]=z;
       if(rows(d+1))return true;
    }
    return false;
 }
 bool accepts(const P& p){
    tested++;
    for(auto t:p)if(ds[t].empty())return false;
    eligible++;
    B=expand(p,k);BT=trans(B);
    ind[0]=0;
    for(int j=1;j<=7;j++){
      choices[j]=&ds[p[j-1]];
      int t=j;
      while(t>1&&choices[ind[t-1]]->size()>choices[j]->size()){ind[t]=ind[t-1];t--;}
      ind[t]=j;
    }
    return rows(1);
 }
};
string printable(int id){
 string s;
 for(int w:pats[id]){
  auto [x,y]=decode(w).v;
  if(s.size())s+="/";
  for(int j=0;j<7;j++)s+=char('0'+((x>>j)&1)+2*((y>>j)&1));
 }
 return s;
}
int main(int argc,char**argv){
 classify();
 vector<int> active=classes;
 for(int round=1;round<=3&&!active.empty();round++){
    vector<int> which;
    for(int j=0;j<(int)pats.size();j++)if(binary_search(active.begin(),active.end(),cls[j]))which.push_back(j);
    vector<int> keep;
    int ni=0;
    for(int i:active){
      bool ok=true;
      for(int id:{i,typ[tr(i)]}){
       for(int k=1;k<8;k++){
        Test u(id,k);
        bool works=false;
        for(int j:which)if(u.accepts(pats[j])){works=true;break;}
        if(!works){
         ok=false;
         if(argc>1)cout<<"fail #"<<ni<<" id "<<i<<" dir "<<id<<" k "<<k<<" tested "<<tested<<" eligible "<<eligible<<" branches "<<branches<<" complete "<<complete<<endl;
         break;
        }
       }
       if(!ok)break;
      }
      if(ok){keep.push_back(i);cout<<"survives "<<i<<" "<<printable(i)<<endl;}
      ni++;
    }
    cout<<"round "<<round<<" in "<<active.size()<<" out "<<keep.size()<<" tested "<<tested<<" eligible "<<eligible<<" branches "<<branches<<" complete "<<complete<<endl;
    active=keep;
 }
 return 0;
}
