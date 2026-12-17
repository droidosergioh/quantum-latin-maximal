#include <bits/stdc++.h>
using namespace std;
struct W {int x,y;};
using Matrix=array<W,7>;
int dim; bool diag;
int pc(int x){return __builtin_popcount(x);}
int single(int x) {return x && !(x&(x-1));}
bool incompat(W a,W b) {return single(a.x&b.x)||single(a.y&b.y);}
vector<W> rows;
vector<vector<uint8_t>> good;
Matrix row{};
array<long long,8> nodes{};
long long found=0;
map<pair<vector<int>,vector<int>>,long long> shapes;
ofstream cat;
bool matching(const int *s,int i,int unused){
 if(i==dim) return true;
 for(int u=s[i]&unused;u;u&=u-1)if(matching(s,i+1,unused^(u&-u)))return true;
 return false;
}
bool everyedge(int *s) {
 int all=(1<<dim)-1;
 for(int i=0;i<dim;i++){
  int tmp=s[i];
  for(int t=tmp;t;t&=t-1){
   s[i]=t&-t;
   if(!matching(s,0,all))return false;
  }
  s[i]=tmp;
 }
 return true;
}
vector<int> comps(int *s) {
 int v[7];iota(v,v+dim,0);
 for(int i=0;i<dim;i++)for(int j=0;j<i;j++)if(s[i]&s[j]){
    int a=v[i],b=v[j];for(int k=0;k<dim;k++)if(v[k]==a)v[k]=b;
 }
 vector<int> t;
 for(int i=0;i<dim;i++) if(v[i]==i)t.push_back(count(v,v+dim,i));
 sort(t.begin(),t.end());
 return t;
}
void finish(){
 Matrix col{};
 int xs[7],ys[7];
 for (int j=0;j<dim;j++){
  xs[j]=row[j].x;ys[j]=row[j].y;
  for(int i=0;i<dim;i++){
   if(row[i].x>>j&1)col[j].x|=1<<i;
   if(row[i].y>>j&1)col[j].y|=1<<i;
  }
  if(min(pc(col[j].x),pc(col[j].y))<2)return;
  for(int k=0;k<j;k++)if(incompat(col[j],col[k]))return;
 }
 if(diag){
  if(!matching(xs,0,(1<<dim)-1)||!matching(ys,0,(1<<dim)-1))return;
  shapes[{comps(xs),comps(ys)}]++;
 } else {
  if(!everyedge(xs)||!everyedge(ys))return;
  for(W w:row){ uint16_t u=w.x+128*w.y;cat.write((char*)&u,2);}
 }
 found++;
}
void grow(int i, int x1,int x2,int y1,int y2,const vector<int>& opts){
 nodes[i]++;
 if(i==dim){finish();return;}
 int all=(1<<dim)-1;
 vector<int> more; more.reserve(opts.size());
 for(int p=0;p<(int)opts.size();p++) {
  int j=opts[p];W w=rows[j];
  if(diag&&((w.x|w.y)>>i&1))continue;
  int u1=x1|w.x,u2=x2|(w.x&x1),v1=y1|w.y,v2=y2|(w.y&y1);
  // An edge in a new row may hit at most one color in a given column.
  if(dim-i<=4){
   int a=all^u1,b=all^u2,c=all^v1,d=all^v2;
   if((dim-i==1&&(b|d))||(dim-i==2&&(a|c|(b&d)))||
      (dim-i==3&&((a&d)|(b&c)))||(dim-i==4&&(a&c)))continue;
  }
  row[i]=w;
  more.clear();
  if(i+1<dim){
   auto &t=good[j];
   for(int k=(diag?0:p);k<(int)opts.size();k++)if(t[opts[k]])more.push_back(opts[k]);
   if(!more.size())continue;
  }
  grow(i+1,u1,u2,v1,v2,more);
 }
}
void run(int n,bool z){
 dim=n;diag=z;nodes={};found=0;shapes.clear();rows.clear();
 for(int x=0;x<1<<n;x++)for(int y=0;y<1<<n;y++)
  if(!(x&y)&&min(pc(x),pc(y))>=2&&(!z||pc(x|y)<n))rows.push_back({x,y});
 good.assign(rows.size(),vector<uint8_t>(rows.size()));
 vector<int> opt;
 for(int i=0;i<(int)rows.size();i++){
  for(int j=0;j<(int)rows.size();j++)good[i][j]=!incompat(rows[i],rows[j]);
  opt.push_back(i);
 }
 if(!diag)cat.open("catalog.data",ios::binary);
 grow(0,0,0,0,0,opt);
 if(!diag)cat.close();
 cout<<"Order "<<n+(!z)<<" rows "<<rows.size()<<" nodes";
 for(auto x:nodes)cout<<" "<<x;
 cout<<" found "<<found;
 for(auto const& [p,nm]:shapes){
  cout<<" ";for(int x:p.first)cout<<x;cout<<"/";for(int x:p.second)cout<<x;
  cout<<" x "<<nm;
 }
 cout<<endl;
}
int main(){for(int n=2;n<=7;n++)run(n,true);run(7,false);}
