#include <bits/stdc++.h>
#define QLS_NO_COMPARE_MAIN
#include "reg-compare.cpp"
#undef QLS_NO_COMPARE_MAIN
long long covered[10]{};
long long uniq[10]{};
long long nr[10]{};
void counts(BS C,int a,int b,int used,bool repeat){
 nr[used]++;
 if(a==all&&b==all){
   covered[used]++;
   if(!repeat)uniq[used]++;
 }
 if(used==9)return;
 for(size_t p=C._Find_first();p<N;p=C._Find_first()){
    C.reset(p);BS D=C&nbr[p];
    for(int k=1;k<=(nbr[p][p]?9-used:1);k++){
      counts(D,a|v[lab[p].a].bits,b|v[lab[p].b].bits,used+k,repeat||k>1);
    }
 }
}
int main(){
 int m; if(!(cin>>m)||(m!=204&&m!=1532))return 2;
 original::Search a(original::Group(10,m==204?10:5,m!=204));
 BS opts;
 for(int i=0;i<m;i++){
   opts.set(i);
   lab.push_back({2*i,2*i+1});
   v.push_back(Edge{a.labels[i][0]});v.push_back(Edge{a.labels[i][1]});
   for(int j=0;j<m;j++)nbr[i][j]=a.adjacent[i][j];
 }
 counts(opts,0,0,0,false);
 for(int j=1;j<=9;j++)cout<<"Length "<<j<<" all "<<nr[j]<<" cover "<<covered[j]<<" distinct cover "<<uniq[j]<<endl;
}
