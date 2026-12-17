// Support proof of the exclusions. Uses the actual common zero diagonal.
// Row zero alone is normalized, with its exact orbit size restored below.
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
using namespace std;
using List=array<int,7>;
int n;
List U{},V{};
int wt(int x) { return __builtin_popcount((unsigned)x); }
int fact(int x) { return x==0 ? 1 : x*fact(x-1); }
bool matching(const List& A,int i=0,int mask=0) {
    if (i==n) return true;
    for (int p=A[i]&~mask;p;p&=p-1)
        if (matching(A,i+1,mask|(p&-p))) return true;
    return false;
}
bool columns(const List& A) {
    List C{};
    for (int j=0;j<n;++j) {
        for (int i=0;i<n;++i) C[j]|=((A[i]>>j)&1)<<i;
        if (wt(C[j])<2) return false;
        for (int k=0;k<j;++k) if (wt(C[j]&C[k])==1) return false;
    }
    return matching(A);
}
int shape(const List& A) {
    int used=0, res=0;
    for (int i=0;i<n;++i) if (!(used&A[i])) {
        int component=A[i], old;
        do {
            old=component;
            for (int j=0;j<n;++j) if (A[j]&component) component|=A[j];
        } while (old!=component);
        used|=component;
        // Count components by number of columns, in base 8.
        res+=1<<(3*wt(component));
    }
    return res;
}
long long visit(int i) {
    if (i==n) {
        if (!columns(U) || !columns(V)) return 0;
        int target = n==6 ? 3*(1<<6) : 2*(1<<6)+(1<<9);
        if (n<6 || shape(U)!=target || shape(V)!=target)
            throw runtime_error("unexpected component type");
        return 1;
    }
    long long ans=0;
    int mask=((1<<n)-1) ^ (1<<i);
    for (int u=mask;u;u=(u-1)&mask) {
        if (wt(u)<2 || wt(u)>n-3) continue;
        bool ok=true;
        for (int j=0;j<i;++j) if (wt(u&U[j])==1) ok=false;
        if (!ok) continue;
        U[i]=u;
        int rest=mask^u;
        for (int v=rest;v;v=(v-1)&rest) {
            if (wt(v)<2) continue;
            bool valid=true;
            for (int j=0;j<i;++j) if (wt(v&V[j])==1) valid=false;
            if (!valid) continue;
            V[i]=v;
            // Each remaining row can contribute once per column except on
            // its own diagonal. Both matrices need column degree at least 2.
            for (int c=0;c<n && valid;++c) {
                int a=0,b=0,h=n-1-i-(c>i);
                for (int j=0;j<=i;++j) {
                    a+=(U[j]>>c)&1;
                    b+=(V[j]>>c)&1;
                }
                valid = max(0,2-a)+max(0,2-b)<=h;
            }
            if (valid) ans+=visit(i+1);
        }
    }
    return ans;
}
int main() {
    for (n=2;n<=7;++n) {
        long long count=0;
        for (int a=2;a<=n-3;++a) for (int b=2;a+b<n;++b) {
            U[0]=((1<<a)-1)<<1;
            V[0]=((1<<b)-1)<<(1+a);
            int multiplicity=fact(n-1)/(fact(a)*fact(b)*fact(n-1-a-b));
            count+=visit(1)*multiplicity;
        }
        cout << "n=" << n << "  labeled ordered supports " << count << '\n';
        if (count!=(n==6?270:n==7?47250:0)) throw runtime_error("count");
    }
}
