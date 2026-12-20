// Uniform slopes from the tied-maximum recurrence. Use 384 fractional
// bits up to nine names and 1728 for the short runs at larger fields.
#include <boost/multiprecision/cpp_int.hpp>
#include <cassert>
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
using namespace boost::multiprecision;
using namespace std;
using I=int64_t;
constexpr int cap=32;
I choose[cap+1][cap+1];
template<int B>
vector<I> slopes(int m,int last){
    using Z=number<cpp_int_backend<B+64,B+64,signed_magnitude,checked,void>>;
    vector<array<Z,cap+1>> a(m+1);
    for(int s=1;s<=m;s++)a[s][0]=Z(1)<<B;
    vector<I> result(last+1);
    Z count;
    for(int n=1;n<=last;n++){
        // Probability a fixed name is a (possibly tied) leader on
        // n-1 ballots is the expected increment in the maximum.
        count+=a[1][0];
        Z c=(m*count-(Z(n)<<B))/(m-1);
        assert(c>=0);
        result[n]=(c>>(B-40)).template convert_to<I>();
        for(int s=1;s<=m;s++){
            a[s][s]=a[s][0];
            for(int r=1;r<=m-s;r++)
                a[s][s]+=(r%2?1:-1)*choose[m-s][r]*a[s+r][s];
            for(int r=0;r<s;r++){
                Z y=s*a[s][r+1];
                if(s<m)y+=(m-s)*(a[s][r]-a[s+1][r]);
                a[s][r]=y*n/(m*(n+r));
            }
        }
    }
    return result;
}
int endpoint(int m){
    if(m<=9)return 1000000;
    if(m==10)return 16000;
    if(m<=14)return 9000;
    return 5000;
}
#ifdef MARGIN
#include "margin.hpp"
#endif
int main(){
    for(int n=0;n<=cap;n++){
        choose[n][0]=choose[n][n]=1;
        for(int j=1;j<n;j++)choose[n][j]=choose[n-1][j-1]+choose[n-1][j];
    }
    vector<I> prev;
    for(int m=2;m<=cap;m++){
        int last=endpoint(m);
        auto v=(m<=9?slopes<384>(m,last):slopes<1728>(m,last));
        if(m>=3){
            assert(int(prev.size())>last);
            I least=INT64_MAX;
            for(int n=5;n<=last;n++){
                least=min(least,prev[n]-v[n]);
                assert(prev[n]>v[n]+4);
            }
            cout<<m<<" "<<last<<" "<<least<<endl;
#ifdef MARGIN
            verify_margin(m,prev,v);
#endif
        }
        prev=move(v);
    }
}
