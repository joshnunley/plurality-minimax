// Probabilities of uniform occupancy caps. Round down on a 2^-55
// grid after each binomial update and each convolution. Compare
// successive field sizes only in the ranges used in field.md.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using I=uint64_t;
using Z=__uint128_t;
constexpr int B=55;
constexpr I U=I(1)<<B;
int last(int m){
    if(m<=63)return 49*m;
    if(m<=127)return 25*m;
    return 16*m;
}
#ifdef MARGIN
#include "margin_cap.hpp"
#endif
void run(int first,int end,int N,int H){
    assert(end<512 && H<=128 && N<=8192);
    vector<vector<I>> rows(H+1,vector<I>(N+1));
    vector<vector<I>> binom(N+1,vector<I>(H+1));
    vector<Z> prev(N+1),curr(N+1);
    binom[0][0]=U;
    for(int h=0;h<=H;h++)
        for(int r=0;r<=h;r++)rows[h][r]=U;
    I least=UINT64_MAX;
    long tests=0;
    for(int m=2;m<=end;m++){
        int lim=min(m*H,N);
        for(int r=1;r<=lim;r++){
            auto &p=binom[r-1];
            binom[r][0]=(m-1)*p[0]/m;
            for(int j=1;j<=H;j++)
                binom[r][j]=((m-1)*p[j]+p[j-1])/m;
        }
        for(int r=0;r<=N;r++)curr[r]=Z(H)*U;
        for(int h=0;h<H;h++){
            // In-place, computing every row from the previous field.
            auto *a=rows[h].data();
            int top=min(m*h,N);
            for(int r=top;r>h;r--){
                auto *b=binom[r].data();
                Z s=0;
                for(int j=max(0,r-(m-1)*h);j<=h;j++)s+=Z(b[j])*a[r-j];
                a[r]=I(s>>B);
                assert(a[r]<=U);
                curr[r]-=a[r];
            }
            // h >= r implies a probability of one.
            for(int r=0;r<=h;r++)curr[r]-=U;
        }
        if(m>=first){
            assert(last(m)<=N);
#ifdef MARGIN
            for(int n=max(101,(m+3)/4);n<m;n++){
                Z w=m*curr[n];
                assert(w>=Z(n)*U);
                verify_cap_margin(m,n,(w-Z(n)*U)/(m-1));
            }
#endif
            for(int n=max(m,101);n<=last(m);n++){
                Z p=(m-1)*prev[n],q=m*curr[n];
                assert(p>=Z(n)*U && q>=Z(n)*U);
                p=(p-Z(n)*U)/(m-2);
                q=(q-Z(n)*U)/(m-1);
                assert(p>q+U/100000);
#ifdef MARGIN
                verify_cap_margin(m,n,q);
#endif
                least=min(least,I(p-q));
                tests++;
            }
        }
        swap(prev,curr);
    }
    cout<<first<<" "<<end<<" "<<N<<" "<<H<<" "<<tests<<" "<<least<<endl;
}
int main(){
    run(33,127,3200,128);
    run(128,511,8192,72);
#ifdef MARGIN
    output_margins();
#endif
}
