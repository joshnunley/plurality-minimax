// Use the uniform slope from field_caps.cpp. Work on a 10^-6 grid.
int worstMargin[512]{};
int sparseMargin[2]{};
void verify_cap_margin(int m,int n,Z q){
    constexpr int L=1000000;
    Z c=q*L/U-5;
    Z u=c*(m-1)/m;
    assert(c>=L/2 && c<Z(L)*8192);
    Z a=c*u*m;
    Z b=Z(L)*(Z(n)*L+m*u);
    // g/c <= (lambda+u)/(cu)
    assert(a>b);
    Z bound=1000*(m-2)*a/(m*(a-b))+1;
    // CapCheck: c, u are lower endpoints in millionths.
    // Compare before the display rounding to thousandths.
    assert(1000*(m-2)*a <= (n<m?1850:1700)*m*(a-b));
    assert(bound<10000);
    if(n<m){
        int j=2*n<m;
        sparseMargin[j]=max(sparseMargin[j],int(bound));
        return;
    }
    worstMargin[m]=max(worstMargin[m],int(bound));
}
void output_margins(){
    cout<<"alpha .25 to .5 "<<sparseMargin[1]<<endl;
    cout<<"alpha .5 to 1 "<<sparseMargin[0]<<endl;
    for(auto [a,b]:vector<pair<int,int>>{{33,63},{64,127},{128,255},{256,511}}){
        int lo=10000,hi=0;
        for(int m=a;m<=b;m++){
            lo=min(lo,worstMargin[m]);
            hi=max(hi,worstMargin[m]);
        }
        assert(lo>0);
        cout<<"alpha "<<a<<" "<<b<<" "<<hi<<endl;
    }
}
