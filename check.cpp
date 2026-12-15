// Check 2 through 1,000,000,001. Keep the last 32 digits in two limbs.
#include <cstdio>
#include <cstdint>
int main(){
 using U=uint64_t;
 constexpr U base=10000000000000000ULL;
 U hi=0,lo=7;
 bool ok[10000];
 for(int i=0;i<10000;i++){
   ok[i]=true;
   for(int x=i;x;x/=10) if((1<<(x%10)) & 0x174) ok[i]=false;
 }
 int record=0;
 for(int n=2;n<=1000000001;n++){
   hi=(hi*7+lo*7/base)%base;
   lo=lo*7%base;
   int count=0;
   for(U x=lo;count<4 && ok[x%10000];x/=10000) count++;
   if(count==4) for(U x=hi;count<8 && ok[x%10000];x/=10000) count++;
   if(count>record){record=count; printf("%d allowed trailing digits at n=%d\n",4*count,n);}
   if(count==8){printf("unresolved %d\n",n);return 1;}
 }
 puts("All exponents excluded.");
}
