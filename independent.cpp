// Independent check using a single 128-bit residue and a digit loop.
#include <cstdio>
int main() {
  using U = unsigned __int128;
  U m=1, r=49;
  for(int j=0;j<32;++j) m*=10;
  for(int n=2;n<=1000000001;++n){
    U t=r;
    while(t){
      int d=t%10;
      if(d!=0 && d!=1 && d!=3 && d!=7 && d!=9) break;
      t/=10;
    }
    if(!t){printf("unresolved %d\n",n);return 1;}
    r=7*r%m;
  }
  puts("Independent check passed.");
}
