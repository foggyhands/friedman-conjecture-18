// g++ -std=c++17 -O3 verify36.cpp -lgmpxx -lgmp -o /tmp/verify36
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = unsigned long;
using Wide = unsigned __int128;
constexpr U base = 1000000000000000000UL, limit = 1000000000000UL;
static_assert(sizeof(U) >= 8);
void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// Two base-10^18 limbs, least significant first. Both intermediates
// are below 2*10^36, safely inside unsigned 128-bit arithmetic.
struct Ending {
    U lo, hi;
    Ending operator*(Ending b) const {
        Wide p = Wide(lo)*b.lo;
        Wide q = p/base + Wide(lo)*b.hi + Wide(hi)*b.lo;
        return {U(p%base), U(q%base)};
    }
};

struct Search {
    U end;
    bool test;
    std::array<U,37> stride{}, place{}, count{};
    std::array<Ending,37> jump{};
    std::array<std::vector<U>,37> hits;

    explicit Search(U last, bool small) : end(last), test(small) {
        mpz_class period = 1, modulus = 1, seven = 7, full = 1;
        mpz_ui_pow_ui(full.get_mpz_t(),10,36);
        for (int k=1; k<=36; ++k) {
            place[k] = (k==1 || k==19) ? 1 : 10*place[k-1];
            stride[k-1] = period > end ? end : period.get_ui();
            mpz_class step;
            mpz_powm(step.get_mpz_t(),seven.get_mpz_t(),period.get_mpz_t(),full.get_mpz_t());
            mpz_class low = step%base, high = step/base;
            jump[k] = {low.get_ui(), high.get_ui()};
            modulus *= 10;
            mpz_class residue = 1;
            int m = 0;
            do {
                residue = residue*step % modulus;
                ++m;
            } while (residue != 1 && m<10);
            require(residue==1,"period lift failed");
            period *= m;
            stride[k] = period > end ? end : period.get_ui();
        }
    }

    // a is the first exponent in this class in [2,end]. A stride
    // capped at end represents a singleton and is never used to jump.
    void visit(int k, U a, Ending x) {
        U stop = std::min(end+1,a+stride[k]);
        for (;;) {
            U d = ((k<=18 ? x.lo : x.hi)/place[k])%10;
            if (d==0 || d==1 || d==3 || d==7 || d==9) {
                count[k] += 1+(end-a)/stride[k];
                if (test || k>=35)
                    for (U n=a; n<=end; n+=stride[k]) hits[k].push_back(n);
                if (k<36) visit(k+1,a,x);
            }
            a += stride[k-1];
            if (a>=stop) break;
            x = x*jump[k];
        }
    }
};

int main() {
    Search small(100000,true);
    small.visit(1,2,{49,0});
    std::array<std::vector<U>,37> brute;
    mpz_class x=7, modulus;
    mpz_ui_pow_ui(modulus.get_mpz_t(),10,36);
    for (U n=2; n<=small.end; ++n) {
        x = x*7 % modulus;
        auto s = x.get_str();
        s.insert(0,36-s.size(),'0');
        for (int k=1; k<=36; ++k) {
            if (std::string("24568").find(s[36-k])!=std::string::npos) break;
            brute[k].push_back(n);
        }
    }
    for (int k=1; k<=36; ++k) {
        auto& v = small.hits[k];
        std::sort(v.begin(),v.end());
        require(v==brute[k] && v.size()==small.count[k],"brute-force mismatch");
    }
    std::cout << "Exact survivor lists agree through 100000 at all 36 depths.\n";
    Search full(limit,false);
    full.visit(1,2,{49,0});
    for (int k=1; k<=36; ++k)
        std::cout << k << " digits: " << full.count[k] << '\n';
    for (auto n : full.hits[35]) std::cout << "35-digit survivor: " << n << '\n';
    require(full.hits[35]==std::vector<U>{67081745501UL} && full.count[36]==0,
            "unexpected full result");
    mpz_class left, right;
    mpz_ui_pow_ui(left.get_mpz_t(),7,500000);
    mpz_ui_pow_ui(right.get_mpz_t(),10,422549);
    require(left>right,"integer comparison failed");
    std::cout << "Minimum dimension: " << 422549UL*(limit/500000)+1 << '\n';
}
