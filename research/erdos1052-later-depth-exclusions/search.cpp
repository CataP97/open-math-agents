// Find a low-layer prime whose half-successor has a forbidden small prime.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
using Wide = unsigned __int128;

Word mulMod(Word a, Word b, Word n) {
    return static_cast<Word>(static_cast<Wide>(a)*b % n);
}

Word powMod(Word a, Word exponent, Word n) {
    Word result = 1;
    for (; exponent; exponent >>= 1, a = mulMod(a,a,n))
        if (exponent&1)
            result = mulMod(result,a,n);
    return result;
}

bool primeCandidate(Word p) {
    constexpr std::array<Word,7> witnesses{2,325,9375,28178,450775,9780504,1795265022};
    auto d = p-1;
    int power = 0;
    while (!(d&1)) {
        d >>= 1;
        ++power;
    }
    for (auto witness : witnesses) {
        if (witness%p == 0)
            continue;
        auto v = powMod(witness,d,p);
        if (v == 1 || v == p-1)
            continue;
        bool pass = false;
        for (auto i = 1; i < power; ++i) {
            v = mulMod(v,v,p);
            if (v == p-1) {
                pass = true;
                break;
            }
        }
        if (!pass)
            return false;
    }
    return true;
}

int main() {
    constexpr int maxBlock = 140000;
    constexpr int lastPrime = 5056;
    std::vector<int> blockers;
    std::array<bool,lastPrime+1> composite{};
    for (int i=2; i<=lastPrime; ++i) {
        if (composite[i])
            continue;
        for (int j=i*i; j<=lastPrime; j+=i)
            composite[j]=true;
        if (i!=2 && i!=223 && i!=607)
            blockers.push_back(i);
    }

    for (int k=10; k<=40; ++k) {
        bool found = false;
        for (int x=1; x<=maxBlock; ++x) {
            if (x%32768 == 0)
                continue;
            const Word p = (Word(x)<<(k+1))+1;
            auto power = 65537%p;
            for (int j=0;j<k;++j)
                power=mulMod(power,power,p);
            if (power != p-1 || !primeCandidate(p))
                continue;
            for (auto q : blockers) {
                if ((p+1)%q)
                    continue;
                std::cout << k << ' ' << x << ' ' << p << ' ' << q << std::endl;
                found = true;
                break;
            }
            if (found)
                break;
        }
        if (!found)
            std::cout << k << " no-candidate " << maxBlock << std::endl;
    }
}
