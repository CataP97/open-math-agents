// Select a small-prime witness for each binary mask in Lean's traversal order.
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Number = std::uint64_t;

std::vector<unsigned> smallPrimes() {
    constexpr unsigned cap = 4093;
    std::array<bool, cap + 1> composite{};
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= cap; ++p) {
        if (composite[p])
            continue;
        primes.push_back(p);
        for (unsigned n = p * p; n <= cap; n += p)
            composite[n] = true;
    }
    return primes;
}

int powerDeficit(Number endpoint, unsigned width, unsigned prime) {
    int deficit = 0;
    for (Number scale = prime; scale <= 2 * endpoint; scale *= prime) {
        const auto remainder = endpoint % scale;
        deficit += static_cast<int>(width / scale);
        if (remainder < width % scale)
            ++deficit;
        if (2 * remainder >= scale)
            --deficit;
    }
    return deficit;
}

unsigned pickWitness(Number endpoint, unsigned width, const std::vector<unsigned>& primes) {
    const auto including = static_cast<unsigned>(__builtin_popcountll(endpoint));
    const auto afterSubtraction = static_cast<unsigned>(__builtin_popcountll(endpoint - width));
    if (width + afterSubtraction > 2 * including)
        return 2;
    for (const auto p : primes)
        if (p != 2 && (p <= width || endpoint % p < width) && powerDeficit(endpoint, width, p) > 0)
            return p;
    return 0;
}

void visit(unsigned bits, unsigned slack, Number endpoint,
           unsigned width, const std::vector<unsigned>& primes) {
    if (!bits || !slack) {
        std::cout << endpoint << '\t' << pickWitness(endpoint, width, primes) << '\n';
        return;
    }
    const auto lower = bits - 1;
    visit(lower, slack, endpoint, width, primes);
    visit(lower, slack - 1, endpoint - (Number{1} << lower), width, primes);
}

int main(int argc, char** argv) {
    if (argc != 3)
        return 2;
    const unsigned width = std::stoul(argv[1]);
    const unsigned slack = std::stoul(argv[2]);
    if ((width != 26 && width != 28) || (slack != 5 && slack != 6))
        return 2;
    const unsigned bits = width - __builtin_popcount(width) + slack;
    std::ios::sync_with_stdio(false);
    visit(bits, slack, (Number{1} << bits) - 1, width, smallPrimes());
}
