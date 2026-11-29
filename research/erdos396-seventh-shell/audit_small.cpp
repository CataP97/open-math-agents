// Check every mask using fixed-popcount enumeration and direct factorial quotients.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Wide = std::uint64_t;

std::vector<unsigned> smallOddPrimes() {
    std::vector<unsigned> primes;
    for (unsigned p = 3; p <= 4093; p += 2) {
        bool prime = true;
        for (unsigned d = 3; d*d <= p; d += 2)
            if (p % d == 0) {
                prime = false;
                break;
            }
        if (prime)
            primes.push_back(p);
    }
    return primes;
}

unsigned weight(Wide n) {
    unsigned result = 0;
    while (n) {
        result += static_cast<unsigned>(n % 2);
        n /= 2;
    }
    return result;
}

bool oddDeficit(Wide endpoint, unsigned width, unsigned prime) {
    std::int64_t deficit = 0;
    for (Wide power = prime; power <= 2*endpoint; power *= prime) {
        const auto lower = static_cast<std::int64_t>((endpoint-width) / power);
        const auto middle = static_cast<std::int64_t>(endpoint / power);
        const auto upper = static_cast<std::int64_t>((2*endpoint) / power);
        deficit += 3*middle - lower - upper;
    }
    return deficit > 0;
}

int main(int argc, char** argv) {
    if (argc != 2)
        return 2;
    const unsigned width = std::stoul(argv[1]);
    if (width != 26 && width != 28)
        return 2;
    const unsigned bits = width - weight(width) + 7;
    const Wide limit = Wide{1} << bits;
    const auto primes = smallOddPrimes();
    Wide total = 0, binary = 0, odd = 0;
    std::vector<Wide> residual;
    auto evaluate = [&](Wide removed, unsigned zeros) {
        const Wide endpoint = (limit - 1) ^ removed;
        ++total;
        if (width + weight(endpoint-width) > 2*(bits-zeros))
            ++binary;
        else if (std::any_of(primes.begin(), primes.end(), [&](unsigned p) {
            return oddDeficit(endpoint,width,p);
        }))
            ++odd;
        else
            residual.push_back(endpoint);
    };
    evaluate(0, 0);
    for (unsigned zeros = 1; zeros <= 7; ++zeros) {
        for (Wide mask = (Wide{1} << zeros) - 1; mask < limit;) {
            evaluate(mask,zeros);
            const Wide low = mask & -mask;
            const Wide carry = mask + low;
            mask = carry | (((carry ^ mask) >> 2) / low);
        }
    }
    std::sort(residual.begin(), residual.end());
    for (Wide endpoint : residual)
        std::cout << endpoint << '\n';
    std::cerr << width << ' ' << bits << ' ' << total << ' ' << binary
              << ' ' << odd << ' ' << residual.size() << '\n';
}
