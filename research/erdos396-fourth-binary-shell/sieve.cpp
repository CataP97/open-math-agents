// Enumerate the fourth binary shell and check exact factorial valuations.
#include <array>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using Integer = unsigned __int128;

static std::string decimal(Integer n) {
    std::string result;
    do {
        result.insert(result.begin(), char('0' + n % 10));
        n /= 10;
    } while (n != 0);
    return result;
}

static unsigned ones(Integer n) {
    return __builtin_popcountll(static_cast<unsigned long long>(n))
        + __builtin_popcountll(static_cast<unsigned long long>(n >> 64));
}

static bool floor_blocker(Integer n, unsigned width, unsigned prime) {
    Integer lower = n - width;
    Integer doubled = 2 * n;
    unsigned need = 0;
    unsigned have = 0;
    while (doubled >= prime) {
        n /= prime;
        lower /= prime;
        doubled /= prime;
        need += static_cast<unsigned>(n - lower);
        have += static_cast<unsigned>(doubled - 2 * n);
    }
    return have < need;
}

template <unsigned fixedPrime = 0>
static bool digit_blocker(Integer n, unsigned width, unsigned variablePrime) {
    const unsigned prime = fixedPrime == 0 ? variablePrime : fixedPrime;
    unsigned difference = width;
    unsigned carry = 0;
    unsigned need = 0;
    unsigned have = 0;
    bool first = true;
    while (n != 0) {
        const Integer quotient = n / prime;
        const auto remainder = static_cast<unsigned>(n - quotient * prime);
        if (first && prime > width && remainder >= width) {
            return false;
        }
        first = false;
        if (difference > remainder) {
            difference = (difference - remainder + prime - 1) / prime;
        } else {
            difference = 0;
        }
        carry = 2 * remainder + carry >= prime ? 1 : 0;
        need += difference;
        have += carry;
        n = quotient;
    }
    return have < need;
}

static std::vector<unsigned> odd_primes(unsigned bound) {
    std::vector<unsigned> primes;
    for (unsigned p = 3; p <= bound; p += 2) {
        bool prime = true;
        for (unsigned q : primes) {
            if (q > p / q) {
                break;
            }
            if (p % q == 0) {
                prime = false;
                break;
            }
        }
        if (prime) {
            primes.push_back(p);
        }
    }
    return primes;
}

struct Sieve {
    unsigned width;
    unsigned demand;
    unsigned lowerBits;
    const std::vector<unsigned>& primes;
    std::array<unsigned long long, 6> counts{};

    void audit(Integer n, unsigned prime, unsigned bucket) {
        if (!floor_blocker(n, width, prime)) {
            std::cerr << "valuation mismatch for " << width << ',' << decimal(n) << ',' << prime << '\n';
            std::exit(EXIT_FAILURE);
        }
        ++counts[bucket];
    }

    void test(Integer n) {
        if (n < width || n >> lowerBits != 1 || ones(n) < demand) {
            std::cerr << "invalid enumerated endpoint\n";
            std::exit(EXIT_FAILURE);
        }
        ++counts[0];
        if (2 * ones(n) < width + ones(n - width)) {
            audit(n, 2, 1);
            return;
        }
        if (digit_blocker<3>(n, width, 3)) {
            audit(n, 3, 2);
            return;
        }
        if (digit_blocker<5>(n, width, 5)) {
            audit(n, 5, 3);
            return;
        }
        for (unsigned prime : primes) {
            if (prime < 7) {
                continue;
            }
            if (digit_blocker(n, width, prime)) {
                audit(n, prime, prime <= 257 ? 3 : 4);
                return;
            }
        }
        ++counts[5];
        std::cout << width << ',' << decimal(n) << '\n';
    }

    void choose(Integer n, unsigned position, unsigned missing) {
        if (missing == 0) {
            test(n);
            return;
        }
        for (unsigned bit = position; bit + missing <= lowerBits; ++bit) {
            choose(n - (Integer{1} << bit), bit + 1, missing - 1);
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: sieve FIRST_WIDTH LAST_WIDTH\n";
        return EXIT_FAILURE;
    }
    const unsigned first = std::stoul(argv[1]);
    const unsigned last = std::stoul(argv[2]);
    if (first < 19 || first > last || last > 64) {
        std::cerr << "expected a width interval within 19 through 64\n";
        return EXIT_FAILURE;
    }
    const auto primes = odd_primes(4093);
    for (unsigned width = first; width <= last; ++width) {
        const unsigned demand = width - ones(width);
        const unsigned lowerBits = demand + 3;
        Sieve sieve{width, demand, lowerBits, primes};
        const Integer top = (Integer{1} << (lowerBits + 1)) - 1;
        for (unsigned missing = 0; missing <= 4; ++missing) {
            sieve.choose(top, 0, missing);
        }
        std::cerr << width;
        for (auto count : sieve.counts) {
            std::cerr << ',' << count;
        }
        std::cerr << '\n';
    }
}
