#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <string_view>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;

u64 multiply_mod(u64 left, u64 right, u64 modulus) {
    return static_cast<u128>(left) * right % modulus;
}

u64 power_mod(u64 base, u64 exponent, u64 modulus) {
    u64 value = 1;
    while (exponent > 0) {
        if (exponent % 2 != 0) value = multiply_mod(value, base, modulus);
        base = multiply_mod(base, base, modulus);
        exponent /= 2;
    }
    return value;
}

bool probable_prime(u64 value) {
    if (value < 2) return false;
    for (u64 p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        if (value % p == 0) return value == p;
    }
    u64 exponent = value - 1;
    unsigned twos = 0;
    while (exponent % 2 == 0) {
        exponent /= 2;
        ++twos;
    }
    for (u64 witness : {2, 325, 9375, 28178, 450775, 9780504, 1795265022}) {
        if (witness % value == 0) continue;
        u64 residue = power_mod(witness % value, exponent, value);
        if (residue == 1 || residue == value - 1) continue;
        bool passes = false;
        for (unsigned step = 1; step < twos; ++step) {
            residue = multiply_mod(residue, residue, value);
            if (residue == value - 1) {
                passes = true;
                break;
            }
        }
        if (!passes) return false;
    }
    return true;
}

std::mt19937_64 rng(396);

u64 difference(u64 one, u64 other) {
    return one > other ? one - other : other - one;
}

u64 find_factor(u64 value) {
    if (value % 2 == 0) return 2;
    while (true) {
        const u64 constant = 1 + rng() % (value - 1);
        auto next = [constant, value](u64 position) {
            return (static_cast<u128>(position) * position + constant) % value;
        };
        u64 fast = 2 + rng() % (value - 2);
        u64 anchor = fast;
        u64 previous = fast;
        u64 gcd = 1;
        u64 span = 1;
        while (gcd == 1 && span <= (1U << 20)) {
            anchor = fast;
            for (u64 i = 0; i < span; ++i) fast = next(fast);
            for (u64 offset = 0; offset < span && gcd == 1; offset += 64) {
                previous = fast;
                u64 product = 1;
                for (u64 i = 0; i < std::min<u64>(64, span - offset); ++i) {
                    fast = next(fast);
                    product = multiply_mod(product, difference(anchor, fast), value);
                }
                gcd = std::gcd(product, value);
            }
            span *= 2;
        }
        if (gcd == value) {
            do {
                previous = next(previous);
                gcd = std::gcd(difference(anchor, previous), value);
            } while (gcd == 1);
        }
        if (gcd > 1 && gcd < value) return gcd;
    }
}

void factor(u64 value, std::vector<u64>& factors) {
    if (value < 2) return;
    if (probable_prime(value)) {
        factors.push_back(value);
        return;
    }
    u64 divisor = find_factor(value);
    factor(divisor, factors);
    factor(value / divisor, factors);
}

unsigned carries(u64 value, u64 prime) {
    unsigned count = 0;
    unsigned incoming = 0;
    while (value > 0) {
        const u64 digit = value % prime;
        incoming = (static_cast<u128>(2) * digit + incoming) >= prime;
        count += incoming;
        value /= prime;
    }
    return count;
}

bool inspect_row(u64 residual, unsigned row_index, unsigned width, std::vector<u64>& factors) {
    const u64 row = residual * row_index;
    for (u64 p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}) {
        while (residual % p == 0) {
            factors.push_back(p);
            residual /= p;
        }
    }
    factor(residual, factors);
    std::sort(factors.begin(), factors.end());
    for (std::size_t j = factors.size(); j > 0;) {
        const u64 p = factors[j-1];
        unsigned exponent = 0;
        u64 cofactor = row;
        while (j > 0 && factors[j-1] == p) {
            ++exponent;
            --j;
            cofactor /= p;
        }
        if (p <= 2 * width || carries(cofactor, p) < exponent) return false;
    }
    return true;
}

u64 modulus(unsigned k, bool full_powers) {
    u128 answer = 1;
    for (unsigned p = 2; p <= 2*k; ++p) {
        if (!probable_prime(p)) continue;
        unsigned exponent = 1;
        if (p <= k + 1) {
            unsigned factorial_val = 0;
            unsigned log = 0;
            for (unsigned power = p; power <= k+1; power *= p) {
                factorial_val += (k+1) / power;
                ++log;
            }
            exponent = full_powers ? std::max(factorial_val, 1 + log) : factorial_val;
        }
        for (unsigned i = 0; i < exponent; ++i) answer *= p;
    }
    if (answer > std::numeric_limits<u64>::max()) return 0;
    return answer;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc > 5) return 2;
    const bool full_powers = argc == 4;
    if (!full_powers && std::string_view(argv[4]) != "--minimal") return 2;
    const auto k = static_cast<unsigned>(std::strtoul(argv[1], nullptr, 10));
    const u64 first = std::strtoull(argv[2], nullptr, 10);
    const u64 last = std::strtoull(argv[3], nullptr, 10);
    if (k < 5 || k > 17 || first < 1 || last < first) return 2;
    const u64 m = modulus(k, full_powers);
    if (m == 0) return 2;
    u64 primorial = 1;
    for (unsigned p = 2; p <= 2*k; ++p)
        if (probable_prime(p)) primorial *= p;
    const u64 until = std::min(last, std::numeric_limits<u64>::max() / m);
    std::cerr << "k=" << k << " modulus=" << m << " multiplier range " << first << ".." << until << "\n";
    for (u64 index = first; index <= until; ++index) {
        bool success = true;
        if (!full_powers) {
            for (unsigned row = 1; row <= k + 1; ++row) {
                if (std::gcd(m / row * index - 1, primorial) != 1) {
                    success = false;
                    break;
                }
            }
        }
        if (!success) continue;
        std::vector<std::vector<u64>> factor_rows(k + 1);
        for (unsigned row = 1; row <= k+1; ++row) {
            const u64 reduced = m / row * index - 1;
            if (!inspect_row(reduced, row, k, factor_rows[row-1])) {
                success = false;
                break;
            }
        }
        if (success) {
            std::cout << "{\"k\":" << k << ",\"modulus\":" << m << ",\"multiplier\":" << index
                      << ",\"n\":" << m*index-1 << ",\"cofactors\":[";
            for (unsigned row = 0; row <= k; ++row) {
                if (row) std::cout << ",";
                std::cout << "[";
                bool comma = false;
                for (u64 p : factor_rows[row]) {
                    if (comma) std::cout << ",";
                    std::cout << p;
                    comma = true;
                }
                std::cout << "]";
            }
            std::cout << "]}\n";
            return 0;
        }
        if (index % 200000 == 0) std::cerr << "checked through " << index << "\n";
    }
    return 1;
}
