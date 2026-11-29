// Compare independent-scale and exact digit minima on the sixth shell.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <random>
#include <string_view>
#include <vector>

using Word = std::uint64_t;

constexpr std::array primes{2, 3, 5, 7, 11, 13};
constexpr int infinity = std::numeric_limits<int>::max() / 4;

struct Scale {
    Word power;
    Word widthRemainder;
};

struct Window {
    int prime;
    int quotientSum = 0;
    std::vector<Scale> scales;

    Window(int base, Word width, Word top) : prime(base) {
        assert(top < (Word(1) << 40));
        for (Word q = prime;; q *= prime) {
            scales.push_back({q, width % q});
            quotientSum += static_cast<int>(width / q);
            if (q > 2 * top)
                break;
        }
        assert(!scales.empty() && scales.back().power > 2 * top);
    }

    int independent(Word lo, Word hi) const {
        auto value = quotientSum;
        for (const auto& scale : scales) {
            const auto q = scale.power;
            const auto r = lo / q == hi / q ? hi % q : q - 1;
            value += (r < scale.widthRemainder) - (q <= 2 * r);
        }
        return value;
    }

    int at(Word n) const { return independent(n, n); }

    int exact(Word lo, Word hi) const {
        std::array<int, 16> best;
        best.fill(infinity);
        best[0] = 0;
        const auto p = static_cast<Word>(prime);
        Word previousPower = 1;
        for (const auto& scale : scales) {
            const auto w = scale.widthRemainder / previousPower;
            const auto l = lo % p;
            const auto h = hi % p;
            lo /= p;
            hi /= p;
            previousPower = scale.power;
            std::array<int, 16> next;
            next.fill(infinity);
            for (unsigned state = 0; state < best.size(); ++state) {
                if (best[state] == infinity)
                    continue;
                const bool belowWidth = state & 1;
                const bool carry = state & 2;
                const bool belowLower = state & 4;
                const bool aboveUpper = state & 8;
                for (Word d = 0; d < p; ++d) {
                    const bool bw = d < w || (d == w && belowWidth);
                    const bool c = 2 * d + carry >= p;
                    const bool bl = d < l || (d == l && belowLower);
                    const bool bu = h < d || (h == d && aboveUpper);
                    const auto index = unsigned(bw) + 2 * unsigned(c) +
                        4 * unsigned(bl) + 8 * unsigned(bu);
                    const auto score = best[state] + int(bw) - int(c);
                    next[index] = std::min(next[index], score);
                }
            }
            best = next;
        }
        assert(lo == 0 && hi == 0);
        return quotientSum + *std::min_element(best.begin(), best.begin() + 4);
    }
};

Word binomial(int n, int k) {
    Word result = 1;
    for (int i = 1; i <= k; ++i)
        result = result * (n - i + 1) / i;
    return result;
}

Word countMasks(int bits, int slack) {
    Word total = 0;
    for (auto k = 0; k <= std::min(bits, slack); ++k)
        total += binomial(bits, k);
    return total;
}

struct Result {
    std::array<Word, primes.size()> leaves{};
    std::array<Word, primes.size()> nodes{};
    Word single{};
    Word skipped{};
    Word skipNodes{};
    Word largestGain{};
    Word exampleLower{}, exampleUpper{};
    int exampleBits{}, exampleSlack{}, examplePrime{}, exampleLoose{}, exampleExact{};
};

void visit(Word width, Word cut, bool exact, const std::vector<Window>& windows,
           int bits, int slack, Word hi, Result& result) {
    if (hi < cut) {
        result.skipped += countMasks(bits, slack);
        ++result.skipNodes;
        return;
    }
    if (2 * std::popcount(hi) < static_cast<int>(width) + std::popcount(hi - width)) {
        result.leaves[0] += countMasks(bits, slack);
        ++result.nodes[0];
        return;
    }
    if (bits == 0 || slack == 0) {
        ++result.single;
        return;
    }
    const auto lo = hi - ((Word(1) << bits) - (Word(1) << std::max(0, bits - slack)));
    assert(lo >= width);
    for (std::size_t i = 0; i < windows.size(); ++i) {
        const auto& window = windows[i];
        const auto lower = window.independent(lo, hi);
        int minimum = lower;
        if (lower <= 0 && exact && window.at(hi) > 0 && window.at(lo) > 0)
            minimum = window.exact(lo, hi);
        if (minimum > 0) {
            const auto cover = countMasks(bits, slack);
            result.leaves[i+1] += cover;
            ++result.nodes[i+1];
            if (lower <= 0 && cover > result.largestGain) {
                result.largestGain = cover;
                result.exampleLower = lo;
                result.exampleUpper = hi;
                result.exampleBits = bits;
                result.exampleSlack = slack;
                result.examplePrime = window.prime;
                result.exampleLoose = lower;
                result.exampleExact = minimum;
            }
            return;
        }
    }
    visit(width, cut, exact, windows, bits - 1, slack, hi, result);
    visit(width, cut, exact, windows, bits - 1, slack - 1, hi - (Word(1) << (bits - 1)), result);
}

void run(int width, bool exact, Word cut) {
    constexpr int slack = 6;
    const auto bits = width - std::popcount(static_cast<unsigned>(width)) + slack;
    const auto top = (Word(1) << bits) - 1;
    std::vector<Window> windows;
    for (std::size_t i = 1; i < primes.size(); ++i)
        windows.emplace_back(primes[i], width, top);
    Result result;
    visit(width, cut, exact, windows, bits, slack, top, result);
    auto total = result.single + result.skipped;
    auto nodes = result.single + result.skipNodes;
    for (std::size_t i = 0; i < primes.size(); ++i) {
        total += result.leaves[i];
        nodes += result.nodes[i];
    }
    assert(total == countMasks(bits, slack));
    std::cout << "{\"width\":" << width << ",\"exactMinima\":" << (exact ? "true" : "false")
              << ",\"cut\":" << cut << ",\"masks\":" << total
              << ",\"nodes\":" << nodes << ",\"single\":" << result.single
              << ",\"skipped\":" << result.skipped << ",\"skipNodes\":" << result.skipNodes
              << ",\"example\":{\"masks\":" << result.largestGain
              << ",\"lo\":" << result.exampleLower << ",\"hi\":" << result.exampleUpper
              << ",\"bits\":" << result.exampleBits << ",\"slack\":" << result.exampleSlack
              << ",\"prime\":" << result.examplePrime << ",\"oldDeficit\":" << result.exampleLoose
              << ",\"exactDeficit\":" << result.exampleExact << "}}" << std::endl;
}

void replay() {
    std::mt19937 rng(396);
    auto tested = 0;
    for (const auto p : primes) {
        for (Word width = 1; width <= 32; ++width) {
            const Window window(p, width, 1024);
            for (int sample = 0; sample < 250; ++sample) {
                const Word lo = width + rng() % (1024 - width);
                const Word hi = std::min<Word>(1024, lo + rng() % 100);
                auto min = infinity;
                for (auto n = lo; n <= hi; ++n) {
                    int value = 0;
                    for (const auto& scale : window.scales) {
                        const auto q = scale.power;
                        value += 3 * int(n / q) - int((2*n) / q) - int((n-width) / q);
                    }
                    assert(value == window.at(n));
                    min = std::min(min, value);
                }
                assert(window.exact(lo, hi) == min);
                assert(window.independent(lo, hi) <= min);
                ++tested;
            }
        }
    }
    std::cout << "{\"integerIntervalsChecked\":" << tested << "}" << std::endl;
}

int main(int argc, char** argv) {
    replay();
    if (argc == 2 && std::string_view(argv[1]) == "--replay")
        return 0;
    for (const auto width : {26, 28}) {
        const Word known = Word(1) << (width == 26 ? 27 : 29);
        for (const Word cut : {Word(0), known})
            for (const bool exact : {false, true})
                run(width, exact, cut);
    }
}
