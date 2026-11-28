// Independent exact replay. Enumerate every 4-space containing 1 instead of
// using the short common-orbit argument in the Python implementation.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Elt = unsigned;
using Basis = std::array<Elt, 4>;

struct Field {
    std::array<Elt, 510> exp{};
    std::array<Elt, 256> log{};
    Field() {
        Elt x = 1;
        for (Elt i = 0; i < 255; ++i) {
            assert(i == 0 || x != 1);
            exp[i] = exp[i + 255] = x;
            log[x] = i;
            x *= 2;
            if (x >= 256) x ^= 285;
        }
        assert(x == 1);
    }
    Elt mul(Elt x, Elt y) const {
        return x && y ? exp[log[x] + log[y]] : 0;
    }
    Elt ratio(Elt x, Elt y) const {
        assert(y);
        return x ? exp[255 + log[x] - log[y]] : 0;
    }
};

struct Ordering {
    size_t target;
    Elt thirdRatio, fourthRelative;
};

std::vector<Ordering> arrangements(const std::array<Elt, 5>& list, const Field& f) {
    std::vector<Ordering> result;
    for (size_t e = 0; e < list.size(); ++e) {
        std::vector<Elt> t;
        for (Elt x : list) if (x != list[e]) t.push_back(f.ratio(1, x ^ list[e]));
        std::sort(t.begin(), t.end());
        do {
            Elt v = f.ratio(t[2] ^ t[0], t[2] ^ t[1]);
            Elt w = f.ratio(t[3] ^ t[0], t[3] ^ t[1]);
            result.push_back({e, v, f.ratio(w,v)});
        } while (std::next_permutation(t.begin(),t.end()));
    }
    return result;
}

void replay(const Field& f, const std::array<Elt, 5>& list, std::array<int, 5> expected) {
    auto orders = arrangements(list, f);
    std::array<int, 5> best{32,32,32,32,32};
    int total = 0;
    // Unique reduced basis with ascending highest pivots. The first row equals 1.
    for (Elt a = 2; a < 256; a += 2) {
        for (Elt b = 2 * std::bit_floor(a); b < 256; b += 2) {
            if (b & std::bit_floor(a)) continue;
            for (Elt c = 2 * std::bit_floor(b); c < 256; c += 2) {
                if (c & (std::bit_floor(a) | std::bit_floor(b))) continue;
                ++total;
                std::array<Elt, 16> space{};
                std::array<bool, 256> inside{};
                int n = 1;
                for (Elt v : Basis{1,a,b,c}) {
                    for (int j = 0; j < n; ++j) space[n+j] = v ^ space[j];
                    n *= 2;
                }
                for (Elt x : space) inside[x] = true;
                std::array<int,256> sizes{};
                auto intersection = [&](Elt v) {
                    if (!sizes[v]) {
                        for (Elt x : space) sizes[v] += inside[f.mul(x,v)];
                    }
                    return sizes[v];
                };
                for (auto [e, v, w] : orders) {
                    if (intersection(v) == 1) {
                        int fourthBits = 8 - (std::bit_width(unsigned(intersection(w))) - 1);
                        best[e] = std::min(best[e], 12 + fourthBits);
                    }
                }
            }
        }
    }
    assert(total == 11811 && best == expected);
    std::cout << total << " normalized spaces, least three-full-kernel costs";
    for (int r : best) std::cout << ' ' << r;
    std::cout << '\n';
}

int main() {
    Field f;
    replay(f, {0,1,f.exp[17],f.exp[34],f.exp[51]}, {18,18,16,18,18});
    replay(f, {0,1,2,3,4}, {17,17,17,18,17});
}
