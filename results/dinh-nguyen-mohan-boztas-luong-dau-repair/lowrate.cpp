// Compile using c++ -std=c++17 -O2 lowrate.cpp -o /tmp/dinh-lowrate
// Independent model: directly transmit linear functionals of degree-one messages.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Byte = unsigned;
using Points = std::vector<Byte>;

void ensure(bool statement, const char* explanation) {
    if (!statement) throw std::runtime_error(explanation);
}

// Multiply as ordinary binary polynomials, then divide by the full modulus.
Byte product(Byte a, Byte b) {
    unsigned polynomial = 0;
    for (unsigned bit = 0; bit < 8; ++bit)
        if ((a >> bit) & 1) polynomial ^= b << bit;
    for (int degree = 14; degree >= 8; --degree)
        if ((polynomial >> degree) & 1) polynomial ^= 0x11du << (degree - 8);
    return polynomial;
}

Byte power(Byte a, unsigned e) {
    Byte result = 1;
    while (e--) result = product(result, a);
    return result;
}

Byte reciprocal(Byte a) {
    for (Byte b = 1; b <= 255; ++b)
        if (product(a, b) == 1) return b;
    throw std::runtime_error("missing reciprocal");
}

struct Span {
    std::array<bool, 256> contains{};
    Points points{0};
    Span() { contains[0] = true; }

    bool insert(Byte x) {
        if (contains[x]) return false;
        auto n = points.size();
        for (std::size_t i = 0; i < n; ++i) {
            Byte y = points[i] ^ x;
            contains[y] = true;
            points.push_back(y);
        }
        return true;
    }
};

struct LocalRepair {
    int reciprocal_dimension = 0;
    int bandwidth = 0;
    // Each pair (x,u) requests the single bit [1] (u f(x)), the
    // constant coefficient of the product in the polynomial byte basis.
    // This nonzero linear functional has the same nondegenerate pairing
    // as the absolute trace after an invertible scalar renormalization.
    std::vector<std::pair<Byte, Byte>> queries;
};

LocalRepair make_scheme(const Points& A, Byte a) {
    Points helpers;
    for (auto x : A) if (x != a) helpers.push_back(x);
    ensure(helpers.size() >= 2, "k=2 requires two or more helpers");
    Points normalized;
    for (auto x : helpers) normalized.push_back(reciprocal(x ^ a));
    Span directions;
    LocalRepair scheme;
    for (Byte b : normalized)
        if (directions.insert(b ^ normalized[0])) ++scheme.reciprocal_dimension;
    const int s = scheme.reciprocal_dimension;
    scheme.bandwidth = 8 + (8 + s - 1) / s;
    Span recovered;
    while (recovered.points.size() < 256) {
        // Find a scalar copy of S adding as many dimensions as possible.
        const auto expected_size = std::min<std::size_t>(
            256, recovered.points.size() * directions.points.size());
        bool found = false;
        for (Byte w = 1; w <= 255; ++w) {
            Span trial = recovered;
            std::vector<std::size_t> indices;
            for (std::size_t i = 1; i < helpers.size(); ++i)
                if (trial.insert(product(w, normalized[i] ^ normalized[0])))
                    indices.push_back(i);
            if (trial.points.size() != expected_size) continue;
            scheme.queries.emplace_back(helpers[0], product(w, normalized[0]));
            for (auto i : indices)
                scheme.queries.emplace_back(helpers[i], product(w, normalized[i]));
            recovered = trial;
            found = true;
            break;
        }
        ensure(found, "no maximal-dimension scalar translate");
    }
    ensure(scheme.queries.size() == static_cast<unsigned>(scheme.bandwidth),
           "selected basis did not attain claimed bandwidth");
    return scheme;
}

// For each possible f(X)=v+(X-a)t, check that two equal download words
// always determine the same erased byte. This uses no dual rank calculation.
void verify_decoding(const LocalRepair& scheme, Byte a) {
    ensure(scheme.bandwidth <= 16, "unexpected bandwidth");
    std::vector<int> decoder(1u << scheme.bandwidth, -1);
    std::array<unsigned, 256> message_part{}, interference_part{};
    unsigned pos = 0;
    for (auto [x, u] : scheme.queries) {
        ensure(x != a, "query to erased coordinate");
        Byte slope = product(x ^ a, u);
        for (Byte v = 0; v <= 255; ++v) {
            message_part[v] |= (product(v, u) & 1u) << pos;
            interference_part[v] |= (product(v, slope) & 1u) << pos;
        }
        ++pos;
    }
    for (Byte t = 0; t <= 255; ++t) {
        for (Byte v = 0; v <= 255; ++v) {
            auto &entry = decoder[message_part[v] ^ interference_part[t]];
            ensure(entry == -1 || entry == static_cast<int>(v),
                   "ambiguous download word");
            entry = static_cast<int>(v);
        }
    }
}

struct Range { int best = 16; int worst = 0; };
Range check(const Points& A) {
    Range r;
    for (auto a : A) {
        auto scheme = make_scheme(A, a);
        verify_decoding(scheme, a);
        r.best = std::min(r.best, scheme.bandwidth);
        r.worst = std::max(r.worst, scheme.bandwidth);
    }
    return r;
}

int main() {
    const Byte g = power(2, 17);
    ensure((power(g, 4) ^ g ^ 1) == 0, "wrong Conway root");
    Points F{0}, I{0};
    for (unsigned i = 0; i < 15; ++i) {
        F.push_back(power(g, i));
        I.push_back(i + 1);
    }
    std::cout << "n subfield_min subfield_max isal_min isal_max\n";
    for (unsigned n = 3; n <= 16; ++n) {
        auto f = check(Points(F.begin(), F.begin() + n));
        auto i = check(Points(I.begin(), I.begin() + n));
        std::cout << n << ' ' << f.best << ' ' << f.worst << ' '
                  << i.best << ' ' << i.worst << '\n';
        if (n == 6)
            ensure(f.best == 10 && f.worst == 11 && i.best == 10 && i.worst == 10,
                   "six-point counterexample did not replay");
        if (n == 16)
            ensure(f.best == 10 && f.worst == 10 && i.best == 9 && i.worst == 9,
                   "full-length counterexample did not replay");
    }
    const auto witness = make_scheme(I, 0);
    std::cout << "ISA-L at zero, (helper, multiplier) for constant-coefficient bits:";
    for (auto [x, u] : witness.queries) std::cout << " (" << x << ',' << u << ')';
    std::cout << '\n';
    return 0;
}
