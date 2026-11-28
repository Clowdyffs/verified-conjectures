// Find integer potentials directly, without reading the stored certificate.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <utility>
#include <vector>

using Edge = std::pair<int,int>;
constexpr std::array<Edge,14> edges = {{{0,3},{0,5},{0,7},{1,2},{1,4},{1,7},
    {2,5},{2,6},{3,4},{3,6},{4,6},{4,7},{5,6},{5,7}}};
struct Arc {int u,v,delta;};

// Encode p[v] <= p[u] + delta. Relaxation from all-zero positions
// yields feasible integer positions or detects a negative cycle.
bool solve(std::vector<Arc> &constraints, const std::vector<Edge> &far, size_t k,
           std::array<int,8> &p) {
    p.fill(0);
    for (int pass = 0; pass < 8; ++pass) {
        bool changed = false;
        for (auto [u,v,w] : constraints) {
            if (p[v] > p[u]+w) {
                p[v] = p[u]+w;
                changed = true;
            }
        }
        if (!changed) break;
        if (pass == 7) return false;
    }
    if (k == far.size()) return true;
    auto [u,v] = far[k];
    for (int direction = 0; direction < 2; ++direction) {
        constraints.push_back({u,v,-33});
        if (solve(constraints,far,k+1,p)) return true;
        constraints.pop_back();
        std::swap(u,v);
    }
    return false;
}

int main() {
    for (int mask = 0; mask < (1<<edges.size()); ++mask) {
        std::vector<Arc> constraints;
        std::vector<Edge> far;
        for (size_t j = 0; j < edges.size(); ++j) {
            auto [u,v] = edges[j];
            if ((mask>>j)&1) {
                constraints.push_back({u,v,32});
                constraints.push_back({v,u,32});
            } else far.push_back({u,v});
        }
        std::array<int,8> p;
        if (!solve(constraints,far,0,p)) return 1;
        auto [bottom,top] = std::minmax_element(p.begin(),p.end());
        if (*top-*bottom >= 512) return 1;
        for (size_t j = 0; j < edges.size(); ++j) {
            auto [u,v] = edges[j];
            if ((std::abs(p[u]-p[v])<=32) != bool((mask>>j)&1)) return 1;
        }
    }
    std::cout << "8 vertices, 14 edges, bound 13\n16384 of 16384 labelings realized at threshold 32\n";
}
