// A single-cell interpreter. No dependency on a macro program or a theorem.
// Run as a filter. Each line gives a table with explicit halts, q, head,
// first tape coordinate, bits ('-' for empty), number of checkpoints, times.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using std::int64_t;
struct Action {
    int write, move, next;
};

static void require(bool valid) {
    if (!valid) throw std::invalid_argument("invalid request or tape bounds exceeded");
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string table, bits;
    char state;
    int h, start, cases;
    constexpr int radius = 131072;
    std::vector<unsigned char> buffer(2 * radius + 1, 0);
    auto tape = buffer.data() + radius;
    while (std::cin >> table >> state >> h >> start >> bits >> cases) {
        std::array<Action, 12> rules{};
        const int rows = int(table.size() + 1) / 7;
        require(rows >= 1 && rows <= 6 && int(table.size()) == 7 * rows - 1);
        for (int q = 0; q < rows; ++q) {
            require(q == 0 || table[7*q-1] == '_');
            for (int x = 0; x < 2; ++x) {
                int k = 7*q + 3*x;
                int v = table[k]-'0', p = table[k+2]-'A';
                char d = table[k+1];
                require((v == 0 || v == 1) && (d == 'R' || d == 'L'));
                require((p >= 0 && p < rows) || p == 'Z'-'A');
                rules[2*q+x] = {v, d == 'R' ? 1 : -1, p};
            }
        }
        if (bits == "-") bits.clear();
        require(h >= -radius && h <= radius && state >= 'A' && state < 'A'+rows);
        require(start >= -radius && start <= radius && bits.size() <= size_t(radius-start+1));
        require(cases > 0 && cases <= 10000);
        for (size_t i = 0; i < bits.size(); ++i) {
            require(bits[i] == '0' || bits[i] == '1');
            tape[start+int(i)] = bits[i]-'0';
        }
        int lo = h, hi = h, q = state-'A', mask = 0;
        int64_t t = 0, lastL = 0, lastR = 0, end = 0;
        for (int k = 0; k < cases; ++k) {
            int64_t limit;
            require(bool(std::cin >> limit) && limit >= end && limit <= 2000000000);
            end = limit;
            while (t < limit && q != 'Z'-'A') {
                int i = 2*q + tape[h];
                const Action a = rules[i];
                mask |= 1 << i;
                tape[h] = a.write;
                h += a.move;
                q = a.next;
                ++t;
                if (h < lo) { lo = h; lastL = t; require(lo >= -radius); }
                if (h > hi) { hi = h; lastR = t; require(hi <= radius); }
            }
            // Return the actual halt time even if asked for a later sample.
            int l = std::min(lo, start), r = std::max(hi, start+int(bits.size())-1);
            while (l <= r && !tape[l]) ++l;
            while (r >= l && !tape[r]) --r;
            std::string word;
            for (int j = l; j <= r; ++j) word.push_back(char('0'+tape[j]));
            std::cout << t << ' ' << char('A'+q) << ' ' << h << ' ' << lo << ' ' << hi
                      << ' ' << lastL << ' ' << lastR << ' ' << mask << ' '
                      << (word.empty() ? 0 : l) << ' ' << (word.empty() ? "-" : word) << '\n';
        }
        std::fill(tape + std::min(lo,start), tape + std::max(hi+1,start+int(bits.size())), 0);
        std::cout.flush();
    }
    return std::cin.eof() ? 0 : 1;
}
