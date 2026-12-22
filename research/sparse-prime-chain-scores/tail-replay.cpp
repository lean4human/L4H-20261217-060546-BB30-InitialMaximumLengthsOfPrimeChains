#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

using State = std::pair<int, int>;
using Scores = std::map<State, int>;

bool trialPrime(int n) {
    if (n < 2) return false;
    for (int divisor = 2; divisor <= n / divisor; ++divisor) {
        if (n % divisor == 0) return false;
    }
    return true;
}

Scores direct(int bound, int cutoff) {
    Scores best;
    const int candidates = cutoff - 4;
    for (int mask = 0; mask < (1 << candidates); ++mask) {
        std::vector<int> terms{2, 3};
        for (int term = 4; term < cutoff; ++term) {
            if (mask & (1 << (term - 4))) terms.push_back(term);
        }

        bool legal = true;
        for (std::size_t i = 2; i < terms.size(); ++i) {
            const int difference = terms[i - 2] - 2 * terms[i - 1] + terms[i];
            if (!trialPrime(terms[i]) || std::abs(difference) > bound) {
                legal = false;
                break;
            }
        }
        if (!legal) continue;

        const auto n = terms.size();
        auto &score = best[{terms[n - 2], terms[n - 1]}];
        score = std::max(score, static_cast<int>(n));
    }
    return best;
}

struct Result {
    std::size_t states = 0;
    int length = 0;
    int bestEndpoint = 0;
    int lastReachable = 0;
    int largestCandidate = 0;
    State largestCandidateState{};
};

Result propagate(int bound, int cutoff, Scores *tiny = nullptr, int tailFloor = 0) {
    std::vector<bool> prime(cutoff, true);
    prime[0] = prime[1] = false;
    for (int divisor = 2; divisor <= (cutoff - 1) / divisor; ++divisor) {
        if (!prime[divisor]) continue;
        for (int multiple = divisor * divisor; multiple < cutoff; multiple += divisor)
            prime[multiple] = false;
    }

    // A row at q receives all lengths propagated from earlier rows.
    // Sorting combines duplicate predecessors before the row sends any successors.
    std::vector<std::vector<std::pair<int, int>>> rows(cutoff);
    rows[3].emplace_back(2, 2);
    Result result;
    for (int q = 3; q < cutoff; ++q) {
        auto row = std::move(rows[q]);
        std::sort(row.begin(), row.end());
        for (auto entry = row.cbegin(); entry != row.cend();) {
            const int p = entry->first;
            int length = entry->second;
            while (++entry != row.cend() && entry->first == p)
                length = std::max(length, entry->second);

            if (tiny) tiny->emplace(State{p, q}, length);
            if (tailFloor != 0 && q >= tailFloor) std::cerr << p << " " << q << " " << length << "\n";
            ++result.states;
            result.lastReachable = q;
            if (length > result.length) {
                result.length = length;
                result.bestEndpoint = q;
            }

            const int first = std::max(q + 1, 2 * q - p - bound);
            const int last = 2 * q - p + bound;
            if (last > result.largestCandidate) {
                result.largestCandidate = last;
                result.largestCandidateState = {p, q};
            }
            for (int next = first; next <= last && next < cutoff; ++next) {
                if (prime[next]) rows[next].emplace_back(q, length + 1);
            }
        }
    }
    return result;
}

int main() {
    using Clock = std::chrono::steady_clock;
    const auto start = Clock::now();
    const char *reason = "replay and comparisons completed";
    int status = 0;
    try {
        constexpr int tinyCutoff = 15;
        for (int bound : {1, 2, 8}) {
            Scores recurrence;
            const auto result = propagate(bound, tinyCutoff, &recurrence);
            const auto independent = direct(bound, tinyCutoff);
            if (recurrence != independent) throw std::runtime_error("tiny replay mismatch");
            std::cout << "direct check b=" << bound << " cutoff=" << tinyCutoff
                      << " raw=" << (1 << (tinyCutoff - 4))
                      << " matched states=" << result.states << " length=" << result.length << '\n';
        }

        for (int cutoff : {10'000, 10'000'000}) {
            const auto result = propagate(8, cutoff, nullptr, cutoff > 6'000'000 ? 6'000'000 : 0);
            std::cout << "b=8 cutoff=" << cutoff << " states=" << result.states
                      << " length=" << result.length << " endpoint=" << result.bestEndpoint
                      << " lastReachable=" << result.lastReachable
                      << " largestCandidate=" << result.largestCandidate
                      << " from=(" << result.largestCandidateState.first << ','
                      << result.largestCandidateState.second << ')'
                      << " closedWithoutSieveBeyondCutoff="
                      << (result.largestCandidate < cutoff ? "yes" : "no") << '\n';
        }
    } catch (const std::exception &error) {
        reason = "replay failed";
        status = 1;
        std::cerr << error.what() << '\n';
    }
    std::cout << "elapsed_seconds="
              << std::chrono::duration<double>(Clock::now() - start).count()
              << " stop=" << reason << '\n';
    return status;
}
