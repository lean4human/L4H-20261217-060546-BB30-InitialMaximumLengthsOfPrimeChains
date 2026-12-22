# Sparse upper-bound certificates for prime chains

Lean verifies a certificate where only selected states carry scores. Every score bounds the length of a chain prefix ending at that pair. At a successor with a stored score, the checker requires an increase of at least one. At an unscored successor, it checks the continuation with one added to the current score. A depth limit makes the checker halt and causes it to reject an unchecked continuation. The proof allows any selection of stored states whose checks pass. [Soundness proof](SparseRankCertificate.lean)

For bound 8, Lean checks a final portion of the numerical search from four entrance pairs. If a chain reaches any listed pair within its first 8,227 terms, its full length is at most 8,241. The certificate stores 16 scores. The other states in this portion are reached by checked expansions from those scores. The full bound still needs checks for earlier states and a proof that all crossings into the final portion enter with the required score bound. [Lean certificate](BoundEightTail.lean)

## Exact continuations from the four entrances

Lean verifies both a maximum and an attaining suffix for each previously listed entrance. The extra terms are counted after the second prime of the pair.

| Previous prime | Last prime | Exact extra terms at bounds 8 and 9 |
| ---: | ---: | ---: |
| 5,998,799 | 6,002,273 | 1 |
| 5,998,891 | 6,002,383 | 14 |
| 5,998,891 | 6,002,387 | 3 |
| 5,998,891 | 6,002,389 | 11 |

The verifier keeps each integer in a successor interval unless a proper divisor is checked. Any missing divisor leaves that candidate in the search. Lean checks every retained branch to the claimed depth and proves primality and legality of each attaining suffix. Starting at these odd pairs, the parity argument transfers the same results to bound 9. The exact suffix bound applies at any occurrence of a listed pair. [Lean verification](ExactTailLengths.lean)

Run `python3 ExactTailReplay.py` for the independent trial-division replay. It completed 154 states across both bounds, 77 for each bound, and printed the four checked suffixes. The claims about global maximum lengths still require certificates for the earlier portions of the searches.

Crespi de Valldaura’s sequence supplies the target values. ElonSG proposed the interval certificates and verified attainment in Lean. AlyciaBHZ reported the sparse replay at bounds 8 and 9. This branch formalizes its sparse score check and verifies the selected portion of the concrete bound-8 certificate. The original code and explanations here are available under CC BY 4.0. [OEIS A181437](https://oeis.org/A181437) · [Interval certificates](https://github.com/lean4human/L4H-20261217-060546-BB30-InitialMaximumLengthsOfPrimeChains/issues/3#issuecomment-7835708444) · [Sparse replay](https://github.com/lean4human/L4H-20261217-060546-BB30-InitialMaximumLengthsOfPrimeChains/issues/3#issuecomment-7897065504)

Run the C++ replay to regenerate the 77 rows whose second entry is at least 6,000,000. Its sieve limit is 10,000,000, and the largest candidate successor in that run is 6,054,917.

```sh
clang++ -std=c++17 -O3 -Wall -Wextra tail-replay.cpp -o tail-replay
./tail-replay 2>tail-rows.txt
wc -l tail-rows.txt
```

To replay Lean from the topic root after installing the pinned dependencies, run the following.

```sh
cd lean/environment
lake env sh -eu -c '
  research=../../research/sparse-prime-chain-scores
  export LEAN_PATH="$research:$LEAN_PATH"
  lean --trust=0 --root=../targets/proposition \
    -o "$research/Target.olean" ../targets/proposition/Target.lean
  for module in FrontierCertificate Bound2Data CheckSmallCertificate FastTreeCertificate SparseRankCertificate; do
    lean --trust=0 -DwarningAsError=true --root="$research" \
      -o "$research/$module.olean" "$research/$module.lean"
  done
  for module in BoundEightTail ExactTailLengths; do
    lean --trust=0 -DwarningAsError=true --root="$research" \
      -DmaxRecDepth=20000 -DmaxHeartbeats=4000000 "$research/$module.lean"
  done
'
```

The theorem's axiom report lists `propext`, `Classical.choice` and `Quot.sound`. [Frozen proposition](https://github.com/lean4human/L4H-20261217-060546-BB30-InitialMaximumLengthsOfPrimeChains/blob/f216dd1aebcece38343f679a82cf5e4bfe74fa91/lean/targets/proposition/Target.lean)
