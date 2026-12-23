# An exact linear-programming barrier at 115/137 for a local configuration system related to Erdős Problem #644

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)), Independent Researcher
**Version:** 1.0.1 (December 23, 2026) · **DOI:** `10.5281/zenodo.25560268` · **Concept DOI:** `10.5281/zenodo.25552997`
**Paper:** [`paper/main.pdf`](paper/main.pdf) (14 pages) · **License:** Apache-2.0

> **Scope.** The number `115/137` is the exact sharpness barrier of a linear-programming relaxation of a local configuration system. It is not a statement about the combinatorial quantity `f(k,7)` of Erdős Problem #644. A feasible point of the relaxation is not a hypergraph. Nothing here is a counterexample to `f(k,7)`, or a lower bound on it, and no new upper bound is claimed either.

## Background

A family of `k`-element sets has property `(7,2)` if any seven of its members can be met by two points. `f(k,7)` is the largest number of points that may be needed to meet all members of such a family. [Problem #644](https://www.erdosproblems.com/644) asks whether `f(k,7) = (3/4 + o(1))k`. Upper bounds assume a counterexample, record the sizes of a few intersections, and derive contradictory linear inequalities. For one such system, with 28 variables and 88 branches, this repository determines exactly at which slope `α = T/K` the contradiction disappears.

## Results

| Statement | Evidence |
|---|---|
| The system is infeasible in all 88 branches for `115/137 ≤ α < 1` | hand proof: one identity between five rows |
| The stated non-strict system is feasible on `[5/6, 115/137)`, and making all weak rows as strict as their sources leaves the LP barrier at `115/137` | hand proof (`A`, `B` on stated rows; `|G ∩ I| = 2L + 2w` family) + dual-ISA `strict_rows` (`A+`–`B'`, 256 systems, 83 slacked rows strict at once, digest `73e1989a55b14915`) |
| At the threshold every limit point has `X = Y = 4`, `w = 0`, `R = S ∈ [0,3]`, `h, h' ∈ [32,35]`, `\|G ∩ I\| ∈ [92,101]`, in units with `K = 137` | hand proof; attainment by exact solver |
| Tests that place the two replies `G` and `I` in one list of seven edges do not move the threshold | exhaustive enumeration, and a separate search in Python |
| A test with five anchors and two blocks cannot exclude the known point of slope `162/193`, where `G` and `I` share at least `907/7` of `193` points | hand proof and exhaustive search |

The identity behind the first line is

```
5(X-Y) + 10(JM-2X-Y) + 36w + 3(3*eps1-(x-2f)) + 3(3*eps2-(y-2f)) = 2(115K - 137T)
```

All five terms on the left are nonnegative in a solution and three of them are positive, so `T/K < 115/137`.

The enumeration covers 392,531 covers. Of these, 384,520 belong to the tests with `G` and `I`; the other 8,011 belong to two known tests that serve as a positive control.


## What is new in Version 1.0.1 (Dual-ISA Strict-Rows Erratum)

A post-release audit of the 302-row generator found 31 rows stated non-strictly where their source lemmas are strict (four per barrier leaf: two triangle inequalities `h <= y + c - P`, `h' <= x + c' - P` and two pivot-case rows `c + bI >= Q`, `c' + bG >= Q`; zero rows stricter than their source). Version 1.0.1:
1. Scopes the `A`–`B` segment and `|G ∩ I| = Q` family explicitly to the stated non-strict row set, and quantifies the segment-filter check strictly to the enumerated zero-query joint `(G, I)` cover families.
2. Adds dual-ISA verified `data/results/strict_rows_summary.json` (bit-identical `x86_64` and `aarch64` digest `73e1989a55b14915…`, `256` C++-verified systems across all `16` barrier leaves, `128/128` weak/strict triangle pairs keeping exact thresholds with `0` closed, `28,288` homogeneous rows with no absolute term, and explicit strict-slack segment `A+`–`B'` surviving at `75/75` mixes with all `83` slacked rows—including `case.G2` and `case.I2`—strict simultaneously).
3. Confirms the core conclusion: **making these rows as strict as their sources leaves the barrier of the LP relaxation at `115/137`, because one leaf keeps a strict segment up to it** (strictly about the LP relaxation, never `f(k, 7)`).

## Contents

| Path | Content |
|---|---|
| `src/barrier/` | rows of the system, the points `A` and `B`, threshold computation |
| `src/exactlp/` | exact rational solver with integer infeasibility certificates, and a C++20 checker |
| `src/system/` | generator for the larger system at any slope, compared row by row with a certificate corpus |
| `src/gi_covers/` | exhaustive enumeration of covers in C++20 with exact arithmetic |
| `data/results/` | outputs of all computations; `headline_values.json` ties each number quoted in the paper to its source |
| `data/certs_115_137.dat.gz` | corpus of 2,846 certificates used as test data |
| `repro/` | offline verifier, replay script, receipts of the runs on x86_64 and aarch64 |

## Verification

Python 3.11 or newer; no packages, no network:

```bash
sha256sum --strict -c SHA256SUMS && python3 -B repro/verify_all.py
```

The verifier takes about a minute. It checks the hashes and receipts, expands the identity from the definitions, checks all 6,968 certificates and 160 solutions of the threshold computation against the rows, repeats the search for covers at `B` with a different method, and finally rejects 21 deliberately damaged copies of the package.

To repeat the full computations (C++20 compiler needed, ten to twenty minutes on one core):

```bash
python3 -B repro/run_all.py /tmp/barrier-replay            # add --sanitizers for sanitizer builds
```

| Computation | Digest of the original runs, equal on both architectures |
|---|---|
| `exactlp` | `435423262eab5c660fd4a77176daa972e002a9a1e8960840d63dd38d070b4c20` |
| `system` | `9a1333c062fb2ac5337fee196b3ea4d739db5ab1597331702d0d378560a46ef9` |
| `barrier` | `9598a4ad10757a2f716dff92a34296f54c83338cc5ae08f9b65294ff5d9a6549` |
| `gi_covers` | `62d5afb988e5802615ba3747dcaaf4a189317b3e3ed19a2ff76f65593beb15dd` |

For publication, internal labels were removed from comments and strings and some identifiers were renamed. The published sources were run again on both architectures; the receipts contain both sets of runs.

## Limits

- The rows are taken as given. That they hold in every counterexample is a combinatorial statement that is not proved here. The certificate corpus stems from separate unpublished work of the author and is test data, not a claimed bound.
- The generator reproduces every row used by the corpus, but it is not complete. Section 6 of the paper names two valid rows that it lacks and shows that the threshold is unchanged when they are added to the leaf studied there.
- The two encodings of the rows were written separately but rest on the same notes.
- It is open whether points of the relaxation correspond to edge configurations, even locally.
- No part of this release was checked by a proof assistant.

## Related work

The upper bound for which the author has published a proof is `f(k,7) ≤ ⌈37k/44⌉` for `k ≥ 2`: *A Four-Test Upper Bound on Transversal Numbers of k-Uniform Hypergraphs with Property (7, 2)*, [10.5281/zenodo.25449552](https://doi.org/10.5281/zenodo.25449552) (all versions: [10.5281/zenodo.25382787](https://doi.org/10.5281/zenodo.25382787)). The classical sources are Erdős, Fon-Der-Flaass, Kostochka and Tuza (1992), Fon-Der-Flaass, Kostochka and Woodall ([1999](https://doi.org/10.1016/S0012-365X(99)00114-4)) and Kostochka ([2002](https://doi.org/10.1007/s004930200013)). The paper discusses these and recent independent work.

## Citation

See [`CITATION.cff`](CITATION.cff).
