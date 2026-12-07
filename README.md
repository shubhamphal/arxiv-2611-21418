# arxiv-2611-21418

Lean 4 and Mathlib formalization of **True Coanalytic Completeness of Sumset-Irreducible Sets
Modulo Weighted Density-Zero Ideals**, answering Question 2.9 (Section 2, p. 4) of Pierre-Yves
Bienvenu and Paolo Leonetti (*Sumsets modulo ideals: Baire category and descriptive complexity*,
[arXiv:2611.21418](https://arxiv.org/abs/2611.21418), 2026) in the negative and upgrading
Theorem 2.10 and Remark 3.6 to exact `Pi^1_1`-completeness across all weighted density-zero
ideals `Z_w`.

- **Authors:** Shubham Milind Phal, Gemini (Google DeepMind)
- **License:** Apache-2.0
- **Toolchain:** `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` custom axioms)
- **Classification:** arXiv `math.NT`, `math.CO`, `math.LO`; MSC2020 `11B13`, `54E52`, `03E15`, `11B05`

## Mathematical Summary

Identify `P(N)` with Cantor space `{0, 1}^N` under the product topology. For a family
`I <= P(N)`, let `Sigma(I)` denote the family of subsets `A <= N` such that `symmDiff A (B + C)`
does not belong to `I` for any `B, C <= N` with `|B| >= 2` and `|C| >= 2`. For a positive
nonincreasing sequence `w : N -> R` with `sum_n w_n = infinity`, let `Z_w` denote the weighted
density-zero ideal (`w_n = 1` gives asymptotic density zero `Z`; `w_n = 1 / (n + 1)` gives
logarithmic density zero `I_log`).

1. **Exact `Pi^1_1`-completeness across all weighted density-zero ideals (Theorem 1.1 and
   Corollary 1.2):** For every weight sequence `w`, `Sigma(Z_w)` is coanalytic, admits a
   continuous Wadge reduction `Phi : Tr -> {0, 1}^N` from the space of trees on `N` with
   `Phi^{-1}(Sigma(Z_w)) = WF`, and is therefore `Pi^1_1`-complete, non-analytic, and
   non-Borel in `{0, 1}^N`. In particular, both `Sigma(Z)` (disproving Question 2.9 of
   Bienvenu and Leonetti) and `Sigma(I_log)` are `Pi^1_1`-complete and non-Borel.
2. **Two-sided Borel sandwich (Theorems 1.3 and 1.4):** For every weight sequence `w` with
   `w_{n+1} >= c_0 w_n` (`c_0 > 0`), the finite-factor family `Sigma_fin(Z_w)` is `Pi^0_4`
   and Borel (including `Sigma_fin(Z)` and `Sigma_fin(I_log)`). On the lower side, the uniform
   family `Sigma_unif(Z)` is `G_{delta sigma}`, Borel, and nonempty (witnessed with uniform
   gap `2^{-145}`), giving the strict chain
   `emptyset < Sigma_unif(Z) < Sigma(Z) < Sigma_fin(Z) < {0, 1}^N` with both intermediate
   differences `Sigma(Z) \ Sigma_unif(Z)` and `Sigma_fin(Z) \ Sigma(Z)` non-Borel.

## Public Declarations in `Arxiv261121418.lean`

All 17 public definitions (plus the product `TopologicalSpace` and `MeasurableSpace` instances
on `NatTreeSpace` at lines 123 and 126) and 26 exported theorems reside in namespace
`Arxiv261121418` in strictly ascending source-line order:

### Definitions

| Declaration | Source | Paper | Description |
| --- | --- | --- | --- |
| `Arxiv261121418.HasAtLeastTwo` | [`Arxiv261121418.lean#L47`](Arxiv261121418.lean#L47) | Section 1.1 | Nontriviality predicate requiring at least two distinct elements in S : Set N. |
| `Arxiv261121418.Sumset` | [`Arxiv261121418.lean#L51`](Arxiv261121418.lean#L51) | Section 1.1 | Pointwise sumset B + C = {b + c : b in B, c in C} of subsets of N. |
| `Arxiv261121418.AsymptoticDensityZero` | [`Arxiv261121418.lean#L56`](Arxiv261121418.lean#L56) | Section 1.1 | Ideal Z of subsets A of N satisfying lim_{n -> infinity} |A cap [0, n]| / n = 0. |
| `Arxiv261121418.IsWeightSequence` | [`Arxiv261121418.lean#L62`](Arxiv261121418.lean#L62) | Section 1.1 | Predicate on w : N -> R requiring w_n > 0, w_{n+1} <= w_n, and sum_n w_n = infinity. |
| `Arxiv261121418.WeightedDensityZero` | [`Arxiv261121418.lean#L67`](Arxiv261121418.lean#L67) | Section 1.1 | Weighted density-zero ideal Z_w of subsets A of N with W_A(n) / W(n) -> 0. |
| `Arxiv261121418.LogarithmicDensityZero` | [`Arxiv261121418.lean#L76`](Arxiv261121418.lean#L76) | Section 1.1 | Logarithmic density-zero ideal I_log = WeightedDensityZero (fun n => 1 / (n + 1)). |
| `Arxiv261121418.SumsetIrreducibles` | [`Arxiv261121418.lean#L81`](Arxiv261121418.lean#L81) | Section 1.1 | Family Sigma(I) of subsets A of N with symmDiff A (B + C) not in I for all |B|, |C| >= 2. |
| `Arxiv261121418.FiniteFactorIrreducibles` | [`Arxiv261121418.lean#L88`](Arxiv261121418.lean#L88) | Section 1.2 | Family Sigma_fin(I) forbidding I-approximate factorizations B + C with B or C finite. |
| `Arxiv261121418.UniformSumsetIrreducibles` | [`Arxiv261121418.lean#L96`](Arxiv261121418.lean#L96) | Section 1.2 | Family Sigma_unif(Z) requiring a uniform positive upper-density gap across all |B|, |C| >= 2. |
| `Arxiv261121418.CantorFamily` | [`Arxiv261121418.lean#L105`](Arxiv261121418.lean#L105) | Section 1.1 | Realization of F <= P(N) inside Cantor space N -> Bool via indicator functions. |
| `Arxiv261121418.IsNatTree` | [`Arxiv261121418.lean#L110`](Arxiv261121418.lean#L110) | Section 1.2 | Prefix-closed tree predicate on subsets T of List N. |
| `Arxiv261121418.HasInfiniteBranch` | [`Arxiv261121418.lean#L115`](Arxiv261121418.lean#L115) | Section 1.2 | Existence of alpha : N -> N whose length-m prefixes belong to T for every m >= 1. |
| `Arxiv261121418.NatTreeSpace` | [`Arxiv261121418.lean#L120`](Arxiv261121418.lean#L120) | Section 1.2 | Space Tr of prefix-closed trees on N equipped with induced product topology and Borel structure. |
| `Arxiv261121418.WellFoundedTrees` | [`Arxiv261121418.lean#L130`](Arxiv261121418.lean#L130) | Section 1.2 | Subset WF of NatTreeSpace consisting of trees with no infinite branch. |
| `Arxiv261121418.IsAnalyticSet` | [`Arxiv261121418.lean#L136`](Arxiv261121418.lean#L136) | Section 1.2 | Analytic (Sigma^1_1) subset predicate: empty or continuous image of Baire space N -> N. |
| `Arxiv261121418.IsCoanalyticSet` | [`Arxiv261121418.lean#L141`](Arxiv261121418.lean#L141) | Section 1.2 | Coanalytic (Pi^1_1) subset predicate: complement is analytic. |
| `Arxiv261121418.IsCoanalyticComplete` | [`Arxiv261121418.lean#L147`](Arxiv261121418.lean#L147) | Section 1.2 | Coanalytic-completeness (Pi^1_1-completeness) via continuous Wadge reductions from N -> N. |

### Exported Theorems

| Theorem | Source | Paper | Statement |
| --- | --- | --- | --- |
| `Arxiv261121418.borel_cantor_eq_pi` | [`Arxiv261121418.lean#L154`](Arxiv261121418.lean#L154) | Section 2.1 | Equality of the Borel sigma-algebra and product sigma-algebra on Cantor space N -> Bool. |
| `Arxiv261121418.mem_asymptoticDensityZero_iff_div_succ` | [`Arxiv261121418.lean#L185`](Arxiv261121418.lean#L185) | Section 2.1 | Equivalence of |A cap [0, n]| / n -> 0 and |A cap [0, n]| / (n + 1) -> 0. |
| `Arxiv261121418.isWeightSequence_one` | [`Arxiv261121418.lean#L205`](Arxiv261121418.lean#L205) | Section 2.1 | The constant sequence w_n = 1 satisfies IsWeightSequence. |
| `Arxiv261121418.isWeightSequence_harmonic` | [`Arxiv261121418.lean#L210`](Arxiv261121418.lean#L210) | Section 2.1 | The harmonic sequence w_n = 1 / (n + 1) satisfies IsWeightSequence. |
| `Arxiv261121418.weightedDensityZero_one_eq` | [`Arxiv261121418.lean#L258`](Arxiv261121418.lean#L258) | Section 2.1 | Identity WeightedDensityZero (fun _ => 1) = AsymptoticDensityZero. |
| `Arxiv261121418.wellFoundedTrees_not_borel` | [`Arxiv261121418.lean#L972`](Arxiv261121418.lean#L972) | Lemma 2.3(3) | The set WF of well-founded trees is not Borel in NatTreeSpace. |
| `Arxiv261121418.cantor_wadge_of_isCoanalyticComplete` | [`Arxiv261121418.lean#L1010`](Arxiv261121418.lean#L1010) | Proposition 2.4(1) | Continuous Wadge reducibility of every coanalytic subset of {0, 1}^N to any Pi^1_1-complete set. |
| `Arxiv261121418.weightedIrreducibles_isCoanalytic` | [`Arxiv261121418.lean#L1031`](Arxiv261121418.lean#L1031) | Theorem 1.1(1), Proposition 2.4(2) | For every weight sequence w, CantorFamily (Sigma(Z_w)) is coanalytic in {0, 1}^N. |
| `Arxiv261121418.weightedIrreducibles_wadge_wellFoundedTrees` | [`Arxiv261121418.lean#L7675`](Arxiv261121418.lean#L7675) | Theorem 1.1(2) | Existence of continuous Phi : Tr -> {0, 1}^N with Phi^{-1}(Sigma(Z_w)) = WF for every weight sequence w. |
| `Arxiv261121418.weightedIrreducibles_coanalyticComplete` | [`Arxiv261121418.lean#L7692`](Arxiv261121418.lean#L7692) | Theorem 1.1(3) | Sigma(Z_w) is Pi^1_1-complete in {0, 1}^N for every weight sequence w. |
| `Arxiv261121418.weightedIrreducibles_not_analytic` | [`Arxiv261121418.lean#L7699`](Arxiv261121418.lean#L7699) | Theorem 1.1(3) | Sigma(Z_w) is not analytic in {0, 1}^N for every weight sequence w. |
| `Arxiv261121418.weightedIrreducibles_not_borel` | [`Arxiv261121418.lean#L7707`](Arxiv261121418.lean#L7707) | Theorem 1.1(3) | Sigma(Z_w) is not Borel in {0, 1}^N for every weight sequence w. |
| `Arxiv261121418.asymptoticIrreducibles_coanalyticComplete` | [`Arxiv261121418.lean#L7717`](Arxiv261121418.lean#L7717) | Corollary 1.2(1) | Sigma(Z) is Pi^1_1-complete in {0, 1}^N. |
| `Arxiv261121418.asymptoticIrreducibles_not_analytic` | [`Arxiv261121418.lean#L7723`](Arxiv261121418.lean#L7723) | Corollary 1.2(1) | Sigma(Z) is not analytic in {0, 1}^N. |
| `Arxiv261121418.arxiv_2611_21418` | [`Arxiv261121418.lean#L7730`](Arxiv261121418.lean#L7730) | Corollary 1.2(1) | Sigma(Z) is not a Borel subset of {0, 1}^N, answering Question 2.9 of Bienvenu and Leonetti in the negative. |
| `Arxiv261121418.logarithmicIrreducibles_coanalyticComplete` | [`Arxiv261121418.lean#L7738`](Arxiv261121418.lean#L7738) | Corollary 1.2(2) | Sigma(I_log) is Pi^1_1-complete in {0, 1}^N. |
| `Arxiv261121418.logarithmicIrreducibles_not_analytic` | [`Arxiv261121418.lean#L7743`](Arxiv261121418.lean#L7743) | Corollary 1.2(2) | Sigma(I_log) is not analytic in {0, 1}^N. |
| `Arxiv261121418.logarithmicIrreducibles_not_borel` | [`Arxiv261121418.lean#L7748`](Arxiv261121418.lean#L7748) | Corollary 1.2(2) | Sigma(I_log) is not Borel in {0, 1}^N. |
| `Arxiv261121418.weightedFiniteFactorIrreducibles_isPi04` | [`Arxiv261121418.lean#L7983`](Arxiv261121418.lean#L7983) | Theorem 1.3 | Sigma_fin(Z_w) belongs to Pi^0_4 for every weight sequence w with w_{n+1} >= c_0 w_n (c_0 > 0). |
| `Arxiv261121418.weightedFiniteFactorIrreducibles_borel` | [`Arxiv261121418.lean#L8119`](Arxiv261121418.lean#L8119) | Theorem 1.3 | Sigma_fin(Z_w) is Borel in {0, 1}^N for every weight sequence w with w_{n+1} >= c_0 w_n (c_0 > 0). |
| `Arxiv261121418.finiteFactorIrreducibles_borel` | [`Arxiv261121418.lean#L8132`](Arxiv261121418.lean#L8132) | Theorem 1.3 | Sigma_fin(Z) is Borel in {0, 1}^N. |
| `Arxiv261121418.logarithmicFiniteFactorIrreducibles_borel` | [`Arxiv261121418.lean#L8140`](Arxiv261121418.lean#L8140) | Theorem 1.3 | Sigma_fin(I_log) is Borel in {0, 1}^N. |
| `Arxiv261121418.uniformIrreducibles_isGdeltaSigma` | [`Arxiv261121418.lean#L8152`](Arxiv261121418.lean#L8152) | Theorem 1.4(1) | Sigma_unif(Z) is G_{delta sigma} (countable union of G_delta sets) in {0, 1}^N. |
| `Arxiv261121418.uniformIrreducibles_borel` | [`Arxiv261121418.lean#L8309`](Arxiv261121418.lean#L8309) | Theorem 1.4(1) | Sigma_unif(Z) is Borel in {0, 1}^N. |
| `Arxiv261121418.uniformIrreducibles_nonempty` | [`Arxiv261121418.lean#L8927`](Arxiv261121418.lean#L8927) | Theorem 1.4(2) | Sigma_unif(Z) is nonempty (witnessed with uniform constant epsilon = 2^{-145}). |
| `Arxiv261121418.borel_sandwich_asymptoticIrreducibles` | [`Arxiv261121418.lean#L9158`](Arxiv261121418.lean#L9158) | Theorem 1.4(3) | Full five-term strict sandwich emptyset < Sigma_unif(Z) < Sigma(Z) < Sigma_fin(Z) < {0, 1}^N with non-Borel gaps. |

## Repository Layout

- `Arxiv261121418.lean` -- self-contained Lean 4 development (17 public definitions, 2 canonical
  instances, and 26 exported theorems, 9,218 lines over 2 Mathlib imports).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- standalone specification and official
  Lean `comparator` configuration (`enable_nanoda: true`) across all 26 exported theorems.
- `paper/arxiv_2611_21418.tex`, `paper/arxiv_2611_21418.pdf` -- self-contained 25-page AMS paper
  aligned 1-to-1 with all 43 named public declarations of `Arxiv261121418.lean`.
- `formalization.yaml` -- Palomar Registry (`v0.4`) metadata manifest
  (<https://submit.palomar-registry.org/>).
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `docbuild/` -- pinned
  `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/`, `test/`, `.github/` -- source hygiene, manifest validator, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
```

To verify kernel-level conformance with [`comparator`](https://github.com/leanprover/comparator):

```bash
./scripts/verify-comparator.sh
```

## License

Licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE)).
