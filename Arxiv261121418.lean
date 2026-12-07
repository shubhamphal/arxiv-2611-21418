module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Coanalytic Completeness and Non-Borelness of Asymptotically Irreducible Sets

This file resolves Question 2.9 of Pierre-Yves Bienvenu and Paolo Leonetti,
*Sumsets modulo ideals: Baire category and descriptive complexity* (arXiv:2611.21418),
which asks whether the family `Σ(Z)` of all subsets `A ⊆ ℕ` not equal modulo the
asymptotic-density-zero ideal `Z` to any nontrivial sumset `B + C` (`|B|, |C| ≥ 2`)
is a Borel subset of `{0, 1}^ℕ` endowed with the product topology.

We answer Question 2.9 in the negative and determine the exact projective complexity of
`Σ(Z)` and, more generally, of `Σ(Z_w)` for every nonincreasing positive real weight
sequence `w = (w_n)_{n ≥ 0}` with `∑_n w_n = ∞` (upgrading Theorem 2.10 and Remark 3.6
of arXiv:2611.21418 from `G_{δσ}`-hardness to `Π¹₁`-completeness):

* `weightedIrreducibles_wadge_wellFoundedTrees`: continuous Wadge reduction from the
  space of well-founded trees on `ℕ` to `Σ(Z_w)` in `{0, 1}^ℕ`.
* `weightedIrreducibles_coanalyticComplete`, `weightedIrreducibles_not_analytic`, and
  `weightedIrreducibles_not_borel`: `Σ(Z_w)` is true coanalytic (`Π¹₁`-complete), hence
  neither analytic nor Borel.
* `asymptoticIrreducibles_coanalyticComplete` and `arxiv_2611_21418`: `Σ(Z)` is
  `Π¹₁`-complete and not Borel; `logarithmicIrreducibles_coanalyticComplete` and
  `logarithmicIrreducibles_not_borel` give the corresponding result for the logarithmic
  density-zero ideal `I_log`.
* `weightedFiniteFactorIrreducibles_borel`, `uniformIrreducibles_isGdeltaSigma`,
  `uniformIrreducibles_nonempty`, and `borel_sandwich_asymptoticIrreducibles`: sharp
  two-sided Borel sandwich `∅ ⊂ Σ_unif(Z) ⊂ Σ(Z) ⊂ Σ_fin(Z) ⊂ {0, 1}^ℕ` separating the
  `G_{δσ}` uniform upper-density core and the `Π⁰₄` finite-factor relaxation from `Σ(Z)`,
  with both intermediate gaps non-Borel.

AMS 2020 Mathematics Subject Classification: 03E15, 11B05, 11B13, 54E52.
-/

@[expose] public section

namespace Arxiv261121418

open Filter Topology

/-! ## Section 1: Public definitions, basic equivalences, and weighted density zero -/

/-- A subset `S ⊆ ℕ` has at least two elements (`|S| ≥ 2`). -/
def HasAtLeastTwo (S : Set ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b

/-- The sumset `B + C = {b + c : b ∈ B, c ∈ C}` of two subsets `B, C ⊆ ℕ`. -/
def Sumset (B C : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ b ∈ B, ∃ c ∈ C, b + c = n}

/-- The ideal `Z` of subsets `A ⊆ ℕ` of asymptotic density zero, defined by
`|A ∩ [0, n]| / n → 0` as `n → ∞`. -/
def AsymptoticDensityZero : Set (Set ℕ) :=
  {A : Set ℕ |
    Tendsto (fun n : ℕ => ((A ∩ Set.Iic n).ncard : ℝ) / (n : ℝ)) atTop (nhds 0)}

/-- A weight sequence `w : ℕ → ℝ` is admissible if it is strictly positive, nonincreasing,
and has divergent series `∑_n w_n = ∞`. -/
def IsWeightSequence (w : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < w n) ∧ Antitone w ∧ ¬ Summable w

/-- The Erdos-Ulam weighted density-zero ideal `Z_w` associated to `w : ℕ → ℝ`, consisting
of all `A ⊆ ℕ` with `(∑_{k ∈ A ∩ [0, n]} w_k) / (∑_{k = 0}^n w_k) → 0` as `n → ∞`. -/
def WeightedDensityZero (w : ℕ → ℝ) : Set (Set ℕ) :=
  {A : Set ℕ |
    Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Finset.range (n + 1), Set.indicator A w k) /
          (∑ k ∈ Finset.range (n + 1), w k))
      atTop (nhds 0)}

/-- The logarithmic density-zero ideal `I_log = Z_w` for `w_n = 1 / (n + 1)`. -/
def LogarithmicDensityZero : Set (Set ℕ) :=
  WeightedDensityZero (fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- The family `Σ(I)` of `I`-irreducible subsets of `ℕ`: sets `A ⊆ ℕ` such that
`symmDiff A (B + C) ∉ I` for all `B, C ⊆ ℕ` with `|B|, |C| ≥ 2`. -/
def SumsetIrreducibles (I : Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ |
    ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C →
      symmDiff A (Sumset B C) ∉ I}

/-- The finite-factor relaxation `Σ_fin(I)`: sets `A ⊆ ℕ` such that
`symmDiff A (B + C) ∉ I` for all `B, C ⊆ ℕ` with `|B|, |C| ≥ 2` and `min(|B|, |C|) < ∞`. -/
def FiniteFactorIrreducibles (I : Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ |
    ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C → (B.Finite ∨ C.Finite) →
      symmDiff A (Sumset B C) ∉ I}

/-- The uniform upper-density irreducibility core `Σ_unif(Z)`: sets `A ⊆ ℕ` bounded away
from every nontrivial sumset `B + C` (`|B|, |C| ≥ 2`) in upper asymptotic density, i.e.,
`inf_{|B|, |C| ≥ 2} limsup_{n → ∞} |symmDiff A (B + C) ∩ [0, n]| / (n + 1) > 0`. -/
def UniformSumsetIrreducibles : Set (Set ℕ) :=
  {A : Set ℕ |
    ∃ ε : ℝ, 0 < ε ∧
      ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C →
        ∀ N₀ : ℕ, ∃ n ≥ N₀,
          ε * ((n : ℝ) + 1) ≤ ((symmDiff A (Sumset B C) ∩ Set.Iic n).ncard : ℝ)}

/-- Realization of a family `F ⊆ P(ℕ)` inside Cantor space `{0, 1}^ℕ = (ℕ → Bool)` via
`x ↦ {n : ℕ | x n = true}`. -/
def CantorFamily (F : Set (Set ℕ)) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | {n : ℕ | x n = true} ∈ F}

/-- A subset `T` of finite sequences `List ℕ` is a tree on `ℕ` if it contains `[]` and is
closed under removing the last entry. -/
def IsNatTree (T : Set (List ℕ)) : Prop :=
  [] ∈ T ∧ ∀ u : List ℕ, ∀ a : ℕ, u ++ [a] ∈ T → u ∈ T

/-- A subset `T ⊆ List ℕ` has an infinite branch if there exists `α : ℕ → ℕ` all of whose
positive-length initial segments `(α(0), ..., α(m - 1))` belong to `T`. -/
def HasInfiniteBranch (T : Set (List ℕ)) : Prop :=
  ∃ α : ℕ → ℕ, ∀ m : ℕ, 1 ≤ m → (List.range m).map α ∈ T

/-- The Polish space `Tr(ℕ)` of trees on `ℕ`, realized as a closed subspace of
`List ℕ → Bool` with the product topology. -/
def NatTreeSpace : Type :=
  {T : List ℕ → Bool // IsNatTree {u : List ℕ | T u = true}}

instance : TopologicalSpace NatTreeSpace :=
  instTopologicalSpaceSubtype

instance : MeasurableSpace NatTreeSpace :=
  borel NatTreeSpace

/-- The canonical coanalytic set `WF ⊆ Tr(ℕ)` of well-founded trees on `ℕ`. -/
def WellFoundedTrees : Set NatTreeSpace :=
  {T : NatTreeSpace | ¬ HasInfiniteBranch {u : List ℕ | T.1 u = true}}

/-- A subset `S` of a topological space `X` is analytic (`Σ¹₁`) in the Souslin-projection
form (equivalent to the standard definition on every Polish space; Kechris, Proposition 14.4)
if `S` is the projection along Baire space `ℕ → ℕ` of a closed subset of `X × (ℕ → ℕ)`. -/
def IsAnalyticSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ S = {x : X | ∃ y : ℕ → ℕ, (x, y) ∈ F}

/-- A subset `S` of a topological space `X` is coanalytic (`Π¹₁`) if its complement `Sᶜ`
is analytic. -/
def IsCoanalyticSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsAnalyticSet Sᶜ

/-- A subset `S` of a topological space `X` is `Π¹₁`-complete (for zero-dimensional Polish
spaces) if `S` is coanalytic and every coanalytic subset of Baire space `ℕ → ℕ` admits a
continuous Wadge reduction to `S`. -/
def IsCoanalyticComplete {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsCoanalyticSet S ∧
    ∀ P : Set (ℕ → ℕ), IsCoanalyticSet P →
      ∃ f : (ℕ → ℕ) → X, Continuous f ∧ f ⁻¹' S = P

/-- The Borel `σ`-algebra of the product topology on Cantor space `ℕ → Bool` coincides with
the product `σ`-algebra generated by coordinate projections. -/
theorem borel_cantor_eq_pi :
    borel (ℕ → Bool) = (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  BorelSpace.measurable_eq.symm

private lemma ncard_inter_Iic_eq_card_filter (A : Set ℕ) (n : ℕ) [DecidablePred (· ∈ A)] :
    (A ∩ Set.Iic n).ncard = ((Finset.range (n + 1)).filter (· ∈ A)).card := by
  have h : A ∩ Set.Iic n = ↑((Finset.range (n + 1)).filter (· ∈ A)) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_Iic, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_range]
    exact ⟨fun ⟨hk, hle⟩ => ⟨Nat.lt_succ_of_le hle, hk⟩,
      fun ⟨hlt, hk⟩ => ⟨hk, Nat.lt_succ_iff.mp hlt⟩⟩
  rw [h, Set.ncard_coe_finset]

private lemma ncard_inter_Iic_le (A : Set ℕ) (n : ℕ) :
    (A ∩ Set.Iic n).ncard ≤ n + 1 := by
  classical
  rw [ncard_inter_Iic_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

private lemma tendsto_succ_div_nat :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (n : ℝ)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Membership in `Z` is equivalently defined by `|A ∩ [0, n]| / (n + 1) → 0`. -/
theorem mem_asymptoticDensityZero_iff_div_succ (A : Set ℕ) :
    A ∈ AsymptoticDensityZero ↔
      Tendsto (fun n : ℕ => ((A ∩ Set.Iic n).ncard : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by
  constructor
  · intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun n => by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos (by linarith)
  · intro h
    have hm := h.mul tendsto_succ_div_nat
    rw [zero_mul] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

/-- The constant sequence `w_n = 1` is an admissible weight sequence. -/
theorem isWeightSequence_one : IsWeightSequence (fun _ : ℕ => (1 : ℝ)) := by
  refine ⟨fun _ => one_pos, fun _ _ _ => le_rfl, fun hs => ?_⟩
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_atTop_zero)

/-- The harmonic sequence `w_n = 1 / (n + 1)` is an admissible weight sequence. -/
theorem isWeightSequence_harmonic :
    IsWeightSequence (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
  refine ⟨fun n => by positivity, fun a b hab => ?_, ?_⟩
  · have ha : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hb : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
    exact one_div_le_one_div_of_le ha hb
  · intro hs
    have hblock : ∀ m : ℕ,
        (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico (2 ^ m - 1 : ℕ) (2 ^ (m + 1) - 1 : ℕ),
          (1 : ℝ) / ((k : ℝ) + 1) := by
      intro m
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have hcard : (Finset.Ico (2 ^ m - 1 : ℕ) (2 ^ (m + 1) - 1 : ℕ)).card = 2 ^ m := by
        rw [Nat.card_Ico]; have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      have hlow : ∀ k ∈ Finset.Ico (2 ^ m - 1 : ℕ) (2 ^ (m + 1) - 1 : ℕ),
          (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
        intro k hk
        have hlt : k + 1 ≤ 2 ^ (m + 1) := by
          have := (Finset.mem_Ico.mp hk).2
          have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by omega)
          omega
        have hkpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
        have hkle : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hlt
        exact one_div_le_one_div_of_le (by positivity) hkle
      have hconst : ∑ _k ∈ Finset.Ico (2 ^ m - 1 : ℕ) (2 ^ (m + 1) - 1 : ℕ),
          (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) = (1 : ℝ) / 2 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        field_simp
      linarith [Finset.sum_le_sum hlow]
    have hbig : ∀ M : ℕ, ((M : ℝ) / 2) ≤
        ∑ k ∈ Finset.range (2 ^ M - 1), (1 : ℝ) / ((k : ℝ) + 1) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        have hle : 2 ^ M - 1 ≤ 2 ^ (M + 1) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ M)) 1
        rw [← Finset.sum_range_add_sum_Ico _ hle]
        push_cast
        linarith [hblock M]
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1)) + 2)
    have hle_tsum : ∑ k ∈ Finset.range (2 ^ M - 1), (1 : ℝ) / ((k : ℝ) + 1) ≤
        ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) :=
      hs.sum_le_tsum _ fun n _ => by positivity
    linarith [hbig M]

/-- For the constant weight `w_n = 1`, the Erdos-Ulam ideal `Z_w` equals `Z`. -/
theorem weightedDensityZero_one_eq :
    WeightedDensityZero (fun _ : ℕ => (1 : ℝ)) = AsymptoticDensityZero := by
  classical
  ext A
  rw [mem_asymptoticDensityZero_iff_div_succ]
  change Tendsto _ atTop (nhds 0) ↔ Tendsto _ atTop (nhds 0)
  have heq : (fun n : ℕ =>
      (∑ k ∈ Finset.range (n + 1), Set.indicator A (fun _ : ℕ => (1 : ℝ)) k) /
        (∑ k ∈ Finset.range (n + 1), (1 : ℝ))) =
      (fun n : ℕ => ((A ∩ Set.Iic n).ncard : ℝ) / ((n : ℝ) + 1)) := by
    ext n
    rw [ncard_inter_Iic_eq_card_filter]
    have hs : ∑ k ∈ Finset.range (n + 1), Set.indicator A (fun _ : ℕ => (1 : ℝ)) k =
        (((Finset.range (n + 1)).filter (· ∈ A)).card : ℝ) := by
      simp [Set.indicator_apply]
    have hd : ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) = (n : ℝ) + 1 := by
      simp [Nat.cast_add, Nat.cast_one]
    rw [hs, hd]
  rw [heq]

private def partialWeight (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), w k

private noncomputable def setWeight (w : ℕ → ℝ) (A : Set ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), Set.indicator A w k

private lemma mem_weightedDensityZero_iff (w : ℕ → ℝ) (A : Set ℕ) :
    A ∈ WeightedDensityZero w ↔
      Tendsto (fun n : ℕ => setWeight w A n / partialWeight w n) atTop (nhds 0) :=
  Iff.rfl

private lemma partialWeight_pos {w : ℕ → ℝ} (hw : IsWeightSequence w) (n : ℕ) :
    0 < partialWeight w n :=
  Finset.sum_pos (fun k _ => hw.1 k) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

private lemma partialWeight_mono {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    Monotone (partialWeight w) := fun _ _ hab =>
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hab 1))
    (fun k _ _ => le_of_lt (hw.1 k))

private lemma partialWeight_tendsto_atTop {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    Tendsto (partialWeight w) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, w k) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => le_of_lt (hw.1 k)) |>.mp hw.2.2
  exact h1.comp (tendsto_add_atTop_nat 1)

private lemma setWeight_nonneg {w : ℕ → ℝ} (hw : IsWeightSequence w) (A : Set ℕ) (n : ℕ) :
    0 ≤ setWeight w A n :=
  Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k

private lemma setWeight_mono_set {w : ℕ → ℝ} (hw : IsWeightSequence w) {A B : Set ℕ}
    (hAB : A ⊆ B) (n : ℕ) : setWeight w A n ≤ setWeight w B n :=
  Finset.sum_le_sum fun k _ =>
    Set.indicator_le_indicator_of_subset hAB (fun j => le_of_lt (hw.1 j)) k

private lemma setWeight_union_le {w : ℕ → ℝ} (hw : IsWeightSequence w) (A B : Set ℕ) (n : ℕ) :
    setWeight w (A ∪ B) n ≤ setWeight w A n + setWeight w B n := by
  unfold setWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;>
    simp [hA, hB, le_of_lt (hw.1 k)]

private lemma weightedDensityZero_mono {w : ℕ → ℝ} (hw : IsWeightSequence w) {A B : Set ℕ}
    (hAB : A ⊆ B) (hB : B ∈ WeightedDensityZero w) : A ∈ WeightedDensityZero w :=
  squeeze_zero
    (fun n => div_nonneg (setWeight_nonneg hw A n) (le_of_lt (partialWeight_pos hw n)))
    (fun n => div_le_div_of_nonneg_right (setWeight_mono_set hw hAB n)
      (le_of_lt (partialWeight_pos hw n)))
    hB

private lemma weightedDensityZero_union {w : ℕ → ℝ} (hw : IsWeightSequence w) {A B : Set ℕ}
    (hA : A ∈ WeightedDensityZero w) (hB : B ∈ WeightedDensityZero w) :
    A ∪ B ∈ WeightedDensityZero w := by
  rw [mem_weightedDensityZero_iff] at hA hB ⊢
  have hsum : Tendsto (fun n => setWeight w A n / partialWeight w n +
      setWeight w B n / partialWeight w n) atTop (nhds 0) := by
    simpa using hA.add hB
  refine squeeze_zero
    (fun n => div_nonneg (setWeight_nonneg hw (A ∪ B) n) (le_of_lt (partialWeight_pos hw n)))
    (fun n => ?_) hsum
  rw [← add_div]
  exact div_le_div_of_nonneg_right (setWeight_union_le hw A B n)
    (le_of_lt (partialWeight_pos hw n))

private lemma setWeight_eq_sum_filter (w : ℕ → ℝ) (A : Set ℕ) (n : ℕ)
    [DecidablePred (· ∈ A)] :
    setWeight w A n = ∑ k ∈ (Finset.range (n + 1)).filter (· ∈ A), w k := by
  unfold setWeight
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun k _ => by simp [Set.indicator_apply]

private lemma weightedDensityZero_of_finite {w : ℕ → ℝ} (hw : IsWeightSequence w) {A : Set ℕ}
    (hA : A.Finite) : A ∈ WeightedDensityZero w := by
  classical
  have hbound : ∀ n : ℕ, setWeight w A n ≤ (hA.toFinset.card : ℝ) * w 0 := by
    intro n
    calc setWeight w A n
        = ∑ k ∈ (Finset.range (n + 1)).filter (· ∈ A), w k :=
          setWeight_eq_sum_filter w A n
      _ ≤ ∑ _k ∈ (Finset.range (n + 1)).filter (· ∈ A), w 0 :=
          Finset.sum_le_sum fun k _ => hw.2.1 (Nat.zero_le k)
      _ = (((Finset.range (n + 1)).filter (· ∈ A)).card : ℝ) * w 0 := by simp
      _ ≤ (hA.toFinset.card : ℝ) * w 0 := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (hw.1 0))
          exact_mod_cast Finset.card_le_card fun k hk =>
            hA.mem_toFinset.mpr (Finset.mem_filter.mp hk).2
  have h0 : Tendsto (fun n => ((hA.toFinset.card : ℝ) * w 0) / partialWeight w n)
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (partialWeight_tendsto_atTop hw)
  exact squeeze_zero
    (fun n => div_nonneg (setWeight_nonneg hw A n) (le_of_lt (partialWeight_pos hw n)))
    (fun n => div_le_div_of_nonneg_right (hbound n) (le_of_lt (partialWeight_pos hw n)))
    h0

private lemma weightedDensityZero_empty {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    (∅ : Set ℕ) ∈ WeightedDensityZero w :=
  weightedDensityZero_of_finite hw Set.finite_empty

/-- Summation-by-parts lower bound: if `|D ∩ [0, n]| ≥ ε * (n + 1)` for every `n ∈ [a, b]`
with `a ≤ b`, then `setWeight w D b ≥ ε * (partialWeight w b - partialWeight w a)`
(cf. Lemma 3.4 of Bienvenu and Leonetti, arXiv:2611.21418). -/
private lemma setWeight_ge_of_density_lower {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (D : Set ℕ) {a b : ℕ} (hab : a ≤ b) {ε : ℝ} (hε : 0 ≤ ε)
    (hdens : ∀ n : ℕ, a ≤ n → n ≤ b → ε * ((n : ℝ) + 1) ≤ ((D ∩ Set.Iic n).ncard : ℝ)) :
    ε * (partialWeight w b - partialWeight w a) ≤ setWeight w D b := by
  classical
  let c : ℕ → ℝ := fun n => ((D ∩ Set.Iic n).ncard : ℝ)
  have hc_step : ∀ k : ℕ, Set.indicator D w (k + 1) = (c (k + 1) - c k) * w (k + 1) := by
    intro k
    have hcard : (D ∩ Set.Iic (k + 1)).ncard =
        (D ∩ Set.Iic k).ncard + if k + 1 ∈ D then 1 else 0 := by
      rw [ncard_inter_Iic_eq_card_filter, ncard_inter_Iic_eq_card_filter,
        Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_range])]
      · rfl
    by_cases hk : k + 1 ∈ D <;> simp [c, hcard, hk]
  have hc0 : Set.indicator D w 0 = c 0 * w 0 := by
    by_cases h0 : 0 ∈ D
    · have : D ∩ Set.Iic 0 = {0} := by
        ext k; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_singleton_iff, Nat.le_zero]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ h0, h⟩⟩
      simp [c, this, h0]
    · have : D ∩ Set.Iic 0 = ∅ := by
        ext k; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false,
          Nat.le_zero, iff_false]
        rintro ⟨hk, rfl⟩; exact h0 hk
      simp [c, this, h0]
  have habel : ∀ m : ℕ,
      setWeight w D m = c m * w m + ∑ t ∈ Finset.range m, c t * (w t - w (t + 1)) := by
    intro m
    induction m with
    | zero => simp [setWeight, hc0]
    | succ m ih =>
      rw [setWeight, Finset.sum_range_succ, ← setWeight, ih, Finset.sum_range_succ, hc_step]
      ring
  have habel_one : ∀ m : ℕ,
      partialWeight w m =
        ((m : ℝ) + 1) * w m + ∑ t ∈ Finset.range m, ((t : ℝ) + 1) * (w t - w (t + 1)) := by
    intro m
    induction m with
    | zero => simp [partialWeight]
    | succ m ih =>
      rw [partialWeight, Finset.sum_range_succ, ← partialWeight, ih, Finset.sum_range_succ]
      push_cast
      ring
  rw [habel b]
  have hsplit : ∑ t ∈ Finset.Ico a b, c t * (w t - w (t + 1)) ≤
      ∑ t ∈ Finset.range b, c t * (w t - w (t + 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => ?_)
    · exact Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hw.2.1 (Nat.le_succ t)))
  have hlow_sum : ∑ t ∈ Finset.Ico a b, ε * (((t : ℝ) + 1) * (w t - w (t + 1))) ≤
      ∑ t ∈ Finset.Ico a b, c t * (w t - w (t + 1)) := by
    refine Finset.sum_le_sum fun t ht => ?_
    rcases Finset.mem_Ico.mp ht with ⟨hat, htb⟩
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdens t hat (le_of_lt htb))
      (sub_nonneg.mpr (hw.2.1 (Nat.le_succ t)))
  have hlow_top : ε * (((b : ℝ) + 1) * w b) ≤ c b * w b := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdens b hab le_rfl) (le_of_lt (hw.1 b))
  have htel : ((b : ℝ) + 1) * w b +
      ∑ t ∈ Finset.Ico a b, ((t : ℝ) + 1) * (w t - w (t + 1)) =
      partialWeight w b - partialWeight w a + ((a : ℝ) + 1) * w a := by
    have hdiff := Finset.sum_range_add_sum_Ico
      (fun t : ℕ => ((t : ℝ) + 1) * (w t - w (t + 1))) hab
    linarith [habel_one b, habel_one a, hdiff]
  have hwa : 0 ≤ ε * (((a : ℝ) + 1) * w a) :=
    mul_nonneg hε (mul_nonneg (by positivity) (le_of_lt (hw.1 a)))
  rw [← Finset.mul_sum] at hlow_sum
  calc ε * (partialWeight w b - partialWeight w a)
      ≤ ε * (partialWeight w b - partialWeight w a + ((a : ℝ) + 1) * w a) := by linarith
    _ = ε * (((b : ℝ) + 1) * w b) +
          ε * ∑ t ∈ Finset.Ico a b, ((t : ℝ) + 1) * (w t - w (t + 1)) := by
        rw [← htel, mul_add]
    _ ≤ c b * w b + ∑ t ∈ Finset.range b, c t * (w t - w (t + 1)) := by linarith

/-- On any epoch `[a, b]` with `partialWeight w b ≥ 2 * partialWeight w a`, if `D ∈ Z_w`
satisfies `setWeight w D b < (ε / 2) * partialWeight w b`, then some `n ∈ [a, b]` has
`|D ∩ [0, n]| < ε * (n + 1)`. -/
private lemma exists_low_density_in_epoch {w : ℕ → ℝ} (hw : IsWeightSequence w)
    {D : Set ℕ} {a b : ℕ} (hab : a ≤ b) (hW : 2 * partialWeight w a ≤ partialWeight w b)
    {ε : ℝ} (hε : 0 < ε) (hD : setWeight w D b < (ε / 2) * partialWeight w b) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ b ∧ ((D ∩ Set.Iic n).ncard : ℝ) < ε * ((n : ℝ) + 1) := by
  by_contra hall
  push Not at hall
  have h1 := setWeight_ge_of_density_lower hw D hab (le_of_lt hε) hall
  have h3 : (ε / 2) * partialWeight w b ≤ ε * (partialWeight w b - partialWeight w a) := by
    nlinarith
  linarith

/-- General disjoint-anchor criterion for membership in `Z_w`: if `X = ⋃ i, S i` where each
nonempty slice `S i` lies in `[M i, ∞)` with `M i ≥ 2`, the anchor intervals `[M i / 2, M i)`
are pairwise disjoint, `|S i| ≤ θ i * (M i / 2)`, and `θ i → 0`, then `X ∈ Z_w`. -/
private lemma weightedDensityZero_of_anchored_slices {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (S : ℕ → Finset ℕ) (M : ℕ → ℕ) (θ : ℕ → ℝ)
    (hM_pos : ∀ i, 2 ≤ M i)
    (hS_low : ∀ i k, k ∈ S i → M i ≤ k)
    (hdisj : Pairwise fun i j => Disjoint (Finset.Ico (M i / 2) (M i))
      (Finset.Ico (M j / 2) (M j)))
    (hθ_nn : ∀ i, 0 ≤ θ i)
    (hcard : ∀ i, ((S i).card : ℝ) ≤ θ i * ((M i / 2 : ℕ) : ℝ))
    (hθ_lim : Tendsto θ atTop (nhds 0)) :
    (⋃ i : ℕ, (S i : Set ℕ)) ∈ WeightedDensityZero w := by
  classical
  rw [mem_weightedDensityZero_iff, Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  rw [Metric.tendsto_atTop] at hθ_lim
  obtain ⟨i₀, hi₀⟩ := hθ_lim (ε / 2) hε2
  have hθ_small : ∀ i ≥ i₀, θ i ≤ ε / 2 := fun i hi => by
    have := hi₀ i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hθ_nn i)] at this
    exact le_of_lt this
  let F : Set ℕ := ⋃ i ∈ Finset.range i₀, (S i : Set ℕ)
  have hF_fin : F.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet _) fun i _ => Finset.finite_toSet (S i)
  have hF_mem : F ∈ WeightedDensityZero w := weightedDensityZero_of_finite hw hF_fin
  rw [mem_weightedDensityZero_iff, Metric.tendsto_atTop] at hF_mem
  obtain ⟨N₀, hN₀⟩ := hF_mem (ε / 2) hε2
  refine ⟨N₀, fun n hn => ?_⟩
  let X : Set ℕ := ⋃ i : ℕ, (S i : Set ℕ)
  have hnn : 0 ≤ setWeight w X n / partialWeight w n :=
    div_nonneg (setWeight_nonneg hw X n) (le_of_lt (partialWeight_pos hw n))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  let T : Set ℕ := ⋃ i, ⋃ (_ : i₀ ≤ i), (S i : Set ℕ)
  have hXsub : X ⊆ F ∪ T := by
    intro k hk
    rcases Set.mem_iUnion.mp hk with ⟨i, hi⟩
    by_cases hlt : i < i₀
    · exact Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hlt) hi)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hi⟩⟩)
  have hF_lt : setWeight w F n / partialWeight w n < ε / 2 := by
    have := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (div_nonneg (setWeight_nonneg hw F n) (le_of_lt (partialWeight_pos hw n)))] at this
    exact this
  have hM_inj : Function.Injective M := by
    intro i j hij
    by_contra hne
    have hd := hdisj hne
    have hmem : M i / 2 ∈ Finset.Ico (M i / 2) (M i) := by
      rw [Finset.mem_Ico]; have := hM_pos i; omega
    exact Finset.disjoint_left.mp hd hmem (hij ▸ hmem)
  let hasIdx (m : ℕ) : Prop := ∃ i ≥ i₀, M i = m
  let hits : Finset ℕ := (Finset.range (n + 1)).filter hasIdx
  have hhits : ∀ m ∈ hits, hasIdx m := fun m hm => (Finset.mem_filter.mp hm).2
  let active : Finset ℕ := hits.attach.image fun m => Classical.choose (hhits m.1 m.2)
  have hact_mem : ∀ i ≥ i₀, M i ≤ n → i ∈ active := by
    intro i hi hMn
    have hm : M i ∈ hits :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨i, hi, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨⟨M i, hm⟩, Finset.mem_attach _ _, ?_⟩
    exact hM_inj (Classical.choose_spec (hhits (M i) hm)).2
  have hact_ge : ∀ i ∈ active, i₀ ≤ i ∧ M i ≤ n := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨⟨m, hm⟩, _, rfl⟩
    have hmr := (Finset.mem_filter.mp hm).1
    rcases Classical.choose_spec (hhits m hm) with ⟨hge, hMeq⟩
    exact ⟨hge, by rw [hMeq]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hmr)⟩
  have hT_le : setWeight w T n ≤ (ε / 2) * partialWeight w n := by
    have h1 : setWeight w T n ≤ ∑ i ∈ active, ∑ k ∈ S i, w k := by
      calc setWeight w T n
          = ∑ k ∈ (Finset.range (n + 1)).filter (· ∈ T), w k :=
            setWeight_eq_sum_filter w T n
        _ ≤ ∑ k ∈ active.biUnion S, w k := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
              (fun k _ _ => le_of_lt (hw.1 k))
            rcases Finset.mem_filter.mp hk with ⟨hkr, hkT⟩
            rcases Set.mem_iUnion.mp hkT with ⟨i, hiT⟩
            rcases Set.mem_iUnion.mp hiT with ⟨hige, hkS⟩
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
            exact Finset.mem_biUnion.mpr
              ⟨i, hact_mem i hige ((hS_low i k hkS).trans hkn), hkS⟩
        _ ≤ ∑ i ∈ active, ∑ k ∈ S i, w k := by
            clear hact_ge hact_mem
            induction active using Finset.induction_on with
            | empty => simp
            | insert a s has ih =>
              rw [Finset.biUnion_insert, Finset.sum_insert has]
              have hu : ∑ k ∈ S a ∪ s.biUnion S, w k ≤
                  ∑ k ∈ S a, w k + ∑ k ∈ s.biUnion S, w k := by
                have hnn : 0 ≤ ∑ k ∈ S a ∩ s.biUnion S, w k :=
                  Finset.sum_nonneg fun k _ => le_of_lt (hw.1 k)
                linarith [Finset.sum_union_inter (s₁ := S a) (s₂ := s.biUnion S) (f := w)]
              linarith
    have h2 : ∀ i ∈ active,
        ∑ k ∈ S i, w k ≤ (ε / 2) * ∑ k ∈ Finset.Ico (M i / 2) (M i), w k := by
      intro i hi
      rcases hact_ge i hi with ⟨hige, _⟩
      have hhalf : M i / 2 ≤ (Finset.Ico (M i / 2) (M i)).card := by
        rw [Nat.card_Ico]; omega
      calc ∑ k ∈ S i, w k
          ≤ ∑ _k ∈ S i, w (M i) :=
            Finset.sum_le_sum fun k hk => hw.2.1 (hS_low i k hk)
        _ = ((S i).card : ℝ) * w (M i) := by simp
        _ ≤ θ i * ((M i / 2 : ℕ) : ℝ) * w (M i) :=
            mul_le_mul_of_nonneg_right (hcard i) (le_of_lt (hw.1 (M i)))
        _ ≤ (ε / 2) * (((Finset.Ico (M i / 2) (M i)).card : ℝ) * w (M i)) := by
            have hh : ((M i / 2 : ℕ) : ℝ) ≤ ((Finset.Ico (M i / 2) (M i)).card : ℝ) := by
              exact_mod_cast hhalf
            have hmul1 : θ i * ((M i / 2 : ℕ) : ℝ) ≤
                (ε / 2) * ((Finset.Ico (M i / 2) (M i)).card : ℝ) :=
              mul_le_mul (hθ_small i hige) hh (Nat.cast_nonneg _) (le_of_lt hε2)
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hmul1 (le_of_lt (hw.1 (M i)))
        _ = (ε / 2) * ∑ _k ∈ Finset.Ico (M i / 2) (M i), w (M i) := by simp
        _ ≤ (ε / 2) * ∑ k ∈ Finset.Ico (M i / 2) (M i), w k := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hε2)
            exact Finset.sum_le_sum fun k hk => hw.2.1 (le_of_lt (Finset.mem_Ico.mp hk).2)
    have h3 : ∑ i ∈ active, ∑ k ∈ Finset.Ico (M i / 2) (M i), w k ≤ partialWeight w n := by
      rw [← Finset.sum_biUnion (fun i _ j _ hne => hdisj hne)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
        (fun k _ _ => le_of_lt (hw.1 k))
      rcases Finset.mem_biUnion.mp hk with ⟨i, hi, hki⟩
      have hMn := (hact_ge i hi).2
      have hlt := (Finset.mem_Ico.mp hki).2
      exact Finset.mem_range.mpr (by omega)
    calc setWeight w T n
        ≤ ∑ i ∈ active, ∑ k ∈ S i, w k := h1
      _ ≤ ∑ i ∈ active, (ε / 2) * ∑ k ∈ Finset.Ico (M i / 2) (M i), w k :=
          Finset.sum_le_sum h2
      _ = (ε / 2) * ∑ i ∈ active, ∑ k ∈ Finset.Ico (M i / 2) (M i), w k := by
          rw [← Finset.mul_sum]
      _ ≤ (ε / 2) * partialWeight w n :=
          mul_le_mul_of_nonneg_left h3 (le_of_lt hε2)
  have hT_div : setWeight w T n / partialWeight w n ≤ ε / 2 :=
    (div_le_iff₀ (partialWeight_pos hw n)).mpr hT_le
  have htot : setWeight w X n / partialWeight w n ≤
      setWeight w F n / partialWeight w n + setWeight w T n / partialWeight w n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      ((setWeight_mono_set hw hXsub n).trans (setWeight_union_le hw F T n))
      (le_of_lt (partialWeight_pos hw n))
  linarith

/-! ## Section 2: Self-contained descriptive set theory and Lusin's theorem -/

private lemma isOpen_eq_discrete {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [DiscreteTopology α] {f : X → α} (hf : Continuous f) (a : α) :
    IsOpen {x : X | f x = a} :=
  (isOpen_discrete ({a} : Set α)).preimage hf

private lemma isClopen_eq_discrete {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [DiscreteTopology α] {f : X → α} (hf : Continuous f) (a : α) :
    IsClopen {x : X | f x = a} :=
  ⟨(isClosed_discrete ({a} : Set α)).preimage hf, isOpen_eq_discrete hf a⟩

private lemma isAnalyticSet_of_isClosed {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsClosed S) : IsAnalyticSet S := by
  refine ⟨S ×ˢ Set.univ, hS.prod isClosed_univ, ?_⟩
  ext x
  exact ⟨fun hx => ⟨fun _ => 0, hx, trivial⟩, fun ⟨_, hx, _⟩ => hx⟩

private lemma isAnalyticSet_iUnion {X : Type*} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : ∀ k : ℕ, IsAnalyticSet (S k)) : IsAnalyticSet (⋃ k : ℕ, S k) := by
  choose F hF_closed hF_eq using hS
  let G : Set (X × (ℕ → ℕ)) :=
    {p | (p.1, fun n : ℕ => p.2 (n + 1)) ∈ F (p.2 0)}
  refine ⟨G, ?_, ?_⟩
  · rw [isClosed_iff_nhds]
    intro ⟨x, y⟩ hacc
    let htail : X × (ℕ → ℕ) → X × (ℕ → ℕ) := fun p => (p.1, fun n : ℕ => p.2 (n + 1))
    have htail_c : Continuous htail :=
      continuous_fst.prodMk
        (continuous_pi fun n => (continuous_apply (n + 1)).comp continuous_snd)
    have hslice : IsOpen {p : X × (ℕ → ℕ) | p.2 0 = y 0} :=
      isOpen_eq_discrete (f := fun p : X × (ℕ → ℕ) => p.2 0)
        ((continuous_apply 0).comp continuous_snd) (y 0)
    refine (isClosed_iff_nhds.mp (hF_closed (y 0))) (x, fun n => y (n + 1)) fun U hU => ?_
    have hV : htail ⁻¹' U ∩ {p | p.2 0 = y 0} ∈ nhds (x, y) :=
      Filter.inter_mem (htail_c.continuousAt.preimage_mem_nhds hU)
        (hslice.mem_nhds rfl)
    rcases hacc _ hV with ⟨⟨x', y'⟩, ⟨hU', hy0⟩, hG'⟩
    refine ⟨(x', fun n => y' (n + 1)), hU', ?_⟩
    change (x', fun n => y' (n + 1)) ∈ F (y 0)
    have hy0' : y' 0 = y 0 := hy0
    rw [← hy0']
    exact hG'
  · ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
      rw [hF_eq k] at hxk
      rcases hxk with ⟨z, hz⟩
      exact ⟨fun n => match n with | 0 => k | m + 1 => z m, hz⟩
    · rintro ⟨y, hy⟩
      refine Set.mem_iUnion.mpr ⟨y 0, ?_⟩
      rw [hF_eq (y 0)]
      exact ⟨fun n => y (n + 1), hy⟩

private lemma isAnalyticSet_iInter {X : Type*} [TopologicalSpace X] {S : ℕ → Set X}
    (hS : ∀ k : ℕ, IsAnalyticSet (S k)) : IsAnalyticSet (⋂ k : ℕ, S k) := by
  choose F hF_closed hF_eq using hS
  let proj : ℕ → X × (ℕ → ℕ) → X × (ℕ → ℕ) :=
    fun k p => (p.1, fun n : ℕ => p.2 (Nat.pair k n))
  have hproj : ∀ k, Continuous (proj k) := fun k =>
    continuous_fst.prodMk
      (continuous_pi fun n => (continuous_apply (Nat.pair k n)).comp continuous_snd)
  refine ⟨⋂ k : ℕ, proj k ⁻¹' F k,
    isClosed_iInter fun k => (hF_closed k).preimage (hproj k), ?_⟩
  ext x
  constructor
  · intro hall
    have hex : ∀ k, ∃ z : ℕ → ℕ, (x, z) ∈ F k := fun k => by
      have hk := Set.mem_iInter.mp hall k; rw [hF_eq k] at hk; exact hk
    choose z hz using hex
    refine ⟨fun m => z (Nat.unpair m).1 (Nat.unpair m).2, Set.mem_iInter.mpr fun k => ?_⟩
    change (x, fun n => z (Nat.unpair (Nat.pair k n)).1 (Nat.unpair (Nat.pair k n)).2) ∈ F k
    simpa [Nat.unpair_pair] using hz k
  · rintro ⟨y, hy⟩
    refine Set.mem_iInter.mpr fun k => ?_
    rw [hF_eq k]
    exact ⟨fun n => y (Nat.pair k n), Set.mem_iInter.mp hy k⟩

private lemma isAnalyticSet_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {S : Set Y} (hS : IsAnalyticSet S) :
    IsAnalyticSet (f ⁻¹' S) := by
  rcases hS with ⟨F, hFc, rfl⟩
  refine ⟨(Prod.map f id) ⁻¹' F, hFc.preimage (hf.prodMap continuous_id), ?_⟩
  ext x; simp

private lemma isCoanalyticSet_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {S : Set Y} (hS : IsCoanalyticSet S) :
    IsCoanalyticSet (f ⁻¹' S) :=
  isAnalyticSet_preimage hf hS

/-- Every Borel subset of Baire space `ℕ → ℕ` is both analytic and coanalytic. -/
private lemma isAnalyticSet_of_measurableSet_baire {S : Set (ℕ → ℕ)}
    (hS : MeasurableSet S) : IsAnalyticSet S ∧ IsAnalyticSet Sᶜ := by
  let gen : Set (Set (ℕ → ℕ)) :=
    {E : Set (ℕ → ℕ) | ∃ i a : ℕ, E = {x : ℕ → ℕ | x i = a}}
  have hpi : (inferInstance : MeasurableSpace (ℕ → ℕ)) =
      MeasurableSpace.generateFrom gen := by
    apply le_antisymm
    · refine iSup_le fun i => ?_
      rintro E ⟨A, -, rfl⟩
      have hA : (fun x : ℕ → ℕ => x i) ⁻¹' A = ⋃ a ∈ A, {x : ℕ → ℕ | x i = a} := by
        ext x; simp
      rw [hA]
      exact @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom gen) _ _
        (Set.to_countable A) fun a _ =>
          MeasurableSpace.measurableSet_generateFrom ⟨i, a, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro E ⟨i, a, rfl⟩
      exact measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hS' : @MeasurableSet (ℕ → ℕ) (MeasurableSpace.generateFrom gen) S := hpi ▸ hS
  refine MeasurableSpace.generateFrom_induction
    (p := fun E _ => IsAnalyticSet E ∧ IsAnalyticSet Eᶜ) gen ?_ ?_ ?_ ?_ S hS'
  · rintro E ⟨i, a, rfl⟩ -
    have hcl := isClopen_eq_discrete (f := fun x : ℕ → ℕ => x i) (continuous_apply i) a
    exact ⟨isAnalyticSet_of_isClosed hcl.1, isAnalyticSet_of_isClosed hcl.2.isClosed_compl⟩
  · exact ⟨isAnalyticSet_of_isClosed isClosed_empty,
      by simpa using isAnalyticSet_of_isClosed (isClosed_univ (X := ℕ → ℕ))⟩
  · intro E _ hE
    exact ⟨hE.2, by simpa using hE.1⟩
  · intro f _ hf
    refine ⟨isAnalyticSet_iUnion fun k => (hf k).1, ?_⟩
    rw [Set.compl_iUnion]
    exact isAnalyticSet_iInter fun k => (hf k).2

/-- Decode a natural number into a finite list of pairs `(a, b) ∈ ℕ × ℕ` giving a
countable clopen cylinder basis for `(ℕ → ℕ) × (ℕ → ℕ)`. -/
private def decodePairList : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 =>
    ((Nat.unpair (Nat.unpair n).1).1, (Nat.unpair (Nat.unpair n).1).2) ::
      decodePairList (Nat.unpair n).2
termination_by n => n
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

private def encodePairList : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a, b) :: xs => Nat.pair (Nat.pair a b) (encodePairList xs) + 1

private lemma decodePairList_encodePairList (xs : List (ℕ × ℕ)) :
    decodePairList (encodePairList xs) = xs := by
  induction xs with
  | nil => simp [encodePairList, decodePairList]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rw [encodePairList, decodePairList]
    simp [Nat.unpair_pair, ih]

private def basicCyl (e : ℕ) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  let xs := decodePairList e
  {p | ∀ i : Fin xs.length, p.1 i.1 = (xs.get i).1 ∧ p.2 i.1 = (xs.get i).2}

private lemma isClopen_basicCyl (e : ℕ) : IsClopen (basicCyl e) := by
  unfold basicCyl
  set xs := decodePairList e
  have h1 : ∀ i : Fin xs.length,
      IsClopen {p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 i.1 = (xs.get i).1 ∧ p.2 i.1 = (xs.get i).2} :=
    fun i =>
      (isClopen_eq_discrete (f := fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 i.1)
        ((continuous_apply i.1).comp continuous_fst) (xs.get i).1).inter
        (isClopen_eq_discrete (f := fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.2 i.1)
          ((continuous_apply i.1).comp continuous_snd) (xs.get i).2)
  have heq : {p : (ℕ → ℕ) × (ℕ → ℕ) |
      ∀ i : Fin xs.length, p.1 i.1 = (xs.get i).1 ∧ p.2 i.1 = (xs.get i).2} =
      ⋂ i : Fin xs.length, {p | p.1 i.1 = (xs.get i).1 ∧ p.2 i.1 = (xs.get i).2} := by
    ext p; simp
  rw [heq]
  exact ⟨isClosed_iInter fun i => (h1 i).1, isOpen_iInter_of_finite fun i => (h1 i).2⟩

private lemma exists_basicCyl_subset_of_isOpen {U : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hU : IsOpen U)
    {p : (ℕ → ℕ) × (ℕ → ℕ)} (hp : p ∈ U) :
    ∃ e : ℕ, p ∈ basicCyl e ∧ basicCyl e ⊆ U := by
  rcases isOpen_prod_iff.mp hU p.1 p.2 hp with ⟨V, W, hV, hW, hpV, hpW, hVW⟩
  rw [isOpen_pi_iff] at hV hW
  rcases hV p.1 hpV with ⟨I, u, hu, hIu⟩
  rcases hW p.2 hpW with ⟨J, v, hv, hJv⟩
  let m : ℕ := (I ∪ J).sup (· + 1)
  let xs : List (ℕ × ℕ) := (List.range m).map fun k => (p.1 k, p.2 k)
  have hget : ∀ (k : ℕ) (hk : k < (decodePairList (encodePairList xs)).length),
      (decodePairList (encodePairList xs)).get ⟨k, hk⟩ = (p.1 k, p.2 k) := by
    intro k hk
    have h1 : (decodePairList (encodePairList xs))[k] = xs[k]'(by
        rwa [decodePairList_encodePairList] at hk) := by
      congr 1; exact decodePairList_encodePairList xs
    rw [List.get_eq_getElem, h1]
    simp [xs]
  refine ⟨encodePairList xs, ?_, ?_⟩
  · intro i
    rw [hget i.1 i.2]
    exact ⟨rfl, rfl⟩
  · intro q hq
    have hagree : ∀ k < m, q.1 k = p.1 k ∧ q.2 k = p.2 k := by
      intro k hk
      have hk' : k < (decodePairList (encodePairList xs)).length := by
        simp [decodePairList_encodePairList, xs, hk]
      have hqk := hq ⟨k, hk'⟩
      rwa [hget k hk'] at hqk
    apply hVW
    refine ⟨hIu fun k hkI => ?_, hJv fun k hkJ => ?_⟩
    · have hkm : k < m :=
        Finset.le_sup (f := (· + 1)) (Finset.mem_union_left J hkI)
      change q.1 k ∈ u k
      rw [(hagree k hkm).1]; exact (hu k hkI).2
    · have hkm : k < m :=
        Finset.le_sup (f := (· + 1)) (Finset.mem_union_right I hkJ)
      change q.2 k ∈ v k
      rw [(hagree k hkm).2]; exact (hv k hkJ).2

/-- Lusin's universal-analytic diagonal theorem: there exists a coanalytic subset of Baire
space `ℕ → ℕ` that is not analytic (and hence not Borel). -/
private lemma exists_coanalytic_not_analytic_baire :
    ∃ P : Set (ℕ → ℕ), IsCoanalyticSet P ∧ ¬ IsAnalyticSet P := by
  let Funiv : Set ((ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ)) :=
    {t | ∀ n : ℕ, 0 < t.1 n → (t.2.1, t.2.2) ∉ basicCyl (t.1 n - 1)}
  have hFuniv : IsClosed Funiv := by
    have heq : Funiv = ⋂ n : ℕ,
        {t : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) |
          t.1 n = 0 ∨ (t.2.1, t.2.2) ∉ basicCyl (t.1 n - 1)} := by
      ext t
      exact ⟨fun h => Set.mem_iInter.mpr fun n =>
          if h0 : t.1 n = 0 then Or.inl h0 else Or.inr (h n (Nat.pos_of_ne_zero h0)),
        fun h n hn => (Set.mem_iInter.mp h n).resolve_left (Nat.ne_of_gt hn)⟩
    rw [heq]
    refine isClosed_iInter fun n => ?_
    rw [isClosed_iff_nhds]
    intro t hacc
    have hslice : IsOpen {s : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) | s.1 n = t.1 n} :=
      isOpen_eq_discrete (f := fun s : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) => s.1 n)
        ((continuous_apply n).comp continuous_fst) (t.1 n)
    by_cases h0 : t.1 n = 0
    · exact Or.inl h0
    · right
      intro hmem
      have hopen : IsOpen {s : (ℕ → ℕ) × (ℕ → ℕ) × (ℕ → ℕ) |
          s.1 n = t.1 n ∧ (s.2.1, s.2.2) ∈ basicCyl (t.1 n - 1)} :=
        hslice.inter ((isClopen_basicCyl (t.1 n - 1)).2.preimage continuous_snd)
      rcases hacc _ (hopen.mem_nhds ⟨rfl, hmem⟩) with ⟨s, ⟨hsn, hsc⟩, hsor⟩
      have hsn' : s.1 n = t.1 n := hsn
      rcases hsor with hs0 | hsnot
      · exact h0 (hsn' ▸ hs0)
      · exact hsnot (hsn' ▸ hsc)
  let Fdiag : Set ((ℕ → ℕ) × (ℕ → ℕ)) := {p | (p.1, p.1, p.2) ∈ Funiv}
  have hFdiag : IsClosed Fdiag :=
    hFuniv.preimage (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd))
  let D : Set (ℕ → ℕ) := {x | ∃ y : ℕ → ℕ, (x, y) ∈ Fdiag}
  refine ⟨Dᶜ, ?_, ?_⟩
  · change IsAnalyticSet Dᶜᶜ
    rw [compl_compl]
    exact ⟨Fdiag, hFdiag, rfl⟩
  · rintro ⟨F, hFc, hFeq⟩
    classical
    let z : ℕ → ℕ := fun e => if basicCyl e ⊆ Fᶜ then e + 1 else 0
    have hcode : ∀ x y : ℕ → ℕ, (z, x, y) ∈ Funiv ↔ (x, y) ∈ F := by
      intro x y
      constructor
      · intro hz
        by_contra hnot
        rcases exists_basicCyl_subset_of_isOpen hFc.isOpen_compl hnot with ⟨e, hmem, hsub⟩
        have hze : z e = e + 1 := if_pos hsub
        have hpos : 0 < z e := by rw [hze]; exact Nat.succ_pos e
        have h1 : (x, y) ∉ basicCyl (z e - 1) := hz e hpos
        rw [hze, Nat.add_sub_cancel] at h1
        exact h1 hmem
      · intro hF n hn
        change (x, y) ∉ basicCyl (z n - 1)
        have hpos : 0 < z n := hn
        by_cases hsub : basicCyl n ⊆ Fᶜ
        · have hzn : z n = n + 1 := if_pos hsub
          rw [hzn, Nat.add_sub_cancel]
          exact fun hmem => hsub hmem hF
        · have hzn : z n = 0 := if_neg hsub
          rw [hzn] at hpos; exact absurd hpos (lt_irrefl 0)
    have hiff : z ∈ D ↔ z ∈ Dᶜ := by
      calc z ∈ D ↔ ∃ y : ℕ → ℕ, (z, z, y) ∈ Funiv := Iff.rfl
        _ ↔ ∃ y : ℕ → ℕ, (z, y) ∈ F := exists_congr fun y => hcode z y
        _ ↔ z ∈ Dᶜ := by rw [hFeq]; rfl
    tauto

/-- Every coanalytic subset of Baire space `ℕ → ℕ` admits a continuous Wadge reduction to
`WellFoundedTrees ⊆ Tr(ℕ)`. -/
private lemma coanalytic_baire_reduces_to_wellFoundedTrees {P : Set (ℕ → ℕ)}
    (hP : IsCoanalyticSet P) :
    ∃ ψ : (ℕ → ℕ) → NatTreeSpace, Continuous ψ ∧ ψ ⁻¹' WellFoundedTrees = P := by
  classical
  rcases hP with ⟨F, hFc, hFeq⟩
  let nodePred (x : ℕ → ℕ) (u : List ℕ) : Prop :=
    u = [] ∨ ∃ p ∈ F, ∀ i : Fin u.length, p.1 i.1 = x i.1 ∧ p.2 i.1 = u.get i
  have htree : ∀ x, IsNatTree {u | nodePred x u} := by
    intro x
    refine ⟨Or.inl rfl, fun u a h => ?_⟩
    by_cases hu : u = []
    · exact Or.inl hu
    · right
      rcases h with hnil | ⟨p, hpF, hagree⟩
      · exact absurd hnil (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil a []))
      · refine ⟨p, hpF, fun i => ?_⟩
        have hlt : i.1 < (u ++ [a]).length := by
          rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt i.2
        have hi := hagree ⟨i.1, hlt⟩
        simpa [List.get_eq_getElem, List.getElem_append_left i.2] using hi
  let ψ : (ℕ → ℕ) → NatTreeSpace := fun x =>
    ⟨fun u => decide (nodePred x u), by
      have : {u : List ℕ | decide (nodePred x u) = true} = {u | nodePred x u} := by
        ext u; simp
      rw [this]; exact htree x⟩
  refine ⟨ψ, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun u => ?_) _
    rw [continuous_iff_continuousAt]
    intro x
    have hopen : IsOpen {x' : ℕ → ℕ | ∀ i : Fin u.length, x' i.1 = x i.1} := by
      have : {x' : ℕ → ℕ | ∀ i : Fin u.length, x' i.1 = x i.1} =
          ⋂ i : Fin u.length, {x' : ℕ → ℕ | x' i.1 = x i.1} := by ext x'; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_eq_discrete (f := fun x' : ℕ → ℕ => x' i.1) (continuous_apply i.1) (x i.1)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hopen.mem_nhds (fun _ => rfl)] with x' hx'
    have heq : nodePred x' u ↔ nodePred x u := by
      simp only [nodePred]
      exact or_congr Iff.rfl (exists_congr fun p => and_congr_right fun _ =>
        forall_congr' fun i => by rw [hx' i])
    exact decide_eq_decide.mpr heq
  · ext x
    have hset : {u : List ℕ | (ψ x).1 u = true} = {u | nodePred x u} := by
      ext u; simp [ψ]
    change ¬ HasInfiniteBranch {u : List ℕ | (ψ x).1 u = true} ↔ x ∈ P
    rw [hset]
    have hbr : HasInfiniteBranch {u | nodePred x u} ↔ x ∈ Pᶜ := by
      rw [hFeq]
      change HasInfiniteBranch {u | nodePred x u} ↔ ∃ y : ℕ → ℕ, (x, y) ∈ F
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨y, ?_⟩
        refine (isClosed_iff_nhds.mp hFc) (x, y) fun U hU => ?_
        rcases exists_basicCyl_subset_of_isOpen isOpen_interior
          (mem_interior_iff_mem_nhds.mpr hU) with ⟨e, hxy, hsub⟩
        let xs := decodePairList e
        let m := xs.length + 1
        rcases hy m (Nat.succ_pos _) with hnil | ⟨p, hpF, hagree⟩
        · have hlen : ((List.range m).map y).length = m := by simp
          rw [hnil] at hlen; simp [m] at hlen
        · refine ⟨p, interior_subset (hsub ?_), hpF⟩
          intro i
          have hlt : i.1 < ((List.range m).map y).length := by
            rw [List.length_map, List.length_range]; exact Nat.lt_succ_of_lt i.2
          have hp_i := hagree ⟨i.1, hlt⟩
          have hxy_i : x i.1 = ((decodePairList e).get i).1 ∧
              y i.1 = ((decodePairList e).get i).2 := hxy i
          simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at hp_i
          exact ⟨hp_i.1.trans hxy_i.1, hp_i.2.trans hxy_i.2⟩
      · rintro ⟨y, hxy⟩
        refine ⟨y, fun m _ => Or.inr ⟨(x, y), hxy, fun i => ?_⟩⟩
        simp [List.get_eq_getElem]
    rw [hbr, Set.mem_compl_iff, Classical.not_not]

/-- The set `WF` of well-founded trees on `ℕ` is not a Borel subset of `Tr(ℕ)` (Lusin). -/
theorem wellFoundedTrees_not_borel :
    ¬ @MeasurableSet NatTreeSpace (borel NatTreeSpace) WellFoundedTrees := by
  intro hmeas
  rcases exists_coanalytic_not_analytic_baire with ⟨P, hP_co, hP_not⟩
  rcases coanalytic_baire_reduces_to_wellFoundedTrees hP_co with ⟨ψ, hψ_cont, hψ_pre⟩
  have hψ_meas : @Measurable (ℕ → ℕ) NatTreeSpace (borel (ℕ → ℕ)) (borel NatTreeSpace) ψ :=
    hψ_cont.borel_measurable
  have hP_bor : @MeasurableSet (ℕ → ℕ) (borel (ℕ → ℕ)) P := hψ_pre ▸ hψ_meas hmeas
  have hP_meas : MeasurableSet P := by rwa [BorelSpace.measurable_eq (α := ℕ → ℕ)]
  exact hP_not (isAnalyticSet_of_measurableSet_baire hP_meas).1

/-- Master transfer principle: any coanalytic subset `S ⊆ {0, 1}^ℕ` admitting a continuous
Wadge reduction from `WellFoundedTrees` is `Π¹₁`-complete, not analytic, and not Borel. -/
private lemma coanalyticComplete_of_wadge_wellFoundedTrees {S : Set (ℕ → Bool)}
    (hco : IsCoanalyticSet S)
    (hred : ∃ Φ : NatTreeSpace → (ℕ → Bool), Continuous Φ ∧ Φ ⁻¹' S = WellFoundedTrees) :
    IsCoanalyticComplete S ∧ ¬ IsAnalyticSet S ∧
      ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) S := by
  rcases hred with ⟨Φ, hΦ_cont, hΦ_pre⟩
  have hcomp : IsCoanalyticComplete S := by
    refine ⟨hco, fun P hP => ?_⟩
    rcases coanalytic_baire_reduces_to_wellFoundedTrees hP with ⟨ψ, hψ_cont, hψ_pre⟩
    refine ⟨Φ ∘ ψ, hΦ_cont.comp hψ_cont, ?_⟩
    rw [Set.preimage_comp, hΦ_pre, hψ_pre]
  have hnot_an : ¬ IsAnalyticSet S := by
    intro han
    rcases exists_coanalytic_not_analytic_baire with ⟨P, hP_co, hP_not⟩
    rcases hcomp.2 P hP_co with ⟨f, hf_cont, hf_pre⟩
    exact hP_not (hf_pre ▸ isAnalyticSet_preimage hf_cont han)
  have hnot_bor : ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) S := by
    intro hbor
    apply wellFoundedTrees_not_borel
    rw [← hΦ_pre]
    exact hΦ_cont.borel_measurable hbor
  exact ⟨hcomp, hnot_an, hnot_bor⟩

/-- Every coanalytic subset of Cantor space `{0, 1}^ℕ` admits a continuous Wadge reduction
to any `Π¹₁`-complete set `S`. -/
theorem cantor_wadge_of_isCoanalyticComplete {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCoanalyticComplete S) {Q : Set (ℕ → Bool)} (hQ : IsCoanalyticSet Q) :
    ∃ g : (ℕ → Bool) → X, Continuous g ∧ g ⁻¹' S = Q := by
  let toNat : Bool → ℕ := fun b => if b then 1 else 0
  let emb : (ℕ → Bool) → (ℕ → ℕ) := fun x n => toNat (x n)
  have hemb : Continuous emb :=
    continuous_pi fun n => (continuous_of_discreteTopology (f := toNat)).comp (continuous_apply n)
  let ofNat : ℕ → Bool := fun m => decide (m = 1)
  let ret : (ℕ → ℕ) → (ℕ → Bool) := fun y n => ofNat (y n)
  have hret : Continuous ret :=
    continuous_pi fun n => (continuous_of_discreteTopology (f := ofNat)).comp (continuous_apply n)
  have hleft : ∀ x, ret (emb x) = x := by
    intro x; ext n; cases h : x n <;> simp [ret, emb, toNat, ofNat, h]
  rcases hS.2 (ret ⁻¹' Q) (isCoanalyticSet_preimage hret hQ) with ⟨f, hf, hpre⟩
  refine ⟨f ∘ emb, hf.comp hemb, ?_⟩
  ext x
  have := Set.ext_iff.mp hpre (emb x)
  simpa [Set.mem_preimage, hleft x] using this

/-- For every admissible weight sequence `w`, the family `Σ(Z_w)` is a coanalytic subset of
Cantor space `{0, 1}^ℕ` (Proposition 2.3(ii) of Bienvenu and Leonetti, arXiv:2611.21418). -/
theorem weightedIrreducibles_isCoanalytic {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    IsCoanalyticSet (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) := by
  classical
  let isOne : ℕ → Bool := fun m => decide (m = 1)
  let inB (y : ℕ → ℕ) (k : ℕ) : Bool := isOne (y (3 * k + 4))
  let inC (y : ℕ → ℕ) (k : ℕ) : Bool := isOne (y (3 * k + 5))
  let inSum (y : ℕ → ℕ) (k : ℕ) : Bool :=
    decide (∃ b ∈ Finset.range (k + 1), inB y b = true ∧ inC y (k - b) = true)
  let inDiff (x : ℕ → Bool) (y : ℕ → ℕ) (k : ℕ) : Bool := xor (x k) (inSum y k)
  let valAt (k : ℕ) : Bool → ℝ := fun b => if b then w k else 0
  let diffW (x : ℕ → Bool) (y : ℕ → ℕ) (n : ℕ) : ℝ :=
    ∑ k ∈ Finset.range (n + 1), valAt k (inDiff x y k)
  let F : Set ((ℕ → Bool) × (ℕ → ℕ)) :=
    {q | q.2 0 ≠ q.2 1 ∧ inB q.2 (q.2 0) = true ∧ inB q.2 (q.2 1) = true ∧
      q.2 2 ≠ q.2 3 ∧ inC q.2 (q.2 2) = true ∧ inC q.2 (q.2 3) = true ∧
      ∀ p n : ℕ, q.2 (3 * p + 6) ≤ n →
        ((p : ℝ) + 1) * diffW q.1 q.2 n ≤ partialWeight w n}
  have hcont_B : ∀ k, Continuous (fun q : (ℕ → Bool) × (ℕ → ℕ) => inB q.2 k) := fun k =>
    (continuous_of_discreteTopology (f := isOne)).comp
      ((continuous_apply (3 * k + 4)).comp continuous_snd)
  have hcont_C : ∀ k, Continuous (fun q : (ℕ → Bool) × (ℕ → ℕ) => inC q.2 k) := fun k =>
    (continuous_of_discreteTopology (f := isOne)).comp
      ((continuous_apply (3 * k + 5)).comp continuous_snd)
  have hcont_diff : ∀ k, Continuous (fun q : (ℕ → Bool) × (ℕ → ℕ) => inDiff q.1 q.2 k) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro q
    have h1 : IsOpen {r : (ℕ → Bool) × (ℕ → ℕ) | r.1 k = q.1 k} :=
      isOpen_eq_discrete (f := fun r : (ℕ → Bool) × (ℕ → ℕ) => r.1 k)
        ((continuous_apply k).comp continuous_fst) (q.1 k)
    have h2 : IsOpen {r : (ℕ → Bool) × (ℕ → ℕ) |
        ∀ b : Fin (k + 1), inB r.2 b.1 = inB q.2 b.1 ∧ inC r.2 b.1 = inC q.2 b.1} := by
      have : {r : (ℕ → Bool) × (ℕ → ℕ) |
          ∀ b : Fin (k + 1), inB r.2 b.1 = inB q.2 b.1 ∧ inC r.2 b.1 = inC q.2 b.1} =
          ⋂ b : Fin (k + 1),
            ({r | inB r.2 b.1 = inB q.2 b.1} ∩ {r | inC r.2 b.1 = inC q.2 b.1}) := by
        ext r; simp
      rw [this]
      exact isOpen_iInter_of_finite fun b =>
        (isOpen_eq_discrete (hcont_B b.1) (inB q.2 b.1)).inter
          (isOpen_eq_discrete (hcont_C b.1) (inC q.2 b.1))
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [h1.mem_nhds rfl, h2.mem_nhds (fun _ => ⟨rfl, rfl⟩)] with r hr1 hr2
    have hr1' : r.1 k = q.1 k := hr1
    have hsum : inSum r.2 k = inSum q.2 k := by
      refine decide_eq_decide.mpr (exists_congr fun b => and_congr_right fun hb => ?_)
      have hbk : b < k + 1 := Finset.mem_range.mp hb
      have hkb : k - b < k + 1 := by omega
      rw [(hr2 ⟨b, hbk⟩).1, (hr2 ⟨k - b, hkb⟩).2]
    simp [inDiff, hr1', hsum]
  have hcont_W : ∀ n, Continuous (fun q : (ℕ → Bool) × (ℕ → ℕ) => diffW q.1 q.2 n) := fun n =>
    continuous_finsetSum _ fun k _ =>
      (continuous_of_discreteTopology (f := valAt k)).comp (hcont_diff k)
  have hclosed_eval : ∀ (idx : ℕ) (f : (ℕ → ℕ) → ℕ → Bool),
      (∀ k, Continuous (fun q : (ℕ → Bool) × (ℕ → ℕ) => f q.2 k)) →
      IsClosed {q : (ℕ → Bool) × (ℕ → ℕ) | f q.2 (q.2 idx) = true} := by
    intro idx f hf
    rw [isClosed_iff_nhds]
    intro q hacc
    have ho : IsOpen {r : (ℕ → Bool) × (ℕ → ℕ) |
        r.2 idx = q.2 idx ∧ f r.2 (q.2 idx) = f q.2 (q.2 idx)} :=
      (isOpen_eq_discrete (f := fun r : (ℕ → Bool) × (ℕ → ℕ) => r.2 idx)
        ((continuous_apply idx).comp continuous_snd) (q.2 idx)).inter
        (isOpen_eq_discrete (hf (q.2 idx)) (f q.2 (q.2 idx)))
    rcases hacc _ (ho.mem_nhds ⟨rfl, rfl⟩) with ⟨r, ⟨hr1, hr2⟩, hrf⟩
    have hr1' : r.2 idx = q.2 idx := hr1
    have hr2' : f r.2 (q.2 idx) = f q.2 (q.2 idx) := hr2
    have hrf' : f r.2 (r.2 idx) = true := hrf
    rw [hr1', hr2'] at hrf'; exact hrf'
  have hclosed_ne : ∀ i j : ℕ, IsClosed {q : (ℕ → Bool) × (ℕ → ℕ) | q.2 i ≠ q.2 j} := by
    intro i j
    rw [isClosed_iff_nhds]
    intro q hacc
    have hs : IsOpen {r : (ℕ → Bool) × (ℕ → ℕ) | r.2 i = q.2 i ∧ r.2 j = q.2 j} :=
      (isOpen_eq_discrete (f := fun r : (ℕ → Bool) × (ℕ → ℕ) => r.2 i)
        ((continuous_apply i).comp continuous_snd) (q.2 i)).inter
        (isOpen_eq_discrete (f := fun r : (ℕ → Bool) × (ℕ → ℕ) => r.2 j)
          ((continuous_apply j).comp continuous_snd) (q.2 j))
    rcases hacc _ (hs.mem_nhds ⟨rfl, rfl⟩) with ⟨r, ⟨h0, h1⟩, hr⟩
    have h0' : r.2 i = q.2 i := h0
    have h1' : r.2 j = q.2 j := h1
    exact fun heq => hr (h0'.trans (heq.trans h1'.symm))
  have hFc : IsClosed F := by
    have hdens : IsClosed {q : (ℕ → Bool) × (ℕ → ℕ) |
        ∀ p n : ℕ, q.2 (3 * p + 6) ≤ n →
          ((p : ℝ) + 1) * diffW q.1 q.2 n ≤ partialWeight w n} := by
      have heq : {q : (ℕ → Bool) × (ℕ → ℕ) |
          ∀ p n : ℕ, q.2 (3 * p + 6) ≤ n →
            ((p : ℝ) + 1) * diffW q.1 q.2 n ≤ partialWeight w n} =
          ⋂ p : ℕ, ⋂ n : ℕ,
            ({q | n < q.2 (3 * p + 6)} ∪
              {q | ((p : ℝ) + 1) * diffW q.1 q.2 n ≤ partialWeight w n}) := by
        ext q
        exact ⟨fun h => Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun n =>
            if hle : q.2 (3 * p + 6) ≤ n then Or.inr (h p n hle)
            else Or.inl (Nat.lt_of_not_le hle),
          fun h p n hle => ((Set.mem_iInter.mp (Set.mem_iInter.mp h p) n)).resolve_left
            (Nat.not_lt_of_ge hle)⟩
      rw [heq]
      refine isClosed_iInter fun p => isClosed_iInter fun n => IsClosed.union ?_ ?_
      · exact (isClosed_discrete {m : ℕ | n < m}).preimage
          (f := fun q : (ℕ → Bool) × (ℕ → ℕ) => q.2 (3 * p + 6))
          ((continuous_apply (3 * p + 6)).comp continuous_snd)
      · exact isClosed_le (continuous_const.mul (hcont_W n)) continuous_const
    exact (hclosed_ne 0 1).inter ((hclosed_eval 0 inB hcont_B).inter
      ((hclosed_eval 1 inB hcont_B).inter ((hclosed_ne 2 3).inter
        ((hclosed_eval 2 inC hcont_C).inter ((hclosed_eval 3 inC hcont_C).inter hdens)))))
  refine ⟨F, hFc, ?_⟩
  ext x
  have hdiff_eq : ∀ (y : ℕ → ℕ) (n : ℕ),
      diffW x y n = setWeight w
        (symmDiff {k | x k = true} (Sumset {k | inB y k = true} {k | inC y k = true})) n := by
    intro y n
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsum_iff :
        inSum y k = true ↔ k ∈ Sumset {m | inB y m = true} {m | inC y m = true} := by
      have h1 : inSum y k = true ↔
          ∃ b ∈ Finset.range (k + 1), inB y b = true ∧ inC y (k - b) = true := by
        simp only [inSum, decide_eq_true_eq]
      rw [h1]
      constructor
      · rintro ⟨b, hbk, hb, hc⟩
        have hlt := Finset.mem_range.mp hbk
        exact ⟨b, hb, k - b, hc, by omega⟩
      · rintro ⟨b, hb, c, hc, rfl⟩
        exact ⟨b, Finset.mem_range.mpr (by omega), hb, by simpa using hc⟩
    have hiff : inDiff x y k = true ↔
        k ∈ symmDiff {m | x m = true} (Sumset {m | inB y m = true} {m | inC y m = true}) := by
      rw [Set.mem_symmDiff]
      change xor (x k) (inSum y k) = true ↔
        (x k = true ∧ k ∉ Sumset _ _) ∨ (k ∈ Sumset _ _ ∧ ¬ x k = true)
      rw [← hsum_iff]
      cases x k <;> cases inSum y k <;> simp
    by_cases hd : inDiff x y k = true
    · simp only [valAt, hd, ↓reduceIte]; rw [Set.indicator_of_mem (hiff.mp hd)]
    · simp only [valAt, hd, Bool.false_eq_true, ↓reduceIte]
      rw [Set.indicator_of_notMem (mt hiff.mpr hd)]
  change (¬ ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C →
      symmDiff {k | x k = true} (Sumset B C) ∉ WeightedDensityZero w) ↔
    ∃ y : ℕ → ℕ, (x, y) ∈ F
  push Not
  constructor
  · rintro ⟨B, C, ⟨b1, hb1, b2, hb2, hneB⟩, ⟨c1, hc1, c2, hc2, hneC⟩, hmem⟩
    have hthr : ∀ p : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ((p : ℝ) + 1) * setWeight w (symmDiff {k | x k = true} (Sumset B C)) n ≤
          partialWeight w n := by
      intro p
      have hpos : (0 : ℝ) < 1 / ((p : ℝ) + 1) := by positivity
      rw [mem_weightedDensityZero_iff, Metric.tendsto_atTop] at hmem
      rcases hmem _ hpos with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      have hlt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (setWeight_nonneg hw _ n) (le_of_lt (partialWeight_pos hw n)))] at hlt
      have hle := (div_le_iff₀ (partialWeight_pos hw n)).mp (le_of_lt hlt)
      have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hp1)
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hp1), one_mul] at this
    choose Np hNp using hthr
    let y : ℕ → ℕ := fun m =>
      match m with
      | 0 => b1
      | 1 => b2
      | 2 => c1
      | 3 => c2
      | r + 4 =>
        if r % 3 = 0 then (if r / 3 ∈ B then 1 else 0)
        else if r % 3 = 1 then (if r / 3 ∈ C then 1 else 0)
        else Np (r / 3)
    have hyB : ∀ k, inB y k = true ↔ k ∈ B := fun k => by
      have hyk : y (3 * k + 4) = if k ∈ B then 1 else 0 := by
        change (if (3 * k) % 3 = 0 then (if (3 * k) / 3 ∈ B then 1 else 0) else _) = _
        rw [if_pos (Nat.mul_mod_right 3 k), Nat.mul_div_right k (by omega)]
      by_cases hk : k ∈ B <;> simp [inB, isOne, hyk, hk]
    have hyC : ∀ k, inC y k = true ↔ k ∈ C := fun k => by
      have h0 : (3 * k + 1) % 3 ≠ 0 := by omega
      have h1 : (3 * k + 1) % 3 = 1 := by omega
      have h2 : (3 * k + 1) / 3 = k := by omega
      have hyk : y (3 * k + 5) = if k ∈ C then 1 else 0 := by
        change (if (3 * k + 1) % 3 = 0 then _ else if (3 * k + 1) % 3 = 1 then _ else _) = _
        rw [if_neg h0, if_pos h1, h2]
      by_cases hk : k ∈ C <;> simp [inC, isOne, hyk, hk]
    have hyN : ∀ p, y (3 * p + 6) = Np p := fun p => by
      have h0 : (3 * p + 2) % 3 ≠ 0 := by omega
      have h1 : (3 * p + 2) % 3 ≠ 1 := by omega
      have h2 : (3 * p + 2) / 3 = p := by omega
      change (if (3 * p + 2) % 3 = 0 then _ else if (3 * p + 2) % 3 = 1 then _ else _) = _
      rw [if_neg h0, if_neg h1, h2]
    have hBeq : {k | inB y k = true} = B := Set.ext hyB
    have hCeq : {k | inC y k = true} = C := Set.ext hyC
    refine ⟨y, hneB, (hyB b1).mpr hb1, (hyB b2).mpr hb2,
      hneC, (hyC c1).mpr hc1, (hyC c2).mpr hc2, fun p n hpn => ?_⟩
    have hpn' : Np p ≤ n := hyN p ▸ hpn
    change ((p : ℝ) + 1) * diffW x y n ≤ partialWeight w n
    rw [hdiff_eq y n, hBeq, hCeq]
    exact hNp p n hpn'
  · rintro ⟨y, hneB, hb1, hb2, hneC, hc1, hc2, hdens⟩
    refine ⟨{k | inB y k = true}, {k | inC y k = true},
      ⟨y 0, hb1, y 1, hb2, hneB⟩, ⟨y 2, hc1, y 3, hc2, hneC⟩, ?_⟩
    rw [mem_weightedDensityZero_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_nat_gt (1 / ε)
    refine ⟨y (3 * p + 6), fun n hn => ?_⟩
    have hnn := div_nonneg (setWeight_nonneg hw
      (symmDiff {k | x k = true} (Sumset {k | inB y k = true} {k | inC y k = true})) n)
      (le_of_lt (partialWeight_pos hw n))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    have hle : ((p : ℝ) + 1) * diffW x y n ≤ partialWeight w n := hdens p n hn
    rw [hdiff_eq y n] at hle
    have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
    have hdiv : setWeight w
        (symmDiff {k | x k = true} (Sumset {k | inB y k = true} {k | inC y k = true})) n /
        partialWeight w n ≤ 1 / ((p : ℝ) + 1) := by
      rw [div_le_div_iff₀ (partialWeight_pos hw n) hp1, one_mul, mul_comm]
      exact hle
    have hlt : 1 / ((p : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hp1]
      have : 1 < (p : ℝ) * ε := (div_lt_iff₀ hε).mp hp
      linarith
    exact lt_of_le_of_lt hdiv hlt

/-! ## Section 3: Elementary binomial-tail and Chebyshev probabilistic templates -/

/-- The finite sumset `P + Q` of two `Finset ℕ`s. -/
private def finSumset (P Q : Finset ℕ) : Finset ℕ :=
  (P ×ˢ Q).image fun x => x.1 + x.2

private lemma mem_finSumset {P Q : Finset ℕ} {n : ℕ} :
    n ∈ finSumset P Q ↔ ∃ a ∈ P, ∃ b ∈ Q, a + b = n := by
  simp only [finSumset, Finset.mem_image, Finset.mem_product, Prod.exists]
  tauto

/-- Elementary inequality `(1 + 1 / m)^m ≤ 4` for every positive natural number `m`. -/
private lemma real_one_add_pow (x : ℝ) :
    ∀ n : ℕ, (1 + x) ^ n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ k
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, real_one_add_pow x n, mul_add, mul_one, Finset.sum_mul]
    have h1 : ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ k * x =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← pow_succ]
    rw [h1,
      Finset.sum_range_succ' (fun k => (Nat.choose n k : ℝ) * x ^ k) n,
      Finset.sum_range_succ (fun k => (Nat.choose n k : ℝ) * x ^ (k + 1)) n,
      Finset.sum_range_succ' (fun k => (Nat.choose (n + 1) k : ℝ) * x ^ k) (n + 1),
      Finset.sum_range_succ (fun k => (Nat.choose (n + 1) (k + 1) : ℝ) * x ^ (k + 1)) n]
    have h2 : ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℝ) * x ^ (k + 1) =
        (∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * x ^ (k + 1)) +
          ∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * x ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [h2]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, pow_zero]
    ring

private lemma one_add_inv_pow_le_four (m : ℕ) (hm : 1 ≤ m) :
    ((1 : ℝ) + 1 / (m : ℝ)) ^ m ≤ 4 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact : ∀ k : ℕ, 1 ≤ k → (2 : ℝ) ^ (k - 1) ≤ (Nat.factorial k : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero => simp
      | succ k =>
        have ih' := ih (by omega)
        have h2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        calc (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          _ ≤ ((k + 2 : ℕ) : ℝ) * (Nat.factorial (k + 1) : ℝ) :=
              mul_le_mul h2 ih' (by positivity) (by positivity)
          _ = (Nat.factorial (k + 2) : ℝ) := by
              rw [Nat.factorial_succ (k + 1)]; push_cast; ring
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k ≤
        if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (k - 1) := by
    intro k _
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [if_neg hk0]
      have hchoose_nat : Nat.choose m k * Nat.factorial k ≤ m ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m k
      have hchoose : (Nat.choose m k : ℝ) * (Nat.factorial k : ℝ) ≤ (m : ℝ) ^ k := by
        exact_mod_cast hchoose_nat
      have hfpos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h1 : (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k ≤ 1 / (Nat.factorial k : ℝ) := by
        rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (pow_pos hmpos k) hfpos, one_mul]
        exact hchoose
      have h2 : 1 / (Nat.factorial k : ℝ) ≤ (1 / 2 : ℝ) ^ (k - 1) := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (hfact k (by omega))
      exact h1.trans h2
  have hgeom : ∀ t : ℕ, ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j ≤ 2 := by
    intro t
    have hid : ∑ j ∈ Finset.range t, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ t) := by
      induction t with
      | zero => simp
      | succ t ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
    linarith
  have hbinom : ((1 : ℝ) + 1 / (m : ℝ)) ^ m =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k :=
    real_one_add_pow (1 / (m : ℝ)) m
  rw [hbinom]
  calc ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k
      ≤ ∑ k ∈ Finset.range (m + 1), if k = 0 then (1 : ℝ) else (1 / 2 : ℝ) ^ (k - 1) :=
        Finset.sum_le_sum hterm
    _ = 1 + ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_range_succ']
        simp [add_comm]
    _ ≤ 4 := by linarith [hgeom m]

private lemma mul_two_add_six_lt_pow (B : ℕ) (hB : 1 ≤ B) :
    B * (2 * B + 6) ≤ 2 ^ (2 * B + 4) := by
  induction B with
  | zero => omega
  | succ B ih =>
    cases B with
    | zero => norm_num
    | succ B =>
      have ih' := ih (by omega)
      have hpow : 2 ^ (2 * (B + 2) + 4) = 4 * 2 ^ (2 * (B + 1) + 4) := by ring
      rw [hpow]
      nlinarith

/-- Elementary finite-subset counting bound: for every `U : Finset ℕ`, every `B ≥ 1`, and
every `r ≤ U.card / 2 ^ (2 * B + 4)`, the number of subsets `S ⊆ U` with `|S| ≤ r` is at
most `4 * 2 ^ (U.card / B)`. -/
private lemma card_powerset_card_le (U : Finset ℕ) {B r : ℕ} (hB : 1 ≤ B)
    (hr : r ≤ U.card / 2 ^ (2 * B + 4)) :
    ((U.powerset.filter fun S => S.card ≤ r).card : ℝ) ≤ 4 * (2 : ℝ) ^ (U.card / B) := by
  set n := U.card
  set s := 2 * B + 4
  have hpart : (U.powerset.filter fun S => S.card ≤ r).card =
      ∑ j ∈ Finset.range (r + 1), Nat.choose n j := by
    have hunion : U.powerset.filter (fun S => S.card ≤ r) =
        (Finset.range (r + 1)).biUnion fun j => Finset.powersetCard j U := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      exact ⟨fun ⟨hS, hle⟩ => ⟨S.card, by omega, hS, rfl⟩,
        fun ⟨j, hj, hS, hcard⟩ => ⟨hS, by omega⟩⟩
    rw [hunion, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j U
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun S hi hj' =>
        hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj').2)
  let x : ℝ := 1 / (2 : ℝ) ^ s
  have hxpos : 0 < x := by positivity
  have hrn : r ≤ n := hr.trans (Nat.div_le_self _ _)
  have hbin : (x ^ r) * ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) ≤ (1 + x) ^ n := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.range (r + 1), x ^ r * (Nat.choose n j : ℝ)
        ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) * x ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hxr : x ≤ 1 := by
            dsimp only [x]
            exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
          exact pow_le_pow_of_le_one (le_of_lt hxpos) hxr
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ ≤ ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * x ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.add_le_add_right hrn 1))
            (fun j _ _ => by positivity)
      _ = (1 + x) ^ n := (real_one_add_pow x n).symm
  set q := n / 2 ^ s
  have hn_le : n ≤ (q + 1) * 2 ^ s := by
    have h1 : 2 ^ s * q + n % 2 ^ s = n := Nat.div_add_mod n (2 ^ s)
    have h2 : n % 2 ^ s < 2 ^ s := Nat.mod_lt n (Nat.two_pow_pos s)
    nlinarith
  have h1x : (1 + x) ^ n ≤ 4 * (2 : ℝ) ^ (2 * q) := by
    have hbase : (1 + x) ^ (2 ^ s) ≤ 4 := by
      have := one_add_inv_pow_le_four (2 ^ s) (Nat.one_le_two_pow)
      simpa [x] using this
    calc (1 + x) ^ n
        ≤ (1 + x) ^ ((q + 1) * 2 ^ s) :=
          pow_le_pow_right₀ (by linarith) hn_le
      _ = ((1 + x) ^ (2 ^ s)) ^ (q + 1) := by rw [mul_comm, pow_mul]
      _ ≤ (4 : ℝ) ^ (q + 1) := pow_le_pow_left₀ (by positivity) hbase _
      _ = 4 * (2 : ℝ) ^ (2 * q) := by
          rw [pow_succ, mul_comm, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  have hsum_le : ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) ≤
      4 * (2 : ℝ) ^ ((s + 2) * q) := by
    have hxr_inv : x ^ r * (2 : ℝ) ^ (s * r) = 1 := by
      dsimp only [x]; rw [one_div_pow, ← pow_mul, one_div_mul_cancel (by positivity)]
    have hsr : s * r ≤ s * q := Nat.mul_le_mul_left s hr
    have hbin_nn : (0 : ℝ) ≤ x ^ r * ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ) :=
      mul_nonneg (pow_nonneg (le_of_lt hxpos) r)
        (Finset.sum_nonneg fun j _ => Nat.cast_nonneg _)
    calc ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ)
        = (2 : ℝ) ^ (s * r) * (x ^ r * ∑ j ∈ Finset.range (r + 1), (Nat.choose n j : ℝ)) := by
          rw [← mul_assoc, mul_comm ((2 : ℝ) ^ _), hxr_inv, one_mul]
      _ ≤ (2 : ℝ) ^ (s * q) * (4 * (2 : ℝ) ^ (2 * q)) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) hsr) (hbin.trans h1x)
            hbin_nn (by positivity)
      _ = 4 * (2 : ℝ) ^ ((s + 2) * q) := by
          rw [show (s + 2) * q = s * q + 2 * q by ring, pow_add]; ring
  have hexp : (s + 2) * q ≤ n / B := by
    have h1 : B * ((s + 2) * q) ≤ n := by
      have hmul : B * (s + 2) ≤ 2 ^ s := mul_two_add_six_lt_pow B hB
      have hq : q * 2 ^ s ≤ n := Nat.div_mul_le_self n (2 ^ s)
      calc B * ((s + 2) * q) = q * (B * (s + 2)) := by ring
        _ ≤ q * 2 ^ s := Nat.mul_le_mul_left q hmul
        _ ≤ n := hq
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rwa [mul_comm])
  rw [hpart, Nat.cast_sum]
  exact hsum_le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) hexp) (by norm_num))

/-- Even elements of `[a, a + L)` congruent to `g` modulo `M`. -/
private def evenSlot (a L M g : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + L)).filter fun n => n % M = g ∧ n % 2 = 0

/-- Odd elements of `[a, a + L)` congruent to `g` modulo `M`. -/
private def oddSlot (a L M g : ℕ) : Finset ℕ :=
  (Finset.Ico a (a + L)).filter fun n => n % M = g ∧ n % 2 = 1

private lemma card_evenSlot_ge (a L M g : ℕ) (hM : 1 ≤ M) (hodd : M % 2 = 1) (hg : g < M) :
    L / (2 * M) ≤ (evenSlot a L M g).card := by
  have hcop : Nat.Coprime M 2 :=
    Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)
  have hblock : ∀ j < L / (2 * M), ∃ x ∈ evenSlot a L M g,
      a + j * (2 * M) ≤ x ∧ x < a + (j + 1) * (2 * M) := by
    intro j hj
    let c := Nat.chineseRemainder hcop g 0
    have hc_lt : c.1 < 2 * M := by
      have h := Nat.chineseRemainder_lt_mul hcop g 0 (by omega) (by omega)
      linarith
    have hcM : c.1 % M = g := by
      have := c.2.1; rw [Nat.ModEq, Nat.mod_eq_of_lt hg] at this; exact this
    have hc2 : c.1 % 2 = 0 := c.2.2
    let base := a + j * (2 * M)
    let r := (c.1 + 2 * M - base % (2 * M)) % (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt _ (by omega)
    let x := base + r
    have hx_mod : x % (2 * M) = c.1 := by
      have hb_lt : base % (2 * M) < 2 * M := Nat.mod_lt _ (by omega)
      have h1 : (base % (2 * M) + r) % (2 * M) = c.1 := by
        dsimp only [r]
        rw [Nat.add_mod_mod, show base % (2 * M) + (c.1 + 2 * M - base % (2 * M)) =
          c.1 + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc_lt]
      rw [← h1, Nat.add_mod, Nat.mod_mod]
    have hxM : x % M = g := by
      have : x % M = (x % (2 * M)) % M := by
        rw [mul_comm 2 M, Nat.mod_mul_right_mod]
      rw [this, hx_mod, hcM]
    have hx2 : x % 2 = 0 := by
      have : x % 2 = (x % (2 * M)) % 2 := (Nat.mod_mul_right_mod x 2 M).symm
      rw [this, hx_mod, hc2]
    have hjmul : (j + 1) * (2 * M) ≤ L := by
      have h1 : (j + 1) ≤ L / (2 * M) := Nat.succ_le_of_lt hj
      exact (Nat.mul_le_mul_right (2 * M) h1).trans (Nat.div_mul_le_self L (2 * M))
    have hbase_hi : a + j * (2 * M) + r < a + (j + 1) * (2 * M) := by
      rw [add_mul, one_mul]; omega
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hxM, hx2⟩,
      by omega, hbase_hi⟩
  let pick : ℕ → ℕ := fun j =>
    if h : j < L / (2 * M) then Classical.choose (hblock j h) else 0
  have himg : (Finset.range (L / (2 * M))).image pick ⊆ evenSlot a L M g := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hlt := Finset.mem_range.mp hj
    simp only [pick, dif_pos hlt]
    exact (Classical.choose_spec (hblock j hlt)).1
  have hinj : Set.InjOn pick (Finset.range (L / (2 * M)) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < L / (2 * M) := Finset.mem_range.mp hi
    have hj' : j < L / (2 * M) := Finset.mem_range.mp hj
    simp only [pick, dif_pos hi', dif_pos hj'] at hij
    have hsi := (Classical.choose_spec (hblock i hi')).2
    have hsj := (Classical.choose_spec (hblock j hj')).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i + 1) * (2 * M) ≤ j * (2 * M) := Nat.mul_le_mul_right _ hlt
      omega
    · have : (j + 1) * (2 * M) ≤ i * (2 * M) := Nat.mul_le_mul_right _ hgt
      omega
  calc L / (2 * M) = (Finset.range (L / (2 * M))).card := (Finset.card_range _).symm
    _ = ((Finset.range (L / (2 * M))).image pick).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (evenSlot a L M g).card := Finset.card_le_card himg

/-- For a finite set `E₀` and `A ⊆ E₀`, the number of subsets `Z ⊆ E₀` disjoint from `A` is
`2 ^ (|E₀| - |A|)`. -/
private lemma card_powerset_disjoint (E₀ A : Finset ℕ) (hA : A ⊆ E₀) :
    ((E₀.powerset.filter fun Z => ∀ x ∈ A, x ∉ Z).card : ℝ) =
      (2 : ℝ) ^ E₀.card / (2 : ℝ) ^ A.card := by
  have heq : E₀.powerset.filter (fun Z => ∀ x ∈ A, x ∉ Z) = (E₀ \ A).powerset := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
      Finset.disjoint_right]
  rw [heq, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, Finset.card_sdiff_of_subset hA,
    eq_div_iff (by positivity : (2 : ℝ) ^ A.card ≠ 0), ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_card hA)]

/-- Finite-probability Chebyshev bound for simultaneous even/odd shift covering: given `E₀`,
`E₁`, and `R` distinct odd shifts `q 0, ..., q (R - 1)` bounded by `qMax`, strictly fewer than
`(1 / 4) * 2 ^ |E₀|` subsets `Z ⊆ E₀` fail the `2 ^ (-|S|) + 2 ^ (-m)` miss bound for some
valid nonempty shift subset `S`, provided `L > 4 * 2 ^ (R + 2 * m) * (2 * qMax + 1)`. -/
private lemma card_chebyshev_bad_lt (a L M g R qMax m : ℕ) (q : Fin R → ℕ)
    (hodd_q : ∀ s, q s % 2 = 1) (hle_q : ∀ s, q s ≤ qMax) (hinj_q : Function.Injective q)
    (hL : 4 * 2 ^ (R + 2 * m) * (2 * qMax + 1) < L) :
    let E₀ := evenSlot a L M g
    let E₁ := (oddSlot a L M g).filter fun n => a + qMax ≤ n
    let miss (S : Finset (Fin R)) (Z : Finset ℕ) : ℕ :=
      (E₁.filter fun n => ∀ s ∈ S, n - q s ∉ Z).card
    let badS (S : Finset (Fin R)) : Finset (Finset ℕ) :=
      E₀.powerset.filter fun Z =>
        (L : ℝ) / (2 : ℝ) ^ S.card + (L : ℝ) / (2 : ℝ) ^ m ≤ (miss S Z : ℝ)
    let valid : Finset (Finset (Fin R)) :=
      Finset.univ.filter fun S : Finset (Fin R) => S.Nonempty ∧ ∀ s ∈ S, q s % M = 0
    ((valid.biUnion badS).card : ℝ) < ((2 : ℝ) ^ E₀.card) / 4 := by
  intro E₀ E₁ miss badS valid
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2K : (0 : ℝ) < (2 : ℝ) ^ E₀.card := by positivity
  have hsub_E₀ : ∀ (S : Finset (Fin R)), (∀ s ∈ S, q s % M = 0) →
      ∀ n ∈ E₁, S.image (fun s => n - q s) ⊆ E₀ := by
    intro S hSM n hn x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rcases Finset.mem_filter.mp hn with ⟨hn_odd, hnge⟩
    rcases Finset.mem_filter.mp hn_odd with ⟨hn_Ico, hnM, hn2⟩
    rcases Finset.mem_Ico.mp hn_Ico with ⟨_, hn_hi⟩
    have hqs_le : q s ≤ n := by have := hle_q s; omega
    have hqsM : q s % M = 0 := hSM s hs
    have hqs2 : q s % 2 = 1 := hodd_q s
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · have := hle_q s; omega
    · omega
    · have hadd : ((n - q s) % M + q s % M) % M = n % M := by
        rw [← Nat.add_mod, Nat.sub_add_cancel hqs_le]
      rw [hqsM, add_zero, Nat.mod_mod, hnM] at hadd
      exact hadd
    · omega
  have hcard_img : ∀ (S : Finset (Fin R)) (n : ℕ), a + qMax ≤ n →
      (S.image fun s => n - q s).card = S.card := by
    intro S n hnge
    refine Finset.card_image_of_injOn fun s₁ _ s₂ _ heq => hinj_q ?_
    have h1 := hle_q s₁; have h2 := hle_q s₂; omega
  have hsingle : ∀ S ∈ valid,
      ((badS S).card : ℝ) ≤
        (2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) / (L : ℝ)) := by
    intro S hS
    have hSM : ∀ s ∈ S, q s % M = 0 := (Finset.mem_filter.mp hS).2.2
    let p : ℝ := 1 / (2 : ℝ) ^ S.card
    let ind (n : ℕ) (Z : Finset ℕ) : ℝ := if ∀ s ∈ S, n - q s ∉ Z then 1 else 0
    have hind_sum : ∀ n ∈ E₁, ∑ Z ∈ E₀.powerset, ind n Z = (2 : ℝ) ^ E₀.card * p := by
      intro n hn
      let A := S.image fun s => n - q s
      have hA : A ⊆ E₀ := hsub_E₀ S hSM n hn
      have hAc : A.card = S.card := hcard_img S n (Finset.mem_filter.mp hn).2
      have h1 : ∑ Z ∈ E₀.powerset, ind n Z =
          ((E₀.powerset.filter fun Z => ∀ x ∈ A, x ∉ Z).card : ℝ) := by
        simp only [ind, Finset.sum_boole]
        congr 2; ext Z; simp [A]
      rw [h1, card_powerset_disjoint E₀ A hA, hAc]
      dsimp only [p]; ring
    have hpair_cov : ∀ n₁ ∈ E₁, ∀ n₂ ∈ E₁,
        ∑ Z ∈ E₀.powerset, (ind n₁ Z - p) * (ind n₂ Z - p) ≤
          if n₁ ≤ n₂ + qMax ∧ n₂ ≤ n₁ + qMax then (2 : ℝ) ^ E₀.card else 0 := by
      intro n₁ hn₁ n₂ hn₂
      have hexp : ∑ Z ∈ E₀.powerset, (ind n₁ Z - p) * (ind n₂ Z - p) =
          (∑ Z ∈ E₀.powerset, ind n₁ Z * ind n₂ Z) - (2 : ℝ) ^ E₀.card * (p * p) := by
        have hs : ∀ Z, (ind n₁ Z - p) * (ind n₂ Z - p) =
            ind n₁ Z * ind n₂ Z - p * ind n₁ Z - p * ind n₂ Z + p * p := fun _ => by ring
        simp_rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hind_sum n₁ hn₁, hind_sum n₂ hn₂, Finset.sum_const, Finset.card_powerset,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        ring
      let A₁ := S.image fun s => n₁ - q s
      let A₂ := S.image fun s => n₂ - q s
      have hA₁ : A₁ ⊆ E₀ := hsub_E₀ S hSM n₁ hn₁
      have hA₂ : A₂ ⊆ E₀ := hsub_E₀ S hSM n₂ hn₂
      have hprod : ∑ Z ∈ E₀.powerset, ind n₁ Z * ind n₂ Z =
          (2 : ℝ) ^ E₀.card / (2 : ℝ) ^ (A₁ ∪ A₂).card := by
        have h1 : ∑ Z ∈ E₀.powerset, ind n₁ Z * ind n₂ Z =
            ((E₀.powerset.filter fun Z => ∀ x ∈ A₁ ∪ A₂, x ∉ Z).card : ℝ) := by
          have : ∀ Z, ind n₁ Z * ind n₂ Z = if ∀ x ∈ A₁ ∪ A₂, x ∉ Z then (1 : ℝ) else 0 := by
            intro Z
            dsimp only [ind]
            by_cases h1' : ∀ s ∈ S, n₁ - q s ∉ Z <;> by_cases h2' : ∀ s ∈ S, n₂ - q s ∉ Z
            · have hall : ∀ x ∈ A₁ ∪ A₂, x ∉ Z := by
                intro x hx
                rcases Finset.mem_union.mp hx with h | h <;>
                  (rcases Finset.mem_image.mp h with ⟨s, hs, rfl⟩; solve_by_elim)
              rw [if_pos h1', if_pos h2', if_pos hall, one_mul]
            · have hnot : ¬ ∀ x ∈ A₁ ∪ A₂, x ∉ Z := fun hall => h2' fun s hs =>
                hall _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))
              rw [if_pos h1', if_neg h2', if_neg hnot, mul_zero]
            · have hnot : ¬ ∀ x ∈ A₁ ∪ A₂, x ∉ Z := fun hall => h1' fun s hs =>
                hall _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
              rw [if_neg h1', if_neg hnot, zero_mul]
            · have hnot : ¬ ∀ x ∈ A₁ ∪ A₂, x ∉ Z := fun hall => h1' fun s hs =>
                hall _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs))
              rw [if_neg h1', if_neg hnot, zero_mul]
          simp_rw [this, Finset.sum_boole]
        rw [h1, card_powerset_disjoint E₀ (A₁ ∪ A₂) (Finset.union_subset hA₁ hA₂)]
      rw [hexp, hprod]
      split_ifs with hclose
      · have hle1 : (2 : ℝ) ^ E₀.card / (2 : ℝ) ^ (A₁ ∪ A₂).card ≤ (2 : ℝ) ^ E₀.card :=
          div_le_self (by positivity) (one_le_pow₀ (by norm_num))
        have hpp : 0 ≤ (2 : ℝ) ^ E₀.card * (p * p) := by positivity
        linarith
      · have hdisj : Disjoint A₁ A₂ := by
          refine Finset.disjoint_left.mpr fun x hx₁ hx₂ => hclose ?_
          rcases Finset.mem_image.mp hx₁ with ⟨s₁, _, rfl⟩
          rcases Finset.mem_image.mp hx₂ with ⟨s₂, _, heq⟩
          have := hle_q s₁; have := hle_q s₂
          have := (Finset.mem_filter.mp hn₁).2; have := (Finset.mem_filter.mp hn₂).2
          omega
        rw [Finset.card_union_of_disjoint hdisj,
          hcard_img S n₁ (Finset.mem_filter.mp hn₁).2,
          hcard_img S n₂ (Finset.mem_filter.mp hn₂).2, pow_add]
        dsimp only [p]
        have : (2 : ℝ) ^ E₀.card / ((2 : ℝ) ^ S.card * (2 : ℝ) ^ S.card) =
            (2 : ℝ) ^ E₀.card * (1 / (2 : ℝ) ^ S.card * (1 / (2 : ℝ) ^ S.card)) := by ring
        linarith
    let μ : ℝ := (E₁.card : ℝ) * p
    have hmiss_eq : ∀ Z, (miss S Z : ℝ) - μ = ∑ n ∈ E₁, (ind n Z - p) := by
      intro Z
      simp only [miss, ind, μ, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
        nsmul_eq_mul]
    have hvar : ∑ Z ∈ E₀.powerset, ((miss S Z : ℝ) - μ) ^ 2 ≤
        (2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (L : ℝ)) := by
      have hswap : ∑ Z ∈ E₀.powerset, ((miss S Z : ℝ) - μ) ^ 2 =
          ∑ n₁ ∈ E₁, ∑ n₂ ∈ E₁, ∑ Z ∈ E₀.powerset, (ind n₁ Z - p) * (ind n₂ Z - p) := by
        have hsq : ∀ Z, ((miss S Z : ℝ) - μ) ^ 2 =
            ∑ n₁ ∈ E₁, ∑ n₂ ∈ E₁, (ind n₁ Z - p) * (ind n₂ Z - p) := fun Z => by
          rw [hmiss_eq Z, sq, Finset.sum_mul_sum]
        simp_rw [hsq]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
      rw [hswap]
      have hcount_n₂ : ∀ n₁ ∈ E₁,
          ((E₁.filter fun n₂ => n₁ ≤ n₂ + qMax ∧ n₂ ≤ n₁ + qMax).card : ℝ) ≤
            ((2 * qMax + 1 : ℕ) : ℝ) := by
        intro n₁ _
        have hsub : E₁.filter (fun n₂ => n₁ ≤ n₂ + qMax ∧ n₂ ≤ n₁ + qMax) ⊆
            Finset.Ico (n₁ - qMax) (n₁ + qMax + 1) := fun n₂ hn₂ => by
          have h := (Finset.mem_filter.mp hn₂).2
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle_c := (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico]; omega :
          (Finset.Ico (n₁ - qMax) (n₁ + qMax + 1)).card ≤ 2 * qMax + 1)
        exact_mod_cast hle_c
      have hE₁_le : (E₁.card : ℝ) ≤ (L : ℝ) := by
        have h1 : E₁.card ≤ (Finset.Ico a (a + L)).card :=
          (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
        exact_mod_cast h1
      calc ∑ n₁ ∈ E₁, ∑ n₂ ∈ E₁, ∑ Z ∈ E₀.powerset, (ind n₁ Z - p) * (ind n₂ Z - p)
          ≤ ∑ n₁ ∈ E₁, ∑ n₂ ∈ E₁,
              if n₁ ≤ n₂ + qMax ∧ n₂ ≤ n₁ + qMax then (2 : ℝ) ^ E₀.card else 0 :=
            Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ =>
              hpair_cov n₁ hn₁ n₂ hn₂
        _ = ∑ n₁ ∈ E₁,
              ((E₁.filter fun n₂ => n₁ ≤ n₂ + qMax ∧ n₂ ≤ n₁ + qMax).card : ℝ) *
                (2 : ℝ) ^ E₀.card := by
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _n₁ ∈ E₁, ((2 * qMax + 1 : ℕ) : ℝ) * (2 : ℝ) ^ E₀.card :=
            Finset.sum_le_sum fun n₁ hn₁ =>
              mul_le_mul_of_nonneg_right (hcount_n₂ n₁ hn₁) (by positivity)
        _ = (2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (E₁.card : ℝ)) := by simp; ring
        _ ≤ (2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (L : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hE₁_le (by positivity)
    let η : ℝ := (L : ℝ) / (2 : ℝ) ^ m
    have hη : 0 < η := by positivity
    have hμ_le : μ ≤ (L : ℝ) / (2 : ℝ) ^ S.card := by
      have hE₁_le : (E₁.card : ℝ) ≤ (L : ℝ) := by
        have h1 : E₁.card ≤ (Finset.Ico a (a + L)).card :=
          (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
        rw [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
        exact_mod_cast h1
      dsimp only [μ, p]
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_right hE₁_le (by positivity)
    have hmarkov : ((badS S).card : ℝ) * η ^ 2 ≤
        ∑ Z ∈ E₀.powerset, ((miss S Z : ℝ) - μ) ^ 2 := by
      calc ((badS S).card : ℝ) * η ^ 2
          = ∑ _Z ∈ badS S, η ^ 2 := by simp
        _ ≤ ∑ Z ∈ badS S, ((miss S Z : ℝ) - μ) ^ 2 := by
            refine Finset.sum_le_sum fun Z hZ => ?_
            have hge := (Finset.mem_filter.mp hZ).2
            have : η ≤ (miss S Z : ℝ) - μ := by linarith
            nlinarith
        _ ≤ ∑ Z ∈ E₀.powerset, ((miss S Z : ℝ) - μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun Z _ _ => sq_nonneg _)
    have htotal := hmarkov.trans hvar
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    rw [← le_div_iff₀ hη2] at htotal
    refine htotal.trans (le_of_eq ?_)
    dsimp only [η]
    rw [div_pow, ← pow_mul, show m * 2 = 2 * m by ring]
    field_simp
  have hvalid_card : (valid.card : ℝ) ≤ (2 : ℝ) ^ R := by
    have h1 : valid.card ≤ (Finset.univ : Finset (Finset (Fin R))).card :=
      Finset.card_filter_le _ _
    have h2 : (Finset.univ : Finset (Finset (Fin R))).card = 2 ^ R := by
      rw [← Finset.powerset_univ, Finset.card_powerset, Finset.card_fin]
    rw [h2] at h1
    exact_mod_cast h1
  have hL_real : 4 * (2 : ℝ) ^ (R + 2 * m) * ((2 * qMax + 1 : ℕ) : ℝ) < (L : ℝ) := by
    exact_mod_cast hL
  calc ((valid.biUnion badS).card : ℝ)
      ≤ ((∑ S ∈ valid, (badS S).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ S ∈ valid, ((badS S).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _S ∈ valid,
          (2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) / (L : ℝ)) :=
        Finset.sum_le_sum hsingle
    _ = (valid.card : ℝ) *
          ((2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) / (L : ℝ))) := by
        simp
    _ ≤ (2 : ℝ) ^ R *
          ((2 : ℝ) ^ E₀.card * (((2 * qMax + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) / (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hvalid_card (by positivity)
    _ = (2 : ℝ) ^ E₀.card *
          ((2 : ℝ) ^ (R + 2 * m) * ((2 * qMax + 1 : ℕ) : ℝ) / (L : ℝ)) := by
        rw [pow_add]; ring
    _ < (2 : ℝ) ^ E₀.card / 4 := by
        have hlt : (2 : ℝ) ^ (R + 2 * m) * ((2 * qMax + 1 : ℕ) : ℝ) / (L : ℝ) < 1 / 4 := by
          rw [div_lt_div_iff₀ hLpos (by norm_num : (0 : ℝ) < 4)]
          linarith
        nlinarith

/-- Explicit exponent `δExp M` controlling the small-factor threshold `N / 2 ^ δExp M` for an
odd modulus `M ≥ 1` on a sub-interval of `[0, 16 * N)` of length `L ≥ N / 128`. -/
private def deltaExp (M : ℕ) : ℕ :=
  131072 * M + 32

/-- Explicit error exponent `εExp M = δExp M + 4` for an odd modulus `M ≥ 1`. -/
private def epsExp (M : ℕ) : ℕ :=
  deltaExp M + 4

/-- Existence of a deterministic parity-locked template `Z ⊆ evenSlot a L M g` simultaneously
achieving uniform `2 ^ (-|S|) + 2 ^ (-m)` odd-slot covering and rejecting all small-factor
sumset approximations `P + Q` with `|P|, |Q| ≤ N / 2 ^ deltaExp M`. -/
private lemma exists_locked_template (N a L M g R qMax m : ℕ) (q : Fin R → ℕ)
    (hM : 1 ≤ M) (hM_odd : M % 2 = 1) (hg : g < M)
    (hNL : N ≤ 128 * L) (hLM : 160 * M ≤ L)
    (hodd_q : ∀ s, q s % 2 = 1) (hle_q : ∀ s, q s ≤ qMax) (hinj_q : Function.Injective q)
    (hL_cheb : 4 * 2 ^ (R + 2 * m) * (2 * qMax + 1) < L) :
    ∃ Z : Finset ℕ,
      Z ⊆ evenSlot a L M g ∧
      (∀ S : Finset (Fin R), S.Nonempty → (∀ s ∈ S, q s % M = 0) →
        (((oddSlot a L M g).filter
            (fun n => a + qMax ≤ n ∧ ∀ s ∈ S, n - q s ∉ Z)).card : ℝ) <
          (L : ℝ) / (2 : ℝ) ^ S.card + (L : ℝ) / (2 : ℝ) ^ m) ∧
      (∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * N) → Q ⊆ Finset.range (16 * N) →
        P.card ≤ N / 2 ^ deltaExp M → Q.card ≤ N / 2 ^ deltaExp M →
        N / 2 ^ epsExp M < (symmDiff Z (finSumset P Q ∩ evenSlot a L M g)).card) := by
  let E₀ := evenSlot a L M g
  set K := E₀.card
  have hK_low : L / (2 * M) ≤ K := card_evenSlot_ge a L M g hM hM_odd hg
  have hK_ge : 80 ≤ K := by
    have : 80 ≤ L / (2 * M) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hL_le : L ≤ 4 * M * K := by
    have h1 := Nat.div_add_mod L (2 * M)
    have h2 := Nat.mod_lt L (by omega : 0 < 2 * M)
    have h3 : 2 * M * (L / (2 * M)) ≤ 2 * M * K := Nat.mul_le_mul_left _ hK_low
    nlinarith
  have h16N_le : 16 * N ≤ 8192 * M * K := by nlinarith
  -- Count NO-bad subsets Z ⊆ E₀.
  let U := Finset.range (16 * N)
  let rPQ := N / 2 ^ deltaExp M
  let rErr := N / 2 ^ epsExp M
  let small := U.powerset.filter fun S => S.card ≤ rPQ
  let ball (T : Finset ℕ) : Finset (Finset ℕ) :=
    E₀.powerset.filter fun Z => (symmDiff Z T).card ≤ rErr
  let badNo : Finset (Finset ℕ) :=
    (small ×ˢ small).biUnion fun pq => ball (finSumset pq.1 pq.2 ∩ E₀)
  have hB : 1 ≤ 65536 * M := by omega
  have hrPQ_le : rPQ ≤ U.card / 2 ^ (2 * (65536 * M) + 4) := by
    rw [Finset.card_range]
    dsimp only [rPQ, deltaExp]
    have hpow : 2 ^ (2 * (65536 * M) + 4) ≤ 2 ^ (131072 * M + 32) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.div_le_div_left hpow (Nat.two_pow_pos _)).trans
      (Nat.div_le_div_right (by omega))
  have hsmall_card : (small.card : ℝ) ≤ 4 * (2 : ℝ) ^ (K / 8) := by
    have h1 := card_powerset_card_le U hB hrPQ_le
    have hdiv : U.card / (65536 * M) ≤ K / 8 := by
      rw [Finset.card_range]
      refine Nat.le_div_iff_mul_le (by omega) |>.mpr ?_
      have := Nat.div_mul_le_self (16 * N) (65536 * M)
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hdiv)
      (by norm_num))
  have hrErr_le : rErr ≤ K / 2 ^ (2 * 4 + 4) := by
    have hstep : ∀ k : ℕ, k ≤ 2 ^ k := fun k => le_of_lt (Nat.lt_two_pow_self)
    have h1 : 512 * M * 2 ^ 12 ≤ 2 ^ (epsExp M) := by
      calc 512 * M * 2 ^ 12 = 2 ^ 21 * M := by ring
        _ ≤ 2 ^ 21 * 2 ^ M := Nat.mul_le_mul_left _ (hstep M)
        _ = 2 ^ (M + 21) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ (epsExp M) := Nat.pow_le_pow_right (by omega)
            (by unfold epsExp deltaExp; omega)
    have hN_le : N ≤ 512 * M * K := by
      have hNL : N ≤ 128 * L := by
        have := Nat.div_add_mod N 128
        have := Nat.mod_lt N (by omega : 0 < 128)
        omega
      calc N ≤ 128 * L := hNL
        _ ≤ 128 * (4 * M * K) := Nat.mul_le_mul_left 128 hL_le
        _ = 512 * M * K := by ring
    refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
    have hmul : rErr * (512 * M * 2 ^ 12) ≤ N :=
      (Nat.mul_le_mul_left rErr h1).trans (Nat.div_mul_le_self N (2 ^ epsExp M))
    have h512 : 1 ≤ 512 * M := by omega
    have h2 : rErr * 2 ^ 12 * (512 * M) ≤ 512 * M * K := by
      calc rErr * 2 ^ 12 * (512 * M) = rErr * (512 * M * 2 ^ 12) := by ring
        _ ≤ N := hmul
        _ ≤ 512 * M * K := hN_le
    rw [mul_comm (512 * M) K] at h2
    exact Nat.le_of_mul_le_mul_right h2 h512
  have hball_card : ∀ T : Finset ℕ, T ⊆ E₀ → (ball T).card ≤
      (E₀.powerset.filter fun D => D.card ≤ rErr).card := by
    intro T hT
    refine Finset.card_le_card_of_injOn (fun Z => symmDiff Z T) (fun Z hZ => ?_)
      (fun Z₁ _ Z₂ _ heq => ?_)
    · rcases Finset.mem_filter.mp hZ with ⟨hZE, hcard⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcard⟩
      intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hxZ, _⟩ | ⟨hxT, _⟩
      · exact Finset.mem_powerset.mp hZE hxZ
      · exact hT hxT
    · exact symmDiff_left_inj.mp heq
  have hball_real : ∀ T : Finset ℕ, T ⊆ E₀ → ((ball T).card : ℝ) ≤ 4 * (2 : ℝ) ^ (K / 4) := by
    intro T hT
    exact (by exact_mod_cast hball_card T hT : ((ball T).card : ℝ) ≤ _).trans
      (card_powerset_card_le E₀ (by omega : 1 ≤ 4) hrErr_le)
  have hbadNo_lt : (badNo.card : ℝ) < (2 : ℝ) ^ K / 4 := by
    have hexp : K / 8 + K / 8 + K / 4 + 8 < K := by omega
    calc (badNo.card : ℝ)
        ≤ ((∑ pq ∈ small ×ˢ small, (ball (finSumset pq.1 pq.2 ∩ E₀)).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ pq ∈ small ×ˢ small, ((ball (finSumset pq.1 pq.2 ∩ E₀)).card : ℝ) :=
          Nat.cast_sum _ _
      _ ≤ ∑ _pq ∈ small ×ˢ small, 4 * (2 : ℝ) ^ (K / 4) :=
          Finset.sum_le_sum fun pq _ => hball_real _ Finset.inter_subset_right
      _ = (small.card : ℝ) * (small.card : ℝ) * (4 * (2 : ℝ) ^ (K / 4)) := by
          simp [Finset.card_product, mul_assoc]
      _ ≤ (4 * (2 : ℝ) ^ (K / 8)) * (4 * (2 : ℝ) ^ (K / 8)) * (4 * (2 : ℝ) ^ (K / 4)) := by
          have h1 : (small.card : ℝ) * (small.card : ℝ) ≤
              (4 * (2 : ℝ) ^ (K / 8)) * (4 * (2 : ℝ) ^ (K / 8)) :=
            mul_le_mul hsmall_card hsmall_card (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (K / 8 + K / 8 + K / 4 + 8) / 4 := by
          simp only [pow_add]; norm_num; ring
      _ < (2 : ℝ) ^ K / 4 :=
          div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hexp) (by norm_num)
  -- Combine with Chebyshev YES-bad bound.
  have hbadYes_lt := card_chebyshev_bad_lt a L M g R qMax m q hodd_q hle_q hinj_q hL_cheb
  dsimp only at hbadYes_lt
  set badYes := (Finset.univ.filter fun S : Finset (Fin R) =>
      S.Nonempty ∧ ∀ s ∈ S, q s % M = 0).biUnion fun S =>
    E₀.powerset.filter fun Z =>
      (L : ℝ) / (2 : ℝ) ^ S.card + (L : ℝ) / (2 : ℝ) ^ m ≤
        ((((oddSlot a L M g).filter fun n => a + qMax ≤ n).filter
          fun n => ∀ s ∈ S, n - q s ∉ Z).card : ℝ)
  have hunion_lt : (badYes ∪ badNo).card < E₀.powerset.card := by
    have h1 : ((badYes ∪ badNo).card : ℝ) ≤ (badYes.card : ℝ) + (badNo.card : ℝ) := by
      exact_mod_cast Finset.card_union_le badYes badNo
    have h2 : (E₀.powerset.card : ℝ) = (2 : ℝ) ^ K := by
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    have h2K : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hlt : ((badYes ∪ badNo).card : ℝ) < (E₀.powerset.card : ℝ) := by linarith
    exact_mod_cast hlt
  have hsub_u : badYes ∪ badNo ⊆ E₀.powerset := by
    refine Finset.union_subset ?_ ?_
    · intro Z hZ
      rcases Finset.mem_biUnion.mp hZ with ⟨_, _, hZf⟩
      exact (Finset.mem_filter.mp hZf).1
    · intro Z hZ
      rcases Finset.mem_biUnion.mp hZ with ⟨_, _, hZf⟩
      exact (Finset.mem_filter.mp hZf).1
  have hne : (E₀.powerset \ (badYes ∪ badNo)).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff_of_subset hsub_u]
    omega
  rcases hne with ⟨Z, hZ⟩
  rcases Finset.mem_sdiff.mp hZ with ⟨hZE, hZnot⟩
  have hZnotY : Z ∉ badYes := fun h => hZnot (Finset.mem_union_left _ h)
  have hZnotN : Z ∉ badNo := fun h => hZnot (Finset.mem_union_right _ h)
  refine ⟨Z, Finset.mem_powerset.mp hZE, ?_, ?_⟩
  · intro S hSne hSM
    by_contra hge
    push Not at hge
    apply hZnotY
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, hSM⟩,
      Finset.mem_filter.mpr ⟨hZE, ?_⟩⟩
    rwa [Finset.filter_filter]
  · intro P Q hPU hQU hPc hQc
    by_contra hle
    push Not at hle
    apply hZnotN
    exact Finset.mem_biUnion.mpr ⟨(P, Q), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPU, hPc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQU, hQc⟩⟩,
      Finset.mem_filter.mpr ⟨hZE, hle⟩⟩

/-- Small-factor threshold exponent for the second lock `I^{lock,2} = [3 N, 3 N + N / 16)`. -/
private def deltaLock2 : ℕ :=
  4128

/-- Existence of a deterministic template `Z₂ ⊆ evenSlot (3 * N) (N / 16) 1 0` that both
covers odd elements under every nonempty set of odd shifts and rejects every 4-set
decomposition `(B₀ + C₂) ∪ (B_mid + (C_core ∪ C_err))` with `C_core ⊆ [x, x + N / 128)`. -/
private lemma exists_lock2_template (N R qMax m : ℕ) (q : Fin R → ℕ)
    (hdvd : 128 ∣ N) (hN : 16384 ≤ N)
    (hodd_q : ∀ s, q s % 2 = 1) (hle_q : ∀ s, q s ≤ qMax) (hinj_q : Function.Injective q)
    (hL_cheb : 4 * 2 ^ (R + 2 * m) * (2 * qMax + 1) < N / 16) :
    ∃ Z : Finset ℕ,
      Z ⊆ evenSlot (3 * N) (N / 16) 1 0 ∧
      (∀ S : Finset (Fin R), S.Nonempty →
        (((oddSlot (3 * N) (N / 16) 1 0).filter
            (fun n => 3 * N + qMax ≤ n ∧ ∀ s ∈ S, n - q s ∉ Z)).card : ℝ) <
          ((N / 16 : ℕ) : ℝ) / (2 : ℝ) ^ S.card + ((N / 16 : ℕ) : ℝ) / (2 : ℝ) ^ m) ∧
      (∀ (B₀ C₂ Bmid Ccore Cerr : Finset ℕ) (x : ℕ),
        B₀ ⊆ Finset.range (4 * N) → C₂ ⊆ Finset.range (4 * N) →
        Bmid ⊆ Finset.range (4 * N) → Cerr ⊆ Finset.range (4 * N) →
        x < 2 * N → Ccore ⊆ Finset.Ico x (x + N / 128) →
        B₀.card ≤ N / 2 ^ deltaLock2 → C₂.card ≤ N / 2 ^ deltaLock2 →
        Bmid.card ≤ N / 2 ^ deltaLock2 → Cerr.card ≤ N / 2 ^ deltaLock2 →
        N / 2 ^ deltaLock2 <
          (symmDiff Z
            ((finSumset B₀ C₂ ∪ finSumset Bmid (Ccore ∪ Cerr)) ∩
              evenSlot (3 * N) (N / 16) 1 0)).card) := by
  let E₀ := evenSlot (3 * N) (N / 16) 1 0
  set K := E₀.card
  have hK_low : N / 32 ≤ K := by
    have := card_evenSlot_ge (3 * N) (N / 16) 1 0 le_rfl rfl (by omega)
    have hdiv : N / 16 / 2 = N / 32 := by omega
    rwa [mul_one, hdiv] at this
  have hK_ge : 512 ≤ K := by omega
  have hN_eq : N = 32 * (N / 32) := by omega
  let U := Finset.range (4 * N)
  let r := N / 2 ^ deltaLock2
  let small := U.powerset.filter fun S => S.card ≤ r
  have hr_aux : ∀ a b : ℕ, a ≤ b → N / 2 ^ b ≤ U.card / 2 ^ a := fun a b hab => by
    rw [Finset.card_range]
    exact (Nat.div_le_div_left (Nat.pow_le_pow_right (Nat.succ_pos 1) hab)
      (Nat.two_pow_pos a)).trans (Nat.div_le_div_right (Nat.le_mul_of_pos_left N (by omega)))
  have hr_U : r ≤ U.card / 2 ^ (2 * 2048 + 4) :=
    hr_aux (2 * 2048 + 4) deltaLock2 (by unfold deltaLock2; omega)
  have hsmall : (small.card : ℝ) ≤ 4 * (2 : ℝ) ^ (K / 16) := by
    have h1 := card_powerset_card_le U (by omega : 1 ≤ 2048) hr_U
    have hdiv : U.card / 2048 ≤ K / 16 := by rw [Finset.card_range]; omega
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hdiv)
      (by norm_num))
  let cores : Finset (Finset ℕ) :=
    (Finset.range (2 * N)).biUnion fun x => (Finset.Ico x (x + N / 128)).powerset
  have hcores : (cores.card : ℝ) ≤ (2 : ℝ) ^ (K / 16) * (2 : ℝ) ^ (K / 4) := by
    have h2 : 64 * K ≤ 2 ^ (K / 16) := by
      set t := K / 16
      have ht : 32 ≤ t := by omega
      have hk : 64 * K ≤ 1024 * (t + 1) := by omega
      have hstep : ∀ u : ℕ, 32 ≤ u → 1024 * (u + 1) ≤ 2 ^ u := by
        intro u hu
        induction u with
        | zero => omega
        | succ u ih =>
          by_cases h32 : u < 32
          · have : u = 31 := by omega
            subst this; norm_num
          · have ih' := ih (by omega)
            rw [pow_succ]; omega
      exact hk.trans (hstep t ht)
    have h2N : ((2 * N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (K / 16) := by
      have h1 : 2 * N ≤ 64 * K := by omega
      exact_mod_cast h1.trans h2
    have hN128 : N / 128 ≤ K / 4 := by omega
    calc (cores.card : ℝ)
        ≤ ((∑ x ∈ Finset.range (2 * N),
            (Finset.Ico x (x + N / 128)).powerset.card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ((2 * N : ℕ) : ℝ) * (2 : ℝ) ^ (N / 128) := by
          simp [Finset.card_powerset, Nat.card_Ico]
      _ ≤ (2 : ℝ) ^ (K / 16) * (2 : ℝ) ^ (K / 4) :=
          mul_le_mul h2N (pow_le_pow_right₀ (by norm_num) hN128)
            (by positivity) (by positivity)
  let ball (T : Finset ℕ) : Finset (Finset ℕ) :=
    E₀.powerset.filter fun Z => (symmDiff Z T).card ≤ r
  have hr_K : r ≤ K / 2 ^ (2 * 8 + 4) := by
    have h1 : 32 * 2 ^ 20 ≤ 2 ^ deltaLock2 := by
      calc 32 * 2 ^ 20 = 2 ^ 25 := by norm_num
        _ ≤ 2 ^ deltaLock2 := Nat.pow_le_pow_right (by omega) (by unfold deltaLock2; omega)
    refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
    have hmul : r * (32 * 2 ^ 20) ≤ 32 * K :=
      ((Nat.mul_le_mul_left r h1).trans (Nat.div_mul_le_self N (2 ^ deltaLock2))).trans
        (by omega)
    have hmul' : r * 2 ^ 20 * 32 ≤ K * 32 := by linarith
    exact Nat.le_of_mul_le_mul_right hmul' (by omega)
  have hball : ∀ T : Finset ℕ, T ⊆ E₀ → ((ball T).card : ℝ) ≤ 4 * (2 : ℝ) ^ (K / 8) := by
    intro T hT
    have hinj : (ball T).card ≤ (E₀.powerset.filter fun D => D.card ≤ r).card := by
      refine Finset.card_le_card_of_injOn (fun Z => symmDiff Z T) (fun Z hZ => ?_)
        (fun Z₁ _ Z₂ _ heq => ?_)
      · rcases Finset.mem_filter.mp hZ with ⟨hZE, hc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun y hy => ?_, hc⟩
        rcases Finset.mem_symmDiff.mp hy with ⟨hyZ, _⟩ | ⟨hyT, _⟩
        · exact Finset.mem_powerset.mp hZE hyZ
        · exact hT hyT
      · exact symmDiff_left_inj.mp heq
    exact (by exact_mod_cast hinj : ((ball T).card : ℝ) ≤ _).trans
      (card_powerset_card_le E₀ (by omega : 1 ≤ 8) hr_K)
  let idx := small ×ˢ small ×ˢ small ×ˢ small ×ˢ cores
  let badNo : Finset (Finset ℕ) := idx.biUnion fun t =>
    ball ((finSumset t.1 t.2.1 ∪ finSumset t.2.2.1 (t.2.2.2.2 ∪ t.2.2.2.1)) ∩ E₀)
  have hbadNo_lt : (badNo.card : ℝ) < (2 : ℝ) ^ K / 4 := by
    have hidx : (idx.card : ℝ) ≤
        (2 : ℝ) ^ (4 * (K / 16) + K / 16 + K / 4 + 8) := by
      have hsc_nn : (0 : ℝ) ≤ (small.card : ℝ) := Nat.cast_nonneg _
      have hs2 : (small.card : ℝ) ^ 2 ≤ (4 * (2 : ℝ) ^ (K / 16)) ^ 2 :=
        pow_le_pow_left₀ hsc_nn hsmall 2
      have hs4 : (small.card : ℝ) ^ 4 ≤ (4 * (2 : ℝ) ^ (K / 16)) ^ 4 :=
        pow_le_pow_left₀ hsc_nn hsmall 4
      have _ := hs2
      calc (idx.card : ℝ)
          = (small.card : ℝ) ^ 4 * (cores.card : ℝ) := by
            simp only [idx, Finset.card_product, Nat.cast_mul]; ring
        _ ≤ (4 * (2 : ℝ) ^ (K / 16)) ^ 4 * ((2 : ℝ) ^ (K / 16) * (2 : ℝ) ^ (K / 4)) :=
            mul_le_mul hs4 hcores (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (4 * (K / 16) + K / 16 + K / 4 + 8) := by
            have h4eq : (4 : ℝ) ^ 4 = (2 : ℝ) ^ 8 := by norm_num
            rw [mul_pow, h4eq, ← pow_mul, mul_comm (K / 16) 4]
            simp only [pow_add]; ring
    have hexp : 4 * (K / 16) + K / 16 + K / 4 + K / 8 + 12 < K := by omega
    calc (badNo.card : ℝ)
        ≤ ((∑ t ∈ idx, (ball ((finSumset t.1 t.2.1 ∪
            finSumset t.2.2.1 (t.2.2.2.2 ∪ t.2.2.2.1)) ∩ E₀)).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ = ∑ t ∈ idx, ((ball ((finSumset t.1 t.2.1 ∪
            finSumset t.2.2.1 (t.2.2.2.2 ∪ t.2.2.2.1)) ∩ E₀)).card : ℝ) := Nat.cast_sum _ _
      _ ≤ ∑ _t ∈ idx, 4 * (2 : ℝ) ^ (K / 8) :=
          Finset.sum_le_sum fun _ _ => hball _ Finset.inter_subset_right
      _ = (idx.card : ℝ) * (4 * (2 : ℝ) ^ (K / 8)) := by simp
      _ ≤ (2 : ℝ) ^ (4 * (K / 16) + K / 16 + K / 4 + 8) * (4 * (2 : ℝ) ^ (K / 8)) :=
          mul_le_mul_of_nonneg_right hidx (by positivity)
      _ = (2 : ℝ) ^ (4 * (K / 16) + K / 16 + K / 4 + K / 8 + 12) / 4 := by
          have h16 : (2 : ℝ) ^ 12 = 16 * (2 : ℝ) ^ 8 := by norm_num
          simp only [pow_add]; rw [h16]; ring
      _ < (2 : ℝ) ^ K / 4 :=
          div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hexp) (by norm_num)
  have hbadYes_lt := card_chebyshev_bad_lt (3 * N) (N / 16) 1 0 R qMax m q
    hodd_q hle_q hinj_q hL_cheb
  dsimp only at hbadYes_lt
  set badYes := (Finset.univ.filter fun S : Finset (Fin R) =>
      S.Nonempty ∧ ∀ s ∈ S, q s % 1 = 0).biUnion fun S =>
    E₀.powerset.filter fun Z =>
      ((N / 16 : ℕ) : ℝ) / (2 : ℝ) ^ S.card + ((N / 16 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤
        ((((oddSlot (3 * N) (N / 16) 1 0).filter fun n => 3 * N + qMax ≤ n).filter
          fun n => ∀ s ∈ S, n - q s ∉ Z).card : ℝ)
  have hsub_u : badYes ∪ badNo ⊆ E₀.powerset := by
    refine Finset.union_subset (fun Z hZ => ?_) (fun Z hZ => ?_)
    · rcases Finset.mem_biUnion.mp hZ with ⟨_, _, hZf⟩; exact (Finset.mem_filter.mp hZf).1
    · rcases Finset.mem_biUnion.mp hZ with ⟨_, _, hZf⟩; exact (Finset.mem_filter.mp hZf).1
  have hunion_lt : (badYes ∪ badNo).card < E₀.powerset.card := by
    have h1 : ((badYes ∪ badNo).card : ℝ) ≤ (badYes.card : ℝ) + (badNo.card : ℝ) := by
      exact_mod_cast Finset.card_union_le badYes badNo
    have h2 : (E₀.powerset.card : ℝ) = (2 : ℝ) ^ K := by
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    have hlt : ((badYes ∪ badNo).card : ℝ) < (E₀.powerset.card : ℝ) := by linarith
    exact_mod_cast hlt
  have hne : (E₀.powerset \ (badYes ∪ badNo)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hsub_u]; omega)
  rcases hne with ⟨Z, hZ⟩
  rcases Finset.mem_sdiff.mp hZ with ⟨hZE, hZnot⟩
  refine ⟨Z, Finset.mem_powerset.mp hZE, ?_, ?_⟩
  · intro S hSne
    by_contra hge
    push Not at hge
    refine hZnot (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSne, fun s _ => Nat.mod_one _⟩,
        Finset.mem_filter.mpr ⟨hZE, ?_⟩⟩))
    rwa [Finset.filter_filter]
  · intro B₀ C₂ Bmid Ccore Cerr x hB₀ hC₂ hBm hCe hx hCc hcB₀ hcC₂ hcBm hcCe
    by_contra hle
    push Not at hle
    have hmem_core : Ccore ∈ cores :=
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_range.mpr hx, Finset.mem_powerset.mpr hCc⟩
    refine hZnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(B₀, C₂, Bmid, Cerr, Ccore),
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB₀, hcB₀⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC₂, hcC₂⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBm, hcBm⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCe, hcCe⟩,
          hmem_core⟩⟩⟩⟩,
        Finset.mem_filter.mpr ⟨hZE, hle⟩⟩))

/-! ## Section 4: Golomb-ruler `{1, 3, 7, 12}` isolation and gadget extraction -/

/-- Union of the four active sub-windows `[N, 129 N / 128)`, `[3 N, 49 N / 16)`,
`[7 N, 29 N / 4)`, `[12 N, 49 N / 4)` inside `[N, 16 N)`. -/
private def inActiveWindows (N n : ℕ) : Prop :=
  (N ≤ n ∧ n < N + N / 128) ∨
  (3 * N ≤ n ∧ n < 3 * N + N / 16) ∨
  (7 * N ≤ n ∧ n < 7 * N + N / 4) ∨
  (12 * N ≤ n ∧ n < 12 * N + N / 4)

/-- Unified error exponent ensuring both locks trigger and all empty-gap bounds hold. -/
private def lockErrExp : ℕ :=
  deltaExp 1 + deltaLock2 + 16

private lemma card_filter_le_diff {A B C : Set ℕ} {N : ℕ}
    [DecidablePred (· ∈ symmDiff A (Sumset B C))]
    {S : Finset ℕ} (hS : ∀ n ∈ S, n < 16 * N ∧ n ∈ symmDiff A (Sumset B C)) :
    S.card ≤ ((Finset.range (16 * N)).filter (· ∈ symmDiff A (Sumset B C))).card :=
  Finset.card_le_card fun n hn =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hS n hn).1, (hS n hn).2⟩

private lemma card_shift_in_gap {A B C : Set ℕ} {N x : ℕ} (hx : x ∈ B)
    {S : Finset ℕ} (hSC : (S : Set ℕ) ⊆ C)
    (hgap : ∀ y ∈ S, x + y < 16 * N ∧ x + y ∉ A) :
    S.card ≤ (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard := by
  classical
  rw [ncard_inter_Iic_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun y => x + y) (fun y hy => ?_)
    (fun y₁ _ y₂ _ h => Nat.add_left_cancel h)
  rcases hgap y hy with ⟨hlt, hnotA⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_lt hlt)), ?_⟩
  exact Or.inr ⟨⟨x, hx, y, hSC hy, rfl⟩, hnotA⟩

/-- One-sided Golomb-ruler `{1, 3, 7, 12}` isolation: if `C` is dense on `[0, N + N / 128)`,
then the second lock forces `C` to be dense on `[23 N / 8, 49 N / 16)` as well, which clears
`B` completely from `[N / 8, 51 N / 4)` and bounds `|B ∩ [0, N / 8)| ≤ 13 * N_prev + |D|`. -/
private lemma golomb_isolate_left {A B C : Set ℕ} {N Nprev : ℕ} {Z₂ : Finset ℕ}
    (hdvd : 128 ∣ N)
    (hN_big : 2 ^ (lockErrExp + 8) ≤ N)
    (hprev : 13 * Nprev ≤ N / 2 ^ lockErrExp)
    (hA_low : ∀ n < N, n ∈ A → n < 13 * Nprev)
    (hA_mid : ∀ n, N ≤ n → n < 16 * N → n ∈ A → inActiveWindows N n)
    (hZ₂_sub : Z₂ ⊆ evenSlot (3 * N) (N / 16) 1 0)
    (hA_lock2 : ∀ n ∈ evenSlot (3 * N) (N / 16) 1 0, n ∈ A ↔ n ∈ Z₂)
    (hZ₂_rig : ∀ (B₀ C₂ Bmid Ccore Cerr : Finset ℕ) (x : ℕ),
      B₀ ⊆ Finset.range (4 * N) → C₂ ⊆ Finset.range (4 * N) →
      Bmid ⊆ Finset.range (4 * N) → Cerr ⊆ Finset.range (4 * N) →
      x < 2 * N → Ccore ⊆ Finset.Ico x (x + N / 128) →
      B₀.card ≤ N / 2 ^ deltaLock2 → C₂.card ≤ N / 2 ^ deltaLock2 →
      Bmid.card ≤ N / 2 ^ deltaLock2 → Cerr.card ≤ N / 2 ^ deltaLock2 →
      N / 2 ^ deltaLock2 <
        (symmDiff Z₂
          ((finSumset B₀ C₂ ∪ finSumset Bmid (Ccore ∪ Cerr)) ∩
            evenSlot (3 * N) (N / 16) 1 0)).card)
    {bmin cmin : ℕ} (hbmin : bmin ∈ B) (hcmin : cmin ∈ C)
    (hbmin_lt : bmin < N / 256) (hcmin_lt : cmin < N / 256)
    (hD : (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard ≤ N / 2 ^ lockErrExp)
    (hC_dense : N / 2 ^ deltaExp 1 < (C ∩ Set.Iio (N + N / 128)).ncard) :
    (∀ b ∈ B, N / 8 ≤ b → b < 51 * (N / 4) → False) ∧
      (B ∩ Set.Iio (N / 8)).ncard ≤
        13 * Nprev + (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard := by
  classical
  set Dcard := (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard
  have hD_lt_d1 : 13 * Nprev + Dcard < N / 2 ^ (deltaExp 1 + 2) := by
    have hpow : 2 ^ (deltaExp 1 + 4) ≤ 2 ^ lockErrExp :=
      Nat.pow_le_pow_right (by omega) (by unfold lockErrExp; omega)
    have h16 : 16 * (N / 2 ^ lockErrExp) ≤ N / 2 ^ (deltaExp 1 + 2) := by
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
      have h1 : 16 * 2 ^ (deltaExp 1 + 2) ≤ 2 ^ lockErrExp := by
        calc 16 * 2 ^ (deltaExp 1 + 2) = 2 ^ (deltaExp 1 + 6) := by rw [pow_add, pow_add]; ring
          _ ≤ 2 ^ lockErrExp := Nat.pow_le_pow_right (by omega) (by unfold lockErrExp; omega)
      calc 16 * (N / 2 ^ lockErrExp) * 2 ^ (deltaExp 1 + 2)
          = (N / 2 ^ lockErrExp) * (16 * 2 ^ (deltaExp 1 + 2)) := by ring
        _ ≤ (N / 2 ^ lockErrExp) * 2 ^ lockErrExp := Nat.mul_le_mul_left _ h1
        _ ≤ N := Nat.div_mul_le_self _ _
    have _ := hpow
    have hpos : 1 ≤ N / 2 ^ lockErrExp := by
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
      rw [one_mul]
      exact (Nat.pow_le_pow_right (by omega) (Nat.le_add_right lockErrExp 8)).trans hN_big
    omega
  have hD_lt_d2 : 13 * Nprev + Dcard ≤ N / 2 ^ deltaLock2 := by
    have h4 : 4 * (N / 2 ^ lockErrExp) ≤ N / 2 ^ deltaLock2 := by
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
      have h1 : 4 * 2 ^ deltaLock2 ≤ 2 ^ lockErrExp := by
        calc 4 * 2 ^ deltaLock2 = 2 ^ (deltaLock2 + 2) := by rw [pow_add]; ring
          _ ≤ 2 ^ lockErrExp := Nat.pow_le_pow_right (by omega) (by unfold lockErrExp; omega)
      calc 4 * (N / 2 ^ lockErrExp) * 2 ^ deltaLock2
          = (N / 2 ^ lockErrExp) * (4 * 2 ^ deltaLock2) := by ring
        _ ≤ (N / 2 ^ lockErrExp) * 2 ^ lockErrExp := Nat.mul_le_mul_left _ h1
        _ ≤ N := Nat.div_mul_le_self _ _
    omega
  have hprev_lt : 13 * Nprev < N / 256 := by
    have h512 : 512 ≤ 2 ^ lockErrExp := by
      calc 512 = 2 ^ 9 := by norm_num
        _ ≤ 2 ^ lockErrExp :=
            Nat.pow_le_pow_right (by omega) (by unfold lockErrExp deltaLock2; omega)
    have h1 : 2 * (N / 2 ^ lockErrExp) ≤ N / 256 := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      calc 2 * (N / 2 ^ lockErrExp) * 256
          = (N / 2 ^ lockErrExp) * 512 := by ring
        _ ≤ (N / 2 ^ lockErrExp) * 2 ^ lockErrExp := Nat.mul_le_mul_left _ h512
        _ ≤ N := Nat.div_mul_le_self _ _
    have h2 : 1 ≤ N / 256 := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      calc 1 * 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ (lockErrExp + 8) :=
            Nat.pow_le_pow_right (by omega) (by unfold lockErrExp deltaLock2; omega)
        _ ≤ N := hN_big
    omega
  -- Bound |B ∩ [0, N / 8)| and |C ∩ [0, 127 N / 128)| by 13 * Nprev + Dcard.
  have hB0_card : ((Finset.range (N / 8)).filter (· ∈ B)).card ≤ 13 * Nprev + Dcard := by
    let S := (Finset.range (N / 8)).filter (· ∈ B)
    let S₁ := S.filter fun x => x < 13 * Nprev
    let S₂ := S.filter fun x => 13 * Nprev ≤ x
    have hsplit : S.card = S₁.card + S₂.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => if hlt : x < 13 * Nprev then Or.inl ⟨h, hlt⟩ else Or.inr ⟨h, by omega⟩,
        fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hS₁ : S₁.card ≤ 13 * Nprev :=
      (Finset.card_le_card fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2).trans
        (Finset.card_range _).le
    have hcomm : Sumset B C = Sumset C B := by
      ext k; constructor <;> (rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Nat.add_comm v u⟩)
    have hS₂ : S₂.card ≤ Dcard := by
      have hDc : Dcard = (symmDiff A (Sumset C B) ∩ Set.Iic (16 * N)).ncard := by
        simp only [Dcard, hcomm]
      rw [hDc]
      refine card_shift_in_gap hcmin
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2) fun x hx => ?_
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxge⟩
      have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hxS).1
      exact ⟨by omega, fun hA => by have := hA_low _ (by omega) hA; omega⟩
    exact hsplit.le.trans (Nat.add_le_add hS₁ hS₂)
  have hC0_card :
      ((Finset.range (127 * (N / 128))).filter (· ∈ C)).card ≤ 13 * Nprev + Dcard := by
    let S := (Finset.range (127 * (N / 128))).filter (· ∈ C)
    let S₁ := S.filter fun x => x < 13 * Nprev
    let S₂ := S.filter fun x => 13 * Nprev ≤ x
    have hsplit : S.card = S₁.card + S₂.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
      congr 1; ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => if hlt : x < 13 * Nprev then Or.inl ⟨h, hlt⟩ else Or.inr ⟨h, by omega⟩,
        fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
    have hS₁ : S₁.card ≤ 13 * Nprev :=
      (Finset.card_le_card fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2).trans
        (Finset.card_range _).le
    have hS₂ : S₂.card ≤ Dcard := by
      refine card_shift_in_gap hbmin
        (fun x hx => (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2) fun x hx => ?_
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxge⟩
      have hxlt := Finset.mem_range.mp (Finset.mem_filter.mp hxS).1
      exact ⟨by omega, fun hA => by have := hA_low _ (by omega) hA; omega⟩
    exact hsplit.le.trans (Nat.add_le_add hS₁ hS₂)
  have hB0_ncard : (B ∩ Set.Iio (N / 8)).ncard ≤ 13 * Nprev + Dcard := by
    have heq : B ∩ Set.Iio (N / 8) = ↑((Finset.range (N / 8)).filter (· ∈ B)) := by
      ext x; simp [Set.mem_Iio, and_comm]
    rw [heq, Set.ncard_coe_finset]; exact hB0_card
  -- C₁ = C ∩ [127 N / 128, 129 N / 128) has size > Dcard.
  let C₁ : Finset ℕ := (Finset.Ico (127 * (N / 128)) (N + N / 128)).filter (· ∈ C)
  have hC₁_gt : Dcard < C₁.card := by
    have htot : (C ∩ Set.Iio (N + N / 128)).ncard =
        ((Finset.range (127 * (N / 128))).filter (· ∈ C)).card + C₁.card := by
      have heq : C ∩ Set.Iio (N + N / 128) =
          ↑(((Finset.range (127 * (N / 128))).filter (· ∈ C)) ∪ C₁) := by
        ext x
        simp only [C₁, Set.mem_inter_iff, Set.mem_Iio, Finset.mem_coe, Finset.mem_union,
          Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨hxC, hxlt⟩
          by_cases h : x < 127 * (N / 128)
          · exact Or.inl ⟨h, hxC⟩
          · exact Or.inr ⟨⟨by omega, hxlt⟩, hxC⟩
        · rintro (⟨h, hxC⟩ | ⟨⟨_, h⟩, hxC⟩) <;> exact ⟨hxC, by omega⟩
      rw [heq, Set.ncard_coe_finset, Finset.card_union_of_disjoint]
      refine Finset.disjoint_left.mpr fun x hx1 hx2 => ?_
      have := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1).1
      omega
    have hd1_4 : 4 * (N / 2 ^ (deltaExp 1 + 2)) ≤ N / 2 ^ deltaExp 1 := by
      rw [pow_add, ← Nat.div_div_eq_div_mul]
      change 4 * (N / 2 ^ deltaExp 1 / 4) ≤ N / 2 ^ deltaExp 1
      omega
    omega
  have hno_gap_C₁ : ∀ b ∈ B,
      (∀ c ∈ C₁, b + c < 16 * N ∧ ¬ inActiveWindows N (b + c) ∧ N ≤ b + c) → False := by
    intro b hb hgap
    have hle : C₁.card ≤ Dcard :=
      card_shift_in_gap hb (fun c hc => (Finset.mem_filter.mp hc).2) fun c hc => by
        rcases hgap c hc with ⟨hlt, hnotW, hge⟩
        exact ⟨hlt, fun hA => hnotW (hA_mid _ hge hlt hA)⟩
    omega
  -- Step A: any b ∈ B ∩ [0, 3 N + N / 16) lies in [0, N / 8) ∪ [255 N / 128, 265 N / 128).
  have hB_low3 : ∀ b ∈ B, b < 3 * N + N / 16 →
      b < N / 8 ∨ (255 * (N / 128) ≤ b ∧ b < 265 * (N / 128)) := by
    intro b hb hblt
    by_contra hnot
    refine hno_gap_C₁ b hb fun c hc => ?_
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1 with ⟨hclo, hchi⟩
    refine ⟨by omega, ?_, by omega⟩
    unfold inActiveWindows; omega
  -- Apply second lock rigidity to deduce |C₂| > N / 2 ^ deltaLock2 > Dcard.
  let B₀ : Finset ℕ := (Finset.range (N / 8)).filter (· ∈ B)
  let Bmid : Finset ℕ := (Finset.Ico (255 * (N / 128)) (265 * (N / 128))).filter (· ∈ B)
  let C₂ : Finset ℕ := (Finset.Ico (23 * (N / 8)) (3 * N + N / 16)).filter (· ∈ C)
  let Cmid : Finset ℕ := (Finset.Ico (119 * (N / 128)) (137 * (N / 128))).filter (· ∈ C)
  let Ccore : Finset ℕ := Cmid ∩ Finset.Ico (N - bmin) (N - bmin + N / 128)
  let Cerr : Finset ℕ := Cmid \ Finset.Ico (N - bmin) (N - bmin + N / 128)
  have hBmid_card : Bmid.card ≤ Dcard := by
    have hcomm : Sumset B C = Sumset C B := by
      ext k; constructor <;> (rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Nat.add_comm v u⟩)
    have hDc : Dcard = (symmDiff A (Sumset C B) ∩ Set.Iic (16 * N)).ncard := by
      simp only [Dcard, hcomm]
    rw [hDc]
    refine card_shift_in_gap hcmin (fun b hb => (Finset.mem_filter.mp hb).2) fun b hb => ?_
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1 with ⟨h1, h2⟩
    refine ⟨by omega, fun hA => ?_⟩
    have hW := hA_mid (cmin + b) (by omega) (by omega) hA
    unfold inActiveWindows at hW; omega
  have hCerr_card : Cerr.card ≤ Dcard := by
    refine card_shift_in_gap hbmin
      (fun c hc => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hc).1).2) fun c hc => ?_
    rcases Finset.mem_sdiff.mp hc with ⟨hcm, hnotI⟩
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hcm).1 with ⟨h1, h2⟩
    rw [Finset.mem_Ico] at hnotI
    refine ⟨by omega, fun hA => ?_⟩
    by_cases hltN : bmin + c < N
    · have := hA_low _ hltN hA; omega
    · have hW := hA_mid (bmin + c) (by omega) (by omega) hA
      unfold inActiveWindows at hW; omega
  have hsum_lock2 : ∀ n ∈ evenSlot (3 * N) (N / 16) 1 0,
      n ∈ Sumset B C ↔ n ∈ finSumset B₀ C₂ ∪ finSumset Bmid (Ccore ∪ Cerr) := by
    intro n hn
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1 with ⟨hnlo, hnhi⟩
    have hCmid_eq : Ccore ∪ Cerr = Cmid := by
      ext x
      simp only [Ccore, Cerr, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [hCmid_eq, Finset.mem_union, mem_finSumset, mem_finSumset]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      rcases hB_low3 b hb (by omega) with hbl | ⟨hbm1, hbm2⟩
      · exact Or.inl ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbl, hb⟩,
          c, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩, rfl⟩
      · exact Or.inr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hbm1, hbm2⟩, hb⟩,
          c, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hc⟩, rfl⟩
    · rintro (⟨b, hb, c, hc, rfl⟩ | ⟨b, hb, c, hc, rfl⟩) <;>
        exact ⟨b, (Finset.mem_filter.mp hb).2, c, (Finset.mem_filter.mp hc).2, rfl⟩
  have hsym_le : (symmDiff Z₂ ((finSumset B₀ C₂ ∪ finSumset Bmid (Ccore ∪ Cerr)) ∩
      evenSlot (3 * N) (N / 16) 1 0)).card ≤ Dcard := by
    change _ ≤ (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard
    rw [ncard_inter_Iic_eq_card_filter]
    refine Finset.card_le_card fun n hn => ?_
    have hnE : n ∈ evenSlot (3 * N) (N / 16) 1 0 := by
      rcases Finset.mem_symmDiff.mp hn with ⟨hnZ, _⟩ | ⟨hnI, _⟩
      · exact hZ₂_sub hnZ
      · exact Finset.inter_subset_right hnI
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnE).1).2; omega), ?_⟩
    have h1 := hA_lock2 n hnE
    have h2 := hsum_lock2 n hnE
    have h3 := Finset.mem_symmDiff.mp hn
    simp only [Finset.mem_inter, Set.mem_symmDiff] at h3 ⊢
    tauto
  have hC₂_gt : Dcard < C₂.card := by
    by_contra hle
    push Not at hle
    have hrig := hZ₂_rig B₀ C₂ Bmid Ccore Cerr (N - bmin)
      (fun x hx => Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega))
      (fun x hx => Finset.mem_range.mpr (by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2; omega))
      (fun x hx => Finset.mem_range.mpr (by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2; omega))
      (fun x hx => Finset.mem_range.mpr (by
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).2; omega))
      (by omega) Finset.inter_subset_right
      (hB0_card.trans hD_lt_d2) (hle.trans (by omega))
      (hBmid_card.trans (by omega)) (hCerr_card.trans (by omega))
    omega
  -- Step B: Golomb-ruler {1, 3, 7, 12} clears ALL b ∈ B ∩ [N / 8, 51 N / 4)!
  refine ⟨fun b hb hblo hbhi => ?_, hB0_ncard⟩
  by_cases hhit1 :
      (255 * (N / 128) ≤ b ∧ b < 265 * (N / 128)) ∨
      (767 * (N / 128) ≤ b ∧ b < 801 * (N / 128)) ∨
      (1407 * (N / 128) ≤ b ∧ b < 1441 * (N / 128))
  · -- For all three islands, b + C₂ lands strictly inside an empty gap of [N, 16 N)!
    have hle : C₂.card ≤ Dcard :=
      card_shift_in_gap hb (fun c hc => (Finset.mem_filter.mp hc).2) fun c hc => by
        rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1 with ⟨h1, h2⟩
        refine ⟨by omega, fun hA => ?_⟩
        have hW := hA_mid (b + c) (by omega) (by omega) hA
        unfold inActiveWindows at hW; omega
    omega
  · -- Outside the three islands, b + C₁ lands strictly inside an empty gap of [N, 16 N)!
    refine hno_gap_C₁ b hb fun c hc => ?_
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hc).1 with ⟨h1, h2⟩
    refine ⟨by omega, ?_, by omega⟩
    unfold inActiveWindows; omega

/-- Full symmetric Golomb-ruler `{1, 3, 7, 12}` isolation lemma: whenever `|D ∩ [0, 16 N]|` and
`13 * N_prev` are at most `N / 2 ^ lockErrExp`, either `B` or `C` is completely absent from
`[N / 8, 51 N / 4)` and has at most `13 * N_prev + N / 2 ^ lockErrExp` elements below `N / 8`. -/
private lemma golomb_isolate_either {A B C : Set ℕ} {N Nprev : ℕ} {Z₁ Z₂ : Finset ℕ}
    (hdvd : 128 ∣ N)
    (hN_big : 2 ^ (lockErrExp + 8) ≤ N)
    (hprev : 13 * Nprev ≤ N / 2 ^ lockErrExp)
    (hA_low : ∀ n < N, n ∈ A → n < 13 * Nprev)
    (hA_mid : ∀ n, N ≤ n → n < 16 * N → n ∈ A → inActiveWindows N n)
    (hZ₁_sub : Z₁ ⊆ evenSlot N (N / 128) 1 0)
    (hA_lock1 : ∀ n ∈ evenSlot N (N / 128) 1 0, n ∈ A ↔ n ∈ Z₁)
    (hZ₁_rig : ∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * N) → Q ⊆ Finset.range (16 * N) →
      P.card ≤ N / 2 ^ deltaExp 1 → Q.card ≤ N / 2 ^ deltaExp 1 →
      N / 2 ^ epsExp 1 < (symmDiff Z₁ (finSumset P Q ∩ evenSlot N (N / 128) 1 0)).card)
    (hZ₂_sub : Z₂ ⊆ evenSlot (3 * N) (N / 16) 1 0)
    (hA_lock2 : ∀ n ∈ evenSlot (3 * N) (N / 16) 1 0, n ∈ A ↔ n ∈ Z₂)
    (hZ₂_rig : ∀ (B₀ C₂ Bmid Ccore Cerr : Finset ℕ) (x : ℕ),
      B₀ ⊆ Finset.range (4 * N) → C₂ ⊆ Finset.range (4 * N) →
      Bmid ⊆ Finset.range (4 * N) → Cerr ⊆ Finset.range (4 * N) →
      x < 2 * N → Ccore ⊆ Finset.Ico x (x + N / 128) →
      B₀.card ≤ N / 2 ^ deltaLock2 → C₂.card ≤ N / 2 ^ deltaLock2 →
      Bmid.card ≤ N / 2 ^ deltaLock2 → Cerr.card ≤ N / 2 ^ deltaLock2 →
      N / 2 ^ deltaLock2 <
        (symmDiff Z₂
          ((finSumset B₀ C₂ ∪ finSumset Bmid (Ccore ∪ Cerr)) ∩
            evenSlot (3 * N) (N / 16) 1 0)).card)
    {bmin cmin : ℕ} (hbmin : bmin ∈ B) (hcmin : cmin ∈ C)
    (hbmin_lt : bmin < N / 256) (hcmin_lt : cmin < N / 256)
    (hD : (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard ≤ N / 2 ^ lockErrExp) :
    ((∀ b ∈ B, N / 8 ≤ b → b < 51 * (N / 4) → False) ∧
      (B ∩ Set.Iio (N / 8)).ncard ≤
        13 * Nprev + (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard) ∨
    ((∀ c ∈ C, N / 8 ≤ c → c < 51 * (N / 4) → False) ∧
      (C ∩ Set.Iio (N / 8)).ncard ≤
        13 * Nprev + (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard) := by
  classical
  have _ := hZ₂_sub
  -- Either B or C has > N / 2 ^ deltaExp 1 elements in [0, N + N / 128).
  have hdense : N / 2 ^ deltaExp 1 < (C ∩ Set.Iio (N + N / 128)).ncard ∨
      N / 2 ^ deltaExp 1 < (B ∩ Set.Iio (N + N / 128)).ncard := by
    by_contra hboth
    push Not at hboth
    let P := (Finset.range (N + N / 128)).filter (· ∈ B)
    let Q := (Finset.range (N + N / 128)).filter (· ∈ C)
    have hPc : P.card = (B ∩ Set.Iio (N + N / 128)).ncard := by
      have : B ∩ Set.Iio (N + N / 128) = (P : Set ℕ) := by ext x; simp [P, Set.mem_Iio, and_comm]
      rw [this, Set.ncard_coe_finset]
    have hQc : Q.card = (C ∩ Set.Iio (N + N / 128)).ncard := by
      have : C ∩ Set.Iio (N + N / 128) = (Q : Set ℕ) := by ext x; simp [Q, Set.mem_Iio, and_comm]
      rw [this, Set.ncard_coe_finset]
    have hrig := hZ₁_rig P Q
      (fun x hx => Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega))
      (fun x hx => Finset.mem_range.mpr (by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega))
      (by omega) (by omega)
    have hle : (symmDiff Z₁ (finSumset P Q ∩ evenSlot N (N / 128) 1 0)).card ≤
        (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard := by
      rw [ncard_inter_Iic_eq_card_filter]
      refine Finset.card_le_card fun n hn => ?_
      have hnE : n ∈ evenSlot N (N / 128) 1 0 := by
        rcases Finset.mem_symmDiff.mp hn with ⟨hnZ, _⟩ | ⟨hnI, _⟩
        · exact hZ₁_sub hnZ
        · exact Finset.inter_subset_right hnI
      have hntop : n < N + N / 128 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnE).1).2
      have hsum : n ∈ Sumset B C ↔ n ∈ finSumset P Q := by
        rw [mem_finSumset]
        constructor
        · rintro ⟨b, hb, c, hc, rfl⟩
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩,
            c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩, rfl⟩
        · rintro ⟨b, hb, c, hc, rfl⟩
          exact ⟨b, (Finset.mem_filter.mp hb).2, c, (Finset.mem_filter.mp hc).2, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have h1 := hA_lock1 n hnE
      have h3 := Finset.mem_symmDiff.mp hn
      simp only [Finset.mem_inter, Set.mem_symmDiff] at h3 ⊢
      tauto
    have heps : N / 2 ^ lockErrExp ≤ N / 2 ^ epsExp 1 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by omega)
        (by unfold lockErrExp epsExp deltaLock2; omega)) (Nat.two_pow_pos _)
    omega
  rcases hdense with hC | hB
  · exact Or.inl (golomb_isolate_left hdvd hN_big hprev hA_low hA_mid
      (hZ₂_sub := hZ₂_sub) hA_lock2 hZ₂_rig hbmin hcmin hbmin_lt hcmin_lt hD hC)
  · have hcomm : Sumset B C = Sumset C B := by
      ext k; constructor <;> (rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Nat.add_comm v u⟩)
    rw [hcomm] at hD ⊢
    exact Or.inr (golomb_isolate_left hdvd hN_big hprev hA_low hA_mid
      (hZ₂_sub := hZ₂_sub) hA_lock2 hZ₂_rig hcmin hbmin hcmin_lt hbmin_lt hD hB)

/-- Unified extraction lemma for a parity-locked modular window `[a, a + N / 4)` (`a = 7 N` or
`a = 12 N`): if `0 ∈ B`, `bstar ∈ B` (`bstar < N / 64`), `B` is isolated from
`[N / 8, a + N / 4)` with `|B ∩ [0, N / 8)| ≤ N / 2 ^ deltaExp M`, and
`2 * |D| ≤ N / 2 ^ deltaExp M`
with `|D| ≤ N / 2 ^ epsExp M`, then there exist `b' ∈ B` and `y ∈ G` such that
`(bstar + y) % M ∈ G` and `(b' + y) % M = g` (where `g ∈ G` is the locked residue). In particular:
* taking `g = 0` yields `bstar % M ∈ G - G` (property `(B1)`), and
* taking `g = 2 e_j` yields the child-extension witness (property `(B2)`). -/
private lemma extract_from_locked_gadget {A B C : Set ℕ} {N a M g : ℕ} {G Z : Finset ℕ}
    (ha : a = 7 * N ∨ a = 12 * N)
    (hN_pos : 256 ≤ N)
    (hM_pos : 1 ≤ M)
    (hG_sub : ∀ r ∈ G, r < M)
    (hA_collar : ∀ n, a - N / 8 ≤ n → n < a + N / 4 + N / 64 → n ∈ A →
      a ≤ n ∧ n < a + N / 4 ∧ n % M ∈ G)
    (hZ_sub : Z ⊆ evenSlot a (N / 4) M g)
    (hA_slot : ∀ n ∈ evenSlot a (N / 4) M g, n ∈ A ↔ n ∈ Z)
    (hZ_rig : ∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * N) → Q ⊆ Finset.range (16 * N) →
      P.card ≤ N / 2 ^ deltaExp M → Q.card ≤ N / 2 ^ deltaExp M →
      N / 2 ^ epsExp M < (symmDiff Z (finSumset P Q ∩ evenSlot a (N / 4) M g)).card)
    (h0B : 0 ∈ B) {bstar : ℕ} (hbsB : bstar ∈ B) (hbs_lt : bstar < N / 64)
    (hB_gap : ∀ b ∈ B, N / 8 ≤ b → b < a + N / 4 → False)
    (hB_small : (B ∩ Set.Iio (N / 8)).ncard ≤ N / 2 ^ deltaExp M)
    (hD : (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard ≤ N / 2 ^ epsExp M) :
    ∃ b' ∈ B, ∃ y ∈ G, (bstar + y) % M ∈ G ∧ (b' + y) % M = g := by
  classical
  have _ := hG_sub
  by_contra hfail
  push Not at hfail
  let P : Finset ℕ := (Finset.range (N / 8)).filter (· ∈ B)
  let Q : Finset ℕ := (Finset.Ico (a - N / 8) (a + N / 4)).filter fun c =>
    c ∈ C ∧ (c % M ∉ G ∨ (bstar + c) % M ∉ G)
  have hPc : P.card ≤ N / 2 ^ deltaExp M := by
    have : B ∩ Set.Iio (N / 8) = (P : Set ℕ) := by ext x; simp [P, Set.mem_Iio, and_comm]
    rw [this, Set.ncard_coe_finset] at hB_small
    exact hB_small
  have hQc : Q.card ≤ N / 2 ^ deltaExp M := by
    let Q₁ := (Finset.Ico (a - N / 8) (a + N / 4)).filter fun c => c ∈ C ∧ c % M ∉ G
    let Q₂ := (Finset.Ico (a - N / 8) (a + N / 4)).filter fun c => c ∈ C ∧ (bstar + c) % M ∉ G
    have hsub : Q ⊆ Q₁ ∪ Q₂ := fun c hc => by
      rcases Finset.mem_filter.mp hc with ⟨hI, hC, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hC, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hC, h2⟩)
    have hQ₁ : Q₁.card ≤ (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard :=
      card_shift_in_gap h0B (fun c hc => (Finset.mem_filter.mp hc).2.1) fun c hc => by
        rcases Finset.mem_filter.mp hc with ⟨hI, _, hnotG⟩
        rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
        rw [zero_add]
        refine ⟨by rcases ha with rfl | rfl <;> omega, fun hA => ?_⟩
        exact hnotG (hA_collar c h1 (by omega) hA).2.2
    have hQ₂ : Q₂.card ≤ (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard :=
      card_shift_in_gap hbsB (fun c hc => (Finset.mem_filter.mp hc).2.1) fun c hc => by
        rcases Finset.mem_filter.mp hc with ⟨hI, _, hnotG⟩
        rcases Finset.mem_Ico.mp hI with ⟨h1, h2⟩
        refine ⟨by rcases ha with rfl | rfl <;> omega, fun hA => ?_⟩
        exact hnotG (hA_collar (bstar + c) (by omega) (by omega) hA).2.2
    have hcard_le : Q.card ≤ 2 * (N / 2 ^ epsExp M) := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le Q₁ Q₂)
      omega
    have h2 : 2 * (N / 2 ^ epsExp M) ≤ N / 2 ^ deltaExp M := by
      unfold epsExp
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
      calc 2 * (N / 2 ^ (deltaExp M + 4)) * 2 ^ deltaExp M
          ≤ (N / 2 ^ (deltaExp M + 4)) * (16 * 2 ^ deltaExp M) := by
            have : 2 * 2 ^ deltaExp M ≤ 16 * 2 ^ deltaExp M :=
              Nat.mul_le_mul_right _ (by omega)
            calc 2 * (N / 2 ^ (deltaExp M + 4)) * 2 ^ deltaExp M
                = (N / 2 ^ (deltaExp M + 4)) * (2 * 2 ^ deltaExp M) := by ring
              _ ≤ (N / 2 ^ (deltaExp M + 4)) * (16 * 2 ^ deltaExp M) :=
                  Nat.mul_le_mul_left _ this
        _ = (N / 2 ^ (deltaExp M + 4)) * 2 ^ (deltaExp M + 4) := by rw [pow_add]; ring
        _ ≤ N := Nat.div_mul_le_self _ _
    exact hcard_le.trans h2
  have hsum_eq : ∀ n ∈ evenSlot a (N / 4) M g,
      n ∈ Sumset B C ↔ n ∈ finSumset P Q := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hnM, _⟩
    rcases Finset.mem_Ico.mp hnI with ⟨hnlo, hnhi⟩
    rw [mem_finSumset]
    constructor
    · rintro ⟨b, hb, c, hc, rfl⟩
      have hblt : b < N / 8 := by
        by_contra hge; exact hB_gap b hb (by omega) (by omega)
      have hbad : c % M ∉ G ∨ (bstar + c) % M ∉ G := by
        by_contra hgood
        push Not at hgood
        have hbmod : (b + c % M) % M = g := by
          rw [Nat.add_mod_mod, hnM]
        have hbsmod : (bstar + c % M) % M ∈ G := by
          rw [Nat.add_mod_mod]; exact hgood.2
        exact hfail b hb (c % M) hgood.1 hbsmod hbmod
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hblt, hb⟩,
        c, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hc, hbad⟩, rfl⟩
    · rintro ⟨b, hb, c, hc, rfl⟩
      exact ⟨b, (Finset.mem_filter.mp hb).2, c, (Finset.mem_filter.mp hc).2.1, rfl⟩
  have hle : (symmDiff Z (finSumset P Q ∩ evenSlot a (N / 4) M g)).card ≤
      (symmDiff A (Sumset B C) ∩ Set.Iic (16 * N)).ncard := by
    rw [ncard_inter_Iic_eq_card_filter]
    refine Finset.card_le_card fun n hn => ?_
    have hnE : n ∈ evenSlot a (N / 4) M g := by
      rcases Finset.mem_symmDiff.mp hn with ⟨hnZ, _⟩ | ⟨hnI, _⟩
      · exact hZ_sub hnZ
      · exact Finset.inter_subset_right hnI
    have hnhi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnE).1).2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rcases ha with rfl | rfl <;> omega), ?_⟩
    have h1 := hA_slot n hnE
    have h2 := hsum_eq n hnE
    have h3 := Finset.mem_symmDiff.mp hn
    simp only [Finset.mem_inter, Set.mem_symmDiff] at h3 ⊢
    tauto
  have hrig := hZ_rig P Q
    (fun x hx => Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1; omega))
    (fun x hx => Finset.mem_range.mpr (by
      have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
      rcases ha with rfl | rfl <;> omega))
    hPc hQc
  have _ := hM_pos
  omega

/-! ## Section 5: Prime-CRT shift system and algebraic completeness and soundness -/

/-- Decode a node index `j : ℕ` into a finite sequence `List ℕ` (`0 ↦ []`,
`j + 1 ↦ decodeNode (unpair j).1 ++ [(unpair j).2]`). -/
private def decodeNode : ℕ → List ℕ
  | 0 => []
  | j + 1 => decodeNode (Nat.unpair j).1 ++ [(Nat.unpair j).2]
termination_by j => j
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le j)

/-- Parent pointer `parentNode j < j` for every positive node index `j ≥ 1`. -/
private def parentNode (j : ℕ) : ℕ :=
  (Nat.unpair (j - 1)).1

private lemma parentNode_lt {j : ℕ} (hj : 1 ≤ j) : parentNode j < j := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
  simp only [parentNode]
  exact Nat.lt_succ_of_le (Nat.unpair_left_le m)

private lemma decodeNode_pos {j : ℕ} (hj : 1 ≤ j) :
    decodeNode j = decodeNode (parentNode j) ++ [(Nat.unpair (j - 1)).2] := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0) with ⟨m, rfl⟩
  rw [decodeNode]; simp [parentNode]

/-- Positive ancestor set `ancestors k ⊆ {1, ..., k}` of a node `k : ℕ`. -/
private def ancestors : ℕ → Finset ℕ
  | 0 => ∅
  | k + 1 => insert (k + 1) (ancestors (Nat.unpair k).1)
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le k)

private lemma ancestors_zero : ancestors 0 = ∅ := by rw [ancestors]

private lemma ancestors_pos {k : ℕ} (hk : 1 ≤ k) :
    ancestors k = insert k (ancestors (parentNode k)) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
  rw [ancestors]; simp [parentNode]

private lemma mem_ancestors_bounds {k i : ℕ} (hi : i ∈ ancestors k) : 1 ≤ i ∧ i ≤ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [ancestors_zero] at hi; exact absurd hi (Finset.notMem_empty i)
    | succ m =>
      rw [ancestors_pos (Nat.succ_pos m)] at hi
      rcases Finset.mem_insert.mp hi with rfl | hpar
      · exact ⟨Nat.succ_pos m, le_rfl⟩
      · have hlt := parentNode_lt (Nat.succ_pos m)
        rcases ih _ hlt hpar with ⟨h1, h2⟩
        exact ⟨h1, by omega⟩

/-- Ordered ancestor chain `[0, a_1, ..., k]` from the root `0` down to `k`. -/
private def ancestorChain : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => ancestorChain (Nat.unpair k).1 ++ [k + 1]
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_left_le k)

/-- A node `k : ℕ` is `T`-valid if every positive ancestor `i ∈ ancestors k` lies in `T`. -/
private def validNode (T : Set (List ℕ)) (k : ℕ) : Prop :=
  ∀ i ∈ ancestors k, decodeNode i ∈ T

private lemma validNode_zero (T : Set (List ℕ)) : validNode T 0 := by
  intro i hi; rw [ancestors_zero] at hi; exact absurd hi (Finset.notMem_empty i)

private lemma validNode_of_mem_ancestors {T : Set (List ℕ)} {k i : ℕ}
    (hk : validNode T k) (hi : i ∈ ancestors k) : validNode T i := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [ancestors_zero] at hi; exact absurd hi (Finset.notMem_empty i)
    | succ m =>
      rw [ancestors_pos (Nat.succ_pos m)] at hi
      rcases Finset.mem_insert.mp hi with rfl | hpar
      · exact hk
      · refine ih _ (parentNode_lt (Nat.succ_pos m))
          (fun t ht => hk t (by
            rw [ancestors_pos (Nat.succ_pos m)]; exact Finset.mem_insert_of_mem ht))
          hpar

/-- Code of the length-`m` prefix of an infinite path `α : ℕ → ℕ`. -/
private def branchCode (α : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.pair (branchCode α m) (α m) + 1

private lemma branchCode_strictMono (α : ℕ → ℕ) : StrictMono (branchCode α) :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_of_le (Nat.left_le_pair _ _)

private lemma branchCode_pos (α : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : 1 ≤ branchCode α m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨t, rfl⟩
  simp [branchCode]

private lemma parentNode_branchCode_succ (α : ℕ → ℕ) (m : ℕ) :
    parentNode (branchCode α (m + 1)) = branchCode α m := by
  simp [branchCode, parentNode, Nat.unpair_pair]

private lemma decodeNode_branchCode (α : ℕ → ℕ) (m : ℕ) :
    decodeNode (branchCode α m) = (List.range m).map α := by
  induction m with
  | zero => rw [branchCode, decodeNode]; simp
  | succ m ih =>
    rw [decodeNode_pos (branchCode_pos α (Nat.succ_pos m)), parentNode_branchCode_succ, ih,
      List.range_succ, List.map_append]
    simp [branchCode, Nat.unpair_pair]

private lemma ancestors_branchCode (α : ℕ → ℕ) (m : ℕ) :
    ancestors (branchCode α m) = (Finset.Icc 1 m).image (branchCode α) := by
  induction m with
  | zero => simp [branchCode, ancestors_zero]
  | succ m ih =>
    rw [ancestors_pos (branchCode_pos α (Nat.succ_pos m)), parentNode_branchCode_succ, ih]
    ext x
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro (rfl | ⟨t, ⟨ht1, htm⟩, rfl⟩)
      · exact ⟨m + 1, ⟨by omega, le_rfl⟩, rfl⟩
      · exact ⟨t, ⟨ht1, by omega⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, htm⟩, rfl⟩
      by_cases heq : t = m + 1
      · exact Or.inl (by rw [heq])
      · exact Or.inr ⟨t, ⟨ht1, by omega⟩, rfl⟩

/-- Any infinite parent-linked chain of `T`-valid nodes starting at some `j₀ ≥ 1` extends
through `ancestorChain j₀` to a full infinite branch of `T`. -/
private lemma hasInfiniteBranch_of_valid_chain {T : Set (List ℕ)} (chain : ℕ → ℕ)
    (hpos0 : 1 ≤ chain 0)
    (hvalid : ∀ t, validNode T (chain t))
    (hstep : ∀ t, 1 ≤ chain (t + 1) ∧ parentNode (chain (t + 1)) = chain t) :
    HasInfiniteBranch T := by
  have hanc_props : ∀ k : ℕ,
      1 ≤ (ancestorChain k).length ∧
      (ancestorChain k)[0]'(by
        induction k using Nat.strong_induction_on with
        | h k ih =>
          cases k with
          | zero => rw [ancestorChain]; simp
          | succ m =>
            rw [ancestorChain, List.length_append]
            have := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le m)); omega) = 0 ∧
      (ancestorChain k)[(ancestorChain k).length - 1]'(by
        induction k using Nat.strong_induction_on with
        | h k ih =>
          cases k with
          | zero => rw [ancestorChain]; simp
          | succ m =>
            rw [ancestorChain, List.length_append]; simp) = k ∧
      (∀ (s : ℕ) (hs : s + 1 < (ancestorChain k).length),
        1 ≤ (ancestorChain k)[s + 1] ∧
        parentNode (ancestorChain k)[s + 1] = (ancestorChain k)[s] ∧
        (ancestorChain k)[s + 1] ∈ ancestors k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero =>
        refine ⟨by rw [ancestorChain]; simp, by simp [ancestorChain], by simp [ancestorChain], ?_⟩
        intro s hs; rw [ancestorChain] at hs; simp at hs
      | succ m =>
        have hlt : (Nat.unpair m).1 < m + 1 := Nat.lt_succ_of_le (Nat.unpair_left_le m)
        rcases ih _ hlt with ⟨hlen, h0, hlast, hmid⟩
        have hceq : ancestorChain (m + 1) = ancestorChain (Nat.unpair m).1 ++ [m + 1] := by
          rw [ancestorChain]
        have hlen' : (ancestorChain (m + 1)).length =
            (ancestorChain (Nat.unpair m).1).length + 1 := by
          rw [hceq, List.length_append, List.length_singleton]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · simp only [hceq, List.getElem_append_left hlen, h0]
        · simp [hceq]
        · intro s hs
          by_cases hlt_s : s + 1 < (ancestorChain (Nat.unpair m).1).length
          · rcases hmid s hlt_s with ⟨hp1, hpp, hmem⟩
            have hs0 : s < (ancestorChain (Nat.unpair m).1).length := by omega
            simp only [hceq, List.getElem_append_left hlt_s, List.getElem_append_left hs0]
            refine ⟨hp1, hpp, ?_⟩
            rw [ancestors_pos (Nat.succ_pos m)]
            exact Finset.mem_insert_of_mem (by simpa [parentNode] using hmem)
          · have hseq : s = (ancestorChain (Nat.unpair m).1).length - 1 := by omega
            have hs1 : s + 1 = (ancestorChain (Nat.unpair m).1).length := by omega
            have hget1 : (ancestorChain (m + 1))[s + 1] = m + 1 := by
              simp [hceq, hs1]
            have hget0 : (ancestorChain (m + 1))[s] = (Nat.unpair m).1 := by
              have hs0 : s < (ancestorChain (Nat.unpair m).1).length := by omega
              have Happ : (ancestorChain (m + 1))[s] = (ancestorChain (Nat.unpair m).1)[s] := by
                simp [hceq, List.getElem_append_left hs0]
              rw [Happ]
              simpa [hseq] using hlast
            rw [hget1, hget0]
            refine ⟨Nat.succ_pos m, by simp [parentNode], ?_⟩
            rw [ancestors_pos (Nat.succ_pos m)]; exact Finset.mem_insert_self _ _
  let pre := ancestorChain (chain 0)
  rcases hanc_props (chain 0) with ⟨hlen, hpre0, hpre_last, hpre_step⟩
  let d := pre.length - 1
  let seq : ℕ → ℕ := fun m =>
    if h : m < d then pre[m]'(by omega) else chain (m - d)
  have hseq0 : seq 0 = 0 := by
    by_cases hd : 0 < d
    · simpa [seq, dif_pos hd] using hpre0
    · have hd0 : d = 0 := by omega
      have hlen1 : pre.length - 1 = 0 := hd0
      have hpos_pre : 0 < pre.length := hlen
      have h0eq : chain 0 = 0 := by
        have hlast0 : pre[0]'hpos_pre = chain 0 := by
          have : pre[pre.length - 1]'(by omega) = pre[0]'hpos_pre := by congr 1
          exact this.symm.trans hpre_last
        exact hlast0.symm.trans hpre0
      omega
  have hseq_step : ∀ m, 1 ≤ seq (m + 1) ∧ parentNode (seq (m + 1)) = seq m ∧
      decodeNode (seq (m + 1)) ∈ T := by
    intro m
    by_cases h1 : m + 1 < d
    · have h0 : m < d := by omega
      have hs : m + 1 < pre.length := by omega
      rcases hpre_step m hs with ⟨hp1, hpp, hmem⟩
      simp only [seq, dif_pos h1, dif_pos h0]
      exact ⟨hp1, hpp, hvalid 0 _ hmem⟩
    · by_cases h0 : m < d
      · have hmd : m + 1 = d := by omega
        have hs : m + 1 < pre.length := by omega
        rcases hpre_step m hs with ⟨_, hpp, _⟩
        have hlast' : pre[m + 1]'hs = chain 0 := by simpa [hmd, d] using hpre_last
        simp only [seq, dif_neg h1, dif_pos h0, show m + 1 - d = 0 by omega]
        rw [← hlast']
        refine ⟨by rw [hlast']; exact hpos0, hpp, ?_⟩
        rw [hlast']
        exact hvalid 0 (chain 0) (by rw [ancestors_pos hpos0]; exact Finset.mem_insert_self _ _)
      · have heq_sub : m + 1 - d = (m - d) + 1 := by omega
        rcases hstep (m - d) with ⟨hp1, hpp⟩
        simp only [seq, dif_neg h1, dif_neg h0, heq_sub]
        refine ⟨hp1, hpp, hvalid ((m - d) + 1) _ ?_⟩
        rw [ancestors_pos hp1]; exact Finset.mem_insert_self _ _
  let α : ℕ → ℕ := fun m => (Nat.unpair (seq (m + 1) - 1)).2
  have hdec : ∀ m, decodeNode (seq m) = (List.range m).map α := by
    intro m
    induction m with
    | zero => rw [hseq0, decodeNode]; simp
    | succ m ih =>
      rcases hseq_step m with ⟨hp1, hpp, _⟩
      rw [decodeNode_pos hp1, hpp, ih, List.range_succ, List.map_append, List.map_singleton]
  refine ⟨α, fun m hm => ?_⟩
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨t, rfl⟩
  rw [← hdec (t + 1)]
  exact (hseq_step t).2.2

/-- Chinese Remainder Theorem for a finite list of pairwise coprime positive moduli. -/
private lemma exists_nat_crt_prod (reqs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ reqs, 1 ≤ p.2)
    (hpw : reqs.Pairwise (fun p q => Nat.Coprime p.2 q.2)) :
    ∃ r : ℕ, ∀ p ∈ reqs, r % p.2 = p.1 % p.2 := by
  induction reqs with
  | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | cons hd tl ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hhead, htl⟩
    rcases ih (fun p hp => hpos p (List.mem_cons_of_mem _ hp)) htl with ⟨r₀, hspec⟩
    let M₀ : ℕ := (tl.map Prod.snd).prod
    have hcop : Nat.Coprime hd.2 M₀ :=
      Nat.coprime_list_prod_right_iff.mpr fun m hm => by
        rcases List.mem_map.mp hm with ⟨p, hp, rfl⟩
        exact hhead p hp
    let c := Nat.chineseRemainder hcop hd.1 r₀
    refine ⟨c.1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hptl
    · exact c.2.1
    · have hdvd : p.2 ∣ M₀ := List.dvd_prod (List.mem_map_of_mem (f := Prod.snd) hptl)
      exact (c.2.2.of_dvd hdvd).trans (hspec p hptl)

/-- Given any congruence solution `r₀`, adding a large multiple of the product modulus yields
`q > floor` preserving every congruence. -/
private lemma exists_nat_crt_gt (reqs : List (ℕ × ℕ)) (floor : ℕ)
    (hpos : ∀ p ∈ reqs, 1 ≤ p.2)
    (hpw : reqs.Pairwise (fun p q => Nat.Coprime p.2 q.2)) :
    ∃ q : ℕ, floor < q ∧ ∀ p ∈ reqs, q % p.2 = p.1 % p.2 := by
  rcases exists_nat_crt_prod reqs hpos hpw with ⟨r₀, hspec⟩
  let M : ℕ := (reqs.map Prod.snd).prod
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr <| List.prod_ne_zero fun h0 => by
    rcases List.mem_map.mp h0 with ⟨p, hp, hp0⟩
    have := hpos p hp; omega
  refine ⟨r₀ + (floor + 1) * M, by nlinarith, fun p hp => ?_⟩
  have hdvd : p.2 ∣ M := List.dvd_prod (List.mem_map_of_mem (f := Prod.snd) hp)
  rcases hdvd with ⟨k, hk⟩
  rw [hk, show r₀ + (floor + 1) * (p.2 * k) = r₀ + ((floor + 1) * k) * p.2 by ring,
    Nat.add_mul_mod_self_right, hspec p hp]

/-- Super-lacunary prime Chinese Remainder Theorem shift system. -/
private structure CRTSystem where
  p : ℕ → ℕ
  ell : ℕ → ℕ
  q : ℕ → ℕ
  ell_zero : ell 0 = 5
  p_prime : ∀ j ≥ 1, Nat.Prime (p j)
  ell_prime : ∀ k, Nat.Prime (ell k)
  p_gt_base : ∀ j ≥ 1, 32 * (j + 2) ^ 2 * 11 < p j
  p_gt_exp : ∀ j ≥ 1, 2 ^ j * (2 * j + 4) ^ (2 * j + 4) < p j
  p_gt_prev_q : ∀ i j, 1 ≤ i → i < j → 32 * (j + 2) ^ 2 * q i < p j
  p_gt_prev_ell : ∀ k j, 1 ≤ j → k < j → 32 * (j + 2) ^ 2 * ell k < p j
  ell_gt_p : ∀ j ≥ 1, p j < ell j
  q_gt_ell : ∀ j ≥ 1, 32 * (j + 2) ^ 2 * ell j < q j
  q_odd : ∀ j ≥ 1, q j % 2 = 1
  q_mod_11 : ∀ j ≥ 1, q j % 11 = 0
  q_mod_p_self : ∀ j ≥ 1, q j % p j = 1
  q_mod_p_lt : ∀ i j, 1 ≤ i → i < j → q j % p i = 0
  q_mod_ell_parent : ∀ j ≥ 1, q j % ell (parentNode j) = 1
  q_mod_ell_other : ∀ k j, 1 ≤ j → k ≤ j → k ≠ parentNode j → q j % ell k = 0

private lemma crt_q_strictMono (sys : CRTSystem) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    sys.q i < sys.q j := by
  have hc : 1 ≤ 32 * (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : sys.q i < sys.p j := by have := sys.p_gt_prev_q i j hi hij; nlinarith
  have h2 := sys.ell_gt_p j (by omega)
  have h3 := sys.q_gt_ell j (by omega)
  nlinarith

private lemma crt_p_gt_11 (sys : CRTSystem) {j : ℕ} (hj : 1 ≤ j) : 11 < sys.p j := by
  have := sys.p_gt_base j hj
  have : 1 ≤ (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

private lemma crt_ell_gt_11 (sys : CRTSystem) {j : ℕ} (hj : 1 ≤ j) : 11 < sys.ell j :=
  (crt_p_gt_11 sys hj).trans (sys.ell_gt_p j hj)

private lemma prime_eleven : Nat.Prime 11 :=
  Nat.prime_def_lt.mpr ⟨by omega, fun m hmlt hmdvd => by
    rcases hmdvd with ⟨k, hk⟩
    have : m = 0 ∨ m = 1 := by
      by_contra h
      have hm2 : 2 ≤ m := by omega
      have : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rcases this with rfl | rfl; · omega
    · rfl⟩

/-- Single induction step producing `(p_j, ell_j, q_j)` with `q_j > floor`. -/
private lemma exists_crt_step (j : ℕ) (hj : 1 ≤ j)
    (pPrev ellPrev qPrev : ℕ → ℕ) (floor : ℕ)
    (hell0 : ellPrev 0 = 5)
    (hp_pr : ∀ i, 1 ≤ i → i < j → Nat.Prime (pPrev i) ∧ 11 < pPrev i)
    (hell_pr : ∀ k < j, Nat.Prime (ellPrev k) ∧ (1 ≤ k → pPrev k < ellPrev k))
    (hp_ord : ∀ i k, 1 ≤ k → k < i → i < j → ellPrev k < pPrev i) :
    ∃ pj ellj qj : ℕ,
      Nat.Prime pj ∧ Nat.Prime ellj ∧
      32 * (j + 2) ^ 2 * 11 < pj ∧
      2 ^ j * (2 * j + 4) ^ (2 * j + 4) < pj ∧
      (∀ i, 1 ≤ i → i < j → 32 * (j + 2) ^ 2 * qPrev i < pj) ∧
      (∀ k < j, 32 * (j + 2) ^ 2 * ellPrev k < pj) ∧
      pj < ellj ∧
      32 * (j + 2) ^ 2 * ellj < qj ∧
      floor < qj ∧
      qj % 2 = 1 ∧ qj % 11 = 0 ∧ qj % pj = 1 ∧
      (∀ i, 1 ≤ i → i < j → qj % pPrev i = 0) ∧
      qj % ellPrev (parentNode j) = 1 ∧
      (∀ k < j, k ≠ parentNode j → qj % ellPrev k = 0) ∧
      qj % ellj = 0 := by
  let maxQ : ℕ := (Finset.Ico 1 j).sup qPrev
  let maxE : ℕ := (Finset.range j).sup ellPrev
  let pBound : ℕ :=
    32 * (j + 2) ^ 2 * (11 + maxQ + maxE) + 2 ^ j * (2 * j + 4) ^ (2 * j + 4) + 1
  obtain ⟨pj, hpj_ge, hpj_pr⟩ := Nat.exists_infinite_primes pBound
  obtain ⟨ellj, hellj_ge, hellj_pr⟩ := Nat.exists_infinite_primes (pj + 1)
  have hcpos : 1 ≤ 32 * (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpj_sum : 32 * (j + 2) ^ 2 * (11 + maxQ + maxE) < pj := by omega
  have hpj_base : 32 * (j + 2) ^ 2 * 11 < pj :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hpj_sum
  have hpj_exp : 2 ^ j * (2 * j + 4) ^ (2 * j + 4) < pj := by omega
  have hpj_q : ∀ i, 1 ≤ i → i < j → 32 * (j + 2) ^ 2 * qPrev i < pj := fun i hi1 hij =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _
      ((Finset.le_sup (Finset.mem_Ico.mpr ⟨hi1, hij⟩)).trans (by omega : maxQ ≤ 11 + maxQ + maxE)))
      hpj_sum
  have hpj_ell : ∀ k < j, 32 * (j + 2) ^ 2 * ellPrev k < pj := fun k hkj =>
    lt_of_le_of_lt (Nat.mul_le_mul_left _
      ((Finset.le_sup (Finset.mem_range.mpr hkj)).trans (by omega : maxE ≤ 11 + maxQ + maxE)))
      hpj_sum
  have hpj_gt_ellj : pj < ellj := by omega
  -- Assemble list of distinct prime moduli: [2, 11, pj, ellj] ++ p_1..p_{j-1} ++ ell_0..ell_{j-1}.
  let eReqs : List (ℕ × ℕ) := (List.range j).map fun k =>
    (if k = parentNode j then 1 else 0, ellPrev k)
  let pReqs' : List (ℕ × ℕ) := (List.range (j - 1)).map fun t => (0, pPrev (t + 1))
  let reqs' : List (ℕ × ℕ) := [(1, 2), (0, 11), (1, pj), (0, ellj)] ++ (pReqs' ++ eReqs)
  have hall_pr' : ∀ x ∈ reqs', Nat.Prime x.2 := by
    intro x hx
    simp only [reqs', pReqs', eReqs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (⟨t, ht, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Nat.prime_two
    · exact prime_eleven
    · exact hpj_pr
    · exact hellj_pr
    · exact (hp_pr (t + 1) (by omega) (by omega)).1
    · exact (hell_pr k hk).1
  -- All moduli in reqs' are strictly distinct primes!
  have hmod_nodup : (reqs'.map Prod.snd).Nodup := by
    have hp_lt_pj : ∀ i, 1 ≤ i → i < j → pPrev i < pj := fun i hi1 hij => by
      have h1 := (hell_pr i hij).2 hi1
      have h2 := hpj_ell i hij
      nlinarith
    have he_lt_pj : ∀ k < j, ellPrev k < pj := fun k hk => by
      have h2 := hpj_ell k hk
      nlinarith
    have he_ne_2_11 : ∀ k < j, ellPrev k ≠ 2 ∧ ellPrev k ≠ 11 := fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0; omega
      · have h1 := (hp_pr k (by omega) hk).2
        have h2 := (hell_pr k hk).2 (by omega)
        omega
    have hp_strict : ∀ a b, 1 ≤ a → a < b → b < j → pPrev a < pPrev b := fun a b ha hab hbj =>
      ((hell_pr a (by omega)).2 ha).trans (hp_ord b a ha hab hbj)
    have he_strict : ∀ a b, a < b → b < j → ellPrev a < ellPrev b := fun a b hab hbj => by
      by_cases ha0 : a = 0
      · subst ha0
        have := (hp_pr b (by omega) hbj).2
        have := (hell_pr b hbj).2 (by omega)
        omega
      · exact (hp_ord b a (by omega) hab hbj).trans ((hell_pr b hbj).2 (by omega))
    have hp_ne_e : ∀ i k, 1 ≤ i → i < j → k < j → pPrev i ≠ ellPrev k := by
      intro i k hi1 hij hkj
      by_cases hki : k = i
      · subst hki; exact ne_of_lt ((hell_pr k hkj).2 hi1)
      · by_cases hlt : k < i
        · by_cases hk0 : k = 0
          · subst hk0; have := (hp_pr i hi1 hij).2; omega
          · exact ne_of_gt (hp_ord i k (by omega) hlt hij)
        · have hgt : i < k := by omega
          exact ne_of_lt (((hell_pr i hij).2 hi1).trans
            ((hp_ord k i hi1 hgt hkj).trans ((hell_pr k hkj).2 (by omega))))
    have hnd_p : (pReqs'.map Prod.snd).Nodup := by
      rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (hp_strict (a + 1) (b + 1) (by omega) (by omega) (by omega)) heq
      · exact ne_of_gt (hp_strict (b + 1) (a + 1) (by omega) (by omega) (by omega)) heq
    have hnd_e : (eReqs.map Prod.snd).Nodup := by
      rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
      intro a ha b hb heq
      rw [List.mem_range] at ha hb
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact ne_of_lt (he_strict a b h hb) heq
      · exact ne_of_gt (he_strict b a h ha) heq
    have hnd_pe : ((pReqs' ++ eReqs).map Prod.snd).Nodup := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hnd_p, hnd_e, fun x hx y hy heq => ?_⟩
      simp only [pReqs', eReqs, List.mem_map, List.mem_range] at hx hy
      rcases hx with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rcases hy with ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact hp_ne_e (t + 1) k (by omega) (by omega) hk heq
    have hnd_head : ([2, 11, pj, ellj] : List ℕ).Nodup := by
      have : 11 < pj := by nlinarith
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_self, and_true]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩
    change ([2, 11, pj, ellj] ++ (pReqs' ++ eReqs).map Prod.snd).Nodup
    rw [List.nodup_append]
    refine ⟨hnd_head, hnd_pe, fun x hx y hy heq => ?_⟩
    subst heq
    simp only [List.map_append, List.mem_append, pReqs', eReqs, List.mem_map,
      List.mem_range] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hy with ⟨_, ⟨t, ht, rfl⟩, rfl⟩ | ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    · have h11 := (hp_pr (t + 1) (by omega) (by omega)).2
      have hpj := hp_lt_pj (t + 1) (by omega) (by omega)
      rcases hx with h | h | h | h <;> omega
    · have h211 := he_ne_2_11 k hk
      have hpj := he_lt_pj k hk
      rcases hx with h | h | h | h <;> omega
  have hpw : reqs'.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
    have hpw_ne : reqs'.Pairwise (fun a b => a.2 ≠ b.2) :=
      List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hmod_nodup)
    rw [List.pairwise_iff_getElem] at hpw_ne ⊢
    intro a b ha hb hab
    exact (Nat.coprime_primes (hall_pr' _ (List.getElem_mem ha))
      (hall_pr' _ (List.getElem_mem hb))).mpr (hpw_ne a b ha hb hab)
  have hpos : ∀ x ∈ reqs', 1 ≤ x.2 := fun x hx => (hall_pr' x hx).pos
  let qFloor : ℕ := max (32 * (j + 2) ^ 2 * ellj) floor
  obtain ⟨qj, hqj_gt, hqj_mod⟩ := exists_nat_crt_gt reqs' qFloor hpos hpw
  have hmem_head : ∀ x ∈ ([(1, 2), (0, 11), (1, pj), (0, ellj)] : List (ℕ × ℕ)), x ∈ reqs' :=
    fun x hx => List.mem_append_left _ hx
  refine ⟨pj, ellj, qj, hpj_pr, hellj_pr, hpj_base, hpj_exp, hpj_q, hpj_ell, hpj_gt_ellj,
    (le_max_left _ _).trans_lt hqj_gt, (le_max_right _ _).trans_lt hqj_gt, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simpa using hqj_mod (1, 2) (hmem_head _ (by simp))
  · simpa using hqj_mod (0, 11) (hmem_head _ (by simp))
  · have := hqj_mod (1, pj) (hmem_head _ (by simp))
    rwa [Nat.mod_eq_of_lt hpj_pr.one_lt] at this
  · intro i hi1 hij
    have hmem : (0, pPrev i) ∈ reqs' := List.mem_append_right _ <| List.mem_append_left _ <|
      List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega),
        Prod.ext rfl (congrArg pPrev (by omega))⟩
    simpa using hqj_mod (0, pPrev i) hmem
  · have hpar : parentNode j < j := parentNode_lt hj
    have hmem : (1, ellPrev (parentNode j)) ∈ reqs' :=
      List.mem_append_right _ <| List.mem_append_right _ <|
        List.mem_map.mpr ⟨parentNode j, List.mem_range.mpr hpar, by simp⟩
    have := hqj_mod _ hmem
    rwa [Nat.mod_eq_of_lt (hell_pr _ hpar).1.one_lt] at this
  · intro k hkj hkne
    have hmem : (0, ellPrev k) ∈ reqs' :=
      List.mem_append_right _ <| List.mem_append_right _ <|
        List.mem_map.mpr ⟨k, List.mem_range.mpr hkj, by simp [hkne]⟩
    simpa using hqj_mod _ hmem
  · simpa using hqj_mod (0, ellj) (hmem_head _ (by simp))

/-! ### Doubled residue-set gadgets `self(j)` and `ext(j)` -/

/-- Minkowski addition modulo `M` on `Finset ℕ`. -/
private def modAdd (M : ℕ) (X Y : Finset ℕ) : Finset ℕ :=
  (X ×ˢ Y).image fun ab => (ab.1 + ab.2) % M

private lemma mem_modAdd {M : ℕ} {X Y : Finset ℕ} {z : ℕ} :
    z ∈ modAdd M X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, (x + y) % M = z := by
  simp only [modAdd, Finset.mem_image, Finset.mem_product, Prod.exists]; tauto

private lemma modAdd_subset_range {M : ℕ} (hM : 1 ≤ M) (X Y : Finset ℕ) :
    modAdd M X Y ⊆ Finset.range M := fun z hz => by
  rcases mem_modAdd.mp hz with ⟨x, _, y, _, rfl⟩
  exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))

private lemma modAdd_comm (M : ℕ) (X Y : Finset ℕ) : modAdd M X Y = modAdd M Y X := by
  ext z; simp only [mem_modAdd]
  constructor <;> (rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, by rw [Nat.add_comm]⟩)

private lemma modAdd_assoc (M : ℕ) (X Y Z : Finset ℕ) :
    modAdd M (modAdd M X Y) Z = modAdd M X (modAdd M Y Z) := by
  ext w; simp only [mem_modAdd]
  constructor
  · rintro ⟨xy, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
    exact ⟨x, hx, (y + z) % M, ⟨y, hy, z, hz, rfl⟩,
      by rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]⟩
  · rintro ⟨x, hx, yz, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨(x + y) % M, ⟨x, hx, y, hy, rfl⟩, z, hz,
      by rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]⟩

private lemma zero_mem_modAdd {M : ℕ} {X Y : Finset ℕ} (hX : 0 ∈ X) (hY : 0 ∈ Y) :
    0 ∈ modAdd M X Y :=
  mem_modAdd.mpr ⟨0, hX, 0, hY, by simp⟩

/-- Iterated Minkowski sum modulo `M` over a list of residue sets. -/
private def modSumList (M : ℕ) (F : ℕ → Finset ℕ) : List ℕ → Finset ℕ
  | [] => {0}
  | r :: rs => modAdd M (F r) (modSumList M F rs)

private lemma modSumList_extract (M : ℕ) (F : ℕ → Finset ℕ) :
    ∀ {rs : List ℕ} {rstar : ℕ}, rstar ∈ rs → rs.Nodup →
      modSumList M (fun r => modAdd M (F r) (F r)) rs =
        modAdd M (F rstar)
          (modAdd M (F rstar) (modSumList M (fun r => modAdd M (F r) (F r)) (rs.erase rstar)))
  | [], _, h, _ => absurd h List.not_mem_nil
  | r :: rs, rstar, hmem, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd_rs⟩
    by_cases heq : rstar = r
    · subst heq
      simp [modSumList, modAdd_assoc]
    · have hrs : rstar ∈ rs := (List.mem_cons.mp hmem).resolve_left heq
      have ih := modSumList_extract M F hrs hnd_rs
      have hre : (r :: rs).erase rstar = r :: rs.erase rstar :=
        List.erase_cons_tail (by simp [show r ≠ rstar from Ne.symm heq])
      rw [modSumList, ih, hre, modSumList]
      let G := modSumList M (fun r => modAdd M (F r) (F r)) (rs.erase rstar)
      change modAdd M (modAdd M (F r) (F r))
          (modAdd M (F rstar) (modAdd M (F rstar) G)) =
        modAdd M (F rstar)
          (modAdd M (F rstar) (modAdd M (modAdd M (F r) (F r)) G))
      rw [← modAdd_assoc M (F rstar) (F rstar) G,
        ← modAdd_assoc M (modAdd M (F r) (F r)),
        modAdd_comm M (modAdd M (F r) (F r)) (modAdd M (F rstar) (F rstar)),
        modAdd_assoc M (modAdd M (F rstar) (F rstar)),
        modAdd_assoc M (F rstar) (F rstar)]

/-- Odd modulus `M_j = 11 * p_j` of the `self(j)` gadget. -/
private def selfMod (sys : CRTSystem) (j : ℕ) : ℕ :=
  11 * sys.p j

/-- Odd modulus `M'_j = 11 * p_j * ell_j` of the `ext(j)` gadget. -/
private def extMod (sys : CRTSystem) (j : ℕ) : ℕ :=
  11 * (sys.p j * sys.ell j)

/-- Canonical child-unit residue `e_j < extMod sys j` with `e_j ≡ 0 (mod 11)`,
`e_j ≡ 0 (mod p_j)`, and `e_j ≡ 1 (mod ell_j)`. -/
private def extUnit (sys : CRTSystem) (j : ℕ) : ℕ :=
  if hj : 1 ≤ j then
    let hcop : Nat.Coprime (11 * sys.p j) (sys.ell j) :=
      Nat.Coprime.mul_left
        ((Nat.coprime_primes prime_eleven (sys.ell_prime j)).mpr
          (ne_of_lt (crt_ell_gt_11 sys hj)))
        ((Nat.coprime_primes (sys.p_prime j hj) (sys.ell_prime j)).mpr
          (ne_of_lt (sys.ell_gt_p j hj)))
    (Nat.chineseRemainder hcop 0 1).1
  else 0

private lemma extUnit_spec (sys : CRTSystem) {j : ℕ} (hj : 1 ≤ j) :
    extUnit sys j < extMod sys j ∧
    extUnit sys j % 11 = 0 ∧
    extUnit sys j % sys.p j = 0 ∧
    extUnit sys j % sys.ell j = 1 := by
  have hcop : Nat.Coprime (11 * sys.p j) (sys.ell j) :=
    Nat.Coprime.mul_left
      ((Nat.coprime_primes prime_eleven (sys.ell_prime j)).mpr
        (ne_of_lt (crt_ell_gt_11 sys hj)))
      ((Nat.coprime_primes (sys.p_prime j hj) (sys.ell_prime j)).mpr
        (ne_of_lt (sys.ell_gt_p j hj)))
  let c := Nat.chineseRemainder hcop 0 1
  have heq : extUnit sys j = c.1 := by simp [extUnit, dif_pos hj, c]
  rw [heq]
  have hp1 := (sys.p_prime j hj).one_lt
  have he1 := (sys.ell_prime j).one_lt
  have hlt : c.1 < 11 * sys.p j * sys.ell j :=
    Nat.chineseRemainder_lt_mul hcop 0 1 (by positivity) (by omega)
  have h0 : c.1 % (11 * sys.p j) = 0 := by
    simpa [Nat.ModEq] using c.2.1
  have h1 : c.1 % sys.ell j = 1 := by
    have := c.2.2; rwa [Nat.ModEq, Nat.mod_eq_of_lt he1] at this
  refine ⟨by unfold extMod; linarith, ?_, ?_, h1⟩
  · rw [← Nat.mod_mul_right_mod c.1 11 (sys.p j), h0, Nat.zero_mod]
  · rw [← Nat.mod_mul_left_mod c.1 11 (sys.p j), h0, Nat.zero_mod]

private def selfH (sys : CRTSystem) (j r : ℕ) : Finset ℕ :=
  insert 0 ((ancestors r).image fun i => sys.q i % selfMod sys j)

private def extH (sys : CRTSystem) (j r : ℕ) : Finset ℕ :=
  if r = j then
    insert (extUnit sys j) (insert 0 ((ancestors j).image fun i => sys.q i % extMod sys j))
  else
    insert 0 ((ancestors r).image fun i => sys.q i % extMod sys j)

private noncomputable def validList (T : Set (List ℕ)) (j : ℕ) : List ℕ :=
  by classical exact (List.range (j + 1)).filter fun r => decide (validNode T r)

private noncomputable def selfG2 (sys : CRTSystem) (T : Set (List ℕ)) (j : ℕ) : Finset ℕ :=
  modSumList (selfMod sys j)
    (fun r => modAdd (selfMod sys j) (selfH sys j r) (selfH sys j r)) (validList T j)

private noncomputable def selfK2 (sys : CRTSystem) (T : Set (List ℕ)) (j rstar : ℕ) : Finset ℕ :=
  modAdd (selfMod sys j) (selfH sys j rstar)
    (modSumList (selfMod sys j)
      (fun r => modAdd (selfMod sys j) (selfH sys j r) (selfH sys j r))
      ((validList T j).erase rstar))

private noncomputable def extG2 (sys : CRTSystem) (T : Set (List ℕ)) (j : ℕ) : Finset ℕ :=
  modSumList (extMod sys j)
    (fun r => modAdd (extMod sys j) (extH sys j r) (extH sys j r)) (validList T j)

private noncomputable def extK2 (sys : CRTSystem) (T : Set (List ℕ)) (j rstar : ℕ) : Finset ℕ :=
  modAdd (extMod sys j) (extH sys j rstar)
    (modSumList (extMod sys j)
      (fun r => modAdd (extMod sys j) (extH sys j r) (extH sys j r))
      ((validList T j).erase rstar))

private lemma mem_validList_iff {T : Set (List ℕ)} {j r : ℕ} :
    r ∈ validList T j ↔ r ≤ j ∧ validNode T r := by
  classical
  simp only [validList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

private lemma nodup_validList (T : Set (List ℕ)) (j : ℕ) : (validList T j).Nodup := by
  classical exact List.nodup_range.filter _

/-- Linear-form expansion of every element of `selfG2 sys T j` and `extG2 sys T j`. -/
private lemma mem_modSumList_self_form (sys : CRTSystem) (T : Set (List ℕ)) {j : ℕ} (hj : 1 ≤ j) :
    ∀ {rs : List ℕ}, (∀ r ∈ rs, r ≤ j ∧ validNode T r) →
      ∀ g ∈ modSumList (selfMod sys j)
        (fun r => modAdd (selfMod sys j) (selfH sys j r) (selfH sys j r)) rs,
        g % 11 = 0 ∧
        ∃ a : ℕ → ℕ,
          (∀ i, 1 ≤ i → i ≤ j → a i ≤ 2 * (rs.filter fun r => i ≤ r).length) ∧
          (∀ i, 1 ≤ i → i ≤ j → ¬ validNode T i → a i = 0) ∧
          g % sys.p j = (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + a j) % sys.p j := by
  intro rs
  have hsingle : ∀ r ≤ j, validNode T r → ∀ h ∈ selfH sys j r,
      h % 11 = 0 ∧
      ∃ b : ℕ → ℕ,
        (∀ i, 1 ≤ i → i ≤ j → b i ≤ if i ≤ r then 1 else 0) ∧
        (∀ i, 1 ≤ i → i ≤ j → ¬ validNode T i → b i = 0) ∧
        h % sys.p j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + b j) % sys.p j := by
    intro r hrj hvr h hh
    rcases Finset.mem_insert.mp hh with rfl | himg
    · refine ⟨rfl, fun _ => 0, fun _ _ _ => Nat.zero_le _, fun _ _ _ _ => rfl, by simp⟩
    · rcases Finset.mem_image.mp himg with ⟨i₀, hi₀, rfl⟩
      rcases mem_ancestors_bounds hi₀ with ⟨hi1, hir⟩
      have hvi₀ : validNode T i₀ := validNode_of_mem_ancestors hvr hi₀
      have h11 : sys.q i₀ % selfMod sys j % 11 = 0 := by
        rw [selfMod, Nat.mod_mul_right_mod, sys.q_mod_11 i₀ hi1]
      refine ⟨h11, fun i => if i = i₀ then 1 else 0, ?_, ?_, ?_⟩
      · intro i _ _
        by_cases h1 : i = i₀
        · subst h1; simp [hir]
        · simp [h1]
      · intro i _ _ hnv; dsimp only; split_ifs with h1
        · exact absurd (h1 ▸ hvi₀) hnv
        · rfl
      · rw [selfMod, Nat.mod_mul_left_mod]
        by_cases hij : i₀ = j
        · subst hij
          have hsum0 : ∑ i ∈ Finset.Ico 1 i₀, (if i = i₀ then 1 else 0) * sys.q i = 0 :=
            Finset.sum_eq_zero fun i hi => by
              have := (Finset.mem_Ico.mp hi).2; simp [show i ≠ i₀ by omega]
          dsimp only; rw [hsum0, zero_add, if_pos rfl, sys.q_mod_p_self i₀ hi1,
            Nat.mod_eq_of_lt (sys.p_prime i₀ hi1).one_lt]
        · have hlt : i₀ < j := by omega
          have hsum : ∑ i ∈ Finset.Ico 1 j, (if i = i₀ then 1 else 0) * sys.q i = sys.q i₀ := by
            simp_rw [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨hi1, hlt⟩)]
          dsimp only; rw [hsum, if_neg (Ne.symm hij), add_zero]
  induction rs with
  | nil =>
    intro _ g hg
    rw [modSumList, Finset.mem_singleton] at hg; subst hg
    exact ⟨rfl, fun _ => 0, fun _ _ _ => Nat.zero_le _, fun _ _ _ _ => rfl, by simp⟩
  | cons r rs ih =>
    intro hrs g hg
    rcases hrs r List.mem_cons_self with ⟨hrj, hvr⟩
    rw [modSumList, mem_modAdd] at hg
    rcases hg with ⟨x, hx, y, hy, rfl⟩
    rcases mem_modAdd.mp hx with ⟨h1, hh1, h2, hh2, rfl⟩
    rcases hsingle r hrj hvr h1 hh1 with ⟨h1_11, b1, hb1, hb1v, hb1p⟩
    rcases hsingle r hrj hvr h2 hh2 with ⟨h2_11, b2, hb2, hb2v, hb2p⟩
    rcases ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) y hy with
      ⟨hy_11, a, ha, hav, hap⟩
    refine ⟨?_, fun i => b1 i + b2 i + a i, ?_, ?_, ?_⟩
    · rw [selfMod, Nat.mod_mul_right_mod, Nat.add_mod ((h1 + h2) % _),
        Nat.mod_mul_right_mod, Nat.add_mod h1, h1_11, h2_11, hy_11]
    · intro i hi1 hij
      have h1 := hb1 i hi1 hij; have h2 := hb2 i hi1 hij; have h3 := ha i hi1 hij
      dsimp only
      rw [List.filter_cons]
      by_cases hir : i ≤ r
      · rw [if_pos (decide_eq_true hir), List.length_cons]
        rw [if_pos hir] at h1 h2; omega
      · rw [if_neg (by simp [hir])]
        rw [if_neg hir] at h1 h2; omega
    · intro i hi1 hij hnv
      simp [hb1v i hi1 hij hnv, hb2v i hi1 hij hnv, hav i hi1 hij hnv]
    · rw [selfMod, Nat.mod_mul_left_mod, Nat.add_mod ((h1 + h2) % _),
        Nat.mod_mul_left_mod, Nat.add_mod h1, hb1p, hb2p, hap]
      simp only [← Nat.add_mod]
      congr 1
      simp_rw [add_mul, Finset.sum_add_distrib]
      ring

private lemma selfG2_form (sys : CRTSystem) (T : Set (List ℕ)) {j : ℕ} (hj : 1 ≤ j)
    {g : ℕ} (hg : g ∈ selfG2 sys T j) :
    g % 11 = 0 ∧
    ∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i ≤ j → a i ≤ 2 * (j - i + 1)) ∧
      (∀ i, 1 ≤ i → i ≤ j → ¬ validNode T i → a i = 0) ∧
      g % sys.p j = (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + a j) % sys.p j := by
  rcases mem_modSumList_self_form sys T hj
    (fun r hr => mem_validList_iff.mp hr) g hg with ⟨h11, a, ha, hav, hap⟩
  refine ⟨h11, a, fun i hi1 hij => (ha i hi1 hij).trans (Nat.mul_le_mul_left 2 ?_), hav, hap⟩
  have hnd : ((validList T j).filter fun r => i ≤ r).Nodup := (nodup_validList T j).filter _
  have hsub : ((validList T j).filter fun r => i ≤ r).toFinset ⊆ Finset.Icc i j := by
    intro r hr
    rw [List.mem_toFinset, List.mem_filter, mem_validList_iff] at hr
    exact Finset.mem_Icc.mpr ⟨by simpa using hr.2, hr.1.1⟩
  rw [← List.toFinset_card_of_nodup hnd]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

/-- Size bound `|G_2| < p_j / 2 ^ j` (for both `selfG2` and `extG2`), used for large-`j` stages. -/
private lemma card_modSumList_le (M : ℕ) (F : ℕ → Finset ℕ) (rs : List ℕ) (C : ℕ)
    (hC : ∀ r ∈ rs, (F r).card ≤ C) :
    (modSumList M (fun r => modAdd M (F r) (F r)) rs).card ≤ C ^ (2 * rs.length) := by
  induction rs with
  | nil => simp [modSumList]
  | cons r rs ih =>
    have hr : (F r).card ≤ C := hC r List.mem_cons_self
    have hrr : (modAdd M (F r) (F r)).card ≤ C ^ 2 := by
      calc (modAdd M (F r) (F r)).card
          ≤ ((F r) ×ˢ (F r)).card := Finset.card_image_le
        _ = (F r).card * (F r).card := Finset.card_product _ _
        _ ≤ C * C := Nat.mul_le_mul hr hr
        _ = C ^ 2 := (sq C).symm
    have hih := ih (fun r' hr' => hC r' (List.mem_cons_of_mem _ hr'))
    calc (modSumList M (fun r' => modAdd M (F r') (F r')) (r :: rs)).card
        ≤ (modAdd M (F r) (F r)).card *
            (modSumList M (fun r' => modAdd M (F r') (F r')) rs).card := by
          rw [modSumList]; exact Finset.card_image_le.trans (Finset.card_product _ _).le
      _ ≤ C ^ 2 * C ^ (2 * rs.length) := Nat.mul_le_mul hrr hih
      _ = C ^ (2 * (r :: rs).length) := by
          rw [← pow_add, List.length_cons]; congr 1; ring

private lemma card_selfG2_le (sys : CRTSystem) (T : Set (List ℕ)) {j : ℕ} (hj : 1 ≤ j) :
    2 ^ j * (selfG2 sys T j).card < sys.p j := by
  have hlen : (validList T j).length ≤ j + 1 := by
    classical exact (List.length_filter_le _ _).trans (by simp)
  have hH : ∀ r ∈ validList T j, (selfH sys j r).card ≤ 2 * j + 4 := by
    intro r hr
    have hrj := (mem_validList_iff.mp hr).1
    have hanc : (ancestors r).card ≤ r := by
      have hsub : ancestors r ⊆ Finset.Icc 1 r := fun i hi =>
        Finset.mem_Icc.mpr (mem_ancestors_bounds hi)
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    calc (selfH sys j r).card
        ≤ ((ancestors r).image (fun i => sys.q i % selfMod sys j)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (ancestors r).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ 2 * j + 4 := by omega
  have h1 := card_modSumList_le (selfMod sys j) (selfH sys j) (validList T j) (2 * j + 4) hH
  have h2 : (2 * j + 4) ^ (2 * (validList T j).length) ≤ (2 * j + 4) ^ (2 * j + 4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ j) (h1.trans h2)) (sys.p_gt_exp j hj)

private lemma card_extG2_le (sys : CRTSystem) (T : Set (List ℕ)) {j : ℕ} (hj : 1 ≤ j) :
    2 ^ j * (extG2 sys T j).card < sys.p j := by
  have hlen : (validList T j).length ≤ j + 1 := by
    classical exact (List.length_filter_le _ _).trans (by simp)
  have hH : ∀ r ∈ validList T j, (extH sys j r).card ≤ 2 * j + 4 := by
    intro r hr
    have hrj := (mem_validList_iff.mp hr).1
    have hanc : ∀ k ≤ j, (ancestors k).card ≤ j := fun k hkj => by
      have hsub : ancestors k ⊆ Finset.Icc 1 k := fun i hi =>
        Finset.mem_Icc.mpr (mem_ancestors_bounds hi)
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    let img (k : ℕ) : Finset ℕ := (ancestors k).image fun i => sys.q i % extMod sys j
    by_cases heq : r = j
    · have hdef : extH sys j r = insert (extUnit sys j) (insert 0 (img j)) := if_pos heq
      rw [hdef]
      calc (insert (extUnit sys j) (insert 0 (img j))).card
          ≤ (img j).card + 1 + 1 :=
            (Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        _ ≤ (ancestors j).card + 2 :=
            Nat.add_le_add_right Finset.card_image_le 2
        _ ≤ 2 * j + 4 := by have := hanc j le_rfl; omega
    · have hdef : extH sys j r = insert 0 (img r) := if_neg heq
      rw [hdef]
      calc (insert 0 (img r)).card
          ≤ (ancestors r).card + 1 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
        _ ≤ 2 * j + 4 := by have := hanc r hrj; omega
  have h1 := card_modSumList_le (extMod sys j) (extH sys j) (validList T j) (2 * j + 4) hH
  have h2 : (2 * j + 4) ^ (2 * (validList T j).length) ≤ (2 * j + 4) ^ (2 * j + 4) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (2 ^ j) (h1.trans h2)) (sys.p_gt_exp j hj)

/-- Algebraic completeness for `self(j)` along an infinite branch `α` of `T`. -/
private lemma algebraic_completeness_self (sys : CRTSystem) {T : Set (List ℕ)} {α : ℕ → ℕ}
    (hα : ∀ m ≥ 1, (List.range m).map α ∈ T) {j R : ℕ} (hj : 1 ≤ j)
    {tstar : ℕ} (ht_le : branchCode α tstar ≤ j) (ht_gt : j < branchCode α (tstar + 1))
    (hR : branchCode α (tstar + 1) ≤ R)
    (Bidx : Finset ℕ) (hBidx : ∀ s, s ∈ Bidx ↔ 1 ≤ s ∧ s ≤ R ∧ ∃ t ≥ 1, branchCode α t = s) :
    let rstar := branchCode α tstar
    let Bmod : Finset ℕ := insert 0 (Bidx.image fun s => sys.q s % selfMod sys j)
    let G := selfG2 sys T j
    let K := selfK2 sys T j rstar
    rstar ∈ validList T j ∧
    Bmod = selfH sys j rstar ∧
    modAdd (selfMod sys j) Bmod K = G ∧
    0 ∈ K ∧
    (∀ h ∈ Bmod, ∀ k ∈ K, (h + k) % selfMod sys j = 0 → h = 0 ∧ k = 0) ∧
    (∀ g ∈ G, g ≠ 0 → ∃ h ∈ Bmod, ∃ k ∈ K, k ≠ 0 ∧ (h + k) % selfMod sys j = g) := by
  intro rstar Bmod G K
  have hvalid_r : validNode T rstar := by
    intro i hi
    rw [ancestors_branchCode] at hi
    rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
    rw [decodeNode_branchCode]
    exact hα t (Finset.mem_Icc.mp ht).1
  have hrmem : rstar ∈ validList T j := mem_validList_iff.mpr ⟨ht_le, hvalid_r⟩
  have hqs_zero : ∀ s > j, sys.q s % selfMod sys j = 0 := by
    intro s hs
    have hcop : Nat.Coprime 11 (sys.p j) :=
      (Nat.coprime_primes prime_eleven (sys.p_prime j hj)).mpr (ne_of_lt (crt_p_gt_11 sys hj))
    have hd1 : 11 ∣ sys.q s := Nat.dvd_of_mod_eq_zero (sys.q_mod_11 s (by omega))
    have hd2 : sys.p j ∣ sys.q s := Nat.dvd_of_mod_eq_zero (sys.q_mod_p_lt j s hj hs)
    exact Nat.mod_eq_zero_of_dvd (hcop.mul_dvd_of_dvd_of_dvd hd1 hd2)
  have hBmod : Bmod = selfH sys j rstar := by
    ext x
    simp only [Bmod, selfH, Finset.mem_insert, Finset.mem_image, hBidx,
      rstar, ancestors_branchCode, Finset.mem_Icc]
    constructor
    · rintro (rfl | ⟨s, ⟨_, _, t, ht1, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · by_cases htle : t ≤ tstar
        · exact Or.inr ⟨branchCode α t, ⟨t, ⟨ht1, htle⟩, rfl⟩, rfl⟩
        · have hsgt : j < branchCode α t :=
            lt_of_lt_of_le ht_gt (branchCode_strictMono α |>.monotone (by omega))
          exact Or.inl (hqs_zero _ hsgt)
    · rintro (rfl | ⟨s, ⟨t, ⟨ht1, htle⟩, rfl⟩, rfl⟩)
      · exact Or.inl rfl
      · have hsle : branchCode α t ≤ R :=
          ((branchCode_strictMono α).monotone (by omega : t ≤ tstar + 1)).trans hR
        exact Or.inr ⟨branchCode α t, ⟨branchCode_pos α ht1, hsle, t, ht1, rfl⟩, rfl⟩
  have hsum : modAdd (selfMod sys j) Bmod K = G := by
    rw [hBmod]
    exact (modSumList_extract (selfMod sys j) (selfH sys j) hrmem (nodup_validList T j)).symm
  have h0_sum : ∀ rs : List ℕ,
      0 ∈ modSumList (selfMod sys j)
        (fun r => modAdd (selfMod sys j) (selfH sys j r) (selfH sys j r)) rs := by
    intro rs
    induction rs with
    | nil => simp [modSumList]
    | cons r rs ih =>
      exact zero_mem_modAdd (zero_mem_modAdd (Finset.mem_insert_self _ _)
        (Finset.mem_insert_self _ _)) ih
  have h0H : 0 ∈ selfH sys j rstar := Finset.mem_insert_self _ _
  have h0K : 0 ∈ K := zero_mem_modAdd h0H (h0_sum _)
  have hpos_bound : ∀ {u : ℕ}, u ∈ selfH sys j rstar → u < selfMod sys j := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | himg
    · have := (sys.p_prime j hj).pos; unfold selfMod; omega
    · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      exact Nat.mod_lt _ (by have := (sys.p_prime j hj).pos; unfold selfMod; omega)
  -- Unique zero representation h + k ≡ 0 (mod 11 * p_j) => h = 0 ∧ k = 0!
  have huniq0 : ∀ h ∈ Bmod, ∀ k ∈ K, (h + k) % selfMod sys j = 0 → h = 0 ∧ k = 0 := by
    rw [hBmod]
    intro h hh k hk hzero
    -- Check the p_j projection using nonneg linear-form expansions of h and k!
    have hh_form : h = 0 ∨ (∃ i, 1 ≤ i ∧ i ≤ j ∧ h = sys.q i % selfMod sys j) := by
      rcases Finset.mem_insert.mp hh with rfl | himg
      · exact Or.inl rfl
      · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
        exact Or.inr ⟨i, (mem_ancestors_bounds hi).1, (mem_ancestors_bounds hi).2.trans ht_le, rfl⟩
    rcases mem_modAdd.mp hk with ⟨h', hh', krest, hkrest, rfl⟩
    rcases mem_modSumList_self_form sys T hj
      (fun r hr => mem_validList_iff.mp (List.mem_of_mem_erase hr)) krest hkrest with
      ⟨hk11, a, ha, _, hap⟩
    have ha_le : ∀ i, 1 ≤ i → i ≤ j → a i ≤ 2 * (j + 1) := fun i hi1 hij =>
      (ha i hi1 hij).trans <| Nat.mul_le_mul_left 2 <|
        (List.length_filter_le _ _).trans <| List.length_erase_le.trans <| by
          classical exact (List.length_filter_le _ _).trans (by simp)
    have hh_val : ∀ u ∈ selfH sys j rstar,
        ∃ (bi : ℕ → ℕ), (∀ i, 1 ≤ i → i ≤ j → bi i ≤ 1) ∧
          (u = 0 ↔ ∀ i, 1 ≤ i → i ≤ j → bi i = 0) ∧
          u % sys.p j = (∑ i ∈ Finset.Ico 1 j, bi i * sys.q i + bi j) % sys.p j ∧
          u % 11 = 0 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | himg
      · exact ⟨fun _ => 0, fun _ _ _ => Nat.zero_le _, by simp, by simp, rfl⟩
      · rcases Finset.mem_image.mp himg with ⟨i₀, hi₀, rfl⟩
        have hi1 := (mem_ancestors_bounds hi₀).1
        have hij := (mem_ancestors_bounds hi₀).2.trans ht_le
        refine ⟨fun i => if i = i₀ then 1 else 0,
          fun i _ _ => by dsimp only; split_ifs <;> omega,
          ⟨fun h0 i _ _ => ?_, fun hall => absurd (hall i₀ hi1 hij) (by simp)⟩,
          ?_, by rw [selfMod, Nat.mod_mul_right_mod, sys.q_mod_11 i₀ hi1]⟩
        · exfalso
          have h0p : sys.q i₀ % sys.p j = 0 := by
            rw [← Nat.mod_mul_left_mod (sys.q i₀) 11 (sys.p j), ← selfMod, h0, Nat.zero_mod]
          by_cases heq : i₀ = j
          · subst heq; rw [sys.q_mod_p_self i₀ hi1] at h0p; omega
          · have hlt : sys.q i₀ < sys.p j := by
              have := sys.p_gt_prev_q i₀ j hi1 (by omega)
              have : 1 ≤ 32 * (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
              nlinarith
            have hqpos : 0 < sys.q i₀ := by
              have := sys.q_odd i₀ hi1; omega
            rw [Nat.mod_eq_of_lt hlt] at h0p; omega
        · rw [selfMod, Nat.mod_mul_left_mod]
          by_cases heq : i₀ = j
          · subst heq
            have hs : ∑ i ∈ Finset.Ico 1 i₀, (if i = i₀ then 1 else 0) * sys.q i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have := (Finset.mem_Ico.mp hi).2; simp [show i ≠ i₀ by omega]
            dsimp only; rw [hs, zero_add, if_pos rfl, sys.q_mod_p_self i₀ hi1,
              Nat.mod_eq_of_lt (sys.p_prime i₀ hi1).one_lt]
          · dsimp only; simp_rw [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨hi1, by omega⟩),
              if_neg (Ne.symm heq), add_zero]
    rcases hh_val h hh with ⟨b1, hb1, hb1_0, hb1p, hb1_11⟩
    rcases hh_val h' hh' with ⟨b2, hb2, hb2_0, hb2p, hb2_11⟩
    let S : ℕ := ∑ i ∈ Finset.Ico 1 j, (b1 i + b2 i + a i) * sys.q i + (b1 j + b2 j + a j)
    have hSp : S % sys.p j = 0 := by
      have h1 : (h + (h' + krest) % selfMod sys j) % sys.p j = 0 := by
        rw [← Nat.mod_mul_left_mod _ 11 (sys.p j), ← selfMod, hzero, Nat.zero_mod]
      rw [Nat.add_mod h, selfMod, Nat.mod_mul_left_mod, Nat.add_mod h', hb1p, hb2p, hap] at h1
      simp only [← Nat.add_mod] at h1
      convert h1 using 2
      dsimp only [S]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
    have hS_lt : S < sys.p j := by
      by_cases hj1 : j = 1
      · subst hj1
        have := hb1 1 le_rfl le_rfl; have := hb2 1 le_rfl le_rfl; have := ha_le 1 le_rfl le_rfl
        have := sys.p_gt_base 1 le_rfl
        simp only [S, Finset.Ico_self, Finset.sum_empty, zero_add]; omega
      · have hjm1 : 1 ≤ j - 1 ∧ j - 1 < j := ⟨by omega, by omega⟩
        have hsum_le : ∑ i ∈ Finset.Ico 1 j, (b1 i + b2 i + a i) * sys.q i ≤
            (j - 1) * ((2 * j + 4) * sys.q (j - 1)) := by
          calc ∑ i ∈ Finset.Ico 1 j, (b1 i + b2 i + a i) * sys.q i
              ≤ ∑ _i ∈ Finset.Ico 1 j, (2 * j + 4) * sys.q (j - 1) := by
                refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul ?_ ?_
                · rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
                  have := hb1 i h1 (by omega); have := hb2 i h1 (by omega)
                  have := ha_le i h1 (by omega); omega
                · rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
                  by_cases heq : i = j - 1
                  · rw [heq]
                  · exact le_of_lt (crt_q_strictMono sys h1 (by omega))
            _ = (j - 1) * ((2 * j + 4) * sys.q (j - 1)) := by simp [Nat.card_Ico]
        have htop : b1 j + b2 j + a j ≤ 2 * j + 4 := by
          have := hb1 j hj le_rfl; have := hb2 j hj le_rfl; have := ha_le j hj le_rfl; omega
        have hpg := sys.p_gt_prev_q (j - 1) j hjm1.1 hjm1.2
        have hqpos : 1 ≤ sys.q (j - 1) := by have := sys.q_odd (j - 1) hjm1.1; omega
        dsimp only [S]; nlinarith
    have hS0 : S = 0 := by rwa [Nat.mod_eq_of_lt hS_lt] at hSp
    have hall0 : ∀ i, 1 ≤ i → i ≤ j → b1 i = 0 ∧ b2 i = 0 ∧ a i = 0 := by
      intro i hi1 hij
      by_cases hij_eq : i = j
      · subst hij_eq; dsimp only [S] at hS0; omega
      · have hsum0 : ∑ t ∈ Finset.Ico 1 j, (b1 t + b2 t + a t) * sys.q t = 0 := by
          dsimp only [S] at hS0; omega
        have hterm0 : (b1 i + b2 i + a i) * sys.q i = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum0) i (Finset.mem_Ico.mpr ⟨hi1, by omega⟩)
        have hqne : sys.q i ≠ 0 := by have := sys.q_odd i hi1; omega
        have := (mul_eq_zero.mp hterm0).resolve_right hqne
        omega
    have hh0 : h = 0 := hb1_0.mpr fun i h1 h2 => (hall0 i h1 h2).1
    have hh'0 : h' = 0 := hb2_0.mpr fun i h1 h2 => (hall0 i h1 h2).2.1
    have hkp0 : krest % sys.p j = 0 := by
      rw [hap]
      have hs : ∑ i ∈ Finset.Ico 1 j, a i * sys.q i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [(hall0 i (Finset.mem_Ico.mp hi).1 (le_of_lt (Finset.mem_Ico.mp hi).2)).2.2, zero_mul]
      rw [hs, (hall0 j hj le_rfl).2.2]; simp
    have hcop : Nat.Coprime 11 (sys.p j) :=
      (Nat.coprime_primes prime_eleven (sys.p_prime j hj)).mpr (ne_of_lt (crt_p_gt_11 sys hj))
    have hkdvd : selfMod sys j ∣ krest :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hk11) (Nat.dvd_of_mod_eq_zero hkp0)
    exact ⟨hh0, by rw [hh'0, zero_add, Nat.mod_eq_zero_of_dvd hkdvd]⟩
  -- Every g ∈ G \ {0} equals (h + k) % M with h ∈ Bmod and k ∈ K \ {0}!
  have hcover : ∀ g ∈ G, g ≠ 0 → ∃ h ∈ Bmod, ∃ k ∈ K, k ≠ 0 ∧ (h + k) % selfMod sys j = g := by
    intro g hg hgne
    rw [← hsum, mem_modAdd] at hg
    rcases hg with ⟨h, hh, k, hk, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0
      rw [add_zero] at hgne ⊢
      have hh_lt : h < selfMod sys j := by
        rw [hBmod] at hh; exact hpos_bound hh
      have hhK : h ∈ K := by
        refine mem_modAdd.mpr ⟨h, hBmod ▸ hh, 0, h0_sum _, ?_⟩
        rw [add_zero, Nat.mod_eq_of_lt hh_lt]
      refine ⟨0, Finset.mem_insert_self _ _, h, hhK, ?_, by rw [zero_add]⟩
      intro heq; apply hgne; simp [heq]
    · exact ⟨h, hh, k, hk, hk0, rfl⟩
  exact ⟨hrmem, hBmod, hsum, h0K, huniq0, hcover⟩

/-- Algebraic completeness for `ext(j)` (when `j` is `T`-valid) along an infinite branch `α` of
`T`, covering both the case `rstar < j` (branch avoids `j`) and `rstar = j` (branch visits `j`
and steps to `j^+ = branchCode α (tstar + 1) ≤ R` with `parentNode j^+ = j`). -/
private lemma algebraic_completeness_ext (sys : CRTSystem) {T : Set (List ℕ)} {α : ℕ → ℕ}
    (hα : ∀ m ≥ 1, (List.range m).map α ∈ T) {j R : ℕ} (hj : 1 ≤ j) (hvj : validNode T j)
    {tstar : ℕ} (ht_le : branchCode α tstar ≤ j) (ht_gt : j < branchCode α (tstar + 1))
    (hR : branchCode α (tstar + 1) ≤ R)
    (Bidx : Finset ℕ) (hBidx : ∀ s, s ∈ Bidx ↔ 1 ≤ s ∧ s ≤ R ∧ ∃ t ≥ 1, branchCode α t = s) :
    let rstar := branchCode α tstar
    let M := extMod sys j
    let ej := extUnit sys j
    let gstar := (2 * ej) % M
    let Bmod : Finset ℕ := insert 0 (Bidx.image fun s => sys.q s % M)
    let G := extG2 sys T j
    let K := extK2 sys T j rstar
    rstar ∈ validList T j ∧
    Bmod = extH sys j rstar ∧
    modAdd M Bmod K = G ∧
    (rstar < j →
      gstar ∈ K ∧
      (∀ h ∈ Bmod, ∀ k ∈ K, (h + k) % M = gstar → h = 0 ∧ k = gstar) ∧
      (∀ g ∈ G, g ≠ gstar → ∃ h ∈ Bmod, ∃ k ∈ K, k ≠ gstar ∧ (h + k) % M = g)) ∧
    (rstar = j →
      sys.q (branchCode α (tstar + 1)) % M = ej ∧
      ej ∈ K ∧
      (∀ h ∈ Bmod, ∀ k ∈ K, (h + k) % M = gstar → h = ej ∧ k = ej) ∧
      (∀ g ∈ G, g ≠ gstar → g ≠ ej → ∃ h ∈ Bmod, ∃ k ∈ K, k ≠ ej ∧ (h + k) % M = g)) := by
  intro rstar M ej gstar Bmod G K
  rcases extUnit_spec sys hj with ⟨hej_lt, hej11, hejp, heje⟩
  have hM_pos : 1 ≤ M := by
    have := (sys.p_prime j hj).pos; have := (sys.ell_prime j).pos; unfold M extMod; nlinarith
  have hcop11p : Nat.Coprime 11 (sys.p j) :=
    (Nat.coprime_primes prime_eleven (sys.p_prime j hj)).mpr (ne_of_lt (crt_p_gt_11 sys hj))
  have hcopM : Nat.Coprime (11 * sys.p j) (sys.ell j) :=
    Nat.Coprime.mul_left
      ((Nat.coprime_primes prime_eleven (sys.ell_prime j)).mpr (ne_of_lt (crt_ell_gt_11 sys hj)))
      ((Nat.coprime_primes (sys.p_prime j hj) (sys.ell_prime j)).mpr (ne_of_lt (sys.ell_gt_p j hj)))
  have hcrt_and : ∀ {m n u v : ℕ}, Nat.Coprime m n → u ≡ v [MOD m] → u ≡ v [MOD n] →
      u ≡ v [MOD m * n] := by
    intro m n u v hcop hm hn
    rcases le_total v u with h | h
    · exact ((Nat.modEq_iff_dvd' h).mpr
        (hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp hm.symm)
          ((Nat.modEq_iff_dvd' h).mp hn.symm))).symm
    · exact (Nat.modEq_iff_dvd' h).mpr
        (hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' h).mp hm) ((Nat.modEq_iff_dvd' h).mp hn))
  have hmod_eq : ∀ u v : ℕ, u < M → v < M →
      u % 11 = v % 11 → u % sys.p j = v % sys.p j → u % sys.ell j = v % sys.ell j → u = v := by
    intro u v hu hv h11 hp he
    have h2 : u ≡ v [MOD 11 * sys.p j * sys.ell j] :=
      hcrt_and hcopM (hcrt_and hcop11p h11 hp) he
    have hM_eq : 11 * sys.p j * sys.ell j = M := by unfold M extMod; ring
    rw [hM_eq, Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h2
    exact h2
  have hvalid_r : validNode T rstar := by
    intro i hi
    rw [ancestors_branchCode] at hi
    rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
    rw [decodeNode_branchCode]; exact hα t (Finset.mem_Icc.mp ht).1
  have hrmem : rstar ∈ validList T j := mem_validList_iff.mpr ⟨ht_le, hvalid_r⟩
  have hjmem : j ∈ validList T j := mem_validList_iff.mpr ⟨le_rfl, hvj⟩
  have hM_11 : M = 11 * (sys.p j * sys.ell j) := rfl
  have hM_p : M = sys.p j * (11 * sys.ell j) := by dsimp only [M, extMod]; ring
  have hM_e : M = (11 * sys.p j) * sys.ell j := by dsimp only [M, extMod]; ring
  have hqs_zero : ∀ s > j, parentNode s ≠ j → sys.q s % M = 0 := by
    intro s hs hne
    refine hmod_eq (sys.q s % M) 0 (Nat.mod_lt _ hM_pos) hM_pos ?_ ?_ ?_
    · rw [hM_11, Nat.mod_mul_right_mod, sys.q_mod_11 s (by omega), Nat.zero_mod]
    · rw [hM_p, Nat.mod_mul_right_mod, sys.q_mod_p_lt j s hj hs, Nat.zero_mod]
    · rw [hM_e, Nat.mod_mul_left_mod,
        sys.q_mod_ell_other j s (by omega) (le_of_lt hs) (Ne.symm hne), Nat.zero_mod]
  have hqs_ej : ∀ s > j, parentNode s = j → sys.q s % M = ej := by
    intro s hs heq
    refine hmod_eq (sys.q s % M) ej (Nat.mod_lt _ hM_pos) hej_lt ?_ ?_ ?_
    · rw [hM_11, Nat.mod_mul_right_mod, sys.q_mod_11 s (by omega), hej11]
    · rw [hM_p, Nat.mod_mul_right_mod, sys.q_mod_p_lt j s hj hs, hejp]
    · have hps : sys.q s % sys.ell j = 1 := heq ▸ sys.q_mod_ell_parent s (by omega)
      rw [hM_e, Nat.mod_mul_left_mod, hps, heje]
  have hBmod : Bmod = extH sys j rstar := by
    ext x
    unfold extH
    by_cases hrj : rstar = j
    · have hanc_eq : ancestors j = ancestors rstar := hrj ▸ rfl
      rw [if_pos hrj, hanc_eq]
      have hpar_eq : parentNode (branchCode α (tstar + 1)) = j := by
        rw [parentNode_branchCode_succ]; exact hrj
      simp only [Bmod, Finset.mem_insert, Finset.mem_image, hBidx,
        rstar, ancestors_branchCode, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨s, ⟨_, _, t, ht1, rfl⟩, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · by_cases htle : t ≤ tstar
          · exact Or.inr (Or.inr ⟨branchCode α t, ⟨t, ⟨ht1, htle⟩, rfl⟩, rfl⟩)
          · by_cases ht1' : t = tstar + 1
            · subst ht1'
              exact Or.inl (hqs_ej _ ht_gt hpar_eq)
            · have hsgt : j < branchCode α t :=
                lt_of_lt_of_le ht_gt ((branchCode_strictMono α).monotone (by omega))
              have hpne : parentNode (branchCode α t) ≠ j := by
                rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨u, rfl⟩
                rw [parentNode_branchCode_succ]
                have : j < branchCode α u :=
                  lt_of_lt_of_le ht_gt ((branchCode_strictMono α).monotone (by omega))
                omega
              exact Or.inr (Or.inl (hqs_zero _ hsgt hpne))
      · rintro (rfl | rfl | ⟨s, ⟨t, ⟨ht1, htle⟩, rfl⟩, rfl⟩)
        · right
          exact ⟨branchCode α (tstar + 1),
            ⟨branchCode_pos α (Nat.succ_pos _), hR, tstar + 1, Nat.succ_pos _, rfl⟩,
            hqs_ej _ ht_gt hpar_eq⟩
        · exact Or.inl rfl
        · right
          have hsle : branchCode α t ≤ R :=
            ((branchCode_strictMono α).monotone (by omega : t ≤ tstar + 1)).trans hR
          exact ⟨branchCode α t, ⟨branchCode_pos α ht1, hsle, t, ht1, rfl⟩, rfl⟩
    · rw [if_neg hrj]
      simp only [Bmod, Finset.mem_insert, Finset.mem_image, hBidx,
        rstar, ancestors_branchCode, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨s, ⟨_, _, t, ht1, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · by_cases htle : t ≤ tstar
          · exact Or.inr ⟨branchCode α t, ⟨t, ⟨ht1, htle⟩, rfl⟩, rfl⟩
          · have hsgt : j < branchCode α t :=
              lt_of_lt_of_le ht_gt ((branchCode_strictMono α).monotone (by omega))
            have hpne : parentNode (branchCode α t) ≠ j := by
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨u, rfl⟩
              rw [parentNode_branchCode_succ]
              by_cases hu : u = tstar
              · subst hu; exact hrj
              · have : j < branchCode α u :=
                  lt_of_lt_of_le ht_gt ((branchCode_strictMono α).monotone (by omega))
                omega
            exact Or.inl (hqs_zero _ hsgt hpne)
      · rintro (rfl | ⟨s, ⟨t, ⟨ht1, htle⟩, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · right
          have hsle : branchCode α t ≤ R :=
            ((branchCode_strictMono α).monotone (by omega : t ≤ tstar + 1)).trans hR
          exact ⟨branchCode α t, ⟨branchCode_pos α ht1, hsle, t, ht1, rfl⟩, rfl⟩
  have hsum : modAdd M Bmod K = G := by
    rw [hBmod]
    exact (modSumList_extract M (extH sys j) hrmem (nodup_validList T j)).symm
  have h0_sum : ∀ rs : List ℕ,
      0 ∈ modSumList M (fun r => modAdd M (extH sys j r) (extH sys j r)) rs := by
    intro rs
    induction rs with
    | nil => simp [modSumList]
    | cons r rs ih =>
      have h0r : 0 ∈ extH sys j r := by unfold extH; split_ifs <;> simp
      exact zero_mem_modAdd (zero_mem_modAdd h0r h0r) ih
  have hlt_H : ∀ r, ∀ u ∈ extH sys j r, u < M := by
    intro r u hu
    unfold extH at hu
    split_ifs at hu
    · rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact hej_lt
      · rcases Finset.mem_insert.mp hu' with rfl | himg
        · exact hM_pos
        · rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hM_pos
    · rcases Finset.mem_insert.mp hu with rfl | himg
      · exact hM_pos
      · rcases Finset.mem_image.mp himg with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hM_pos
  -- Helper: u ∈ extH sys j r (r ≤ j) with a = 0 is 0 if e = 0 and ej if e = 1.
  have hgstar_mods : gstar % 11 = 0 ∧ gstar % sys.p j = 0 ∧ gstar % sys.ell j = 2 := by
    have hel_gt2 : 2 < sys.ell j := lt_trans (by norm_num) (crt_ell_gt_11 sys hj)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [gstar]; rw [hM_11, Nat.mod_mul_right_mod, Nat.mul_mod, hej11]
    · dsimp only [gstar]; rw [hM_p, Nat.mod_mul_right_mod, Nat.mul_mod, hejp, mul_zero,
        Nat.zero_mod]
    · dsimp only [gstar]
      rw [hM_e, Nat.mod_mul_left_mod, Nat.mul_mod, heje, mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt hel_gt2]
  have hH_decomp : ∀ r ≤ j, ∀ u ∈ extH sys j r,
      u % 11 = 0 ∧
      ∃ (b : ℕ → ℕ) (e : ℕ),
        (∀ i, 1 ≤ i → i < j → b i ≤ 1) ∧
        b j + e ≤ (if r = j then 1 else 0) ∧
        ((∀ i, 1 ≤ i → i ≤ j → b i = 0) → (e = 0 → u = 0) ∧ (e = 1 → u = ej)) ∧
        u % sys.p j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + b j) % sys.p j ∧
        u % sys.ell j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + e) % sys.ell j := by
    intro r hrj u hu
    have hmp : ∀ v, v % M % sys.p j = v % sys.p j := fun v => by
      rw [hM_p, Nat.mod_mul_right_mod]
    have hme : ∀ v, v % M % sys.ell j = v % sys.ell j := fun v => by
      rw [hM_e, Nat.mod_mul_left_mod]
    have hbase : ∀ v ∈ insert 0 ((ancestors r).image fun i => sys.q i % M),
        v % 11 = 0 ∧
        ∃ (b : ℕ → ℕ) (e : ℕ),
          (∀ i, 1 ≤ i → i < j → b i ≤ 1) ∧
          b j + e ≤ (if r = j then 1 else 0) ∧
          ((∀ i, 1 ≤ i → i ≤ j → b i = 0) → (e = 0 → v = 0) ∧ (e = 1 → v = ej)) ∧
          v % sys.p j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + b j) % sys.p j ∧
          v % sys.ell j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + e) % sys.ell j := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | himg
      · exact ⟨rfl, fun _ => 0, 0, fun _ _ _ => Nat.zero_le _, Nat.zero_le _,
          fun _ => ⟨fun _ => rfl, fun h => by omega⟩, by simp, by simp⟩
      · rcases Finset.mem_image.mp himg with ⟨i₀, hi₀, rfl⟩
        have hi1 := (mem_ancestors_bounds hi₀).1
        have hir := (mem_ancestors_bounds hi₀).2
        have hij := hir.trans hrj
        refine ⟨by rw [hM_11, Nat.mod_mul_right_mod, sys.q_mod_11 i₀ hi1],
          fun i => if i = i₀ then 1 else 0, 0,
          fun i _ _ => by dsimp only; split_ifs <;> omega,
          by
            dsimp only
            by_cases h1 : j = i₀
            · rw [if_pos h1]; by_cases h2 : r = j
              · rw [if_pos h2]
              · rw [if_neg h2]; omega
            · rw [if_neg h1]; by_cases h2 : r = j
              · rw [if_pos h2]; omega
              · rw [if_neg h2],
          fun hall => absurd (hall i₀ hi1 hij) (by simp), ?_, ?_⟩
        · rw [hmp]
          by_cases heq : i₀ = j
          · subst heq
            have hs : ∑ i ∈ Finset.Ico 1 i₀, (if i = i₀ then 1 else 0) * sys.q i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have := (Finset.mem_Ico.mp hi).2; simp [show i ≠ i₀ by omega]
            dsimp only; rw [hs, zero_add, if_pos rfl, sys.q_mod_p_self i₀ hi1,
              Nat.mod_eq_of_lt (sys.p_prime i₀ hi1).one_lt]
          · dsimp only; simp_rw [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨hi1, by omega⟩),
              if_neg (Ne.symm heq), add_zero]
        · rw [hme, add_zero]
          by_cases heq : i₀ = j
          · subst heq
            have hs : ∑ i ∈ Finset.Ico 1 i₀, (if i = i₀ then 1 else 0) * sys.q i = 0 :=
              Finset.sum_eq_zero fun i hi => by
                have := (Finset.mem_Ico.mp hi).2; simp [show i ≠ i₀ by omega]
            rw [hs, Nat.zero_mod,
              sys.q_mod_ell_other i₀ i₀ hi1 le_rfl (ne_of_gt (parentNode_lt hi1))]
          · simp_rw [ite_mul, one_mul, zero_mul]
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨hi1, by omega⟩)]
    unfold extH at hu
    by_cases hr : r = j
    · rw [if_pos hr] at hu
      rcases Finset.mem_insert.mp hu with rfl | hrest
      · exact ⟨hej11, fun _ => 0, 1, fun _ _ _ => Nat.zero_le _, by simp [hr],
          fun _ => ⟨fun h => by omega, fun _ => rfl⟩,
          by simp [hejp], by simp [heje, Nat.mod_eq_of_lt (sys.ell_prime j).one_lt]⟩
      · exact hbase u (hr ▸ hrest)
    · rw [if_neg hr] at hu
      exact hbase u hu
  -- Shared uniqueness-of-gstar lemma: if (h + (h' + krest) % M) % M = gstar, then
  -- b1 = b2 = a = 0 and e1 + e2 + e = 2!
  have hgstar_eq : ∀ {h h' krest : ℕ},
      h ∈ extH sys j rstar → h' ∈ extH sys j rstar →
      krest ∈ modSumList M (fun r => modAdd M (extH sys j r) (extH sys j r))
        ((validList T j).erase rstar) →
      (h + (h' + krest) % M) % M = gstar →
      (rstar < j → h = 0 ∧ (h' + krest) % M = gstar) ∧
      (rstar = j → h = ej ∧ (h' + krest) % M = ej) := by
    intro h h' krest hh hh' hkrest heq
    rcases hH_decomp rstar ht_le h hh with ⟨_, b1, e1, hb1, hbe1, hchar1, h1p, h1e⟩
    rcases hH_decomp rstar ht_le h' hh' with ⟨h'11, b2, e2, hb2, hbe2, hchar2, h2p, h2e⟩
    have hb1j : b1 j ≤ 1 := by split_ifs at hbe1 <;> omega
    have he1 : e1 ≤ if rstar = j then 1 else 0 := by omega
    have hb2j : b2 j ≤ 1 := by split_ifs at hbe2 <;> omega
    have he2 : e2 ≤ if rstar = j then 1 else 0 := by omega
    have hnd_er : ((validList T j).erase rstar).Nodup := (nodup_validList T j).erase rstar
    have ha_bound : ∀ (rs : List ℕ), (∀ r ∈ rs, r ≤ j) →
        ∀ w ∈ modSumList M (fun r => modAdd M (extH sys j r) (extH sys j r)) rs,
        w % 11 = 0 ∧
        ∃ (a' : ℕ → ℕ) (e' : ℕ),
          (∀ i, 1 ≤ i → i < j → a' i ≤ 2 * rs.length) ∧
          a' j + e' ≤ 2 * (rs.filter (· = j)).length ∧
          w % sys.p j = (∑ i ∈ Finset.Ico 1 j, a' i * sys.q i + a' j) % sys.p j ∧
          w % sys.ell j = (∑ i ∈ Finset.Ico 1 j, a' i * sys.q i + e') % sys.ell j := by
      intro rs
      induction rs with
      | nil =>
        intro _ w hw; rw [modSumList, Finset.mem_singleton] at hw; subst hw
        exact ⟨rfl, fun _ => 0, 0, fun _ _ _ => Nat.zero_le _, by simp, by simp, by simp⟩
      | cons r rs ihr =>
        intro hrs w hw
        rw [modSumList, mem_modAdd] at hw
        rcases hw with ⟨x, hx, y, hy, rfl⟩
        rcases mem_modAdd.mp hx with ⟨u1, hu1, u2, hu2, rfl⟩
        have hrj : r ≤ j := hrs r List.mem_cons_self
        rcases hH_decomp r hrj u1 hu1 with ⟨u1_11, c1, f1, hc1, hcf1, _, u1p, u1e⟩
        rcases hH_decomp r hrj u2 hu2 with ⟨u2_11, c2, f2, hc2, hcf2, _, u2p, u2e⟩
        rcases ihr (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) y hy with
          ⟨y11, a', e', ha', hae', yp, ye⟩
        refine ⟨by rw [hM_11, Nat.mod_mul_right_mod, Nat.add_mod ((u1 + u2) % _),
            Nat.mod_mul_right_mod, Nat.add_mod u1, u1_11, u2_11, y11],
          fun i => c1 i + c2 i + a' i, f1 + f2 + e',
          fun i h1 h2 => by
            have := hc1 i h1 h2; have := hc2 i h1 h2; have := ha' i h1 h2
            dsimp only; rw [List.length_cons]; omega,
          by
            dsimp only; rw [List.filter_cons]
            by_cases hr : r = j
            · rw [if_pos hr] at hcf1 hcf2
              have hdec : (r == j) = true := beq_iff_eq.mpr hr
              rw [if_pos (by simpa using hdec), List.length_cons]; omega
            · rw [if_neg hr] at hcf1 hcf2
              have hdec : (r == j) = false := beq_false_of_ne hr
              rw [if_neg (by simpa using hdec)]; omega,
          ?_, ?_⟩
        · have hmp' : ∀ v, v % M % sys.p j = v % sys.p j := fun v => by
            rw [hM_p, Nat.mod_mul_right_mod]
          rw [hmp', Nat.add_mod ((u1 + u2) % M), hmp', Nat.add_mod u1, u1p, u2p, yp]
          simp only [← Nat.add_mod]; congr 1
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
        · have hme' : ∀ v, v % M % sys.ell j = v % sys.ell j := fun v => by
            rw [hM_e, Nat.mod_mul_left_mod]
          rw [hme', Nat.add_mod ((u1 + u2) % M), hme', Nat.add_mod u1, u1e, u2e, ye]
          simp only [← Nat.add_mod]; congr 1
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
    rcases ha_bound _ (fun r hr => (mem_validList_iff.mp (List.mem_of_mem_erase hr)).1)
      krest hkrest with ⟨hk11', a', e', ha', hae', hkp', hke'⟩
    have hlen_er : ((validList T j).erase rstar).length ≤ j + 1 :=
      List.length_erase_le.trans <| by
        classical exact (List.length_filter_le _ _).trans (by simp)
    have hcnt_j : (((validList T j).erase rstar).filter (· = j)).length ≤
        if rstar = j then 0 else 1 := by
      by_cases hr : rstar = j
      · have hnot : j ∉ (validList T j).erase rstar := by
          rw [hr]; exact (nodup_validList T j).not_mem_erase
        have hempty : ((validList T j).erase rstar).filter (· = j) = [] :=
          List.filter_eq_nil_iff.mpr fun x hx h => hnot ((of_decide_eq_true h) ▸ hx)
        rw [if_pos hr, hempty, List.length_nil]
      · rw [if_neg hr]
        have hndf : (((validList T j).erase rstar).filter (· = j)).Nodup := hnd_er.filter _
        rw [← List.toFinset_card_of_nodup hndf]
        have hsub : (((validList T j).erase rstar).filter (· = j)).toFinset ⊆ {j} := by
          intro x hx; rw [List.mem_toFinset, List.mem_filter] at hx
          exact Finset.mem_singleton.mpr (of_decide_eq_true hx.2)
        exact (Finset.card_le_card hsub).trans (by simp)
    -- Deduce b1 i = b2 i = a' i = 0 for all 1 ≤ i ≤ j from the mod p_j equation = 0!
    let Sp : ℕ := ∑ i ∈ Finset.Ico 1 j, (b1 i + b2 i + a' i) * sys.q i + (b1 j + b2 j + a' j)
    have hSp_mod : Sp % sys.p j = 0 := by
      have hmp : ∀ v, v % M % sys.p j = v % sys.p j := fun v => by
        rw [hM_p, Nat.mod_mul_right_mod]
      have h0 : (h + (h' + krest) % M) % sys.p j = 0 := by
        rw [← hmp, heq, hgstar_mods.2.1]
      rw [Nat.add_mod h, hmp, Nat.add_mod h', h1p, h2p, hkp'] at h0
      simp only [← Nat.add_mod] at h0
      convert h0 using 2
      dsimp only [Sp]; simp_rw [add_mul, Finset.sum_add_distrib]; ring
    have hSp_lt : Sp < sys.p j := by
      have htop : b1 j + b2 j + a' j ≤ 4 := by split_ifs at hcnt_j <;> omega
      by_cases hj1 : j = 1
      · subst hj1; have := sys.p_gt_base 1 le_rfl; simp [Sp]; omega
      · have hs : ∑ i ∈ Finset.Ico 1 j, (b1 i + b2 i + a' i) * sys.q i ≤
            (j - 1) * (2 * j + 4) * sys.q (j - 1) := by
          calc ∑ i ∈ Finset.Ico 1 j, (b1 i + b2 i + a' i) * sys.q i
              ≤ ∑ _i ∈ Finset.Ico 1 j, (2 * j + 4) * sys.q (j - 1) :=
                Finset.sum_le_sum fun i hi => Nat.mul_le_mul
                  (by
                    rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
                    have := hb1 i h1 h2; have := hb2 i h1 h2; have := ha' i h1 h2; omega)
                  (by
                    rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
                    by_cases h' : i = j - 1
                    · rw [h']
                    · exact le_of_lt (crt_q_strictMono sys h1 (by omega)))
            _ = (j - 1) * (2 * j + 4) * sys.q (j - 1) := by simp [Nat.card_Ico, mul_assoc]
        have hpq := sys.p_gt_prev_q (j - 1) j (by omega) (by omega)
        have hq1 : 1 ≤ sys.q (j - 1) := by have := sys.q_odd (j - 1) (by omega); omega
        have hcoef : (j - 1) * (2 * j + 4) + 4 ≤ 32 * (j + 2) ^ 2 := by
          calc (j - 1) * (2 * j + 4) + 4
              ≤ j * (2 * j + 4) + 4 :=
                Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le j 1)) 4
            _ ≤ 32 * (j + 2) ^ 2 := by
                have : 32 * (j + 2) ^ 2 = j * (2 * j + 4) + 4 + (30 * j * j + 124 * j + 124) := by
                  ring
                omega
        have hmul : ((j - 1) * (2 * j + 4) + 4) * sys.q (j - 1) ≤
            32 * (j + 2) ^ 2 * sys.q (j - 1) := Nat.mul_le_mul_right _ hcoef
        have h4q : 4 ≤ 4 * sys.q (j - 1) := by omega
        rw [add_mul] at hmul
        dsimp only [Sp]; omega
    have hSp0 : Sp = 0 := by rwa [Nat.mod_eq_of_lt hSp_lt] at hSp_mod
    have hall0 : ∀ i, 1 ≤ i → i ≤ j → b1 i = 0 ∧ b2 i = 0 ∧ a' i = 0 := by
      intro i hi1 hij
      by_cases heqi : i = j
      · subst heqi; dsimp only [Sp] at hSp0; omega
      · have hs0 : ∑ t ∈ Finset.Ico 1 j, (b1 t + b2 t + a' t) * sys.q t = 0 := by
          dsimp only [Sp] at hSp0; omega
        have ht0 := (Finset.sum_eq_zero_iff.mp hs0) i (Finset.mem_Ico.mpr ⟨hi1, by omega⟩)
        have hqne : sys.q i ≠ 0 := by have := sys.q_odd i hi1; omega
        have := (mul_eq_zero.mp ht0).resolve_right hqne; omega
    -- Deduce e1 + e2 + e' = 2 from the mod ell_j equation = 2!
    have he_sum : e1 + e2 + e' = 2 := by
      have hme : ∀ v, v % M % sys.ell j = v % sys.ell j := fun v => by
        rw [show M = (11 * sys.p j) * sys.ell j by unfold M extMod; ring, Nat.mod_mul_left_mod]
      have h2 : (h + (h' + krest) % M) % sys.ell j = 2 := by
        rw [← hme, heq, hgstar_mods.2.2]
      have hs1 : ∑ i ∈ Finset.Ico 1 j, b1 i * sys.q i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [(hall0 i (Finset.mem_Ico.mp hi).1 (le_of_lt (Finset.mem_Ico.mp hi).2)).1, zero_mul]
      have hs2 : ∑ i ∈ Finset.Ico 1 j, b2 i * sys.q i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [(hall0 i (Finset.mem_Ico.mp hi).1 (le_of_lt (Finset.mem_Ico.mp hi).2)).2.1, zero_mul]
      have hs3 : ∑ i ∈ Finset.Ico 1 j, a' i * sys.q i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [(hall0 i (Finset.mem_Ico.mp hi).1 (le_of_lt (Finset.mem_Ico.mp hi).2)).2.2, zero_mul]
      rw [Nat.add_mod h, hme, Nat.add_mod h', h1e, h2e, hke', hs1, hs2, hs3] at h2
      simp only [zero_add, ← Nat.add_mod] at h2
      have he_le : e1 + e2 + e' ≤ 4 := by
        split_ifs at he1 he2 hcnt_j <;> omega
      have hel_gt : 4 < sys.ell j := lt_trans (by norm_num) (crt_ell_gt_11 sys hj)
      rw [← Nat.add_assoc] at h2
      rwa [Nat.mod_eq_of_lt (by omega)] at h2
    have hb1_0 : ∀ i, 1 ≤ i → i ≤ j → b1 i = 0 := fun i h1 h2 => (hall0 i h1 h2).1
    have hb2_0 : ∀ i, 1 ≤ i → i ≤ j → b2 i = 0 := fun i h1 h2 => (hall0 i h1 h2).2.1
    constructor
    · intro hrlt
      have hne : rstar ≠ j := ne_of_lt hrlt
      simp only [if_neg hne] at he1 he2
      have hh0 : h = 0 := (hchar1 hb1_0).1 (by omega)
      rw [hh0, zero_add, Nat.mod_mod] at heq
      exact ⟨hh0, heq⟩
    · intro hreq
      simp only [if_pos hreq] at he1 he2 hcnt_j
      have he'0 : e' = 0 := by omega
      have he1_1 : e1 = 1 := by omega
      have he2_1 : e2 = 1 := by omega
      have hhej : h = ej := (hchar1 hb1_0).2 he1_1
      have hh'ej : h' = ej := (hchar2 hb2_0).2 he2_1
      have hk0 : krest % M = 0 := by
        refine hmod_eq (krest % M) 0 (Nat.mod_lt _ hM_pos) hM_pos ?_ ?_ ?_
        · rw [show M = 11 * (sys.p j * sys.ell j) from rfl, Nat.mod_mul_right_mod, hk11']
        · rw [show M = sys.p j * (11 * sys.ell j) by unfold M extMod; ring, Nat.mod_mul_right_mod,
            hkp', Finset.sum_eq_zero fun i hi => by
              rw [(hall0 i (Finset.mem_Ico.mp hi).1 (le_of_lt (Finset.mem_Ico.mp hi).2)).2.2,
                zero_mul], (hall0 j hj le_rfl).2.2]
        · rw [show M = (11 * sys.p j) * sys.ell j by unfold M extMod; ring, Nat.mod_mul_left_mod,
            hke', Finset.sum_eq_zero fun i hi => by
              rw [(hall0 i (Finset.mem_Ico.mp hi).1 (le_of_lt (Finset.mem_Ico.mp hi).2)).2.2,
                zero_mul], he'0]
      refine ⟨hhej, ?_⟩
      rw [hh'ej, ← Nat.add_mod_mod, hk0, add_zero, Nat.mod_eq_of_lt hej_lt]
  have h0H : 0 ∈ extH sys j rstar := by unfold extH; split_ifs <;> simp
  refine ⟨hrmem, hBmod, hsum, ?_, ?_⟩
  · -- Branch misses j (rstar < j).
    intro hrlt
    have hj_in_er : j ∈ (validList T j).erase rstar :=
      (List.mem_erase_of_ne (ne_of_gt hrlt)).mpr hjmem
    have hgstar_er : gstar ∈ modSumList M
        (fun r => modAdd M (extH sys j r) (extH sys j r)) ((validList T j).erase rstar) := by
      rw [modSumList_extract M (extH sys j) hj_in_er ((nodup_validList T j).erase rstar)]
      have hejH : ej ∈ extH sys j j := by
        unfold extH; rw [if_pos rfl]; exact Finset.mem_insert_self _ _
      refine mem_modAdd.mpr ⟨ej, hejH, ej, ?_, by dsimp only [gstar]; ring_nf⟩
      exact mem_modAdd.mpr ⟨ej, hejH, 0, h0_sum _, by rw [add_zero, Nat.mod_eq_of_lt hej_lt]⟩
    have hgstarK : gstar ∈ K :=
      mem_modAdd.mpr ⟨0, h0H, gstar, hgstar_er,
        by rw [zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ hM_pos)]⟩
    have huniq : ∀ h ∈ Bmod, ∀ k ∈ K, (h + k) % M = gstar → h = 0 ∧ k = gstar := by
      rw [hBmod]
      intro h hh k hk heq
      rcases mem_modAdd.mp hk with ⟨h', hh', krest, hkrest, rfl⟩
      exact (hgstar_eq hh hh' hkrest heq).1 hrlt
    have hcov : ∀ g ∈ G, g ≠ gstar → ∃ h ∈ Bmod, ∃ k ∈ K, k ≠ gstar ∧ (h + k) % M = g := by
      intro g hg hgne
      rw [← hsum, mem_modAdd] at hg
      rcases hg with ⟨h, hh, k, hk, rfl⟩
      by_cases hkg : k = gstar
      · subst hkg
        have hhne : h ≠ 0 := by
          intro hh0; subst hh0; apply hgne
          rw [zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ hM_pos)]
        have hgK : (h + gstar) % M ∈ K :=
          mem_modAdd.mpr ⟨h, hBmod ▸ hh, gstar, hgstar_er, rfl⟩
        exact ⟨0, Finset.mem_insert_self _ _, (h + gstar) % M, hgK, hgne,
          by rw [zero_add, Nat.mod_mod]⟩
      · exact ⟨h, hh, k, hk, hkg, rfl⟩
    exact ⟨hgstarK, huniq, hcov⟩
  · -- Branch visits j (rstar = j).
    intro hreq
    have hq_next : sys.q (branchCode α (tstar + 1)) % M = ej :=
      hqs_ej _ ht_gt (by rw [parentNode_branchCode_succ]; exact hreq)
    have hejH : ej ∈ extH sys j rstar := by
      rw [hreq]; unfold extH; rw [if_pos rfl]; exact Finset.mem_insert_self _ _
    have hejK : ej ∈ K :=
      mem_modAdd.mpr ⟨ej, hejH, 0, h0_sum _, by rw [add_zero, Nat.mod_eq_of_lt hej_lt]⟩
    have huniq : ∀ h ∈ Bmod, ∀ k ∈ K, (h + k) % M = gstar → h = ej ∧ k = ej := by
      rw [hBmod]
      intro h hh k hk heq
      rcases mem_modAdd.mp hk with ⟨h', hh', krest, hkrest, rfl⟩
      exact (hgstar_eq hh hh' hkrest heq).2 hreq
    have hcov : ∀ g ∈ G, g ≠ gstar → g ≠ ej →
        ∃ h ∈ Bmod, ∃ k ∈ K, k ≠ ej ∧ (h + k) % M = g := by
      intro g hg hgne hgej
      rw [← hsum, mem_modAdd] at hg
      rcases hg with ⟨h, hh, k, hk, rfl⟩
      by_cases hke : k = ej
      · subst hke
        have hhne0 : h ≠ 0 := by
          intro h0; subst h0; apply hgej; rw [zero_add, Nat.mod_eq_of_lt hej_lt]
        have hhnee : h ≠ ej := by
          intro he; subst he; apply hgne; dsimp only [gstar]; congr 1; ring
        have hh_lt : h < M := hlt_H rstar h (hBmod ▸ hh)
        have hhK : h ∈ K :=
          mem_modAdd.mpr ⟨h, hBmod ▸ hh, 0, h0_sum _, by rw [add_zero, Nat.mod_eq_of_lt hh_lt]⟩
        exact ⟨ej, hBmod.symm ▸ hejH, h, hhK, hhnee, by rw [Nat.add_comm]⟩
      · exact ⟨h, hh, k, hk, hke, rfl⟩
    exact ⟨hq_next, hejK, huniq, hcov⟩

/-- **Algebraic Soundness Theorem**: if `B ⊆ ℕ` contains `0`, has at least two elements, and
satisfies the `self(j)` difference condition `(B1)` for all `j ≥ 1` and the `ext(j)` extension
condition `(B2)` for all `T`-valid `j ≥ 1`, then `T` has an infinite branch. -/
private lemma algebraic_soundness (sys : CRTSystem) {T : Set (List ℕ)} {B : Set ℕ}
    (hcardB : HasAtLeastTwo B)
    (hB1 : ∀ j ≥ 1, ∀ b ∈ B, ∃ g₁ ∈ selfG2 sys T j, ∃ g₂ ∈ selfG2 sys T j,
      (b + g₂) % selfMod sys j = g₁)
    (hB2 : ∀ j ≥ 1, validNode T j → ∀ bstar ∈ B,
      ∃ b' ∈ B, ∃ y ∈ extG2 sys T j,
        (bstar + y) % extMod sys j ∈ extG2 sys T j ∧
        (b' + y) % extMod sys j = (2 * extUnit sys j) % extMod sys j) :
    HasInfiniteBranch T := by
  -- Step 1: Every b ∈ B is divisible by 11 and admits bounded coefficients mod p_j for all j ≥ 1.
  have hb_mod11 : ∀ b ∈ B, (b : ℤ) % 11 = 0 := by
    intro b hb
    rcases hB1 1 le_rfl b hb with ⟨g₁, hg₁, g₂, hg₂, heq⟩
    have h1 := (selfG2_form sys T le_rfl hg₁).1
    have h2 := (selfG2_form sys T le_rfl hg₂).1
    have h3 : (b + g₂) % 11 = g₁ % 11 := by
      rw [← heq, selfMod, Nat.mod_mul_right_mod]
    have hbn : b % 11 = 0 := by omega
    exact_mod_cast hbn
  have hb_self : ∀ b ∈ B, ∀ j ≥ 1,
      ∃ c : ℕ → ℤ,
        (∀ i, 1 ≤ i → i ≤ j → |c i| ≤ 2 * ((j - i : ℕ) : ℤ) + 2) ∧
        (∀ i, 1 ≤ i → i ≤ j → ¬ validNode T i → c i = 0) ∧
        (sys.p j : ℤ) ∣ ((b : ℤ) - ∑ i ∈ Finset.Ico 1 j, c i * (sys.q i : ℤ) - c j) := by
    intro b hb j hj
    rcases hB1 j hj b hb with ⟨g₁, hg₁, g₂, hg₂, heq⟩
    rcases selfG2_form sys T hj hg₁ with ⟨_, a₁, ha₁, ha₁v, ha₁p⟩
    rcases selfG2_form sys T hj hg₂ with ⟨_, a₂, ha₂, ha₂v, ha₂p⟩
    refine ⟨fun i => (a₁ i : ℤ) - (a₂ i : ℤ), ?_, ?_, ?_⟩
    · intro i hi1 hij
      have h1 : (a₁ i : ℤ) ≤ 2 * ((j - i : ℕ) : ℤ) + 2 := by
        have := ha₁ i hi1 hij; omega
      have h2 : (a₂ i : ℤ) ≤ 2 * ((j - i : ℕ) : ℤ) + 2 := by
        have := ha₂ i hi1 hij; omega
      dsimp only; rw [abs_le]; constructor <;> omega
    · intro i hi1 hij hnv
      simp [ha₁v i hi1 hij hnv, ha₂v i hi1 hij hnv]
    · have hmod : (b + g₂) % sys.p j = g₁ % sys.p j := by
        rw [← heq, selfMod, Nat.mod_mul_left_mod]
      have hmod' : (b + (∑ i ∈ Finset.Ico 1 j, a₂ i * sys.q i + a₂ j)) % sys.p j =
          (∑ i ∈ Finset.Ico 1 j, a₁ i * sys.q i + a₁ j) % sys.p j := by
        rw [Nat.add_mod, ← ha₂p, ← Nat.add_mod, hmod, ha₁p]
      have hdvd : (sys.p j : ℤ) ∣
          (((b + (∑ i ∈ Finset.Ico 1 j, a₂ i * sys.q i + a₂ j) : ℕ) : ℤ) -
            ((∑ i ∈ Finset.Ico 1 j, a₁ i * sys.q i + a₁ j : ℕ) : ℤ)) :=
        Int.ModEq.dvd (by exact_mod_cast (Nat.ModEq.symm hmod'))
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      push_cast at hk
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      linarith
  -- Helper bound: |∑_{1 ≤ i < k} e_i q_i| < p_k - 10 whenever |e_i| ≤ 4 k + 4.
  have hsum_lt_p : ∀ (k : ℕ), 1 ≤ k → ∀ (e : ℕ → ℤ),
      (∀ i, 1 ≤ i → i < k → |e i| ≤ 4 * (k : ℤ) + 4) →
      |∑ i ∈ Finset.Ico 1 k, e i * (sys.q i : ℤ)| + 10 < (sys.p k : ℤ) := by
    intro k hk e he
    by_cases hk1 : k = 1
    · subst hk1
      have : 32 * 9 * 11 < sys.p 1 := sys.p_gt_base 1 le_rfl
      simp; omega
    · have h1 : |∑ i ∈ Finset.Ico 1 k, e i * (sys.q i : ℤ)| ≤
          ∑ i ∈ Finset.Ico 1 k, |e i * (sys.q i : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ i ∈ Finset.Ico 1 k, |e i * (sys.q i : ℤ)| ≤
          ((k - 1 : ℕ) : ℤ) * ((4 * (k : ℤ) + 4) * (sys.q (k - 1) : ℤ)) := by
        calc ∑ i ∈ Finset.Ico 1 k, |e i * (sys.q i : ℤ)|
            ≤ ∑ _i ∈ Finset.Ico 1 k, (4 * (k : ℤ) + 4) * (sys.q (k - 1) : ℤ) := by
              refine Finset.sum_le_sum fun i hi => ?_
              rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
              rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (sys.q i))]
              refine mul_le_mul (he i hi1 hik) ?_ (Nat.cast_nonneg _) (by omega)
              have hqle : sys.q i ≤ sys.q (k - 1) := by
                by_cases h' : i = k - 1
                · rw [h']
                · exact le_of_lt (crt_q_strictMono sys hi1 (by omega))
              exact_mod_cast hqle
          _ = ((k - 1 : ℕ) : ℤ) * ((4 * (k : ℤ) + 4) * (sys.q (k - 1) : ℤ)) := by
              simp [Nat.card_Ico]
      have hpg : (32 * (k + 2) ^ 2 * sys.q (k - 1) : ℤ) < (sys.p k : ℤ) := by
        exact_mod_cast sys.p_gt_prev_q (k - 1) k (by omega) (by omega)
      have hqpos : (1 : ℤ) ≤ (sys.q (k - 1) : ℤ) := by
        have := sys.q_odd (k - 1) (by omega); omega
      have hkle : ((k - 1 : ℕ) : ℤ) ≤ (k : ℤ) := by omega
      nlinarith
  have hdvd_zero : ∀ {m x : ℤ}, 0 < m → |x| < m → m ∣ x → x = 0 := by
    intro m x hm habs ⟨k, hk⟩
    subst hk
    rw [abs_mul, abs_of_pos hm] at habs
    by_cases hk0 : k = 0
    · simp [hk0]
    · have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk0
      nlinarith
  have h11_sum_dvd : ∀ (s : Finset ℕ) (e : ℕ → ℤ), (∀ i ∈ s, 1 ≤ i) →
      (11 : ℤ) ∣ ∑ i ∈ s, e i * (sys.q i : ℤ) := by
    intro s e hs
    refine Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right ?_ _
    exact Int.dvd_of_emod_eq_zero (by exact_mod_cast sys.q_mod_11 i (hs i hi))
  -- Step 2 (Downward CRT induction): every b ∈ B has an expansion b = ∑_{1 ≤ i ≤ m} d_i q_i
  -- with |d_i| ≤ 2 for all i and d_i = 0 whenever i ∉ V(T)!
  have hb_expand : ∀ b ∈ B, ∃ (m : ℕ) (d : ℕ → ℤ),
      (∀ i, |d i| ≤ 2) ∧
      (∀ i, i = 0 ∨ m < i → d i = 0) ∧
      (∀ i, 1 ≤ i → ¬ validNode T i → d i = 0) ∧
      (b : ℤ) = ∑ i ∈ Finset.Icc 1 m, d i * (sys.q i : ℤ) := by
    intro b hb
    let m : ℕ := 2 * b + 1
    have hpm : 2 * (b : ℤ) + 10 < (sys.p (m + 1) : ℤ) := by
      have := sys.p_gt_base (m + 1) (Nat.succ_pos m)
      have : (m : ℤ) = 2 * (b : ℤ) + 1 := by push_cast [m]; ring
      nlinarith
    rcases hb_self b hb (m + 1) (Nat.succ_pos m) with ⟨c0, hc0, hc0v, hc0d⟩
    have hlt0 : |(b : ℤ) - ∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ) - c0 (m + 1)| <
        (sys.p (m + 1) : ℤ) := by
      have hsum_b := hsum_lt_p (m + 1) (Nat.succ_pos m) c0 fun i hi1 hik => by
        have := hc0 i hi1 (le_of_lt hik); omega
      have hcm1 : |c0 (m + 1)| ≤ 2 := by simpa using hc0 (m + 1) (Nat.succ_pos m) le_rfl
      have h1 : |(b : ℤ) - ∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ) - c0 (m + 1)| ≤
          (b : ℤ) + |∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ)| + |c0 (m + 1)| := by
        have htri1 := abs_sub ((b : ℤ) - ∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ))
          (c0 (m + 1))
        have htri2 := abs_sub (b : ℤ) (∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ))
        have hbabs : |(b : ℤ)| = (b : ℤ) := abs_of_nonneg (Nat.cast_nonneg _)
        linarith
      -- Tighten to (1/2) p + (1/4) p < p:
      by_cases hm0 : m = 0
      · omega
      · have hqbound : |∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ)| ≤
            ((m : ℤ) * ((2 * (m : ℤ) + 4) * (sys.q m : ℤ))) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i ∈ Finset.Ico 1 (m + 1), |c0 i * (sys.q i : ℤ)|
              ≤ ∑ _i ∈ Finset.Ico 1 (m + 1), (2 * (m : ℤ) + 4) * (sys.q m : ℤ) := by
                refine Finset.sum_le_sum fun i hi => ?_
                rcases Finset.mem_Ico.mp hi with ⟨hi1, hik⟩
                rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg (sys.q i))]
                refine mul_le_mul (by have := hc0 i hi1 (le_of_lt hik); omega) ?_
                  (Nat.cast_nonneg _) (by omega)
                have hqle : sys.q i ≤ sys.q m := by
                  by_cases h' : i = m
                  · rw [h']
                  · exact le_of_lt (crt_q_strictMono sys hi1 (by omega))
                exact_mod_cast hqle
            _ = (m : ℤ) * ((2 * (m : ℤ) + 4) * (sys.q m : ℤ)) := by simp [Nat.card_Ico]
        have hpg : (32 * (m + 3) ^ 2 * sys.q m : ℤ) < (sys.p (m + 1) : ℤ) := by
          exact_mod_cast sys.p_gt_prev_q m (m + 1) (by omega) (by omega)
        have hqpos : (1 : ℤ) ≤ (sys.q m : ℤ) := by have := sys.q_odd m (by omega); omega
        have _ := hsum_b
        nlinarith
    have heq0 : (b : ℤ) - ∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ) - c0 (m + 1) = 0 :=
      hdvd_zero (by exact_mod_cast (sys.p_prime (m + 1) (Nat.succ_pos m)).pos) hlt0 hc0d
    have hcm1_0 : c0 (m + 1) = 0 := by
      have hd1 : (11 : ℤ) ∣ (b : ℤ) := Int.dvd_of_emod_eq_zero (hb_mod11 b hb)
      have hd2 : (11 : ℤ) ∣ ∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ) :=
        h11_sum_dvd _ c0 fun i hi => (Finset.mem_Ico.mp hi).1
      have hd3 : (11 : ℤ) ∣ c0 (m + 1) := by
        have : c0 (m + 1) = (b : ℤ) - ∑ i ∈ Finset.Ico 1 (m + 1), c0 i * (sys.q i : ℤ) := by
          linarith
        rw [this]; exact dvd_sub hd1 hd2
      have hle : |c0 (m + 1)| ≤ 2 := by simpa using hc0 (m + 1) (Nat.succ_pos m) le_rfl
      exact hdvd_zero (by norm_num) (by omega) hd3
    have hdown : ∀ t ≤ m, ∃ d : ℕ → ℤ,
        (∀ i, 1 ≤ i → i ≤ m - t → |d i| ≤ 2 * ((m - t - i : ℕ) : ℤ) + 4) ∧
        (∀ i, m - t < i → i ≤ m → |d i| ≤ 2) ∧
        (∀ i, 1 ≤ i → i ≤ m → ¬ validNode T i → d i = 0) ∧
        (b : ℤ) = ∑ i ∈ Finset.Icc 1 m, d i * (sys.q i : ℤ) := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨c0, fun i hi1 him => ?_, fun i h1 h2 => by omega,
          fun i hi1 him hnv => hc0v i hi1 (by omega) hnv, ?_⟩
        · have := hc0 i hi1 (by omega)
          have hsub : m + 1 - i = (m - i) + 1 := by omega
          rw [Nat.sub_zero]; rw [hsub] at this; push_cast at this; linarith
        · have hIco : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
            ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [← hIco]; linarith
      | succ t ih =>
        rcases ih (by omega) with ⟨d, hd_lo, hd_hi, hdv, hdb⟩
        set k := m - t
        have hk1 : 1 ≤ k := by omega
        have hkm : k ≤ m := by omega
        have hdk_le : |d k| ≤ 4 := by simpa [k] using hd_lo k hk1 le_rfl
        rcases hb_self b hb k hk1 with ⟨ck, hck, hckv, hckd⟩
        have hbd_k : (sys.p k : ℤ) ∣
            ((b : ℤ) - ∑ i ∈ Finset.Ico 1 k, d i * (sys.q i : ℤ) - d k) := by
          have hsplit : ∑ i ∈ Finset.Icc 1 m, d i * (sys.q i : ℤ) =
              (∑ i ∈ Finset.Ico 1 k, d i * (sys.q i : ℤ)) + d k * (sys.q k : ℤ) +
                ∑ i ∈ Finset.Icc (k + 1) m, d i * (sys.q i : ℤ) := by
            have hpart1 : Finset.Icc 1 m = Finset.Icc 1 k ∪ Finset.Icc (k + 1) m := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            have hdisj1 : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) m) :=
              Finset.disjoint_left.mpr fun i h1 h2 => by
                simp only [Finset.mem_Icc] at h1 h2; omega
            have hpart2 : Finset.Icc 1 k = insert k (Finset.Ico 1 k) := by
              ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hpart1, Finset.sum_union hdisj1, hpart2,
              Finset.sum_insert (by simp [Finset.mem_Ico])]
            ring
          have hd_qk : (sys.p k : ℤ) ∣ d k * ((sys.q k : ℤ) - 1) := by
            refine dvd_mul_of_dvd_right ?_ _
            have h1 : sys.q k ≡ 1 [MOD sys.p k] := by
              rw [Nat.ModEq, sys.q_mod_p_self k hk1, Nat.mod_eq_of_lt (sys.p_prime k hk1).one_lt]
            exact Int.ModEq.dvd (by exact_mod_cast h1.symm)
          have hd_tail : (sys.p k : ℤ) ∣ ∑ i ∈ Finset.Icc (k + 1) m, d i * (sys.q i : ℤ) :=
            Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right
              (Int.dvd_of_emod_eq_zero (by
                exact_mod_cast sys.q_mod_p_lt k i hk1 (by
                  have := (Finset.mem_Icc.mp hi).1; omega))) _
          have heq_diff : (b : ℤ) - ∑ i ∈ Finset.Ico 1 k, d i * (sys.q i : ℤ) - d k =
              d k * ((sys.q k : ℤ) - 1) + ∑ i ∈ Finset.Icc (k + 1) m, d i * (sys.q i : ℤ) := by
            linarith
          rw [heq_diff]; exact dvd_add hd_qk hd_tail
        have hdiff_dvd : (sys.p k : ℤ) ∣
            ((∑ i ∈ Finset.Ico 1 k, (d i - ck i) * (sys.q i : ℤ)) + (d k - ck k)) := by
          have := dvd_sub hckd hbd_k
          have heq' : (b : ℤ) - ∑ i ∈ Finset.Ico 1 k, ck i * (sys.q i : ℤ) - ck k -
              ((b : ℤ) - ∑ i ∈ Finset.Ico 1 k, d i * (sys.q i : ℤ) - d k) =
              (∑ i ∈ Finset.Ico 1 k, (d i - ck i) * (sys.q i : ℤ)) + (d k - ck k) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
          rwa [heq'] at this
        have hck_le : |ck k| ≤ 2 := by simpa using hck k hk1 le_rfl
        have hdiff_lt : |(∑ i ∈ Finset.Ico 1 k, (d i - ck i) * (sys.q i : ℤ)) + (d k - ck k)| <
            (sys.p k : ℤ) := by
          have hs := hsum_lt_p k hk1 (fun i => d i - ck i) fun i hi1 hik => by
            have h1 := hd_lo i hi1 (le_of_lt hik)
            have h2 := hck i hi1 (le_of_lt hik)
            have htri := abs_sub (d i) (ck i)
            omega
          have htri := abs_add_le (∑ i ∈ Finset.Ico 1 k, (d i - ck i) * (sys.q i : ℤ))
            (d k - ck k)
          have htri2 := abs_sub (d k) (ck k)
          linarith
        have hdiff0 : (∑ i ∈ Finset.Ico 1 k, (d i - ck i) * (sys.q i : ℤ)) + (d k - ck k) = 0 :=
          hdvd_zero (by exact_mod_cast (sys.p_prime k hk1).pos) hdiff_lt hdiff_dvd
        have hdk_eq : d k = ck k := by
          have hd11 : (11 : ℤ) ∣ (d k - ck k) := by
            have hs11 := h11_sum_dvd (Finset.Ico 1 k) (fun i => d i - ck i)
              fun i hi => (Finset.mem_Ico.mp hi).1
            have : d k - ck k = -∑ i ∈ Finset.Ico 1 k, (d i - ck i) * (sys.q i : ℤ) := by
              linarith
            rw [this]; exact hs11.neg_right
          have h6 : |d k - ck k| < 11 := by have := abs_sub (d k) (ck k); omega
          linarith [hdvd_zero (by norm_num) h6 hd11]
        have hsum_eq : ∑ i ∈ Finset.Ico 1 k, d i * (sys.q i : ℤ) =
            ∑ i ∈ Finset.Ico 1 k, ck i * (sys.q i : ℤ) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib] at hdiff0; linarith
        let d' : ℕ → ℤ := fun i => if i < k then ck i else d i
        refine ⟨d', ?_, ?_, ?_, ?_⟩
        · intro i hi1 hi'
          have hik : i < k := by omega
          simp only [d', if_pos hik]
          have := hck i hi1 (le_of_lt hik)
          have hsub : k - i = (m - (t + 1) - i) + 1 := by omega
          rw [hsub] at this; push_cast at this; linarith
        · intro i hi' him
          by_cases hik : i = k
          · subst hik; simp only [d', lt_irrefl, ↓reduceIte, hdk_eq]; exact hck_le
          · have hgt : k < i := by omega
            simp only [d', show ¬ i < k by omega, ↓reduceIte]
            exact hd_hi i hgt him
        · intro i hi1 him hnv
          by_cases hik : i < k
          · simp only [d', if_pos hik]; exact hckv i hi1 (le_of_lt hik) hnv
          · simp only [d', if_neg hik]; exact hdv i hi1 him hnv
        · have hpart : Finset.Icc 1 m = Finset.Ico 1 k ∪ Finset.Icc k m := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Icc k m) :=
            Finset.disjoint_left.mpr fun i h1 h2 => by
              simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega
          rw [hdb, hpart, Finset.sum_union hdisj, Finset.sum_union hdisj]
          congr 1
          · rw [hsum_eq]
            exact Finset.sum_congr rfl fun i hi => by
              simp [d', (Finset.mem_Ico.mp hi).2]
          · exact Finset.sum_congr rfl fun i hi => by
              simp [d', show ¬ i < k by have := (Finset.mem_Icc.mp hi).1; omega]
    rcases hdown m le_rfl with ⟨d, _, hd_hi, hdv, hdb⟩
    let dclean : ℕ → ℤ := fun i => if 1 ≤ i ∧ i ≤ m then d i else 0
    refine ⟨m, dclean, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [dclean]; split_ifs with h
      · exact hd_hi i (by omega) h.2
      · norm_num
    · intro i hi; dsimp only [dclean]; split_ifs with h <;> omega
    · intro i hi1 hnv; dsimp only [dclean]; split_ifs with h
      · exact hdv i hi1 h.2 hnv
      · rfl
    · rw [hdb]
      exact Finset.sum_congr rfl fun i hi => by
        rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩; simp [dclean, h1, h2]
  choose mOf dOf hd_abs hd_supp hd_valid hd_eq using hb_expand
  -- Helper: clean linear-form expansion of extG2 elements (|a i| ≤ 2(j+1), a j + eps ≤ 2).
  have hext_form : ∀ j ≥ 1, validNode T j → ∀ g ∈ extG2 sys T j,
      ∃ (a : ℕ → ℕ) (eps : ℕ),
        (∀ i, 1 ≤ i → i < j → a i ≤ 2 * j + 2) ∧
        a j + eps ≤ 2 ∧
        g % sys.p j = (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + a j) % sys.p j ∧
        g % sys.ell j = (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + eps) % sys.ell j := by
    intro j hj _ g hg
    rcases extUnit_spec sys hj with ⟨_, _, hep, heel⟩
    have hlist : ∀ (rs : List ℕ), (∀ r ∈ rs, r ≤ j) → rs.Nodup →
        ∀ w ∈ modSumList (extMod sys j)
          (fun r => modAdd (extMod sys j) (extH sys j r) (extH sys j r)) rs,
        ∃ (a : ℕ → ℕ) (eps : ℕ),
          (∀ i, 1 ≤ i → i < j → a i ≤ 2 * rs.length) ∧
          a j + eps ≤ (if j ∈ rs then 2 else 0) ∧
          w % sys.p j = (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + a j) % sys.p j ∧
          w % sys.ell j = (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + eps) % sys.ell j := by
      intro rs
      have h1H : ∀ r ≤ j, ∀ u ∈ extH sys j r,
          ∃ (b : ℕ → ℕ) (e : ℕ),
            (∀ i, 1 ≤ i → i < j → b i ≤ 1) ∧
            b j + e ≤ (if r = j then 1 else 0) ∧
            u % sys.p j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + b j) % sys.p j ∧
            u % sys.ell j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + e) % sys.ell j := by
        intro r hrj u hu
        have hmp : ∀ v, v % extMod sys j % sys.p j = v % sys.p j := fun v => by
          rw [extMod, show 11 * (sys.p j * sys.ell j) = sys.p j * (11 * sys.ell j) by ring,
            Nat.mod_mul_right_mod]
        have hme : ∀ v, v % extMod sys j % sys.ell j = v % sys.ell j := fun v => by
          rw [extMod, show 11 * (sys.p j * sys.ell j) = (11 * sys.p j) * sys.ell j by ring,
            Nat.mod_mul_left_mod]
        have hanc : ∀ v ∈ insert 0 ((ancestors r).image fun i => sys.q i % extMod sys j),
            ∃ (b : ℕ → ℕ) (e : ℕ),
              (∀ i, 1 ≤ i → i < j → b i ≤ 1) ∧
              b j + e ≤ (if r = j then 1 else 0) ∧
              v % sys.p j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + b j) % sys.p j ∧
              v % sys.ell j = (∑ i ∈ Finset.Ico 1 j, b i * sys.q i + e) % sys.ell j := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | himg
          · exact ⟨fun _ => 0, 0, fun _ _ _ => Nat.zero_le _, by simp, by simp, by simp⟩
          · rcases Finset.mem_image.mp himg with ⟨i₀, hi₀, rfl⟩
            rcases mem_ancestors_bounds hi₀ with ⟨hi1, hir⟩
            refine ⟨fun i => if i = i₀ then 1 else 0, 0,
              fun i _ _ => by
                dsimp only; by_cases h : i = i₀
                · rw [if_pos h]
                · rw [if_neg h]; exact Nat.zero_le _,
              by
                dsimp only
                by_cases h1 : j = i₀
                · rw [if_pos h1]; by_cases h2 : r = j
                  · rw [if_pos h2]
                  · rw [if_neg h2]; omega
                · rw [if_neg h1]; by_cases h2 : r = j
                  · rw [if_pos h2]; omega
                  · rw [if_neg h2],
              ?_, ?_⟩
            · rw [hmp]
              by_cases heq : i₀ = j
              · subst heq
                have hs : ∑ i ∈ Finset.Ico 1 i₀, (if i = i₀ then 1 else 0) * sys.q i = 0 :=
                  Finset.sum_eq_zero fun i hi => by
                    have := (Finset.mem_Ico.mp hi).2; simp [show i ≠ i₀ by omega]
                dsimp only; rw [hs, zero_add, if_pos rfl, sys.q_mod_p_self i₀ hi1,
                  Nat.mod_eq_of_lt (sys.p_prime i₀ hi1).one_lt]
              · dsimp only; simp_rw [ite_mul, one_mul, zero_mul]
                rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨hi1, by omega⟩),
                  if_neg (Ne.symm heq), add_zero]
            · rw [hme, add_zero]
              by_cases heq : i₀ = j
              · subst heq
                rw [Finset.sum_eq_zero fun i hi => by
                  have := (Finset.mem_Ico.mp hi).2; simp [show i ≠ i₀ by omega],
                  Nat.zero_mod,
                  sys.q_mod_ell_other i₀ i₀ hi1 le_rfl (ne_of_gt (parentNode_lt hi1))]
              · simp_rw [ite_mul, one_mul, zero_mul]
                rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.mpr ⟨hi1, by omega⟩)]
        unfold extH at hu
        by_cases hr : r = j
        · rw [if_pos hr] at hu
          rcases Finset.mem_insert.mp hu with rfl | hrest
          · exact ⟨fun _ => 0, 1, fun _ _ _ => Nat.zero_le _, by simp [hr],
              by simp [hep], by simp [heel, Nat.mod_eq_of_lt (sys.ell_prime j).one_lt]⟩
          · exact hanc u (hr ▸ hrest)
        · rw [if_neg hr] at hu; exact hanc u hu
      induction rs with
      | nil =>
        intro _ _ w hw; rw [modSumList, Finset.mem_singleton] at hw; subst hw
        exact ⟨fun _ => 0, 0, fun _ _ _ => Nat.zero_le _, by simp, by simp, by simp⟩
      | cons r rs ih =>
        intro hrs hnd w hw
        rcases List.nodup_cons.mp hnd with ⟨hr_not, hnd_rs⟩
        rw [modSumList, mem_modAdd] at hw
        rcases hw with ⟨x, hx, y, hy, rfl⟩
        rcases mem_modAdd.mp hx with ⟨u1, hu1, u2, hu2, rfl⟩
        have hrj : r ≤ j := hrs r List.mem_cons_self
        rcases h1H r hrj u1 hu1 with ⟨b1, e1, hb1, hbe1, h1p, h1e⟩
        rcases h1H r hrj u2 hu2 with ⟨b2, e2, hb2, hbe2, h2p, h2e⟩
        rcases ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) hnd_rs y hy with
          ⟨a, e, ha, hae, hyp, hye⟩
        refine ⟨fun i => b1 i + b2 i + a i, e1 + e2 + e,
          fun i h1 h2 => by
            have := hb1 i h1 h2; have := hb2 i h1 h2; have := ha i h1 h2
            dsimp only; rw [List.length_cons]; omega,
          by
            by_cases hr : r = j
            · subst hr; simp only [if_neg hr_not] at hae; simp at hbe1 hbe2 ⊢; omega
            · simp only [if_neg hr] at hbe1 hbe2
              simp only [show (j ∈ r :: rs) ↔ j ∈ rs by simp [Ne.symm hr]]; omega,
          ?_, ?_⟩
        · have hmp : ∀ v, v % extMod sys j % sys.p j = v % sys.p j := fun v => by
            rw [extMod, show 11 * (sys.p j * sys.ell j) = sys.p j * (11 * sys.ell j) by ring,
              Nat.mod_mul_right_mod]
          rw [hmp, Nat.add_mod ((u1 + u2) % _), hmp, Nat.add_mod u1, h1p, h2p, hyp]
          simp only [← Nat.add_mod]; congr 1; simp_rw [add_mul, Finset.sum_add_distrib]; ring
        · have hme : ∀ v, v % extMod sys j % sys.ell j = v % sys.ell j := fun v => by
            rw [extMod, show 11 * (sys.p j * sys.ell j) = (11 * sys.p j) * sys.ell j by ring,
              Nat.mod_mul_left_mod]
          rw [hme, Nat.add_mod ((u1 + u2) % _), hme, Nat.add_mod u1, h1e, h2e, hye]
          simp only [← Nat.add_mod]; congr 1; simp_rw [add_mul, Finset.sum_add_distrib]; ring
    rcases hlist (validList T j) (fun r hr => (mem_validList_iff.mp hr).1)
      (nodup_validList T j) g hg with ⟨a, eps, ha, hae, hp, he⟩
    have hlen : (validList T j).length ≤ j + 1 := by
      classical exact (List.length_filter_le _ _).trans (by simp)
    exact ⟨a, eps, fun i h1 h2 => (ha i h1 h2).trans (by omega),
      hae.trans (by split_ifs <;> omega), hp, he⟩
  -- Helper: expansion of b ∈ B modulo ell_j when all children r > j (parentNode r = j) vanish!
  have hb_mod_ell_no_child : ∀ (b : ℕ) (hb : b ∈ B) (j : ℕ) (hj : 1 ≤ j),
      (∀ r > j, parentNode r = j → dOf b hb r = 0) →
      (sys.ell j : ℤ) ∣ ((b : ℤ) - ∑ i ∈ Finset.Ico 1 j, dOf b hb i * (sys.q i : ℤ)) := by
    intro b hb j hj hno
    rw [hd_eq b hb]
    have hsub : (∑ i ∈ Finset.Icc 1 (mOf b hb), dOf b hb i * (sys.q i : ℤ)) -
        (∑ i ∈ Finset.Ico 1 j, dOf b hb i * (sys.q i : ℤ)) =
        ∑ i ∈ Finset.Icc j (max j (mOf b hb)), dOf b hb i * (sys.q i : ℤ) := by
      let M := max j (mOf b hb)
      have h1 : ∑ i ∈ Finset.Icc 1 (mOf b hb), dOf b hb i * (sys.q i : ℤ) =
          ∑ i ∈ Finset.Icc 1 M, dOf b hb i * (sys.q i : ℤ) :=
        Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun i hi hnot => by
          have hm : mOf b hb < i := by
            simp only [Finset.mem_Icc] at hi hnot; omega
          rw [hd_supp b hb i (Or.inr hm), zero_mul]
      have hpart : Finset.Icc 1 M = Finset.Ico 1 j ∪ Finset.Icc j M := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Ico 1 j) (Finset.Icc j M) :=
        Finset.disjoint_left.mpr fun i a c => by
          simp only [Finset.mem_Ico, Finset.mem_Icc] at a c; omega
      rw [h1, hpart, Finset.sum_union hdisj]; ring
    rw [hsub]
    refine Finset.dvd_sum fun r hr => ?_
    have hrj : j ≤ r := (Finset.mem_Icc.mp hr).1
    by_cases hpar : parentNode r = j
    · have hrgt : j < r := by
        by_contra hle; have heq : r = j := by omega
        subst heq; exact absurd hpar (ne_of_lt (parentNode_lt hj))
      rw [hno r hrgt hpar, zero_mul]; exact dvd_zero _
    · refine dvd_mul_of_dvd_right ?_ _
      exact Int.dvd_of_emod_eq_zero
        (by exact_mod_cast sys.q_mod_ell_other j r (by omega) hrj (Ne.symm hpar))
  -- Step 3 (Child-propagation lemma): if ∃ b ∈ B with d_j(b) ≠ 0, then ∃ r > j with
  -- parentNode r = j, validNode T r, and ∃ b_new ∈ B with d_r(b_new) ≠ 0!
  have hprop : ∀ j ≥ 1, (∃ b : ℕ, ∃ hb : b ∈ B, dOf b hb j ≠ 0) →
      ∃ r : ℕ, 1 ≤ r ∧ parentNode r = j ∧ ∃ b₂ : ℕ, ∃ hb₂ : b₂ ∈ B, dOf b₂ hb₂ r ≠ 0 := by
    intro j hj ⟨bstar, hbs, hdne⟩
    have hvj : validNode T j := by
      by_contra hnv; exact hdne (hd_valid bstar hbs j hj hnv)
    rcases hB2 j hj hvj bstar hbs with ⟨b', hb', y, hy, hz, hby⟩
    rcases hext_form j hj hvj y hy with ⟨a, eps, ha, hae, hyp, hye⟩
    rcases hext_form j hj hvj _ hz with ⟨a', eps', ha', hae', hzp, hze⟩
    -- Deduce (a' j : ℤ) - (a j : ℤ) = dOf bstar hbs j ≠ 0 via congruence modulo p_j and 11!
    have halpha_eq : (a' j : ℤ) - (a j : ℤ) = dOf bstar hbs j := by
      have hmp : (bstar + y) % sys.p j = (bstar + y) % extMod sys j % sys.p j := by
        rw [extMod, show 11 * (sys.p j * sys.ell j) = sys.p j * (11 * sys.ell j) by ring,
          Nat.mod_mul_right_mod]
      rw [hzp, Nat.add_mod, hyp, ← Nat.add_mod] at hmp
      have hd1 : (sys.p j : ℤ) ∣
          ((bstar : ℤ) - ∑ i ∈ Finset.Ico 1 j, ((a' i : ℤ) - (a i : ℤ)) * (sys.q i : ℤ) -
            ((a' j : ℤ) - (a j : ℤ))) := by
        have hmeq : bstar + (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + a j) ≡
            ∑ i ∈ Finset.Ico 1 j, a' i * sys.q i + a' j [MOD sys.p j] := hmp
        rcases (Int.natCast_modEq_iff.mpr hmeq.symm).dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩; push_cast at hk; simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
      have hd2 : (sys.p j : ℤ) ∣
          ((bstar : ℤ) - ∑ i ∈ Finset.Ico 1 j, dOf bstar hbs i * (sys.q i : ℤ) -
            dOf bstar hbs j) := by
        rw [hd_eq bstar hbs]
        let M := max j (mOf bstar hbs)
        have hsumM : ∑ i ∈ Finset.Icc 1 (mOf bstar hbs), dOf bstar hbs i * (sys.q i : ℤ) =
            (∑ i ∈ Finset.Ico 1 j, dOf bstar hbs i * (sys.q i : ℤ)) +
              dOf bstar hbs j * (sys.q j : ℤ) +
              ∑ i ∈ Finset.Icc (j + 1) M, dOf bstar hbs i * (sys.q i : ℤ) := by
          have hs1 : ∑ i ∈ Finset.Icc 1 (mOf bstar hbs), dOf bstar hbs i * (sys.q i : ℤ) =
              ∑ i ∈ Finset.Icc 1 M, dOf bstar hbs i * (sys.q i : ℤ) :=
            Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) fun i hi hnot => by
              simp only [Finset.mem_Icc] at hi hnot
              rw [hd_supp bstar hbs i (Or.inr (by omega)), zero_mul]
          have hp1 : Finset.Icc 1 M = Finset.Icc 1 j ∪ Finset.Icc (j + 1) M := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdj1 : Disjoint (Finset.Icc 1 j) (Finset.Icc (j + 1) M) :=
            Finset.disjoint_left.mpr fun i u v => by
              simp only [Finset.mem_Icc] at u v; omega
          have hp2 : Finset.Icc 1 j = insert j (Finset.Ico 1 j) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hs1, hp1, Finset.sum_union hdj1, hp2,
            Finset.sum_insert (by simp [Finset.mem_Ico])]; ring
        have hdiff : (∑ i ∈ Finset.Icc 1 (mOf bstar hbs), dOf bstar hbs i * (sys.q i : ℤ)) -
            (∑ i ∈ Finset.Ico 1 j, dOf bstar hbs i * (sys.q i : ℤ)) - dOf bstar hbs j =
            dOf bstar hbs j * ((sys.q j : ℤ) - 1) +
              ∑ i ∈ Finset.Icc (j + 1) M, dOf bstar hbs i * (sys.q i : ℤ) := by linarith
        rw [hdiff]
        refine dvd_add (dvd_mul_of_dvd_right ?_ _) (Finset.dvd_sum fun r hr =>
          dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by
            exact_mod_cast sys.q_mod_p_lt j r hj (by
              have := (Finset.mem_Icc.mp hr).1; omega))) _)
        have h1 : sys.q j ≡ 1 [MOD sys.p j] := by
          rw [Nat.ModEq, sys.q_mod_p_self j hj, Nat.mod_eq_of_lt (sys.p_prime j hj).one_lt]
        exact Int.ModEq.dvd (by exact_mod_cast h1.symm)
      have hsub_d := dvd_sub hd1 hd2
      have heq_sub : ((bstar : ℤ) -
          ∑ i ∈ Finset.Ico 1 j, ((a' i : ℤ) - (a i : ℤ)) * (sys.q i : ℤ) -
            ((a' j : ℤ) - (a j : ℤ))) -
          ((bstar : ℤ) - ∑ i ∈ Finset.Ico 1 j, dOf bstar hbs i * (sys.q i : ℤ) -
            dOf bstar hbs j) =
          (∑ i ∈ Finset.Ico 1 j, (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ)) +
            (dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ))) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
      rw [heq_sub] at hsub_d
      have hlt : |(∑ i ∈ Finset.Ico 1 j,
          (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ)) +
          (dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ)))| < (sys.p j : ℤ) := by
        have hs := hsum_lt_p j hj (fun i => dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ)))
          fun i hi1 hij => by
            have h1 := hd_abs bstar hbs i; have := ha i hi1 hij; have := ha' i hi1 hij
            rw [abs_le] at h1 ⊢; omega
        have hd_j := hd_abs bstar hbs j
        have htri := abs_add_le
          (∑ i ∈ Finset.Ico 1 j, (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ))
          (dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ)))
        have : |dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ))| ≤ 4 := by
          rw [abs_le] at hd_j ⊢; omega
        linarith
      have h0 := hdvd_zero (by exact_mod_cast (sys.p_prime j hj).pos) hlt hsub_d
      have hd11 : (11 : ℤ) ∣ (dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ))) := by
        have hs11 := h11_sum_dvd (Finset.Ico 1 j)
          (fun i => dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ)))
          fun i hi => (Finset.mem_Ico.mp hi).1
        have : dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ)) =
            -∑ i ∈ Finset.Ico 1 j,
              (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ) := by linarith
        rw [this]; exact hs11.neg_right
      have hd_j := hd_abs bstar hbs j
      have h4 : |dOf bstar hbs j - ((a' j : ℤ) - (a j : ℤ))| < 11 := by
        rw [abs_le] at hd_j; rw [abs_lt]; omega
      linarith [hdvd_zero (by norm_num) h4 hd11]
    -- Case split on eps ≤ 1 (use b') vs eps = 2 (use bstar)!
    rcases extUnit_spec sys hj with ⟨_, _, _, heje⟩
    by_cases heps : eps ≤ 1
    · -- Use b': if no child r > j with parentNode r = j has d_r(b') ≠ 0, then 11 ∣ (2 - eps)!
      by_contra hnone
      have hno : ∀ r > j, parentNode r = j → dOf b' hb' r = 0 := fun r hr hpar => by
        by_contra hne; exact hnone ⟨r, by omega, hpar, b', hb', hne⟩
      have hd_b' := hb_mod_ell_no_child b' hb' j hj hno
      have hme : (b' + y) % sys.ell j = 2 % sys.ell j := by
        have h1 : (b' + y) % extMod sys j % sys.ell j =
            (2 * extUnit sys j) % extMod sys j % sys.ell j := by rw [hby]
        have hmod : ∀ v, v % extMod sys j % sys.ell j = v % sys.ell j := fun v => by
          rw [extMod, show 11 * (sys.p j * sys.ell j) = (11 * sys.p j) * sys.ell j by ring,
            Nat.mod_mul_left_mod]
        rw [hmod, hmod, Nat.mul_mod, heje, mul_one, Nat.mod_mod] at h1
        exact h1
      rw [Nat.add_mod, hye, ← Nat.add_mod] at hme
      have hd_y : (sys.ell j : ℤ) ∣
          ((b' : ℤ) + ∑ i ∈ Finset.Ico 1 j, (a i : ℤ) * (sys.q i : ℤ) + ((eps : ℤ) - 2)) := by
        have hmeq : b' + (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + eps) ≡ 2 [MOD sys.ell j] := hme
        rcases (Int.natCast_modEq_iff.mpr hmeq.symm).dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩; push_cast at hk; linarith
      have hcomb : (sys.ell j : ℤ) ∣
          ((∑ i ∈ Finset.Ico 1 j, (dOf b' hb' i + (a i : ℤ)) * (sys.q i : ℤ)) +
            ((eps : ℤ) - 2)) := by
        have := dvd_sub hd_y hd_b'
        have heq' : (b' : ℤ) + ∑ i ∈ Finset.Ico 1 j, (a i : ℤ) * (sys.q i : ℤ) + ((eps : ℤ) - 2) -
            ((b' : ℤ) - ∑ i ∈ Finset.Ico 1 j, dOf b' hb' i * (sys.q i : ℤ)) =
            (∑ i ∈ Finset.Ico 1 j, (dOf b' hb' i + (a i : ℤ)) * (sys.q i : ℤ)) +
              ((eps : ℤ) - 2) := by
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
        rwa [heq'] at this
      have hlt : |(∑ i ∈ Finset.Ico 1 j, (dOf b' hb' i + (a i : ℤ)) * (sys.q i : ℤ)) +
          ((eps : ℤ) - 2)| < (sys.ell j : ℤ) := by
        have hs := hsum_lt_p j hj (fun i => dOf b' hb' i + (a i : ℤ)) fun i hi1 hij => by
          have h1 := hd_abs b' hb' i; have := ha i hi1 hij; rw [abs_le] at h1 ⊢; omega
        have hpel : (sys.p j : ℤ) < (sys.ell j : ℤ) := by exact_mod_cast sys.ell_gt_p j hj
        have htri := abs_add_le
          (∑ i ∈ Finset.Ico 1 j, (dOf b' hb' i + (a i : ℤ)) * (sys.q i : ℤ)) ((eps : ℤ) - 2)
        have : |(eps : ℤ) - 2| ≤ 2 := by rw [abs_le]; omega
        linarith
      have h0 := hdvd_zero (by exact_mod_cast (sys.ell_prime j).pos) hlt hcomb
      have hs11 := h11_sum_dvd (Finset.Ico 1 j) (fun i => dOf b' hb' i + (a i : ℤ))
        fun i hi => (Finset.mem_Ico.mp hi).1
      have hd11 : (11 : ℤ) ∣ ((eps : ℤ) - 2) := by
        have : (eps : ℤ) - 2 =
            -∑ i ∈ Finset.Ico 1 j, (dOf b' hb' i + (a i : ℤ)) * (sys.q i : ℤ) := by linarith
        rw [this]; exact hs11.neg_right
      have hzero := hdvd_zero (by norm_num) (by rw [abs_lt]; omega) hd11
      omega
    · -- eps = 2 => a j = 0 => a' j ∈ {1, 2} => eps' ≤ 1 => eps' - eps ∈ {-2, -1}; use bstar!
      have heps2 : eps = 2 := by omega
      have haj0 : a j = 0 := by omega
      have ha'j_pos : 1 ≤ a' j := by
        have : (a' j : ℤ) ≠ 0 := by
          intro h0; apply hdne; linarith
        omega
      have heps'_le : eps' ≤ 1 := by omega
      by_contra hnone
      have hno : ∀ r > j, parentNode r = j → dOf bstar hbs r = 0 := fun r hr hpar => by
        by_contra hne; exact hnone ⟨r, by omega, hpar, bstar, hbs, hne⟩
      have hd_bs := hb_mod_ell_no_child bstar hbs j hj hno
      have hme : (bstar + y) % sys.ell j = (bstar + y) % extMod sys j % sys.ell j := by
        rw [extMod, show 11 * (sys.p j * sys.ell j) = (11 * sys.p j) * sys.ell j by ring,
          Nat.mod_mul_left_mod]
      rw [hze, Nat.add_mod, hye, ← Nat.add_mod] at hme
      have hd_zy : (sys.ell j : ℤ) ∣
          ((bstar : ℤ) - ∑ i ∈ Finset.Ico 1 j, ((a' i : ℤ) - (a i : ℤ)) * (sys.q i : ℤ) -
            ((eps' : ℤ) - (eps : ℤ))) := by
        have hmeq : bstar + (∑ i ∈ Finset.Ico 1 j, a i * sys.q i + eps) ≡
            ∑ i ∈ Finset.Ico 1 j, a' i * sys.q i + eps' [MOD sys.ell j] := hme
        rcases (Int.natCast_modEq_iff.mpr hmeq.symm).dvd with ⟨k, hk⟩
        refine ⟨k, ?_⟩; push_cast at hk; simp_rw [sub_mul, Finset.sum_sub_distrib]; linarith
      have hcomb : (sys.ell j : ℤ) ∣
          ((∑ i ∈ Finset.Ico 1 j,
              (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ)) -
            ((eps' : ℤ) - (eps : ℤ))) := by
        have := dvd_sub hd_bs hd_zy
        have heq' : ((bstar : ℤ) - ∑ i ∈ Finset.Ico 1 j, dOf bstar hbs i * (sys.q i : ℤ)) -
            ((bstar : ℤ) - ∑ i ∈ Finset.Ico 1 j, ((a' i : ℤ) - (a i : ℤ)) * (sys.q i : ℤ) -
              ((eps' : ℤ) - (eps : ℤ))) =
            -((∑ i ∈ Finset.Ico 1 j,
                (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ)) -
              ((eps' : ℤ) - (eps : ℤ))) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
        rw [heq'] at this
        exact dvd_neg.mp this
      have hlt : |(∑ i ∈ Finset.Ico 1 j,
          (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ)) -
          ((eps' : ℤ) - (eps : ℤ))| < (sys.ell j : ℤ) := by
        have hs := hsum_lt_p j hj (fun i => dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ)))
          fun i hi1 hij => by
            have h1 := hd_abs bstar hbs i; have := ha i hi1 hij; have := ha' i hi1 hij
            rw [abs_le] at h1 ⊢; omega
        have hpel : (sys.p j : ℤ) < (sys.ell j : ℤ) := by exact_mod_cast sys.ell_gt_p j hj
        have htri := abs_sub
          (∑ i ∈ Finset.Ico 1 j, (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ))
          ((eps' : ℤ) - (eps : ℤ))
        have : |(eps' : ℤ) - (eps : ℤ)| ≤ 2 := by rw [abs_le]; omega
        linarith
      have h0 := hdvd_zero (by exact_mod_cast (sys.ell_prime j).pos) hlt hcomb
      have hs11 := h11_sum_dvd (Finset.Ico 1 j)
        (fun i => dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ)))
        fun i hi => (Finset.mem_Ico.mp hi).1
      have hd11 : (11 : ℤ) ∣ ((eps' : ℤ) - (eps : ℤ)) := by
        have : (eps' : ℤ) - (eps : ℤ) =
            ∑ i ∈ Finset.Ico 1 j,
              (dOf bstar hbs i - ((a' i : ℤ) - (a i : ℤ))) * (sys.q i : ℤ) := by linarith
        rw [this]; exact hs11
      have hzero := hdvd_zero (by norm_num) (by rw [abs_lt]; omega) hd11
      omega
  -- Step 4: Start from any nonzero b₀ ∈ B and iterate Step 3 to obtain an infinite branch of T!
  have hb0_ex : ∃ b₀ ∈ B, 0 < b₀ := by
    rcases hcardB with ⟨x, hx, y, hy, hne⟩
    by_cases hx0 : x = 0
    · exact ⟨y, hy, by omega⟩
    · exact ⟨x, hx, by omega⟩
  rcases hb0_ex with ⟨b₀, hb₀, hb₀_pos⟩
  have hj0_ex : ∃ j₀ ≥ 1, ∃ b : ℕ, ∃ hb : b ∈ B, dOf b hb j₀ ≠ 0 := by
    by_contra hall
    have hsum0 : ∑ i ∈ Finset.Icc 1 (mOf b₀ hb₀), dOf b₀ hb₀ i * (sys.q i : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h0 : dOf b₀ hb₀ i = 0 := by
          by_contra hne; exact hall ⟨i, (Finset.mem_Icc.mp hi).1, b₀, hb₀, hne⟩
        rw [h0, zero_mul]
    have := (hd_eq b₀ hb₀).trans hsum0
    omega
  rcases hj0_ex with ⟨j₀, hj₀, hwit₀⟩
  let ActiveNode := {j : ℕ // 1 ≤ j ∧ ∃ b : ℕ, ∃ hb : b ∈ B, dOf b hb j ≠ 0}
  have hnext : ∀ u : ActiveNode, {r : ActiveNode // parentNode r.1 = u.1} := fun u =>
    let hex := hprop u.1 u.2.1 u.2.2
    ⟨⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2⟩,
      (Classical.choose_spec hex).2.1⟩
  let chainA : ℕ → ActiveNode := fun t => Nat.rec ⟨j₀, hj₀, hwit₀⟩ (fun _ cur => (hnext cur).1) t
  refine hasInfiniteBranch_of_valid_chain (fun t => (chainA t).1) hj₀ (fun t => ?_) (fun t => ?_)
  · rcases (chainA t).2 with ⟨h1, b, hb, hne⟩
    by_contra hnv; exact hne (hd_valid b hb _ h1 hnv)
  · exact ⟨((hnext (chainA t)).1).2.1, (hnext (chainA t)).2⟩

/-! ## Section 6: Interleaved weighted epoch schedule and coanalytic completeness of `Σ(Z_w)` -/

/-- Decode an integer `g : ℕ` into a gadget `(isExt, j)` with `1 ≤ j ≤ g + 1`. -/
private def decodeGadget (g : ℕ) : Bool × ℕ :=
  (g % 2 == 1, g / 2 + 1)

private def encodeGadget (g : Bool × ℕ) : ℕ :=
  2 * (g.2 - 1) + if g.1 then 1 else 0

private lemma decodeGadget_encodeGadget {g : Bool × ℕ} (hj : 1 ≤ g.2) :
    decodeGadget (encodeGadget g) = g := by
  rcases g with ⟨b, j⟩
  dsimp only at hj
  cases b
  · refine Prod.ext (by simp [decodeGadget, encodeGadget]) ?_
    simp only [decodeGadget, encodeGadget, Bool.false_eq_true, ↓reduceIte]; omega
  · refine Prod.ext (by simp [decodeGadget, encodeGadget, Nat.add_mod]) ?_
    simp only [decodeGadget, encodeGadget, ↓reduceIte]; omega

/-- Epoch gadget pair `(g₁(m), g₂(m))`, visiting every ordered pair infinitely often with
`1 ≤ j₁, j₂ ≤ m + 1`. -/
private def epochPair (m : ℕ) : (Bool × ℕ) × (Bool × ℕ) :=
  let u := (Nat.unpair m).1
  (decodeGadget (Nat.unpair u).1, decodeGadget (Nat.unpair u).2)

private lemma epochPair_bounds (m : ℕ) :
    1 ≤ (epochPair m).1.2 ∧ (epochPair m).1.2 ≤ m + 1 ∧
    1 ≤ (epochPair m).2.2 ∧ (epochPair m).2.2 ≤ m + 1 := by
  dsimp only [epochPair, decodeGadget]
  have h1 := Nat.unpair_left_le m
  have h2 := Nat.unpair_left_le (Nat.unpair m).1
  have h3 := Nat.unpair_right_le (Nat.unpair m).1
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma exists_epochPair_ge (g₁ g₂ : Bool × ℕ) (h₁ : 1 ≤ g₁.2) (h₂ : 1 ≤ g₂.2)
    (m₀ : ℕ) : ∃ m ≥ m₀, epochPair m = (g₁, g₂) := by
  let code := Nat.pair (encodeGadget g₁) (encodeGadget g₂)
  refine ⟨Nat.pair code m₀, Nat.right_le_pair code m₀, ?_⟩
  dsimp only [epochPair]
  rw [Nat.unpair_pair, Nat.unpair_pair, decodeGadget_encodeGadget h₁,
    decodeGadget_encodeGadget h₂]

/-- Interleaved prime-CRT system and weighted geometric epoch schedule adapted to `w`. -/
private structure EpochSchedule (w : ℕ → ℝ) where
  sys : CRTSystem
  e0 : ℕ → ℕ
  len : ℕ → ℕ
  kappa : ℕ → ℕ := fun m =>
    lockErrExp + epsExp (extMod sys (epochPair m).1.2) +
      epsExp (extMod sys (epochPair m).2.2) + 32
  scale : ℕ → ℕ → ℕ := fun m t => 2 ^ (e0 m + t *
    (lockErrExp + epsExp (extMod sys (epochPair m).1.2) +
      epsExp (extMod sys (epochPair m).2.2) + 32))
  kappa_def : ∀ m, kappa m =
    lockErrExp + epsExp (extMod sys (epochPair m).1.2) +
      epsExp (extMod sys (epochPair m).2.2) + 32
  scale_def : ∀ m t, scale m t = 2 ^ (e0 m + t * kappa m)
  len_ge_two : ∀ m, 2 ≤ len m
  e0_ge_kappa : ∀ m, kappa m + m + 32 ≤ e0 m
  e0_prev : ∀ m, 1 ≤ m → scale (m - 1) (len (m - 1) - 1) * 2 ^ kappa m ≤ scale m 0
  e0_mod1 : ∀ m, 160 * extMod sys (epochPair m).1.2 ≤ scale m 0 / 4
  e0_mod2 : ∀ m, 160 * extMod sys (epochPair m).2.2 ≤ scale m 0 / 4
  e0_cheb : ∀ m,
    4 * 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * sys.q (m + 2) + 1) < scale m 0 / 128
  e0_qsmall : ∀ m, 2 ^ (m + 12) * (m + 4) * sys.q (m + 2) ≤ scale m 0
  weight_double : ∀ m,
    2 * partialWeight w (16 * scale m 0) ≤ partialWeight w (16 * scale m (len m - 1))
  q_gap : ∀ m, 2 ^ (m + 16) * (16 * scale m (len m - 1)) < sys.q (m + 3)

/-- Stepwise partial state used to build `EpochSchedule w` by recursion on `m`. -/
private structure PartialSchedule (w : ℕ → ℝ) (m : ℕ) where
  p : ℕ → ℕ
  ell : ℕ → ℕ
  q : ℕ → ℕ
  e0 : ℕ
  len : ℕ
  ell_zero : ell 0 = 5
  p_pr : ∀ i, 1 ≤ i → i ≤ m + 3 → Nat.Prime (p i)
  ell_pr : ∀ k ≤ m + 3, Nat.Prime (ell k)
  p_base : ∀ j, 1 ≤ j → j ≤ m + 3 → 32 * (j + 2) ^ 2 * 11 < p j
  p_exp : ∀ j, 1 ≤ j → j ≤ m + 3 → 2 ^ j * (2 * j + 4) ^ (2 * j + 4) < p j
  p_prev_q : ∀ i j, 1 ≤ i → i < j → j ≤ m + 3 → 32 * (j + 2) ^ 2 * q i < p j
  p_prev_ell : ∀ k j, 1 ≤ j → k < j → j ≤ m + 3 → 32 * (j + 2) ^ 2 * ell k < p j
  ell_gt : ∀ j, 1 ≤ j → j ≤ m + 3 → p j < ell j
  q_gt : ∀ j, 1 ≤ j → j ≤ m + 3 → 32 * (j + 2) ^ 2 * ell j < q j
  q_odd : ∀ j, 1 ≤ j → j ≤ m + 3 → q j % 2 = 1
  q_11 : ∀ j, 1 ≤ j → j ≤ m + 3 → q j % 11 = 0
  q_pself : ∀ j, 1 ≤ j → j ≤ m + 3 → q j % p j = 1
  q_plt : ∀ i j, 1 ≤ i → i < j → j ≤ m + 3 → q j % p i = 0
  q_epar : ∀ j, 1 ≤ j → j ≤ m + 3 → q j % ell (parentNode j) = 1
  q_eoth : ∀ k j, 1 ≤ j → j ≤ m + 3 → k ≤ j → k ≠ parentNode j → q j % ell k = 0
  len_ge : 2 ≤ len
  e0_spec :
    let kap := lockErrExp +
      epsExp (11 * (p (epochPair m).1.2 * ell (epochPair m).1.2)) +
      epsExp (11 * (p (epochPair m).2.2 * ell (epochPair m).2.2)) + 32
    let N0 := 2 ^ e0
    let Nlast := 2 ^ (e0 + (len - 1) * kap)
    kap + m + 32 ≤ e0 ∧
    160 * (11 * (p (epochPair m).1.2 * ell (epochPair m).1.2)) ≤ N0 / 4 ∧
    160 * (11 * (p (epochPair m).2.2 * ell (epochPair m).2.2)) ≤ N0 / 4 ∧
    4 * 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * q (m + 2) + 1) < N0 / 128 ∧
    2 ^ (m + 12) * (m + 4) * q (m + 2) ≤ N0 ∧
    2 * partialWeight w (16 * N0) ≤ partialWeight w (16 * Nlast) ∧
    2 ^ (m + 16) * (16 * Nlast) < q (m + 3)

/-- Given `w` and a partial CRT state up to `m + 2` plus a lower bound `prevLast`, choose
`(e0, len)` for epoch `m` and extend the CRT state to `m + 3`. -/
private lemma exists_epoch_params {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (m prevLast M₁ M₂ qR : ℕ) :
    let kap := lockErrExp + epsExp M₁ + epsExp M₂ + 32
    ∃ e0 len : ℕ,
      2 ≤ len ∧
      kap + m + 32 ≤ e0 ∧
      prevLast * 2 ^ kap ≤ 2 ^ e0 ∧
      160 * M₁ ≤ 2 ^ e0 / 4 ∧
      160 * M₂ ≤ 2 ^ e0 / 4 ∧
      4 * 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * qR + 1) < 2 ^ e0 / 128 ∧
      2 ^ (m + 12) * (m + 4) * qR ≤ 2 ^ e0 ∧
      2 * partialWeight w (16 * 2 ^ e0) ≤
        partialWeight w (16 * 2 ^ (e0 + (len - 1) * kap)) := by
  intro kap
  let big : ℕ :=
    prevLast + 640 * M₁ + 640 * M₂ +
      1024 * 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * qR + 1) +
      2 ^ (m + 12) * (m + 4) * qR + 1024
  let e0 : ℕ := big + kap + m + 32
  have hbig_lt : big < 2 ^ big := Nat.lt_two_pow_self
  have hpow_split : 2 ^ big * 2 ^ kap ≤ 2 ^ e0 := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by dsimp only [e0]; omega)
  have hbig_le : big ≤ 2 ^ e0 :=
    (le_of_lt hbig_lt).trans (Nat.pow_le_pow_right (by omega) (by dsimp only [e0]; omega))
  have hkap_pos : 1 ≤ kap := by dsimp only [kap]; omega
  obtain ⟨Nstar, hNstar⟩ :=
    Filter.tendsto_atTop_atTop.mp (partialWeight_tendsto_atTop hw)
      (2 * partialWeight w (16 * 2 ^ e0))
  let len : ℕ := Nstar + 2
  have hN_ge : Nstar ≤ 16 * 2 ^ (e0 + (len - 1) * kap) := by
    have h1 : Nstar ≤ e0 + (len - 1) * kap := by
      have : len - 1 = Nstar + 1 := by dsimp only [len]; omega
      rw [this]; nlinarith
    have h2 : Nstar ≤ 2 ^ (e0 + (len - 1) * kap) :=
      h1.trans (le_of_lt Nat.lt_two_pow_self)
    omega
  refine ⟨e0, len, by dsimp only [len]; omega, by dsimp only [e0]; omega, ?_, ?_, ?_, ?_, ?_,
    hNstar _ hN_ge⟩
  · exact (Nat.mul_le_mul_right _
      ((by dsimp only [big]; omega : prevLast ≤ big).trans (le_of_lt hbig_lt))).trans hpow_split
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr
      ((by dsimp only [big]; omega : 160 * M₁ * 4 ≤ big).trans hbig_le)
  · exact (Nat.le_div_iff_mul_le (by omega)).mpr
      ((by dsimp only [big]; omega : 160 * M₂ * 4 ≤ big).trans hbig_le)
  · set Q := 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * qR + 1)
    have hbig_Q : (4 * Q + 1) * 128 ≤ big := by
      have h1024 : 1024 * 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * qR + 1) = 1024 * Q := by
        dsimp only [Q]; ring
      dsimp only [big]; rw [h1024]; omega
    have h1 : (4 * Q + 1) * 128 ≤ 2 ^ e0 := hbig_Q.trans hbig_le
    have hmul : 4 * 2 ^ ((m + 2) + 2 * (m + 4)) * (2 * qR + 1) = 4 * Q := by
      dsimp only [Q]; ring
    rw [hmul]
    exact (Nat.lt_div_iff_mul_lt (by omega)).mpr (by omega)
  · exact ((by dsimp only [big]; omega : _ ≤ big).trans hbig_le)

/-- Unconditional existence of an interleaved `EpochSchedule w` for any `IsWeightSequence w`. -/
private lemma prime_five : Nat.Prime 5 :=
  Nat.prime_def_lt.mpr ⟨by omega, fun m hmlt hmdvd => by
    rcases hmdvd with ⟨k, hk⟩
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> omega⟩

private lemma exists_partialSchedule_zero {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    Nonempty (PartialSchedule w 0) := by
  have hp11 : ∀ {j x : ℕ}, 32 * (j + 2) ^ 2 * 11 < x → 11 < x := fun {j x} h => by
    have : 1 ≤ (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hord : ∀ {i x y : ℕ}, 32 * (i + 2) ^ 2 * x < y → x < y := fun {i x y} h => by
    have : 1 ≤ 32 * (i + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  -- Base step `m = 0`: construct `(p 1, ell 1, q 1)`, `(p 2, ell 2, q 2)`, epoch `0`, and `j = 3`.
  let ellInit : ℕ → ℕ := fun k => if k = 0 then 5 else 0
  obtain ⟨p1, ell1, q1, hp1, he1, hpb1, hpe1, _, hpell1, hlt1, hqg1, _, hqo1, hq11_1, hqps1,
    _, hqep1, hqeo1, hqej1⟩ :=
    exists_crt_step 1 le_rfl (fun _ => 0) ellInit (fun _ => 0) 0 rfl
      (fun i h1 h2 => by omega)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; exact ⟨prime_five, fun h => by omega⟩)
      (fun i k h1 h2 h3 => by omega)
  let pA : ℕ → ℕ := fun i => if i = 1 then p1 else 0
  let eA : ℕ → ℕ := fun k => if k = 0 then 5 else if k = 1 then ell1 else 0
  let qA : ℕ → ℕ := fun i => if i = 1 then q1 else 0
  obtain ⟨p2, ell2, q2, hp2, he2, hpb2, hpe2, hpq2, hpell2, hlt2, hqg2, _, hqo2, hq11_2, hqps2,
    hqpl2, hqep2, hqeo2, hqej2⟩ :=
    exists_crt_step 2 (by omega) pA eA qA 0 rfl
      (fun i h1 h2 => by
        have hi : i = 1 := by omega
        subst hi; exact ⟨hp1, hp11 hpb1⟩)
      (fun k hk => by
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨prime_five, fun h => by omega⟩
        · have hk1 : k = 1 := by omega
          subst hk1; exact ⟨he1, fun _ => hlt1⟩)
      (fun i k h1 h2 h3 => by omega)
  let pB : ℕ → ℕ := fun i => if i = 1 then p1 else if i = 2 then p2 else 0
  let eB : ℕ → ℕ := fun k =>
    if k = 0 then 5 else if k = 1 then ell1 else if k = 2 then ell2 else 0
  let qB : ℕ → ℕ := fun i => if i = 1 then q1 else if i = 2 then q2 else 0
  obtain ⟨e0_0, len_0, hlen0, he0k0, _, he0m1_0, he0m2_0, he0c0, he0q0, hw0⟩ :=
    exists_epoch_params hw 0 0
      (11 * (pB (epochPair 0).1.2 * eB (epochPair 0).1.2))
      (11 * (pB (epochPair 0).2.2 * eB (epochPair 0).2.2))
      (qB 2)
  let kap0 := lockErrExp +
    epsExp (11 * (pB (epochPair 0).1.2 * eB (epochPair 0).1.2)) +
    epsExp (11 * (pB (epochPair 0).2.2 * eB (epochPair 0).2.2)) + 32
  obtain ⟨p3, ell3, q3, hp3, he3, hpb3, hpe3, hpq3, hpell3, hlt3, hqg3, hqfl3, hqo3, hq11_3,
    hqps3, hqpl3, hqep3, hqeo3, hqej3⟩ :=
    exists_crt_step 3 (by omega) pB eB qB
      (2 ^ 16 * (16 * 2 ^ (e0_0 + (len_0 - 1) * kap0))) rfl
      (fun i h1 h2 => by
        have : i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl
        · exact ⟨hp1, hp11 hpb1⟩
        · exact ⟨hp2, hp11 hpb2⟩)
      (fun k hk => by
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact ⟨prime_five, fun h => by omega⟩
        · exact ⟨he1, fun _ => hlt1⟩
        · exact ⟨he2, fun _ => hlt2⟩)
      (fun i k h1 h2 h3 => by
        have hi : i = 2 := by omega
        have hk : k = 1 := by omega
        subst hi hk; exact hord (hpell2 1 (by omega)))
  have hbase : PartialSchedule w 0 := by
    let pC : ℕ → ℕ := fun i =>
      if i = 1 then p1 else if i = 2 then p2 else if i = 3 then p3 else 0
    let eC : ℕ → ℕ := fun k =>
      if k = 0 then 5 else if k = 1 then ell1 else if k = 2 then ell2 else if k = 3 then ell3 else 0
    let qC : ℕ → ℕ := fun i =>
      if i = 1 then q1 else if i = 2 then q2 else if i = 3 then q3 else 0
    have hp12 : ∀ j, 1 ≤ j → j ≤ 2 → pC j = pB j ∧ eC j = eB j ∧ qC j = qB j := by
      intro j h1 h2
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> simp [pC, pB, eC, eB, qC, qB]
    have hpar1 : parentNode 1 = 0 := by have := parentNode_lt (le_rfl : 1 ≤ 1); omega
    have hpar2 : parentNode 2 < 2 := parentNode_lt (by omega)
    have hpar3 : parentNode 3 < 3 := parentNode_lt (by omega)
    have heC_eA : ∀ k < 2, eC k = eA k := fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [eC, eA]
    have heC_eB : ∀ k < 3, eC k = eB k := fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> simp [eC, eB]
    refine
      { p := pC, ell := eC, q := qC, e0 := e0_0, len := len_0
        ell_zero := rfl
        p_pr := fun i h1 h2 => by
          have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hp1, hp2, hp3]
        ell_pr := fun k hk => by
          have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases this with rfl | rfl | rfl | rfl
          exacts [prime_five, he1, he2, he3]
        p_base := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hpb1, hpb2, hpb3]
        p_exp := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hpe1, hpe2, hpe3]
        p_prev_q := fun i j h1 hij hj => by
          have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hpq2 1 le_rfl (by omega)
          · exact hpq3 1 le_rfl (by omega)
          · exact hpq3 2 (by omega) (by omega)
        p_prev_ell := fun k j h1 hkj hj => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl
          · have hk0 : k = 0 := by omega
            subst hk0; exact hpell1 0 (by omega)
          · rw [heC_eA k hkj]; exact hpell2 k hkj
          · rw [heC_eB k hkj]; exact hpell3 k hkj
        ell_gt := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hlt1, hlt2, hlt3]
        q_gt := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hqg1, hqg2, hqg3]
        q_odd := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hqo1, hqo2, hqo3]
        q_11 := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hq11_1, hq11_2, hq11_3]
        q_pself := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl; exacts [hqps1, hqps2, hqps3]
        q_plt := fun i j h1 hij hj => by
          have : (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by omega
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hqpl2 1 le_rfl (by omega)
          · exact hqpl3 1 le_rfl (by omega)
          · exact hqpl3 2 (by omega) (by omega)
        q_epar := fun j h1 h2 => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl
          · rw [hpar1] at hqep1 ⊢; exact hqep1
          · rw [heC_eA _ hpar2]; exact hqep2
          · rw [heC_eB _ hpar3]; exact hqep3
        q_eoth := fun k j h1 hj hkj hne => by
          have : j = 1 ∨ j = 2 ∨ j = 3 := by omega
          rcases this with rfl | rfl | rfl
          · by_cases hk1 : k = 1
            · subst hk1; exact hqej1
            · have hk0 : k = 0 := by omega
              subst hk0; exact absurd hpar1.symm hne
          · by_cases hk2 : k = 2
            · subst hk2; exact hqej2
            · rw [heC_eA k (by omega)]; exact hqeo2 k (by omega) hne
          · by_cases hk3 : k = 3
            · subst hk3; exact hqej3
            · rw [heC_eB k (by omega)]; exact hqeo3 k (by omega) hne
        len_ge := hlen0
        e0_spec := ?_ }
    rcases epochPair_bounds 0 with ⟨hb1a, hb1b, hb2a, hb2b⟩
    rcases hp12 _ hb1a (by omega) with ⟨h1p, h1e, _⟩
    rcases hp12 _ hb2a (by omega) with ⟨h2p, h2e, _⟩
    have hq2eq : qC 2 = qB 2 := rfl
    have hq3eq : qC 3 = q3 := rfl
    simp only [h1p, h1e, h2p, h2e, hq2eq, hq3eq]
    exact ⟨he0k0, he0m1_0, he0m2_0, he0c0, he0q0, hw0, by simpa [kap0] using hqfl3⟩
  exact ⟨hbase⟩

private lemma exists_partialSchedule_step {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (m : ℕ) (st : PartialSchedule w m) :
    ∃ st' : PartialSchedule w (m + 1),
      (∀ i ≤ m + 3, st'.p i = st.p i ∧ st'.ell i = st.ell i ∧ st'.q i = st.q i) ∧
      let kapPrev := lockErrExp +
        epsExp (11 * (st.p (epochPair m).1.2 * st.ell (epochPair m).1.2)) +
        epsExp (11 * (st.p (epochPair m).2.2 * st.ell (epochPair m).2.2)) + 32
      let kapNext := lockErrExp +
        epsExp (11 * (st'.p (epochPair (m + 1)).1.2 * st'.ell (epochPair (m + 1)).1.2)) +
        epsExp (11 * (st'.p (epochPair (m + 1)).2.2 * st'.ell (epochPair (m + 1)).2.2)) + 32
      2 ^ (st.e0 + (st.len - 1) * kapPrev) * 2 ^ kapNext ≤ 2 ^ st'.e0 := by
  have hp11 : ∀ {j x : ℕ}, 32 * (j + 2) ^ 2 * 11 < x → 11 < x := fun {j x} h => by
    have : 1 ≤ (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hord : ∀ {i x y : ℕ}, 32 * (i + 2) ^ 2 * x < y → x < y := fun {i x y} h => by
    have : 1 ≤ 32 * (i + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hrun : ∃ st' : PartialSchedule w (m + 1),
      (∀ i ≤ m + 3, st'.p i = st.p i ∧ st'.ell i = st.ell i ∧ st'.q i = st.q i) ∧
      let kapPrev := lockErrExp +
        epsExp (11 * (st.p (epochPair m).1.2 * st.ell (epochPair m).1.2)) +
        epsExp (11 * (st.p (epochPair m).2.2 * st.ell (epochPair m).2.2)) + 32
      let kapNext := lockErrExp +
        epsExp (11 * (st'.p (epochPair (m + 1)).1.2 * st'.ell (epochPair (m + 1)).1.2)) +
        epsExp (11 * (st'.p (epochPair (m + 1)).2.2 * st'.ell (epochPair (m + 1)).2.2)) + 32
      2 ^ (st.e0 + (st.len - 1) * kapPrev) * 2 ^ kapNext ≤ 2 ^ st'.e0 := by
    -- Construct epoch `m + 1` and prime triple `jNew = m + 4`.
    let kapPrev := lockErrExp +
      epsExp (11 * (st.p (epochPair m).1.2 * st.ell (epochPair m).1.2)) +
      epsExp (11 * (st.p (epochPair m).2.2 * st.ell (epochPair m).2.2)) + 32
    let prevLast := 2 ^ (st.e0 + (st.len - 1) * kapPrev)
    let M₁ := 11 * (st.p (epochPair (m + 1)).1.2 * st.ell (epochPair (m + 1)).1.2)
    let M₂ := 11 * (st.p (epochPair (m + 1)).2.2 * st.ell (epochPair (m + 1)).2.2)
    let kapNext := lockErrExp + epsExp M₁ + epsExp M₂ + 32
    have hex1 := exists_epoch_params hw (m + 1) prevLast M₁ M₂ (st.q (m + 3))
    let e0' := Classical.choose hex1
    let hex1' := Classical.choose_spec hex1
    let len' := Classical.choose hex1'
    rcases Classical.choose_spec hex1' with
      ⟨hlen', he0k', he0prev', he0m1', he0m2', he0c', he0q', hw'⟩
    let jNew := m + 4
    have hex2 := exists_crt_step jNew (by omega) st.p st.ell st.q
      (2 ^ ((m + 1) + 16) * (16 * 2 ^ (e0' + (len' - 1) * kapNext))) st.ell_zero
      (fun i h1 h2 => ⟨st.p_pr i h1 (by omega), hp11 (st.p_base i h1 (by omega))⟩)
      (fun k hk => ⟨st.ell_pr k (by omega), fun hk1 => st.ell_gt k hk1 (by omega)⟩)
      (fun i k h1 h2 h3 => hord (st.p_prev_ell k i (by omega) h2 (by omega)))
    let pj := Classical.choose hex2
    let hex2a := Classical.choose_spec hex2
    let ellj := Classical.choose hex2a
    let hex2b := Classical.choose_spec hex2a
    let qj := Classical.choose hex2b
    rcases Classical.choose_spec hex2b with
      ⟨hpj, hellj, hpbj, hpej, hpqj, hpellj, hltj, hqgj, hqflj, hqoj, hq11j, hqpsj, hqplj,
        hqepj, hqeoj, hqejj⟩
    let p' : ℕ → ℕ := fun i => if i = jNew then pj else st.p i
    let ell' : ℕ → ℕ := fun k => if k = jNew then ellj else st.ell k
    let q' : ℕ → ℕ := fun i => if i = jNew then qj else st.q i
    have hpres : ∀ i ≤ m + 3, p' i = st.p i ∧ ell' i = st.ell i ∧ q' i = st.q i := fun i hi => by
      have hne : i ≠ jNew := by omega
      exact ⟨if_neg hne, if_neg hne, if_neg hne⟩
    have hpar_lt : parentNode jNew < jNew := parentNode_lt (by omega)
    rcases epochPair_bounds (m + 1) with ⟨hb1a, hb1b, hb2a, hb2b⟩
    have h1eq := hpres (epochPair (m + 1)).1.2 (by omega)
    have h2eq := hpres (epochPair (m + 1)).2.2 (by omega)
    refine ⟨
      { p := p', ell := ell', q := q', e0 := e0', len := len'
        ell_zero := by dsimp only [ell']; rw [if_neg (by omega)]; exact st.ell_zero
        p_pr := fun i h1 h2 => by
          dsimp only [p']; split_ifs with h
          · exact hpj
          · exact st.p_pr i h1 (by omega)
        ell_pr := fun k hk => by
          dsimp only [ell']; split_ifs with h
          · exact hellj
          · exact st.ell_pr k (by omega)
        p_base := fun j h1 h2 => by
          dsimp only [p']; split_ifs with h
          · subst h; exact hpbj
          · exact st.p_base j h1 (by omega)
        p_exp := fun j h1 h2 => by
          dsimp only [p']; split_ifs with h
          · subst h; exact hpej
          · exact st.p_exp j h1 (by omega)
        p_prev_q := fun i j h1 hij hj => by
          dsimp only [p', q']
          rw [if_neg (by omega : i ≠ jNew)]
          split_ifs with h
          · subst h; exact hpqj i h1 hij
          · exact st.p_prev_q i j h1 hij (by omega)
        p_prev_ell := fun k j h1 hkj hj => by
          dsimp only [p', ell']
          rw [if_neg (by omega : k ≠ jNew)]
          split_ifs with h
          · subst h; exact hpellj k hkj
          · exact st.p_prev_ell k j h1 hkj (by omega)
        ell_gt := fun j h1 h2 => by
          dsimp only [p', ell']; split_ifs with h
          · exact hltj
          · exact st.ell_gt j h1 (by omega)
        q_gt := fun j h1 h2 => by
          dsimp only [q', ell']; split_ifs with h
          · subst h; exact hqgj
          · exact st.q_gt j h1 (by omega)
        q_odd := fun j h1 h2 => by
          dsimp only [q']; split_ifs with h
          · exact hqoj
          · exact st.q_odd j h1 (by omega)
        q_11 := fun j h1 h2 => by
          dsimp only [q']; split_ifs with h
          · exact hq11j
          · exact st.q_11 j h1 (by omega)
        q_pself := fun j h1 h2 => by
          dsimp only [q', p']; split_ifs with h
          · exact hqpsj
          · exact st.q_pself j h1 (by omega)
        q_plt := fun i j h1 hij hj => by
          dsimp only [q', p']; rw [if_neg (by omega : i ≠ jNew)]
          split_ifs with h
          · subst h; exact hqplj i h1 hij
          · exact st.q_plt i j h1 hij (by omega)
        q_epar := fun j h1 h2 => by
          dsimp only [q', ell']
          have hpn : parentNode j ≠ jNew := by have := parentNode_lt h1; omega
          rw [if_neg hpn]
          split_ifs with h
          · subst h; exact hqepj
          · exact st.q_epar j h1 (by omega)
        q_eoth := fun k j h1 hj hkj hne => by
          dsimp only [q', ell']
          by_cases hj' : j = jNew
          · subst hj'; rw [if_pos rfl]
            split_ifs with hk'
            · exact hqejj
            · exact hqeoj k (by omega) hne
          · rw [if_neg hj', if_neg (by omega : k ≠ jNew)]
            exact st.q_eoth k j h1 (by omega) hkj hne
        len_ge := hlen'
        e0_spec := by
          have hqr : q' (m + 1 + 2) = st.q (m + 3) := (hpres (m + 3) le_rfl).2.2
          have hqn : q' (m + 1 + 3) = qj := if_pos rfl
          simp only [h1eq.1, h1eq.2.1, h2eq.1, h2eq.2.1, hqr, hqn]
          exact ⟨he0k', he0m1', he0m2', he0c', he0q', hw', hqflj⟩ },
      hpres, by
        simp only [h1eq.1, h1eq.2.1, h2eq.1, h2eq.2.1]
        exact he0prev'⟩
  exact hrun

private lemma exists_epochSchedule {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    Nonempty (EpochSchedule w) := by
  obtain ⟨hbase⟩ := exists_partialSchedule_zero hw
  obtain ⟨seq, _, hseqS⟩ : ∃ f : ∀ m : ℕ, PartialSchedule w m,
      f 0 = hbase ∧
      ∀ k, f (k + 1) = Classical.choose (exists_partialSchedule_step hw k (f k)) :=
    ⟨fun m => Nat.rec hbase
      (fun k cur => Classical.choose (exists_partialSchedule_step hw k cur)) m,
      rfl, fun _ => rfl⟩
  have hcompat : ∀ m n i, m ≤ n → i ≤ m + 3 →
      (seq n).p i = (seq m).p i ∧ (seq n).ell i = (seq m).ell i ∧ (seq n).q i = (seq m).q i := by
    intro m n i hmn hi
    induction n with
    | zero =>
      have hm0 : m = 0 := by omega
      subst hm0; exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      by_cases hmn' : m ≤ n
      · rcases ih hmn' with ⟨h1, h2, h3⟩
        rcases (Classical.choose_spec (exists_partialSchedule_step hw n (seq n))).1 i
          (by omega) with ⟨g1, g2, g3⟩
        rw [hseqS n]
        exact ⟨g1.trans h1, g2.trans h2, g3.trans h3⟩
      · have : m = n + 1 := by omega
        subst this; exact ⟨rfl, rfl, rfl⟩
  let pLim : ℕ → ℕ := fun i => (seq i).p i
  let ellLim : ℕ → ℕ := fun i => (seq i).ell i
  let qLim : ℕ → ℕ := fun i => (seq i).q i
  have hlim_eq : ∀ m i, i ≤ m + 3 →
      pLim i = (seq m).p i ∧ ellLim i = (seq m).ell i ∧ qLim i = (seq m).q i := fun m i hi => by
    by_cases him : i ≤ m
    · rcases hcompat i m i him (by omega) with ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h2.symm, h3.symm⟩
    · exact hcompat m i i (by omega) hi
  let sys : CRTSystem :=
    { p := pLim, ell := ellLim, q := qLim
      ell_zero := (seq 0).ell_zero
      p_prime := fun j hj => (hlim_eq j j (by omega)).1 ▸ (seq j).p_pr j hj (by omega)
      ell_prime := fun k => (hlim_eq k k (by omega)).2.1 ▸ (seq k).ell_pr k (by omega)
      p_gt_base := fun j hj => (hlim_eq j j (by omega)).1 ▸ (seq j).p_base j hj (by omega)
      p_gt_exp := fun j hj => (hlim_eq j j (by omega)).1 ▸ (seq j).p_exp j hj (by omega)
      p_gt_prev_q := fun i j hi hij => by
        rw [(hlim_eq j i (by omega)).2.2, (hlim_eq j j (by omega)).1]
        exact (seq j).p_prev_q i j hi hij (by omega)
      p_gt_prev_ell := fun k j hj hkj => by
        rw [(hlim_eq j k (by omega)).2.1, (hlim_eq j j (by omega)).1]
        exact (seq j).p_prev_ell k j hj hkj (by omega)
      ell_gt_p := fun j hj => by
        rw [(hlim_eq j j (by omega)).1, (hlim_eq j j (by omega)).2.1]
        exact (seq j).ell_gt j hj (by omega)
      q_gt_ell := fun j hj => by
        rw [(hlim_eq j j (by omega)).2.1, (hlim_eq j j (by omega)).2.2]
        exact (seq j).q_gt j hj (by omega)
      q_odd := fun j hj => (hlim_eq j j (by omega)).2.2 ▸ (seq j).q_odd j hj (by omega)
      q_mod_11 := fun j hj => (hlim_eq j j (by omega)).2.2 ▸ (seq j).q_11 j hj (by omega)
      q_mod_p_self := fun j hj => by
        rw [(hlim_eq j j (by omega)).2.2, (hlim_eq j j (by omega)).1]
        exact (seq j).q_pself j hj (by omega)
      q_mod_p_lt := fun i j hi hij => by
        rw [(hlim_eq j j (by omega)).2.2, (hlim_eq j i (by omega)).1]
        exact (seq j).q_plt i j hi hij (by omega)
      q_mod_ell_parent := fun j hj => by
        have hp := parentNode_lt hj
        rw [(hlim_eq j j (by omega)).2.2, (hlim_eq j (parentNode j) (by omega)).2.1]
        exact (seq j).q_epar j hj (by omega)
      q_mod_ell_other := fun k j hj hkj hne => by
        rw [(hlim_eq j j (by omega)).2.2, (hlim_eq j k (by omega)).2.1]
        exact (seq j).q_eoth k j hj (by omega) hkj hne }
  have hmod_eq : ∀ m,
      extMod sys (epochPair m).1.2 =
        11 * ((seq m).p (epochPair m).1.2 * (seq m).ell (epochPair m).1.2) ∧
      extMod sys (epochPair m).2.2 =
        11 * ((seq m).p (epochPair m).2.2 * (seq m).ell (epochPair m).2.2) := fun m => by
    rcases epochPair_bounds m with ⟨_, h1b, _, h2b⟩
    have e1 := hlim_eq m (epochPair m).1.2 (by omega)
    have e2 := hlim_eq m (epochPair m).2.2 (by omega)
    exact ⟨by simp only [extMod, sys, e1.1, e1.2.1], by simp only [extMod, sys, e2.1, e2.2.1]⟩
  refine ⟨
    { sys := sys
      e0 := fun m => (seq m).e0
      len := fun m => (seq m).len
      kappa_def := fun _ => rfl
      scale_def := fun _ _ => rfl
      len_ge_two := fun m => (seq m).len_ge
      e0_ge_kappa := fun m => by
        rcases hmod_eq m with ⟨h1, h2⟩; simp only [h1, h2]; exact (seq m).e0_spec.1
      e0_prev := fun m hm => by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
        have hksub : k + 1 - 1 = k := rfl
        have hsp := (Classical.choose_spec (exists_partialSchedule_step hw k (seq k))).2
        dsimp only at hsp ⊢
        rw [zero_mul, add_zero, hksub, (hmod_eq k).1, (hmod_eq k).2,
          (hmod_eq (k + 1)).1, (hmod_eq (k + 1)).2, hseqS k]
        exact hsp
      e0_mod1 := fun m => by
        simp only [zero_mul, add_zero, (hmod_eq m).1]; exact (seq m).e0_spec.2.1
      e0_mod2 := fun m => by
        simp only [zero_mul, add_zero, (hmod_eq m).2]; exact (seq m).e0_spec.2.2.1
      e0_cheb := fun m => by
        simp only [zero_mul, add_zero, sys, (hlim_eq m (m + 2) (by omega)).2.2]
        exact (seq m).e0_spec.2.2.2.1
      e0_qsmall := fun m => by
        simp only [zero_mul, add_zero, sys, (hlim_eq m (m + 2) (by omega)).2.2]
        exact (seq m).e0_spec.2.2.2.2.1
      weight_double := fun m => by
        rcases hmod_eq m with ⟨h1, h2⟩
        simp only [zero_mul, add_zero, h1, h2]
        exact (seq m).e0_spec.2.2.2.2.2.1
      q_gap := fun m => by
        rcases hmod_eq m with ⟨h1, h2⟩
        simp only [h1, h2, sys, (hlim_eq m (m + 3) le_rfl).2.2]
        exact (seq m).e0_spec.2.2.2.2.2.2 }⟩

/-! ### Deterministic tree-independent block templates and continuous reduction -/

private lemma sch_scale_mono {w : ℕ → ℝ} (S : EpochSchedule w) (m : ℕ) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) : S.scale m t₁ ≤ S.scale m t₂ := by
  rw [S.scale_def, S.scale_def]
  exact Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) _)

private lemma sch_scale_step {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) :
    S.scale m t * 2 ^ S.kappa m = S.scale m (t + 1) := by
  rw [S.scale_def, S.scale_def, ← pow_add]; congr 1; ring

private def sch_prevScale {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) : ℕ :=
  if t = 0 then
    if m = 0 then 0 else S.scale (m - 1) (S.len (m - 1) - 1)
  else S.scale m (t - 1)

private lemma sch_prevScale_gap {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) :
    sch_prevScale S m t * 2 ^ S.kappa m ≤ S.scale m t := by
  unfold sch_prevScale
  by_cases ht : t = 0
  · subst ht; rw [if_pos rfl]
    by_cases hm : m = 0
    · rw [if_pos hm, zero_mul]; exact Nat.zero_le _
    · rw [if_neg hm]; exact S.e0_prev m (by omega)
  · rw [if_neg ht]
    have := sch_scale_step S m (t - 1)
    rw [show t - 1 + 1 = t by omega] at this
    exact this.le

private lemma sch_kappa_ge_16 {w : ℕ → ℝ} (S : EpochSchedule w) (m : ℕ) :
    32 ≤ S.kappa m := by rw [S.kappa_def]; omega

private lemma sch_scale_next_epoch {w : ℕ → ℝ} (S : EpochSchedule w) {m₁ t₁ m₂ t₂ : ℕ}
    (ht₁ : t₁ < S.len m₁) (hm : m₁ < m₂) :
    16 * S.scale m₁ t₁ ≤ S.scale m₂ t₂ := by
  suffices hall : ∀ k, m₁ < k → 16 * S.scale m₁ (S.len m₁ - 1) ≤ S.scale k 0 by
    exact (Nat.mul_le_mul_left 16 (sch_scale_mono S m₁ (by omega))).trans
      ((hall m₂ hm).trans (sch_scale_mono S m₂ (Nat.zero_le t₂)))
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    have hprev := S.e0_prev (k + 1) (Nat.succ_pos k)
    simp only [add_tsub_cancel_right] at hprev
    have h16 : 16 ≤ 2 ^ S.kappa (k + 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ S.kappa (k + 1) :=
            Nat.pow_le_pow_right (by omega) (by have := sch_kappa_ge_16 S (k + 1); omega)
    have hstep : 16 * S.scale k (S.len k - 1) ≤ S.scale (k + 1) 0 := by
      calc 16 * S.scale k (S.len k - 1)
          = S.scale k (S.len k - 1) * 16 := Nat.mul_comm _ _
        _ ≤ S.scale k (S.len k - 1) * 2 ^ S.kappa (k + 1) := Nat.mul_le_mul_left _ h16
        _ ≤ S.scale (k + 1) 0 := hprev
    by_cases hmk : m₁ = k
    · subst hmk; exact hstep
    · have ih' := ih (by omega)
      have h0 : S.scale k 0 ≤ S.scale k (S.len k - 1) := sch_scale_mono S k (Nat.zero_le _)
      omega

private lemma sch_blocks_lt {w : ℕ → ℝ} (S : EpochSchedule w) {m₁ t₁ m₂ t₂ : ℕ}
    (ht₁ : t₁ < S.len m₁) (hord : m₁ < m₂ ∨ (m₁ = m₂ ∧ t₁ < t₂)) :
    16 * S.scale m₁ t₁ ≤ S.scale m₂ t₂ := by
  rcases hord with hm | ⟨rfl, ht⟩
  · exact sch_scale_next_epoch S ht₁ hm
  · have h16 : 16 ≤ 2 ^ S.kappa m₁ := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ S.kappa m₁ :=
            Nat.pow_le_pow_right (by omega) (by have := sch_kappa_ge_16 S m₁; omega)
    calc 16 * S.scale m₁ t₁ = S.scale m₁ t₁ * 16 := Nat.mul_comm _ _
      _ ≤ S.scale m₁ t₁ * 2 ^ S.kappa m₁ := Nat.mul_le_mul_left _ h16
      _ = S.scale m₁ (t₁ + 1) := sch_scale_step S m₁ t₁
      _ ≤ S.scale m₁ t₂ := sch_scale_mono S m₁ ht

private lemma sch_dvd_128 {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) :
    128 ∣ S.scale m t := by
  rw [S.scale_def]
  have h7 : 7 ≤ S.e0 m + t * S.kappa m := by have := S.e0_ge_kappa m; omega
  exact ⟨2 ^ (S.e0 m + t * S.kappa m - 7), by
    calc 2 ^ (S.e0 m + t * S.kappa m)
        = 2 ^ 7 * 2 ^ (S.e0 m + t * S.kappa m - 7) := by rw [← pow_add]; congr 1; omega
      _ = 128 * 2 ^ (S.e0 m + t * S.kappa m - 7) := by norm_num⟩

/-- Modulus `gadMod sys g` and locked residue `gadLock sys g` of a gadget `g = (isExt, j)`. -/
private def gadMod (sys : CRTSystem) (g : Bool × ℕ) : ℕ :=
  if g.1 then extMod sys g.2 else selfMod sys g.2

private def gadLock (sys : CRTSystem) (g : Bool × ℕ) : ℕ :=
  if g.1 then (2 * extUnit sys g.2) % extMod sys g.2 else 0

private lemma gadMod_props (sys : CRTSystem) {g : Bool × ℕ} (hj : 1 ≤ g.2) :
    1 ≤ gadMod sys g ∧ gadMod sys g % 2 = 1 ∧ gadLock sys g < gadMod sys g ∧
    gadMod sys g ≤ extMod sys g.2 := by
  have hp := sys.p_prime g.2 hj
  have he := sys.ell_prime g.2
  have hp_odd : sys.p g.2 % 2 = 1 :=
    hp.eq_two_or_odd.resolve_left (by have := crt_p_gt_11 sys hj; omega)
  have he_odd : sys.ell g.2 % 2 = 1 :=
    he.eq_two_or_odd.resolve_left (by have := crt_ell_gt_11 sys hj; omega)
  rcases g with ⟨b, j⟩
  dsimp only at hj hp he hp_odd he_odd
  cases b
  · dsimp only [gadMod, gadLock, selfMod, extMod]
    have hpos : 1 ≤ 11 * sys.p j := by have := hp.pos; omega
    refine ⟨hpos, by
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.mul_mod, hp_odd],
      hpos, ?_⟩
    have : 1 ≤ sys.ell j := he.pos
    calc 11 * sys.p j = 11 * (sys.p j * 1) := by ring
      _ ≤ 11 * (sys.p j * sys.ell j) := Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left _ this)
  · dsimp only [gadMod, gadLock, extMod]
    have hpos : 1 ≤ 11 * (sys.p j * sys.ell j) := by
      have := Nat.mul_pos hp.pos he.pos; omega
    exact ⟨hpos, by
      simp only [↓reduceIte]
      rw [Nat.mul_mod, Nat.mul_mod (sys.p j), hp_odd, he_odd],
      Nat.mod_lt _ hpos, le_rfl⟩

/-- Finite shift family `q_1, ..., q_{m + 2}` of epoch `m`. -/
private def sch_qVec {w : ℕ → ℝ} (S : EpochSchedule w) (m : ℕ) (s : Fin (m + 2)) : ℕ :=
  S.sys.q (s.1 + 1)

private lemma sch_qVec_props {w : ℕ → ℝ} (S : EpochSchedule w) (m : ℕ) :
    (∀ s, sch_qVec S m s % 2 = 1) ∧
    (∀ s, sch_qVec S m s ≤ S.sys.q (m + 2)) ∧
    Function.Injective (sch_qVec S m) := by
  refine ⟨fun s => S.sys.q_odd _ (Nat.succ_pos _), fun s => ?_, fun s₁ s₂ heq => ?_⟩
  · by_cases h : s.1 + 1 = m + 2
    · dsimp only [sch_qVec]; rw [h]
    · exact le_of_lt (crt_q_strictMono S.sys (Nat.succ_pos _) (by omega))
  · by_contra hne
    have hne' : s₁.1 ≠ s₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ne_of_lt (crt_q_strictMono S.sys (Nat.succ_pos _) (by omega)) heq
    · exact ne_of_gt (crt_q_strictMono S.sys (Nat.succ_pos _) (by omega)) heq

/-- Bundle of four tree-independent templates `(Z_lock1, Z_lock2, Z_left, Z_right)` at `(m, t)`. -/
private lemma sch_exists_templates {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) :
    let N := S.scale m t
    let R := m + 2
    let qMax := S.sys.q R
    let q := sch_qVec S m
    let g₁ := (epochPair m).1
    let g₂ := (epochPair m).2
    let M₁ := gadMod S.sys g₁
    let l₁ := gadLock S.sys g₁
    let M₂ := gadMod S.sys g₂
    let l₂ := gadLock S.sys g₂
    (∃ Z : Finset ℕ, Z ⊆ evenSlot N (N / 128) 1 0 ∧
      (∀ U : Finset (Fin R), U.Nonempty → (∀ s ∈ U, q s % 1 = 0) →
        (((oddSlot N (N / 128) 1 0).filter
            (fun n => N + qMax ≤ n ∧ ∀ s ∈ U, n - q s ∉ Z)).card : ℝ) <
          ((N / 128 : ℕ) : ℝ) / (2 : ℝ) ^ U.card + ((N / 128 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 4)) ∧
      (∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * N) → Q ⊆ Finset.range (16 * N) →
        P.card ≤ N / 2 ^ deltaExp 1 → Q.card ≤ N / 2 ^ deltaExp 1 →
        N / 2 ^ epsExp 1 < (symmDiff Z (finSumset P Q ∩ evenSlot N (N / 128) 1 0)).card)) ∧
    (∃ Z : Finset ℕ, Z ⊆ evenSlot (3 * N) (N / 16) 1 0 ∧
      (∀ U : Finset (Fin R), U.Nonempty →
        (((oddSlot (3 * N) (N / 16) 1 0).filter
            (fun n => 3 * N + qMax ≤ n ∧ ∀ s ∈ U, n - q s ∉ Z)).card : ℝ) <
          ((N / 16 : ℕ) : ℝ) / (2 : ℝ) ^ U.card + ((N / 16 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 4)) ∧
      (∀ (B₀ C₂ Bmid Ccore Cerr : Finset ℕ) (x : ℕ),
        B₀ ⊆ Finset.range (4 * N) → C₂ ⊆ Finset.range (4 * N) →
        Bmid ⊆ Finset.range (4 * N) → Cerr ⊆ Finset.range (4 * N) →
        x < 2 * N → Ccore ⊆ Finset.Ico x (x + N / 128) →
        B₀.card ≤ N / 2 ^ deltaLock2 → C₂.card ≤ N / 2 ^ deltaLock2 →
        Bmid.card ≤ N / 2 ^ deltaLock2 → Cerr.card ≤ N / 2 ^ deltaLock2 →
        N / 2 ^ deltaLock2 <
          (symmDiff Z
            ((finSumset B₀ C₂ ∪ finSumset Bmid (Ccore ∪ Cerr)) ∩
              evenSlot (3 * N) (N / 16) 1 0)).card)) ∧
    (∃ Z : Finset ℕ, Z ⊆ evenSlot (7 * N) (N / 4) M₁ l₁ ∧
      (∀ U : Finset (Fin R), U.Nonempty → (∀ s ∈ U, q s % M₁ = 0) →
        (((oddSlot (7 * N) (N / 4) M₁ l₁).filter
            (fun n => 7 * N + qMax ≤ n ∧ ∀ s ∈ U, n - q s ∉ Z)).card : ℝ) <
          ((N / 4 : ℕ) : ℝ) / (2 : ℝ) ^ U.card + ((N / 4 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 4)) ∧
      (∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * N) → Q ⊆ Finset.range (16 * N) →
        P.card ≤ N / 2 ^ deltaExp M₁ → Q.card ≤ N / 2 ^ deltaExp M₁ →
        N / 2 ^ epsExp M₁ <
          (symmDiff Z (finSumset P Q ∩ evenSlot (7 * N) (N / 4) M₁ l₁)).card)) ∧
    (∃ Z : Finset ℕ, Z ⊆ evenSlot (12 * N) (N / 4) M₂ l₂ ∧
      (∀ U : Finset (Fin R), U.Nonempty → (∀ s ∈ U, q s % M₂ = 0) →
        (((oddSlot (12 * N) (N / 4) M₂ l₂).filter
            (fun n => 12 * N + qMax ≤ n ∧ ∀ s ∈ U, n - q s ∉ Z)).card : ℝ) <
          ((N / 4 : ℕ) : ℝ) / (2 : ℝ) ^ U.card + ((N / 4 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 4)) ∧
      (∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * N) → Q ⊆ Finset.range (16 * N) →
        P.card ≤ N / 2 ^ deltaExp M₂ → Q.card ≤ N / 2 ^ deltaExp M₂ →
        N / 2 ^ epsExp M₂ <
          (symmDiff Z (finSumset P Q ∩ evenSlot (12 * N) (N / 4) M₂ l₂)).card)) := by
  intro N R qMax q g₁ g₂ M₁ l₁ M₂ l₂
  have hN0 : S.scale m 0 ≤ N := sch_scale_mono S m (Nat.zero_le t)
  have hdvd : 128 ∣ N := sch_dvd_128 S m t
  have hN_big : 2 ^ 32 ≤ N := by
    rw [show N = S.scale m t from rfl, S.scale_def]
    exact Nat.pow_le_pow_right (by omega) (by have := S.e0_ge_kappa m; omega)
  have hcheb : 4 * 2 ^ (R + 2 * (m + 4)) * (2 * qMax + 1) < N / 128 :=
    lt_of_lt_of_le (S.e0_cheb m) (Nat.div_le_div_right hN0)
  rcases sch_qVec_props S m with ⟨hqo, hqle, hqinj⟩
  rcases epochPair_bounds m with ⟨hj₁, _, hj₂, _⟩
  rcases gadMod_props S.sys hj₁ with ⟨hM₁, hM₁o, hl₁, hM₁le⟩
  rcases gadMod_props S.sys hj₂ with ⟨hM₂, hM₂o, hl₂, hM₂le⟩
  have hLM₁ : 160 * M₁ ≤ N / 4 :=
    (Nat.mul_le_mul_left 160 hM₁le).trans ((S.e0_mod1 m).trans (Nat.div_le_div_right hN0))
  have hLM₂ : 160 * M₂ ≤ N / 4 :=
    (Nat.mul_le_mul_left 160 hM₂le).trans ((S.e0_mod2 m).trans (Nat.div_le_div_right hN0))
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact exists_locked_template N N (N / 128) 1 0 R qMax (m + 4) q le_rfl rfl (by omega)
      (by omega) (by omega) hqo hqle hqinj hcheb
  · exact exists_lock2_template N R qMax (m + 4) q hdvd (by omega) hqo hqle hqinj
      (lt_of_lt_of_le hcheb (by omega))
  · exact exists_locked_template N (7 * N) (N / 4) M₁ l₁ R qMax (m + 4) q hM₁ hM₁o hl₁
      (by omega) hLM₁ hqo hqle hqinj (lt_of_lt_of_le hcheb (by omega))
  · exact exists_locked_template N (12 * N) (N / 4) M₂ l₂ R qMax (m + 4) q hM₂ hM₂o hl₂
      (by omega) hLM₂ hqo hqle hqinj (lt_of_lt_of_le hcheb (by omega))

private noncomputable def zLock1 {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) : Finset ℕ :=
  Classical.choose (sch_exists_templates S m t).1

private noncomputable def zLock2 {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) : Finset ℕ :=
  Classical.choose (sch_exists_templates S m t).2.1

private noncomputable def zLeft {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) : Finset ℕ :=
  Classical.choose (sch_exists_templates S m t).2.2.1

private noncomputable def zRight {w : ℕ → ℝ} (S : EpochSchedule w) (m t : ℕ) : Finset ℕ :=
  Classical.choose (sch_exists_templates S m t).2.2.2

/-- Active subset placed in a single modular gadget window `[a, a + N / 4)` for tree `T`. -/
private noncomputable def gadWindowSet (sys : CRTSystem) (T : Set (List ℕ))
    (a N : ℕ) (g : Bool × ℕ) (Z : Finset ℕ) : Finset ℕ :=
  by
    classical
    exact
      if g.1 then
        if validNode T g.2 then
          let M := extMod sys g.2
          let l := (2 * extUnit sys g.2) % M
          let G := extG2 sys T g.2
          Z ∪ oddSlot a (N / 4) M l ∪
            (Finset.Ico a (a + N / 4)).filter (fun n => n % M ∈ G ∧ n % M ≠ l)
        else ∅
      else
        let M := selfMod sys g.2
        let G := selfG2 sys T g.2
        Z ∪ oddSlot a (N / 4) M 0 ∪
          (Finset.Ico a (a + N / 4)).filter (fun n => n % M ∈ G ∧ n % M ≠ 0)

/-- Full target slice `A_{m, t}(T) ⊆ [N_{m,t}, 16 N_{m,t})` on sub-scale `(m, t)`. -/
private noncomputable def blockTarget {w : ℕ → ℝ} (S : EpochSchedule w) (T : Set (List ℕ))
    (m t : ℕ) : Finset ℕ :=
  let N := S.scale m t
  zLock1 S m t ∪ oddSlot N (N / 128) 1 0 ∪
    (zLock2 S m t ∪ oddSlot (3 * N) (N / 16) 1 0) ∪
    gadWindowSet S.sys T (7 * N) N (epochPair m).1 (zLeft S m t) ∪
    gadWindowSet S.sys T (12 * N) N (epochPair m).2 (zRight S m t)

private lemma mem_gadWindowSet_active (sys : CRTSystem) (T : Set (List ℕ))
    {a N : ℕ} {g : Bool × ℕ} (hj : 1 ≤ g.2) {Z : Finset ℕ}
    (hZ : Z ⊆ evenSlot a (N / 4) (gadMod sys g) (gadLock sys g)) :
    (∀ n ∈ gadWindowSet sys T a N g Z, a ≤ n ∧ n < a + N / 4) ∧
    (g.1 = false →
      (∀ n ∈ gadWindowSet sys T a N g Z, n % selfMod sys g.2 ∈ selfG2 sys T g.2) ∧
      (∀ n ∈ evenSlot a (N / 4) (selfMod sys g.2) 0,
        n ∈ gadWindowSet sys T a N g Z ↔ n ∈ Z)) ∧
    (g.1 = true → validNode T g.2 →
      (∀ n ∈ gadWindowSet sys T a N g Z, n % extMod sys g.2 ∈ extG2 sys T g.2) ∧
      (∀ n ∈ evenSlot a (N / 4) (extMod sys g.2) ((2 * extUnit sys g.2) % extMod sys g.2),
        n ∈ gadWindowSet sys T a N g Z ↔ n ∈ Z)) := by
  classical
  have h0_selfG2 : 0 ∈ selfG2 sys T g.2 := by
    have : ∀ rs : List ℕ, 0 ∈ modSumList (selfMod sys g.2)
        (fun r => modAdd (selfMod sys g.2) (selfH sys g.2 r) (selfH sys g.2 r)) rs := by
      intro rs; induction rs with
      | nil => simp [modSumList]
      | cons r rs ih =>
        exact zero_mem_modAdd
          (zero_mem_modAdd (Finset.mem_insert_self 0 _) (Finset.mem_insert_self 0 _)) ih
    exact this _
  have hl_extG2 : validNode T g.2 →
      (2 * extUnit sys g.2) % extMod sys g.2 ∈ extG2 sys T g.2 := fun hv => by
    have hjmem : g.2 ∈ validList T g.2 := mem_validList_iff.mpr ⟨le_rfl, hv⟩
    unfold extG2
    rw [modSumList_extract (extMod sys g.2) (extH sys g.2) hjmem (nodup_validList T g.2)]
    have hej : extUnit sys g.2 ∈ extH sys g.2 g.2 := by
      unfold extH; rw [if_pos rfl]; exact Finset.mem_insert_self _ _
    have h0rest : ∀ rs : List ℕ, 0 ∈ modSumList (extMod sys g.2)
        (fun r => modAdd (extMod sys g.2) (extH sys g.2 r) (extH sys g.2 r)) rs := by
      intro rs; induction rs with
      | nil => simp [modSumList]
      | cons r rs ih =>
        have h0H : 0 ∈ extH sys g.2 r := by
          unfold extH; split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self 0 _)
          · exact Finset.mem_insert_self 0 _
        exact zero_mem_modAdd (zero_mem_modAdd h0H h0H) ih
    refine mem_modAdd.mpr ⟨extUnit sys g.2, hej, extUnit sys g.2 % extMod sys g.2,
      mem_modAdd.mpr ⟨extUnit sys g.2, hej, 0, h0rest _, by rw [add_zero]⟩, ?_⟩
    rw [Nat.add_mod_mod, two_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    unfold gadWindowSet at hn
    rcases g with ⟨b, j⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_union, Finset.mem_filter] at hn
      rcases hn with (hZn | ho) | ⟨hI, _⟩
      · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ hZn)).1
      · exact Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1
      · exact Finset.mem_Ico.mp hI
    · by_cases hv : validNode T j
      · simp only [↓reduceIte, hv, Finset.mem_union, Finset.mem_filter] at hn
        rcases hn with (hZn | ho) | ⟨hI, _⟩
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ hZn)).1
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1
        · exact Finset.mem_Ico.mp hI
      · simp only [↓reduceIte, hv] at hn
        exact absurd hn (Finset.notMem_empty n)
  · intro hgf
    have hZ' : Z ⊆ evenSlot a (N / 4) (selfMod sys g.2) 0 := by
      simpa [gadMod, gadLock, hgf] using hZ
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · simp only [gadWindowSet, hgf, Bool.false_eq_true, ↓reduceIte, Finset.mem_union,
        Finset.mem_filter] at hn
      rcases hn with (hZn | ho) | ⟨_, hG, _⟩
      · rw [(Finset.mem_filter.mp (hZ' hZn)).2.1]; exact h0_selfG2
      · rw [(Finset.mem_filter.mp ho).2.1]; exact h0_selfG2
      · exact hG
    · rcases Finset.mem_filter.mp hn with ⟨_, hmod, hev⟩
      simp only [gadWindowSet, hgf, Bool.false_eq_true, ↓reduceIte, Finset.mem_union,
        Finset.mem_filter]
      constructor
      · rintro ((hZn | ho) | ⟨_, _, hne⟩)
        · exact hZn
        · have := (Finset.mem_filter.mp ho).2.2; omega
        · exact absurd hmod hne
      · exact fun hZn => Or.inl (Or.inl hZn)
  · intro hgt hv
    have hZ' : Z ⊆ evenSlot a (N / 4) (extMod sys g.2)
        ((2 * extUnit sys g.2) % extMod sys g.2) := by simpa [gadMod, gadLock, hgt] using hZ
    have _ := hj
    refine ⟨fun n hn => ?_, fun n hn => ?_⟩
    · simp only [gadWindowSet, hgt, ↓reduceIte, hv, Finset.mem_union, Finset.mem_filter] at hn
      rcases hn with (hZn | ho) | ⟨_, hG, _⟩
      · rw [(Finset.mem_filter.mp (hZ' hZn)).2.1]; exact hl_extG2 hv
      · rw [(Finset.mem_filter.mp ho).2.1]; exact hl_extG2 hv
      · exact hG
    · rcases Finset.mem_filter.mp hn with ⟨_, hmod, hev⟩
      simp only [gadWindowSet, hgt, ↓reduceIte, hv, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((hZn | ho) | ⟨_, _, hne⟩)
        · exact hZn
        · have := (Finset.mem_filter.mp ho).2.2; omega
        · exact absurd hmod hne
      · exact fun hZn => Or.inl (Or.inl hZn)

private lemma mem_blockTarget_windows {w : ℕ → ℝ} (S : EpochSchedule w) (T : Set (List ℕ))
    (m t : ℕ) {n : ℕ} (hn : n ∈ blockTarget S T m t) :
    inActiveWindows (S.scale m t) n := by
  have hZ1 := (Classical.choose_spec (sch_exists_templates S m t).1).1
  have hZ2 := (Classical.choose_spec (sch_exists_templates S m t).2.1).1
  have hZL := (Classical.choose_spec (sch_exists_templates S m t).2.2.1).1
  have hZR := (Classical.choose_spec (sch_exists_templates S m t).2.2.2).1
  rcases epochPair_bounds m with ⟨hj1, _, hj2, _⟩
  simp only [blockTarget, Finset.mem_union] at hn
  rcases hn with (((h1 | h1o) | (h2 | h2o)) | hL) | hR
  · exact Or.inl (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ1 h1)).1)
  · exact Or.inl (Finset.mem_Ico.mp (Finset.mem_filter.mp h1o).1)
  · exact Or.inr (Or.inl (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ2 h2)).1))
  · exact Or.inr (Or.inl (Finset.mem_Ico.mp (Finset.mem_filter.mp h2o).1))
  · exact Or.inr (Or.inr (Or.inl
      ((mem_gadWindowSet_active S.sys T hj1 hZL).1 n hL)))
  · exact Or.inr (Or.inr (Or.inr
      ((mem_gadWindowSet_active S.sys T hj2 hZR).1 n hR)))

private lemma mem_blockTarget_bounds {w : ℕ → ℝ} (S : EpochSchedule w) (T : Set (List ℕ))
    (m t : ℕ) {n : ℕ} (hn : n ∈ blockTarget S T m t) :
    S.scale m t ≤ n ∧ n < 13 * S.scale m t := by
  have hw' := mem_blockTarget_windows S T m t hn
  have hpos : 1 ≤ S.scale m t := by rw [S.scale_def]; exact Nat.one_le_two_pow
  unfold inActiveWindows at hw'; omega

/-- Full target set `targetSet S T = ⋃_{m} ⋃_{t < len m} blockTarget S T m t ⊆ ℕ`. -/
private def targetSet {w : ℕ → ℝ} (S : EpochSchedule w) (T : Set (List ℕ)) : Set ℕ :=
  {n : ℕ | ∃ m : ℕ, ∃ t < S.len m, n ∈ blockTarget S T m t}

/-- Continuous map `phiMap S : NatTreeSpace → (ℕ → Bool)` realizing `T ↦ targetSet S T`. -/
private noncomputable def phiMap {w : ℕ → ℝ} (S : EpochSchedule w)
    (T : NatTreeSpace) (n : ℕ) : Bool :=
  by classical exact decide (n ∈ targetSet S {u : List ℕ | T.1 u = true})

private lemma phiMap_set {w : ℕ → ℝ} (S : EpochSchedule w) (T : NatTreeSpace) :
    {n : ℕ | phiMap S T n = true} = targetSet S {u : List ℕ | T.1 u = true} := by
  classical ext n; simp [phiMap]

private lemma phiMap_continuous {w : ℕ → ℝ} (S : EpochSchedule w) :
    Continuous (phiMap S) := by
  classical
  refine continuous_pi fun n => ?_
  -- Each `n` can belong to `blockTarget S _ m t` only for `m ≤ n` (as `2 ^ m < S.scale m t`),
  -- and `blockTarget S T m t` depends only on `T (decodeNode i)` for `1 ≤ i ≤ m + 1`!
  have hvalid_congr : ∀ {T₁ T₂ : NatTreeSpace} {r : ℕ},
      (∀ i, 1 ≤ i → i ≤ n + 1 → T₁.1 (decodeNode i) = T₂.1 (decodeNode i)) →
      r ≤ n + 1 →
      (validNode {u | T₁.1 u = true} r ↔ validNode {u | T₂.1 u = true} r) := by
    intro T₁ T₂ r heq hr
    refine forall_congr' fun i => imp_congr_right fun hi => ?_
    rcases mem_ancestors_bounds hi with ⟨h1, h2⟩
    change T₁.1 (decodeNode i) = true ↔ T₂.1 (decodeNode i) = true
    rw [heq i h1 (by omega)]
  have hvlist_congr : ∀ {T₁ T₂ : NatTreeSpace} {j : ℕ},
      (∀ i, 1 ≤ i → i ≤ n + 1 → T₁.1 (decodeNode i) = T₂.1 (decodeNode i)) →
      j ≤ n + 1 →
      validList {u | T₁.1 u = true} j = validList {u | T₂.1 u = true} j := by
    intro T₁ T₂ j heq hj
    unfold validList
    refine List.filter_congr fun r hr => ?_
    have hrj : r ≤ j := by have := List.mem_range.mp hr; omega
    exact decide_eq_decide.mpr (hvalid_congr heq (by omega))
  have hblock_congr : ∀ {T₁ T₂ : NatTreeSpace} {m t : ℕ},
      (∀ i, 1 ≤ i → i ≤ n + 1 → T₁.1 (decodeNode i) = T₂.1 (decodeNode i)) →
      m ≤ n →
      blockTarget S {u | T₁.1 u = true} m t = blockTarget S {u | T₂.1 u = true} m t := by
    intro T₁ T₂ m t heq hmn
    rcases epochPair_bounds m with ⟨_, hj1, _, hj2⟩
    have hgad : ∀ (a : ℕ) (g : Bool × ℕ) (Z : Finset ℕ), g.2 ≤ m + 1 →
        gadWindowSet S.sys {u | T₁.1 u = true} a (S.scale m t) g Z =
          gadWindowSet S.sys {u | T₂.1 u = true} a (S.scale m t) g Z := by
      intro a g Z hg
      have hvl := hvlist_congr heq (by omega : g.2 ≤ n + 1)
      have hv := hvalid_congr heq (by omega : g.2 ≤ n + 1)
      have hsg : selfG2 S.sys {u | T₁.1 u = true} g.2 = selfG2 S.sys {u | T₂.1 u = true} g.2 := by
        simp only [selfG2, hvl]
      have heg : extG2 S.sys {u | T₁.1 u = true} g.2 = extG2 S.sys {u | T₂.1 u = true} g.2 := by
        simp only [extG2, hvl]
      unfold gadWindowSet
      by_cases hb : g.1 = true
      · simp only [hb, ↓reduceIte, heg]
        by_cases h1 : validNode {u | T₁.1 u = true} g.2
        · rw [if_pos h1, if_pos (hv.mp h1)]
        · rw [if_neg h1, if_neg (fun h2 => h1 (hv.mpr h2))]
      · have hbf : g.1 = false := Bool.eq_false_iff.mpr (by assumption)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, hsg]
    simp only [blockTarget, hgad _ _ _ hj1, hgad _ _ _ hj2]
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro T₀ hT₀
  let coords : Finset ℕ := Finset.Icc 1 (n + 1)
  let U : Set NatTreeSpace :=
    ⋂ i ∈ coords, {T : NatTreeSpace | T.1 (decodeNode i) = T₀.1 (decodeNode i)}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun i _ =>
      (isOpen_discrete ({T₀.1 (decodeNode i)} : Set Bool)).preimage
        (f := fun T : NatTreeSpace => T.1 (decodeNode i))
        ((continuous_apply (decodeNode i)).comp continuous_subtype_val)
  have hT₀_U : T₀ ∈ U := Set.mem_iInter₂.mpr fun _ _ => rfl
  refine Filter.mem_of_superset (hU_open.mem_nhds hT₀_U) fun T hT => ?_
  have heq : ∀ i, 1 ≤ i → i ≤ n + 1 → T.1 (decodeNode i) = T₀.1 (decodeNode i) :=
    fun i h1 h2 => (Set.mem_iInter₂.mp hT) i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
  have hiff : n ∈ targetSet S {u | T.1 u = true} ↔ n ∈ targetSet S {u | T₀.1 u = true} := by
    refine exists_congr fun m => exists_congr fun t => and_congr_right fun _ => ?_
    by_cases hmn : m ≤ n
    · rw [hblock_congr heq hmn]
    · have hgt : n < S.scale m t := by
        rw [S.scale_def]
        have : m < 2 ^ (S.e0 m + t * S.kappa m) :=
          lt_of_le_of_lt (by have := S.e0_ge_kappa m; omega) Nat.lt_two_pow_self
        omega
      exact ⟨fun h => absurd (mem_blockTarget_bounds S _ m t h).1 (by omega),
        fun h => absurd (mem_blockTarget_bounds S _ m t h).1 (by omega)⟩
  have hphi : phiMap S T n = phiMap S T₀ n := by
    dsimp only [phiMap]; exact decide_eq_decide.mpr hiff
  change phiMap S T n = b
  rw [hphi]; exact hT₀

/-! ### Completeness: an infinite branch produces a `Z_w`-approximate factorization -/

/-- Upper bound `|{n ∈ [a, a + L) : n % M ∈ G}| ≤ (L / M + 1) * G.card`. -/
private lemma card_Ico_mod_mem_le (a L M : ℕ) (_ : 1 ≤ M) (G : Finset ℕ) :
    ((Finset.Ico a (a + L)).filter (fun n => n % M ∈ G)).card ≤ (L / M + 1) * G.card := by
  have hsingle : ∀ g : ℕ,
      ((Finset.Ico a (a + L)).filter (fun n => n % M = g)).card ≤ L / M + 1 := by
    intro g
    let F := (Finset.Ico a (a + L)).filter (fun n => n % M = g)
    by_cases hne : F.Nonempty
    · obtain ⟨n₀, hn₀⟩ := Finset.exists_min_image F id hne
      have hsub : F ⊆ (Finset.range (L / M + 1)).image (fun k => n₀ + k * M) := fun n hn => by
        have hle : n₀ ≤ n := hn₀.2 n hn
        have hlt : n - n₀ < L := by
          have := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₀.1).1
          have := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
          omega
        have hmod : (n - n₀) % M = 0 := by
          have h1 := (Finset.mem_filter.mp hn₀.1).2
          have h2 := (Finset.mem_filter.mp hn).2
          have hmeq : n₀ ≡ n [MOD M] := h1.trans h2.symm
          exact Nat.mod_eq_zero_of_dvd ((Nat.modEq_iff_dvd' hle).mp hmeq)
        let k := (n - n₀) / M
        have hkn : n = n₀ + k * M := by
          have hdm : M * k + (n - n₀) % M = n - n₀ := Nat.div_add_mod (n - n₀) M
          rw [hmod, add_zero, mul_comm] at hdm; omega
        have hklt : k < L / M + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hlt))
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hklt, hkn.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    · change F.card ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have hsub : (Finset.Ico a (a + L)).filter (fun n => n % M ∈ G) ⊆
      G.biUnion (fun g => (Finset.Ico a (a + L)).filter (fun n => n % M = g)) := fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hI, hG⟩
    exact Finset.mem_biUnion.mpr ⟨n % M, hG, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
  calc ((Finset.Ico a (a + L)).filter (fun n => n % M ∈ G)).card
      ≤ (G.biUnion fun g => (Finset.Ico a (a + L)).filter (fun n => n % M = g)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ g ∈ G, ((Finset.Ico a (a + L)).filter (fun n => n % M = g)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ G, (L / M + 1) := Finset.sum_le_sum fun g _ => hsingle g
    _ = (L / M + 1) * G.card := by simp [mul_comm]

/-- Single modular-window witness `C_win ⊆ [a, a + N / 4)` for an infinite branch `α` of `T`,
covering `A_win` up to `≤ N / 2 ^ K₀ + N / 2 ^ (m + 4) + 3 * qMax` elements (for every `K₀ ≥ 1`
with `branchCode α (2 * K₀ + 2) ≤ m + 2`) with all false positives `≥ a + N / 4` and at most
`(m + 3) * qMax` in number. -/
private lemma exists_gadWindow_witness {w : ℕ → ℝ} (S : EpochSchedule w)
    {T : Set (List ℕ)} {α : ℕ → ℕ} (hα : ∀ k ≥ 1, (List.range k).map α ∈ T)
    (m t a : ℕ) (g : Bool × ℕ) (hj : 1 ≤ g.2) (Z : Finset ℕ)
    (hZ_sub : Z ⊆ evenSlot a (S.scale m t / 4) (gadMod S.sys g) (gadLock S.sys g))
    (hLM : 160 * extMod S.sys g.2 ≤ S.scale m t / 4)
    (hZ_yes : ∀ U : Finset (Fin (m + 2)), U.Nonempty →
      (∀ s ∈ U, sch_qVec S m s % gadMod S.sys g = 0) →
      (((oddSlot a (S.scale m t / 4) (gadMod S.sys g) (gadLock S.sys g)).filter
          (fun n => a + S.sys.q (m + 2) ≤ n ∧ ∀ s ∈ U, n - sch_qVec S m s ∉ Z)).card : ℝ) <
        ((S.scale m t / 4 : ℕ) : ℝ) / (2 : ℝ) ^ U.card +
          ((S.scale m t / 4 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 4))
    (Bidx : Finset ℕ)
    (hBidx : ∀ s, s ∈ Bidx ↔ 1 ≤ s ∧ s ≤ m + 2 ∧ ∃ k ≥ 1, branchCode α k = s) :
    let N := S.scale m t
    let qMax := S.sys.q (m + 2)
    let Bfin : Finset ℕ := insert 0 (Bidx.image S.sys.q)
    let Awin : Finset ℕ := gadWindowSet S.sys T a N g Z
    ∃ Cwin : Finset ℕ,
      (∀ c ∈ Cwin, a ≤ c ∧ c < a + N / 4) ∧
      ((finSumset Bfin Cwin \ Awin).card ≤ (m + 3) * qMax) ∧
      (∀ K₀ ≥ 1, branchCode α (2 * K₀ + 2) ≤ m + 2 →
        ((Awin \ finSumset Bfin Cwin).card : ℝ) ≤
          (N : ℝ) / (2 : ℝ) ^ K₀ + (N : ℝ) / (2 : ℝ) ^ (m + 4) + 3 * (qMax : ℝ)) := by
  classical
  intro N qMax Bfin Awin
  let R := m + 2
  let j := g.2
  have hbc_ge : ∀ k, k ≤ branchCode α k := by
    intro k; induction k with
    | zero => simp [branchCode]
    | succ k ih =>
      have : branchCode α k < branchCode α (k + 1) :=
        branchCode_strictMono α (Nat.lt_succ_self k)
      omega
  -- Unique `tstar` with `branchCode α tstar ≤ j < branchCode α (tstar + 1)`.
  have hex_t : ∃ k, j < branchCode α (k + 1) :=
    ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (hbc_ge (j + 1))⟩
  let tstar := Nat.find hex_t
  have ht_gt : j < branchCode α (tstar + 1) := Nat.find_spec hex_t
  have ht_le : branchCode α tstar ≤ j := by
    by_cases ht0 : tstar = 0
    · rw [ht0, branchCode]; omega
    · have hnot := Nat.find_min hex_t (by omega : tstar - 1 < tstar)
      rw [show tstar - 1 + 1 = tstar by omega] at hnot; omega
  have htstar_le : tstar ≤ j := (hbc_ge tstar).trans ht_le
  -- Bound Bfin.card ≤ m + 3 and every b ∈ Bfin has b ≤ qMax.
  have hBidx_sub : Bidx ⊆ Finset.Icc 1 R := fun s hs =>
    Finset.mem_Icc.mpr ⟨(hBidx s).mp hs |>.1, (hBidx s).mp hs |>.2.1⟩
  have hBfin_card : Bfin.card ≤ m + 3 := by
    calc Bfin.card ≤ (Bidx.image S.sys.q).card + 1 := Finset.card_insert_le _ _
      _ ≤ Bidx.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ (Finset.Icc 1 R).card + 1 := Nat.add_le_add_right (Finset.card_le_card hBidx_sub) 1
      _ ≤ m + 3 := by rw [Nat.card_Icc]; dsimp only [R]; omega
  have hBfin_le : ∀ b ∈ Bfin, b ≤ qMax := fun b hb => by
    rcases Finset.mem_insert.mp hb with rfl | himg
    · exact Nat.zero_le _
    · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
      rcases (hBidx s).mp hs with ⟨hs1, hsR, _⟩
      by_cases heq : s = R
      · rw [heq]
      · exact le_of_lt (crt_q_strictMono S.sys hs1 (by omega))
  -- Overflow bound: if all `b + c < a + N / 4` lie in `Awin`, overflow is `≤ (m + 3) * qMax`.
  have hoverflow : ∀ Cwin : Finset ℕ, (∀ c ∈ Cwin, a ≤ c ∧ c < a + N / 4) →
      (∀ b ∈ Bfin, ∀ c ∈ Cwin, b + c < a + N / 4 → b + c ∈ Awin) →
      (finSumset Bfin Cwin \ Awin).card ≤ (m + 3) * qMax := by
    intro Cwin hCsub hinwin
    have hsub : finSumset Bfin Cwin \ Awin ⊆
        Bfin.biUnion (fun b => Finset.Ico (a + N / 4) (a + N / 4 + qMax)) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hsum, hnotA⟩
      rcases mem_finSumset.mp hsum with ⟨b, hb, c, hc, rfl⟩
      have hge : a + N / 4 ≤ b + c := by
        by_contra hlt; exact hnotA (hinwin b hb c hc (by omega))
      have hhi := (hCsub c hc).2
      have hble := hBfin_le b hb
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_Ico.mpr ⟨hge, by omega⟩⟩
    calc (finSumset Bfin Cwin \ Awin).card
        ≤ (Bfin.biUnion fun _ => Finset.Ico (a + N / 4) (a + N / 4 + qMax)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ _b ∈ Bfin, (Finset.Ico (a + N / 4) (a + N / 4 + qMax)).card :=
          Finset.card_biUnion_le
      _ = Bfin.card * qMax := by simp [Nat.card_Ico]
      _ ≤ (m + 3) * qMax := Nat.mul_le_mul_right qMax hBfin_card
  -- Inactive/large-`j` case: `R < branchCode α (tstar + j + 1)`, take `Cwin = ∅`!
  by_cases hactive : branchCode α (tstar + j + 1) ≤ R
  swap
  · refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by
      have : finSumset Bfin ∅ = ∅ := by ext x; simp [mem_finSumset]
      simp [this], fun K₀ hK₀ hbcK => ?_⟩
    have hj_gt : K₀ < j := by
      by_contra hle
      have hidx : tstar + j + 1 ≤ 2 * K₀ + 2 := by omega
      have := ((branchCode_strictMono α).monotone hidx).trans hbcK
      omega
    have hAwin_le : (Awin.card : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
      have hbound_mod : ∀ (M : ℕ) (G : Finset ℕ),
          S.sys.p j ≤ M → M ≤ N / 4 →
          2 ^ j * G.card < S.sys.p j →
          (∀ n ∈ Awin, a ≤ n ∧ n < a + N / 4 ∧ n % M ∈ G) →
          (Awin.card : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ j := by
        intro M G hpM hMN hGcard hAsub
        have hM1 : 1 ≤ M := le_trans (S.sys.p_prime j hj).pos hpM
        have h1 : Awin.card ≤ (N / 4 / M + 1) * G.card :=
          (Finset.card_le_card fun n hn =>
            Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(hAsub n hn).1, (hAsub n hn).2.1⟩,
              (hAsub n hn).2.2⟩).trans (card_Ico_mod_mem_le a (N / 4) M hM1 G)
        have h2 : 2 ^ j * Awin.card ≤ N := by
          have hdivM : N / 4 / M + 1 ≤ 2 * (N / 4 / M) := by
            have : 1 ≤ N / 4 / M := (Nat.le_div_iff_mul_le hM1).mpr (by omega)
            omega
          calc 2 ^ j * Awin.card
              ≤ 2 ^ j * ((N / 4 / M + 1) * G.card) := Nat.mul_le_mul_left _ h1
            _ ≤ 2 ^ j * (2 * (N / 4 / M) * G.card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdivM)
            _ = 2 * (N / 4 / M) * (2 ^ j * G.card) := by ring
            _ ≤ 2 * (N / 4 / M) * M :=
                Nat.mul_le_mul_left _ ((le_of_lt hGcard).trans hpM)
            _ = 2 * (N / 4 / M * M) := by ring
            _ ≤ 2 * (N / 4) := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
            _ ≤ N := by omega
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ j), mul_comm]
        exact_mod_cast h2
      have hact := mem_gadWindowSet_active S.sys T hj hZ_sub
      by_cases hgb : g.1 = false
      · have hpM : S.sys.p j ≤ selfMod S.sys j := by dsimp only [selfMod]; omega
        have hMN : selfMod S.sys j ≤ N / 4 :=
          (by have := (gadMod_props S.sys hj).2.2.2; simpa [gadMod, hgb] using this :
            selfMod S.sys j ≤ extMod S.sys j).trans
              ((by dsimp only [j]; omega : extMod S.sys j ≤ 160 * extMod S.sys g.2).trans hLM)
        exact hbound_mod (selfMod S.sys j) (selfG2 S.sys T j) hpM hMN
          (card_selfG2_le S.sys T hj)
          fun n hn => ⟨(hact.1 n hn).1, (hact.1 n hn).2, (hact.2.1 hgb).1 n hn⟩
      · have hgt' : g.1 = true := by cases h : g.1 <;> simp_all
        by_cases hv : validNode T j
        · have hpM : S.sys.p j ≤ extMod S.sys j := by
            have : 1 ≤ S.sys.ell j := (S.sys.ell_prime j).pos
            calc S.sys.p j ≤ S.sys.p j * S.sys.ell j := Nat.le_mul_of_pos_right _ this
              _ ≤ 11 * (S.sys.p j * S.sys.ell j) := by omega
          exact hbound_mod (extMod S.sys j) (extG2 S.sys T j) hpM
            ((by dsimp only [j]; omega : extMod S.sys j ≤ 160 * extMod S.sys g.2).trans hLM)
            (card_extG2_le S.sys T hj)
            fun n hn => ⟨(hact.1 n hn).1, (hact.1 n hn).2, (hact.2.2 hgt' hv).1 n hn⟩
        · have hempty : Awin = ∅ := by
            simp [Awin, gadWindowSet, hgt', show ¬ validNode T g.2 from hv]
          rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
    have hpow : (N : ℝ) / (2 : ℝ) ^ j ≤ (N : ℝ) / (2 : ℝ) ^ K₀ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (le_of_lt hj_gt))
    have hsub_c : ((Awin \ finSumset Bfin ∅).card : ℝ) ≤ (Awin.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    have hnn1 : (0 : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ (m + 4) := by positivity
    have hnn2 : (0 : ℝ) ≤ 3 * (qMax : ℝ) := by positivity
    linarith
  -- Active case: `branchCode α (tstar + j + 1) ≤ R`!
  -- Common zero-mod-`extMod` shift subset `U₀ = {t ∈ [tstar + 2, R] : branchCode α t ≤ R}`.
  have ht1_le : branchCode α (tstar + 1) ≤ R :=
    ((branchCode_strictMono α).monotone (by omega : tstar + 1 ≤ tstar + j + 1)).trans hactive
  have ht2_le : branchCode α (tstar + 2) ≤ R :=
    ((branchCode_strictMono α).monotone (by omega : tstar + 2 ≤ tstar + j + 1)).trans hactive
  let U₀ : Finset (Fin R) := Finset.univ.filter fun s : Fin R =>
    ∃ k ≥ tstar + 2, branchCode α k = s.1 + 1
  have hs₂_mem : ∃ s₂ ∈ U₀, s₂.1 + 1 = branchCode α (tstar + 2) := by
    have hpos2 := branchCode_pos α (by omega : 1 ≤ tstar + 2)
    let s₂ : Fin R := ⟨branchCode α (tstar + 2) - 1, by omega⟩
    exact ⟨s₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tstar + 2, le_rfl, by dsimp [s₂]; omega⟩,
      by dsimp [s₂]; omega⟩
  have hU₀_ne : U₀.Nonempty := let ⟨s₂, hs₂, _⟩ := hs₂_mem; ⟨s₂, hs₂⟩
  have hU₀_Bfin : ∀ s ∈ U₀, sch_qVec S m s ∈ Bfin := fun s hs => by
    rcases (Finset.mem_filter.mp hs).2 with ⟨k, hk, hks⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s.1 + 1,
      (hBidx _).mpr ⟨Nat.succ_pos _, by omega, k, by omega, hks⟩, rfl⟩)
  have hU₀_mod : ∀ s ∈ U₀, sch_qVec S m s % gadMod S.sys g = 0 := fun s hs => by
    rcases (Finset.mem_filter.mp hs).2 with ⟨k, hk, hks⟩
    have hsgt : j < s.1 + 1 :=
      lt_of_lt_of_le ht_gt (hks ▸ (branchCode_strictMono α).monotone (by omega))
    have hpar_ne : j ≠ parentNode (s.1 + 1) := by
      rw [← hks, show k = (k - 1) + 1 by omega, parentNode_branchCode_succ]
      have : j < branchCode α (k - 1) :=
        lt_of_lt_of_le ht_gt ((branchCode_strictMono α).monotone (by omega))
      omega
    have hd11 : 11 ∣ S.sys.q (s.1 + 1) :=
      Nat.dvd_of_mod_eq_zero (S.sys.q_mod_11 _ (Nat.succ_pos _))
    have hdp : S.sys.p j ∣ S.sys.q (s.1 + 1) :=
      Nat.dvd_of_mod_eq_zero (S.sys.q_mod_p_lt j _ hj hsgt)
    have hde : S.sys.ell j ∣ S.sys.q (s.1 + 1) :=
      Nat.dvd_of_mod_eq_zero (S.sys.q_mod_ell_other j _ (Nat.succ_pos _) (le_of_lt hsgt) hpar_ne)
    have hc1 : Nat.Coprime 11 (S.sys.p j) :=
      (Nat.coprime_primes prime_eleven (S.sys.p_prime j hj)).mpr (ne_of_lt (crt_p_gt_11 S.sys hj))
    have hd_self : selfMod S.sys j ∣ S.sys.q (s.1 + 1) := hc1.mul_dvd_of_dvd_of_dvd hd11 hdp
    have hc2 : Nat.Coprime (11 * S.sys.p j) (S.sys.ell j) :=
      Nat.Coprime.mul_left
        ((Nat.coprime_primes prime_eleven (S.sys.ell_prime j)).mpr
          (ne_of_lt (crt_ell_gt_11 S.sys hj)))
        ((Nat.coprime_primes (S.sys.p_prime j hj) (S.sys.ell_prime j)).mpr
          (ne_of_lt (S.sys.ell_gt_p j hj)))
    have hd_ext : extMod S.sys j ∣ S.sys.q (s.1 + 1) := by
      have : 11 * S.sys.p j * S.sys.ell j = extMod S.sys j := by unfold extMod; ring
      exact this ▸ hc2.mul_dvd_of_dvd_of_dvd hd_self hde
    dsimp only [sch_qVec, gadMod]
    split_ifs
    · exact Nat.mod_eq_zero_of_dvd hd_ext
    · exact Nat.mod_eq_zero_of_dvd hd_self
  have hU₀_card : ∀ K₀ ≥ 1, branchCode α (2 * K₀ + 2) ≤ R → K₀ ≤ U₀.card := by
    intro K₀ hK₀ hbcK
    have htop : branchCode α (tstar + K₀ + 1) ≤ R := by
      by_cases hjK : K₀ ≤ j
      · exact ((branchCode_strictMono α).monotone (by omega : tstar + K₀ + 1 ≤ tstar + j + 1)).trans
          hactive
      · exact ((branchCode_strictMono α).monotone (by omega : tstar + K₀ + 1 ≤ 2 * K₀ + 2)).trans
          hbcK
    let f : ℕ → Fin R := fun u =>
      if hu : u < K₀ then
        ⟨branchCode α (tstar + 2 + u) - 1, by
          have h1 := branchCode_pos α (by omega : 1 ≤ tstar + 2 + u)
          have h2 := ((branchCode_strictMono α).monotone
            (by omega : tstar + 2 + u ≤ tstar + K₀ + 1)).trans htop
          omega⟩
      else ⟨0, by dsimp only [R]; omega⟩
    have himg : (Finset.range K₀).image f ⊆ U₀ := fun s hs => by
      rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
      have hult := Finset.mem_range.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, tstar + 2 + u, by omega, ?_⟩
      have h1 := branchCode_pos α (by omega : 1 ≤ tstar + 2 + u)
      simp only [f, dif_pos hult]; omega
    have hinj : Set.InjOn f (Finset.range K₀ : Set ℕ) := fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 : u₁ < K₀ := Finset.mem_coe.mp hu₁ |> Finset.mem_range.mp
      have h2 : u₂ < K₀ := Finset.mem_coe.mp hu₂ |> Finset.mem_range.mp
      have hval : (f u₁).1 = (f u₂).1 := congrArg Fin.val heq
      simp only [f, dif_pos h1, dif_pos h2] at hval
      have p1 := branchCode_pos α (by omega : 1 ≤ tstar + 2 + u₁)
      have p2 := branchCode_pos α (by omega : 1 ≤ tstar + 2 + u₂)
      have hbc : branchCode α (tstar + 2 + u₁) = branchCode α (tstar + 2 + u₂) := by omega
      have := (branchCode_strictMono α).injective hbc; omega
    calc K₀ = (Finset.range K₀).card := (Finset.card_range K₀).symm
      _ = ((Finset.range K₀).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ U₀.card := Finset.card_le_card himg
  have hmiss_bound : ∀ K₀ ≥ 1, branchCode α (2 * K₀ + 2) ≤ R →
      (((oddSlot a (N / 4) (gadMod S.sys g) (gadLock S.sys g)).filter
          (fun n => a + qMax ≤ n ∧ ∀ s ∈ U₀, n - sch_qVec S m s ∉ Z)).card : ℝ) ≤
        (N : ℝ) / (2 : ℝ) ^ K₀ + (N : ℝ) / (2 : ℝ) ^ (m + 4) := by
    intro K₀ hK₀ hbcK
    have hlt := hZ_yes U₀ hU₀_ne hU₀_mod
    have hN4 : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N 4
    have h1 : ((N / 4 : ℕ) : ℝ) / (2 : ℝ) ^ U₀.card ≤ (N : ℝ) / (2 : ℝ) ^ K₀ :=
      (div_le_div_of_nonneg_right hN4 (by positivity)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hU₀_card K₀ hK₀ hbcK)))
    have h2 : ((N / 4 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 4) ≤ (N : ℝ) / (2 : ℝ) ^ (m + 4) :=
      div_le_div_of_nonneg_right hN4 (by positivity)
    linarith
  have hBmod_lift : ∀ (M : ℕ) (h : ℕ),
      h ∈ insert 0 (Bidx.image fun s => S.sys.q s % M) → ∃ b ∈ Bfin, b % M = h := by
    intro M h hh
    rcases Finset.mem_insert.mp hh with rfl | himg
    · exact ⟨0, Finset.mem_insert_self 0 _, Nat.zero_mod M⟩
    · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
      exact ⟨S.sys.q s, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs), rfl⟩
  -- Split into `self(j)` (`g.1 = false`) and `ext(j)` (`g.1 = true`).
  by_cases hgb : g.1 = false
  · -- Case 1: `self(j)`.
    let M := selfMod S.sys j
    rcases algebraic_completeness_self S.sys hα hj ht_le ht_gt ht1_le Bidx hBidx with
      ⟨_, _, hsumG, _, huniq0, hcover⟩
    let K := selfK2 S.sys T j (branchCode α tstar)
    let Cwin : Finset ℕ := Z ∪ (Finset.Ico a (a + N / 4)).filter (fun c => c % M ∈ K ∧ c % M ≠ 0)
    have hZ' : Z ⊆ evenSlot a (N / 4) M 0 := by simpa [gadMod, gadLock, hgb, M, j] using hZ_sub
    have hCsub : ∀ c ∈ Cwin, a ≤ c ∧ c < a + N / 4 := fun c hc => by
      rcases Finset.mem_union.mp hc with hZc | hf
      · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ' hZc)).1
      · exact Finset.mem_Ico.mp (Finset.mem_filter.mp hf).1
    have hAwin_eq : Awin = Z ∪ oddSlot a (N / 4) M 0 ∪
        (Finset.Ico a (a + N / 4)).filter (fun n => n % M ∈ selfG2 S.sys T j ∧ n % M ≠ 0) := by
      simp [Awin, gadWindowSet, hgb, M, j]
    have hinwin : ∀ b ∈ Bfin, ∀ c ∈ Cwin, b + c < a + N / 4 → b + c ∈ Awin := by
      intro b hb c hc hlt
      have hbm : b % M ∈ insert 0 (Bidx.image fun s => S.sys.q s % M) := by
        rcases Finset.mem_insert.mp hb with rfl | himg
        · rw [Nat.zero_mod]; exact Finset.mem_insert_self 0 _
        · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)
      have hcm : c % M ∈ K := by
        rcases Finset.mem_union.mp hc with hZc | hf
        · rw [(Finset.mem_filter.mp (hZ' hZc)).2.1]
          exact (algebraic_completeness_self S.sys hα hj ht_le ht_gt ht1_le Bidx hBidx).2.2.2.1
        · exact (Finset.mem_filter.mp hf).2.1
      have hgm : (b + c) % M ∈ selfG2 S.sys T j := by
        rw [← hsumG]; exact mem_modAdd.mpr ⟨b % M, hbm, c % M, hcm, (Nat.add_mod b c M).symm⟩
      have hge : a ≤ b + c := by have := (hCsub c hc).1; omega
      rw [hAwin_eq]
      by_cases h0 : (b + c) % M = 0
      · have hhk := huniq0 (b % M) hbm (c % M) hcm (by rwa [← Nat.add_mod])
        have hcZ : c ∈ Z := by
          rcases Finset.mem_union.mp hc with hZc | hf
          · exact hZc
          · exact absurd hhk.2 (Finset.mem_filter.mp hf).2.2
        rcases Finset.mem_insert.mp hb with rfl | himg
        · rw [zero_add]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hcZ)
        · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
          have hqo := S.sys.q_odd s ((hBidx s).mp hs).1
          have hce := (Finset.mem_filter.mp (hZ' hcZ)).2.2
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, h0, by omega⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, hgm, h0⟩)
    refine ⟨Cwin, hCsub, hoverflow Cwin hCsub hinwin, fun K₀ hK₀ hbcK => ?_⟩
    let missSet := (oddSlot a (N / 4) M 0).filter
      fun n => a + qMax ≤ n ∧ ∀ s ∈ U₀, n - sch_qVec S m s ∉ Z
    have hsub_fn : Awin \ finSumset Bfin Cwin ⊆ Finset.Ico a (a + qMax) ∪ missSet := by
      intro n hn
      rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnotS⟩
      rw [hAwin_eq] at hnA
      have hnI : a ≤ n ∧ n < a + N / 4 := by
        rcases (by simpa only [Finset.mem_union] using hnA : (_ ∨ _) ∨ _) with (hZn | ho) | hf
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ' hZn)).1
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp hf).1
      by_cases hlow : n < a + qMax
      · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hnI.1, hlow⟩)
      · rcases Finset.mem_union.mp hnA with h1 | hf
        · rcases Finset.mem_union.mp h1 with hZn | ho
          · exfalso; exact hnotS (mem_finSumset.mpr
              ⟨0, Finset.mem_insert_self 0 _, n, Finset.mem_union_left _ hZn, zero_add n⟩)
          · refine Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ho, by omega, fun s hs hZns => ?_⟩)
            have hqb := hU₀_Bfin s hs
            have hqle := hBfin_le _ hqb
            exact hnotS (mem_finSumset.mpr
              ⟨sch_qVec S m s, hqb, n - sch_qVec S m s, Finset.mem_union_left _ hZns, by omega⟩)
        · exfalso
          rcases (Finset.mem_filter.mp hf).2 with ⟨hG, hne0⟩
          rcases hcover (n % M) hG hne0 with ⟨h, hh, k, hkK, hkne, hhk⟩
          rcases hBmod_lift M h hh with ⟨b, hb, hbm⟩
          have hble := hBfin_le b hb
          have hM1 : 1 ≤ M := by have := (S.sys.p_prime j hj).pos; dsimp only [M, selfMod]; omega
          have hkm : (n - b) % M = k := by
            have hk_lt : k < M := Finset.mem_range.mp (modAdd_subset_range hM1 _ _ hkK)
            have hsum_m : (b + (n - b)) % M = (b + k) % M := by
              rw [show b + (n - b) = n by omega, Nat.add_mod b k, hbm,
                Nat.mod_eq_of_lt hk_lt, hhk]
            have hmeq : n - b ≡ k [MOD M] := Nat.ModEq.add_left_cancel' b hsum_m
            rwa [Nat.ModEq, Nat.mod_eq_of_lt hk_lt] at hmeq
          have hcC : n - b ∈ Cwin := Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
              hkm ▸ hkK, hkm ▸ hkne⟩)
          exact hnotS (mem_finSumset.mpr ⟨b, hb, n - b, hcC, by omega⟩)
    have hc1 : (Awin \ finSumset Bfin Cwin).card ≤ qMax + missSet.card :=
      (Finset.card_le_card hsub_fn).trans
        ((Finset.card_union_le _ _).trans (by rw [Nat.card_Ico]; omega))
    have hc2 : ((Awin \ finSumset Bfin Cwin).card : ℝ) ≤ (qMax : ℝ) + (missSet.card : ℝ) := by
      exact_mod_cast hc1
    have hmb : (missSet.card : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ K₀ + (N : ℝ) / (2 : ℝ) ^ (m + 4) := by
      simpa [missSet, gadMod, gadLock, hgb, M, j] using hmiss_bound K₀ hK₀ hbcK
    linarith
  · -- Case 2: `ext(j)`.
    have hgt' : g.1 = true := by cases h : g.1 <;> simp_all
    by_cases hv : validNode T j
    swap
    · have hempty : Awin = ∅ := by
        simp [Awin, gadWindowSet, hgt', show ¬ validNode T g.2 from hv]
      refine ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), by
        have : finSumset Bfin ∅ = ∅ := by ext x; simp [mem_finSumset]
        simp [this], fun K₀ _ _ => by
          rw [hempty]
          simp only [Finset.empty_sdiff, Finset.card_empty, CharP.cast_eq_zero]
          positivity⟩
    let M := extMod S.sys j
    let ej := extUnit S.sys j
    let l := (2 * ej) % M
    have hM1 : 1 ≤ M := by
      have := Nat.mul_pos (S.sys.p_prime j hj).pos (S.sys.ell_prime j).pos
      dsimp only [M, extMod]; omega
    rcases extUnit_spec S.sys hj with ⟨hej_lt, _, _, heje⟩
    have hej_ne_l : ej ≠ l := by
      intro heq
      have h1 : l % S.sys.ell j = 2 := by
        have hel2 : 2 < S.sys.ell j := lt_trans (by norm_num) (crt_ell_gt_11 S.sys hj)
        dsimp only [l]
        rw [show M = (11 * S.sys.p j) * S.sys.ell j by dsimp only [M, extMod]; ring,
          Nat.mod_mul_left_mod, Nat.mul_mod, heje, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hel2]
      rw [← heq, heje] at h1; omega
    rcases algebraic_completeness_ext S.sys hα hj hv ht_le ht_gt ht1_le Bidx hBidx with
      ⟨_, _, hsumG, hcase_lt, hcase_eq⟩
    let rstar := branchCode α tstar
    let K := extK2 S.sys T j rstar
    have hZ' : Z ⊆ evenSlot a (N / 4) M l := by
      simpa [gadMod, gadLock, hgt', M, l, ej, j] using hZ_sub
    have hAwin_eq : Awin = Z ∪ oddSlot a (N / 4) M l ∪
        (Finset.Ico a (a + N / 4)).filter (fun n => n % M ∈ extG2 S.sys T j ∧ n % M ≠ l) := by
      simp [Awin, gadWindowSet, hgt', hv, M, l, ej, j]
    have hbm_mem : ∀ b ∈ Bfin, b % M ∈ insert 0 (Bidx.image fun s => S.sys.q s % M) := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | himg
      · rw [Nat.zero_mod]; exact Finset.mem_insert_self 0 _
      · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)
    by_cases hrlt : rstar < j
    · -- Subcase 2a: `rstar < j` (identical structure to `self(j)` with locked residue `l`).
      rcases hcase_lt hrlt with ⟨hlK, huniql, hcover⟩
      let Cwin : Finset ℕ := Z ∪ (Finset.Ico a (a + N / 4)).filter (fun c => c % M ∈ K ∧ c % M ≠ l)
      have hCsub : ∀ c ∈ Cwin, a ≤ c ∧ c < a + N / 4 := fun c hc => by
        rcases Finset.mem_union.mp hc with hZc | hf
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ' hZc)).1
        · exact Finset.mem_Ico.mp (Finset.mem_filter.mp hf).1
      have hinwin : ∀ b ∈ Bfin, ∀ c ∈ Cwin, b + c < a + N / 4 → b + c ∈ Awin := by
        intro b hb c hc hlt
        have hbm := hbm_mem b hb
        have hcm : c % M ∈ K := by
          rcases Finset.mem_union.mp hc with hZc | hf
          · rw [(Finset.mem_filter.mp (hZ' hZc)).2.1]; exact hlK
          · exact (Finset.mem_filter.mp hf).2.1
        have hgm : (b + c) % M ∈ extG2 S.sys T j := by
          rw [← hsumG]; exact mem_modAdd.mpr ⟨b % M, hbm, c % M, hcm, (Nat.add_mod b c M).symm⟩
        have hge : a ≤ b + c := by have := (hCsub c hc).1; omega
        rw [hAwin_eq]
        by_cases hml : (b + c) % M = l
        · have hhk := huniql (b % M) hbm (c % M) hcm (by rwa [← Nat.add_mod])
          have hcZ : c ∈ Z := by
            rcases Finset.mem_union.mp hc with hZc | hf
            · exact hZc
            · exact absurd hhk.2 (Finset.mem_filter.mp hf).2.2
          rcases Finset.mem_insert.mp hb with rfl | himg
          · rw [zero_add]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hcZ)
          · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
            have hqo := S.sys.q_odd s ((hBidx s).mp hs).1
            have hce := (Finset.mem_filter.mp (hZ' hcZ)).2.2
            exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, hml, by omega⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, hgm, hml⟩)
      refine ⟨Cwin, hCsub, hoverflow Cwin hCsub hinwin, fun K₀ hK₀ hbcK => ?_⟩
      let missSet := (oddSlot a (N / 4) M l).filter
        fun n => a + qMax ≤ n ∧ ∀ s ∈ U₀, n - sch_qVec S m s ∉ Z
      have hsub_fn : Awin \ finSumset Bfin Cwin ⊆ Finset.Ico a (a + qMax) ∪ missSet := by
        intro n hn
        rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnotS⟩
        rw [hAwin_eq] at hnA
        have hnI : a ≤ n ∧ n < a + N / 4 := by
          rcases (by simpa only [Finset.mem_union] using hnA : (_ ∨ _) ∨ _) with (hZn | ho) | hf
          · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ' hZn)).1
          · exact Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1
          · exact Finset.mem_Ico.mp (Finset.mem_filter.mp hf).1
        by_cases hlow : n < a + qMax
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hnI.1, hlow⟩)
        · rcases (by simpa only [Finset.mem_union] using hnA : (_ ∨ _) ∨ _) with (hZn | ho) | hf
          · exfalso; exact hnotS (mem_finSumset.mpr
              ⟨0, Finset.mem_insert_self 0 _, n, Finset.mem_union_left _ hZn, zero_add n⟩)
          · refine Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ho, by omega, fun s hs hZns => ?_⟩)
            have hqb := hU₀_Bfin s hs
            have _ := hBfin_le _ hqb
            exact hnotS (mem_finSumset.mpr
              ⟨sch_qVec S m s, hqb, n - sch_qVec S m s, Finset.mem_union_left _ hZns, by omega⟩)
          · exfalso
            rcases (Finset.mem_filter.mp hf).2 with ⟨hG, hnel⟩
            rcases hcover (n % M) hG hnel with ⟨h, hh, k, hkK, hkne, hhk⟩
            rcases hBmod_lift M h hh with ⟨b, hb, hbm⟩
            have hble := hBfin_le b hb
            have hk_lt : k < M := Finset.mem_range.mp (modAdd_subset_range hM1 _ _ hkK)
            have hkm : (n - b) % M = k := by
              have hsum_m : (b + (n - b)) % M = (b + k) % M := by
                rw [show b + (n - b) = n by omega, Nat.add_mod b k, hbm,
                  Nat.mod_eq_of_lt hk_lt, hhk]
              have hmeq := Nat.ModEq.add_left_cancel' b hsum_m
              rwa [Nat.ModEq, Nat.mod_eq_of_lt hk_lt] at hmeq
            exact hnotS (mem_finSumset.mpr ⟨b, hb, n - b, Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                hkm ▸ hkK, hkm ▸ hkne⟩), by omega⟩)
      have hc1 : ((Awin \ finSumset Bfin Cwin).card : ℝ) ≤ (qMax : ℝ) + (missSet.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_fn).trans
          ((Finset.card_union_le _ _).trans (by rw [Nat.card_Ico]; omega))
      have hmb : (missSet.card : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ K₀ + (N : ℝ) / (2 : ℝ) ^ (m + 4) := by
        simpa [missSet, gadMod, gadLock, hgt', M, l, ej, j] using hmiss_bound K₀ hK₀ hbcK
      linarith
    · -- Subcase 2b: `rstar = j` (active child shift `qstar = q_{branchCode α (tstar + 1)}`).
      have hreq : rstar = j := by omega
      rcases hcase_eq hreq with ⟨hqstar_mod, hejK, huniq_ej, hcover⟩
      let sstar := branchCode α (tstar + 1)
      let qstar := S.sys.q sstar
      have hsstar_Bidx : sstar ∈ Bidx :=
        (hBidx sstar).mpr
          ⟨branchCode_pos α (Nat.succ_pos _), ht1_le, tstar + 1, Nat.succ_pos _, rfl⟩
      have hqstar_B : qstar ∈ Bfin :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hsstar_Bidx)
      have hqstar_le : qstar ≤ qMax := hBfin_le qstar hqstar_B
      have hqstar_odd : qstar % 2 = 1 := S.sys.q_odd sstar (branchCode_pos α (Nat.succ_pos _))
      have hqstar_only : ∀ b ∈ Bfin, b % M = ej → b = qstar := by
        intro b hb hbe
        rcases Finset.mem_insert.mp hb with rfl | himg
        · exfalso; rw [Nat.zero_mod] at hbe
          have h0 : ej = 0 := hbe.symm
          have h1 : ej % S.sys.ell g.2 = 1 := heje
          rw [h0, Nat.zero_mod] at h1; omega
        · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
          rcases (hBidx s).mp hs with ⟨hs1, _, k, hk1, rfl⟩
          by_cases hk : k = tstar + 1
          · subst hk; rfl
          · exfalso
            have hme : ∀ v, v % M % S.sys.ell j = v % S.sys.ell j := fun v => by
              rw [show M = (11 * S.sys.p j) * S.sys.ell j by dsimp only [M, extMod]; ring,
                Nat.mod_mul_left_mod]
            have hmp : ∀ v, v % M % S.sys.p j = v % S.sys.p j := fun v => by
              rw [show M = S.sys.p j * (11 * S.sys.ell j) by dsimp only [M, extMod]; ring,
                Nat.mod_mul_right_mod]
            by_cases hkle : k ≤ tstar
            · have hsle : branchCode α k ≤ j :=
                ((branchCode_strictMono α).monotone hkle).trans ht_le
              by_cases hsj : branchCode α k = j
              · have h1 : S.sys.q j % S.sys.ell j = ej % S.sys.ell j := by
                  rw [← hme, ← hsj, hbe]
                have hsj' : S.sys.q j % S.sys.ell j = 0 :=
                  S.sys.q_mod_ell_other j j hj le_rfl (ne_of_gt (parentNode_lt hj))
                rw [hsj', heje] at h1
                omega
              · have hlt_p : S.sys.q (branchCode α k) < S.sys.p j := by
                  have := S.sys.p_gt_prev_q _ j hs1 (by omega)
                  have : 1 ≤ 32 * (j + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
                  nlinarith
                have h1 : S.sys.q (branchCode α k) % S.sys.p j = ej % S.sys.p j := by
                  rw [← hmp, hbe]
                rw [Nat.mod_eq_of_lt hlt_p, (extUnit_spec S.sys hj).2.2.1] at h1
                have := S.sys.q_odd _ hs1; omega
            · have hpar_ne : j ≠ parentNode (branchCode α k) := by
                rw [show k = (k - 1) + 1 by omega, parentNode_branchCode_succ]
                have := lt_of_lt_of_le ht_gt
                  ((branchCode_strictMono α).monotone (by omega : tstar + 1 ≤ k - 1))
                omega
              have hsgt : j < branchCode α k :=
                lt_of_lt_of_le ht_gt ((branchCode_strictMono α).monotone (by omega))
              have h1 : S.sys.q (branchCode α k) % S.sys.ell j = ej % S.sys.ell j := by
                rw [← hme, hbe]
              rw [S.sys.q_mod_ell_other j _ hs1 (le_of_lt hsgt) hpar_ne, heje] at h1; omega
      have hsub_ej : ∀ u, qstar ≤ u → u % M = l → (u - qstar) % M = ej := fun u hle hum => by
        have hsum_m : (qstar + (u - qstar)) % M = (qstar + ej) % M := by
          rw [show qstar + (u - qstar) = u by omega, hum, Nat.add_mod, hqstar_mod,
            Nat.mod_eq_of_lt hej_lt, ← two_mul]
        have hmeq := Nat.ModEq.add_left_cancel' qstar hsum_m
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hej_lt] at hmeq
      let Zshift : Finset ℕ := (Z.filter fun u => a + qstar ≤ u).image fun u => u - qstar
      let Cwin : Finset ℕ := Zshift ∪ evenSlot a (N / 4) M ej ∪
        (Finset.Ico a (a + N / 4)).filter (fun c => c % M ∈ K ∧ c % M ≠ ej)
      have hCsub : ∀ c ∈ Cwin, a ≤ c ∧ c < a + N / 4 := fun c hc => by
        simp only [Cwin, Zshift, evenSlot, Finset.mem_union, Finset.mem_image,
          Finset.mem_filter] at hc
        rcases hc with (⟨u, ⟨huZ, hulo⟩, rfl⟩ | hev) | ⟨hI, _⟩
        · have := Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ' huZ)).1
          have := S.sys.q_odd sstar (branchCode_pos α (Nat.succ_pos _))
          omega
        · exact Finset.mem_Ico.mp hev.1
        · exact Finset.mem_Ico.mp hI
      have hinwin : ∀ b ∈ Bfin, ∀ c ∈ Cwin, b + c < a + N / 4 → b + c ∈ Awin := by
        intro b hb c hc hlt
        have hbm := hbm_mem b hb
        have hcm : c % M ∈ K := by
          simp only [Cwin, Zshift, evenSlot, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter] at hc
          rcases hc with (⟨u, ⟨huZ, hulo⟩, rfl⟩ | hev) | ⟨_, hK, _⟩
          · rw [hsub_ej u (by omega) (Finset.mem_filter.mp (hZ' huZ)).2.1]; exact hejK
          · rw [hev.2.1]; exact hejK
          · exact hK
        have hgm : (b + c) % M ∈ extG2 S.sys T j := by
          rw [← hsumG]; exact mem_modAdd.mpr ⟨b % M, hbm, c % M, hcm, (Nat.add_mod b c M).symm⟩
        have hge : a ≤ b + c := by have := (hCsub c hc).1; omega
        rw [hAwin_eq]
        by_cases hml : (b + c) % M = l
        · have hhk := huniq_ej (b % M) hbm (c % M) hcm (by rwa [← Nat.add_mod])
          have hbq : b = qstar := hqstar_only b hb hhk.1
          subst hbq
          simp only [Cwin, Zshift, evenSlot, Finset.mem_union, Finset.mem_image,
            Finset.mem_filter] at hc
          rcases hc with (⟨u, ⟨huZ, hulo⟩, rfl⟩ | hev) | ⟨_, _, hne⟩
          · rw [show qstar + (u - qstar) = u by omega]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ huZ)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, hml, by
                have := hev.2.2; omega⟩))
          · exact absurd hhk.2 hne
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hge, hlt⟩, hgm, hml⟩)
      refine ⟨Cwin, hCsub, hoverflow Cwin hCsub hinwin, fun K₀ hK₀ hbcK => ?_⟩
      rcases hs₂_mem with ⟨s₂, hs₂U, _⟩
      have hqs₂_B : sch_qVec S m s₂ ∈ Bfin := hU₀_Bfin s₂ hs₂U
      have hqs₂_le : sch_qVec S m s₂ ≤ qMax := hBfin_le _ hqs₂_B
      have hqs₂_odd : sch_qVec S m s₂ % 2 = 1 := S.sys.q_odd _ (Nat.succ_pos _)
      have hqs₂_mod : sch_qVec S m s₂ % M = 0 := by
        simpa [gadMod, hgt', M, j] using hU₀_mod s₂ hs₂U
      let missSet := (oddSlot a (N / 4) M l).filter
        fun u => a + qMax ≤ u ∧ ∀ s ∈ U₀, u - sch_qVec S m s ∉ Z
      let edgeL := Finset.Ico a (a + qMax)
      let edgeR := Finset.Ico (a + N / 4 - qMax) (a + N / 4)
      let rem := (Awin \ finSumset Bfin Cwin) \ (edgeL ∪ edgeR)
      have hrem_le : rem.card ≤ missSet.card := by
        refine Finset.card_le_card_of_injOn (fun n => n + qstar) (fun n hn => ?_)
          (fun n₁ _ n₂ _ h => Nat.add_right_cancel h)
        rcases Finset.mem_sdiff.mp hn with ⟨hns, hnotE⟩
        rcases Finset.mem_sdiff.mp hns with ⟨hnA, hnotS⟩
        rw [hAwin_eq] at hnA
        have hnI : a + qMax ≤ n ∧ n + qstar < a + N / 4 := by
          have hbase : a ≤ n ∧ n < a + N / 4 := by
            rcases (by simpa only [Finset.mem_union] using hnA : (_ ∨ _) ∨ _) with (hZn | ho) | hf
            · exact Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ' hZn)).1
            · exact Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1
            · exact Finset.mem_Ico.mp (Finset.mem_filter.mp hf).1
          simp only [edgeL, edgeR, Finset.mem_union, Finset.mem_Ico] at hnotE
          omega
        -- All branches except `n % M = ej ∧ n % 2 = 0` are already in `finSumset Bfin Cwin`!
        have hej_even : n % M = ej ∧ n % 2 = 0 := by
          rcases (by simpa only [Finset.mem_union] using hnA : (_ ∨ _) ∨ _) with (hZn | ho) | hf
          · exfalso
            have hcC : n - qstar ∈ Cwin := Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr ⟨hZn, by omega⟩, rfl⟩))
            exact hnotS (mem_finSumset.mpr ⟨qstar, hqstar_B, n - qstar, hcC, by omega⟩)
          · exfalso
            rcases Finset.mem_filter.mp ho with ⟨_, hnm, hno⟩
            have hcC : n - qstar ∈ Cwin := Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                hsub_ej n (by omega) hnm, by omega⟩))
            exact hnotS (mem_finSumset.mpr ⟨qstar, hqstar_B, n - qstar, hcC, by omega⟩)
          · rcases (Finset.mem_filter.mp hf).2 with ⟨hG, hnel⟩
            by_cases hnej : n % M = ej
            · by_cases hne2 : n % 2 = 0
              · exact ⟨hnej, hne2⟩
              · exfalso
                let q2 := sch_qVec S m s₂
                have hcm : (n - q2) % M = ej := by
                  have h1 : (q2 + (n - q2)) % M = (q2 + ej) % M := by
                    rw [show q2 + (n - q2) = n by omega, hnej, Nat.add_mod, hqs₂_mod, zero_add,
                      Nat.mod_mod, Nat.mod_eq_of_lt hej_lt]
                  have hmeq := Nat.ModEq.add_left_cancel' q2 h1
                  rwa [Nat.ModEq, Nat.mod_eq_of_lt hej_lt] at hmeq
                have hcC : n - q2 ∈ Cwin := Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hcm, by omega⟩))
                exact hnotS (mem_finSumset.mpr ⟨q2, hqs₂_B, n - q2, hcC, by omega⟩)
            · exfalso
              rcases hcover (n % M) hG hnel hnej with ⟨h, hh, k, hkK, hkne, hhk⟩
              rcases hBmod_lift M h hh with ⟨b, hb, hbm⟩
              have hble := hBfin_le b hb
              have hk_lt : k < M := Finset.mem_range.mp (modAdd_subset_range hM1 _ _ hkK)
              have hkm : (n - b) % M = k := by
                have h1 : (b + (n - b)) % M = (b + k) % M := by
                  rw [show b + (n - b) = n by omega, Nat.add_mod b k, hbm,
                    Nat.mod_eq_of_lt hk_lt, hhk]
                have hmeq := Nat.ModEq.add_left_cancel' b h1
                rwa [Nat.ModEq, Nat.mod_eq_of_lt hk_lt] at hmeq
              exact hnotS (mem_finSumset.mpr ⟨b, hb, n - b, Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                  hkm ▸ hkK, hkm ▸ hkne⟩), by omega⟩)
        have hn_lo : a + qMax ≤ n := hnI.1
        have hev_n : n % 2 = 0 := hej_even.2
        have hodd_q : qstar % 2 = 1 := S.sys.q_odd (branchCode α (tstar + 1))
          (branchCode_pos α (Nat.succ_pos tstar))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr
            ⟨le_trans (le_trans (Nat.le_add_right a qMax) hn_lo) (Nat.le_add_right n qstar),
              hnI.2⟩, ?_,
            by rw [Nat.add_mod, hev_n, hodd_q]⟩,
          le_trans hn_lo (Nat.le_add_right n qstar), fun s hs hZu => ?_⟩
        · rw [Nat.add_mod, hej_even.1, hqstar_mod, ← two_mul]
        · have hqs_B := hU₀_Bfin s hs
          have hqs_le := hBfin_le _ hqs_B
          set qs := sch_qVec S m s
          have hqs_le' : qs ≤ qMax := hqs_le
          have hcC : n + qstar - qs - qstar ∈ Cwin :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨n + qstar - qs, Finset.mem_filter.mpr ⟨hZu, by omega⟩, rfl⟩))
          exact hnotS (mem_finSumset.mpr ⟨qs, hqs_B, n + qstar - qs - qstar, hcC, by omega⟩)
      have htot : (Awin \ finSumset Bfin Cwin).card ≤ 2 * qMax + missSet.card := by
        have hsub : Awin \ finSumset Bfin Cwin ⊆ (edgeL ∪ edgeR) ∪ rem := fun x hx => by
          by_cases hE : x ∈ edgeL ∪ edgeR
          · exact Finset.mem_union_left _ hE
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hE⟩)
        have hcE : (edgeL ∪ edgeR).card ≤ 2 * qMax :=
          (Finset.card_union_le _ _).trans (by simp only [edgeL, edgeR, Nat.card_Ico]; omega)
        exact (Finset.card_le_card hsub).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add hcE hrem_le))
      have hc1 : ((Awin \ finSumset Bfin Cwin).card : ℝ) ≤ 2 * (qMax : ℝ) + (missSet.card : ℝ) := by
        exact_mod_cast htot
      have hmb : (missSet.card : ℝ) ≤ (N : ℝ) / (2 : ℝ) ^ K₀ + (N : ℝ) / (2 : ℝ) ^ (m + 4) := by
        simpa [missSet, gadMod, gadLock, hgt', M, l, ej, j] using hmiss_bound K₀ hK₀ hbcK
      linarith

/-- Completeness of `phiMap S`: if `T` has an infinite branch, then `targetSet S T` admits a
`WeightedDensityZero w`-approximate sumset decomposition `B + C` with `|B|, |C| ≥ 2`. -/
private lemma targetSet_not_irreducible_of_branch {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (S : EpochSchedule w) {T : Set (List ℕ)} (hbr : HasInfiniteBranch T) :
    targetSet S T ∉ SumsetIrreducibles (WeightedDensityZero w) := by
  classical
  rcases hbr with ⟨α, hα⟩
  let B : Set ℕ := insert 0 {x : ℕ | ∃ k ≥ 1, S.sys.q (branchCode α k) = x}
  have hcardB : HasAtLeastTwo B :=
    ⟨0, Set.mem_insert 0 _, S.sys.q (branchCode α 1),
      Set.mem_insert_of_mem 0 ⟨1, le_rfl, rfl⟩,
      by have := S.sys.q_odd _ (branchCode_pos α le_rfl); omega⟩
  let Bidx (m : ℕ) : Finset ℕ :=
    (Finset.Icc 1 (m + 2)).filter fun s => ∃ k ≥ 1, branchCode α k = s
  have hBidx : ∀ m s, s ∈ Bidx m ↔ 1 ≤ s ∧ s ≤ m + 2 ∧ ∃ k ≥ 1, branchCode α k = s := by
    intro m s; simp only [Bidx, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  let Bfin (m : ℕ) : Finset ℕ := insert 0 ((Bidx m).image S.sys.q)
  -- Assemble `Cblock m t ⊆ [N, 13 * N)` from the two locks and two modular gadget witnesses.
  have hblock : ∀ m t,
      let N := S.scale m t
      let qMax := S.sys.q (m + 2)
      ∃ Cblk : Finset ℕ,
        zLock1 S m t ⊆ Cblk ∧
        (∀ c ∈ Cblk, N ≤ c ∧ c < 13 * N) ∧
        (∀ x ∈ symmDiff (blockTarget S T m t) (finSumset (Bfin m) Cblk), N ≤ x) ∧
        (∀ K₀ ≥ 1, branchCode α (2 * K₀ + 2) ≤ m + 2 →
          ((symmDiff (blockTarget S T m t) (finSumset (Bfin m) Cblk)).card : ℝ) ≤
            4 * ((N : ℝ) / (2 : ℝ) ^ K₀) + 4 * ((N : ℝ) / (2 : ℝ) ^ (m + 4)) +
              12 * ((m + 4 : ℕ) : ℝ) * (qMax : ℝ)) := by
    intro m t N qMax
    rcases Classical.choose_spec (sch_exists_templates S m t).1 with ⟨hZ1s, hZ1y, _⟩
    rcases Classical.choose_spec (sch_exists_templates S m t).2.1 with ⟨hZ2s, hZ2y, _⟩
    rcases Classical.choose_spec (sch_exists_templates S m t).2.2.1 with ⟨hZLs, hZLy, _⟩
    rcases Classical.choose_spec (sch_exists_templates S m t).2.2.2 with ⟨hZRs, hZRy, _⟩
    rcases epochPair_bounds m with ⟨hj1, _, hj2, _⟩
    have hN0 : S.scale m 0 ≤ N := sch_scale_mono S m (Nat.zero_le t)
    have hLM1 := (S.e0_mod1 m).trans (Nat.div_le_div_right hN0)
    have hLM2 := (S.e0_mod2 m).trans (Nat.div_le_div_right hN0)
    obtain ⟨CL, hCLs, hCLfp, hCLfn⟩ := exists_gadWindow_witness S hα m t (7 * N) (epochPair m).1
      hj1 (zLeft S m t) hZLs hLM1 hZLy (Bidx m) (hBidx m)
    obtain ⟨CR, hCRs, hCRfp, hCRfn⟩ := exists_gadWindow_witness S hα m t (12 * N) (epochPair m).2
      hj2 (zRight S m t) hZRs hLM2 hZRy (Bidx m) (hBidx m)
    let C1 := zLock1 S m t
    let C2 := zLock2 S m t
    let Cblk : Finset ℕ := C1 ∪ C2 ∪ CL ∪ CR
    let A1 := C1 ∪ oddSlot N (N / 128) 1 0
    let A2 := C2 ∪ oddSlot (3 * N) (N / 16) 1 0
    let AL := gadWindowSet S.sys T (7 * N) N (epochPair m).1 (zLeft S m t)
    let AR := gadWindowSet S.sys T (12 * N) N (epochPair m).2 (zRight S m t)
    have hAeq : blockTarget S T m t = A1 ∪ A2 ∪ AL ∪ AR := rfl
    have hCsub : ∀ c ∈ Cblk, N ≤ c ∧ c < 13 * N := fun c hc => by
      simp only [Cblk, Finset.mem_union] at hc
      rcases hc with ((hc1 | hc2) | hcL) | hcR
      · have := Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ1s hc1)).1; omega
      · have := Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ2s hc2)).1; omega
      · have := hCLs c hcL; omega
      · have := hCRs c hcR; omega
    have hsym_low : ∀ x ∈ symmDiff (blockTarget S T m t) (finSumset (Bfin m) Cblk), N ≤ x := by
      intro x hx
      rcases Finset.mem_symmDiff.mp hx with ⟨hA, _⟩ | ⟨hS, _⟩
      · exact (mem_blockTarget_bounds S T m t hA).1
      · rcases mem_finSumset.mp hS with ⟨b, _, c, hc, rfl⟩
        have := (hCsub c hc).1; omega
    have hBfin_card : (Bfin m).card ≤ m + 3 := by
      have hsub : Bidx m ⊆ Finset.Icc 1 (m + 2) := Finset.filter_subset _ _
      calc (Bfin m).card ≤ ((Bidx m).image S.sys.q).card + 1 := Finset.card_insert_le _ _
        _ ≤ (Finset.Icc 1 (m + 2)).card + 1 :=
            Nat.add_le_add_right (Finset.card_image_le.trans (Finset.card_le_card hsub)) 1
        _ ≤ m + 3 := by rw [Nat.card_Icc]; omega
    have hBfin_le : ∀ b ∈ Bfin m, b ≤ qMax := fun b hb => by
      rcases Finset.mem_insert.mp hb with rfl | himg
      · exact Nat.zero_le _
      · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
        rcases (hBidx m s).mp hs with ⟨hs1, hsR, _⟩
        by_cases h : s = m + 2; · rw [h]
        · exact le_of_lt (crt_q_strictMono S.sys hs1 (by omega))
    -- Lock helper bounding `|symmDiff (Z ∪ oddSlot a L 1 0) (Bfin + Z)|`.
    have hlock_err : ∀ (a L : ℕ) (Z : Finset ℕ), L ≤ N → Z ⊆ evenSlot a L 1 0 →
        (∀ U : Finset (Fin (m + 2)), U.Nonempty →
          (((oddSlot a L 1 0).filter
              (fun n => a + qMax ≤ n ∧ ∀ s ∈ U, n - sch_qVec S m s ∉ Z)).card : ℝ) <
            (L : ℝ) / (2 : ℝ) ^ U.card + (L : ℝ) / (2 : ℝ) ^ (m + 4)) →
        (finSumset (Bfin m) Z \ (Z ∪ oddSlot a L 1 0)).card ≤ (m + 3) * qMax ∧
        (∀ K₀ ≥ 1, branchCode α (2 * K₀ + 2) ≤ m + 2 →
          (((Z ∪ oddSlot a L 1 0) \ finSumset (Bfin m) Z).card : ℝ) ≤
            (N : ℝ) / (2 : ℝ) ^ K₀ + (N : ℝ) / (2 : ℝ) ^ (m + 4) + (qMax : ℝ)) := by
      intro a L Z hLN hZs hZy
      refine ⟨?_, fun K₀ hK₀ hbcK => ?_⟩
      · have hsub : finSumset (Bfin m) Z \ (Z ∪ oddSlot a L 1 0) ⊆
            (Bfin m).biUnion (fun _ => Finset.Ico (a + L) (a + L + qMax)) := fun x hx => by
          rcases Finset.mem_sdiff.mp hx with ⟨hsum, hnot⟩
          rcases mem_finSumset.mp hsum with ⟨b, hb, c, hc, rfl⟩
          have hcI := Finset.mem_Ico.mp (Finset.mem_filter.mp (hZs hc)).1
          have hce := (Finset.mem_filter.mp (hZs hc)).2.2
          have hble := hBfin_le b hb
          have hge : a + L ≤ b + c := by
            by_contra hlt
            rcases Finset.mem_insert.mp hb with rfl | himg
            · rw [zero_add] at hnot; exact hnot (Finset.mem_union_left _ hc)
            · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
              have hqo := S.sys.q_odd s ((hBidx m s).mp hs).1
              exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.mod_one _, by omega⟩))
          exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_Ico.mpr ⟨hge, by omega⟩⟩
        calc (finSumset (Bfin m) Z \ (Z ∪ oddSlot a L 1 0)).card
            ≤ ∑ _b ∈ Bfin m, (Finset.Ico (a + L) (a + L + qMax)).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ = (Bfin m).card * qMax := by simp [Nat.card_Ico]
          _ ≤ (m + 3) * qMax := Nat.mul_le_mul_right qMax hBfin_card
      · let U : Finset (Fin (m + 2)) := Finset.univ.filter fun s => s.1 + 1 ∈ Bidx m
        have hUK : K₀ ≤ U.card := by
          let f : ℕ → Fin (m + 2) := fun u =>
            if hu : u < K₀ then
              ⟨branchCode α (u + 1) - 1, by
                have h1 := branchCode_pos α (Nat.succ_pos u)
                have h2 := ((branchCode_strictMono α).monotone
                  (by omega : u + 1 ≤ 2 * K₀ + 2)).trans hbcK
                omega⟩
            else ⟨0, by omega⟩
          have himg : (Finset.range K₀).image f ⊆ U := fun s hs => by
            rcases Finset.mem_image.mp hs with ⟨u, hu, rfl⟩
            have hult := Finset.mem_range.mp hu
            have h1 := branchCode_pos α (Nat.succ_pos u)
            have h2 := ((branchCode_strictMono α).monotone
              (by omega : u + 1 ≤ 2 * K₀ + 2)).trans hbcK
            have hfv : (f u).1 = branchCode α (u + 1) - 1 := by
              dsimp only [f]; rw [dif_pos hult]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBidx m _).mpr
              ⟨Nat.succ_pos _, Nat.succ_le_of_lt (f u).2, u + 1, Nat.succ_pos u, by
                rw [hfv]; exact Nat.sub_add_cancel h1⟩⟩
          have hinj : Set.InjOn f (Finset.range K₀ : Set ℕ) := fun u₁ hu₁ u₂ hu₂ heq => by
            have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hu₁)
            have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hu₂)
            have hv : branchCode α (u₁ + 1) - 1 = branchCode α (u₂ + 1) - 1 := by
              have h := congrArg Fin.val heq
              simpa only [f, dif_pos h1, dif_pos h2] using h
            have p1 := branchCode_pos α (Nat.succ_pos u₁)
            have p2 := branchCode_pos α (Nat.succ_pos u₂)
            have heq_bc : branchCode α (u₁ + 1) = branchCode α (u₂ + 1) :=
              Nat.pred_inj p1 p2 hv
            have := (branchCode_strictMono α).injective heq_bc
            omega
          calc K₀ = ((Finset.range K₀).image f).card := by
                rw [Finset.card_image_of_injOn hinj, Finset.card_range]
            _ ≤ U.card := Finset.card_le_card himg
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        let miss := (oddSlot a L 1 0).filter
          fun n => a + qMax ≤ n ∧ ∀ s ∈ U, n - sch_qVec S m s ∉ Z
        have hsub : (Z ∪ oddSlot a L 1 0) \ finSumset (Bfin m) Z ⊆
            Finset.Ico a (a + qMax) ∪ miss := fun n hn => by
          rcases Finset.mem_sdiff.mp hn with ⟨hnA, hnotS⟩
          rcases Finset.mem_union.mp hnA with hZn | ho
          · exfalso; exact hnotS (mem_finSumset.mpr
              ⟨0, Finset.mem_insert_self 0 _, n, hZn, zero_add n⟩)
          · have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp ho).1
            by_cases hlow : n < a + qMax
            · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨hnI.1, hlow⟩)
            · refine Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨ho, by omega, fun s hs hZns => ?_⟩)
              have hqb : sch_qVec S m s ∈ Bfin m := Finset.mem_insert_of_mem
                (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hs).2)
              have _ := hBfin_le _ hqb
              exact hnotS (mem_finSumset.mpr ⟨sch_qVec S m s, hqb, n - sch_qVec S m s, hZns,
                by omega⟩)
        have hc : (((Z ∪ oddSlot a L 1 0) \ finSumset (Bfin m) Z).card : ℝ) ≤
            (qMax : ℝ) + (miss.card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans
            ((Finset.card_union_le _ _).trans (by rw [Nat.card_Ico]; omega))
        have hmy := hZy U hUne
        have hLNr : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hLN
        have h1 : (L : ℝ) / (2 : ℝ) ^ U.card ≤ (N : ℝ) / (2 : ℝ) ^ K₀ :=
          (div_le_div_of_nonneg_right hLNr (by positivity)).trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
              (pow_le_pow_right₀ (by norm_num) hUK))
        have h2 : (L : ℝ) / (2 : ℝ) ^ (m + 4) ≤ (N : ℝ) / (2 : ℝ) ^ (m + 4) :=
          div_le_div_of_nonneg_right hLNr (by positivity)
        linarith
    rcases hlock_err N (N / 128) C1 (Nat.div_le_self _ _) hZ1s
      (fun U hU => hZ1y U hU fun _ _ => Nat.mod_one _) with ⟨h1fp, h1fn⟩
    rcases hlock_err (3 * N) (N / 16) C2 (Nat.div_le_self _ _) hZ2s hZ2y with ⟨h2fp, h2fn⟩
    refine ⟨Cblk, fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)),
      hCsub, hsym_low, fun K₀ hK₀ hbcK => ?_⟩
    have hsub_all : symmDiff (blockTarget S T m t) (finSumset (Bfin m) Cblk) ⊆
        ((A1 \ finSumset (Bfin m) C1) ∪ (A2 \ finSumset (Bfin m) C2) ∪
          (AL \ finSumset (Bfin m) CL) ∪ (AR \ finSumset (Bfin m) CR)) ∪
        ((finSumset (Bfin m) C1 \ A1) ∪ (finSumset (Bfin m) C2 \ A2) ∪
          (finSumset (Bfin m) CL \ AL) ∪ (finSumset (Bfin m) CR \ AR)) := by
      intro x hx
      have hmono : ∀ Y : Finset ℕ, Y ⊆ Cblk → finSumset (Bfin m) Y ⊆ finSumset (Bfin m) Cblk :=
        fun Y hY z hz => by
          rcases mem_finSumset.mp hz with ⟨b, hb, c, hc, rfl⟩
          exact mem_finSumset.mpr ⟨b, hb, c, hY hc, rfl⟩
      rcases Finset.mem_symmDiff.mp hx with ⟨hA, hnS⟩ | ⟨hS, hnA⟩
      · rw [hAeq] at hA
        simp only [Finset.mem_union, Finset.mem_sdiff] at hA ⊢
        left
        rcases hA with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨h,
            fun hs => hnS (hmono C1 (by intro z hz; simp [Cblk, hz]) hs)⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨h,
            fun hs => hnS (hmono C2 (by intro z hz; simp [Cblk, hz]) hs)⟩))
        · exact Or.inl (Or.inr ⟨h, fun hs => hnS (hmono CL (by intro z hz; simp [Cblk, hz]) hs)⟩)
        · exact Or.inr ⟨h, fun hs => hnS (hmono CR (by intro z hz; simp [Cblk, hz]) hs)⟩
      · rcases mem_finSumset.mp hS with ⟨b, hb, c, hc, rfl⟩
        rw [hAeq] at hnA
        simp only [Cblk, Finset.mem_union] at hc hnA
        simp only [Finset.mem_union, Finset.mem_sdiff]
        right
        rcases hc with ((hc | hc) | hc) | hc
        · exact Or.inl (Or.inl (Or.inl ⟨mem_finSumset.mpr ⟨b, hb, c, hc, rfl⟩,
            fun h => hnA (Or.inl (Or.inl (Or.inl h)))⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨mem_finSumset.mpr ⟨b, hb, c, hc, rfl⟩,
            fun h => hnA (Or.inl (Or.inl (Or.inr h)))⟩))
        · exact Or.inl (Or.inr ⟨mem_finSumset.mpr ⟨b, hb, c, hc, rfl⟩,
            fun h => hnA (Or.inl (Or.inr h))⟩)
        · exact Or.inr ⟨mem_finSumset.mpr ⟨b, hb, c, hc, rfl⟩, fun h => hnA (Or.inr h)⟩
    have hcard8 : ((symmDiff (blockTarget S T m t) (finSumset (Bfin m) Cblk)).card : ℝ) ≤
        ((A1 \ finSumset (Bfin m) C1).card : ℝ) + ((A2 \ finSumset (Bfin m) C2).card : ℝ) +
        ((AL \ finSumset (Bfin m) CL).card : ℝ) + ((AR \ finSumset (Bfin m) CR).card : ℝ) +
        ((finSumset (Bfin m) C1 \ A1).card : ℝ) + ((finSumset (Bfin m) C2 \ A2).card : ℝ) +
        ((finSumset (Bfin m) CL \ AL).card : ℝ) + ((finSumset (Bfin m) CR \ AR).card : ℝ) := by
      have hnat : ∀ s1 s2 s3 s4 s5 s6 s7 s8 : Finset ℕ,
          (((s1 ∪ s2 ∪ s3 ∪ s4) ∪ (s5 ∪ s6 ∪ s7 ∪ s8)).card : ℕ) ≤
            s1.card + s2.card + s3.card + s4.card + s5.card + s6.card + s7.card + s8.card := by
        intro s1 s2 s3 s4 s5 s6 s7 s8
        have u1 := Finset.card_union_le (s1 ∪ s2 ∪ s3 ∪ s4) (s5 ∪ s6 ∪ s7 ∪ s8)
        have u2 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
        have u3 := Finset.card_union_le (s1 ∪ s2) s3
        have u4 := Finset.card_union_le s1 s2
        have u5 := Finset.card_union_le (s5 ∪ s6 ∪ s7) s8
        have u6 := Finset.card_union_le (s5 ∪ s6) s7
        have u7 := Finset.card_union_le s5 s6
        omega
      exact_mod_cast (Finset.card_le_card hsub_all).trans (hnat _ _ _ _ _ _ _ _)
    have e1 := h1fn K₀ hK₀ hbcK
    have e2 := h2fn K₀ hK₀ hbcK
    have e3 := hCLfn K₀ hK₀ hbcK
    have e4 := hCRfn K₀ hK₀ hbcK
    have f1 : ((finSumset (Bfin m) C1 \ A1).card : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (qMax : ℝ) := by
      exact_mod_cast h1fp
    have f2 : ((finSumset (Bfin m) C2 \ A2).card : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (qMax : ℝ) := by
      exact_mod_cast h2fp
    have f3 : ((finSumset (Bfin m) CL \ AL).card : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (qMax : ℝ) := by
      exact_mod_cast hCLfp
    have f4 : ((finSumset (Bfin m) CR \ AR).card : ℝ) ≤ ((m + 3 : ℕ) : ℝ) * (qMax : ℝ) := by
      exact_mod_cast hCRfp
    have hm34 : (4 : ℝ) * ((m + 3 : ℕ) : ℝ) + 8 ≤ 12 * ((m + 4 : ℕ) : ℝ) := by push_cast; linarith
    have hqnn : (0 : ℝ) ≤ (qMax : ℝ) := Nat.cast_nonneg qMax
    nlinarith
  let Cblk (m t : ℕ) : Finset ℕ := Classical.choose (hblock m t)
  let Dloc (m t : ℕ) : Finset ℕ := symmDiff (blockTarget S T m t) (finSumset (Bfin m) (Cblk m t))
  let C : Set ℕ := {c : ℕ | ∃ m : ℕ, ∃ t < S.len m, c ∈ Cblk m t}
  -- `HasAtLeastTwo C` from nonemptiness of `zLock1 S 0 0` and `zLock1 S 1 0`.
  have hz1_ne : ∀ m, (zLock1 S m 0).Nonempty := fun m => by
    have hrig := (Classical.choose_spec (sch_exists_templates S m 0).1).2.2 ∅ ∅
      (Finset.empty_subset _) (Finset.empty_subset _) (Nat.zero_le _) (Nat.zero_le _)
    have hempty : finSumset ∅ ∅ = ∅ := by ext x; simp [mem_finSumset]
    rw [hempty, Finset.empty_inter] at hrig
    have hsd : symmDiff (zLock1 S m 0) ∅ = zLock1 S m 0 := symmDiff_bot _
    change _ < (symmDiff (zLock1 S m 0) ∅).card at hrig
    rw [hsd] at hrig
    exact Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hrig)
  have hcardC : HasAtLeastTwo C := by
    rcases hz1_ne 0 with ⟨c₀, hc₀⟩
    rcases hz1_ne 1 with ⟨c₁, hc₁⟩
    have h0C := (Classical.choose_spec (hblock 0 0)).1 hc₀
    have h1C := (Classical.choose_spec (hblock 1 0)).1 hc₁
    have hlt0 : 0 < S.len 0 := by have := S.len_ge_two 0; omega
    have hlt1 : 0 < S.len 1 := by have := S.len_ge_two 1; omega
    have hb0 := (Classical.choose_spec (hblock 0 0)).2.1 c₀ h0C
    have hb1 := (Classical.choose_spec (hblock 1 0)).2.1 c₁ h1C
    have hsep := sch_blocks_lt S hlt0 (Or.inl (by omega : 0 < 1)) (t₂ := 0)
    exact ⟨c₀, ⟨0, 0, hlt0, h0C⟩, c₁, ⟨1, 0, hlt1, h1C⟩, by omega⟩
  -- Decompose `symmDiff (targetSet S T) (Sumset B C) ⊆ Uloc ∪ Ucross`.
  -- Enumerate all valid pairs `(m, t)` (`t < S.len m`) bijectively by `idx : ℕ`.
  let stepIdx : ℕ × ℕ → ℕ × ℕ := fun cur =>
    if cur.2 + 1 < S.len cur.1 then (cur.1, cur.2 + 1) else (cur.1 + 1, 0)
  obtain ⟨validIdx, hv0, hvS⟩ : ∃ f : ℕ → ℕ × ℕ, f 0 = (0, 0) ∧ ∀ i, f (i + 1) = stepIdx (f i) :=
    ⟨fun i => Nat.rec (0, 0) (fun _ cur => stepIdx cur) i, rfl, fun _ => rfl⟩
  have hvalid_lt : ∀ i, (validIdx i).2 < S.len (validIdx i).1 := by
    intro i; induction i with
    | zero => rw [hv0]; exact lt_of_lt_of_le (by omega : 0 < 2) (S.len_ge_two 0)
    | succ i _ =>
      rw [hvS i]; dsimp only [stepIdx]; split_ifs with h
      · exact h
      · exact lt_of_lt_of_le (by omega : 0 < 2) (S.len_ge_two ((validIdx i).1 + 1))
  have hvalid_mono : ∀ {i j}, i < j →
      (validIdx i).1 < (validIdx j).1 ∨
        ((validIdx i).1 = (validIdx j).1 ∧ (validIdx i).2 < (validIdx j).2) := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      have hstep : (validIdx j).1 < (validIdx (j + 1)).1 ∨
          ((validIdx j).1 = (validIdx (j + 1)).1 ∧ (validIdx j).2 < (validIdx (j + 1)).2) := by
        rw [hvS j]; dsimp only [stepIdx]; split_ifs <;> simp
      by_cases hij' : i = j
      · subst hij'; exact hstep
      · rcases ih (by omega) with h1 | ⟨h1, h2⟩ <;> rcases hstep with g1 | ⟨g1, g2⟩
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, by omega⟩
  have hvalid_surj : ∀ m t, t < S.len m → ∃ i, validIdx i = (m, t) := by
    intro m; induction m with
    | zero =>
      intro t ht; induction t with
      | zero => exact ⟨0, hv0⟩
      | succ t iht =>
        rcases iht (by omega) with ⟨i, hi⟩
        exact ⟨i + 1, by rw [hvS i, hi]; simp [stepIdx, ht]⟩
    | succ m ihm =>
      have hex0 : ∃ i, validIdx i = (m + 1, 0) := by
        rcases ihm (S.len m - 1) (by have := S.len_ge_two m; omega) with ⟨i, hi⟩
        have hnot : ¬ (S.len m - 1 + 1 < S.len m) := by omega
        exact ⟨i + 1, by rw [hvS i, hi]; simp [stepIdx, hnot]⟩
      intro t ht; induction t with
      | zero => exact hex0
      | succ t iht =>
        rcases iht (by omega) with ⟨i, hi⟩
        exact ⟨i + 1, by rw [hvS i, hi]; simp [stepIdx, ht]⟩
  -- Apply `weightedDensityZero_of_anchored_slices` to `D_local`!
  let Sloc (i : ℕ) : Finset ℕ := Dloc (validIdx i).1 (validIdx i).2
  let Mloc (i : ℕ) : ℕ := S.scale (validIdx i).1 (validIdx i).2
  let θloc (i : ℕ) : ℝ :=
    2 * (((Sloc i).card : ℝ) / (Mloc i : ℝ))
  have hMloc_even : ∀ i, (Mloc i : ℝ) = 2 * ((Mloc i / 2 : ℕ) : ℝ) := fun i => by
    have hd := sch_dvd_128 S (validIdx i).1 (validIdx i).2
    have : Mloc i = 2 * (Mloc i / 2) := by dsimp only [Mloc]; omega
    exact_mod_cast this
  have hMloc_ge2 : ∀ i, 2 ≤ Mloc i := fun i => by
    dsimp only [Mloc]; rw [S.scale_def]
    exact le_trans (by norm_num : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by omega) (by have := S.e0_ge_kappa (validIdx i).1; omega))
  have hloc_disj : Pairwise fun i j =>
      Disjoint (Finset.Ico (Mloc i / 2) (Mloc i)) (Finset.Ico (Mloc j / 2) (Mloc j)) := by
    intro i j hij
    have hsep : ∀ {a b}, a < b → Mloc a ≤ Mloc b / 2 := fun {a b} hab => by
      have := sch_blocks_lt S (hvalid_lt a) (hvalid_mono hab)
      change 16 * Mloc a ≤ Mloc b at this; omega
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    rcases Finset.mem_Ico.mp h1 with ⟨_, _⟩
    rcases Finset.mem_Ico.mp h2 with ⟨_, _⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have := hsep h; omega
    · have := hsep h; omega
  have hθloc_lim : Tendsto θloc atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₀, hK₀1, hK₀_small⟩ : ∃ K₀ ≥ 1, (32 : ℝ) / (2 : ℝ) ^ K₀ < ε := by
      obtain ⟨K, hK⟩ := exists_nat_gt (32 / ε)
      refine ⟨K + 1, Nat.succ_pos K, ?_⟩
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (K + 1))]
      have h1 : (32 : ℝ) < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      have h2 : (K : ℝ) ≤ (2 : ℝ) ^ (K + 1) := by
        exact_mod_cast (le_of_lt (Nat.lt_succ_self K)).trans (le_of_lt Nat.lt_two_pow_self)
      nlinarith
    let M₀ := max (branchCode α (2 * K₀ + 2)) K₀
    rcases hvalid_surj M₀ 0 (by have := S.len_ge_two M₀; omega) with ⟨i₀, hi₀⟩
    refine ⟨i₀, fun i hi => ?_⟩
    have hm_ge : M₀ ≤ (validIdx i).1 := by
      by_cases heq : i = i₀
      · rw [heq, hi₀]
      · rcases hvalid_mono (by omega : i₀ < i) with h | ⟨h, _⟩ <;> rw [hi₀] at h <;> omega
    set m := (validIdx i).1
    set t := (validIdx i).2
    have hbcK : branchCode α (2 * K₀ + 2) ≤ m + 2 := by
      have : branchCode α (2 * K₀ + 2) ≤ M₀ := le_max_left _ _; omega
    have hmK : K₀ ≤ m := le_trans (le_max_right _ _) hm_ge
    have hcard := (Classical.choose_spec (hblock m t)).2.2.2 K₀ hK₀1 hbcK
    have hq_le : ((m + 4 : ℕ) : ℝ) * (S.sys.q (m + 2) : ℝ) ≤
        (Mloc i : ℝ) / (2 : ℝ) ^ (m + 12) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := (S.e0_qsmall m).trans (sch_scale_mono S m (Nat.zero_le t))
      have h2 : (m + 4) * S.sys.q (m + 2) * 2 ^ (m + 12) ≤ Mloc i := by
        calc (m + 4) * S.sys.q (m + 2) * 2 ^ (m + 12)
            = 2 ^ (m + 12) * (m + 4) * S.sys.q (m + 2) := by ring
          _ ≤ Mloc i := h1
      exact_mod_cast h2
    have hpow1 : (Mloc i : ℝ) / (2 : ℝ) ^ (m + 4) ≤ (Mloc i : ℝ) / (2 : ℝ) ^ K₀ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpow2 : (12 : ℝ) * ((Mloc i : ℝ) / (2 : ℝ) ^ (m + 12)) ≤
        (Mloc i : ℝ) / (2 : ℝ) ^ K₀ := by
      have h12 : (12 : ℝ) * (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ (m + 12) := by
        calc (12 : ℝ) * (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ 12 * (2 : ℝ) ^ K₀ :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (K₀ + 12) := by rw [← pow_add, add_comm]
          _ ≤ (2 : ℝ) ^ (m + 12) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ (Mloc i : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hMpos : (0 : ℝ) < (Mloc i : ℝ) := by
      have := hMloc_ge2 i; exact_mod_cast (by omega : 0 < Mloc i)
    have htot : ((Sloc i).card : ℝ) ≤ 16 * ((Mloc i : ℝ) / (2 : ℝ) ^ K₀) := by
      change ((Dloc m t).card : ℝ) ≤ _
      linarith
    have hθle : θloc i ≤ (32 : ℝ) / (2 : ℝ) ^ K₀ := by
      have h1 : ((Sloc i).card : ℝ) / (Mloc i : ℝ) ≤ 16 / (2 : ℝ) ^ K₀ := by
        rw [div_le_div_iff₀ hMpos (by positivity)]
        rw [mul_div_assoc', le_div_iff₀ (by positivity)] at htot
        linarith
      calc θloc i = 2 * (((Sloc i).card : ℝ) / (Mloc i : ℝ)) := rfl
        _ ≤ 2 * (16 / (2 : ℝ) ^ K₀) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = (32 : ℝ) / (2 : ℝ) ^ K₀ := by ring
    have hθnn : 0 ≤ θloc i := by dsimp only [θloc]; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hθnn]
    linarith
  have hUloc_Zw : (⋃ i : ℕ, (Sloc i : Set ℕ)) ∈ WeightedDensityZero w :=
    weightedDensityZero_of_anchored_slices hw Sloc Mloc θloc hMloc_ge2
      (fun i k hk => (Classical.choose_spec (hblock _ _)).2.2.1 k hk)
      hloc_disj (fun i => by dsimp only [θloc]; positivity)
      (fun i => by
        dsimp only [θloc]
        rw [hMloc_even i]
        have hpos : (0 : ℝ) < ((Mloc i / 2 : ℕ) : ℝ) := by
          have := hMloc_ge2 i; exact_mod_cast (by omega : 0 < Mloc i / 2)
        field_simp; exact le_rfl)
      hθloc_lim
  -- Apply `weightedDensityZero_of_anchored_slices` to the cross-scale slices `Scross u`.
  let Scross (u : ℕ) : Finset ℕ :=
    Finset.Ico (S.sys.q (u + 3)) (S.sys.q (u + 3) + 16 * S.scale u (S.len u - 1))
  let Mcross (u : ℕ) : ℕ := S.sys.q (u + 3)
  let θcross (u : ℕ) : ℝ := (4 : ℝ) / (2 : ℝ) ^ (u + 16)
  have hMcross_ge2 : ∀ u, 2 ≤ Mcross u := fun u => by
    have h1 := S.q_gap u
    have h2 : 1 ≤ S.scale u (S.len u - 1) := by rw [S.scale_def]; exact Nat.one_le_two_pow
    have h3 : 1 ≤ 2 ^ (u + 16) := Nat.one_le_two_pow
    dsimp only [Mcross]; nlinarith
  have hcross_disj : Pairwise fun u v =>
      Disjoint (Finset.Ico (Mcross u / 2) (Mcross u)) (Finset.Ico (Mcross v / 2) (Mcross v)) := by
    intro u v huv
    have hsep : ∀ {a b}, a < b → 2 * Mcross a < Mcross b := fun {a b} hab => by
      have h1 := S.sys.p_gt_prev_q (a + 3) (b + 3) (by omega) (by omega)
      have h2 := S.sys.ell_gt_p (b + 3) (by omega)
      have h3 := S.sys.q_gt_ell (b + 3) (by omega)
      have hc : 2 ≤ 32 * (b + 3 + 2) ^ 2 := by
        have : 1 ≤ (b + 3 + 2) ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity); omega
      have h2q : 2 * S.sys.q (a + 3) ≤ 32 * (b + 3 + 2) ^ 2 * S.sys.q (a + 3) :=
        Nat.mul_le_mul_right _ hc
      have hel : S.sys.ell (b + 3) ≤ 32 * (b + 3 + 2) ^ 2 * S.sys.ell (b + 3) :=
        Nat.le_mul_of_pos_left _ (by omega)
      dsimp only [Mcross]; omega
    refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
    rcases Finset.mem_Ico.mp h1 with ⟨_, _⟩
    rcases Finset.mem_Ico.mp h2 with ⟨_, _⟩
    rcases lt_or_gt_of_ne huv with h | h
    · have := hsep h; omega
    · have := hsep h; omega
  have hθcross_lim : Tendsto θcross atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨U, hU⟩ := exists_nat_gt (4 / ε)
    refine ⟨U, fun u hu => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp only [θcross]; positivity)]
    dsimp only [θcross]
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (4 : ℝ) < (U : ℝ) * ε := (div_lt_iff₀ hε).mp hU
    have h2 : (U : ℝ) ≤ (2 : ℝ) ^ (u + 16) := by
      exact_mod_cast (hu.trans (by omega : u ≤ u + 16)).trans (le_of_lt Nat.lt_two_pow_self)
    nlinarith
  have hUcross_Zw : (⋃ u : ℕ, (Scross u : Set ℕ)) ∈ WeightedDensityZero w :=
    weightedDensityZero_of_anchored_slices hw Scross Mcross θcross hMcross_ge2
      (fun u k hk => (Finset.mem_Ico.mp hk).1)
      hcross_disj (fun u => by dsimp only [θcross]; positivity)
      (fun u => by
        rw [Nat.card_Ico]
        have hgap := S.q_gap u
        have hhalf : Mcross u ≤ 4 * (Mcross u / 2) := by have := hMcross_ge2 u; omega
        have hmul : 2 ^ (u + 16) * (16 * S.scale u (S.len u - 1)) ≤ 4 * (Mcross u / 2) :=
          (le_of_lt hgap).trans hhalf
        have hmulR : (2 : ℝ) ^ (u + 16) * (16 * (S.scale u (S.len u - 1) : ℝ)) ≤
            4 * ((Mcross u / 2 : ℕ) : ℝ) := by exact_mod_cast hmul
        have hposK : (0 : ℝ) < (2 : ℝ) ^ (u + 16) := by positivity
        have hposM : (0 : ℝ) < ((Mcross u / 2 : ℕ) : ℝ) := by
          have := hMcross_ge2 u; exact_mod_cast (by omega : 0 < Mcross u / 2)
        have hsub : S.sys.q (u + 3) + 16 * S.scale u (S.len u - 1) - S.sys.q (u + 3) =
            16 * S.scale u (S.len u - 1) := Nat.add_sub_cancel_left _ _
        dsimp only [θcross]
        rw [hsub, div_mul_eq_mul_div, le_div_iff₀ hposK]
        push_cast at hmulR ⊢; linarith)
      hθcross_lim
  -- Final inclusion `symmDiff (targetSet S T) (Sumset B C) ⊆ Uloc ∪ Ucross`!
  have hsub_tot : symmDiff (targetSet S T) (Sumset B C) ⊆
      (⋃ i : ℕ, (Sloc i : Set ℕ)) ∪ (⋃ u : ℕ, (Scross u : Set ℕ)) := by
    intro x hx
    rcases hx with ⟨hxA, hnotS⟩ | ⟨hxS, hnotA⟩
    · rcases hxA with ⟨m, t, ht, hxblk⟩
      rcases hvalid_surj m t ht with ⟨i, hi⟩
      refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
      dsimp only [Sloc, Dloc]; rw [hi]
      refine Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inl ⟨hxblk, fun hfs => hnotS ?_⟩))
      rcases mem_finSumset.mp hfs with ⟨b, hb, c, hc, rfl⟩
      have hbB : b ∈ B := by
        rcases Finset.mem_insert.mp hb with rfl | himg
        · exact Set.mem_insert 0 _
        · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
          rcases (hBidx m s).mp hs with ⟨_, _, k, hk1, rfl⟩
          exact Set.mem_insert_of_mem 0 ⟨k, hk1, rfl⟩
      exact ⟨b, hbB, c, ⟨m, t, ht, hc⟩, rfl⟩
    · rcases hxS with ⟨b, hbB, c, ⟨m, t, ht, hc⟩, rfl⟩
      have hnotBlk : b + c ∉ blockTarget S T m t := fun h => hnotA ⟨m, t, ht, h⟩
      rcases hbB with rfl | ⟨k, hk1, rfl⟩
      · rcases hvalid_surj m t ht with ⟨i, hi⟩
        refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        dsimp only [Sloc, Dloc]; rw [hi]
        exact Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inr
          ⟨mem_finSumset.mpr ⟨0, Finset.mem_insert_self 0 _, c, hc, rfl⟩, hnotBlk⟩))
      · by_cases hsR : branchCode α k ≤ m + 2
        · rcases hvalid_surj m t ht with ⟨i, hi⟩
          refine Or.inl (Set.mem_iUnion.mpr ⟨i, ?_⟩)
          dsimp only [Sloc, Dloc]; rw [hi]
          have hqB : S.sys.q (branchCode α k) ∈ Bfin m := Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ ((hBidx m _).mpr ⟨branchCode_pos α hk1, hsR, k, hk1, rfl⟩))
          exact Finset.mem_coe.mpr (Finset.mem_symmDiff.mpr (Or.inr
            ⟨mem_finSumset.mpr ⟨_, hqB, c, hc, rfl⟩, hnotBlk⟩))
        · let u := branchCode α k - 3
          have hu_eq : branchCode α k = u + 3 := by omega
          have hmu : m ≤ u := by omega
          have hclt : c < 16 * S.scale u (S.len u - 1) := by
            have hc13 := (Classical.choose_spec (hblock m t)).2.1 c hc
            have h1 : S.scale m t ≤ S.scale u (S.len u - 1) := by
              by_cases heq : m = u
              · have htu : t < S.len u := heq ▸ ht
                rw [heq]; exact sch_scale_mono S u (Nat.le_sub_one_of_lt htu)
              · have := sch_scale_next_epoch S ht (by omega : m < u) (t₂ := S.len u - 1)
                omega
            omega
          refine Or.inr (Set.mem_iUnion.mpr ⟨u, Finset.mem_coe.mpr ?_⟩)
          dsimp only [Scross]; rw [← hu_eq]
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hD_Zw : symmDiff (targetSet S T) (Sumset B C) ∈ WeightedDensityZero w :=
    weightedDensityZero_mono hw hsub_tot (weightedDensityZero_union hw hUloc_Zw hUcross_Zw)
  exact fun hirr => hirr B C hcardB hcardC hD_Zw

/-! ### Soundness: any `Z_w`-approximate factorization produces an infinite branch -/

/-- Algebraic goodness of a translated factor `X ⊆ ℕ` (`0 ∈ X`) on gadget `g = (isExt, j)`. -/
private def goodOnGadget (sys : CRTSystem) (T : Set (List ℕ)) (X : Set ℕ)
    (g : Bool × ℕ) : Prop :=
  if g.1 then
    validNode T g.2 →
      ∀ bstar ∈ X, ∃ b' ∈ X, ∃ y ∈ extG2 sys T g.2,
        (bstar + y) % extMod sys g.2 ∈ extG2 sys T g.2 ∧
        (b' + y) % extMod sys g.2 = (2 * extUnit sys g.2) % extMod sys g.2
  else
    ∀ b ∈ X, ∃ g₁ ∈ selfG2 sys T g.2, ∃ g₂ ∈ selfG2 sys T g.2,
      (b + g₂) % selfMod sys g.2 = g₁

/-- Soundness of `phiMap S`: if `targetSet S T ∉ SumsetIrreducibles (WeightedDensityZero w)`,
then `T` has an infinite branch. -/
private lemma targetSet_branch_of_not_irreducible {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (S : EpochSchedule w) {T : Set (List ℕ)}
    (hnot : targetSet S T ∉ SumsetIrreducibles (WeightedDensityZero w)) :
    HasInfiniteBranch T := by
  classical
  change ¬ (∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C →
    symmDiff (targetSet S T) (Sumset B C) ∉ WeightedDensityZero w) at hnot
  push Not at hnot
  rcases hnot with ⟨B, C, hcardB, hcardC, hD_Zw⟩
  set A := targetSet S T
  set D := symmDiff A (Sumset B C)
  have hBne : B.Nonempty := let ⟨x, hx, _⟩ := hcardB; ⟨x, hx⟩
  have hCne : C.Nonempty := let ⟨x, hx, _⟩ := hcardC; ⟨x, hx⟩
  let bmin : ℕ := sInf B
  let cmin : ℕ := sInf C
  have hbmin : bmin ∈ B := Nat.sInf_mem hBne
  have hcmin : cmin ∈ C := Nat.sInf_mem hCne
  let B₀ : Set ℕ := {x : ℕ | x + bmin ∈ B}
  let C₀ : Set ℕ := {y : ℕ | y + cmin ∈ C}
  have h0B₀ : 0 ∈ B₀ := by change 0 + bmin ∈ B; rwa [zero_add]
  have h0C₀ : 0 ∈ C₀ := by change 0 + cmin ∈ C; rwa [zero_add]
  have hcardB₀ : HasAtLeastTwo B₀ := by
    rcases hcardB with ⟨x, hx, y, hy, hne⟩
    have hxge : bmin ≤ x := Nat.sInf_le hx
    have hyge : bmin ≤ y := Nat.sInf_le hy
    exact ⟨x - bmin, by change x - bmin + bmin ∈ B; rwa [Nat.sub_add_cancel hxge],
      y - bmin, by change y - bmin + bmin ∈ B; rwa [Nat.sub_add_cancel hyge], by omega⟩
  have hcardC₀ : HasAtLeastTwo C₀ := by
    rcases hcardC with ⟨x, hx, y, hy, hne⟩
    have hxge : cmin ≤ x := Nat.sInf_le hx
    have hyge : cmin ≤ y := Nat.sInf_le hy
    exact ⟨x - cmin, by change x - cmin + cmin ∈ C; rwa [Nat.sub_add_cancel hxge],
      y - cmin, by change y - cmin + cmin ∈ C; rwa [Nat.sub_add_cancel hyge], by omega⟩
  let Cshift : Set ℕ := {z : ℕ | ∃ c ∈ C, c + bmin = z}
  let Bshift : Set ℕ := {z : ℕ | ∃ b ∈ B, b + cmin = z}
  have hsum_B₀ : Sumset B₀ Cshift = Sumset B C := by
    ext n; constructor
    · rintro ⟨x, hx, _, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨x + bmin, hx, c, hc, by ring⟩
    · rintro ⟨b, hb, c, hc, rfl⟩
      have hge : bmin ≤ b := Nat.sInf_le hb
      exact ⟨b - bmin, by change b - bmin + bmin ∈ B; rwa [Nat.sub_add_cancel hge],
        c + bmin, ⟨c, hc, rfl⟩, by omega⟩
  have hsum_C₀ : Sumset C₀ Bshift = Sumset B C := by
    ext n; constructor
    · rintro ⟨y, hy, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, y + cmin, hy, by ring⟩
    · rintro ⟨b, hb, c, hc, rfl⟩
      have hge : cmin ≤ c := Nat.sInf_le hc
      exact ⟨c - cmin, by change c - cmin + cmin ∈ C; rwa [Nat.sub_add_cancel hge],
        b + cmin, ⟨b, hb, rfl⟩, by omega⟩
  -- Block geometry of `A = targetSet S T` on `[0, 16 * S.scale m t)`.
  have hA_low : ∀ m t, t < S.len m →
      ∀ n < S.scale m t, n ∈ A → n < 13 * sch_prevScale S m t := by
    intro m t ht n hnlt ⟨m', t', ht', hnblk⟩
    rcases mem_blockTarget_bounds S T m' t' hnblk with ⟨hlo, hhi⟩
    have hnot_ge : ¬ (m < m' ∨ (m = m' ∧ t ≤ t')) := by
      rintro (hm | ⟨rfl, htt⟩)
      · have := sch_blocks_lt S ht (Or.inl hm) (t₂ := t'); omega
      · by_cases heq : t = t'
        · subst heq; omega
        · have hlt' : t < t' := by omega
          have := sch_blocks_lt S ht (Or.inr ⟨rfl, hlt'⟩); omega
    have hle_prev : S.scale m' t' ≤ sch_prevScale S m t := by
      unfold sch_prevScale
      by_cases ht0 : t = 0
      · rw [if_pos ht0]
        have hm'lt : m' < m := by omega
        rw [if_neg (by omega : m ≠ 0)]
        by_cases hprev : m' = m - 1
        · rw [hprev]; exact sch_scale_mono S (m - 1) (by rw [← hprev]; omega)
        · have := sch_scale_next_epoch S ht' (by omega : m' < m - 1)
            (t₂ := S.len (m - 1) - 1)
          omega
      · rw [if_neg ht0]
        by_cases hmm : m' = m
        · subst hmm; exact sch_scale_mono S m' (by omega)
        · have hmlt : m' < m := by omega
          have := sch_scale_next_epoch S ht' hmlt (t₂ := t - 1); omega
    omega
  have hA_only : ∀ m t, t < S.len m → ∀ n, S.scale m t ≤ n → n < 16 * S.scale m t →
      (n ∈ A ↔ n ∈ blockTarget S T m t) := by
    intro m t ht n hnlo hnhi
    refine ⟨?_, fun h => ⟨m, t, ht, h⟩⟩
    rintro ⟨m', t', ht', hblk⟩
    by_cases heq : m' = m ∧ t' = t
    · rwa [heq.1, heq.2] at hblk
    · exfalso
      rcases mem_blockTarget_bounds S T m' t' hblk with ⟨h1, h2⟩
      have hord : (m' < m ∨ (m' = m ∧ t' < t)) ∨ (m < m' ∨ (m = m' ∧ t < t')) := by omega
      rcases hord with h | h
      · have := sch_blocks_lt S ht' h; omega
      · have := sch_blocks_lt S ht h; omega
  -- Single-window contradiction helper applying `extract_from_locked_gadget`.
  have hwin_good : ∀ (m t a : ℕ) (ht : t < S.len m) (g : Bool × ℕ) (Z : Finset ℕ)
      (X X₀ Y : Set ℕ) (xmin xstar : ℕ),
      (a = 7 * S.scale m t ∨ a = 12 * S.scale m t) →
      1 ≤ g.2 →
      epsExp (extMod S.sys g.2) + 16 ≤ S.kappa m →
      Z ⊆ evenSlot a (S.scale m t / 4) (gadMod S.sys g) (gadLock S.sys g) →
      (∀ P Q : Finset ℕ, P ⊆ Finset.range (16 * S.scale m t) →
        Q ⊆ Finset.range (16 * S.scale m t) →
        P.card ≤ S.scale m t / 2 ^ deltaExp (gadMod S.sys g) →
        Q.card ≤ S.scale m t / 2 ^ deltaExp (gadMod S.sys g) →
        S.scale m t / 2 ^ epsExp (gadMod S.sys g) <
          (symmDiff Z (finSumset P Q ∩
            evenSlot a (S.scale m t / 4) (gadMod S.sys g) (gadLock S.sys g))).card) →
      (∀ n, a - S.scale m t / 8 ≤ n → n < a + S.scale m t / 4 + S.scale m t / 64 →
        (n ∈ blockTarget S T m t ↔ n ∈ gadWindowSet S.sys T a (S.scale m t) g Z)) →
      X₀ = {u | u + xmin ∈ X} → 0 ∈ X₀ → Sumset X₀ Y = Sumset B C →
      xmin < S.scale m t / 256 → xstar < S.scale m t / 64 → xstar ∈ X₀ →
      (∀ x ∈ X, S.scale m t / 8 ≤ x → x < 51 * (S.scale m t / 4) → False) →
      (X ∩ Set.Iio (S.scale m t / 8)).ncard ≤
        13 * sch_prevScale S m t + (D ∩ Set.Iic (16 * S.scale m t)).ncard →
      (D ∩ Set.Iic (16 * S.scale m t)).ncard ≤ S.scale m t / 2 ^ S.kappa m →
      (if g.1 then
        validNode T g.2 → ∃ b' ∈ X₀, ∃ y ∈ extG2 S.sys T g.2,
          (xstar + y) % extMod S.sys g.2 ∈ extG2 S.sys T g.2 ∧
          (b' + y) % extMod S.sys g.2 = (2 * extUnit S.sys g.2) % extMod S.sys g.2
      else
        ∃ g₁ ∈ selfG2 S.sys T g.2, ∃ g₂ ∈ selfG2 S.sys T g.2,
          (xstar + g₂) % selfMod S.sys g.2 = g₁) := by
    intro m t a ht g Z X X₀ Y xmin xstar ha hj hkap hZsub hZrig hwin hX₀def h0X₀ hsumXY
      hxmin hxstar hxstar_mem hXgap hXsmall hDle
    set N := S.scale m t
    have hdvd : 128 ∣ N := sch_dvd_128 S m t
    have hN256 : 256 ≤ N := by
      dsimp only [N]; rw [S.scale_def]
      exact le_trans (by norm_num : 256 ≤ 2 ^ 8)
        (Nat.pow_le_pow_right (by omega) (by have := S.e0_ge_kappa m; omega))
    have hX₀_gap : ∀ u ∈ X₀, N / 8 ≤ u → u < a + N / 4 → False := fun u hu h1 h2 => by
      have huX : u + xmin ∈ X := by rw [hX₀def] at hu; exact hu
      exact hXgap (u + xmin) huX (by omega) (by rcases ha with rfl | rfl <;> omega)
    have hX₀_card : (X₀ ∩ Set.Iio (N / 8)).ncard ≤ (X ∩ Set.Iio (N / 8)).ncard := by
      let F₀ := (Finset.range (N / 8)).filter (· ∈ X₀)
      let F := (Finset.range (N / 8)).filter (· ∈ X)
      have e0 : X₀ ∩ Set.Iio (N / 8) = (F₀ : Set ℕ) := by ext u; simp [F₀, Set.mem_Iio, and_comm]
      have e1 : X ∩ Set.Iio (N / 8) = (F : Set ℕ) := by ext u; simp [F, Set.mem_Iio, and_comm]
      rw [e0, e1, Set.ncard_coe_finset, Set.ncard_coe_finset]
      refine Finset.card_le_card_of_injOn (· + xmin) (fun u hu => ?_)
        (fun u₁ _ u₂ _ h => Nat.add_right_cancel h)
      rcases Finset.mem_filter.mp hu with ⟨hur, huX₀⟩
      have hult := Finset.mem_range.mp hur
      have huX : u + xmin ∈ X := by rw [hX₀def] at huX₀; exact huX₀
      have hlt' : u + xmin < N / 8 := by
        by_contra hge; exact hXgap (u + xmin) huX (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', huX⟩
    have hM_le : gadMod S.sys g ≤ extMod S.sys g.2 := (gadMod_props S.sys hj).2.2.2
    have hkap_d : deltaExp (gadMod S.sys g) + 4 ≤ S.kappa m := by
      have : deltaExp (gadMod S.sys g) ≤ deltaExp (extMod S.sys g.2) := by
        unfold deltaExp; omega
      unfold epsExp at hkap; omega
    have hkap_e : epsExp (gadMod S.sys g) ≤ S.kappa m := by
      have : epsExp (gadMod S.sys g) ≤ epsExp (extMod S.sys g.2) := by
        unfold epsExp deltaExp; omega
      omega
    have hprev_le : sch_prevScale S m t ≤ N / 2 ^ S.kappa m :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (sch_prevScale_gap S m t)
    have hX₀_small : (X₀ ∩ Set.Iio (N / 8)).ncard ≤ N / 2 ^ deltaExp (gadMod S.sys g) := by
      have h14 : 14 * (N / 2 ^ S.kappa m) ≤ N / 2 ^ deltaExp (gadMod S.sys g) := by
        refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
        have hpow : 16 * 2 ^ deltaExp (gadMod S.sys g) ≤ 2 ^ S.kappa m := by
          calc 16 * 2 ^ deltaExp (gadMod S.sys g)
              = 2 ^ (deltaExp (gadMod S.sys g) + 4) := by rw [pow_add]; ring
            _ ≤ 2 ^ S.kappa m := Nat.pow_le_pow_right (by omega) hkap_d
        calc 14 * (N / 2 ^ S.kappa m) * 2 ^ deltaExp (gadMod S.sys g)
            ≤ (N / 2 ^ S.kappa m) * (16 * 2 ^ deltaExp (gadMod S.sys g)) := by
              have : 14 * 2 ^ deltaExp (gadMod S.sys g) ≤ 16 * 2 ^ deltaExp (gadMod S.sys g) :=
                Nat.mul_le_mul_right _ (by omega)
              calc 14 * (N / 2 ^ S.kappa m) * 2 ^ deltaExp (gadMod S.sys g)
                  = (N / 2 ^ S.kappa m) * (14 * 2 ^ deltaExp (gadMod S.sys g)) := by ring
                _ ≤ _ := Nat.mul_le_mul_left _ this
          _ ≤ (N / 2 ^ S.kappa m) * 2 ^ S.kappa m := Nat.mul_le_mul_left _ hpow
          _ ≤ N := Nat.div_mul_le_self _ _
      exact (hX₀_card.trans hXsmall).trans (by omega)
    have hD_eps : (symmDiff A (Sumset X₀ Y) ∩ Set.Iic (16 * N)).ncard ≤
        N / 2 ^ epsExp (gadMod S.sys g) := by
      rw [hsumXY]
      exact hDle.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) hkap_e)
        (Nat.two_pow_pos _))
    have hact := mem_gadWindowSet_active S.sys T hj hZsub
    have hA_win : ∀ n, a - N / 8 ≤ n → n < a + N / 4 + N / 64 →
        (n ∈ A ↔ n ∈ gadWindowSet S.sys T a N g Z) := fun n h1 h2 =>
      (hA_only m t ht n (by rcases ha with rfl | rfl <;> omega)
        (by rcases ha with rfl | rfl <;> omega)).trans (hwin n h1 h2)
    by_cases hgb : g.1 = false
    · rw [if_neg (by simp [hgb])]
      have hMpos : 1 ≤ selfMod S.sys g.2 := by
        simpa [gadMod, hgb] using (gadMod_props S.sys hj).1
      have hGsub : ∀ r ∈ selfG2 S.sys T g.2, r < selfMod S.sys g.2 := fun r hr => by
        unfold selfG2 at hr
        cases hvl : validList T g.2 with
        | nil => rw [hvl, modSumList, Finset.mem_singleton] at hr; omega
        | cons u us =>
          rw [hvl, modSumList] at hr
          exact Finset.mem_range.mp (modAdd_subset_range hMpos _ _ hr)
      obtain ⟨_, _, y, hy, hxy, _⟩ := extract_from_locked_gadget
        (A := A) (B := X₀) (C := Y) (M := selfMod S.sys g.2) (g := 0)
        (G := selfG2 S.sys T g.2) (Z := Z)
        ha hN256 hMpos hGsub
        (fun n h1 h2 hnA => by
          have hg' := (hA_win n h1 h2).mp hnA
          exact ⟨(hact.1 n hg').1, (hact.1 n hg').2, (hact.2.1 hgb).1 n hg'⟩)
        (by simpa [gadMod, gadLock, hgb] using hZsub)
        (fun n hn => by
          rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1 with ⟨h1, h2⟩
          exact (hA_win n (by omega) (by omega)).trans ((hact.2.1 hgb).2 n hn))
        (by simpa [gadMod, gadLock, hgb] using hZrig)
        h0X₀ hxstar_mem hxstar hX₀_gap
        (by simpa [gadMod, hgb] using hX₀_small)
        (by simpa [gadMod, hgb] using hD_eps)
      exact ⟨(xstar + y) % selfMod S.sys g.2, hxy, y, hy, rfl⟩
    · have hgt' : g.1 = true := by cases h : g.1 <;> simp_all
      rw [if_pos hgt']
      intro hv
      have hMpos : 1 ≤ extMod S.sys g.2 := by
        simpa [gadMod, hgt'] using (gadMod_props S.sys hj).1
      have hGsub : ∀ r ∈ extG2 S.sys T g.2, r < extMod S.sys g.2 := fun r hr => by
        unfold extG2 at hr
        cases hvl : validList T g.2 with
        | nil => rw [hvl, modSumList, Finset.mem_singleton] at hr; omega
        | cons u us =>
          rw [hvl, modSumList] at hr
          exact Finset.mem_range.mp (modAdd_subset_range hMpos _ _ hr)
      exact extract_from_locked_gadget
        (A := A) (B := X₀) (C := Y) (M := extMod S.sys g.2)
        (g := (2 * extUnit S.sys g.2) % extMod S.sys g.2)
        (G := extG2 S.sys T g.2) (Z := Z)
        ha hN256 hMpos hGsub
        (fun n h1 h2 hnA => by
          have hg' := (hA_win n h1 h2).mp hnA
          exact ⟨(hact.1 n hg').1, (hact.1 n hg').2, (hact.2.2 hgt' hv).1 n hg'⟩)
        (by simpa [gadMod, gadLock, hgt'] using hZsub)
        (fun n hn => by
          rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1 with ⟨h1, h2⟩
          exact (hA_win n (by omega) (by omega)).trans ((hact.2.2 hgt' hv).2 n hn))
        (by simpa [gadMod, gadLock, hgt'] using hZrig)
        h0X₀ hxstar_mem hxstar hX₀_gap
        (by simpa [gadMod, hgt'] using hX₀_small)
        (by simpa [gadMod, hgt'] using hD_eps)
  -- Paired dichotomy: for every `(g₁, g₂)` (`1 ≤ g₁.2, g₂.2`), `B₀` fits `g₁` or `C₀` fits `g₂`.
  have hpair : ∀ g₁ g₂ : Bool × ℕ, 1 ≤ g₁.2 → 1 ≤ g₂.2 →
      goodOnGadget S.sys T B₀ g₁ ∨ goodOnGadget S.sys T C₀ g₂ := by
    intro g₁ g₂ hj₁ hj₂
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hng₁, hng₂⟩
    -- Extract fixed counterexample elements `bstar ∈ B₀` and `cstar ∈ C₀`.
    have hex_wit : ∀ (X₀ : Set ℕ) (g : Bool × ℕ), ¬ goodOnGadget S.sys T X₀ g →
        ∃ xstar ∈ X₀, ¬ (if g.1 then
          validNode T g.2 → ∃ b' ∈ X₀, ∃ y ∈ extG2 S.sys T g.2,
            (xstar + y) % extMod S.sys g.2 ∈ extG2 S.sys T g.2 ∧
            (b' + y) % extMod S.sys g.2 = (2 * extUnit S.sys g.2) % extMod S.sys g.2
        else
          ∃ g₁ ∈ selfG2 S.sys T g.2, ∃ g₂ ∈ selfG2 S.sys T g.2,
            (xstar + g₂) % selfMod S.sys g.2 = g₁) := by
      intro X₀ g hng
      unfold goodOnGadget at hng
      by_cases hb : g.1 = true
      · simp only [hb, ↓reduceIte] at hng ⊢
        push Not at hng
        rcases hng with ⟨hv, x, hx, hrest⟩
        refine ⟨x, hx, fun h => ?_⟩
        rcases h hv with ⟨b', hb', y, hy, h1, h2⟩
        exact hrest b' hb' y hy h1 h2
      · have hbf : g.1 = false := Bool.eq_false_iff.mpr (by assumption)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hng ⊢
        push Not at hng
        rcases hng with ⟨x, hx, hrest⟩
        refine ⟨x, hx, fun ⟨u, hu, v, hv, h⟩ => hrest u hu v hv h⟩
    rcases hex_wit B₀ g₁ hng₁ with ⟨bstar, hbsB, hbs_bad⟩
    rcases hex_wit C₀ g₂ hng₂ with ⟨cstar, hcsC, hcs_bad⟩
    let kap := lockErrExp + epsExp (extMod S.sys g₁.2) + epsExp (extMod S.sys g₂.2) + 32
    let ε : ℝ := 1 / (32 * (2 : ℝ) ^ (2 * kap))
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hD_ev := (Metric.tendsto_atTop.mp hD_Zw) (ε / 2) (half_pos hε)
    rcases hD_ev with ⟨nD, hnD⟩
    let m₀ := nD + 256 * (bmin + cmin + bstar + cstar + 4)
    rcases exists_epochPair_ge g₁ g₂ hj₁ hj₂ m₀ with ⟨m, hm_ge, hmpair⟩
    have hkap_eq : S.kappa m = kap := by rw [S.kappa_def, hmpair]
    have hlast_ge : nD ≤ 16 * S.scale m (S.len m - 1) := by
      have : m < S.scale m (S.len m - 1) := by
        rw [S.scale_def]
        exact lt_of_le_of_lt (by have := S.e0_ge_kappa m; omega) Nat.lt_two_pow_self
      omega
    have hD_small : setWeight w D (16 * S.scale m (S.len m - 1)) <
        (ε / 2) * partialWeight w (16 * S.scale m (S.len m - 1)) := by
      have h1 : dist (setWeight w D (16 * S.scale m (S.len m - 1)) /
          partialWeight w (16 * S.scale m (S.len m - 1))) 0 < ε / 2 := hnD _ hlast_ge
      have hsw_nn : 0 ≤ setWeight w D (16 * S.scale m (S.len m - 1)) :=
        Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg hsw_nn (le_of_lt (partialWeight_pos hw _)))] at h1
      exact (div_lt_iff₀ (partialWeight_pos hw _)).mp h1
    obtain ⟨n, hn_lo, hn_hi, hn_dens⟩ := exists_low_density_in_epoch hw
      (Nat.mul_le_mul_left 16 (sch_scale_mono S m (Nat.zero_le _)))
      (S.weight_double m) hε hD_small
    -- Pick largest `t < S.len m` with `16 * S.scale m t ≤ n`.
    let goodT := (Finset.range (S.len m)).filter fun t => 16 * S.scale m t ≤ n
    have hgoodT_ne : goodT.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := S.len_ge_two m; omega), hn_lo⟩⟩
    let t := goodT.max' hgoodT_ne
    have ht_mem := Finset.max'_mem goodT hgoodT_ne
    have ht_lt : t < S.len m := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1
    have ht_lo : 16 * S.scale m t ≤ n := (Finset.mem_filter.mp ht_mem).2
    have hn_upper : n + 1 ≤ 32 * 2 ^ kap * S.scale m t := by
      by_cases htop : t + 1 < S.len m
      · have hnot : t + 1 ∉ goodT := fun h =>
          not_lt_of_ge (Finset.le_max' goodT (t + 1) h) (Nat.lt_succ_self t)
        have hlt : n < 16 * S.scale m (t + 1) := by
          by_contra hge
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htop, by omega⟩)
        rw [← sch_scale_step S m t, hkap_eq] at hlt
        have : 16 * (S.scale m t * 2 ^ kap) ≤ 32 * 2 ^ kap * S.scale m t := by
          calc 16 * (S.scale m t * 2 ^ kap) = 16 * 2 ^ kap * S.scale m t := by ring
            _ ≤ 32 * 2 ^ kap * S.scale m t :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        omega
      · have hteq : t = S.len m - 1 := by omega
        rw [← hteq] at hn_hi
        have h1 : 1 ≤ 2 ^ kap := Nat.one_le_two_pow
        have h2 : 1 ≤ S.scale m t := by rw [S.scale_def]; exact Nat.one_le_two_pow
        have h3 : 16 * S.scale m t + 1 ≤ 32 * S.scale m t := by omega
        have h4 : 32 * S.scale m t ≤ 32 * 2 ^ kap * S.scale m t := by
          calc 32 * S.scale m t = 32 * 1 * S.scale m t := by ring
            _ ≤ 32 * 2 ^ kap * S.scale m t :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 h1)
        omega
    set N := S.scale m t
    have hD_N : (D ∩ Set.Iic (16 * N)).ncard ≤ N / 2 ^ S.kappa m := by
      have hsub : ((D ∩ Set.Iic (16 * N)).ncard : ℝ) ≤ ((D ∩ Set.Iic n).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard
          (Set.inter_subset_inter_right D (Set.Iic_subset_Iic.mpr ht_lo))
          ((Set.finite_Iic n).subset Set.inter_subset_right)
      have hup_r : ((n : ℝ) + 1) ≤ 32 * (2 : ℝ) ^ kap * (N : ℝ) := by exact_mod_cast hn_upper
      have hlt_r : ((D ∩ Set.Iic (16 * N)).ncard : ℝ) < (N : ℝ) / (2 : ℝ) ^ kap := by
        have h1 : ε * ((n : ℝ) + 1) ≤ (N : ℝ) / (2 : ℝ) ^ kap := by
          calc ε * ((n : ℝ) + 1)
              ≤ (1 / (32 * (2 : ℝ) ^ (2 * kap))) * (32 * (2 : ℝ) ^ kap * (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hup_r (le_of_lt hε)
            _ = (N : ℝ) / (2 : ℝ) ^ kap := by
                rw [show 2 * kap = kap + kap by ring, pow_add]; field_simp
        linarith
      rw [lt_div_iff₀ (by positivity)] at hlt_r
      have hnat : (D ∩ Set.Iic (16 * N)).ncard * 2 ^ kap ≤ N :=
        le_of_lt (by exact_mod_cast hlt_r)
      rw [hkap_eq]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr hnat
    -- Run Golomb-ruler isolation on `(A, B, C)` at `N = S.scale m t`!
    rcases Classical.choose_spec (sch_exists_templates S m t).1 with ⟨hZ1s, _, hZ1r⟩
    rcases Classical.choose_spec (sch_exists_templates S m t).2.1 with ⟨hZ2s, _, hZ2r⟩
    rcases Classical.choose_spec (sch_exists_templates S m t).2.2.1 with ⟨hZLs, _, hZLr⟩
    rcases Classical.choose_spec (sch_exists_templates S m t).2.2.2 with ⟨hZRs, _, hZRr⟩
    have hm_lt_N : m₀ < N := by
      have : m < N := by
        dsimp only [N]; rw [S.scale_def]
        exact lt_of_le_of_lt (by have := S.e0_ge_kappa m; omega) Nat.lt_two_pow_self
      omega
    have hdvd : 128 ∣ N := sch_dvd_128 S m t
    have hN_big : 2 ^ (lockErrExp + 8) ≤ N := by
      dsimp only [N]; rw [S.scale_def]
      exact Nat.pow_le_pow_right (by omega)
        (by have := S.e0_ge_kappa m; rw [hkap_eq] at this; dsimp only [kap] at this; omega)
    have hprev_lock : 13 * sch_prevScale S m t ≤ N / 2 ^ lockErrExp := by
      refine (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr ?_
      have h16 : 16 * 2 ^ lockErrExp ≤ 2 ^ S.kappa m := by
        calc 16 * 2 ^ lockErrExp = 2 ^ (lockErrExp + 4) := by rw [pow_add]; ring
          _ ≤ 2 ^ S.kappa m := Nat.pow_le_pow_right (by omega)
              (by rw [hkap_eq]; dsimp only [kap]; omega)
      calc 13 * sch_prevScale S m t * 2 ^ lockErrExp
          ≤ sch_prevScale S m t * (16 * 2 ^ lockErrExp) := by
            have : 13 * 2 ^ lockErrExp ≤ 16 * 2 ^ lockErrExp :=
              Nat.mul_le_mul_right _ (by omega)
            calc 13 * sch_prevScale S m t * 2 ^ lockErrExp
                = sch_prevScale S m t * (13 * 2 ^ lockErrExp) := by ring
              _ ≤ _ := Nat.mul_le_mul_left _ this
        _ ≤ sch_prevScale S m t * 2 ^ S.kappa m := Nat.mul_le_mul_left _ h16
        _ ≤ N := sch_prevScale_gap S m t
    have hD_lock : (D ∩ Set.Iic (16 * N)).ncard ≤ N / 2 ^ lockErrExp :=
      hD_N.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by omega)
        (by rw [hkap_eq]; dsimp only [kap]; omega)) (Nat.two_pow_pos _))
    have hA_l1 : ∀ u ∈ evenSlot N (N / 128) 1 0, u ∈ A ↔ u ∈ zLock1 S m t := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huI, _, hue⟩
      rcases Finset.mem_Ico.mp huI with ⟨h1, h2⟩
      rw [hA_only m t ht_lt u h1 (by omega)]
      refine ⟨fun hb => ?_, fun hz => by simp [blockTarget, hz]⟩
      simp only [blockTarget, Finset.mem_union] at hb
      rcases hb with (((hz | ho) | (hz2 | ho2)) | hL) | hR
      · exact hz
      · have := (Finset.mem_filter.mp ho).2.2; omega
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ2s hz2)).1).1; omega
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ho2).1).1; omega
      · have := ((mem_gadWindowSet_active S.sys T (epochPair_bounds m).1 hZLs).1 u hL).1; omega
      · have := ((mem_gadWindowSet_active S.sys T (epochPair_bounds m).2.2.1 hZRs).1 u hR).1; omega
    have hA_l2 : ∀ u ∈ evenSlot (3 * N) (N / 16) 1 0, u ∈ A ↔ u ∈ zLock2 S m t := fun u hu => by
      rcases Finset.mem_filter.mp hu with ⟨huI, _, hue⟩
      rcases Finset.mem_Ico.mp huI with ⟨h1, h2⟩
      rw [hA_only m t ht_lt u (by omega) (by omega)]
      refine ⟨fun hb => ?_, fun hz => by simp [blockTarget, hz]⟩
      simp only [blockTarget, Finset.mem_union] at hb
      rcases hb with (((hz1 | ho1) | (hz | ho)) | hL) | hR
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ1s hz1)).1).2; omega
      · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ho1).1).2; omega
      · exact hz
      · have := (Finset.mem_filter.mp ho).2.2; omega
      · have := ((mem_gadWindowSet_active S.sys T (epochPair_bounds m).1 hZLs).1 u hL).1; omega
      · have := ((mem_gadWindowSet_active S.sys T (epochPair_bounds m).2.2.1 hZRs).1 u hR).1; omega
    have hiso := golomb_isolate_either hdvd hN_big hprev_lock
      (hA_low m t ht_lt)
      (fun u h1 h2 huA => mem_blockTarget_windows S T m t ((hA_only m t ht_lt u h1 h2).mp huA))
      hZ1s hA_l1 hZ1r hZ2s hA_l2 hZ2r
      hbmin hcmin (by omega) (by omega) hD_lock
    have hg1eq : (epochPair m).1 = g₁ := by rw [hmpair]
    have hg2eq : (epochPair m).2 = g₂ := by rw [hmpair]
    rcases hiso with ⟨hBgap, hBsm⟩ | ⟨hCgap, hCsm⟩
    · refine hbs_bad (hwin_good m t (7 * N) ht_lt g₁ (zLeft S m t) B B₀ Cshift bmin bstar
        (Or.inl rfl) hj₁ (by rw [hkap_eq]; dsimp only [kap]; omega)
        (hg1eq ▸ hZLs) (hg1eq ▸ hZLr)
        (fun u h1 h2 => by
          rw [← hg1eq]
          refine ⟨fun hb => ?_, fun hL => Finset.mem_union_left _ (Finset.mem_union_right _ hL)⟩
          simp only [blockTarget, Finset.mem_union] at hb
          rcases hb with (((hz1 | ho1) | (hz2 | ho2)) | hL) | hR
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ1s hz1)).1).2; omega
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ho1).1).2; omega
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ2s hz2)).1).2; omega
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ho2).1).2; omega
          · exact hL
          · have := ((mem_gadWindowSet_active S.sys T (epochPair_bounds m).2.2.1 hZRs).1 u hR).1
            omega)
        rfl h0B₀ hsum_B₀ (by omega) (by omega) hbsB hBgap hBsm hD_N)
    · refine hcs_bad (hwin_good m t (12 * N) ht_lt g₂ (zRight S m t) C C₀ Bshift cmin cstar
        (Or.inr rfl) hj₂ (by rw [hkap_eq]; dsimp only [kap]; omega)
        (hg2eq ▸ hZRs) (hg2eq ▸ hZRr)
        (fun u h1 h2 => by
          rw [← hg2eq]
          refine ⟨fun hb => ?_, fun hR => Finset.mem_union_right _ hR⟩
          simp only [blockTarget, Finset.mem_union] at hb
          rcases hb with (((hz1 | ho1) | (hz2 | ho2)) | hL) | hR
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ1s hz1)).1).2; omega
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ho1).1).2; omega
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hZ2s hz2)).1).2; omega
          · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp ho2).1).2; omega
          · have := ((mem_gadWindowSet_active S.sys T (epochPair_bounds m).1 hZLs).1 u hL).2
            omega
          · exact hR)
        rfl h0C₀ hsum_C₀ (by omega) (by omega) hcsC hCgap hCsm hD_N)
  -- De-ping-pong: either `B₀` is good on every gadget or `C₀` is good on every gadget!
  by_cases hallB : ∀ g : Bool × ℕ, 1 ≤ g.2 → goodOnGadget S.sys T B₀ g
  · exact algebraic_soundness S.sys hcardB₀
      (fun j hj => hallB (false, j) hj)
      (fun j hj => hallB (true, j) hj)
  · push Not at hallB
    rcases hallB with ⟨g₁, hj₁, hng₁⟩
    have hallC : ∀ g₂ : Bool × ℕ, 1 ≤ g₂.2 → goodOnGadget S.sys T C₀ g₂ :=
      fun g₂ hj₂ => (hpair g₁ g₂ hj₁ hj₂).resolve_left hng₁
    exact algebraic_soundness S.sys hcardC₀
      (fun j hj => hallC (false, j) hj)
      (fun j hj => hallC (true, j) hj)

/-! ### Main theorems: true coanalyticity (`Π^1_1`-completeness) and solution of Question 2.9 -/

/-- Continuous Wadge reduction from the canonical coanalytic-complete set `WellFoundedTrees`
of well-founded trees on `ℕ` to `Σ(Z_w)` in `{0, 1}^ℕ`, for every admissible weight sequence
`w : ℕ → ℝ` (strictly positive, nonincreasing, with `∑_n w_n = ∞`). -/
theorem weightedIrreducibles_wadge_wellFoundedTrees {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    ∃ Φ : NatTreeSpace → (ℕ → Bool),
      Continuous Φ ∧
        Φ ⁻¹' CantorFamily (SumsetIrreducibles (WeightedDensityZero w)) = WellFoundedTrees := by
  obtain ⟨S⟩ := exists_epochSchedule hw
  refine ⟨phiMap S, phiMap_continuous S, ?_⟩
  ext T
  change {n : ℕ | phiMap S T n = true} ∈ SumsetIrreducibles (WeightedDensityZero w) ↔
    ¬ HasInfiniteBranch {u : List ℕ | T.1 u = true}
  rw [phiMap_set S T]
  exact ⟨fun hirr hbr => targetSet_not_irreducible_of_branch hw S hbr hirr,
    fun hnb => by
      by_contra hnot
      exact hnb (targetSet_branch_of_not_irreducible hw S hnot)⟩

/-- For every admissible weight sequence `w : ℕ → ℝ`, the family `Σ(Z_w)` of `Z_w`-irreducible
subsets of `ℕ` is `Π^1_1`-complete (coanalytic-complete) in Cantor space `{0, 1}^ℕ`. -/
theorem weightedIrreducibles_coanalyticComplete {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    IsCoanalyticComplete (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) :=
  (coanalyticComplete_of_wadge_wellFoundedTrees
    (weightedIrreducibles_isCoanalytic hw)
    (weightedIrreducibles_wadge_wellFoundedTrees hw)).1

/-- For every admissible weight sequence `w : ℕ → ℝ`, `Σ(Z_w)` is not analytic (`Σ^1_1`). -/
theorem weightedIrreducibles_not_analytic {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    ¬ IsAnalyticSet (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) :=
  (coanalyticComplete_of_wadge_wellFoundedTrees
    (weightedIrreducibles_isCoanalytic hw)
    (weightedIrreducibles_wadge_wellFoundedTrees hw)).2.1

/-- For every admissible weight sequence `w : ℕ → ℝ`, `Σ(Z_w)` is not a Borel subset of
Cantor space `{0, 1}^ℕ`. -/
theorem weightedIrreducibles_not_borel {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
        (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) :=
  (coanalyticComplete_of_wadge_wellFoundedTrees
    (weightedIrreducibles_isCoanalytic hw)
    (weightedIrreducibles_wadge_wellFoundedTrees hw)).2.2

/-- The family `Σ(Z)` of asymptotic-density-zero sumset-irreducible subsets of `ℕ` is
`Π^1_1`-complete (coanalytic-complete) in `{0, 1}^ℕ`, upgrading Bienvenu and Leonetti's
`G_{δσ}`-hardness (Theorem 2.10 of arXiv:2611.21418) to exact projective complexity. -/
theorem asymptoticIrreducibles_coanalyticComplete :
    IsCoanalyticComplete (CantorFamily (SumsetIrreducibles AsymptoticDensityZero)) := by
  rw [← weightedDensityZero_one_eq]
  exact weightedIrreducibles_coanalyticComplete isWeightSequence_one

/-- The family `Σ(Z)` is not analytic (`Σ^1_1`), hence strictly coanalytic (`Π^1_1 \ Σ^1_1`). -/
theorem asymptoticIrreducibles_not_analytic :
    ¬ IsAnalyticSet (CantorFamily (SumsetIrreducibles AsymptoticDensityZero)) := by
  rw [← weightedDensityZero_one_eq]
  exact weightedIrreducibles_not_analytic isWeightSequence_one

/-- Negative resolution of Question 2.9 of Bienvenu and Leonetti (arXiv:2611.21418):
the family `Σ(Z)` of `Z`-irreducible subsets of `ℕ` is not a Borel subset of `{0, 1}^ℕ`. -/
theorem arxiv_2611_21418 :
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
        {x : ℕ → Bool | {n : ℕ | x n = true} ∈ SumsetIrreducibles AsymptoticDensityZero} := by
  rw [← weightedDensityZero_one_eq]
  exact weightedIrreducibles_not_borel isWeightSequence_one

/-- The family `Σ(I_log)` of logarithmic-density-zero sumset-irreducible subsets of `ℕ` is
`Π^1_1`-complete (coanalytic-complete) in `{0, 1}^ℕ` (cf. Remark 3.6 of arXiv:2611.21418). -/
theorem logarithmicIrreducibles_coanalyticComplete :
    IsCoanalyticComplete (CantorFamily (SumsetIrreducibles LogarithmicDensityZero)) :=
  weightedIrreducibles_coanalyticComplete isWeightSequence_harmonic

/-- The family `Σ(I_log)` is not analytic (`Σ^1_1`) in `{0, 1}^ℕ`. -/
theorem logarithmicIrreducibles_not_analytic :
    ¬ IsAnalyticSet (CantorFamily (SumsetIrreducibles LogarithmicDensityZero)) :=
  weightedIrreducibles_not_analytic isWeightSequence_harmonic

/-- The family `Σ(I_log)` is not a Borel subset of `{0, 1}^ℕ`. -/
theorem logarithmicIrreducibles_not_borel :
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
        (CantorFamily (SumsetIrreducibles LogarithmicDensityZero)) :=
  weightedIrreducibles_not_borel isWeightSequence_harmonic

/-! ## Section 7: Sharp two-sided Borel sandwich `∅ ⊂ Σ_unif(Z) ⊂ Σ(Z) ⊂ Σ_fin(Z) ⊂ P(ℕ)` -/

private lemma finite_mem_weightedDensityZero {w : ℕ → ℝ} (hw : IsWeightSequence w)
    {F : Set ℕ} (hF : F.Finite) : F ∈ WeightedDensityZero w := by
  classical
  let s : Finset ℕ := hF.toFinset
  let C : ℝ := ∑ k ∈ s, w k
  have hle : ∀ n : ℕ, setWeight w F n ≤ C := fun n => by
    calc setWeight w F n
        = ∑ k ∈ (Finset.range (n + 1)).filter (· ∈ F), w k := by
          rw [setWeight, Finset.sum_filter]
          exact Finset.sum_congr rfl fun k _ => by simp [Set.indicator]
      _ ≤ ∑ k ∈ s, w k := Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk => hF.mem_toFinset.mpr (Finset.mem_filter.mp hk).2)
          (fun k _ _ => le_of_lt (hw.1 k))
  have hlim : Tendsto (fun n => C / partialWeight w n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (partialWeight_tendsto_atTop hw)
  exact squeeze_zero
    (fun n => div_nonneg
      (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k)
      (le_of_lt (partialWeight_pos hw n)))
    (fun n => div_le_div_of_nonneg_right (hle n) (le_of_lt (partialWeight_pos hw n)))
    hlim

/-- Inner factor characterization: for finite `B` (`|B| ≥ 2`) and admissible `w` with bounded
step ratio `c₀ * w_n ≤ w_{n + 1}`, `A` agrees modulo `Z_w` with `B + C` for some `|C| ≥ 2`
if and only if `A \ (B + {c : B + c ⊆ A}) ∈ Z_w`. -/
private lemma finite_factor_iff_erosion {w : ℕ → ℝ} (hw : IsWeightSequence w)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hstep : ∀ n : ℕ, c₀ * w n ≤ w (n + 1))
    (A : Set ℕ) (B : Finset ℕ) (hB : 2 ≤ B.card) :
    (∃ C : Set ℕ, HasAtLeastTwo C ∧ symmDiff A (Sumset (B : Set ℕ) C) ∈ WeightedDensityZero w) ↔
      A \ Sumset (B : Set ℕ) {c : ℕ | ∀ b ∈ B, b + c ∈ A} ∈ WeightedDensityZero w := by
  classical
  let CA : Set ℕ := {c : ℕ | ∀ b ∈ B, b + c ∈ A}
  have hsub_A : Sumset (B : Set ℕ) CA ⊆ A := by
    rintro _ ⟨b, hb, c, hc, rfl⟩; exact hc b hb
  constructor
  · rintro ⟨C, _, hD⟩
    set D := symmDiff A (Sumset (B : Set ℕ) C)
    let M : ℕ := B.sup id
    have hB_le : ∀ b ∈ B, b ≤ M := fun b hb => Finset.le_sup (f := id) hb
    have hshift : ∀ t d : ℕ, d ≤ M → w t ≤ (1 / c₀) ^ d * w (t + d) := by
      intro t d _
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 : w (t + d) ≤ (1 / c₀) * w (t + d + 1) := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hc₀, mul_comm]; exact hstep (t + d)
        calc w t ≤ (1 / c₀) ^ d * w (t + d) := ih (by omega)
          _ ≤ (1 / c₀) ^ d * ((1 / c₀) * w (t + d + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 / c₀) ^ (d + 1) * w (t + (d + 1)) := by rw [pow_succ, Nat.add_assoc]; ring
    have hc₀_le1 : c₀ ≤ 1 := by
      have h1 := hstep 0; have h2 := hw.2.1 (Nat.zero_le 1); have h3 := hw.1 0; nlinarith
    have hinv_ge1 : (1 : ℝ) ≤ 1 / c₀ := (one_le_div hc₀).mpr hc₀_le1
    let K : ℝ := ((B.card : ℝ) ^ 2) * (1 / c₀) ^ M
    have hsw : ∀ n : ℕ, setWeight w (A \ Sumset (B : Set ℕ) CA) n ≤
        setWeight w D n + K * setWeight w D (n + M) := by
      intro n
      let E := (Finset.range (n + 1)).filter (· ∈ A \ Sumset (B : Set ℕ) CA)
      let E1 := E.filter (· ∈ D)
      let E2 := E.filter (· ∉ D)
      let DF := (Finset.range (n + M + 1)).filter (· ∈ D)
      have hsw_f : ∀ S : Set ℕ, ∀ m : ℕ, [DecidablePred (· ∈ S)] →
          setWeight w S m = ∑ x ∈ (Finset.range (m + 1)).filter (· ∈ S), w x := fun S m _ => by
        rw [setWeight, Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ => by by_cases h : k ∈ S <;> simp [Set.indicator, h]
      have heqE : setWeight w (A \ Sumset (B : Set ℕ) CA) n = ∑ x ∈ E1, w x + ∑ x ∈ E2, w x := by
        rw [hsw_f, ← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        have hun : E1 ∪ E2 = E := by
          ext x; simp only [E1, E2, Finset.mem_union, Finset.mem_filter]; tauto
        rw [hun]
      have hE1 : ∑ x ∈ E1, w x ≤ setWeight w D n := by
        rw [hsw_f]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by
            rcases Finset.mem_filter.mp hx with ⟨hE, hDx⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE).1, hDx⟩)
          (fun k _ _ => le_of_lt (hw.1 k))
      -- Every `x ∈ E2` has `x = b₁ + c` with `b₂ + c ∈ DF` for some `b₁, b₂ ∈ B`.
      have hE2_map : ∀ x ∈ E2, ∃ d ∈ DF, w x ≤ (1 / c₀) ^ M * w d ∧
          ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁ := by
        intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxE, hnotD⟩
        rcases Finset.mem_filter.mp hxE with ⟨hxr, hxA, hnotBCA⟩
        have hxBC : x ∈ Sumset (B : Set ℕ) C := by
          by_contra h; exact hnotD (Or.inl ⟨hxA, h⟩)
        rcases hxBC with ⟨b₁, hb₁, c, hc, rfl⟩
        have hcnot : c ∉ CA := fun h => hnotBCA ⟨b₁, hb₁, c, h, rfl⟩
        change ¬ ∀ b ∈ B, b + c ∈ A at hcnot
        push Not at hcnot
        rcases hcnot with ⟨b₂, hb₂, hnotA⟩
        have hb₂M : b₂ ≤ M := hB_le b₂ hb₂
        have hdDF : b₂ + c ∈ DF := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hxr; omega),
            Or.inr ⟨⟨b₂, hb₂, c, hc, rfl⟩, hnotA⟩⟩
        have hwx : w (b₁ + c) ≤ (1 / c₀) ^ M * w (b₂ + c) := calc
          w (b₁ + c) ≤ w c := hw.2.1 (by omega)
          _ ≤ (1 / c₀) ^ b₂ * w (c + b₂) := hshift c b₂ hb₂M
          _ ≤ (1 / c₀) ^ M * w (b₂ + c) := by
              rw [Nat.add_comm c b₂]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hinv_ge1 hb₂M)
                (le_of_lt (hw.1 _))
        exact ⟨b₂ + c, hdDF, hwx, b₁, hb₁, b₂, hb₂, by omega⟩
      have hE2 : ∑ x ∈ E2, w x ≤ K * setWeight w D (n + M) := by
        have h1 : ∑ x ∈ E2, w x ≤
            ∑ x ∈ E2, ∑ d ∈ DF.filter (fun d => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁),
              (1 / c₀) ^ M * w d := Finset.sum_le_sum fun x hx => by
          rcases hE2_map x hx with ⟨d, hd, hwx, hwit⟩
          exact hwx.trans (Finset.single_le_sum (f := fun d => (1 / c₀) ^ M * w d)
            (fun y _ => mul_nonneg (by positivity) (le_of_lt (hw.1 y)))
            (Finset.mem_filter.mpr ⟨hd, hwit⟩))
        have h2 : ∑ x ∈ E2, ∑ d ∈ DF.filter (fun d => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁),
              (1 / c₀) ^ M * w d =
            ∑ d ∈ DF, ((E2.filter fun x => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁).card : ℝ) *
              ((1 / c₀) ^ M * w d) := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfiber : ∀ d : ℕ,
            (E2.filter fun x => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁).card ≤ B.card ^ 2 := by
          intro d
          have hsub : (E2.filter fun x => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁) ⊆
              (B ×ˢ B).image (fun p => d + p.1 - p.2) := fun x hx => by
            rcases (Finset.mem_filter.mp hx).2 with ⟨b₁, hb₁, b₂, hb₂, heq⟩
            exact Finset.mem_image.mpr ⟨(b₁, b₂), Finset.mem_product.mpr ⟨hb₁, hb₂⟩, by omega⟩
          exact (Finset.card_le_card hsub).trans
            (Finset.card_image_le.trans (by rw [Finset.card_product, sq]))
        have h3 : ∑ d ∈ DF, ((E2.filter fun x => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁).card : ℝ) *
              ((1 / c₀) ^ M * w d) ≤ K * ∑ d ∈ DF, w d := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun d _ => ?_
          have hf : ((E2.filter fun x => ∃ b₁ ∈ B, ∃ b₂ ∈ B, x + b₂ = d + b₁).card : ℝ) ≤
              (B.card : ℝ) ^ 2 := by exact_mod_cast hfiber d
          calc _ ≤ (B.card : ℝ) ^ 2 * ((1 / c₀) ^ M * w d) :=
                mul_le_mul_of_nonneg_right hf (by have := hw.1 d; positivity)
            _ = K * w d := by dsimp only [K]; ring
        have hDF : setWeight w D (n + M) = ∑ d ∈ DF, w d := hsw_f D (n + M)
        rw [← hDF] at h3
        exact h1.trans (h2.le.trans h3)
      linarith
    -- Conclude `(setWeight w (A \ (B + CA)) n) / partialWeight w n → 0`.
    have hshift_lim : Tendsto (fun n => setWeight w D (n + M) / partialWeight w n)
        atTop (nhds 0) := by
      have hDM : Tendsto (fun n => setWeight w D (n + M) / partialWeight w (n + M))
          atTop (nhds 0) := hD.comp (tendsto_add_atTop_nat M)
      have hrat : ∀ n : ℕ, partialWeight w (n + M) ≤ ((M + 1 : ℕ) : ℝ) * partialWeight w n := by
        intro n
        have hsplit : partialWeight w (n + M) =
            partialWeight w n + ∑ k ∈ Finset.Ico (n + 1) (n + M + 1), w k := by
          unfold partialWeight
          have hun : Finset.range (n + M + 1) =
              Finset.range (n + 1) ∪ Finset.Ico (n + 1) (n + M + 1) := by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          rw [hun, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 => by
            have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega)]
        have htail : ∑ k ∈ Finset.Ico (n + 1) (n + M + 1), w k ≤ (M : ℝ) * w 0 :=
          (Finset.sum_le_sum fun k _ => hw.2.1 (Nat.zero_le k)).trans (by simp [Nat.card_Ico])
        have hw0 : w 0 ≤ partialWeight w n :=
          Finset.single_le_sum (fun k _ => le_of_lt (hw.1 k))
            (Finset.mem_range.mpr (Nat.succ_pos n))
        push_cast; nlinarith
      have hup : Tendsto (fun n => ((M + 1 : ℕ) : ℝ) *
          (setWeight w D (n + M) / partialWeight w (n + M))) atTop (nhds 0) := by
        simpa using hDM.const_mul ((M + 1 : ℕ) : ℝ)
      refine squeeze_zero (fun n => div_nonneg
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k)
        (le_of_lt (partialWeight_pos hw n))) (fun n => ?_) hup
      have hp1 := partialWeight_pos hw n
      have hp2 := partialWeight_pos hw (n + M)
      have hs_nn : 0 ≤ setWeight w D (n + M) :=
        Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k
      rw [div_le_iff₀ hp1]
      calc setWeight w D (n + M)
          = (setWeight w D (n + M) / partialWeight w (n + M)) * partialWeight w (n + M) := by
            field_simp
        _ ≤ (setWeight w D (n + M) / partialWeight w (n + M)) *
              (((M + 1 : ℕ) : ℝ) * partialWeight w n) :=
            mul_le_mul_of_nonneg_left (hrat n) (div_nonneg hs_nn (le_of_lt hp2))
        _ = ((M + 1 : ℕ) : ℝ) * (setWeight w D (n + M) / partialWeight w (n + M)) *
              partialWeight w n := by ring
    have hcomb : Tendsto
        (fun n => setWeight w D n / partialWeight w n +
          K * (setWeight w D (n + M) / partialWeight w n)) atTop (nhds 0) := by
      have hD' : Tendsto (fun n => setWeight w D n / partialWeight w n) atTop (nhds 0) := hD
      simpa using hD'.add (hshift_lim.const_mul K)
    refine squeeze_zero (fun n => div_nonneg
      (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k)
      (le_of_lt (partialWeight_pos hw n))) (fun n => ?_) hcomb
    calc setWeight w (A \ Sumset (B : Set ℕ) CA) n / partialWeight w n
        ≤ (setWeight w D n + K * setWeight w D (n + M)) / partialWeight w n :=
          div_le_div_of_nonneg_right (hsw n) (le_of_lt (partialWeight_pos hw n))
      _ = _ := by rw [add_div, mul_div_assoc]
  · intro hdiff
    by_cases h2 : HasAtLeastTwo CA
    · refine ⟨CA, h2, ?_⟩
      have heq : symmDiff A (Sumset (B : Set ℕ) CA) = A \ Sumset (B : Set ℕ) CA := by
        ext x; simp only [Set.mem_symmDiff, Set.mem_sdiff]
        exact ⟨fun h => h.elim id fun ⟨h1, h2⟩ => absurd (hsub_A h1) h2, Or.inl⟩
      rwa [heq]
    · have hCA_fin : CA.Finite := by
        by_cases hne : CA.Nonempty
        · rcases hne with ⟨c, hc⟩
          refine (Set.finite_singleton c).subset fun c' hc' => ?_
          by_contra hne'; exact h2 ⟨c, hc, c', hc', Ne.symm hne'⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
      have hsum_fin : (Sumset (B : Set ℕ) CA).Finite :=
        ((B.finite_toSet.prod hCA_fin).image fun p : ℕ × ℕ => p.1 + p.2).subset
          fun _ ⟨b, hb, c, hc, hbc⟩ => ⟨(b, c), ⟨hb, hc⟩, hbc⟩
      have hA_Zw : A ∈ WeightedDensityZero w :=
        weightedDensityZero_mono hw (fun x hx => by
          by_cases h : x ∈ Sumset (B : Set ℕ) CA
          · exact Or.inr h
          · exact Or.inl ⟨hx, h⟩)
          (weightedDensityZero_union hw hdiff (finite_mem_weightedDensityZero hw hsum_fin))
      let C0 : Finset ℕ := {0, 1}
      have hBC0_fin : (Sumset (B : Set ℕ) (C0 : Set ℕ)).Finite :=
        (finSumset B C0).finite_toSet.subset fun _ ⟨b, hb, c, hc, hbc⟩ =>
          Finset.mem_coe.mpr (mem_finSumset.mpr ⟨b, hb, c, hc, hbc⟩)
      have _ := hB
      exact ⟨(C0 : Set ℕ), ⟨0, by simp [C0], 1, by simp [C0], by omega⟩,
        weightedDensityZero_mono hw
          (fun x hx => hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
          (weightedDensityZero_union hw hA_Zw (finite_mem_weightedDensityZero hw hBC0_fin))⟩

/-- Exact `Π^0_4` (`G_{δσδ}`) representation of the finite-factor irreducibles `Σ_fin(Z_w)` for
every admissible weight sequence `w` with bounded step ratio `∃ c > 0, ∀ n, c * w n ≤ w (n + 1)`:
`CantorFamily (FiniteFactorIrreducibles (WeightedDensityZero w))` is a countable intersection of
countable unions of `G_δ` sets in `{0, 1}^ℕ`. -/
theorem weightedFiniteFactorIrreducibles_isPi04 {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (hstep : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * w n ≤ w (n + 1)) :
    ∃ U : ℕ → ℕ → ℕ → Set (ℕ → Bool),
      (∀ i r N, IsOpen (U i r N)) ∧
      CantorFamily (FiniteFactorIrreducibles (WeightedDensityZero w)) =
        ⋂ i : ℕ, ⋃ r : ℕ, ⋂ N : ℕ, U i r N := by
  classical
  rcases hstep with ⟨c₀, hc₀, hsc⟩
  let goodB : Type := {B : Finset ℕ // 2 ≤ B.card}
  have hne_goodB : Nonempty goodB := ⟨⟨{0, 1}, by simp⟩⟩
  have hcnt : Countable goodB := inferInstance
  obtain ⟨enumB, hsurjB⟩ := exists_surjective_nat goodB
  let inDiff (B : Finset ℕ) (x : ℕ → Bool) (k : ℕ) : Bool :=
    x k && !(decide (∃ b ∈ B, b ≤ k ∧ ∀ b' ∈ B, x (b' + (k - b)) = true))
  let ratio (B : Finset ℕ) (n : ℕ) (x : ℕ → Bool) : ℝ :=
    (∑ k ∈ Finset.range (n + 1), if inDiff B x k = true then w k else 0) / partialWeight w n
  have hrat_cont : ∀ B n, Continuous (ratio B n) := fun B n => by
    refine (continuous_finsetSum _ fun k _ => ?_).div_const _
    have hloc : Continuous (inDiff B · k) := by
      rw [continuous_discrete_rng]; intro v; rw [isOpen_iff_mem_nhds]; intro x₀ hx₀
      let M := k + B.sup id
      let V : Set (ℕ → Bool) := ⋂ j ∈ Finset.range (M + 1), {x | x j = x₀ j}
      have hVo : IsOpen V := isOpen_biInter_finset fun j _ =>
        (isOpen_discrete ({x₀ j} : Set Bool)).preimage
          (f := fun x : ℕ → Bool => x j) (continuous_apply j)
      refine Filter.mem_of_superset (hVo.mem_nhds (Set.mem_iInter₂.mpr fun _ _ => rfl))
        fun x hx => ?_
      have heq : ∀ j ≤ M, x j = x₀ j := fun j hj =>
        (Set.mem_iInter₂.mp hx) j (Finset.mem_range.mpr (by omega))
      have hd : inDiff B x k = inDiff B x₀ k := by
        dsimp only [inDiff]
        rw [heq k (by omega)]
        congr 2
        refine decide_eq_decide.mpr (exists_congr fun b => and_congr_right fun _ =>
          and_congr_right fun hbk => forall_congr' fun b' => imp_congr_right fun hb' => ?_)
        have hb'le : b' ≤ B.sup id := Finset.le_sup (f := id) hb'
        rw [heq (b' + (k - b)) (by omega)]
      change inDiff B x k = v; rw [hd]; exact hx₀
    let toR : Bool → ℝ := fun b => if b = true then w k else 0
    exact (continuous_of_discreteTopology (f := toR)).comp hloc
  let U (i r N : ℕ) : Set (ℕ → Bool) :=
    ⋃ n ≥ N, {x : ℕ → Bool | 1 / ((r : ℝ) + 1) < ratio (enumB i).1 n x}
  refine ⟨U, fun i r N => isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (hrat_cont (enumB i).1 n), ?_⟩
  ext x
  let Ax : Set ℕ := {n : ℕ | x n = true}
  have hrat_eq : ∀ (B : Finset ℕ) (n : ℕ),
      ratio B n x = setWeight w (Ax \ Sumset (B : Set ℕ) {c | ∀ b ∈ B, b + c ∈ Ax}) n /
        partialWeight w n := fun B n => by
    dsimp only [ratio, setWeight]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hiff : inDiff B x k = true ↔
        k ∈ Ax \ Sumset (B : Set ℕ) {c | ∀ b ∈ B, b + c ∈ Ax} := by
      simp only [inDiff, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Set.mem_sdiff, Ax]
      refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
      · rintro ⟨b, hb, hbk, hall⟩
        exact ⟨b, hb, k - b, hall, by omega⟩
      · rintro ⟨b, hb, c, hall, rfl⟩
        exact ⟨b, hb, by omega, by simpa using hall⟩
    by_cases h : inDiff B x k = true
    · rw [if_pos h, Set.indicator_of_mem (hiff.mp h)]
    · rw [if_neg h, Set.indicator_of_notMem (fun hm => h (hiff.mpr hm))]
  have hnot_zw : ∀ S : Set ℕ, S ∉ WeightedDensityZero w ↔
      ∃ r : ℕ, ∀ N : ℕ, ∃ n ≥ N, 1 / ((r : ℝ) + 1) < setWeight w S n / partialWeight w n := by
    intro S
    have hnn : ∀ n, 0 ≤ setWeight w S n / partialWeight w n := fun n =>
      div_nonneg
        (Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun j _ => le_of_lt (hw.1 j)) k)
        (le_of_lt (partialWeight_pos hw n))
    change ¬ Tendsto (fun n => setWeight w S n / partialWeight w n) atTop (nhds 0) ↔ _
    rw [Metric.tendsto_atTop]
    push Not
    constructor
    · rintro ⟨ε, hε, hfreq⟩
      obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε)
      have hlt : 1 / ((r : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have : 1 < (r : ℝ) * ε := (div_lt_iff₀ hε).mp hr
        linarith
      refine ⟨r, fun N => ?_⟩
      rcases hfreq N with ⟨n, hn, hge⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)] at hge
      exact ⟨n, hn, lt_of_lt_of_le hlt hge⟩
    · rintro ⟨r, hfreq⟩
      refine ⟨1 / ((r : ℝ) + 1), by positivity, fun N => ?_⟩
      rcases hfreq N with ⟨n, hn, hgt⟩
      exact ⟨n, hn, by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]; exact le_of_lt hgt⟩
  simp only [Set.mem_iInter, Set.mem_iUnion, U]
  constructor
  · intro hx i
    let B := (enumB i).1
    have hnot : Ax \ Sumset (B : Set ℕ) {c | ∀ b ∈ B, b + c ∈ Ax} ∉ WeightedDensityZero w := by
      intro hzw
      rcases (finite_factor_iff_erosion hw hc₀ hsc Ax B (enumB i).2).mpr hzw with ⟨C, hC, hD⟩
      have h2B : HasAtLeastTwo (B : Set ℕ) := by
        have h1lt : 1 < B.card := lt_of_lt_of_le (by omega : 1 < 2) (enumB i).2
        rcases Finset.one_lt_card.mp h1lt with ⟨a, ha, b, hb, hne⟩
        exact ⟨a, ha, b, hb, hne⟩
      exact hx (B : Set ℕ) C h2B hC (Or.inl B.finite_toSet) hD
    rcases (hnot_zw _).mp hnot with ⟨r, hr⟩
    exact ⟨r, fun N => let ⟨n, hn, hgt⟩ := hr N; ⟨n, hn, by
      change 1 / ((r : ℝ) + 1) < ratio B n x; rwa [hrat_eq]⟩⟩
  · intro hall B C h2B h2C hfin hD
    have hred : ∃ B₀ : Finset ℕ, 2 ≤ B₀.card ∧ ∃ C₀ : Set ℕ, HasAtLeastTwo C₀ ∧
        symmDiff Ax (Sumset (B₀ : Set ℕ) C₀) ∈ WeightedDensityZero w := by
      have hmk : ∀ (P Q : Set ℕ), HasAtLeastTwo P → HasAtLeastTwo Q → P.Finite →
          symmDiff Ax (Sumset P Q) ∈ WeightedDensityZero w →
          ∃ B₀ : Finset ℕ, 2 ≤ B₀.card ∧ ∃ C₀ : Set ℕ, HasAtLeastTwo C₀ ∧
            symmDiff Ax (Sumset (B₀ : Set ℕ) C₀) ∈ WeightedDensityZero w := by
        intro P Q hP hQ hPf hDPQ
        rcases hP with ⟨a, ha, b, hb, hne⟩
        have h2 : 2 ≤ hPf.toFinset.card := Finset.one_lt_card.mpr
          ⟨a, hPf.mem_toFinset.mpr ha, b, hPf.mem_toFinset.mpr hb, hne⟩
        exact ⟨hPf.toFinset, h2, Q, hQ, by simpa using hDPQ⟩
      rcases hfin with hBf | hCf
      · exact hmk B C h2B h2C hBf hD
      · have hcomm : Sumset B C = Sumset C B := by
          ext k; constructor <;>
            (rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Nat.add_comm v u⟩)
        exact hmk C B h2C h2B hCf (hcomm ▸ hD)
    rcases hred with ⟨B₀, hB₀, C₀, hC₀, hD₀⟩
    rcases hsurjB ⟨B₀, hB₀⟩ with ⟨i, hi⟩
    have hBi : (enumB i).1 = B₀ := congrArg Subtype.val hi
    have hzw := (finite_factor_iff_erosion hw hc₀ hsc Ax B₀ hB₀).mp ⟨C₀, hC₀, hD₀⟩
    refine (hnot_zw _).mpr ?_ hzw
    rcases hall i with ⟨r, hr⟩
    refine ⟨r, fun N => ?_⟩
    rcases hr N with ⟨n, hn, hgt⟩
    change 1 / ((r : ℝ) + 1) < ratio (enumB i).1 n x at hgt
    rw [hrat_eq, hBi] at hgt
    exact ⟨n, hn, hgt⟩

/-- For every admissible weight sequence `w` with bounded step ratio `c * w n ≤ w (n + 1)`, the
finite-factor family `Σ_fin(Z_w)` is Borel (`Π^0_4`) in `{0, 1}^ℕ`. -/
theorem weightedFiniteFactorIrreducibles_borel {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (hstep : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * w n ≤ w (n + 1)) :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
      (CantorFamily (FiniteFactorIrreducibles (WeightedDensityZero w))) := by
  let _ : MeasurableSpace (ℕ → Bool) := borel (ℕ → Bool)
  have _ : BorelSpace (ℕ → Bool) := ⟨rfl⟩
  rcases weightedFiniteFactorIrreducibles_isPi04 hw hstep with ⟨U, hUo, heq⟩
  rw [heq]
  exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun r =>
    MeasurableSet.iInter fun N => (hUo i r N).measurableSet

/-- The finite-factor relaxation `Σ_fin(Z)` is a Borel (`Π^0_4`) subset of `{0, 1}^ℕ`, in sharp
contrast with the non-Borel (`Π^1_1`-complete) family `Σ(Z)`. -/
theorem finiteFactorIrreducibles_borel :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
      (CantorFamily (FiniteFactorIrreducibles AsymptoticDensityZero)) := by
  rw [← weightedDensityZero_one_eq]
  exact weightedFiniteFactorIrreducibles_borel isWeightSequence_one
    ⟨1, one_pos, fun _ => by simp⟩

/-- The finite-factor relaxation `Σ_fin(I_log)` is a Borel (`Π^0_4`) subset of `{0, 1}^ℕ`. -/
theorem logarithmicFiniteFactorIrreducibles_borel :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
      (CantorFamily (FiniteFactorIrreducibles LogarithmicDensityZero)) :=
  weightedFiniteFactorIrreducibles_borel isWeightSequence_harmonic
    ⟨1 / 2, by norm_num, fun n => by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith⟩

/-- Exact `G_{δσ}` (`Σ^0_3`) classification of the uniform upper-density irreducibility core
`Σ_unif(Z)` in `{0, 1}^ℕ` via compactness of `(ℕ → Bool) × (ℕ → Bool)`. -/
theorem uniformIrreducibles_isGdeltaSigma :
    ∃ G : ℕ → Set (ℕ → Bool),
      (∀ k : ℕ, IsGδ (G k)) ∧
      CantorFamily UniformSumsetIrreducibles = ⋃ k : ℕ, G k := by
  classical
  let hit (k n : ℕ) (x y z : ℕ → Bool) : Prop :=
    (1 / ((k : ℝ) + 1)) * ((n : ℝ) + 1) ≤
      ((symmDiff {m | x m = true} (Sumset {m | y m = true} {m | z m = true}) ∩
        Set.Iic n).ncard : ℝ)
  have hhit_congr : ∀ {k n : ℕ} {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ → Bool},
      (∀ j ≤ n, x₁ j = x₂ j) → (∀ j ≤ n, y₁ j = y₂ j) → (∀ j ≤ n, z₁ j = z₂ j) →
      (hit k n x₁ y₁ z₁ ↔ hit k n x₂ y₂ z₂) := by
    intro k n x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz
    have hset : symmDiff {m | x₁ m = true} (Sumset {m | y₁ m = true} {m | z₁ m = true}) ∩
        Set.Iic n =
        symmDiff {m | x₂ m = true} (Sumset {m | y₂ m = true} {m | z₂ m = true}) ∩
          Set.Iic n := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_Iic]
      refine and_congr_left fun hmn => ?_
      have h1 : m ∈ ({j | x₁ j = true} : Set ℕ) ↔ m ∈ ({j | x₂ j = true} : Set ℕ) := by
        change x₁ m = true ↔ x₂ m = true; rw [hx m hmn]
      have h2 : m ∈ Sumset {j | y₁ j = true} {j | z₁ j = true} ↔
          m ∈ Sumset {j | y₂ j = true} {j | z₂ j = true} :=
        ⟨fun ⟨b, hb, c, hc, hbc⟩ => ⟨b, by change y₂ b = true; rw [← hy b (by omega)]; exact hb,
          c, by change z₂ c = true; rw [← hz c (by omega)]; exact hc, hbc⟩,
         fun ⟨b, hb, c, hc, hbc⟩ => ⟨b, by change y₁ b = true; rw [hy b (by omega)]; exact hb,
          c, by change z₁ c = true; rw [hz c (by omega)]; exact hc, hbc⟩⟩
      simp only [Set.mem_symmDiff, h1, h2]
    dsimp only [hit]; rw [hset]
  let idxType := {q : ℕ × ℕ × ℕ × ℕ × ℕ // q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2.1}
  have _ : Nonempty idxType := ⟨⟨(0, 1, 0, 1, 0), by simp, by simp⟩⟩
  let box (q : idxType) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {p | p.1 q.1.1 = true ∧ p.1 q.1.2.1 = true ∧
      p.2 q.1.2.2.1 = true ∧ p.2 q.1.2.2.2.1 = true}
  have hbox_closed : ∀ q, IsClosed (box q) := fun q => by
    have hc1 : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | p.1 q.1.1 = true} :=
      (isClosed_discrete ({true} : Set Bool)).preimage
        (f := fun p : (ℕ → Bool) × (ℕ → Bool) => p.1 q.1.1)
        ((continuous_apply q.1.1).comp continuous_fst)
    have hc2 : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | p.1 q.1.2.1 = true} :=
      (isClosed_discrete ({true} : Set Bool)).preimage
        (f := fun p : (ℕ → Bool) × (ℕ → Bool) => p.1 q.1.2.1)
        ((continuous_apply q.1.2.1).comp continuous_fst)
    have hc3 : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | p.2 q.1.2.2.1 = true} :=
      (isClosed_discrete ({true} : Set Bool)).preimage
        (f := fun p : (ℕ → Bool) × (ℕ → Bool) => p.2 q.1.2.2.1)
        ((continuous_apply q.1.2.2.1).comp continuous_snd)
    have hc4 : IsClosed {p : (ℕ → Bool) × (ℕ → Bool) | p.2 q.1.2.2.2.1 = true} :=
      (isClosed_discrete ({true} : Set Bool)).preimage
        (f := fun p : (ℕ → Bool) × (ℕ → Bool) => p.2 q.1.2.2.2.1)
        ((continuous_apply q.1.2.2.2.1).comp continuous_snd)
    have hbeq : box q = {p | p.1 q.1.1 = true} ∩ {p | p.1 q.1.2.1 = true} ∩
        ({p | p.2 q.1.2.2.1 = true} ∩ {p | p.2 q.1.2.2.2.1 = true}) := by
      ext p; exact ⟨fun ⟨a, b, c, d⟩ => ⟨⟨a, b⟩, c, d⟩, fun ⟨⟨a, b⟩, c, d⟩ => ⟨a, b, c, d⟩⟩
    rw [hbeq]; exact (hc1.inter hc2).inter (hc3.inter hc4)
  let U (k : ℕ) (q : idxType) : Set (ℕ → Bool) :=
    ⋃ M ≥ q.1.2.2.2.2,
      {x : ℕ → Bool | ∀ p ∈ box q, ∃ n ∈ Finset.Icc q.1.2.2.2.2 M, hit k n x p.1 p.2}
  have hU_open : ∀ k q, IsOpen (U k q) := fun k q => by
    refine isOpen_iUnion fun M => isOpen_iUnion fun _ => ?_
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    let V : Set (ℕ → Bool) := ⋂ j ∈ Finset.range (M + 1), {x | x j = x₀ j}
    have hVo : IsOpen V := isOpen_biInter_finset fun j _ =>
      (isOpen_discrete ({x₀ j} : Set Bool)).preimage
        (f := fun x : ℕ → Bool => x j) (continuous_apply j)
    refine Filter.mem_of_superset (hVo.mem_nhds (Set.mem_iInter₂.mpr fun _ _ => rfl))
      fun x hx p hp => ?_
    rcases hx₀ p hp with ⟨n, hn, hh⟩
    have hnM := (Finset.mem_Icc.mp hn).2
    refine ⟨n, hn, (hhit_congr (fun j hj => ?_) (fun _ _ => rfl) (fun _ _ => rfl)).mpr hh⟩
    exact (Set.mem_iInter₂.mp hx) j (Finset.mem_range.mpr (by omega))
  let G (k : ℕ) : Set (ℕ → Bool) := ⋂ q : idxType, U k q
  have hG_gdelta : ∀ k, IsGδ (G k) := fun k =>
    IsGδ.iInter_of_isOpen fun q => hU_open k q
  refine ⟨G, hG_gdelta, ?_⟩
  ext x
  simp only [Set.mem_iUnion, G, Set.mem_iInter, U]
  constructor
  · rintro ⟨ε, hε, hall⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_le : 1 / ((k : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hk; linarith
    refine ⟨k, fun q => ?_⟩
    set N₀ := q.1.2.2.2.2
    -- Compactness on `box q` yields a finite subcover of `{p | hit k n x p.1 p.2}` (`n ≥ N₀`).
    by_contra hno
    push Not at hno
    let F (t : ℕ) : Set ((ℕ → Bool) × (ℕ → Bool)) :=
      box q ∩ {p | ∀ n ∈ Finset.Icc N₀ (N₀ + t), ¬ hit k n x p.1 p.2}
    have hF_closed : ∀ t, IsClosed (F t) := fun t => by
      refine (hbox_closed q).inter ?_
      rw [← isOpen_compl_iff]
      rw [isOpen_iff_mem_nhds]
      intro p₀ hp₀
      change ¬ ∀ n ∈ Finset.Icc N₀ (N₀ + t), ¬ hit k n x p₀.1 p₀.2 at hp₀
      push Not at hp₀
      rcases hp₀ with ⟨n, hn, hh⟩
      let W : Set ((ℕ → Bool) × (ℕ → Bool)) :=
        ⋂ j ∈ Finset.range (n + 1), {p | p.1 j = p₀.1 j ∧ p.2 j = p₀.2 j}
      have hWo : IsOpen W := isOpen_biInter_finset fun j _ => by
        have o1 : IsOpen {p : (ℕ → Bool) × (ℕ → Bool) | p.1 j = p₀.1 j} :=
          (isOpen_discrete ({p₀.1 j} : Set Bool)).preimage
            (f := fun p : (ℕ → Bool) × (ℕ → Bool) => p.1 j)
            ((continuous_apply j).comp continuous_fst)
        have o2 : IsOpen {p : (ℕ → Bool) × (ℕ → Bool) | p.2 j = p₀.2 j} :=
          (isOpen_discrete ({p₀.2 j} : Set Bool)).preimage
            (f := fun p : (ℕ → Bool) × (ℕ → Bool) => p.2 j)
            ((continuous_apply j).comp continuous_snd)
        exact o1.inter o2
      refine Filter.mem_of_superset (hWo.mem_nhds (Set.mem_iInter₂.mpr fun _ _ => ⟨rfl, rfl⟩))
        fun p hp hall' => ?_
      refine hall' n hn ((hhit_congr (fun _ _ => rfl) (fun j hj => ?_) (fun j hj => ?_)).mpr hh)
      · exact ((Set.mem_iInter₂.mp hp) j (Finset.mem_range.mpr (by omega))).1
      · exact ((Set.mem_iInter₂.mp hp) j (Finset.mem_range.mpr (by omega))).2
    have hF_anti : Antitone F := fun t₁ t₂ ht p hp =>
      ⟨hp.1, fun n hn => hp.2 n (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2 |> fun h => by omega⟩)⟩
    have hF_ne : ∀ t, (F t).Nonempty := fun t => by
      have ht : ¬ ∀ p ∈ box q, ∃ n ∈ Finset.Icc N₀ (N₀ + t), hit k n x p.1 p.2 :=
        hno (N₀ + t) (Nat.le_add_right N₀ t)
      push Not at ht
      rcases ht with ⟨p, hp, hnot⟩
      exact ⟨p, hp, hnot⟩
    have hne_inter : (⋂ t : ℕ, F t).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
        (fun t => hF_anti (Nat.le_succ t)) hF_ne (hF_closed 0).isCompact hF_closed
    rcases hne_inter with ⟨p, hp⟩
    have hp0 := (Set.mem_iInter.mp hp) 0
    rcases hp0.1 with ⟨hb1, hb2, hc1, hc2⟩
    rcases hall {m | p.1 m = true} {m | p.2 m = true}
      ⟨q.1.1, hb1, q.1.2.1, hb2, q.2.1⟩ ⟨q.1.2.2.1, hc1, q.1.2.2.2.1, hc2, q.2.2⟩ N₀ with
      ⟨n, hn, hge⟩
    have hh : hit k n x p.1 p.2 :=
      (mul_le_mul_of_nonneg_right hk_le (by positivity)).trans hge
    exact ((Set.mem_iInter.mp hp) (n - N₀)).2 n
      (Finset.mem_Icc.mpr ⟨hn, by omega⟩) hh
  · rintro ⟨k, hall⟩
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun B C hB hC N₀ => ?_⟩
    rcases hB with ⟨b₁, hb₁, b₂, hb₂, hneb⟩
    rcases hC with ⟨c₁, hc₁, c₂, hc₂, hnec⟩
    let q : idxType := ⟨(b₁, b₂, c₁, c₂, N₀), hneb, hnec⟩
    rcases hall q with ⟨M, _, hM⟩
    let y : ℕ → Bool := fun m => decide (m ∈ B)
    let z : ℕ → Bool := fun m => decide (m ∈ C)
    have hbox_yz : (y, z) ∈ box q := by simp [box, y, z, q, hb₁, hb₂, hc₁, hc₂]
    rcases hM (y, z) hbox_yz with ⟨n, hn, hh⟩
    have hy : {m | y m = true} = B := by ext m; simp [y]
    have hz : {m | z m = true} = C := by ext m; simp [z]
    dsimp only [hit] at hh
    rw [hy, hz] at hh
    exact ⟨n, (Finset.mem_Icc.mp hn).1, hh⟩

/-- The uniform upper-density irreducibility core `Σ_unif(Z)` is a Borel (`G_{δσ}`) subset of
Cantor space `{0, 1}^ℕ`. -/
theorem uniformIrreducibles_borel :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) (CantorFamily UniformSumsetIrreducibles) := by
  let _ : MeasurableSpace (ℕ → Bool) := borel (ℕ → Bool)
  have _ : BorelSpace (ℕ → Bool) := ⟨rfl⟩
  rcases uniformIrreducibles_isGdeltaSigma with ⟨G, hG, heq⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k => (hG k).measurableSet

/-- Exact period count `|{n < 4 d₁ d₂ : ⌊n / d₁⌋ odd ∧ ⌊n / d₂⌋ odd}| ≥ d₁ d₂` for all
positive steps `d₁, d₂ ≥ 1`. -/
private lemma card_double_odd_period (d₁ d₂ : ℕ) (h₁ : 1 ≤ d₁) (h₂ : 1 ≤ d₂) :
    d₁ * d₂ ≤
      ((Finset.range (4 * d₁ * d₂)).filter
        fun n => (n / d₁) % 2 = 1 ∧ (n / d₂) % 2 = 1).card := by
  -- First prove the coprime case `|{q < 2 a₁ a₂ : ⌊q / a₁⌋ odd ∧ ⌊q / a₂⌋ odd}| * 2 ≥ a₁ a₂`.
  have hcop_case : ∀ a₁ a₂ : ℕ, 1 ≤ a₁ → 1 ≤ a₂ → Nat.Coprime a₁ a₂ →
      a₁ * a₂ ≤ 2 * ((Finset.range (2 * a₁ * a₂)).filter
        fun q => (q / a₁) % 2 = 1 ∧ (q / a₂) % 2 = 1).card := by
    intro a₁ a₂ ha₁ ha₂ hcop
    let U := Finset.range (2 * a₁ * a₂)
    let P11 := U.filter fun q => (q / a₁) % 2 = 1 ∧ (q / a₂) % 2 = 1
    let P01 := U.filter fun q => (q / a₁) % 2 = 0 ∧ (q / a₂) % 2 = 1
    let P10 := U.filter fun q => (q / a₁) % 2 = 1 ∧ (q / a₂) % 2 = 0
    have hshift : ∀ q < 2 * a₁ * a₂,
        let q' := (q + a₁ * a₂) % (2 * a₁ * a₂)
        q' < 2 * a₁ * a₂ ∧ (q' + a₁ * a₂) % (2 * a₁ * a₂) = q ∧
        (q' / a₁) % 2 = (q / a₁ + a₂) % 2 ∧ (q' / a₂) % 2 = (q / a₂ + a₁) % 2 := by
      intro q hq
      have hpos : 0 < 2 * a₁ * a₂ := by positivity
      have hdiv1 : ∀ x, (x + a₁ * a₂) / a₁ = x / a₁ + a₂ := fun x => by
        rw [show a₁ * a₂ = a₂ * a₁ by ring, Nat.add_mul_div_right _ _ ha₁]
      have hdiv2 : ∀ x, (x + a₁ * a₂) / a₂ = x / a₂ + a₁ := fun x =>
        Nat.add_mul_div_right _ _ ha₂
      by_cases hlt : q < a₁ * a₂
      · have heq : (q + a₁ * a₂) % (2 * a₁ * a₂) = q + a₁ * a₂ :=
          Nat.mod_eq_of_lt (by linarith)
        have hback : (q + a₁ * a₂ + a₁ * a₂) % (2 * a₁ * a₂) = q := by
          rw [show q + a₁ * a₂ + a₁ * a₂ = q + 1 * (2 * a₁ * a₂) by ring,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
        exact ⟨by rw [heq]; linarith, by rw [heq, hback],
          by rw [heq, hdiv1], by rw [heq, hdiv2]⟩
      · have h2eq : 2 * a₁ * a₂ = 2 * (a₁ * a₂) := by ring
        have hsub_lt : q - a₁ * a₂ < 2 * a₁ * a₂ := by
          rw [h2eq] at hq ⊢; generalize a₁ * a₂ = A at hq hlt ⊢; omega
        have heq : (q + a₁ * a₂) % (2 * a₁ * a₂) = q - a₁ * a₂ := by
          have : q + a₁ * a₂ = (q - a₁ * a₂) + 1 * (2 * a₁ * a₂) := by
            rw [h2eq]; generalize a₁ * a₂ = A at hq hlt ⊢; omega
          rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
        refine ⟨by rw [heq]; exact hsub_lt,
          by rw [heq, show q - a₁ * a₂ + a₁ * a₂ = q by omega, Nat.mod_eq_of_lt hq], ?_, ?_⟩
        · have := hdiv1 (q - a₁ * a₂)
          rw [show q - a₁ * a₂ + a₁ * a₂ = q by omega] at this
          rw [heq]; omega
        · have := hdiv2 (q - a₁ * a₂)
          rw [show q - a₁ * a₂ + a₁ * a₂ = q by omega] at this
          rw [heq]; omega
    have hhalf_f : ∀ a b : ℕ, 1 ≤ a →
        ((Finset.range (2 * a * b)).filter fun q => (q / a) % 2 = 1).card = a * b := by
      intro a b ha
      induction b with
      | zero => simp
      | succ b ih =>
        have hsplit : Finset.range (2 * a * (b + 1)) =
            Finset.range (2 * a * b) ∪ Finset.Ico (2 * a * b) (2 * a * b + 2 * a) := by
          have hmul : 2 * a * (b + 1) = 2 * a * b + 2 * a := by ring
          ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, hmul]; omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_left.mpr fun q h1 h2 => by
            have := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1; omega), ih]
        have htail : (Finset.Ico (2 * a * b) (2 * a * b + 2 * a)).filter
            (fun q => (q / a) % 2 = 1) = Finset.Ico (2 * a * b + a) (2 * a * b + 2 * a) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨hlo, hhi⟩, hodd⟩
            by_contra hnot
            have hlt : q - 2 * a * b < a := by omega
            have hq : q = (q - 2 * a * b) + (2 * b) * a := by
              rw [show (2 * b) * a = 2 * a * b by ring]; omega
            rw [hq, Nat.add_mul_div_right _ _ ha, Nat.div_eq_zero_iff.mpr (Or.inr hlt)] at hodd
            omega
          · rintro ⟨hlo, hhi⟩
            refine ⟨⟨by omega, hhi⟩, ?_⟩
            have hlt : q - (2 * a * b + a) < a := by omega
            have hq : q = (q - (2 * a * b + a)) + (2 * b + 1) * a := by
              rw [show (2 * b + 1) * a = 2 * a * b + a by ring]; omega
            rw [hq, Nat.add_mul_div_right _ _ ha, Nat.div_eq_zero_iff.mpr (Or.inr hlt)]; omega
        rw [htail, Nat.card_Ico,
          show 2 * a * b + 2 * a - (2 * a * b + a) = a by omega]; ring
    by_cases ha1e : a₁ % 2 = 0
    · have ha2o : a₂ % 2 = 1 := by
        by_contra h
        have h2 : 2 ∣ Nat.gcd a₁ a₂ := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero ha1e)
          (Nat.dvd_of_mod_eq_zero (by omega))
        rw [hcop.gcd_eq_one] at h2; omega
      have hbij : P01.card ≤ P11.card :=
        Finset.card_le_card_of_injOn (fun q => (q + a₁ * a₂) % (2 * a₁ * a₂))
          (fun q hq => by
            rcases Finset.mem_filter.mp hq with ⟨hU, h1, h2⟩
            rcases hshift q (Finset.mem_range.mp hU) with ⟨hlt, _, g1, g2⟩
            have f1 : ((q + a₁ * a₂) % (2 * a₁ * a₂) / a₁) % 2 = 1 := by
              rw [g1, Nat.add_mod, h1, ha2o]
            have f2 : ((q + a₁ * a₂) % (2 * a₁ * a₂) / a₂) % 2 = 1 := by
              rw [g2, Nat.add_mod, h2, ha1e]
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, f1, f2⟩)
          (fun q₁ h1 q₂ h2 heq => by
            have b1 := (hshift q₁ (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)).2.1
            have b2 := (hshift q₂ (Finset.mem_range.mp (Finset.mem_filter.mp h2).1)).2.1
            have heq' : (q₁ + a₁ * a₂) % (2 * a₁ * a₂) = (q₂ + a₁ * a₂) % (2 * a₁ * a₂) := heq
            calc q₁ = ((q₁ + a₁ * a₂) % (2 * a₁ * a₂) + a₁ * a₂) % (2 * a₁ * a₂) := b1.symm
              _ = ((q₂ + a₁ * a₂) % (2 * a₁ * a₂) + a₁ * a₂) % (2 * a₁ * a₂) := by rw [heq']
              _ = q₂ := b2)
      have htot : P11.card + P01.card = a₁ * a₂ := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
        have hun : P11 ∪ P01 = (Finset.range (2 * a₂ * a₁)).filter fun q => (q / a₂) % 2 = 1 := by
          ext q; simp only [P11, P01, U, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
          rw [show 2 * a₁ * a₂ = 2 * a₂ * a₁ by ring]
          exact ⟨fun h => h.elim (fun g => ⟨g.1, g.2.2⟩) (fun g => ⟨g.1, g.2.2⟩),
            fun ⟨h1, h2⟩ => if h : (q / a₁) % 2 = 1 then Or.inl ⟨h1, h, h2⟩
              else Or.inr ⟨h1, by omega, h2⟩⟩
        rw [hun, hhalf_f a₂ a₁ ha₂, Nat.mul_comm]
      calc a₁ * a₂ = P11.card + P01.card := htot.symm
        _ ≤ P11.card + P11.card := Nat.add_le_add_left hbij _
        _ = 2 * P11.card := (two_mul _).symm
    · by_cases ha2e : a₂ % 2 = 0
      · have ha1o : a₁ % 2 = 1 := by omega
        have hbij : P10.card ≤ P11.card :=
          Finset.card_le_card_of_injOn (fun q => (q + a₁ * a₂) % (2 * a₁ * a₂))
            (fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hU, h1, h2⟩
              rcases hshift q (Finset.mem_range.mp hU) with ⟨hlt, _, g1, g2⟩
              have f1 : ((q + a₁ * a₂) % (2 * a₁ * a₂) / a₁) % 2 = 1 := by
                rw [g1, Nat.add_mod, h1, ha2e]
              have f2 : ((q + a₁ * a₂) % (2 * a₁ * a₂) / a₂) % 2 = 1 := by
                rw [g2, Nat.add_mod, h2, ha1o]
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, f1, f2⟩)
            (fun q₁ h1 q₂ h2 heq => by
              have b1 := (hshift q₁ (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)).2.1
              have b2 := (hshift q₂ (Finset.mem_range.mp (Finset.mem_filter.mp h2).1)).2.1
              have heq' : (q₁ + a₁ * a₂) % (2 * a₁ * a₂) =
                (q₂ + a₁ * a₂) % (2 * a₁ * a₂) := heq
              calc q₁ = ((q₁ + a₁ * a₂) % (2 * a₁ * a₂) + a₁ * a₂) % (2 * a₁ * a₂) := b1.symm
                _ = ((q₂ + a₁ * a₂) % (2 * a₁ * a₂) + a₁ * a₂) % (2 * a₁ * a₂) := by rw [heq']
                _ = q₂ := b2)
        have htot : P11.card + P10.card = a₁ * a₂ := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
          have hun : P11 ∪ P10 = U.filter fun q => (q / a₁) % 2 = 1 := by
            ext q; simp only [P11, P10, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h => h.elim (fun g => ⟨g.1, g.2.1⟩) (fun g => ⟨g.1, g.2.1⟩),
              fun ⟨h1, h2⟩ => if h : (q / a₂) % 2 = 1 then Or.inl ⟨h1, h2, h⟩
                else Or.inr ⟨h1, h2, by omega⟩⟩
          rw [hun, hhalf_f a₁ a₂ ha₁]
        calc a₁ * a₂ = P11.card + P10.card := htot.symm
          _ ≤ P11.card + P11.card := Nat.add_le_add_left hbij _
          _ = 2 * P11.card := (two_mul _).symm
      · -- Both `a₁` and `a₂` are odd: CRT bijection gives `2 * P11.card = a₁ * a₂ + 1 > a₁ * a₂`!
        have ha1o : a₁ % 2 = 1 := by omega
        have ha2o : a₂ % 2 = 1 := by omega
        let Same := (Finset.range (a₁ * a₂)).filter fun r => (r / a₁) % 2 = (r / a₂) % 2
        have hsame_le : Same.card ≤ P11.card := by
          refine Finset.card_le_card_of_injOn
            (fun r => if (r / a₁) % 2 = 1 then r else r + a₁ * a₂)
            (fun r hr => ?_) (fun r₁ h1 r₂ h2 heq => ?_)
          · rcases Finset.mem_filter.mp hr with ⟨hrr, hfeq⟩
            have hrlt := Finset.mem_range.mp hrr
            by_cases ho : (r / a₁) % 2 = 1
            · simp only [ho, ↓reduceIte]
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), ho, hfeq ▸ ho⟩
            · simp only [ho, ↓reduceIte]
              have hz1 : (r / a₁) % 2 = 0 := by omega
              have hz2 : (r / a₂) % 2 = 0 := by omega
              rcases hshift r (by linarith) with ⟨_, _, g1, g2⟩
              have hmod : (r + a₁ * a₂) % (2 * a₁ * a₂) = r + a₁ * a₂ :=
                Nat.mod_eq_of_lt (by linarith)
              have f1 : ((r + a₁ * a₂) / a₁) % 2 = 1 := by
                have := g1; rw [hmod] at this; rw [this, Nat.add_mod, hz1, ha2o]
              have f2 : ((r + a₁ * a₂) / a₂) % 2 = 1 := by
                have := g2; rw [hmod] at this; rw [this, Nat.add_mod, hz2, ha1o]
              exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by linarith), f1, f2⟩
          · have l1 := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
            have l2 := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
            dsimp only at heq; split_ifs at heq <;> linarith
        -- For odd `a₁, a₂`, `(r / a₁) % 2 = (r / a₂) % 2 ↔ (r % a₁) % 2 = (r % a₂) % 2`!
        let ev1 := (Finset.range a₁).filter fun x => x % 2 = 0
        let od1 := (Finset.range a₁).filter fun x => x % 2 = 1
        let ev2 := (Finset.range a₂).filter fun y => y % 2 = 0
        let od2 := (Finset.range a₂).filter fun y => y % 2 = 1
        have hcrt_le : (ev1 ×ˢ ev2 ∪ od1 ×ˢ od2).card ≤ Same.card := by
          refine Finset.card_le_card_of_injOn
            (fun p => (Nat.chineseRemainder hcop p.1 p.2).1)
            (fun p hp => ?_) (fun p₁ h1 p₂ h2 heq => ?_)
          · have hlt : (Nat.chineseRemainder hcop p.1 p.2).1 < a₁ * a₂ :=
              Nat.chineseRemainder_lt_mul hcop p.1 p.2 (by omega) (by omega)
            set r := (Nat.chineseRemainder hcop p.1 p.2).1
            have hm1 : r % a₁ = p.1 := by
              have hp1lt : p.1 < a₁ := by
                rcases Finset.mem_union.mp hp with h | h <;>
                  exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
              have := (Nat.chineseRemainder hcop p.1 p.2).2.1
              rwa [Nat.ModEq, Nat.mod_eq_of_lt hp1lt] at this
            have hm2 : r % a₂ = p.2 := by
              have hp2lt : p.2 < a₂ := by
                rcases Finset.mem_union.mp hp with h | h <;>
                  exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
              have := (Nat.chineseRemainder hcop p.1 p.2).2.2
              rwa [Nat.ModEq, Nat.mod_eq_of_lt hp2lt] at this
            have hpar : p.1 % 2 = p.2 % 2 := by
              rcases Finset.mem_union.mp hp with h | h
              · rcases Finset.mem_product.mp h with ⟨g1, g2⟩
                rw [(Finset.mem_filter.mp g1).2, (Finset.mem_filter.mp g2).2]
              · rcases Finset.mem_product.mp h with ⟨g1, g2⟩
                rw [(Finset.mem_filter.mp g1).2, (Finset.mem_filter.mp g2).2]
            have hd1 : r % 2 = ((r / a₁) % 2 + p.1 % 2) % 2 := by
              conv_lhs => rw [← Nat.div_add_mod r a₁, hm1]
              rw [Nat.add_mod, Nat.mul_mod, ha1o, one_mul, Nat.mod_mod]
            have hd2 : r % 2 = ((r / a₂) % 2 + p.2 % 2) % 2 := by
              conv_lhs => rw [← Nat.div_add_mod r a₂, hm2]
              rw [Nat.add_mod, Nat.mul_mod, ha2o, one_mul, Nat.mod_mod]
            have h12 : (r / a₁) % 2 = (r / a₂) % 2 := by rw [hpar] at hd1; omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h12⟩
          · have hlt_p : ∀ p ∈ ev1 ×ˢ ev2 ∪ od1 ×ˢ od2, p.1 < a₁ ∧ p.2 < a₂ := fun p hp => by
              rcases Finset.mem_union.mp hp with h | h <;>
                exact ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1,
                  Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1⟩
            have c1a := (Nat.chineseRemainder hcop p₁.1 p₁.2).2.1
            have c1b := (Nat.chineseRemainder hcop p₁.1 p₁.2).2.2
            have c2a := (Nat.chineseRemainder hcop p₂.1 p₂.2).2.1
            have c2b := (Nat.chineseRemainder hcop p₂.1 p₂.2).2.2
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt_p p₁ h1).1] at c1a
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt_p p₁ h1).2] at c1b
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt_p p₂ h2).1] at c2a
            rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt_p p₂ h2).2] at c2b
            dsimp only at heq
            exact Prod.ext (by rw [← c1a, ← c2a, heq]) (by rw [← c1b, ← c2b, heq])
        have haux : ∀ n : ℕ,
            ((Finset.range (2 * n + 1)).filter (· % 2 = 0)).card = n + 1 ∧
            ((Finset.range (2 * n + 1)).filter (· % 2 = 1)).card = n := by
          intro n; induction n with
          | zero =>
            have hr1 : Finset.range (2 * 0 + 1) = {0} := by
              ext x; simp only [Finset.mem_range, Finset.mem_singleton]; omega
            rw [hr1]
            exact ⟨by rw [Finset.filter_singleton, if_pos rfl, Finset.card_singleton],
              by rw [Finset.filter_singleton, if_neg (by omega), Finset.card_empty]⟩
          | succ k ih =>
            have hstep : Finset.range (2 * (k + 1) + 1) =
                insert (2 * k + 2) (insert (2 * k + 1) (Finset.range (2 * k + 1))) := by
              ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
            have e1 : (2 * k + 2) % 2 = 0 := by omega
            have e2 : ¬ (2 * k + 1) % 2 = 0 := by omega
            have o1 : ¬ (2 * k + 2) % 2 = 1 := by omega
            have o2 : (2 * k + 1) % 2 = 1 := by omega
            exact ⟨by
              rw [hstep, Finset.filter_insert, if_pos e1, Finset.filter_insert, if_neg e2,
                Finset.card_insert_of_notMem (fun h => by
                  have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega), ih.1],
              by
              rw [hstep, Finset.filter_insert, if_neg o1, Finset.filter_insert, if_pos o2,
                Finset.card_insert_of_notMem (fun h => by
                  have := Finset.mem_range.mp (Finset.mem_filter.mp h).1; omega), ih.2]⟩
        have hev_card : ∀ m : ℕ, m % 2 = 1 →
            ((Finset.range m).filter (· % 2 = 0)).card = m / 2 + 1 ∧
            ((Finset.range m).filter (· % 2 = 1)).card = m / 2 := fun m hm => by
          have hmk : m = 2 * (m / 2) + 1 := by omega
          rcases haux (m / 2) with ⟨h1, h2⟩
          rw [← hmk] at h1 h2; exact ⟨h1, h2⟩
        rcases hev_card a₁ ha1o with ⟨ce1, co1⟩
        rcases hev_card a₂ ha2o with ⟨ce2, co2⟩
        have hdisj : Disjoint (ev1 ×ˢ ev2) (od1 ×ˢ od2) :=
          Finset.disjoint_left.mpr fun p h1 h2 => by
            have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2; omega
        have hprod_c : (ev1 ×ˢ ev2 ∪ od1 ×ˢ od2).card =
            (a₁ / 2 + 1) * (a₂ / 2 + 1) + (a₁ / 2) * (a₂ / 2) := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
            ce1, ce2, co1, co2]
        have ha1_eq : a₁ = 2 * (a₁ / 2) + 1 := by omega
        have ha2_eq : a₂ = 2 * (a₂ / 2) + 1 := by omega
        have h2c : a₁ * a₂ + 1 = 2 * ((a₁ / 2 + 1) * (a₂ / 2 + 1) + (a₁ / 2) * (a₂ / 2)) := by
          conv_lhs => rw [ha1_eq, ha2_eq]
          ring
        calc a₁ * a₂ ≤ a₁ * a₂ + 1 := Nat.le_succ _
          _ = 2 * ((a₁ / 2 + 1) * (a₂ / 2 + 1) + (a₁ / 2) * (a₂ / 2)) := h2c
          _ = 2 * (ev1 ×ˢ ev2 ∪ od1 ×ˢ od2).card := by rw [hprod_c]
          _ ≤ 2 * P11.card := Nat.mul_le_mul_left 2 (hcrt_le.trans hsame_le)
  -- Deduce general `(d₁, d₂)` by factoring out `g = gcd d₁ d₂`.
  let g := Nat.gcd d₁ d₂
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left d₂ h₁
  let a₁ := d₁ / g
  let a₂ := d₂ / g
  have hd₁ : d₁ = g * a₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)).symm
  have hd₂ : d₂ = g * a₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)).symm
  have ha₁ : 1 ≤ a₁ := by nlinarith
  have ha₂ : 1 ≤ a₂ := by nlinarith
  have hcop : Nat.Coprime a₁ a₂ := Nat.coprime_div_gcd_div_gcd hg
  let Q := (Finset.range (2 * a₁ * a₂)).filter fun q => (q / a₁) % 2 = 1 ∧ (q / a₂) % 2 = 1
  have hQ : a₁ * a₂ ≤ 2 * Q.card := hcop_case a₁ a₂ ha₁ ha₂ hcop
  -- Inject `Finset.range (2 * g) ×ˢ Q ×ˢ Finset.range g` into the target set!
  let idx := Finset.range (2 * g) ×ˢ Q ×ˢ Finset.range g
  let f : ℕ × ℕ × ℕ → ℕ := fun t => (t.1 * (2 * a₁ * a₂) + t.2.1) * g + t.2.2
  have hmap : idx.image f ⊆ (Finset.range (4 * d₁ * d₂)).filter
      (fun n => (n / d₁) % 2 = 1 ∧ (n / d₂) % 2 = 1) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨⟨u, q, s⟩, hmem, rfl⟩
    rcases Finset.mem_product.mp hmem with ⟨hur, hqs⟩
    rcases Finset.mem_product.mp hqs with ⟨hqQ, hsr⟩
    rcases Finset.mem_filter.mp hqQ with ⟨hqr, hq1, hq2⟩
    have hu := Finset.mem_range.mp hur
    have hq := Finset.mem_range.mp hqr
    have hs := Finset.mem_range.mp hsr
    have hdiv_g : f (u, q, s) / g = u * (2 * a₁ * a₂) + q := by
      dsimp only [f]
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_zero_iff.mpr (Or.inr hs), zero_add]
    have hlt : f (u, q, s) < 4 * d₁ * d₂ := by
      have h1 : u * (2 * a₁ * a₂) + q < 2 * g * (2 * a₁ * a₂) := by
        have : u + 1 ≤ 2 * g := hu
        calc u * (2 * a₁ * a₂) + q < u * (2 * a₁ * a₂) + 2 * a₁ * a₂ :=
              Nat.add_lt_add_left hq _
          _ = (u + 1) * (2 * a₁ * a₂) := by ring
          _ ≤ 2 * g * (2 * a₁ * a₂) := Nat.mul_le_mul_right _ this
      have h2 : (u * (2 * a₁ * a₂) + q) * g + s < 2 * g * (2 * a₁ * a₂) * g := by
        have : u * (2 * a₁ * a₂) + q + 1 ≤ 2 * g * (2 * a₁ * a₂) := h1
        calc (u * (2 * a₁ * a₂) + q) * g + s
            < (u * (2 * a₁ * a₂) + q + 1) * g := by
              have hmul : (u * (2 * a₁ * a₂) + q + 1) * g = (u * (2 * a₁ * a₂) + q) * g + g := by
                ring
              rw [hmul]; exact Nat.add_lt_add_left (show s < g from hs) _
          _ ≤ 2 * g * (2 * a₁ * a₂) * g := Nat.mul_le_mul_right g this
      dsimp only [f]; rw [hd₁, hd₂]
      linarith [show 2 * g * (2 * a₁ * a₂) * g = 4 * (g * a₁) * (g * a₂) by ring]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_, ?_⟩
    · rw [hd₁, ← Nat.div_div_eq_div_mul, hdiv_g,
        show u * (2 * a₁ * a₂) = (2 * u * a₂) * a₁ by ring,
        Nat.add_comm _ q, Nat.add_mul_div_right _ _ ha₁]
      rw [show 2 * u * a₂ = 2 * (u * a₂) by ring, Nat.add_mul_mod_self_left]; exact hq1
    · rw [hd₂, ← Nat.div_div_eq_div_mul, hdiv_g,
        show u * (2 * a₁ * a₂) = (2 * u * a₁) * a₂ by ring,
        Nat.add_comm _ q, Nat.add_mul_div_right _ _ ha₂]
      rw [show 2 * u * a₁ = 2 * (u * a₁) by ring, Nat.add_mul_mod_self_left]; exact hq2
  have hinj : Set.InjOn f (idx : Set (ℕ × ℕ × ℕ)) := by
    rintro ⟨u₁, q₁, s₁⟩ h1 ⟨u₂, q₂, s₂⟩ h2 heq
    have hs₁ : s₁ < g := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp h1).2).2
    have hs₂ : s₂ < g := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp h2).2).2
    have hq₁ : q₁ < 2 * a₁ * a₂ := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp h1).2).1).1
    have hq₂ : q₂ < 2 * a₁ * a₂ := Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp h2).2).1).1
    dsimp only [f] at heq
    have hseq : s₁ = s₂ := by
      have := congrArg (· % g) heq
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] using this
    subst hseq
    have hmid : u₁ * (2 * a₁ * a₂) + q₁ = u₂ * (2 * a₁ * a₂) + q₂ :=
      Nat.eq_of_mul_eq_mul_right hg (Nat.add_right_cancel heq)
    have hqeq : q₁ = q₂ := by
      have := congrArg (· % (2 * a₁ * a₂)) hmid
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using this
    subst hqeq
    have hueq : u₁ = u₂ := Nat.eq_of_mul_eq_mul_right (by positivity) (Nat.add_right_cancel hmid)
    subst hueq; rfl
  calc d₁ * d₂ = g * g * (a₁ * a₂) := by rw [hd₁, hd₂]; ring
    _ ≤ g * g * (2 * Q.card) := Nat.mul_le_mul_left _ hQ
    _ = idx.card := by
        simp only [idx, Finset.card_product, Finset.card_range]; ring
    _ = (idx.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hmap

private def unifExp : ℕ := 140
private def unifExp3 : ℕ := 143
private def unifScale (k : ℕ) : ℕ := 2 ^ (256 * (k + 1))

private lemma unifScale_pos (k : ℕ) : 1 ≤ unifScale k := Nat.two_pow_pos _

private lemma unifScale_mono {i j : ℕ} (h : i ≤ j) : unifScale i ≤ unifScale j :=
  Nat.pow_le_pow_right (by omega) (by omega)

open scoped Classical in
private lemma exists_unif_rigid_subset (N r : ℕ) (hN : 1024 ≤ N) (E : Finset ℕ)
    (hE_card : N / 8 ≤ E.card) (hr_U : r ≤ 2 * N / 2 ^ (2 * 64 + 4))
    (hr_K : r ≤ E.card / 2 ^ (2 * 4 + 4)) :
    ∃ Z : Finset ℕ, Z ⊆ E ∧
      ∀ P Q : Finset ℕ, P ⊆ Finset.range (2 * N) → Q ⊆ Finset.range (2 * N) →
        P.card ≤ r → Q.card ≤ r →
        r < (symmDiff Z (finSumset P Q ∩ E)).card := by
  set K := E.card
  have hK_ge : 128 ≤ K := by omega
  let U := Finset.range (2 * N)
  let small := U.powerset.filter fun S => S.card ≤ r
  have hr_U' : r ≤ U.card / 2 ^ (2 * 64 + 4) := by rwa [Finset.card_range]
  have hsm : (small.card : ℝ) ≤ 4 * (2 : ℝ) ^ (K / 4) := by
    have h1 := card_powerset_card_le U (by omega : 1 ≤ 64) hr_U'
    have hdiv : U.card / 64 ≤ K / 4 := by rw [Finset.card_range]; omega
    exact h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) hdiv) (by norm_num))
  let ball (T : Finset ℕ) := E.powerset.filter fun Z => (symmDiff Z T).card ≤ r
  have hball : ∀ T ⊆ E, ((ball T).card : ℝ) ≤ 4 * (2 : ℝ) ^ (K / 4) := fun T hT => by
    have hinj : (ball T).card ≤ (E.powerset.filter fun D => D.card ≤ r).card :=
      Finset.card_le_card_of_injOn (fun Z => symmDiff Z T)
        (fun Z hZ => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun y hy =>
          (Finset.mem_symmDiff.mp hy).elim
            (fun h => Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1 h.1)
            (fun h => hT h.1), (Finset.mem_filter.mp hZ).2⟩)
        (fun _ _ _ _ h => symmDiff_left_inj.mp h)
    have hinjR : ((ball T).card : ℝ) ≤
        ((E.powerset.filter fun D => D.card ≤ r).card : ℝ) := Nat.cast_le.mpr hinj
    exact hinjR.trans (card_powerset_card_le E (by omega : 1 ≤ 4) hr_K)
  let prodS : Finset (Finset ℕ × Finset ℕ) := small ×ˢ small
  let bad := prodS.biUnion fun pq => ball (finSumset pq.1 pq.2 ∩ E)
  have hbad_lt : bad.card < E.powerset.card := by
    have hcard_p : (prodS.card : ℝ) = (small.card : ℝ) * (small.card : ℝ) := by
      have : prodS.card = small.card * small.card := Finset.card_product small small
      exact_mod_cast this
    have h1 : (bad.card : ℝ) < (2 : ℝ) ^ K := calc
      (bad.card : ℝ)
          ≤ ∑ pq ∈ prodS, ((ball (finSumset pq.1 pq.2 ∩ E)).card : ℝ) := by
            rw [← Nat.cast_sum]; exact Nat.cast_le.mpr Finset.card_biUnion_le
        _ ≤ ∑ _pq ∈ prodS, 4 * (2 : ℝ) ^ (K / 4) :=
            Finset.sum_le_sum fun _ _ => hball _ Finset.inter_subset_right
        _ = (prodS.card : ℝ) * (4 * (2 : ℝ) ^ (K / 4)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (small.card : ℝ) * (small.card : ℝ) * (4 * (2 : ℝ) ^ (K / 4)) := by rw [hcard_p]
        _ ≤ (4 * (2 : ℝ) ^ (K / 4)) * (4 * (2 : ℝ) ^ (K / 4)) * (4 * (2 : ℝ) ^ (K / 4)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsm hsm (by positivity) (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (K / 4 + K / 4 + K / 4 + 6) := by
            have h64 : ((2 : ℝ) ^ 6 : ℝ) = 64 := by norm_num
            simp only [pow_add, h64]; ring
        _ < (2 : ℝ) ^ K := pow_lt_pow_right₀ (by norm_num) (by omega)
    have h2 : (bad.card : ℝ) < (E.powerset.card : ℝ) := by
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]; exact h1
    exact Nat.cast_lt.mp h2
  have hsub : bad ⊆ E.powerset := fun Z hZ => by
    rcases Finset.mem_biUnion.mp hZ with ⟨_, _, hf⟩
    exact (Finset.mem_filter.mp hf).1
  have hpos_sd : 0 < (E.powerset \ bad).card := by
    rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨Z, hZ⟩ := Finset.card_pos.mp hpos_sd
  rcases Finset.mem_sdiff.mp hZ with ⟨hZE, hZnb⟩
  refine ⟨Z, Finset.mem_powerset.mp hZE, fun P Q hPU hQU hPc hQc => ?_⟩
  by_contra hle
  have hle' : (symmDiff Z (finSumset P Q ∩ E)).card ≤ r := Nat.not_lt.mp hle
  exact hZnb (Finset.mem_biUnion.mpr ⟨(P, Q), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hPU, hPc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQU, hQc⟩⟩,
    Finset.mem_filter.mpr ⟨hZE, hle'⟩⟩)

private def unifStep1 (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).1 + 1
private def unifStep2 (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).1).2 + 1

private def unifEk (k : ℕ) : Finset ℕ :=
  (Finset.Ico (unifScale k) (2 * unifScale k)).filter
    fun n => (n / unifStep1 k) % 2 = 1 ∧ (n / unifStep2 k) % 2 = 1

open scoped Classical in
private lemma exists_unif_blocks :
    ∃ (c1 c3 : ℕ) (Zk : ℕ → Finset ℕ),
      0 < c1 ∧ 0 < c3 ∧ c3 = 8 * c1 ∧ c1 ≤ c3 ∧ c3 = 2 ^ unifExp3 ∧
      ∀ k, Zk k ⊆ unifEk k ∧
        ∀ P Q : Finset ℕ, P ⊆ Finset.range (2 * unifScale k) →
          Q ⊆ Finset.range (2 * unifScale k) →
          P.card ≤ unifScale k / c1 → Q.card ≤ unifScale k / c1 →
          unifScale k / c1 < (symmDiff (Zk k) (finSumset P Q ∩ unifEk k)).card := by
  classical
  -- Lower bound `(unifEk k).card ≥ unifScale k / 8` by tiling with periods `4 * d₁ * d₂`.
  have hunifEk_card : ∀ k : ℕ, unifScale k / 8 ≤ (unifEk k).card := fun k => by
    let d₁ := unifStep1 k
    let d₂ := unifStep2 k
    let P := 4 * d₁ * d₂
    have hd₁ : 1 ≤ d₁ ∧ d₁ ≤ k + 1 := by
      have h1 := Nat.unpair_left_le k
      have h2 := Nat.unpair_left_le (Nat.unpair k).1
      exact ⟨Nat.succ_pos _, by dsimp only [d₁, unifStep1]; omega⟩
    have hd₂ : 1 ≤ d₂ ∧ d₂ ≤ k + 1 := by
      have h1 := Nat.unpair_left_le k
      have h2 := Nat.unpair_right_le (Nat.unpair k).1
      exact ⟨Nat.succ_pos _, by dsimp only [d₂, unifStep2]; omega⟩
    have hP_pos : 1 ≤ P := by dsimp only [P]; nlinarith
    have hP_small : 16 * P ≤ unifScale k := by
      have h1 : 16 * P ≤ 64 * (k + 1) ^ 2 := by
        dsimp only [P]
        have := Nat.mul_le_mul hd₁.2 hd₂.2
        linarith [show 16 * (4 * d₁ * d₂) = 64 * (d₁ * d₂) by ring,
          show (k + 1) ^ 2 = (k + 1) * (k + 1) by ring]
      have h2 : 64 * (k + 1) ^ 2 ≤ unifScale k := by
        unfold unifScale
        have hlin : ∀ j : ℕ, 64 * (j + 1) ^ 2 ≤ 2 ^ (16 * (j + 1)) := by
          intro j; induction j with
          | zero => norm_num
          | succ j ih =>
            have hpow : 2 ^ (16 * (j + 1 + 1)) = 65536 * 2 ^ (16 * (j + 1)) := by
              rw [show 16 * (j + 1 + 1) = 16 + 16 * (j + 1) by ring, pow_add]; norm_num
            have hsq : 64 * (j + 1 + 1) ^ 2 ≤ 4 * (64 * (j + 1) ^ 2) := by
              have : 64 * (j + 1 + 1) ^ 2 + 64 * (3 * j ^ 2 + 4 * j) =
                  4 * (64 * (j + 1) ^ 2) := by ring
              omega
            calc 64 * (j + 1 + 1) ^ 2 ≤ 4 * (64 * (j + 1) ^ 2) := hsq
              _ ≤ 4 * 2 ^ (16 * (j + 1)) := Nat.mul_le_mul_left 4 ih
              _ ≤ 2 ^ (16 * (j + 1 + 1)) := by rw [hpow]; omega
        exact (hlin k).trans (Nat.pow_le_pow_right (by omega) (by omega))
      exact h1.trans h2
    let base := (Finset.range P).filter fun r => (r / d₁) % 2 = 1 ∧ (r / d₂) % 2 = 1
    have hbase : d₁ * d₂ ≤ base.card := card_double_odd_period d₁ d₂ hd₁.1 hd₂.1
    let t₀ := unifScale k / P + 1
    let cnt := unifScale k / P - 1
    have hcnt_P : unifScale k ≤ 2 * (cnt * P) := by
      have hq : 16 ≤ unifScale k / P := (Nat.le_div_iff_mul_le hP_pos).mpr (by linarith)
      have hdm := Nat.div_add_mod (unifScale k) P
      have hml := Nat.mod_lt (unifScale k) hP_pos
      have hsub : cnt * P = P * (unifScale k / P) - P := by
        dsimp only [cnt]; rw [Nat.sub_mul, one_mul, Nat.mul_comm]
      omega
    have hinj_tile : cnt * base.card ≤ (unifEk k).card := by
      let f : ℕ × ℕ → ℕ := fun p => (t₀ + p.1) * P + p.2
      have hsub : (Finset.range cnt ×ˢ base).image f ⊆ unifEk k := fun n hn => by
        rcases Finset.mem_image.mp hn with ⟨⟨u, r⟩, hmem, rfl⟩
        rcases Finset.mem_product.mp hmem with ⟨hur, hrb⟩
        rcases Finset.mem_filter.mp hrb with ⟨hrr, hr1, hr2⟩
        have hu := Finset.mem_range.mp hur
        have hr := Finset.mem_range.mp hrr
        have hlo : unifScale k ≤ f (u, r) := by
          have h1 : unifScale k < t₀ * P := by
            dsimp only [t₀]; rw [add_mul, one_mul, Nat.mul_comm]
            have := Nat.div_add_mod (unifScale k) P; have := Nat.mod_lt (unifScale k) hP_pos; omega
          have h2 : t₀ * P ≤ (t₀ + u) * P := Nat.mul_le_mul_right P (by omega)
          dsimp only [f]; omega
        have hhi : f (u, r) < 2 * unifScale k := by
          have h1 : t₀ + u + 1 ≤ 2 * (unifScale k / P) := by
            have : 16 ≤ unifScale k / P := (Nat.le_div_iff_mul_le hP_pos).mpr (by linarith)
            dsimp only [t₀, cnt] at *; omega
          calc f (u, r) < (t₀ + u + 1) * P := by
                dsimp only [f]; rw [show (t₀ + u + 1) * P = (t₀ + u) * P + P by ring]
                exact Nat.add_lt_add_left hr _
            _ ≤ 2 * (unifScale k / P) * P := Nat.mul_le_mul_right P h1
            _ = 2 * (unifScale k / P * P) := by ring
            _ ≤ 2 * unifScale k := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo, hhi⟩, ?_, ?_⟩
        · dsimp only [f, P]
          rw [show (t₀ + u) * (4 * d₁ * d₂) + r = r + (2 * ((t₀ + u) * 2 * d₂)) * d₁ by ring,
            Nat.add_mul_div_right _ _ hd₁.1, Nat.add_mul_mod_self_left]; exact hr1
        · dsimp only [f, P]
          rw [show (t₀ + u) * (4 * d₁ * d₂) + r = r + (2 * ((t₀ + u) * 2 * d₁)) * d₂ by ring,
            Nat.add_mul_div_right _ _ hd₂.1, Nat.add_mul_mod_self_left]; exact hr2
      let prodSet : Finset (ℕ × ℕ) := Finset.range cnt ×ˢ base
      have hinj : Set.InjOn f (prodSet : Set (ℕ × ℕ)) := by
        rintro ⟨u₁, r₁⟩ h1 ⟨u₂, r₂⟩ h2 heq
        have h1' : (u₁, r₁) ∈ prodSet := Finset.mem_coe.mp h1
        have h2' : (u₂, r₂) ∈ prodSet := Finset.mem_coe.mp h2
        have hr₁ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1').2).1
        have hr₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2').2).1
        dsimp only [f] at heq
        have hreq : r₁ = r₂ := by
          have := congrArg (· % P) heq
          simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] using this
        subst hreq
        have hueq : u₁ = u₂ := by
          have := Nat.eq_of_mul_eq_mul_right hP_pos (Nat.add_right_cancel heq); omega
        subst hueq; rfl
      calc cnt * base.card = prodSet.card := by simp [prodSet]
        _ = (prodSet.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (unifEk k).card := Finset.card_le_card hsub
    have h8 : unifScale k ≤ 8 * (cnt * base.card) := by
      have h1 : cnt * P = 4 * (cnt * (d₁ * d₂)) := by dsimp only [P]; ring
      have h2 : cnt * (d₁ * d₂) ≤ cnt * base.card := Nat.mul_le_mul_left cnt hbase
      omega
    omega
  obtain ⟨c1, c3, hc1_pos, hc3_pos, hc3_8, hc1_le3, hc1_132, hc1_15, hc3_pow, _⟩ :
      ∃ c1 c3 : ℕ, 0 < c1 ∧ 0 < c3 ∧ c3 = 8 * c1 ∧ c1 ≤ c3 ∧
        2 ^ (2 * 64 + 4) ≤ c1 ∧ 2 ^ 15 ≤ c1 ∧ c3 = 2 ^ unifExp3 ∧
        (c3 : ℝ) = (2 : ℝ) ^ unifExp3 :=
    ⟨2 ^ unifExp, 2 ^ unifExp3, Nat.two_pow_pos _, Nat.two_pow_pos _,
      by rw [show unifExp3 = unifExp + 3 by rfl, pow_add]; ring,
      Nat.pow_le_pow_right (by omega) (by unfold unifExp unifExp3; omega),
      Nat.pow_le_pow_right (by omega) (by unfold unifExp; omega),
      Nat.pow_le_pow_right (by omega) (by unfold unifExp; omega),
      rfl, by push_cast; rfl⟩
  have hex_Z : ∀ k : ℕ, ∃ Z : Finset ℕ, Z ⊆ unifEk k ∧
      ∀ P Q : Finset ℕ, P ⊆ Finset.range (2 * unifScale k) →
        Q ⊆ Finset.range (2 * unifScale k) →
        P.card ≤ unifScale k / c1 → Q.card ≤ unifScale k / c1 →
        unifScale k / c1 < (symmDiff Z (finSumset P Q ∩ unifEk k)).card := fun k => by
    have hN10 : 1024 ≤ unifScale k := by
      unfold unifScale
      exact le_trans (by norm_num : 1024 ≤ 2 ^ 10)
        (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ 256 * (k + 1)))
    have hrU : unifScale k / c1 ≤ 2 * unifScale k / 2 ^ (2 * 64 + 4) := by
      exact (Nat.div_le_div_left hc1_132 (Nat.two_pow_pos _)).trans
        (Nat.div_le_div_right (Nat.le_mul_of_pos_left _ (by omega)))
    have hrK : unifScale k / c1 ≤ (unifEk k).card / 2 ^ (2 * 4 + 4) := by
      have h15 : 8 * 2 ^ (2 * 4 + 4) = 2 ^ 15 := by norm_num
      have h1 : unifScale k / c1 * (8 * 2 ^ (2 * 4 + 4)) ≤ unifScale k := by
        rw [h15]; exact (Nat.mul_le_mul_left _ hc1_15).trans (Nat.div_mul_le_self _ _)
      have hdvd : 8 ∣ unifScale k := ⟨2 ^ (256 * (k + 1) - 3), by
        unfold unifScale
        have he : 256 * (k + 1) = 3 + (256 * (k + 1) - 3) := by omega
        conv_lhs => rw [he, pow_add]
        norm_num⟩
      have hr8 : unifScale k / c1 * 2 ^ (2 * 4 + 4) ≤ unifScale k / 8 :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by
          calc unifScale k / c1 * 2 ^ (2 * 4 + 4) * 8
              = unifScale k / c1 * (8 * 2 ^ (2 * 4 + 4)) := by ring
            _ ≤ unifScale k := h1)
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (hr8.trans (hunifEk_card k))
    exact exists_unif_rigid_subset (unifScale k) (unifScale k / c1)
      hN10 (unifEk k) (hunifEk_card k) hrU hrK
  obtain ⟨Zk, hZk_spec⟩ : ∃ f : ℕ → Finset ℕ, ∀ k, f k ⊆ unifEk k ∧
      ∀ P Q : Finset ℕ, P ⊆ Finset.range (2 * unifScale k) →
        Q ⊆ Finset.range (2 * unifScale k) →
        P.card ≤ unifScale k / c1 → Q.card ≤ unifScale k / c1 →
        unifScale k / c1 < (symmDiff (f k) (finSumset P Q ∩ unifEk k)).card :=
    ⟨fun k => Classical.choose (hex_Z k), fun k => Classical.choose_spec (hex_Z k)⟩
  exact ⟨c1, c3, Zk, hc1_pos, hc3_pos, hc3_8, hc1_le3, hc3_pow, hZk_spec⟩

open scoped Classical in
/-- The uniform upper-density irreducibility core `Σ_unif(Z)` is nonempty: there exists a subset
`A ⊆ ℕ` with `limsup_{n → ∞} |symmDiff A (B + C) ∩ [0, n]| / (n + 1) ≥ 2^{-145}` uniformly for
every pair of subsets `B, C ⊆ ℕ` with `|B|, |C| ≥ 2`. -/
theorem uniformIrreducibles_nonempty :
    (CantorFamily UniformSumsetIrreducibles).Nonempty := by
  obtain ⟨c1, c3, Zk, hc1_pos, hc3_pos, hc3_8, hc1_le3, hc3_pow, hZk_spec⟩ :=
    exists_unif_blocks
  let A : Set ℕ := ⋃ k : ℕ, (Zk k : Set ℕ)
  let xA : ℕ → Bool := fun n => decide (n ∈ A)
  have hxA : {n : ℕ | xA n = true} = A := by ext n; simp [xA]
  refine ⟨xA, ?_⟩
  change {n : ℕ | xA n = true} ∈ UniformSumsetIrreducibles
  rw [hxA]
  have hc3_rpos : (0 : ℝ) < (c3 : ℝ) := Nat.cast_pos.mpr hc3_pos
  refine ⟨1 / (4 * (c3 : ℝ)), by positivity, fun B C hB hC N₀ => ?_⟩
  have hord2 : ∀ {X : Set ℕ}, HasAtLeastTwo X → ∃ u ∈ X, ∃ v ∈ X, u < v := by
    rintro X ⟨a, ha, b, hb, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, ha, b, hb, h⟩
    · exact ⟨b, hb, a, ha, h⟩
  rcases hord2 hB with ⟨b₁, hb₁, b₂, hb₂, hblt⟩
  rcases hord2 hC with ⟨c₁, hc₁, c₂, hc₂, hclt⟩
  let d₁ := b₂ - b₁
  let d₂ := c₂ - c₁
  obtain ⟨k, hk_ge, hst1, hst2⟩ :
      ∃ k : ℕ, N₀ + b₂ + c₂ + 1 ≤ k ∧ unifStep1 k = d₁ ∧ unifStep2 k = d₂ :=
    ⟨Nat.pair (Nat.pair (d₁ - 1) (d₂ - 1)) (N₀ + b₂ + c₂ + 1),
      Nat.right_le_pair _ _, by simp [unifStep1]; omega, by simp [unifStep2]; omega⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = unifScale k := ⟨unifScale k, rfl⟩
  have hNprev : 2 * unifScale (k - 1) ≤ N / c3 := by
    refine (Nat.le_div_iff_mul_le hc3_pos).mpr ?_
    rw [hc3_pow, hN_eq]; unfold unifScale
    calc 2 * 2 ^ (256 * (k - 1 + 1)) * 2 ^ unifExp3
        = 2 ^ (256 * k + 144) := by
          rw [show k - 1 + 1 = k by omega, show (2 : ℕ) * 2 ^ (256 * k) = 2 ^ (256 * k + 1) by
            rw [pow_succ]; ring, ← pow_add]; rfl
      _ ≤ 2 ^ (256 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hbc_small : b₂ + c₂ + 1 ≤ N / c3 := by
    refine (Nat.le_div_iff_mul_le hc3_pos).mpr ?_
    rw [hc3_pow]
    calc (b₂ + c₂ + 1) * 2 ^ unifExp3
        ≤ k * 2 ^ unifExp3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ k * 2 ^ unifExp3 :=
          Nat.mul_le_mul_right _ (le_of_lt Nat.lt_two_pow_self)
      _ = 2 ^ (k + unifExp3) := by rw [← pow_add]
      _ ≤ N := by
        rw [hN_eq]; unfold unifScale
        exact Nat.pow_le_pow_right (by omega) (by unfold unifExp3; omega)
  clear hc3_pow
  have hA_gap : ∀ n, 2 * unifScale (k - 1) ≤ n → n < N → n ∉ A := by
    intro n hlo hhi hnA
    rcases Set.mem_iUnion.mp hnA with ⟨j, hj⟩
    have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp ((hZk_spec j).1 hj)).1
    by_cases hjk : j < k
    · have : 2 * unifScale j ≤ 2 * unifScale (k - 1) :=
        Nat.mul_le_mul_left 2 (unifScale_mono (by omega))
      omega
    · have : N ≤ unifScale j := by rw [hN_eq]; exact unifScale_mono (by omega)
      omega
  have hA_mid : ∀ n, N ≤ n → n < 2 * N → (n ∈ A ↔ n ∈ Zk k) := by
    intro n hlo hhi
    refine ⟨fun hnA => ?_, fun hZ => Set.mem_iUnion.mpr ⟨k, hZ⟩⟩
    rcases Set.mem_iUnion.mp hnA with ⟨j, hj⟩
    by_cases hjk : j = k
    · rwa [hjk] at hj
    · exfalso
      have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp ((hZk_spec j).1 hj)).1
      rcases lt_or_gt_of_ne hjk with h | h
      · have : 2 * unifScale j ≤ N := by
          rw [hN_eq]; unfold unifScale
          calc 2 * 2 ^ (256 * (j + 1)) = 2 ^ (256 * (j + 1) + 1) := by rw [pow_succ]; ring
            _ ≤ 2 ^ (256 * (k + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have : 2 * N ≤ unifScale j := by
          calc 2 * N = 2 ^ (256 * (k + 1) + 1) := by
                rw [hN_eq]; unfold unifScale; rw [pow_succ]; ring
            _ ≤ 2 ^ (256 * (j + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
  -- Prove `(symmDiff A (Sumset B C) ∩ Set.Iic (2 * N)).ncard > N / c3`!
  refine ⟨2 * N, by
    have : k < N := lt_of_lt_of_le Nat.lt_two_pow_self
      (by rw [hN_eq]; unfold unifScale; exact Nat.pow_le_pow_right (by omega) (by omega))
    omega, ?_⟩
  suffices hD_gt : N / c3 < (symmDiff A (Sumset B C) ∩ Set.Iic (2 * N)).ncard by
    have hnat : 1 ≤ N / c3 := by have := hbc_small; omega
    have h1 : (N : ℝ) / (c3 : ℝ) ≤
        ((symmDiff A (Sumset B C) ∩ Set.Iic (2 * N)).ncard : ℝ) := by
      have hc3r : (0 : ℝ) < (c3 : ℝ) := Nat.cast_pos.mpr hc3_pos
      rw [div_le_iff₀ (by positivity)]
      have hdm := Nat.div_add_mod N c3
      have hml := Nat.mod_lt N hc3_pos
      have hle : N ≤ (N / c3 + 1) * c3 := by rw [add_mul, one_mul, mul_comm]; omega
      exact_mod_cast hle.trans (Nat.mul_le_mul_right _ hD_gt)
    have h2 : (1 / (4 * (c3 : ℝ))) * (((2 * N : ℕ) : ℝ) + 1) ≤
        (N : ℝ) / (c3 : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (hN_eq ▸ unifScale_pos k : 1 ≤ N)
      have hp3 : (0 : ℝ) < (c3 : ℝ) := Nat.cast_pos.mpr hc3_pos
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hp3]
      have hcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rw [hcast]
      have h3N : (2 * (N : ℝ) + 1) ≤ 4 * (N : ℝ) := by linarith
      calc (2 * (N : ℝ) + 1) * (c3 : ℝ)
          ≤ (4 * (N : ℝ)) * (c3 : ℝ) := mul_le_mul_of_nonneg_right h3N (le_of_lt hp3)
        _ = (N : ℝ) * (4 * (c3 : ℝ)) := by ring
    exact h2.trans h1
  by_contra hD_le
  push Not at hD_le
  -- Bound `|X ∩ [0, 2 N)|` for both `(B, c₁, c₂, d₂)` and `(C, b₁, b₂, d₁)`.
  have hfac_small : ∀ (X Y : Set ℕ) (y₁ y₂ : ℕ),
      y₁ ∈ Y → y₂ ∈ Y → y₁ < y₂ → y₂ ≤ N / c3 →
      Sumset X Y = Sumset B C →
      (∀ n ∈ Zk k, (n / (y₂ - y₁)) % 2 = 1) →
      ((Finset.range (2 * N)).filter (· ∈ X)).card ≤ N / c1 := by
    intro X Y y₁ y₂ hy₁ hy₂ hylt hy₂s hsumXY hoddZ
    set Dset := (Finset.range (2 * N + 1)).filter (· ∈ symmDiff A (Sumset X Y))
    have hDc : Dset.card ≤ N / c3 := by
      rw [← ncard_inter_Iic_eq_card_filter, hsumXY]; exact hD_le
    let F := (Finset.range (2 * N)).filter (· ∈ X)
    let F1 := F.filter fun u => u < 2 * unifScale (k - 1)
    let F2 := F.filter fun u => 2 * unifScale (k - 1) ≤ u ∧ u + y₁ < N
    let F3 := F.filter fun u => N ≤ u + y₁ ∧ u + y₂ < 2 * N
    let F4 := F.filter fun u => 2 * N ≤ u + y₂
    have hsubF : F ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := fun u hu => by
      simp only [F1, F2, F3, F4, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : u < 2 * unifScale (k - 1)
      · exact Or.inl (Or.inl (Or.inl ⟨hu, h1⟩))
      · by_cases h2 : u + y₁ < N
        · exact Or.inl (Or.inl (Or.inr ⟨hu, by omega, h2⟩))
        · by_cases h3 : u + y₂ < 2 * N
          · exact Or.inl (Or.inr ⟨hu, by omega, h3⟩)
          · exact Or.inr ⟨hu, by omega⟩
    have hc1 : F1.card ≤ 2 * unifScale (k - 1) :=
      (Finset.card_le_card fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2).trans
        (by simp)
    have hc2 : F2.card ≤ Dset.card :=
      Finset.card_le_card_of_injOn (fun u => u + y₁) (fun u hu => by
        rcases Finset.mem_filter.mp hu with ⟨huF, hlo, hhi⟩
        dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          Or.inr ⟨⟨u, (Finset.mem_filter.mp huF).2, y₁, hy₁, rfl⟩,
            hA_gap (u + y₁) (by omega) hhi⟩⟩)
        (fun _ _ _ _ h => Nat.add_right_cancel h)
    have hc3 : F3.card ≤ 2 * Dset.card := by
      let F3a := F3.filter fun u => u + y₁ ∉ A
      let F3b := F3.filter fun u => u + y₁ ∈ A
      have h3u : F3 ⊆ F3a ∪ F3b := fun u hu => by
        by_cases h : u + y₁ ∈ A
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h⟩)
      have h3a : F3a.card ≤ Dset.card :=
        Finset.card_le_card_of_injOn (fun u => u + y₁) (fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨hu3, hnA⟩
          rcases Finset.mem_filter.mp hu3 with ⟨huF, _, hhi⟩
          dsimp only
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            Or.inr ⟨⟨u, (Finset.mem_filter.mp huF).2, y₁, hy₁, rfl⟩, hnA⟩⟩)
          (fun _ _ _ _ h => Nat.add_right_cancel h)
      have h3b : F3b.card ≤ Dset.card :=
        Finset.card_le_card_of_injOn (fun u => u + y₂) (fun u hu => by
          rcases Finset.mem_filter.mp hu with ⟨hu3, hy1A⟩
          rcases Finset.mem_filter.mp hu3 with ⟨huF, hlo, hhi⟩
          dsimp only
          have hz1 : u + y₁ ∈ Zk k := (hA_mid (u + y₁) hlo (by omega)).mp hy1A
          have ho1 := hoddZ (u + y₁) hz1
          have hnA2 : u + y₂ ∉ A := fun hy2A => by
            have ho2 := hoddZ (u + y₂) ((hA_mid (u + y₂) (by omega) hhi).mp hy2A)
            rw [show u + y₂ = (u + y₁) + 1 * (y₂ - y₁) by omega,
              Nat.add_mul_div_right _ _ (by omega)] at ho2
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
            Or.inr ⟨⟨u, (Finset.mem_filter.mp huF).2, y₂, hy₂, rfl⟩, hnA2⟩⟩)
          (fun _ _ _ _ h => Nat.add_right_cancel h)
      have := (Finset.card_le_card h3u).trans (Finset.card_union_le F3a F3b); omega
    have hc4 : F4.card ≤ y₂ := by
      have h4s : F4 ⊆ Finset.Ico (2 * N - y₂) (2 * N) := fun u hu =>
        Finset.mem_Ico.mpr ⟨Nat.sub_le_of_le_add (Finset.mem_filter.mp hu).2,
          Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1⟩
      exact (Finset.card_le_card h4s).trans (by rw [Nat.card_Ico]; omega)
    have htot : F.card ≤ 5 * (N / c3) := by
      have u1 := (Finset.card_le_card hsubF).trans (Finset.card_union_le _ _)
      have u2 := Finset.card_union_le (F1 ∪ F2) F3
      have u3 := Finset.card_union_le F1 F2
      omega
    have h8 : 8 * (N / c3) ≤ N / c1 := by
      refine (Nat.le_div_iff_mul_le hc1_pos).mpr ?_
      calc 8 * (N / c3) * c1 = (N / c3) * c3 := by rw [hc3_8]; ring
        _ ≤ N := Nat.div_mul_le_self _ _
    exact htot.trans ((Nat.mul_le_mul_right _ (by omega : 5 ≤ 8)).trans h8)
  rcases hZk_spec k with ⟨hZk_sub, hZk_rig⟩
  let P := (Finset.range (2 * N)).filter (· ∈ B)
  let Q := (Finset.range (2 * N)).filter (· ∈ C)
  have hPc : P.card ≤ N / c1 := hfac_small B C c₁ c₂ hc₁ hc₂ hclt (by omega) rfl
    fun n hn => by
      have := (Finset.mem_filter.mp (hZk_sub hn)).2.2; rwa [hst2] at this
  have hcomm : Sumset C B = Sumset B C := by
    ext m; constructor <;> (rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, Nat.add_comm v u⟩)
  have hQc : Q.card ≤ N / c1 := hfac_small C B b₁ b₂ hb₁ hb₂ hblt (by omega) hcomm
    fun n hn => by
      have := (Finset.mem_filter.mp (hZk_sub hn)).2.1; rwa [hst1] at this
  have hrig : N / c1 < (symmDiff (Zk k) (finSumset P Q ∩ unifEk k)).card := by
    rw [hN_eq] at hPc hQc ⊢
    exact hZk_rig P Q (hN_eq ▸ Finset.filter_subset _ _) (hN_eq ▸ Finset.filter_subset _ _) hPc hQc
  have hsym_le : (symmDiff (Zk k) (finSumset P Q ∩ unifEk k)).card ≤
      (symmDiff A (Sumset B C) ∩ Set.Iic (2 * N)).ncard := by
    rw [ncard_inter_Iic_eq_card_filter]
    refine Finset.card_le_card fun n hn => ?_
    have h3 := Finset.mem_symmDiff.mp hn
    have hnE : n ∈ unifEk k := by
      rcases h3 with ⟨hz, _⟩ | ⟨hi, _⟩
      · exact hZk_sub hz
      · exact (Finset.mem_inter.mp hi).2
    rcases Finset.mem_Ico.mp (Finset.mem_filter.mp hnE).1 with ⟨hlo, hhi⟩
    rw [← hN_eq] at hlo hhi
    have h1 := hA_mid n hlo hhi
    have h2 : n ∈ Sumset B C ↔ n ∈ finSumset P Q := by
      rw [mem_finSumset]
      exact ⟨fun ⟨b, hb, c, hc, hbc⟩ =>
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩,
          c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hc⟩, hbc⟩,
        fun ⟨b, hb, c, hc, hbc⟩ =>
          ⟨b, (Finset.mem_filter.mp hb).2, c, (Finset.mem_filter.mp hc).2, hbc⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt hhi), ?_⟩
    rcases h3 with ⟨hz, hni⟩ | ⟨hi, hnz⟩
    · exact Or.inl ⟨h1.mpr hz, fun hs => hni (Finset.mem_inter.mpr ⟨h2.mp hs, hnE⟩)⟩
    · exact Or.inr ⟨h2.mpr (Finset.mem_inter.mp hi).1, fun ha => hnz (h1.mp ha)⟩
  have hdiv : N / c3 ≤ N / c1 := Nat.div_le_div_left hc1_le3 hc1_pos
  exact Nat.lt_irrefl _ (lt_of_lt_of_le (lt_of_le_of_lt hdiv hrig) (hsym_le.trans hD_le))

/-- Sharp two-sided Borel sandwich around `Σ(Z)` in Cantor space `{0, 1}^ℕ`:
`∅ ⊂ Σ_unif(Z) ⊂ Σ(Z) ⊂ Σ_fin(Z) ⊂ {0, 1}^ℕ`, where `Σ_unif(Z)` (`G_{δσ}`) and `Σ_fin(Z)`
(`Π^0_4`) are Borel, whereas `Σ(Z)` (`Π^1_1`-complete) and both intermediate layers
`Σ(Z) \ Σ_unif(Z)` and `Σ_fin(Z) \ Σ(Z)` are non-Borel. -/
theorem borel_sandwich_asymptoticIrreducibles :
    let S_unif := CantorFamily UniformSumsetIrreducibles
    let S_full := CantorFamily (SumsetIrreducibles AsymptoticDensityZero)
    let S_fin := CantorFamily (FiniteFactorIrreducibles AsymptoticDensityZero)
    ∅ ⊂ S_unif ∧
    S_unif ⊂ S_full ∧
    S_full ⊂ S_fin ∧
    S_fin ⊂ Set.univ ∧
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) S_unif ∧
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) S_full ∧
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) S_fin ∧
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) (S_full \ S_unif) ∧
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) (S_fin \ S_full) := by
  let _ : MeasurableSpace (ℕ → Bool) := borel (ℕ → Bool)
  intro S_unif S_full S_fin
  have hbu : MeasurableSet S_unif := uniformIrreducibles_borel
  have hnb : ¬ MeasurableSet S_full := arxiv_2611_21418
  have hbf : MeasurableSet S_fin := finiteFactorIrreducibles_borel
  have hsub1 : S_unif ⊆ S_full := by
    intro x ⟨ε, hε, hall⟩ B C hB hC hD
    have hD' := (mem_asymptoticDensityZero_iff_div_succ _).mp hD
    rcases (Metric.tendsto_atTop.mp hD') ε hε with ⟨N₀, hN₀⟩
    rcases hall B C hB hC N₀ with ⟨n, hn, hge⟩
    have hlt := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hlt
    linarith
  have hsub2 : S_full ⊆ S_fin := fun _ hx B C hB hC _ => hx B C hB hC
  have hne_univ : S_fin ≠ Set.univ := by
    intro heq
    have hmem : (fun _ : ℕ => false) ∈ S_fin := heq ▸ Set.mem_univ _
    have h0 : ({n : ℕ | (false : Bool) = true} : Set ℕ) = ∅ := by ext n; simp
    let F : Set ℕ := ({0, 1} : Finset ℕ)
    have h2 : HasAtLeastTwo F := ⟨0, by simp [F], 1, by simp [F], by omega⟩
    have hfin : (symmDiff (∅ : Set ℕ) (Sumset F F)).Finite := by
      have hsd : symmDiff (∅ : Set ℕ) (Sumset F F) = Sumset F F := bot_symmDiff _
      rw [hsd]
      exact (finSumset {0, 1} {0, 1}).finite_toSet.subset fun _ ⟨b, hb, c, hc, hbc⟩ =>
        Finset.mem_coe.mpr (mem_finSumset.mpr ⟨b, hb, c, hc, hbc⟩)
    have hzw : symmDiff (∅ : Set ℕ) (Sumset F F) ∈ AsymptoticDensityZero := by
      rw [← weightedDensityZero_one_eq]
      exact finite_mem_weightedDensityZero isWeightSequence_one hfin
    change {n : ℕ | (false : Bool) = true} ∈ FiniteFactorIrreducibles AsymptoticDensityZero at hmem
    rw [h0] at hmem
    exact hmem F F h2 h2 (Or.inl (Finset.finite_toSet _)) hzw
  refine ⟨ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _,
      (Set.nonempty_iff_ne_empty.mp uniformIrreducibles_nonempty).symm⟩,
    lt_of_le_of_ne hsub1 (fun h => hnb (h ▸ hbu)),
    lt_of_le_of_ne hsub2 (fun h => hnb (h.symm ▸ hbf)),
    lt_of_le_of_ne (Set.subset_univ _) hne_univ,
    hbu, hnb, hbf,
    fun hm => hnb (by
      have : S_full \ S_unif ∪ S_unif = S_full := Set.sdiff_union_of_subset hsub1
      exact this ▸ hm.union hbu),
    fun hm => hnb (by
      have : S_fin \ (S_fin \ S_full) = S_full := Set.sdiff_sdiff_cancel_left hsub2
      exact this ▸ hbf.diff hm)⟩

end Arxiv261121418

end
