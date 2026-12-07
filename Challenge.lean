module

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

namespace Arxiv261121418

open Filter Topology

def HasAtLeastTwo (S : Set ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, a ≠ b

def Sumset (B C : Set ℕ) : Set ℕ :=
  {n : ℕ | ∃ b ∈ B, ∃ c ∈ C, b + c = n}

def AsymptoticDensityZero : Set (Set ℕ) :=
  {A : Set ℕ |
    Tendsto (fun n : ℕ => ((A ∩ Set.Iic n).ncard : ℝ) / (n : ℝ)) atTop (nhds 0)}

def IsWeightSequence (w : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < w n) ∧ Antitone w ∧ ¬ Summable w

def WeightedDensityZero (w : ℕ → ℝ) : Set (Set ℕ) :=
  {A : Set ℕ |
    Tendsto
      (fun n : ℕ =>
        (∑ k ∈ Finset.range (n + 1), Set.indicator A w k) /
          (∑ k ∈ Finset.range (n + 1), w k))
      atTop (nhds 0)}

def LogarithmicDensityZero : Set (Set ℕ) :=
  WeightedDensityZero (fun n : ℕ => 1 / ((n : ℝ) + 1))

def SumsetIrreducibles (I : Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ |
    ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C →
      symmDiff A (Sumset B C) ∉ I}

def FiniteFactorIrreducibles (I : Set (Set ℕ)) : Set (Set ℕ) :=
  {A : Set ℕ |
    ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C → (B.Finite ∨ C.Finite) →
      symmDiff A (Sumset B C) ∉ I}

def UniformSumsetIrreducibles : Set (Set ℕ) :=
  {A : Set ℕ |
    ∃ ε : ℝ, 0 < ε ∧
      ∀ B C : Set ℕ, HasAtLeastTwo B → HasAtLeastTwo C →
        ∀ N₀ : ℕ, ∃ n ≥ N₀,
          ε * ((n : ℝ) + 1) ≤ ((symmDiff A (Sumset B C) ∩ Set.Iic n).ncard : ℝ)}

def CantorFamily (F : Set (Set ℕ)) : Set (ℕ → Bool) :=
  {x : ℕ → Bool | {n : ℕ | x n = true} ∈ F}

def IsNatTree (T : Set (List ℕ)) : Prop :=
  [] ∈ T ∧ ∀ u : List ℕ, ∀ a : ℕ, u ++ [a] ∈ T → u ∈ T

def HasInfiniteBranch (T : Set (List ℕ)) : Prop :=
  ∃ α : ℕ → ℕ, ∀ m : ℕ, 1 ≤ m → (List.range m).map α ∈ T

def NatTreeSpace : Type :=
  {T : List ℕ → Bool // IsNatTree {u : List ℕ | T u = true}}

instance : TopologicalSpace NatTreeSpace :=
  instTopologicalSpaceSubtype

instance : MeasurableSpace NatTreeSpace :=
  borel NatTreeSpace

def WellFoundedTrees : Set NatTreeSpace :=
  {T : NatTreeSpace | ¬ HasInfiniteBranch {u : List ℕ | T.1 u = true}}

def IsAnalyticSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ F : Set (X × (ℕ → ℕ)), IsClosed F ∧ S = {x : X | ∃ y : ℕ → ℕ, (x, y) ∈ F}

def IsCoanalyticSet {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsAnalyticSet Sᶜ

def IsCoanalyticComplete {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsCoanalyticSet S ∧
    ∀ P : Set (ℕ → ℕ), IsCoanalyticSet P →
      ∃ f : (ℕ → ℕ) → X, Continuous f ∧ f ⁻¹' S = P

theorem borel_cantor_eq_pi :
    borel (ℕ → Bool) = (inferInstance : MeasurableSpace (ℕ → Bool)) := by sorry

theorem mem_asymptoticDensityZero_iff_div_succ (A : Set ℕ) :
    A ∈ AsymptoticDensityZero ↔
      Tendsto (fun n : ℕ => ((A ∩ Set.Iic n).ncard : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) := by sorry

theorem isWeightSequence_one : IsWeightSequence (fun _ : ℕ => (1 : ℝ)) := by sorry

theorem isWeightSequence_harmonic :
    IsWeightSequence (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by sorry

theorem weightedDensityZero_one_eq :
    WeightedDensityZero (fun _ : ℕ => (1 : ℝ)) = AsymptoticDensityZero := by sorry

theorem wellFoundedTrees_not_borel :
    ¬ @MeasurableSet NatTreeSpace (borel NatTreeSpace) WellFoundedTrees := by sorry

theorem cantor_wadge_of_isCoanalyticComplete {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsCoanalyticComplete S) {Q : Set (ℕ → Bool)} (hQ : IsCoanalyticSet Q) :
    ∃ g : (ℕ → Bool) → X, Continuous g ∧ g ⁻¹' S = Q := by sorry

theorem weightedIrreducibles_isCoanalytic {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    IsCoanalyticSet (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) := by sorry

theorem weightedIrreducibles_wadge_wellFoundedTrees {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    ∃ Φ : NatTreeSpace → (ℕ → Bool),
      Continuous Φ ∧
        Φ ⁻¹' CantorFamily (SumsetIrreducibles (WeightedDensityZero w)) = WellFoundedTrees := by
  sorry

theorem weightedIrreducibles_coanalyticComplete {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    IsCoanalyticComplete (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) := by sorry

theorem weightedIrreducibles_not_analytic {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    ¬ IsAnalyticSet (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) := by sorry

theorem weightedIrreducibles_not_borel {w : ℕ → ℝ} (hw : IsWeightSequence w) :
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
        (CantorFamily (SumsetIrreducibles (WeightedDensityZero w))) := by sorry

theorem asymptoticIrreducibles_coanalyticComplete :
    IsCoanalyticComplete (CantorFamily (SumsetIrreducibles AsymptoticDensityZero)) := by sorry

theorem asymptoticIrreducibles_not_analytic :
    ¬ IsAnalyticSet (CantorFamily (SumsetIrreducibles AsymptoticDensityZero)) := by sorry

theorem arxiv_2611_21418 :
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
        {x : ℕ → Bool | {n : ℕ | x n = true} ∈ SumsetIrreducibles AsymptoticDensityZero} := by sorry

theorem logarithmicIrreducibles_coanalyticComplete :
    IsCoanalyticComplete (CantorFamily (SumsetIrreducibles LogarithmicDensityZero)) := by sorry

theorem logarithmicIrreducibles_not_analytic :
    ¬ IsAnalyticSet (CantorFamily (SumsetIrreducibles LogarithmicDensityZero)) := by sorry

theorem logarithmicIrreducibles_not_borel :
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
        (CantorFamily (SumsetIrreducibles LogarithmicDensityZero)) := by sorry

theorem weightedFiniteFactorIrreducibles_isPi04 {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (hstep : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * w n ≤ w (n + 1)) :
    ∃ U : ℕ → ℕ → ℕ → Set (ℕ → Bool),
      (∀ i r N, IsOpen (U i r N)) ∧
      CantorFamily (FiniteFactorIrreducibles (WeightedDensityZero w)) =
        ⋂ i : ℕ, ⋃ r : ℕ, ⋂ N : ℕ, U i r N := by sorry

theorem weightedFiniteFactorIrreducibles_borel {w : ℕ → ℝ} (hw : IsWeightSequence w)
    (hstep : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * w n ≤ w (n + 1)) :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
      (CantorFamily (FiniteFactorIrreducibles (WeightedDensityZero w))) := by sorry

theorem finiteFactorIrreducibles_borel :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
      (CantorFamily (FiniteFactorIrreducibles AsymptoticDensityZero)) := by sorry

theorem logarithmicFiniteFactorIrreducibles_borel :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool))
      (CantorFamily (FiniteFactorIrreducibles LogarithmicDensityZero)) := by sorry

theorem uniformIrreducibles_isGdeltaSigma :
    ∃ G : ℕ → Set (ℕ → Bool),
      (∀ k : ℕ, IsGδ (G k)) ∧
      CantorFamily UniformSumsetIrreducibles = ⋃ k : ℕ, G k := by sorry

theorem uniformIrreducibles_borel :
    @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) (CantorFamily UniformSumsetIrreducibles) := by
  sorry

theorem uniformIrreducibles_nonempty :
    (CantorFamily UniformSumsetIrreducibles).Nonempty := by sorry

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
    ¬ @MeasurableSet (ℕ → Bool) (borel (ℕ → Bool)) (S_fin \ S_full) := by sorry

end Arxiv261121418

end
