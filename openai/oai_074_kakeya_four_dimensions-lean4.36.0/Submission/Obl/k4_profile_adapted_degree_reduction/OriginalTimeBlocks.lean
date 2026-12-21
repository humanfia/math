import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasData
import Submission.Obl.k4_scalar_angular_pair_agreement.Dyadic

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split (I)

noncomputable section

/-- Positive original product mass in two nested-resolution dyadic blocks
forces containment of the WHOLE fine block. Endpoint coincidences have zero
original mass and cannot supply the source floor. -/
theorem dyadic_block_contained_of_positive_source {X : Type*} [MeasurableSpace X]
    (ν : Measure X) {Source : Set (X × ℝ)} {Ta Tb : ℕ}
    (ja : Fin (2^Ta)) (jb : Fin (2^Tb)) (hT : Ta ≤ Tb)
    (hmass : (ν.prod volume) Source ≠ 0)
    (ha : ∀ p ∈ Source, p.2 ∈ I Ta ja) (hb : ∀ p ∈ Source, p.2 ∈ I Tb jb) :
    I Tb jb ⊆ I Ta ja := by
  obtain ⟨ancestor, hsub⟩ := Submission.Obl.k4_scalar_angular_pair_agreement.exists_coarse hT jb
  by_cases heq : ancestor = ja
  · simpa only [heq] using hsub
  · exfalso
    apply hmass
    apply measure_mono_null (t := (univ : Set X) ×ˢ (I Ta ancestor ∩ I Ta ja))
    · exact fun p hp => ⟨mem_univ _, hsub (hb p hp), ha p hp⟩
    · rw [Measure.prod_prod,
        Submission.Obl.k4_scalar_angular_pair_agreement.volume_I_inter Ta heq, mul_zero]

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- A dense original deep-packet source inherits the actual whole original
fit block of its coarse atlas label. No time interval is rebased. -/
theorem AtlasData.Valid.source_block_contained
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hα : 0 ≤ α)
    (hj : ∀ a, j (d.Χ a) < 2^T d.i)
    (a : Fin d.C₂) (b : Fin C) (Source : Set Ev)
    (hSF : Source ⊆ d.F₂ a ∩ F b) (hmass : ((ν (γ b)).prod volume) Source ≠ 0)
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T (lev b)) :
    Icc ((j b : ℝ)/(2 : ℝ)^T (lev b)) (((j b : ℝ)+1)/(2 : ℝ)^T (lev b)) ⊆
      Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i) (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i) := by
  have hβ : 0 ≤ d.β := hd.2.2.2.1.le
  have htime : (2 : ℝ)^T d.i ≤ (2 : ℝ)^T (lev b) :=
    (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hN (by positivity))).trans hdeep
  have hT : T d.i ≤ T (lev b) := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp htime
  have hjb := (hpath.2.2.2.2.2.2.2 b).2.1
  have hca := (hd.2.2.2.2.2.2.2.2.1 a).2.1
  have hcb := (hpath.2.2.2.2.2.2.2 b).2.2
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hFa, _⟩ := hca
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hFb, _⟩ := hcb
  exact dyadic_block_contained_of_positive_source (ν (γ b)) ⟨j (d.Χ a), hj a⟩ ⟨j b, hjb⟩ hT hmass
    (fun p hp => (hFa p (hSF hp).1).2.2.1) (fun p hp => (hFb p (hSF hp).2).2.2.1)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
