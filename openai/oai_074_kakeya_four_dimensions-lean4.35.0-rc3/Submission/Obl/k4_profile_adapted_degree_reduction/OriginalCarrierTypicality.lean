import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalObservationCarriers
import Submission.Obl.k4_profile_adapted_degree_reduction.FixedCellTypicality
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryPruning

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory

noncomputable section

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

/-- Simultaneous fixed-cell typicality on the GENUINE full observed
carriers. The original deep-menu multiplicity pays the entire cut; the
number of current atlas labels and the choice of their partitions do not.
Every whole touching packet is contained in its carrier, but its spatial
and potential-bin enclosure must still be proved separately. -/
theorem AtlasData.Valid.original_carrier_typicality
    {I : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 ≤ Nk) {iFine : ℕ} (hideep : d.i < iFine)
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    (μ : Fin W → Measure Ev) [∀ w, IsFiniteMeasure (μ w)] (weight : Fin W → ENNReal)
    (state : Fin d.C₂ → Ev → I) (hstate : ∀ a, Measurable (state a))
    (badFine : Fin W → Set Ev) (hbadFine : ∀ w, MeasurableSet (badFine w)) :
    let Carrier := d.originalObservedCarrier lev γ F B (δ Nk (r iFine)) iFine
    ∃ bad : Fin W → Set Ev, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,weight w*μ w (bad w)) ≤
        (2*(⌈κ*Nk^α⌉₊ : ENNReal))*(∑ w,weight w*μ w (badFine w)) ∧
      ∀ a p, p ∈ Carrier a → p ∉ bad (γ (d.Χ a)) →
        (μ (γ (d.Χ a))).restrict (Carrier a) ((state a) ⁻¹' {state a p}) ≤
          2*(μ (γ (d.Χ a))).restrict (Carrier a) (((state a) ⁻¹' {state a p}) \ badFine (γ (d.Χ a))) := by
  classical
  dsimp only
  let world a := γ (d.Χ a)
  let Carrier := d.originalObservedCarrier lev γ F B (δ Nk (r iFine)) iFine
  let μa a := (μ (world a)).restrict (Carrier a)
  have hCarrier a : MeasurableSet (Carrier a) := original_observed_carrier_measurable hpath _ iFine a
  have hdata a := exists_fixed_cell_typicality (μa a) (state a) (hstate a) (badFine (world a)) (hbadFine _)
  choose keep hkeep hkeepSub hloss hcell using hdata
  let omitted a := Carrier a ∩ (keep a)ᶜ
  have hOm a : MeasurableSet (omitted a) := (hCarrier a).inter (hkeep a).compl
  have hlocal a : μ (world a) (omitted a) ≤ 2*μ (world a) (Carrier a ∩ badFine (world a)) := by
    have hh := hloss a
    simpa only [μa,Measure.restrict_apply (hkeep a).compl,Measure.restrict_apply (hbadFine _),
      omitted,inter_comm] using hh
  let bad := worldOmission world omitted
  have hbudget : (∑ w,weight w*μ w (bad w)) ≤
      (2*(⌈κ*Nk^α⌉₊ : ENNReal))*(∑ w,weight w*μ w (badFine w)) := by
    calc
      _ ≤ ∑ a,weight (world a)*μ (world a) (omitted a) := worldOmission_mass μ weight world omitted
      _ ≤ ∑ a,weight (world a)*(2*μ (world a) (Carrier a ∩ badFine (world a))) :=
        Finset.sum_le_sum (fun a _ => mul_le_mul' le_rfl (hlocal a))
      _ = 2*(∑ a,weight (world a)*μ (world a) (Carrier a ∩ badFine (world a))) := by
        simp only [← Finset.mul_sum,mul_left_comm (weight _)]
      _ ≤ 2*((⌈κ*Nk^α⌉₊ : ENNReal)*(∑ w,weight w*μ w (badFine w))) :=
        mul_le_mul' le_rfl (hd.original_observed_carrier_overlap hpath hN hideep hdeep μ weight badFine hbadFine)
      _ = _ := by rw [mul_assoc]
  refine ⟨bad,worldOmission_measurable world omitted hOm,hbudget,?_⟩
  intro a p hp hnot
  have hpKeep : p ∈ keep a := by
    by_contra hn
    exact hnot ⟨a,rfl,hp,hn⟩
  exact hcell a p hpKeep

end
end Submission.Obl.k4_profile_adapted_degree_reduction
