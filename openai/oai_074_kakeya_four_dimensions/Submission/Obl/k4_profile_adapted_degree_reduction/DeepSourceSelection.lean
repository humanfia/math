import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalLevelCover
import Submission.Obl.k4_profile_adapted_degree_reduction.BoundedMenuSelection
import Submission.Obl.k4_profile_adapted_degree_reduction.SourcePartition
import Submission.Obl.k4_clean_cover_graph_atlas.EntryBudgets

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1000000 in
/-- At any sufficiently deep original level, a dense selected source has an
atlas/packet pair dense relative to the FULL original packet prior.  The only
cost is the given deep-packet menu, never the total number of atlas labels. -/
theorem AtlasData.Valid.exists_dense_deep_pair
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w, ω w = 1)
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b = m - 1 ∧ γ b = w ∧ p ∈ F b})
    (iFine : ℕ) (hiFine : iFine < m) (hideep : d.i < iFine)
    (hdepth : (2 : ℝ)^T d.i * Nk^(d.β * L + |nw d.i| + 4 * α) ≤ (2 : ℝ)^T iFine)
    (U : Fin d.C₂ → Set Ev) (hUm : ∀ a, MeasurableSet (U a))
    (hUF : ∀ a, U a ⊆ d.F₂ a) (hUH : ∀ a, U a ⊆ H (γ (d.Χ a)))
    {density : ℝ} (hδ : 0 < density)
    (hmass : ENNReal.ofReal density ≤ d.sourceMass ω ν E γ U) :
    ∃ a : Fin d.C₂, ∃ b : Fin C, lev b = iFine ∧ γ (d.Χ a) = γ b ∧
      ENNReal.ofReal (ω (γ b)) ≠ 0 ∧ ν (γ b) (A b) ≠ 0 ∧
      MeasurableSet (U a ∩ F b) ∧ U a ∩ F b ⊆ d.F₂ a ∩ F b ∩ H (γ b) ∧
      ENNReal.ofReal (density / (2 * Nk^α)) *
        (ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹) * ν (γ b) (A b)) ≤
          ((ν (γ b)).prod volume) (U a ∩ F b) := by
  classical
  have hpath0 := hpath
  obtain ⟨_, _, _, _, _, _, hdisj, hcharts⟩ := hpath0
  let J := {b : Fin C // lev b = iFine}
  let menu (b : J) : Finset (Fin d.C₂) := Finset.univ.filter fun a =>
    γ (d.Χ a) = γ b.val ∧ (d.F₂ a ∩ F b.val).Nonempty
  let weight (b : J) := ENNReal.ofReal (ω (γ b.val))
  let prior (b : J) := ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹) * ν (γ b.val) (A b.val)
  let mass (a : Fin d.C₂) (b : J) : ENNReal :=
    if γ (d.Χ a) = γ b.val then ((ν (γ b.val)).prod volume) (U a ∩ F b.val) else 0
  have hmenu (b : J) : ((menu b).card : ℝ) ≤ Nk^α := by
    have hh := hd.2.2.2.2.2.2.2.2.2.1 b.val
      (by simpa only [b.property] using hideep) (by simpa only [b.property] using hdepth)
    have heq : (menu b : Set (Fin d.C₂)) =
        {a | γ (d.Χ a) = γ b.val ∧ (d.F₂ a ∩ F b.val).Nonempty} := by
      ext a
      simp only [menu, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    rwa [← heq, Set.ncard_coe_finset] at hh
  have hprior : ∑ b, weight b * prior b ≤ 1 := by
    exact Submission.Obl.k4_clean_cover_graph_atlas.normalized_level_assignment_budget
      lev j γ A ν ω hprob hω hωsum
      (fun b hb => by simpa only [hb] using (hcharts b).2.1)
      (fun b _ => (hcharts b).2.2.2.2.2.2.2.2.1)
      (fun b b' hb hb' hne hγ hj => hdisj b b' hne (hb.trans hb'.symm) hγ hj)
  have hcover (a : Fin d.C₂) : U a ⊆ ⋃ b : J,
      if γ (d.Χ a) = γ b.val then U a ∩ F b.val else ∅ := by
    intro p hp
    obtain ⟨b, hb, hw, hpb⟩ := original_level_cover hpath hH hiFine (hUH a hp)
    refine mem_iUnion.mpr ⟨⟨b, hb⟩, ?_⟩
    rw [ite_eq_left hw.symm]
    exact ⟨hp, hpb⟩
  have hmass' : ENNReal.ofReal density ≤ ∑ a, ∑ b, weight b * mass a b := by
    apply hmass.trans
    apply Finset.sum_le_sum
    intro a _
    calc
      ENNReal.ofReal (ω (γ (d.Χ a))) * originalLaw ν E (γ (d.Χ a)) (U a) ≤
          ENNReal.ofReal (ω (γ (d.Χ a))) * ((ν (γ (d.Χ a))).prod volume) (U a) :=
        mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
      _ ≤ ENNReal.ofReal (ω (γ (d.Χ a))) * ∑ b : J,
          ((ν (γ (d.Χ a))).prod volume)
            (if γ (d.Χ a) = γ b.val then U a ∩ F b.val else ∅) := by
        apply mul_le_mul' le_rfl
        exact (measure_mono (hcover a)).trans (measure_iUnion_fintype_le _ _)
      _ = ∑ b : J, weight b * mass a b := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hw : γ (d.Χ a) = γ b.val
        · simp only [mass, weight, ite_eq_left hw, hw, ite_true]
        · simp only [mass, weight, ite_eq_right hw, measure_empty, mul_zero]
  have hzero (a : Fin d.C₂) (b : J) (hb : prior b = 0) : mass a b = 0 := by
    have ht : ENNReal.ofReal (((2 : ℝ)^T iFine)⁻¹) ≠ 0 := by positivity
    have hAz : ν (γ b.val) (A b.val) = 0 := (mul_eq_zero.mp hb).resolve_left ht
    by_cases hw : γ (d.Χ a) = γ b.val
    · simp only [mass, ite_eq_left hw]
      change ((ν (γ b.val)).prod volume) (U a ∩ F b.val) = 0
      have hsub : U a ∩ F b.val ⊆ A b.val ×ˢ (univ : Set ℝ) := by
        intro p hp
        exact ⟨((hcharts b.val).2.2.2.2.2.2.2.2.2.2.2.2.1 p hp.2).2.1, mem_univ _⟩
      apply le_antisymm ?_ (zero_le)
      exact (measure_mono hsub).trans_eq (by rw [Measure.prod_prod, hAz, zero_mul])
    · simp only [mass, ite_eq_right hw]
  have hoff (a : Fin d.C₂) (b : J) (ha : a ∉ menu b) : mass a b = 0 := by
    by_cases hw : γ (d.Χ a) = γ b.val
    · have he : U a ∩ F b.val = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro p hp
        exact ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, p, hUF a hp.1, hp.2⟩)
      simp only [mass, ite_eq_left hw, he, measure_empty]
    · simp only [mass, ite_eq_right hw]
  obtain ⟨a, b, hab, hw, hp, hf⟩ := exists_dense_menu_component menu weight prior mass
    (Real.rpow_pos_of_pos hN α) hδ hmenu hprior hmass' hzero hoff
  have hworld := (Finset.mem_filter.mp hab).2.1
  refine ⟨a, b.val, b.property, hworld, hw, ?_, (hUm a).inter ?_, ?_, ?_⟩
  · intro hz
    exact hp (by simp only [prior, hz, mul_zero])
  · exact (hcharts b.val).2.2.2.2.2.2.2.2.2.1
  · intro p hp'
    exact ⟨⟨hUF a hp'.1, hp'.2⟩, by simpa only [hworld] using hUH a hp'.1⟩
  · simpa only [prior, mass, ite_eq_left hworld] using hf

end
end Submission.Obl.k4_profile_adapted_degree_reduction
