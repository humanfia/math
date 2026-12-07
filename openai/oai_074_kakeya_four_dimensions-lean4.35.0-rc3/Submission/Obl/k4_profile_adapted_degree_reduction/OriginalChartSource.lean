import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasSelection
import Submission.Obl.k4_finite_positive_mixed_cover_realization.CodedFamilies
import Submission.Obl.k4_clean_cover_graph_atlas.EntryBudgets
import Submission.Obl.k4_scalar_graph_residual_discovery.OriginalWorldChoice

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set

noncomputable section

/-- The selected incidences belonging to one full original chart. -/
def AtlasData.parentSource {W C : ℕ} (d : AtlasData W C)
    (keep : Fin d.C₂ → Prop) (γ : Fin C → Fin W) (H : Fin W → Set Ev)
    (b : Fin C) : Set Ev :=
  {p | ∃ a, d.Χ a = b ∧ keep a ∧ p ∈ d.F₂ a ∩ H (γ (d.Χ a))}

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Grouping by the actual old parent preserves mass exactly. -/
theorem AtlasData.Valid.parentSource_mass
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w)) :
    (∀ b, MeasurableSet (d.parentSource keep γ H b) ∧
      d.parentSource keep γ H b ⊆ F b ∩ H (γ b)) ∧
    (∑ b : {b : Fin C // lev b = d.i}, ENNReal.ofReal (ω (γ b.val)) *
      ((ν (γ b.val)).prod volume) (d.parentSource keep γ H b.val)) =
        (d.mask keep).mass ω ν γ H := by
  classical
  rcases hd with ⟨_, _, _, _, _, _, hdisj, _, hcharts, _, _⟩
  let pieces (a : Fin d.C₂) : Set Ev :=
    {p | keep a ∧ p ∈ d.F₂ a ∩ H (γ (d.Χ a))}
  have hpieces (a : Fin d.C₂) : MeasurableSet (pieces a) := by
    by_cases ha : keep a
    · convert ((hcharts a).2.1.2.2.2.2.2.2.2.1).inter (hH (γ (d.Χ a))) using 1
      ext p
      simp only [pieces, mem_ofPred_eq, ha, true_and]
    · simp only [pieces, ha, false_and, ofPred_false, MeasurableSet.empty]
  have hdis (a a' : Fin d.C₂) (hne : a ≠ a') (hc : d.Χ a = d.Χ a') :
      Disjoint (pieces a) (pieces a') := by
    apply Set.disjoint_left.mpr
    intro p hp hp'
    have hA := hdisj a a' hne (by rw [hc]) (by rw [hc])
    exact Set.disjoint_left.mp hA
      (((hcharts a).2.1.2.2.2.2.2.2.2.2.2.2.1 p hp.2.1).2.1)
      (((hcharts a').2.1.2.2.2.2.2.2.2.2.2.2.1 p hp'.2.1).2.1)
  constructor
  · intro b
    constructor
    · exact Submission.Obl.k4_finite_positive_mixed_cover_realization.codedUnion_measurable
        d.Χ pieces hpieces b
    · rintro p ⟨a, hab, _, hp, hpH⟩
      exact ⟨by simpa only [hab] using (hcharts a).2.2.2.1 hp,
        by simpa only [hab] using hpH⟩
  · let code (a : Fin d.C₂) : {b : Fin C // lev b = d.i} :=
      ⟨d.Χ a, (hcharts a).1⟩
    have heq (b : {b : Fin C // lev b = d.i}) :
        Submission.Obl.k4_finite_positive_mixed_cover_realization.codedUnion code pieces b =
          d.parentSource keep γ H b.val := by
      ext p
      simp only [Submission.Obl.k4_finite_positive_mixed_cover_realization.codedUnion,
        AtlasData.parentSource, pieces]
      constructor
      · rintro ⟨a, ha, hp⟩
        exact ⟨a, congrArg Subtype.val ha, hp⟩
      · rintro ⟨a, ha, hp⟩
        exact ⟨a, Subtype.ext ha, hp⟩
    have hm := Submission.Obl.k4_finite_positive_mixed_cover_realization.codedUnion_weighted_mass
      (fun b : {b : Fin C // lev b = d.i} => (ν (γ b.val)).prod volume)
      (fun b => ENNReal.ofReal (ω (γ b.val))) code pieces hpieces
      (fun a a' hne hc => hdis a a' hne (congrArg Subtype.val hc))
    simp only [heq] at hm
    rw [hm, AtlasData.mass_mask]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : keep a <;> simp [pieces, ha, code]

/-- A dense selected atlas has a dense source relative to a full original chart
prior, including its original time-block length. -/
theorem AtlasData.Valid.exists_dense_original_chart
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w, ω w = 1)
    (hj : ∀ b, lev b = d.i → j b < 2 ^ T d.i)
    (hA : ∀ b, lev b = d.i → MeasurableSet (A b))
    (hdisj : ∀ b b', lev b = d.i → lev b' = d.i → b ≠ b' →
      γ b = γ b' → j b = j b' → Disjoint (A b) (A b'))
    {density : ℝ} (hδ : 0 < density)
    (hmass : ENNReal.ofReal density ≤ (d.mask keep).mass ω ν γ H) :
    ∃ b : Fin C, lev b = d.i ∧ ENNReal.ofReal (ω (γ b)) ≠ 0 ∧ ν (γ b) (A b) ≠ 0 ∧
      MeasurableSet (d.parentSource keep γ H b) ∧
      d.parentSource keep γ H b ⊆ F b ∩ H (γ b) ∧
      ENNReal.ofReal (density / 2) *
        (ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹) * ν (γ b) (A b)) ≤
          ((ν (γ b)).prod volume) (d.parentSource keep γ H b) := by
  classical
  let I := {b : Fin C // lev b = d.i}
  let weight (b : I) := ENNReal.ofReal (ω (γ b.val))
  let prior (b : I) := ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹) * ν (γ b.val) (A b.val)
  let mass (b : I) := ((ν (γ b.val)).prod volume) (d.parentSource keep γ H b.val)
  have hprior : (∑' b, weight b * prior b) ≤ 1 := by
    rw [tsum_fintype]
    exact Submission.Obl.k4_clean_cover_graph_atlas.normalized_level_assignment_budget
      lev j γ A ν ω hprob hω hωsum hj hA hdisj
  have hg := hd.parentSource_mass keep hH
  have hmass' : ENNReal.ofReal density ≤ ∑' b, weight b * mass b := by
    rw [tsum_fintype]
    exact hmass.trans_eq hg.2.symm
  have hzero (b : I) (hb : prior b = 0) : mass b = 0 := by
    have htime : ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹) ≠ 0 := by positivity
    have hAz : ν (γ b.val) (A b.val) = 0 := (mul_eq_zero.mp hb).resolve_left htime
    have hsub : d.parentSource keep γ H b.val ⊆ A b.val ×ˢ (Set.univ : Set ℝ) := by
      rintro p ⟨a, hab, _, hp, _⟩
      have hchart := (hd.2.2.2.2.2.2.2.2.1 a).2.1
      have hline := (hchart.2.2.2.2.2.2.2.2.2.2.1 p hp).2.1
      have hinto := (hd.2.2.2.2.2.2.2.2.1 a).2.2.1 hline
      exact ⟨by simpa only [hab] using hinto, Set.mem_univ _⟩
    apply le_antisymm ?_ (zero_le)
    exact (measure_mono hsub).trans_eq (by rw [Measure.prod_prod, hAz, zero_mul])
  obtain ⟨b, hw, hp, hm⟩ :=
    Submission.Obl.k4_scalar_graph_residual_discovery.exists_original_weighted_dense_component
      weight prior mass hδ hprior hmass' hzero
  refine ⟨b.val, b.property, hw, ?_, (hg.1 b.val).1, (hg.1 b.val).2, hm⟩
  intro hAz
  exact hp (by simp only [prior, hAz, mul_zero])

/-- The preceding source is supplied by the literal original path hypotheses. -/
theorem AtlasData.Valid.exists_dense_original_chart_of_path
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (keep : Fin d.C₂ → Prop) (hH : ∀ w, MeasurableSet (H w))
    (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w, ω w = 1)
    {density : ℝ} (hδ : 0 < density)
    (hmass : ENNReal.ofReal density ≤ (d.mask keep).mass ω ν γ H) :
    ∃ b : Fin C, lev b = d.i ∧ ENNReal.ofReal (ω (γ b)) ≠ 0 ∧ ν (γ b) (A b) ≠ 0 ∧
      MeasurableSet (d.parentSource keep γ H b) ∧
      d.parentSource keep γ H b ⊆ F b ∩ H (γ b) ∧
      ENNReal.ofReal (density / 2) *
        (ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹) * ν (γ b) (A b)) ≤
          ((ν (γ b)).prod volume) (d.parentSource keep γ H b) := by
  rcases hpath with ⟨_, _, _, _, _, _, hdisj, hcharts⟩
  apply hd.exists_dense_original_chart keep hH hprob hω hωsum
    (fun b hb => by simpa only [hb] using (hcharts b).2.1)
    (fun b _ => (hcharts b).2.2.2.2.2.2.2.2.1)
    (fun b b' hb hb' hne hγ hj => hdisj b b' hne (hb.trans hb'.symm) hγ hj)
    hδ hmass

end
end Submission.Obl.k4_profile_adapted_degree_reduction
