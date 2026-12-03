import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourceSlices

/-!
# Original reference floors on the actually sampled quadratic branch

A counted packet may have two hidden quadratic branches. Its saturation need not lie on the
branch touched by a selected class. Before observation-share preparation, prune the actual
tagged source against BOTH branches of every admitted original pair. The bill is twice the
original pair reference budget. Every surviving sampled branch then has an original-law floor;
no pointwise filling of a fiber is inferred from saturation.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4XInterface
open scoped ENNReal BigOperators

noncomputable section

/-- The actual sign of the original packet's hidden derivative. -/
def originalTestSign (R : Poly) (z : Incidence) : Bool :=
  decide (0 ≤ MvPolynomial.eval (gx z.1 z.2) (MvPolynomial.pderiv (3 : Fin 4) R))

theorem measurable_originalTestSign (R : Poly) : Measurable (originalTestSign R) := by
  have heval : Measurable (fun z : Incidence =>
      MvPolynomial.eval (gx z.1 z.2) (MvPolynomial.pderiv (3 : Fin 4) R)) :=
    (MvPolynomial.continuous_eval _).measurable.comp (by unfold gx; fun_prop)
  apply measurable_to_bool
  simpa only [originalTestSign, preimage, mem_singleton_iff, decide_eq_true_eq] using
    measurableSet_le measurable_const heval

def originalSignBranch (R : Poly) (sign : Bool) : Set Incidence :=
  originalTestSign R ⁻¹' {sign}

theorem measurableSet_originalSignBranch (R : Poly) (sign : Bool) :
    MeasurableSet (originalSignBranch R sign) :=
  (measurable_originalTestSign R) (measurableSet_singleton sign)

abbrev SignedOriginalPair {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (Nk L α : ℝ) :=
  OriginalPair (a := a) (Nk := Nk) (L := L) (α := α) × Bool

def originalSignedPairEvent {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {Nk L α : ℝ}
    (z : SignedOriginalPair a Nk L α) : Set (Fin a.n × Incidence) :=
  originalPairEvent z.1 ∩ Prod.snd ⁻¹' originalSignBranch (p.test z.1.1) z.2

section

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp in
theorem originalSignedPairEvent_measurable (z : SignedOriginalPair a Nk L α) :
    MeasurableSet (originalSignedPairEvent z) :=
  (originalPairEvent_measurable hp z.1).inter
    ((measurableSet_originalSignBranch _ _).preimage measurable_snd)

include hp ha in
/-- Both signs repeat each FULL original reference exactly twice. -/
theorem signed_original_pair_reference_budget (hNk : 0 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1) :
    (∑ z : SignedOriginalPair a Nk L α, originalReference p ω ν z.1.1) ≤
      2 * (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  exact mul_le_mul' le_rfl (original_pair_reference_budget hp ha hNk hν hω hω1)

include hp ha in
/-- Restore all actually sampled original branches simultaneously, BEFORE any later shares
or density pinning. Every retained reference remains the full original trajectory-time prior. -/
theorem exists_complete_signed_original_floors (hNk : 0 ≤ Nk)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1)
    (μ : Measure (Fin a.n × Incidence)) (θ : ENNReal) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ μ ∧
      μ univ ≤ ρ univ + 2 * θ * (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ z : SignedOriginalPair a Nk L α, ρ (originalSignedPairEvent z) = 0 ∨
        θ * originalReference p ω ν z.1.1 ≤ ρ (originalSignedPairEvent z) := by
  obtain ⟨ρ, hρ, hmass, hfloor⟩ :=
    Submission.Lib.K4FinalLawSelection.exists_simultaneous_floor_measure Finset.univ
      originalSignedPairEvent (originalSignedPairEvent_measurable hp)
      (fun z => θ * originalReference p ω ν z.1.1) μ
  refine ⟨ρ, hρ, hmass.trans ?_, fun z => hfloor z (Finset.mem_univ _)⟩
  apply add_le_add le_rfl
  rw [← Finset.mul_sum]
  calc
    _ ≤ θ * (2 * (ENNReal.ofReal (Nk ^ α) * ENNReal.ofReal (m : ℝ))) :=
      mul_le_mul' le_rfl (signed_original_pair_reference_budget hp ha hNk hν hω hω1)
    _ = _ := by ring

include hp in
/-- The unchanged full original branch dominates its actual tagged source component. -/
theorem originalSourceLaw_signed_pair_le (z : SignedOriginalPair a Nk L α) :
    a.originalSourceLaw ω ν H (originalSignedPairEvent z) ≤
      ENNReal.ofReal (ω (p.world z.1.1)) * ((ν (p.world z.1.1)).prod volume)
        (p.counted z.1.1 ∩ originalSignBranch (p.test z.1.1) z.2) := by
  have hmem := z.1.2.property
  simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hw : p.world (a.original z.1.2) = p.world z.1.1 := hmem.2.1
  have hS : MeasurableSet (p.counted z.1.1 ∩ originalSignBranch (p.test z.1.1) z.2) :=
    (hp.counted_measurable _).inter (measurableSet_originalSignBranch _ _)
  have hevent : originalSignedPairEvent z = {z.1.2.val} ×ˢ
      (p.counted z.1.1 ∩ originalSignBranch (p.test z.1.1) z.2) := by
    ext x
    simp only [originalSignedPairEvent, originalPairEvent,
      Submission.Obl.k4_general_compared_layers_velocity_lists.sliceEvent,
      mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod]
    tauto
  rw [hevent, ← sourceSlice_apply _ _ hS, a.originalSourceLaw_slice,
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, hw]
  exact mul_le_mul' le_rfl (measure_mono inter_subset_left)

include hp in
/-- A positive retained signed-pair floor is a floor for the SAME full original branch.
This is the quantitative original-law reference needed when a class touches that branch. -/
theorem signed_pair_floor_on_original_branch
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ a.originalSourceLaw ω ν H)
    (θ : ENNReal) (z : SignedOriginalPair a Nk L α)
    (hfloor : θ * originalReference p ω ν z.1.1 ≤ ρ (originalSignedPairEvent z)) :
    θ * originalReference p ω ν z.1.1 ≤
      ENNReal.ofReal (ω (p.world z.1.1)) * ((ν (p.world z.1.1)).prod volume)
        (p.counted z.1.1 ∩ originalSignBranch (p.test z.1.1) z.2) :=
  hfloor.trans ((hρ _).trans (originalSourceLaw_signed_pair_le hp z))

include hp in
/-- Zero retained branches are ignored only almost everywhere. Each actual sampled surviving
branch keeps a floor against its full ORIGINAL reference, with no conditional-prior change. -/
theorem sampled_signed_original_branch_floors
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ a.originalSourceLaw ω ν H)
    (θ : ENNReal)
    (hfloor : ∀ z : SignedOriginalPair a Nk L α, ρ (originalSignedPairEvent z) = 0 ∨
      θ * originalReference p ω ν z.1.1 ≤ ρ (originalSignedPairEvent z)) :
    ∀ᵐ x ∂ρ, ∀ z : SignedOriginalPair a Nk L α, x ∈ originalSignedPairEvent z →
      θ * originalReference p ω ν z.1.1 ≤
        ENNReal.ofReal (ω (p.world z.1.1)) * ((ν (p.world z.1.1)).prod volume)
          (p.counted z.1.1 ∩ originalSignBranch (p.test z.1.1) z.2) := by
  apply ae_all_iff.mpr
  intro z
  rcases hfloor z with hz | hz
  · have hnot : ∀ᵐ x ∂ρ, x ∉ originalSignedPairEvent z := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hz
    exact hnot.mono (fun _ hx hmem => (hx hmem).elim)
  · exact Filter.Eventually.of_forall (fun _ _ => signed_pair_floor_on_original_branch hp ρ hρ θ z hz)

end

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
