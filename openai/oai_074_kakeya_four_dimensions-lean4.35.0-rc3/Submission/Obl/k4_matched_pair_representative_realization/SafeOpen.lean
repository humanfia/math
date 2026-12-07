import Mathlib
import Submission.Obl.k4_matched_pair_representative_realization.Kernel

/-!
# The unsafe event is open in source, anchor and detour jointly
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Obl.k4_quadratic_atlas_normalization

theorem not_safeFor_iff (ρ : ℝ) (p p' : MvPolynomial (Fin 3) ℝ)
    (z₀ α : EuclideanSpace ℝ (Fin 3)) (σ : ℂ) :
    ¬ SafeFor ρ p p' z₀ α σ ↔ ∃ z ∈ Metric.thickening ρ (safePath z₀ α σ),
      ‖MvPolynomial.eval (fun i => z i) (p.map (algebraMap ℝ ℂ))‖ < ρ ∨
        ‖MvPolynomial.eval (fun i => z i) (p'.map (algebraMap ℝ ℂ))‖ < ρ := by
  simp only [SafeFor, not_forall, not_and_or, not_le, exists_prop]

/-- The embedding of real points into complex space is continuous. -/
theorem SafeOpen.continuous_emb : Continuous emb := by
  unfold emb
  fun_prop

/-- The unsafe event is open: a parameter is unsafe iff some point of one of the two segments
of its path lies in the (open) `ρ`-thickening of the bad set of the discriminants, and each
point of the segments depends continuously on the parameter. -/
theorem isOpen_unsafe (ρ : ℝ) (p p' : MvPolynomial (Fin 3) ℝ) :
    IsOpen {w : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℂ) |
      ¬ SafeFor ρ p p' w.1 w.2.1 w.2.2} := by
  set U : Set (EuclideanSpace ℂ (Fin 3)) := Metric.thickening ρ
    {z | ‖MvPolynomial.eval (fun i => z i) (p.map (algebraMap ℝ ℂ))‖ < ρ ∨
        ‖MvPolynomial.eval (fun i => z i) (p'.map (algebraMap ℝ ℂ))‖ < ρ} with hU
  have hUo : IsOpen U := Metric.isOpen_thickening
  have key : {w : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℂ) |
      ¬ SafeFor ρ p p' w.1 w.2.1 w.2.2} =
      ⋃ θ ∈ Set.Icc (0 : ℝ) 1,
        ((fun w : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℂ) =>
            (1 - θ) • emb w.1 + θ • (emb w.1 + w.2.2 • (emb w.2.1 - emb w.1))) ⁻¹' U ∪
          (fun w : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℂ) =>
            (1 - θ) • (emb w.1 + w.2.2 • (emb w.2.1 - emb w.1)) + θ • emb w.2.1) ⁻¹' U) := by
    ext w
    simp only [Set.mem_ofPred_eq, not_safeFor_iff, Set.mem_iUnion, Set.mem_union,
      Set.mem_preimage, exists_prop]
    constructor
    · rintro ⟨z, hz, hbad⟩
      obtain ⟨y, hy, hzy⟩ := Metric.mem_thickening_iff.1 hz
      have hyU : y ∈ U := Metric.mem_thickening_iff.2 ⟨z, hbad, by rwa [dist_comm]⟩
      rcases hy with hy | hy
      · rw [segment_eq_image] at hy
        obtain ⟨θ, hθ, rfl⟩ := hy
        exact ⟨θ, hθ, Or.inl hyU⟩
      · rw [segment_eq_image] at hy
        obtain ⟨θ, hθ, rfl⟩ := hy
        exact ⟨θ, hθ, Or.inr hyU⟩
    · rintro ⟨θ, hθ, h | h⟩
      · obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.1 h
        refine ⟨z, Metric.mem_thickening_iff.2 ⟨_, Or.inl ?_, by rwa [dist_comm]⟩, hz⟩
        rw [segment_eq_image]
        exact ⟨θ, hθ, rfl⟩
      · obtain ⟨z, hz, hzy⟩ := Metric.mem_thickening_iff.1 h
        refine ⟨z, Metric.mem_thickening_iff.2 ⟨_, Or.inr ?_, by rwa [dist_comm]⟩, hz⟩
        rw [segment_eq_image]
        exact ⟨θ, hθ, rfl⟩
  rw [key]
  have he := SafeOpen.continuous_emb
  refine isOpen_biUnion fun θ _ => IsOpen.union (hUo.preimage ?_) (hUo.preimage ?_)
  · fun_prop
  · fun_prop

theorem measurableSet_unsafe (ρ : ℝ) (p p' : MvPolynomial (Fin 3) ℝ) :
    MeasurableSet {w : EuclideanSpace ℝ (Fin 3) × (EuclideanSpace ℝ (Fin 3) × ℂ) |
      ¬ SafeFor ρ p p' w.1 w.2.1 w.2.2} :=
  (isOpen_unsafe ρ p p').measurableSet

theorem emb_mem_safePath_source (z₀ α : EuclideanSpace ℝ (Fin 3)) (σ : ℂ) :
    emb z₀ ∈ safePath z₀ α σ :=
  Or.inl (left_mem_segment ℝ _ _)

theorem emb_mem_safePath_anchor (z₀ α : EuclideanSpace ℝ (Fin 3)) (σ : ℂ) :
    emb α ∈ safePath z₀ α σ :=
  Or.inr (right_mem_segment ℝ _ _)

/-- Evaluating the complexification of a real polynomial at the embedding of a real point
gives the real evaluation. -/
theorem SafeOpen.eval_map_emb (p : MvPolynomial (Fin 3) ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.eval (fun i => emb α i) (p.map (algebraMap ℝ ℂ)) =
      ((MvPolynomial.eval (fun i => α i) p : ℝ) : ℂ) := by
  rw [MvPolynomial.eval_map]
  have : (fun i => emb α i) = (algebraMap ℝ ℂ) ∘ (fun i => α i) := by
    funext i
    rfl
  rw [this, ← MvPolynomial.eval₂_comp]
  rfl

/-- The size of the complexified evaluation at a real point is the absolute value of the real
evaluation. -/
theorem SafeOpen.norm_eval_map_emb (p : MvPolynomial (Fin 3) ℝ) (α : EuclideanSpace ℝ (Fin 3)) :
    ‖MvPolynomial.eval (fun i => emb α i) (p.map (algebraMap ℝ ℂ))‖ =
      |MvPolynomial.eval (fun i => α i) p| := by
  rw [SafeOpen.eval_map_emb, Complex.norm_real, Real.norm_eq_abs]

/-- On a safe path both discriminants are at least `ρ` at the anchor. -/
theorem SafeFor.anchor {ρ : ℝ} {p p' : MvPolynomial (Fin 3) ℝ}
    {z₀ α : EuclideanSpace ℝ (Fin 3)} {σ : ℂ} (h : SafeFor ρ p p' z₀ α σ) (hρ : 0 < ρ) :
    ρ ≤ |MvPolynomial.eval (fun i => α i) p| ∧ ρ ≤ |MvPolynomial.eval (fun i => α i) p'| := by
  have hmem : emb α ∈ Metric.thickening ρ (safePath z₀ α σ) :=
    Metric.self_subset_thickening hρ _ (emb_mem_safePath_anchor z₀ α σ)
  obtain ⟨h1, h2⟩ := h (emb α) hmem
  rw [SafeOpen.norm_eval_map_emb] at h1 h2
  exact ⟨h1, h2⟩

/-- The bad event of `SafePaths` at a fixed source is the parameter domain minus the safe
parameters. -/
theorem safePaths_bad_eq (ρ : ℝ) (p p' : MvPolynomial (Fin 3) ℝ) (z₀ : EuclideanSpace ℝ (Fin 3)) :
    {q : EuclideanSpace ℝ (Fin 3) × ℂ |
        q.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) ((1 : ℝ) / 8) ∧
        q.2 ∈ Metric.closedBall (1 / 2 : ℂ) ((1 : ℝ) / 4) ∧
        ∃ z ∈ Metric.thickening ρ (segment ℝ (emb z₀) (emb z₀ + q.2 • (emb q.1 - emb z₀)) ∪
            segment ℝ (emb z₀ + q.2 • (emb q.1 - emb z₀)) (emb q.1)),
          ‖MvPolynomial.eval (fun i => z i) (p.map (algebraMap ℝ ℂ))‖ < ρ ∨
            ‖MvPolynomial.eval (fun i => z i) (p'.map (algebraMap ℝ ℂ))‖ < ρ} =
      {q | q.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) ((1 : ℝ) / 8) ∧
        q.2 ∈ Metric.closedBall (1 / 2 : ℂ) ((1 : ℝ) / 4) ∧ ¬ SafeFor ρ p p' z₀ q.1 q.2} := by
  ext q
  simp only [Set.mem_ofPred_eq, not_safeFor_iff, safePath]

end Submission.Obl.k4_matched_pair_representative_realization
