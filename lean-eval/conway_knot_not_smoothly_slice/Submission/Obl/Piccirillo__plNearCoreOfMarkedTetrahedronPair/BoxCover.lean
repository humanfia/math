import Submission.Lib.PolyhedralPairs

/-! Coordinate boxes cutting out bounded arrangement cells near a compact set. -/

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

open LeanEval.KnotTheory Set Metric

private noncomputable abbrev coords : R3 ≃ₜ (Fin 3 → ℝ) := PiLp.homeomorph 2 _

private noncomputable def boxForms (p : R3) (r : ℝ) : Finset (R3 →ᵃ[ℝ] ℝ) := by
  classical
  let L (i : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap
  exact Finset.univ.image (fun i => L i - AffineMap.const ℝ R3 (p i - r)) ∪
    Finset.univ.image (fun i => AffineMap.const ℝ R3 (p i + r) - L i)

private theorem boxForms_nonneg {p y : R3} {r : ℝ} (hr : 0 ≤ r) :
    coords y ∈ closedBall (coords p) r ↔ ∀ φ ∈ boxForms p r, 0 ≤ φ y := by
  classical
  rw [Metric.mem_closedBall, dist_pi_le_iff hr]
  change (∀ i : Fin 3, dist (y i) (p i) ≤ r) ↔ _
  simp only [Real.dist_eq, abs_le, boxForms, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro h _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · change 0 ≤ y i - (p i - r)
      linarith [(h i).1]
    · change 0 ≤ (p i + r) - y i
      linarith [(h i).2]
  · intro h i
    have hlo : 0 ≤ y i - (p i - r) := h _ (Or.inl ⟨i, rfl⟩)
    have hhi : 0 ≤ (p i + r) - y i := h _ (Or.inr ⟨i, rfl⟩)
    constructor <;> linarith

/-- Finite halfspace tests confine the entire closed sign cell of each point of an
open neighborhood of S to a bounded subset of U. -/
theorem compact_box_forms {S U : Set R3} (hS : IsCompact S) (hU : IsOpen U) (hin : S ⊆ U) :
    ∃ (H : Finset (R3 →ᵃ[ℝ] ℝ)) (V : Set R3), IsOpen V ∧ S ⊆ V ∧
      ∀ p ∈ V, ∃ K : Set R3, IsCompact K ∧ K ⊆ U ∧
        ∀ y, (∀ φ ∈ H, 0 ≤ φ p → 0 ≤ φ y) → y ∈ K := by
  classical
  have hneigh (p : S) : ∃ r > (0 : ℝ), closedBall (coords p.val) r ⊆ coords '' U :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((coords.isOpenMap U hU).mem_nhds (mem_image_of_mem coords (hin p.property)))
  choose r hr hball using hneigh
  let O (p : S) := coords ⁻¹' ball (coords p.val) (r p)
  have hO (p : S) : IsOpen (O p) := isOpen_ball.preimage coords.continuous
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover O hO (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, show coords x ∈ ball (coords x) (r ⟨x,hx⟩) from mem_ball_self (hr ⟨x,hx⟩)⟩)
  refine ⟨t.biUnion (fun p => boxForms p.val (r p)), ⋃ p ∈ t, O p,
    isOpen_biUnion (fun p _ => hO p), ht, ?_⟩
  intro p hp
  obtain ⟨v, hv, hvp⟩ := mem_iUnion₂.mp hp
  let K := coords.symm '' closedBall (coords v.val) (r v)
  refine ⟨K, (isCompact_closedBall _ _).image coords.symm.continuous, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hball v hy
    simpa using hz
  · intro y hy
    have hcp : coords p ∈ closedBall (coords v.val) (r v) := ball_subset_closedBall hvp
    have hcy := (boxForms_nonneg (p := v.val) (y := y) (hr v).le).mpr fun φ hφ =>
      hy φ (Finset.mem_biUnion.mpr ⟨v, hv, hφ⟩) ((boxForms_nonneg (hr v).le).mp hcp φ hφ)
    exact ⟨coords y, hcy, coords.symm_apply_apply _⟩

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair
