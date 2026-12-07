import Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.RegularDegree

/-! # Parity of a smooth regular fiber -/

namespace Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree

open Set Filter Function Topology Module
open Submission.Lib.RelativeModTwoChains
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] {n : ℕ}

include I in
theorem regularFiber_of_mfderiv (dim : finrank ℝ E = n+1) {f : M → ModelSpace n}
    (hs : ContMDiff I 𝓘(ℝ, ModelSpace n) ∞ f) (q : ModelSpace n)
    (hr : ∀ x, f x = q → Surjective (mfderiv I 𝓘(ℝ, ModelSpace n) f x)) :
    RegularFiber ⟨f, hs.continuous⟩ q := by
  intro x hx
  let e : OpenPartialHomeomorph M E :=
    { toPartialEquiv := extChartAt I x
      continuousOn_toFun := continuousOn_extChartAt x
      continuousOn_invFun := continuousOn_extChartAt_symm x
      open_source := isOpen_extChartAt_source x
      open_target := isOpen_extChartAt_target x }
  let g := f ∘ e.symm
  have h := (contMDiffAt_iff.mp (hs x)).2
  rw [I.range_eq_univ, contDiffWithinAt_univ, extChartAt_model_space_eq_id] at h
  have hg : ContDiffAt ℝ ∞ g (e x) := h
  have hm := ((hs x).mdifferentiableAt (by simp)).hasMFDerivAt.2
  rw [I.range_eq_univ, hasFDerivWithinAt_univ, writtenInExtChartAt, extChartAt_model_space_eq_id] at hm
  have hD : fderiv ℝ g (e x) = _ := hm.fderiv
  have surj : Surjective (fderiv ℝ g (e x)) := by
    rw [hD]
    exact (tangentSpaceCastModel 𝓘(ℝ,ModelSpace n) (f x)).surjective.comp
      ((hr x hx).comp (tangentSpaceCastModel I x).symm.surjective)
  have hd : finrank ℝ E = finrank ℝ (ModelSpace n) := by simp [ModelSpace, dim]
  let D := fderiv ℝ g (e x)
  let L := (LinearEquiv.ofBijective D.toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr surj, surj⟩).toContinuousLinearEquiv
  have hL : HasFDerivAt g (L : E →L[ℝ] ModelSpace n) (e x) :=
    (hg.differentiableAt (by simp)).hasFDerivAt
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let v := hg.toOpenPartialHomeomorph g hL (by simp)
  let w := e.trans v
  refine ⟨w.source, w.open_source, ⟨mem_extChartAt_source x, hg.mem_toOpenPartialHomeomorph_source hL _⟩, ?_⟩
  have heq : (w.source.domRestrict w) =
      ((⟨f, hs.continuous⟩ : C(M,ModelSpace n)).comp (subtypeMap w.source) : w.source → ModelSpace n) := by
    funext p
    change f (e.symm (e p.val)) = f p.val
    rw [e.left_inv p.2.1]
  rw [← heq]
  exact w.isOpenEmbedding_restrict

/-- Count a regular value of a smooth map on each clopen part of the domain. -/
theorem even_smooth_regular_fiber [T2Space M] [CompactSpace M] (dim : finrank ℝ E = n+1)
    {f : M → ModelSpace n} (hs : ContMDiff I 𝓘(ℝ, ModelSpace n) ∞ f) (q : ModelSpace n)
    (hr : ∀ x, f x = q → Surjective (mfderiv I 𝓘(ℝ, ModelSpace n) f x))
    (S : Set M) (hS : IsClopen S) : Even (S ∩ f ⁻¹' {q}).ncard :=
  even_regular_fiber I dim ⟨f, hs.continuous⟩ q (regularFiber_of_mfderiv I dim hs q hr) S hS

/-- The dimension-four instance used in projection of a surface tangent bundle. -/
theorem even_surface_square (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin 2 → ℝ) X]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ X] [T2Space X] [CompactSpace X]
    (G : X × X → Fin 4 → ℝ)
    (hs : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) ∞ G)
    (q : Fin 4 → ℝ) (hr : ∀ p, G p = q →
      Surjective (mfderiv (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) 𝓘(ℝ, Fin 4 → ℝ) G p))
    (C : Set X) (hC : IsClopen C) : Even {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ G p = q}.ncard := by
  have h := even_smooth_regular_fiber (𝓘(ℝ, Fin 2 → ℝ).prod 𝓘(ℝ, Fin 2 → ℝ)) (n := 3)
    (by simp [Module.finrank_prod]) hs q hr (C ×ˢ C) (hC.prod hC)
  convert h using 2
  ext p
  exact and_assoc.symm

end
end Submission.Obl.Weinstein__evenRegularFiberOnSurfaceSquare.LocalDegree
