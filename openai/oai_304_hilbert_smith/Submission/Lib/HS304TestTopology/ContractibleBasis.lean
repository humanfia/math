import Mathlib

/-!
Adapted from: here:o028

# Contractible open neighborhood bases for test spaces

Convex sets have such a basis by intersections with small balls. Spheres
have one by stereographic projection, and the property is preserved by
products. This supplies the neighborhood part of the product sphere-disk
test suggested as a replacement for the common-hemisphere test in §6.3.
-/

namespace Submission.Lib.HS304TestTopology

open Set Metric

/-- Every open neighborhood contains a contractible open neighborhood. -/
def HasContractibleOpenBasis (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (x : X) (U : Set X), IsOpen U → x ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContractibleSpace V

/-- A nested subtype over an intersection is its ordinary intersection. -/
def intersectionHomeomorph {X : Type*} [TopologicalSpace X] (s t : Set X) :
    {x : s | (x : X) ∈ t} ≃ₜ (s ∩ t : Set X) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Relative balls in a convex subset are contractible open neighborhoods. -/
theorem convex_hasContractibleOpenBasis {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : Convex ℝ s) : HasContractibleOpenBasis s := by
  intro x U hU hxU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
  refine ⟨Metric.ball x r, isOpen_ball, mem_ball_self hr, hsub, ?_⟩
  have hc : ContractibleSpace (s ∩ Metric.ball (x : E) r : Set E) :=
    (hs.inter (convex_ball (x : E) r)).contractibleSpace ⟨x, x.property, mem_ball_self hr⟩
  exact (intersectionHomeomorph s (Metric.ball (x : E) r)).contractibleSpace_iff.mpr hc

/-- Stereographic charts give contractible open neighborhood bases on any
real inner product sphere. -/
theorem sphere_hasContractibleOpenBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : HasContractibleOpenBasis (Metric.sphere (0 : E) 1) := by
  intro x U hU hxU
  let e := stereographic (norm_eq_of_mem_sphere (-x))
  have he : Topology.IsOpenEmbedding e.symm := isOpenEmbedding_stereographic_symm _
  have hsource : x ∈ e.source := by
    simpa only [e, stereographic_source, mem_compl_iff, mem_singleton_iff] using
      ne_neg_of_mem_unit_sphere ℝ x
  have hpre : IsOpen (e.symm ⁻¹' U) := hU.preimage he.continuous
  have hxpre : e x ∈ e.symm ⁻¹' U := by simpa only [mem_preimage, e.left_inv hsource] using hxU
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hpre (e x) hxpre
  refine ⟨e.symm '' Metric.ball (e x) r, he.isOpenMap _ isOpen_ball,
    ⟨e x, mem_ball_self hr, e.left_inv hsource⟩, ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hsub hz
  · have hc : ContractibleSpace (Metric.ball (e x) r) :=
      (convex_ball (e x) r).contractibleSpace ⟨e x, mem_ball_self hr⟩
    exact (he.toIsEmbedding.homeomorphImage (Metric.ball (e x) r)).contractibleSpace_iff.mp hc

/-- Products preserve the contractible open basis needed for localization. -/
theorem HasContractibleOpenBasis.prod {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : HasContractibleOpenBasis X) (hY : HasContractibleOpenBasis Y) :
    HasContractibleOpenBasis (X × Y) := by
  rintro ⟨x, y⟩ U hU hxy
  obtain ⟨V, W, hV, hW, hxV, hyW, hsub⟩ := isOpen_prod_iff.mp hU x y hxy
  obtain ⟨V', hV', hxV', hVV, hcV⟩ := hX x V hV hxV
  obtain ⟨W', hW', hyW', hWW, hcW⟩ := hY y W hW hyW
  refine ⟨V' ×ˢ W', hV'.prod hW', ⟨hxV', hyW'⟩, ?_, ?_⟩
  · exact (Set.prod_mono hVV hWW).trans hsub
  · have : ContractibleSpace V' := hcV
    have : ContractibleSpace W' := hcW
    exact (Homeomorph.Set.prod V' W').contractibleSpace_iff.mpr inferInstance

/-- The sphere times a closed ball is a test space with the contractible
open neighborhoods required by integral localization. -/
theorem sphere_closedBall_hasContractibleOpenBasis {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (z : F) (r : ℝ) :
    HasContractibleOpenBasis (Metric.sphere (0 : E) 1 × Metric.closedBall z r) :=
  sphere_hasContractibleOpenBasis.prod
    (convex_hasContractibleOpenBasis (convex_closedBall z r))

end Submission.Lib.HS304TestTopology
