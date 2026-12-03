-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/PolytopeModels.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/PolytopeModels.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/PolytopeModels.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolynomialSourceMaps
import Submission.Lib.HS304TestTopology.BallPolyhedron

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set Topology
open scoped Topology
open Submission.Lib.HS304TestTopology

noncomputable section

/-- A full-dimensional compact finite-halfspace body containing zero in
its interior has a literal finite simplex model whose ambient source map
preserves every Boolean-polynomial graph predicate. -/
theorem finite_halfspace_model_of_zero_interior {ι : Type} [Fintype ι] {n : ℕ}
    (T : Set (Fin n → ℝ)) (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hT : T = {x | ∀ i, a i x ≤ c i}) (hT0 : T ∈ 𝓝 0) (hTk : IsCompact T) :
    ∃ (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)), K.faces.Finite ∧
      ∃ (h : ↥K.space ≃ₜ T) (u : (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ x, (h x).val = u x.val) ∧ PreservesPolynomialGraphs u := by
  classical
  obtain ⟨b⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (k := ℝ) (V := Fin n → ℝ) (P := Fin n → ℝ) (ι := Fin (n + 1)) (by simp)
  let S : Set (Fin n → ℝ) := convexHull ℝ (Set.range b)
  let z : Fin n → ℝ := Finset.centroid ℝ Finset.univ b
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.subRight z
  let S0 := e '' S
  let sa : Fin (n + 1) → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun i => -(b.coord i).linear
  let sc : Fin (n + 1) → ℝ := fun i => (b.coord i) z
  have hz : z ∈ interior S := b.centroid_mem_interior_convexHull
  have hScompact : IsCompact S := (Set.finite_range b).isCompact_convexHull ℝ
  have hSconvex : Convex ℝ S := convex_convexHull ℝ _
  have hStranslate : S0 = {x | x + z ∈ S} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change y - z + z ∈ S
      simpa only [e, Homeomorph.subRight_apply, sub_add_cancel] using hy
    · intro hx
      exact ⟨x + z, hx, by simp only [e, Homeomorph.subRight_apply, add_sub_cancel_right]⟩
  have hSrep : S0 = {x | ∀ i, sa i x ≤ sc i} := by
    rw [hStranslate]
    ext x
    rw [Set.mem_ofPred_eq, show S = _ from b.convexHull_eq_nonneg_coord]
    change (∀ i, 0 ≤ (b.coord i) (x + z)) ↔ ∀ i, -(b.coord i).linear x ≤ (b.coord i) z
    apply forall_congr'
    intro i
    have he := (b.coord i).map_vadd z x
    change (b.coord i) (x + z) = (b.coord i).linear x + (b.coord i) z at he
    rw [he]
    constructor <;> intro h <;> linarith
  have hsc : ∀ i, 0 ≤ sc i := by
    have hzS : z ∈ S := interior_subset hz
    rw [show S = _ from b.convexHull_eq_nonneg_coord] at hzS
    exact hzS
  have hS0 : S0 ∈ 𝓝 0 := by
    rw [← mem_interior_iff_mem_nhds, ← e.image_interior]
    exact ⟨z, hz, by simp only [e, Homeomorph.subRight_apply, sub_self]⟩
  have hS0compact : IsCompact S0 := hScompact.image e.continuous
  have hS0convex : Convex ℝ S0 := by
    rw [hStranslate]
    exact hSconvex.affine_preimage (AffineEquiv.vaddConst ℝ z).toAffineMap
  have hTconvex : Convex ℝ T := by
    rw [hT, show {x | ∀ i, a i x ≤ c i} = ⋂ i, {x | a i x ≤ c i} by ext; simp]
    exact convex_iInter fun i => (convex_Iic (c i)).linear_preimage (a i)
  have hc : ∀ i, 0 ≤ c i := by
    have hzero := mem_of_mem_nhds hT0
    rw [hT] at hzero
    change ∀ i, a i 0 ≤ c i at hzero
    simpa only [map_zero] using hzero
  let H := gaugeRescaleHomeomorph S0 T hS0convex hS0
    (NormedSpace.isVonNBounded_of_isBounded ℝ hS0compact.isBounded) hTconvex hT0
    (NormedSpace.isVonNBounded_of_isBounded ℝ hTk.isBounded)
  have hHimage : H '' S0 = T := by
    simpa only [hS0compact.isClosed.closure_eq, hTk.isClosed.closure_eq] using
      image_gaugeRescaleHomeomorph_closure hS0convex hS0
        (NormedSpace.isVonNBounded_of_isBounded ℝ hS0compact.isBounded) hTconvex hT0
        (NormedSpace.isVonNBounded_of_isBounded ℝ hTk.isBounded)
  have hHpoly : PreservesPolynomialGraphs H := by
    change PreservesPolynomialGraphs (gaugeRescale S0 T)
    rw [hSrep, hT]
    exact preservesPolynomialGraphs_gaugeRescale sa sc a c hsc hc
      (hSrep ▸ absorbent_nhds_zero hS0) (hT ▸ absorbent_nhds_zero hT0)
  have hepoly : PreservesPolynomialGraphs e := by
    convert preservesPolynomialGraphs_affine (AffineEquiv.vaddConst ℝ z).symm.toAffineMap using 1
    ext x
    simp only [e, Homeomorph.subRight_apply, AffineEquiv.coe_toAffineMap,
      AffineEquiv.vaddConst_symm_apply, vsub_eq_sub]
  let u := e.trans H
  have hu : u '' (fullSimplexComplex b).space = T := by
    change (H ∘ e) '' (fullSimplexComplex b).space = T
    rw [Set.image_comp, fullSimplexComplex_space]
    exact hHimage
  refine ⟨fullSimplexComplex b, fullSimplexComplex_faces_finite b,
    (u.image _).trans (Homeomorph.setCongr hu), u, fun _ => rfl, ?_⟩
  exact preservesPolynomialGraphs_comp (f := e) (g := H) hepoly hHpoly

/-- The interior point may be arbitrary; affine translation retains the
graph-preserving source parametrization. -/
theorem finite_halfspace_model_of_interior {ι : Type} [Fintype ι] {n : ℕ}
    (T : Set (Fin n → ℝ)) (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hT : T = {x | ∀ i, a i x ≤ c i}) (hTi : (interior T).Nonempty) (hTk : IsCompact T) :
    ∃ (K : Geometry.SimplicialComplex ℝ (Fin n → ℝ)), K.faces.Finite ∧
      ∃ (h : ↥K.space ≃ₜ T) (u : (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ x, (h x).val = u x.val) ∧ PreservesPolynomialGraphs u := by
  obtain ⟨z, hz⟩ := hTi
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.subRight z
  let T0 := e '' T
  have hT0rep : T0 = {x | ∀ i, a i x ≤ c i - a i z} := by
    have heq : T0 = {x | x + z ∈ T} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y - z + z ∈ T
        simpa only [sub_add_cancel] using hy
      · intro hx
        exact ⟨x + z, hx, by simp only [e, Homeomorph.subRight_apply, add_sub_cancel_right]⟩
    rw [heq, hT]
    ext x
    simp only [Set.mem_ofPred_eq, map_add, le_sub_iff_add_le]
  have hT00 : T0 ∈ 𝓝 0 := by
    rw [← mem_interior_iff_mem_nhds, ← e.image_interior]
    exact ⟨z, hz, by simp only [e, Homeomorph.subRight_apply, sub_self]⟩
  obtain ⟨K, hK, h, u, hu, hpoly⟩ := finite_halfspace_model_of_zero_interior
    T0 a (fun i => c i - a i z) hT0rep hT00 (hTk.image e.continuous)
  refine ⟨K, hK, h.trans (e.image T).symm,
    (AffineEquiv.vaddConst ℝ z).toAffineMap ∘ u, ?_, ?_⟩
  · intro x
    change (h x).val + z = (AffineEquiv.vaddConst ℝ z) (u x.val)
    rw [hu]
    rfl
  · exact preservesPolynomialGraphs_comp hpoly
      (preservesPolynomialGraphs_affine (AffineEquiv.vaddConst ℝ z).toAffineMap)

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
