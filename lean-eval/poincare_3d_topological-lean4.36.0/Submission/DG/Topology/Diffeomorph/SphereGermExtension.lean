-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Diffeomorph/SphereExtension.lean, DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Sphere.lean, DifferentialGeometry/Topology/Diffeomorph/SphereGermExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Manifold.SphereOrientationIsotopy
import Submission.DG.Topology.Manifold.StereographicAntipodal
import Submission.DG.Topology.Diffeomorph.SphereIsotopy
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.DG.Topology.Diffeomorph.SphereGerm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/SphereExtension.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

private local instance sphereDimension : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

private theorem exists_norm_preserving_extension_of_positive_radial_derivative
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (v : S2)
    (hpos : 0 < (fderiv ℝ (sphereRadialExtension f) (v : E3)).toLinearMap.det) :
    ∃ D : E3 ≃ₘ[ℝ] E3, (∀ x, ‖D x‖ = ‖x‖) ∧
      ∀ (z : S2) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (r • (z : E3)) = r • (f z : E3) := by
  obtain ⟨J, hJ, hJi, hJ0, hJ1⟩ :=
    (sphere_isotopy_iff_positive_radial_derivative f v).mpr hpos
  let A (t : ℝ) := J (1 - t)
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × S2 => (1 - q.1, q.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hA : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × S2 => A q.1 q.2) := hJ.comp ht
  have hAi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × S2 => (A q.1).symm q.2) := hJi.comp ht
  have hA0 : A 0 = Diffeomorph.refl (𝓡 2) S2 ∞ := by
    simpa only [A, sub_zero] using hJ1
  have hA1 : A 1 = f := by
    simpa only [A, sub_self] using hJ0
  obtain ⟨H, _hH, _hHi, _hH0, hnorm, _hfixed, hcollar, _himages⟩ :=
    Diffeomorph.exists_isotopy_extension_sphere_product_collar (d := 2) A hA hAi hA0
  refine ⟨H 1, fun x => (hnorm 1 x).1, ?_⟩
  intro z r hr
  simpa only [hA1] using (hcollar 1 z r hr).1

private theorem sphereRadialExtension_antipodal :
    sphereRadialExtension (sphereAntipodalDiffeomorph (E := E3) (n := 2)) =
      fun x : E3 => -x := by
  funext x
  by_cases hx : x = 0
  · simp [sphereRadialExtension, hx]
  · rw [sphereRadialExtension_of_ne_zero _ hx]
    change ‖x‖ • -(‖x‖⁻¹ • x) = -x
    rw [smul_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem exists_norm_preserving_diffeomorph_extension_sphere_collar
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) :
    ∃ D : E3 ≃ₘ[ℝ] E3, (∀ x, ‖D x‖ = ‖x‖) ∧
      ∀ (z : S2) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (r • (z : E3)) = r • (f z : E3) := by
  let v : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  by_cases hpos : 0 < (fderiv ℝ (sphereRadialExtension f) (v : E3)).toLinearMap.det
  · exact exists_norm_preserving_extension_of_positive_radial_derivative f v hpos
  · have hne := det_fderiv_sphereRadialExtension_ne_zero f (ne_zero_of_mem_unit_sphere v)
    have hneg : (fderiv ℝ (sphereRadialExtension f) (v : E3)).toLinearMap.det < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) hne
    let antipodal := sphereAntipodalDiffeomorph (E := E3) (n := 2)
    let g := f.trans antipodal
    have hradial : sphereRadialExtension g = fun x : E3 => -sphereRadialExtension f x := by
      change sphereRadialExtension ((antipodal : S2 → S2) ∘ f) = _
      rw [sphereRadialExtension_comp, sphereRadialExtension_antipodal]
      rfl
    have hder : fderiv ℝ (sphereRadialExtension g) (v : E3) =
        -fderiv ℝ (sphereRadialExtension f) (v : E3) := by
      rw [hradial, fderiv_fun_neg]
    have hdet : (fderiv ℝ (sphereRadialExtension g) (v : E3)).toLinearMap.det =
        -(fderiv ℝ (sphereRadialExtension f) (v : E3)).toLinearMap.det := by
      rw [hder]
      change LinearMap.det (-(fderiv ℝ (sphereRadialExtension f) (v : E3)).toLinearMap) = _
      rw [← neg_one_smul ℝ (fderiv ℝ (sphereRadialExtension f) (v : E3)).toLinearMap,
        LinearMap.det_smul]
      norm_num
    have hgpos : 0 < (fderiv ℝ (sphereRadialExtension g) (v : E3)).toLinearMap.det := by
      rw [hdet]
      exact neg_pos.mpr hneg
    obtain ⟨D, hnorm, hcollar⟩ :=
      exists_norm_preserving_extension_of_positive_radial_derivative g v hgpos
    refine ⟨D.trans (ContinuousLinearEquiv.neg ℝ).toDiffeomorph, ?_, ?_⟩
    · intro x
      change ‖-D x‖ = ‖x‖
      rw [norm_neg, hnorm]
    · intro z r hr
      change -D (r • (z : E3)) = r • (f z : E3)
      rw [hcollar z r hr]
      change -(r • -(f z : E3)) = r • (f z : E3)
      rw [smul_neg, neg_neg]

theorem exists_norm_preserving_diffeomorph_extension_sphere
    (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) :
    ∃ D : E3 ≃ₘ[ℝ] E3, (∀ x, ‖D x‖ = ‖x‖) ∧
      ∀ z : S2, D (z : E3) = (f z : E3) := by
  obtain ⟨D, hnorm, hcollar⟩ := exists_norm_preserving_diffeomorph_extension_sphere_collar f
  exact ⟨D, hnorm, fun z => by
    simpa only [one_smul] using hcollar z 1 (by norm_num)⟩

end DifferentialGeometry.Topology.Manifold

end

end
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/SphereExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Sphere.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

theorem exists_sphere_diffeomorph_of_partialDiffeomorph
    (A : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hsource : Metric.sphere (0 : E3) 1 ⊆ A.source)
    (himage : A '' Metric.sphere (0 : E3) 1 = Metric.sphere (0 : E3) 1) :
    ∃ f : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞,
      (∀ z : S2, (f z : E3) = A z) ∧ (∀ z : S2, (f.symm z : E3) = A.symm z) := by
  let _ : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
  have htarget : Metric.sphere (0 : E3) 1 ⊆ A.target := by
    rw [← himage]
    rintro y ⟨z, hz, rfl⟩
    exact A.map_source' (hsource hz)
  have hA (z : S2) : A z ∈ Metric.sphere (0 : E3) 1 :=
    himage.subset (mem_image_of_mem A z.property)
  have hAi (z : S2) : A.symm z ∈ Metric.sphere (0 : E3) 1 := by
    obtain ⟨w, hw, heq⟩ := himage.symm.subset z.property
    have hleft : A.symm z = w := by
      rw [← heq]
      exact A.left_inv' (hsource hw)
    rwa [hleft]
  have hsmooth : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun z : S2 => A z) := by
    apply contMDiffOn_univ.mp
    exact A.contMDiffOn_toFun.comp (contMDiff_coe_sphere (E := E3) (n := 2)).contMDiffOn (fun z _ => hsource z.property)
  have hsmoothi : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun z : S2 => A.symm z) := by
    apply contMDiffOn_univ.mp
    exact A.contMDiffOn_invFun.comp (contMDiff_coe_sphere (E := E3) (n := 2)).contMDiffOn (fun z _ => htarget z.property)
  let f : Diffeomorph (𝓡 2) (𝓡 2) S2 S2 ∞ := {
    toFun := fun z => ⟨A z, hA z⟩
    invFun := fun z => ⟨A.symm z, hAi z⟩
    left_inv := fun z => Subtype.ext (A.left_inv' (hsource z.property))
    right_inv := fun z => Subtype.ext (A.right_inv' (htarget z.property))
    contMDiff_toFun := hsmooth.codRestrict_sphere hA
    contMDiff_invFun := hsmoothi.codRestrict_sphere hAi }
  exact ⟨f, fun _ => rfl, fun _ => rfl⟩

end DifferentialGeometry.Topology.Manifold

end

end
end
-- ====== end DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/Sphere.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/SphereGermExtension.lean ======
section


section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_diffeomorph_eqOn_neighborhood_of_sphere_preserving_partialDiffeomorph
    (A : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hsource : sphere (0 : E3) 1 ⊆ A.source)
    (himage : A '' sphere (0 : E3) 1 = sphere (0 : E3) 1)
    (hmap : MapsTo A (closedBall (0 : E3) 1 ∩ A.source) (closedBall (0 : E3) 1)) :
    ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 ∧
      ∃ V : Set E3, IsOpen V ∧ sphere (0 : E3) 1 ⊆ V ∧ V ⊆ A.source ∧ EqOn D A V := by
  obtain ⟨f, hf, _hfi⟩ := exists_sphere_diffeomorph_of_partialDiffeomorph A hsource himage
  obtain ⟨D, hnorm, hD⟩ := exists_norm_preserving_diffeomorph_extension_sphere f
  let B := A.trans D.symm.toPartialDiffeomorph
  have hBsource : B.source = A.source := by
    ext x
    change (x ∈ A.source ∧ A x ∈ (univ : Set E3)) ↔ x ∈ A.source
    exact ⟨And.left, fun hx => ⟨hx, mem_univ _⟩⟩
  have hBfixed : EqOn B id (sphere (0 : E3) 1) := by
    intro x hx
    change D.symm (A x) = x
    rw [← hf ⟨x, hx⟩, ← hD ⟨x, hx⟩]
    exact D.symm_apply_apply x
  have hDinvnorm (x : E3) : ‖D.symm x‖ = ‖x‖ := by
    rw [← hnorm (D.symm x), D.apply_symm_apply]
  have hBmap : MapsTo B (closedBall (0 : E3) 1 ∩ B.source) (closedBall (0 : E3) 1) := by
    intro x hx
    change D.symm (A x) ∈ closedBall (0 : E3) 1
    rw [mem_closedBall_zero_iff, hDinvnorm]
    have hh := hmap ⟨hx.1, hx.2.1⟩
    exact mem_closedBall_zero_iff.mp hh
  obtain ⟨V, hVo, hSV, hVB, H, _hH, _hHi, _hH0, hH, _hfixed, hball, _hsupport⟩ :=
    B.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood zero_lt_one
      (by rw [hBsource]; exact hsource) hBfixed hBmap isOpen_univ (subset_univ _)
  have hDball : D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_closedBall_zero_iff, hnorm] using hx
    · intro hy
      exact ⟨D.symm y, by simpa only [mem_closedBall_zero_iff, hDinvnorm] using hy, D.apply_symm_apply y⟩
  refine ⟨(H 1).trans D, ?_, V, hVo, hSV, hVB.trans hBsource.le, ?_⟩
  · change (D ∘ H 1) '' closedBall (0 : E3) 1 = _
    rw [image_comp, hball 1 ⟨zero_le_one, le_rfl⟩, hDball]
  · intro x hx
    change D (H 1 x) = A x
    rw [hH hx]
    exact D.apply_symm_apply (A x)

theorem exists_diffeomorph_eqOn_neighborhood_of_sphere_preserving_partialDiffeomorph_of_compl_ball
    (A : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞)
    (hsource : sphere (0 : E3) 1 ⊆ A.source)
    (himage : A '' sphere (0 : E3) 1 = sphere (0 : E3) 1)
    (hmap : MapsTo A ((ball (0 : E3) 1)ᶜ ∩ A.source) (ball (0 : E3) 1)ᶜ) :
    ∃ D : Diffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞,
      D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 ∧
      ∃ V : Set E3, IsOpen V ∧ sphere (0 : E3) 1 ⊆ V ∧ V ⊆ A.source ∧ EqOn D A V := by
  obtain ⟨f, hf, _hfi⟩ := exists_sphere_diffeomorph_of_partialDiffeomorph A hsource himage
  obtain ⟨D, hnorm, hD⟩ := exists_norm_preserving_diffeomorph_extension_sphere f
  let B := A.trans D.symm.toPartialDiffeomorph
  have hBsource : B.source = A.source := by
    ext x
    change (x ∈ A.source ∧ A x ∈ (univ : Set E3)) ↔ x ∈ A.source
    exact ⟨And.left, fun hx => ⟨hx, mem_univ _⟩⟩
  have hBfixed : EqOn B id (sphere (0 : E3) 1) := by
    intro x hx
    change D.symm (A x) = x
    rw [← hf ⟨x, hx⟩, ← hD ⟨x, hx⟩]
    exact D.symm_apply_apply x
  have hDinvnorm (x : E3) : ‖D.symm x‖ = ‖x‖ := by
    rw [← hnorm (D.symm x), D.apply_symm_apply]
  have hBmap : MapsTo B ((ball (0 : E3) 1)ᶜ ∩ B.source) (ball (0 : E3) 1)ᶜ := by
    intro x hx
    change D.symm (A x) ∉ ball (0 : E3) 1
    rw [mem_ball_zero_iff, hDinvnorm]
    have hh := hmap ⟨hx.1, hx.2.1⟩
    intro hlt
    exact hh (mem_ball_zero_iff.mpr hlt)
  obtain ⟨V, hVo, hSV, hVB, H, _hH, _hHi, _hH0, hH, _hfixed, hball, _hsupport⟩ :=
    B.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood_of_mapsTo_compl_ball zero_lt_one
      (by rw [hBsource]; exact hsource) hBfixed hBmap isOpen_univ (subset_univ _)
  have hDball : D '' closedBall (0 : E3) 1 = closedBall (0 : E3) 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_closedBall_zero_iff, hnorm] using hx
    · intro hy
      exact ⟨D.symm y, by simpa only [mem_closedBall_zero_iff, hDinvnorm] using hy, D.apply_symm_apply y⟩
  refine ⟨(H 1).trans D, ?_, V, hVo, hSV, hVB.trans hBsource.le, ?_⟩
  · change (D ∘ H 1) '' closedBall (0 : E3) 1 = _
    rw [image_comp, hball 1 ⟨zero_le_one, le_rfl⟩, hDball]
  · intro x hx
    change D (H 1 x) = A x
    rw [hH hx]
    exact D.apply_symm_apply (A x)

end DifferentialGeometry.Topology.Manifold

end

end
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/SphereGermExtension.lean ======
