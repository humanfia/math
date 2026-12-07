-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianCoordinates.lean, DifferentialGeometry/Topology/Manifold/SphereRadialDiffeomorph.lean, DifferentialGeometry/Topology/Manifold/SphereRadialChartSign.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Tactic.Linarith
import Submission.DG.Analysis.Calculus.Derivative.Coordinates.JacobianSign
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Topology.Manifold.SphereDirection
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Submission.DG.Topology.Manifold.SphereRadialChart

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianCoordinates.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem det_fderiv_pos_iff_of_coordinate_conjugacy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (hc : IsPreconnected c.source) (f g : E → E) {a : E}
    (ha : a ∈ c.source) (hga : g a ∈ c.source)
    (hf : DifferentiableAt ℝ f (c a)) (hg : DifferentiableAt ℝ g a)
    (heq : f ∘ c =ᶠ[𝓝 a] c ∘ g) :
    0 < (fderiv ℝ f (c a)).toLinearMap.det ↔ 0 < (fderiv ℝ g a).toLinearMap.det := by
  have hca := ((c.contMDiffOn.contDiffOn.contDiffAt
    (c.open_source.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
  have hcga := ((c.contMDiffOn.contDiffOn.contDiffAt
    (c.open_source.mem_nhds hga)).differentiableAt (by simp)).hasFDerivAt
  have hder := ((hf.hasFDerivAt.comp a hca).congr_of_eventuallyEq heq.symm).unique
    (hcga.comp a hg.hasFDerivAt)
  have hprod : (fderiv ℝ f (c a)).toLinearMap.det * (fderiv ℝ c a).toLinearMap.det =
      (fderiv ℝ c (g a)).toLinearMap.det * (fderiv ℝ g a).toLinearMap.det := by
    rw [← LinearMap.det_comp, ← LinearMap.det_comp]
    exact congrArg (fun L : E →L[ℝ] E ↦ L.toLinearMap.det) hder
  have hsign := det_fderiv_pos_iff_of_preconnected c hc ha hga
  have hnza := det_fderiv_ne_zero_of_partialDiffeomorph c ha
  have hnzb := det_fderiv_ne_zero_of_partialDiffeomorph c hga
  rcases lt_or_gt_of_ne hnza with hneg | hpos
  · have hnegb : (fderiv ℝ c (g a)).toLinearMap.det < 0 :=
      lt_of_le_of_ne (le_of_not_gt (fun hb ↦ (not_lt_of_gt hneg) (hsign.mpr hb))) hnzb
    constructor
    · intro h
      by_contra hh
      have hleft := mul_neg_of_pos_of_neg h hneg
      have hright := mul_nonneg_of_nonpos_of_nonpos hnegb.le (le_of_not_gt hh)
      linarith
    · intro h
      by_contra hh
      have hleft := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hh) hneg.le
      have hright := mul_neg_of_neg_of_pos hnegb h
      linarith
  · have hposb := hsign.mp hpos
    constructor
    · intro h
      by_contra hh
      have hleft := mul_pos h hpos
      have hright := mul_nonpos_of_nonneg_of_nonpos hposb.le (le_of_not_gt hh)
      linarith
    · intro h
      by_contra hh
      have hleft := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hpos.le
      have hright := mul_pos hposb h
      linarith

theorem det_fderiv_pos_iff_of_equivalent_coordinates
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : F ≃L[ℝ] E) (c : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
    (hc : IsPreconnected c.source) (f : F → F) (g : E → E) {a : E}
    (ha : a ∈ c.source) (hga : g a ∈ c.source)
    (hf : DifferentiableAt ℝ f (c a)) (hg : DifferentiableAt ℝ g a)
    (heq : f ∘ c =ᶠ[𝓝 a] c ∘ g) :
    0 < (fderiv ℝ f (c a)).toLinearMap.det ↔ 0 < (fderiv ℝ g a).toLinearMap.det := by
  let C := c.trans L.toDiffeomorph.toPartialDiffeomorph
  have hCs : C.source = c.source := by
    ext x
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, mem_univ _⟩⟩
  let H : E → E := fun x ↦ L (f (L.symm x))
  have hLin : L.symm (C a) = c a := L.symm_apply_apply _
  have hf' : HasFDerivAt f (fderiv ℝ f (c a)) (L.symm (C a)) := by
    rw [hLin]
    exact hf.hasFDerivAt
  have hH : HasFDerivAt H ((L : F →L[ℝ] E).comp
      ((fderiv ℝ f (c a)).comp (L.symm : E →L[ℝ] F))) (C a) :=
    L.hasFDerivAt.comp (C a) (hf'.comp (C a) L.symm.hasFDerivAt)
  have hcomm : H ∘ C =ᶠ[𝓝 a] C ∘ g := by
    filter_upwards [heq] with x hx
    change L (f (L.symm (L (c x)))) = L (c (g x))
    rw [L.symm_apply_apply]
    exact congrArg L hx
  have hi := det_fderiv_pos_iff_of_coordinate_conjugacy C (hCs ▸ hc) H g
    (hCs ▸ ha) (hCs ▸ hga) hH.differentiableAt hg hcomm
  rw [hH.fderiv] at hi
  change 0 < ((L.toLinearEquiv : F →ₗ[ℝ] E).comp
    ((fderiv ℝ f (c a)).toLinearMap.comp (L.symm.toLinearEquiv : E →ₗ[ℝ] F))).det ↔ _ at hi
  have hdet := LinearMap.det_conj (fderiv ℝ f (c a)).toLinearMap L.toLinearEquiv
  change ((L.toLinearEquiv : F →ₗ[ℝ] E).comp
    ((fderiv ℝ f (c a)).toLinearMap.comp (L.symm.toLinearEquiv : E →ₗ[ℝ] F))).det = _ at hdet
  rw [hdet] at hi
  exact hi

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Derivative/Coordinates/JacobianCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereRadialDiffeomorph.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} [Fact (finrank ℝ E = n + 1)]

def sphereRadialDiffeomorph
    (f : Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (sphere (0 : E) 1) ∞) :
    PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞ where
  toFun := sphereRadialExtension f
  invFun := sphereRadialExtension f.symm
  source := {0}ᶜ
  target := {0}ᶜ
  map_source' := by
    intro x hx
    change sphereRadialExtension f x ≠ 0
    intro h
    have hn := norm_sphereRadialExtension f x
    rw [h, norm_zero] at hn
    exact hx (norm_eq_zero.mp hn.symm)
  map_target' := by
    intro x hx
    change sphereRadialExtension f.symm x ≠ 0
    intro h
    have hn := norm_sphereRadialExtension f.symm x
    rw [h, norm_zero] at hn
    exact hx (norm_eq_zero.mp hn.symm)
  left_inv' := by
    intro x _
    have heq : f.symm ∘ f = id := funext f.symm_apply_apply
    have h := sphereRadialExtension_comp (f : _ → _) (f.symm : _ → _)
    rw [heq, sphereRadialExtension_id] at h
    exact (congrFun h x).symm
  right_inv' := by
    intro x _
    have heq : f ∘ f.symm = id := funext f.apply_symm_apply
    have h := sphereRadialExtension_comp (f.symm : _ → _) (f : _ → _)
    rw [heq, sphereRadialExtension_id] at h
    exact (congrFun h x).symm
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun := (contDiffOn_sphereRadialExtension f f.contMDiff).contMDiffOn
  contMDiffOn_invFun := (contDiffOn_sphereRadialExtension f.symm f.symm.contMDiff).contMDiffOn

theorem det_fderiv_sphereRadialExtension_ne_zero
    (f : Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (sphere (0 : E) 1) ∞)
    {x : E} (hx : x ≠ 0) :
    (fderiv ℝ (sphereRadialExtension f) x).toLinearMap.det ≠ 0 :=
  DifferentialGeometry.Analysis.det_fderiv_ne_zero_of_partialDiffeomorph (sphereRadialDiffeomorph f) hx

theorem det_fderiv_sphereRadialExtension_pos_iff
    (hrank : 1 < Module.rank ℝ E)
    (f : Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (sphere (0 : E) 1) ∞)
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 < (fderiv ℝ (sphereRadialExtension f) x).toLinearMap.det ↔
      0 < (fderiv ℝ (sphereRadialExtension f) y).toLinearMap.det :=
  DifferentialGeometry.Analysis.det_fderiv_pos_iff_of_preconnected (sphereRadialDiffeomorph f)
    (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected hx hy

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereRadialDiffeomorph.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereRadialChartSign.lean ======
section


noncomputable section
open Set Metric Filter Topology Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem det_radial_pos_iff_det_chart_pos
    (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ)
    (htarget : e.target = univ)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ e.source) (hfv : f v ∈ e.source) :
    0 < (fderiv ℝ (sphereRadialExtension f) (v : EuclideanSpace ℝ (Fin 3))).toLinearMap.det ↔
      0 < (fderiv ℝ (fun z ↦ e (f (e.symm z))) (e v)).toLinearMap.det := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨c, hcs, hcfor, _, _⟩ := exists_smooth_radial_chart e htarget he hei
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let a : ℝ × ℂ := (1, e v)
  let F := sphereRadialExtension f
  let g : ℂ → ℂ := fun z ↦ e (f (e.symm z))
  let G : ℝ × ℂ → ℝ × ℂ := fun q ↦ (q.1, g q.2)
  let U : Set ℂ := (fun z ↦ f (e.symm z)) ⁻¹' e.source
  have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm := contMDiffOn_univ.mp (htarget ▸ hei)
  have hU : IsOpen U := e.open_source.preimage (f.continuous.comp hi.continuous)
  have hevU : e v ∈ U := by
    change f (e.symm (e v)) ∈ e.source
    rw [e.left_inv hv]
    exact hfv
  have hg : ContDiffOn ℝ ∞ g U :=
    (he.comp (f.contMDiff.comp hi).contMDiffOn (fun _ hz ↦ hz)).contDiffOn
  have hga : HasFDerivAt g (fderiv ℝ g (e v)) (e v) :=
    ((hg.contDiffAt (hU.mem_nhds hevU)).differentiableAt (by simp)).hasFDerivAt
  have hgsnd : HasFDerivAt (fun q : ℝ × ℂ ↦ g q.2)
      ((fderiv ℝ g (e v)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) a := by
    dsimp only [a]
    convert hga.comp (1, e v) (show HasFDerivAt (Prod.snd : ℝ × ℂ → ℂ)
      (ContinuousLinearMap.snd ℝ ℝ ℂ) (1, e v) from hasFDerivAt_snd) using 1
    rfl
  have hG : HasFDerivAt G ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g (e v))) a :=
    hasFDerivAt_fst.prodMk hgsnd
  have hca : c a = (v : EuclideanSpace ℝ (Fin 3)) := by
    rw [hcfor]
    change (1 : ℝ) • (e.symm (e v) : EuclideanSpace ℝ (Fin 3)) = _
    rw [e.left_inv hv, one_smul]
  have hF : DifferentiableAt ℝ F (c a) := by
    rw [hca]
    exact ((contDiffOn_sphereRadialExtension f f.contMDiff).contDiffAt
      (isOpen_compl_singleton.mem_nhds (ne_zero_of_mem_unit_sphere v))).differentiableAt (by simp)
  have hcomm : F ∘ c =ᶠ[𝓝 a] c ∘ G := by
    have haU : a ∈ Ioi (0 : ℝ) ×ˢ U := ⟨show (0 : ℝ) < 1 from zero_lt_one, hevU⟩
    filter_upwards [(isOpen_Ioi.prod hU).mem_nhds haU] with q hq
    change F (c q) = c (G q)
    rw [hcfor, hcfor]
    change sphereRadialExtension f (q.1 • (e.symm q.2 : EuclideanSpace ℝ (Fin 3))) =
      q.1 • (e.symm (e (f (e.symm q.2))) : EuclideanSpace ℝ (Fin 3))
    rw [sphereRadialExtension_pos_smul _ _ hq.1, e.left_inv hq.2]
  have hconn : IsPreconnected c.source := by
    rw [hcs]
    exact (convex_Ioi (0 : ℝ)).isPreconnected.prod convex_univ.isPreconnected
  have ha : a ∈ c.source := hcs ▸ ⟨show (0 : ℝ) < 1 from zero_lt_one, mem_univ _⟩
  have hGa : G a ∈ c.source := hcs ▸ ⟨show (0 : ℝ) < 1 from zero_lt_one, mem_univ _⟩
  have hsign := DifferentialGeometry.Analysis.det_fderiv_pos_iff_of_equivalent_coordinates
    L c hconn F G ha hGa hF hG.differentiableAt hcomm
  rw [hca, hG.fderiv] at hsign
  change 0 < (fderiv ℝ F (v : EuclideanSpace ℝ (Fin 3))).toLinearMap.det ↔
    0 < (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fderiv ℝ g (e v)).toLinearMap).det at hsign
  simpa only [LinearMap.det_prodMap, LinearMap.det_id, one_mul] using hsign

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereRadialChartSign.lean ======
