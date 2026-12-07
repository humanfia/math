-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarIsotopyJacobian.lean, DifferentialGeometry/Topology/Manifold/ChartCentering.lean, DifferentialGeometry/Topology/Manifold/SpherePointIsotopy.lean, DifferentialGeometry/Topology/Manifold/SphereChartIsotopy.lean, DifferentialGeometry/Topology/Manifold/SphereRadialIsotopy.lean, DifferentialGeometry/Topology/Manifold/SphereOrientationIsotopy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.Manifold.PlanarChartGermIsotopy
import Submission.DG.Topology.Manifold.SphereFixedPointIsotopy
import Submission.DG.Topology.Manifold.ChartSupportedExtension
import Submission.DG.Analysis.ODE.Flow.Planar.CompactPointMotion
import Submission.DG.Topology.Manifold.SphereRadialChartSign

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarIsotopyJacobian.lean ======
section


noncomputable section
open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis

theorem det_fderiv_pos_of_planar_isotopy
    (D : ℝ → Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    (hD : ContDiff ℝ ∞ (fun q : ℝ × ℂ ↦ D q.1 q.2))
    (hzero : D 0 = Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞) (p : ℝ) (z : ℂ) :
    0 < (fderiv ℝ (D p) z).toLinearMap.det := by
  let h : ℝ × ℂ → ℂ := fun q ↦ D q.1 q.2
  let d : ℝ → ℝ := fun t ↦ (fderiv ℝ (D t) z).toLinearMap.det
  have hcol (t : ℝ) (w : ℂ) : fderiv ℝ (D t) z w = fderiv ℝ h (t, z) (0, w) := by
    have hd := ((hD.differentiable (by simp) (t, z)).hasFDerivAt.comp z
      ((hasFDerivAt_const t z).prodMk (hasFDerivAt_id z))).fderiv
    exact congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L w) hd
  have hcf (w : ℂ) : Continuous (fun t : ℝ ↦ fderiv ℝ h (t, z) (0, w)) :=
    ((hD.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have hdc : Continuous d := by
    have hd (t : ℝ) : d t =
        (fderiv ℝ h (t, z) (0, 1)).re * (fderiv ℝ h (t, z) (0, Complex.I)).im -
        (fderiv ℝ h (t, z) (0, Complex.I)).re * (fderiv ℝ h (t, z) (0, 1)).im := by
      dsimp only [d]
      rw [det_complex_real_linearMap]
      change (fderiv ℝ (D t) z 1).re * (fderiv ℝ (D t) z Complex.I).im -
        (fderiv ℝ (D t) z Complex.I).re * (fderiv ℝ (D t) z 1).im = _
      rw [hcol, hcol]
    simp_rw [show d = _ from funext hd]
    exact ((Complex.continuous_re.comp (hcf 1)).mul (Complex.continuous_im.comp (hcf Complex.I))).sub
      ((Complex.continuous_re.comp (hcf Complex.I)).mul (Complex.continuous_im.comp (hcf 1)))
  have hdnz (t : ℝ) : d t ≠ 0 := by
    let A := fderiv ℝ (D t) z
    let B := fderiv ℝ (D t).symm (D t z)
    have hA : HasFDerivAt (D t) A z :=
      ((D t).contMDiff.contDiff.differentiable (by simp) z).hasFDerivAt
    have hB : HasFDerivAt (D t).symm B (D t z) :=
      ((D t).symm.contMDiff.contDiff.differentiable (by simp) (D t z)).hasFDerivAt
    have hBA : B.comp A = ContinuousLinearMap.id ℝ ℂ := by
      have hc := hB.comp z hA
      have he : (D t).symm ∘ D t = id := funext (D t).symm_apply_apply
      rw [he] at hc
      exact hc.unique (hasFDerivAt_id z)
    have hprod : B.toLinearMap.det * A.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      change (B.comp A).toLinearMap.det = 1
      rw [hBA]
      simp
    intro hdt
    change A.toLinearMap.det = 0 at hdt
    rw [hdt, mul_zero] at hprod
    exact zero_ne_one hprod
  have hd0 : d 0 = 1 := by
    change (fderiv ℝ (D 0) z).toLinearMap.det = 1
    rw [hzero]
    change (fderiv ℝ (id : ℂ → ℂ) z).toLinearMap.det = 1
    simp
  change 0 < d p
  by_contra hp
  obtain ⟨t, ht⟩ := intermediate_value_univ p 0 hdc
    (show (0 : ℝ) ∈ Icc (d p) (d 0) from ⟨le_of_not_gt hp, by rw [hd0]; norm_num⟩)
  exact hdnz t ht

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/PlanarIsotopyJacobian.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ChartCentering.lean ======
section


noncomputable section
open Set Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_smooth_chart_centered
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H}
    (e : OpenPartialHomeomorph M E) (htarget : e.target = univ)
    (he : ContMDiffOn I 𝓘(ℝ, E) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, E) I ∞ e.symm e.target)
    (x : M) (hx : x ∈ e.source) :
    ∃ c : OpenPartialHomeomorph M E, c.source = e.source ∧ c.target = univ ∧
      c x = 0 ∧ c.symm 0 = x ∧
      ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source ∧
      ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := by
  let c := e.trans (Homeomorph.subRight (e x)).toOpenPartialHomeomorph
  have hs : c.source = e.source := by simp [c]
  have ht : c.target = univ := by simp [c, htarget]
  have hc : c x = 0 := by change e x - e x = 0; exact sub_self _
  have hci : c.symm 0 = x := by rw [← hc]; exact c.left_inv (hs ▸ hx)
  refine ⟨c, hs, ht, hc, hci, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ e.source := hs ▸ hy
    exact ((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp y
      (he.contMDiffAt (e.open_source.mem_nhds hy'))).contMDiffWithinAt
  · intro z _
    have hi : ContMDiff 𝓘(ℝ, E) I ∞ e.symm := contMDiffOn_univ.mp (htarget ▸ hei)
    exact (hi.contMDiffAt.comp z
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt).contMDiffWithinAt

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/ChartCentering.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SpherePointIsotopy.lean ======
section


noncomputable section
open Set Metric Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_smooth_planar_chart_containing_pair
    (a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ,
      a ∈ e.source ∧ b ∈ e.source ∧ e.target = univ ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target := by
  obtain ⟨e₀, _, het, _, _⟩ := exists_smooth_planar_chart_sphere a
  let : Infinite (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Infinite.of_surjective e₀ (e₀.surjective_of_target_eq_univ het)
  obtain ⟨v, hv⟩ := ((finite_singleton b).insert a).exists_notMem
  obtain ⟨e, hes, het, he, hei⟩ := exists_smooth_planar_chart_sphere v
  refine ⟨e, ?_, ?_, het, he, hei⟩
  · rw [hes]
    intro h
    exact hv (Or.inl (mem_singleton_iff.mp h).symm)
  · rw [hes]
    intro h
    exact hv (Or.inr (mem_singleton_iff.mpr (mem_singleton_iff.mp h).symm))

theorem exists_sphere_isotopy_moving_point
    (a b : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = Diffeomorph.refl (𝓡 2) _ ∞ ∧ J 1 a = b := by
  obtain ⟨e, ha, hb, het, he, hei⟩ := exists_smooth_planar_chart_containing_pair a b
  obtain ⟨D, hD, hDi, hD0, hmove, K, hK, hfix⟩ :=
    DifferentialGeometry.Analysis.exists_compact_isotopy_moving_point (e a) (e b)
  obtain ⟨J, hJ, hJi, hJe, _, _, _⟩ :=
    exists_diffeomorph_extension_of_chart_family e het he hei D hD hDi hK hfix
  refine ⟨J, hJ, hJi, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    rw [(hJe 0 x).1, hD0]
    change extendChartById e (id : ℂ → ℂ) x = x
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e id x = e.symm (e x) from ite_eq_left hx).trans (e.left_inv hx)
    · exact ite_eq_right hx
  · rw [(hJe 1 a).1]
    have hx : extendChartById e (D 1) a = e.symm (D 1 (e a)) := ite_eq_left ha
    rw [hx, hmove, e.left_inv hb]

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SpherePointIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereChartIsotopy.lean ======
section


noncomputable section
open Set Metric Filter Topology Manifold
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem exists_sphere_isotopy_of_positive_chart_derivative
    (e : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ)
    (htarget : e.target = univ)
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm e.target)
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hv : v ∈ e.source) (hev : e v = 0) (hfv : f v ∈ e.source)
    (hpos : 0 < (fderiv ℝ (fun z ↦ e (f (e.symm z))) 0).toLinearMap.det) :
    ∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞ := by
  have hiv : e.symm 0 = v := by rw [← hev]; exact e.left_inv hv
  have hi : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e.symm := contMDiffOn_univ.mp (htarget ▸ hei)
  obtain ⟨D, hD, hDi, hD0, hmove, K, hK, hDfix⟩ :=
    DifferentialGeometry.Analysis.exists_compact_isotopy_moving_point (e (f v)) (0 : ℂ)
  obtain ⟨B, hB, hBi, hBe, _, _, _⟩ :=
    exists_diffeomorph_extension_of_chart_family e htarget he hei D hD hDi hK hDfix
  have hB0 : B 0 = Diffeomorph.refl (𝓡 2) _ ∞ := by
    apply Diffeomorph.ext
    intro x
    rw [(hBe 0 x).1, hD0]
    change extendChartById e (id : ℂ → ℂ) x = x
    by_cases hx : x ∈ e.source
    · exact (show extendChartById e id x = e.symm (e x) from ite_eq_left hx).trans (e.left_inv hx)
    · exact ite_eq_right hx
  let g := f.trans (B 1)
  have hgv : g v = v := by
    change B 1 (f v) = v
    rw [(hBe 1 (f v)).1]
    have hx : extendChartById e (D 1) (f v) = e.symm (D 1 (e (f v))) := ite_eq_left hfv
    rw [hx, hmove, hiv]
  let F : ℂ → ℂ := fun z ↦ e (f (e.symm z))
  let G : ℂ → ℂ := fun z ↦ e (g (e.symm z))
  let U : Set ℂ := (fun z ↦ f (e.symm z)) ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage (f.continuous.comp hi.continuous)
  have h0U : (0 : ℂ) ∈ U := by
    change f (e.symm 0) ∈ e.source
    simpa only [hiv] using hfv
  have hF : ContDiffOn ℝ ∞ F U :=
    (he.comp (f.contMDiff.comp hi).contMDiffOn (fun _ hz ↦ hz)).contDiffOn
  have hGeq : G =ᶠ[𝓝 0] (D 1) ∘ F := by
    filter_upwards [hU.mem_nhds h0U] with z hz
    change e (B 1 (f (e.symm z))) = D 1 (F z)
    rw [(hBe 1 (f (e.symm z))).1]
    have hx : extendChartById e (D 1) (f (e.symm z)) =
        e.symm (D 1 (e (f (e.symm z)))) := ite_eq_left hz
    rw [hx, e.right_inv (htarget ▸ mem_univ _)]
  have hGpos : 0 < (fderiv ℝ G 0).toLinearMap.det := by
    have hFA := ((hF.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
    have hDA := ((D 1).contMDiff.contDiff.differentiable (by simp) (F 0)).hasFDerivAt
    have hGA := (hDA.comp 0 hFA).congr_of_eventuallyEq hGeq
    rw [hGA.fderiv]
    change 0 < ((fderiv ℝ (D 1) (F 0)).toLinearMap.comp
      (fderiv ℝ F 0).toLinearMap).det
    rw [LinearMap.det_comp]
    exact mul_pos (DifferentialGeometry.Analysis.det_fderiv_pos_of_planar_isotopy D hD hD0 1 (F 0)) hpos
  obtain ⟨H, hH, hHi, hH0, hH1⟩ :=
    exists_sphere_isotopy_of_positive_fixed_point_chart e htarget he hei g v hv hev hgv hGpos
  let J (p : ℝ) := (H p).trans (B (1 - p)).symm
  have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - q.1) :=
    contMDiff_const.sub contMDiff_fst
  have hJ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) :=
    hBi.comp (ht.prodMk hH)
  have hJi : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
      (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) :=
    hHi.comp (contMDiff_fst.prodMk (hB.comp (ht.prodMk contMDiff_snd)))
  refine ⟨J, hJ, hJi, ?_, ?_⟩
  · apply Diffeomorph.ext
    intro x
    change (B (1 - 0)).symm (H 0 x) = f x
    rw [sub_zero, hH0]
    exact (B 1).symm_apply_apply (f x)
  · apply Diffeomorph.ext
    intro x
    change (B (1 - 1)).symm (H 1 x) = x
    rw [sub_self, hB0, hH1]
    rfl

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereChartIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereRadialIsotopy.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem det_fderiv_sphereRadialExtension_pos_of_isotopy
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (D : ℝ → Diffeomorph (𝓡 n) (𝓡 n) (sphere (0 : E) 1) (sphere (0 : E) 1) ∞)
    (hD : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞
      (fun q : ℝ × sphere (0 : E) 1 ↦ D q.1 q.2))
    (hzero : D 0 = Diffeomorph.refl (𝓡 n) _ ∞) (p : ℝ) {x : E} (hx : x ≠ 0) :
    0 < (fderiv ℝ (sphereRadialExtension (D p)) x).toLinearMap.det := by
  let F : ℝ × E → E := fun q ↦ sphereRadialExtension (D q.1) q.2
  let U : Set (ℝ × E) := {q | q.2 ≠ 0}
  have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  have hF : ContDiffOn ℝ ∞ F U :=
    contDiffOn_sphereRadialExtension_family (n := n) (fun t ↦ (D t : _ → _)) hD
  have hder (t : ℝ) : fderiv ℝ (sphereRadialExtension (D t)) x =
      (fderiv ℝ F (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have hd := ((hF.contDiffAt (hU.mem_nhds (show (t, x) ∈ U from hx))).differentiableAt
      (by simp)).hasFDerivAt
    exact (hd.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  have hcF : Continuous (fun t : ℝ ↦ fderiv ℝ F (t, x)) :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ hx)
  let d : ℝ → ℝ := fun t ↦ (fderiv ℝ (sphereRadialExtension (D t)) x).toLinearMap.det
  have hd : Continuous d := by
    have heq : d = fun t ↦ ((fderiv ℝ F (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ E)).toLinearMap.det := funext (fun t ↦ by rw [← hder])
    rw [heq]
    exact ContinuousLinearMap.continuous_det.comp (hcF.clm_comp continuous_const)
  have hd0 : d 0 = 1 := by
    change (fderiv ℝ (sphereRadialExtension (D 0)) x).toLinearMap.det = 1
    rw [hzero]
    change (fderiv ℝ (sphereRadialExtension id) x).toLinearMap.det = 1
    rw [sphereRadialExtension_id]
    simp
  change 0 < d p
  by_contra hp
  obtain ⟨t, ht⟩ := intermediate_value_univ p 0 hd
    (show (0 : ℝ) ∈ Icc (d p) (d 0) from ⟨le_of_not_gt hp, by rw [hd0]; exact zero_le_one⟩)
  exact det_fderiv_sphereRadialExtension_ne_zero (D t) hx ht

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereRadialIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SphereOrientationIsotopy.lean ======
section


noncomputable section
open Set Metric Manifold Module
open scoped ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem sphere_isotopy_iff_positive_radial_derivative
    (f : Diffeomorph (𝓡 2) (𝓡 2)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ J : ℝ → Diffeomorph (𝓡 2) (𝓡 2)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞,
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ J q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (J q.1).symm q.2) ∧
      J 0 = f ∧ J 1 = Diffeomorph.refl (𝓡 2) _ ∞) ↔
    0 < (fderiv ℝ (sphereRadialExtension f) (v : EuclideanSpace ℝ (Fin 3))).toLinearMap.det := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  constructor
  · rintro ⟨J, hJ, _, hJ0, hJ1⟩
    let D (p : ℝ) := J (1 - p)
    have ht : ContMDiff (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ 1 - q.1) :=
      contMDiff_const.sub contMDiff_fst
    have hD : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ D q.1 q.2) :=
      hJ.comp (ht.prodMk contMDiff_snd)
    have hD0 : D 0 = Diffeomorph.refl (𝓡 2) _ ∞ := by simpa [D] using hJ1
    have hp := det_fderiv_sphereRadialExtension_pos_of_isotopy D hD hD0 1
      (ne_zero_of_mem_unit_sphere v)
    simpa only [D, sub_self, hJ0] using hp
  · intro hp
    obtain ⟨e₀, hv₀, hfv₀, het₀, he₀, hei₀⟩ := exists_smooth_planar_chart_containing_pair v (f v)
    obtain ⟨e, hes, het, hev, _, he, hei⟩ :=
      exists_smooth_chart_centered e₀ het₀ he₀ hei₀ v hv₀
    have hv : v ∈ e.source := hes ▸ hv₀
    have hfv : f v ∈ e.source := hes ▸ hfv₀
    have hc := (det_radial_pos_iff_det_chart_pos e het he hei f v hv hfv).mp hp
    rw [hev] at hc
    exact exists_sphere_isotopy_of_positive_chart_derivative e het he hei f v hv hev hfv hc

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/SphereOrientationIsotopy.lean ======
