-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Diffeomorph/SphereCollar.lean, DifferentialGeometry/Topology/Diffeomorph/IsotopyInterpolation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Submission.DG.Analysis.Calculus.BallBoundary
import Submission.DG.Tensor.LinearAlgebra.HyperplaneInterpolation
import Submission.DG.Analysis.Calculus.Inverse.CoordinateDerivativeEquiv
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Fiberwise
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Submission.DG.Topology.Diffeomorph.CompactLocalIsotopy
import Submission.DG.Topology.Homeomorph.LevelIsotopy
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Submission.DG.Analysis.Calculus.SmoothExtension.ConvexOpen

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/SphereCollar.lean ======
section


open Set Metric Filter
open scoped Topology RealInnerProductSpace ContDiff Manifold

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem hasFDerivAt_radial_extension {f : E → E} {L : E →L[ℝ] E} {x : E}
    (hf : HasFDerivAt f L x) (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y => ‖y‖ • f (‖y‖⁻¹ • y))
      ((innerSL ℝ x).smulRight (f x) +
        L.comp (ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x)) x := by
  have hn : HasFDerivAt (fun y : E => ‖y‖) (innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by rw [hx]; norm_num)
    convert! h using 1
    · ext y
      simp only [Real.sqrt_sq (norm_nonneg y)]
    · ext v
      simp [hx, two_smul]
      ring
  have hni : HasFDerivAt (fun y : E => ‖y‖⁻¹)
      (-(innerSL ℝ x)) x := by
    convert! (hasDerivAt_inv (by rw [hx]; norm_num)).comp_hasFDerivAt x hn using 1
    rw [hx]
    simp
  have hnrm : HasFDerivAt (fun y : E => ‖y‖⁻¹ • y)
      (ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x) x := by
    convert! hni.smul (hasFDerivAt_id x) using 1
    ext v
    simp [hx, sub_eq_add_neg]
  have hfx : HasFDerivAt f L (‖x‖⁻¹ • x) := by simpa only [hx, inv_one, one_smul] using hf
  convert! hn.smul (hfx.comp (f := fun y : E => ‖y‖⁻¹ • y) x hnrm) using 1
  simp [hx, add_comm]

theorem injective_fderiv_radial_interpolation
    (B : E ≃ₘ[ℝ] E) (hB : MapsTo B (closedBall 0 1) (closedBall 0 1))
    {x : E} (hx : ‖x‖ = 1) (hBx : ‖B x‖ = 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (fun y => (1 - t) • B y + t • (‖y‖ • B (‖y‖⁻¹ • y))) x) := by
  let A := fderiv ℝ B x
  have hA : HasFDerivAt B A x := (B.contMDiff.contDiff.differentiable (by simp) x).hasFDerivAt
  have hAbij : Function.Bijective A :=
    DifferentialGeometry.Analysis.bijective_fderiv_of_partialDiffeomorph
      B.toPartialDiffeomorph (mem_univ x)
  let R : E →L[ℝ] E := (innerSL ℝ x).smulRight (B x) +
    A.comp (ContinuousLinearMap.id ℝ E - (innerSL ℝ x).smulRight x)
  have hR : HasFDerivAt (fun y => ‖y‖ • B (‖y‖⁻¹ • y)) R x :=
    hasFDerivAt_radial_extension hA hx
  have hd : HasFDerivAt (fun y => (1 - t) • B y + t • (‖y‖ • B (‖y‖⁻¹ • y)))
      ((1 - t) • A + t • R) x := by
    convert! (hA.const_smul (1 - t)).add (hR.const_smul t) using 1
  rw [hd.fderiv]
  obtain ⟨a, ha, hnormal⟩ := hA.exists_pos_inner_eq_mul_inner_of_mapsTo_closedBall
    hAbij.surjective zero_lt_one zero_lt_one (by simpa using hx) (by simpa using hBx) hB
  simp only [sub_zero] at hnormal
  have hRapply (v : E) : R v = ⟪x, v⟫ • B x + A (v - ⟪x, v⟫ • x) := rfl
  have hRnormal (v : E) : ⟪B x, R v⟫ = ⟪x, v⟫ := by
    rw [hRapply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hBx, hnormal, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  exact A.toLinearMap.injective_convex_combination_of_eqOn_ker R.toLinearMap
    (innerSL ℝ x).toLinearMap (innerSL ℝ (B x)).toLinearMap hAbij.injective
    (fun v hv => by
      change A v = R v
      change ⟪x, v⟫ = 0 at hv
      rw [hRapply, hv, zero_smul, zero_smul, sub_zero, zero_add])
    ha zero_lt_one (by ext v; exact hnormal v) (by ext v; simpa using hRnormal v) ht


theorem exists_contDiff_compact_isotopy_eqOn_radial_interpolation
    [FiniteDimensional ℝ E] (B : E ≃ₘ[ℝ] E)
    (hB : B '' closedBall 0 1 = closedBall 0 1) :
    ∃ V : Set E, IsOpen V ∧ sphere 0 1 ⊆ V ∧
      ∃ Φ : ℝ → (E ≃ₘ[ℝ] E),
        ContDiff ℝ ∞ (fun z : ℝ × E => Φ z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × E => (Φ z.1).symm z.2) ∧
        Φ 0 = Diffeomorph.refl 𝓘(ℝ, E) E ∞ ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ V,
          Φ t (B x) = (1 - t) • B x + t • (‖x‖ • B (‖x‖⁻¹ • x))) ∧
        ∃ S : Set E, IsCompact S ∧ ∀ t : ℝ,
          EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ := by
  classical
  by_cases hne : (sphere (0 : E) 1).Nonempty
  · have hBsphere : B '' sphere 0 1 = sphere 0 1 := by
      change B.toHomeomorph '' sphere 0 1 = sphere 0 1
      have hB' : B.toHomeomorph '' closedBall 0 1 = closedBall 0 1 := hB
      rw [← frontier_closedBall (0 : E) one_ne_zero, B.toHomeomorph.image_frontier, hB']
    have hBx (x : E) (hx : x ∈ sphere 0 1) : ‖B x‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hBsphere.subset ⟨x, hx, rfl⟩)
    let F : ℝ × E → E := fun z => (1 - z.1) • B z.2 +
      z.1 • (‖z.2‖ • B (‖z.2‖⁻¹ • z.2))
    let U : Set (ℝ × E) := {z | z.2 ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
    have hF : ContDiffOn ℝ ∞ F U := by
      have hn : ContDiffOn ℝ ∞ (fun z : ℝ × E => ‖z.2‖) U :=
        contDiff_snd.contDiffOn.norm ℝ (fun _ hz => hz)
      have hni := hn.inv (fun z hz => norm_ne_zero_iff.mpr hz)
      exact ((contDiff_const.sub contDiff_fst).contDiffOn.smul
        (B.contMDiff.contDiff.comp contDiff_snd).contDiffOn).add
          (contDiff_fst.contDiffOn.smul (hn.smul
            (B.contMDiff.contDiff.comp_contDiffOn (hni.smul contDiff_snd.contDiffOn))))
    let G : ℝ × E → ℝ × E := fun z => (z.1, F z)
    let K : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ sphere (0 : E) 1
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_sphere 0 1)
    have hGcore (z : ℝ × E) (hz : z ∈ K) : G z = (z.1, B z.2) := by
      have hnorm := mem_sphere_zero_iff_norm.mp hz.2
      change (z.1, (1 - z.1) • B z.2 + z.1 • (‖z.2‖ • B (‖z.2‖⁻¹ • z.2))) = _
      rw [hnorm, inv_one, one_smul, one_smul, ← add_smul, sub_add_cancel, one_smul]
    have hGi : InjOn G K := by
      intro z hz w hw h
      rw [hGcore z hz, hGcore w hw] at h
      exact Prod.ext (Prod.mk.inj h).1 (B.injective (Prod.mk.inj h).2)
    have hGloc : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ × E) ∞ G K := by
      intro z
      apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_prod_of_injective_fderiv
        hU hF
      · change z.val.2 ≠ 0
        exact norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp z.property.2).trans_ne one_ne_zero)
      · exact B.injective_fderiv_radial_interpolation
          (fun x hx => hB.subset ⟨x, hx, rfl⟩)
          (mem_sphere_zero_iff_norm.mp z.property.2) (hBx z.val.2 z.property.2) z.property.1
    obtain ⟨φ, hφK, hφ⟩ :=
      DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
        hGloc hK ((nonempty_Icc.mpr zero_le_one).prod hne) hGi
    have hφfst : ∀ z ∈ φ.source, (φ z).1 = z.1 := by
      intro z _
      rw [hφ]
    obtain ⟨V, hV, hSV, _, Φ, hΦ, hΦinv, hΦ0, htrack, S, hS, _, hfix⟩ :=
      φ.exists_contDiff_compact_isotopy_eqOn_fibers hφfst (isCompact_sphere 0 1) hφK
        isOpen_univ (by simp)
    refine ⟨V, hV, hSV, Φ, hΦ, hΦinv, hΦ0, ?_, S, hS, hfix⟩
    intro t ht x hx
    have h := htrack t ht x hx
    change Φ t (φ.toFun (0, x)).2 = (φ.toFun (t, x)).2 at h
    rw [hφ] at h
    simpa only [G, F, sub_zero, one_smul, zero_smul, add_zero] using h
  · refine ⟨∅, isOpen_empty, (fun x hx => False.elim (hne ⟨x, hx⟩)),
      fun _ => Diffeomorph.refl 𝓘(ℝ, E) E ∞,
      contDiff_snd, contDiff_snd, rfl, ?_, ∅, isCompact_empty, ?_⟩
    · intro t ht x hx
      exact hx.elim
    · intro t
      exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

private theorem exists_contDiff_isotopy_radial_collar_unit
    [FiniteDimensional ℝ E] (B : E ≃ₘ[ℝ] E)
    (hB : B '' closedBall 0 1 = closedBall 0 1) :
    ∃ C : ℝ → (E ≃ₘ[ℝ] E),
      ContDiff ℝ ∞ (fun z : ℝ × E => C z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (C z.1).symm z.2) ∧
      C 0 = B ∧
      (∀ t ∈ Icc (0 : ℝ) 1, C t '' closedBall 0 1 = closedBall 0 1 ∧
        EqOn (C t) B (sphere 0 1)) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x ∈ sphere (0 : E) 1,
        ∀ s ∈ Icc (1 - δ) (1 + δ), C 1 (s • x) = s • B x := by
  obtain ⟨V, hV, hSV, Φ, hΦ, hΦinv, hΦ0, htrack, _, _, _⟩ :=
    B.exists_contDiff_compact_isotopy_eqOn_radial_interpolation hB
  have hBsphere : B '' sphere 0 1 = sphere 0 1 := by
    change B.toHomeomorph '' sphere 0 1 = sphere 0 1
    have hB' : B.toHomeomorph '' closedBall 0 1 = closedBall 0 1 := hB
    rw [← frontier_closedBall (0 : E) one_ne_zero, B.toHomeomorph.image_frontier, hB']
  have hfix (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : E) (hy : y ∈ sphere 0 1) : Φ t y = y := by
    obtain ⟨x, hx, rfl⟩ := hBsphere.symm.subset hy
    have hxnorm := mem_sphere_zero_iff_norm.mp hx
    have h := htrack t ht x (hSV hx)
    simpa only [hxnorm, inv_one, one_smul, ← add_smul, sub_add_cancel] using h
  have hΦball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Φ t '' closedBall 0 1 = closedBall 0 1 := by
    have hlevel (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        (Φ u).toHomeomorph '' {x : E | ‖x‖ = 1} = {x : E | ‖x‖ = 1} := by
      have hfix' : EqOn (Φ u).toHomeomorph id {x : E | ‖x‖ = 1} :=
        fun x hx => hfix u hu x (mem_sphere_zero_iff_norm.mpr hx)
      rw [hfix'.image_eq]
      exact image_id _
    change (Φ t).toHomeomorph '' closedBall 0 1 = closedBall 0 1
    simpa only [closedBall, dist_zero_right] using
      Homeomorph.image_sublevel_eq_of_image_level_eq (fun u => (Φ u).toHomeomorph)
        continuous_norm (fun x => (hΦ.continuous.comp
          (continuous_id.prodMk continuous_const)).continuousOn)
        (by rw [hΦ0]; rfl) hlevel t ht
  obtain ⟨ε, hε, hεV⟩ := (isCompact_sphere (0 : E) 1).exists_cthickening_subset_open hV hSV
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  refine ⟨fun t => B.trans (Φ t),
    hΦ.comp (contDiff_fst.prodMk (B.contMDiff.contDiff.comp contDiff_snd)),
    B.symm.contMDiff.contDiff.comp hΦinv, ?_, ?_, δ, hδ, min_le_right _ _, ?_⟩
  · change B.trans (Φ 0) = B
    rw [hΦ0]
    ext x
    rfl
  · intro t ht
    refine ⟨?_, ?_⟩
    · change (fun x => Φ t (B x)) '' closedBall 0 1 = closedBall 0 1
      rw [← image_image, hB, hΦball t ht]
    · intro x hx
      exact hfix t ht (B x) (hBsphere.subset ⟨x, hx, rfl⟩)
  · intro x hx s hs
    have hspos : 0 < s := by have := min_le_right ε (1 / 2 : ℝ); dsimp [δ] at hs; linarith [hs.1]
    have hxnorm := mem_sphere_zero_iff_norm.mp hx
    have hsV : s • x ∈ V := by
      apply hεV
      apply mem_cthickening_of_dist_le (s • x) x ε (sphere (0 : E) 1) hx
      rw [dist_eq_norm, show s • x - x = (s - 1) • x by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, hxnorm, mul_one]
      exact abs_le.mpr ⟨by have := min_le_left ε (1 / 2 : ℝ); dsimp [δ] at hs; linarith [hs.1],
        by have := min_le_left ε (1 / 2 : ℝ); dsimp [δ] at hs; linarith [hs.2]⟩
    have hn : ‖s • x‖ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hspos, hxnorm, mul_one]
    have heq := htrack 1 ⟨zero_le_one, le_rfl⟩ (s • x) hsV
    change Φ 1 (B (s • x)) = _
    simpa only [sub_self, zero_smul, one_smul, zero_add, hn, smul_smul,
      inv_mul_cancel₀ hspos.ne', one_mul] using heq

theorem exists_contDiff_isotopy_radial_collar_of_image_closedBall_eq
    [FiniteDimensional ℝ E] (B : E ≃ₘ[ℝ] E) (c : E) {r : ℝ} (hr : 0 < r)
    (hB : B '' closedBall c r = closedBall c r) :
    ∃ C : ℝ → (E ≃ₘ[ℝ] E),
      ContDiff ℝ ∞ (fun z : ℝ × E => C z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (C z.1).symm z.2) ∧
      C 0 = B ∧
      (∀ t ∈ Icc (0 : ℝ) 1, C t '' closedBall c r = closedBall c r ∧
        EqOn (C t) B (sphere c r)) ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x ∈ sphere c r,
        ∀ s ∈ Icc (1 - δ) (1 + δ),
          C 1 (c + s • (x - c)) = c + s • (B x - c) ∧
          (C 1).symm (c + s • (x - c)) = c + s • (B.symm x - c) := by
  let S : E ≃ₘ[ℝ] E :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E) (Units.mk0 r hr.ne')).toDiffeomorph |>.trans
      (DifferentialGeometry.Topology.translateDiffeomorph c)
  have hS (x : E) : S x = r • x + c := rfl
  have hSi (x : E) : S.symm x = r⁻¹ • (x - c) := by
    change r⁻¹ • (x + -c) = _
    rw [sub_eq_add_neg]
  have hSball : S '' closedBall 0 1 = closedBall c r := by
    change (fun x : E => r • x + c) '' closedBall 0 1 = _
    calc
      _ = (fun x : E => x + c) '' ((fun x : E => r • x) '' closedBall 0 1) := by
        rw [image_image]
      _ = closedBall c r := by
        rw [image_smul, smul_unitClosedBall_of_nonneg hr.le]
        simp
  have hSiball : S.symm '' closedBall c r = closedBall 0 1 := by
    rw [← hSball, image_image]
    simp
  let D := S.trans (B.trans S.symm)
  have hD : D '' closedBall 0 1 = closedBall 0 1 := by
    change (fun x => S.symm (B (S x))) '' closedBall 0 1 = _
    calc
      _ = S.symm '' (B '' (S '' closedBall 0 1)) := by rw [image_image, image_image]
      _ = closedBall 0 1 := by rw [hSball, hB, hSiball]
  obtain ⟨C₀, hC₀smooth, hC₀inv, hC₀zero, hC₀, δ, hδ, hδ₂, heq⟩ :=
    exists_contDiff_isotopy_radial_collar_unit D hD
  let C : ℝ → (E ≃ₘ[ℝ] E) := fun t => S.symm.trans ((C₀ t).trans S)
  have hCsmooth : ContDiff ℝ ∞ (fun z : ℝ × E => C z.1 z.2) :=
    S.contMDiff.contDiff.comp (hC₀smooth.comp
      (contDiff_fst.prodMk (S.symm.contMDiff.contDiff.comp contDiff_snd)))
  have hCinv : ContDiff ℝ ∞ (fun z : ℝ × E => (C z.1).symm z.2) :=
    S.contMDiff.contDiff.comp (hC₀inv.comp
      (contDiff_fst.prodMk (S.symm.contMDiff.contDiff.comp contDiff_snd)))
  have hCzero : C 0 = B := by
    ext x
    change S (C₀ 0 (S.symm x)) = B x
    rw [hC₀zero]
    change S (S.symm (B (S (S.symm x)))) = B x
    rw [S.apply_symm_apply, S.apply_symm_apply]
  have hunit (x : E) (hx : x ∈ sphere c r) : S.symm x ∈ sphere (0 : E) 1 := by
    have hxnorm : ‖x - c‖ = r := by simpa [dist_eq_norm] using hx
    rw [mem_sphere_zero_iff_norm, hSi, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), hxnorm, inv_mul_cancel₀ hr.ne']
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      C t '' closedBall c r = closedBall c r ∧ EqOn (C t) B (sphere c r) := by
    refine ⟨?_, ?_⟩
    · change (fun x => S (C₀ t (S.symm x))) '' closedBall c r = _
      calc
        _ = S '' (C₀ t '' (S.symm '' closedBall c r)) := by rw [image_image, image_image]
        _ = closedBall c r := by rw [hSiball, (hC₀ t ht).1, hSball]
    · intro x hx
      change S (C₀ t (S.symm x)) = B x
      rw [(hC₀ t ht).2 (hunit x hx)]
      change S (S.symm (B (S (S.symm x)))) = B x
      rw [S.apply_symm_apply, S.apply_symm_apply]
  have hforward (x : E) (hx : x ∈ sphere c r) (s : ℝ)
      (hs : s ∈ Icc (1 - δ) (1 + δ)) :
      C 1 (c + s • (x - c)) = c + s • (B x - c) := by
    have hSiarg : S.symm (c + s • (x - c)) = s • S.symm x := by
      rw [hSi, hSi, add_sub_cancel_left, smul_comm]
    change S (C₀ 1 (S.symm (c + s • (x - c)))) = _
    rw [hSiarg, heq (S.symm x) (hunit x hx) s hs]
    change S (s • S.symm (B (S (S.symm x)))) = _
    rw [S.apply_symm_apply, hS, hSi, smul_comm r s, smul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one, add_comm]
  have hBsphere : B '' sphere c r = sphere c r := by
    change B.toHomeomorph '' sphere c r = sphere c r
    have hB' : B.toHomeomorph '' closedBall c r = closedBall c r := hB
    rw [← frontier_closedBall c hr.ne', B.toHomeomorph.image_frontier, hB']
  refine ⟨C, hCsmooth, hCinv, hCzero, hC, δ, hδ, hδ₂, fun x hx s hs => ⟨hforward x hx s hs, ?_⟩⟩
  have hxi : B.symm x ∈ sphere c r := by
    obtain ⟨y, hy, hyx⟩ := hBsphere.symm.subset hx
    simpa only [← hyx, B.symm_apply_apply] using hy
  apply (C 1).injective
  change C 1 ((C 1).symm (c + s • (x - c))) = C 1 (c + s • (B.symm x - c))
  rw [(C 1).apply_symm_apply, hforward (B.symm x) hxi s hs, B.apply_symm_apply]

theorem exists_diffeomorph_radial_collar_of_image_closedBall_eq
    [FiniteDimensional ℝ E] (B : E ≃ₘ[ℝ] E) (c : E) {r : ℝ} (hr : 0 < r)
    (hB : B '' closedBall c r = closedBall c r) :
    ∃ C : E ≃ₘ[ℝ] E, C '' closedBall c r = closedBall c r ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ x ∈ sphere c r,
        ∀ s ∈ Icc (1 - δ) (1 + δ),
          C (c + s • (x - c)) = c + s • (B x - c) ∧
          C.symm (c + s • (x - c)) = c + s • (B.symm x - c) := by
  obtain ⟨C, _, _, _, hC, δ, hδ, hδ₂, heq⟩ :=
    B.exists_contDiff_isotopy_radial_collar_of_image_closedBall_eq c hr hB
  exact ⟨C 1, (hC 1 ⟨zero_le_one, le_rfl⟩).1, δ, hδ, hδ₂, heq⟩

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/SphereCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/IsotopyInterpolation.lean ======
section


open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}

private theorem exists_contDiff_family_eqOn_of_time_map
    (Ψ P : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hΨ : ContDiff ℝ n (fun z : ℝ × E => Ψ z.1 z.2))
    (hΨi : ContDiff ℝ n (fun z : ℝ × E => (Ψ z.1).symm z.2))
    (hP : ContDiff ℝ n (fun z : ℝ × E => P z.1 z.2))
    (hPi : ContDiff ℝ n (fun z : ℝ × E => (P z.1).symm z.2))
    {c : ℝ} (hc : P c = Ψ c) {J U : Set ℝ} {K : Set E}
    (himage : ∀ t ∈ J, P t '' K = Ψ t '' K)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ n ψ) (hψrange : range ψ ⊆ J)
    (hψU : EqOn ψ id U) (hψout : EqOn ψ (fun _ => c) Jᶜ) :
    ∃ F : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ n (fun z : ℝ × E => F z.1 z.2) ∧
      ContDiff ℝ n (fun z : ℝ × E => (F z.1).symm z.2) ∧
      (∀ t x, F t x = Ψ t ((Ψ (ψ t)).symm (P (ψ t) x))) ∧
      EqOn F P U ∧ EqOn F Ψ Jᶜ ∧
      ∀ t, F t '' K = Ψ t '' K := by
  let F : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E :=
    fun t => (P (ψ t)).trans ((Ψ (ψ t)).symm.trans (Ψ t))
  have hψfst : ContDiff ℝ n (fun z : ℝ × E => ψ z.1) := hψ.comp contDiff_fst
  have hFP : ContDiff ℝ n (fun z : ℝ × E => P (ψ z.1) z.2) :=
    hP.comp (hψfst.prodMk contDiff_snd)
  have hF : ContDiff ℝ n (fun z : ℝ × E => F z.1 z.2) :=
    hΨ.comp (contDiff_fst.prodMk (hΨi.comp (hψfst.prodMk hFP)))
  have hFi : ContDiff ℝ n (fun z : ℝ × E => (F z.1).symm z.2) :=
    hPi.comp (hψfst.prodMk (hΨ.comp (hψfst.prodMk hΨi)))
  refine ⟨F, hF, hFi, (fun _ _ => rfl), ?_, ?_, ?_⟩
  · intro t ht
    ext x
    change Ψ t ((Ψ (ψ t)).symm (P (ψ t) x)) = P t x
    rw [hψU ht, id_eq, (Ψ t).apply_symm_apply]
  · intro t ht
    ext x
    change Ψ t ((Ψ (ψ t)).symm (P (ψ t) x)) = Ψ t x
    rw [hψout ht, hc, (Ψ c).symm_apply_apply]
  · intro t
    calc
      F t '' K = Ψ t '' ((Ψ (ψ t)).symm '' (P (ψ t) '' K)) := by
        rw [image_image, image_image]
        rfl
      _ = Ψ t '' K := by
        rw [himage (ψ t) (hψrange (mem_range_self t)), (Ψ (ψ t)).symm_image_image]

theorem exists_contDiff_family_eqOn_of_image_eq
    (Ψ P : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hΨ : ContDiff ℝ n (fun z : ℝ × E => Ψ z.1 z.2))
    (hΨi : ContDiff ℝ n (fun z : ℝ × E => (Ψ z.1).symm z.2))
    (hP : ContDiff ℝ n (fun z : ℝ × E => P z.1 z.2))
    (hPi : ContDiff ℝ n (fun z : ℝ × E => (P z.1).symm z.2))
    {a b c : ℝ} (hac : a < c) (hcb : c < b) (hc : P c = Ψ c)
    {K : Set E} (himage : ∀ t ∈ Ioo a b, P t '' K = Ψ t '' K) :
    ∃ ψ : ℝ → ℝ, ∃ ε > 0, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Ioo a b ∧
      Ioo (c - ε) (c + ε) ⊆ Ioo a b ∧
      EqOn ψ id (Ioo (c - ε) (c + ε)) ∧ EqOn ψ (fun _ => c) (Ioo a b)ᶜ ∧
      ∃ F : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
        ContDiff ℝ n (fun z : ℝ × E => F z.1 z.2) ∧
        ContDiff ℝ n (fun z : ℝ × E => (F z.1).symm z.2) ∧
        (∀ t x, F t x = Ψ t ((Ψ (ψ t)).symm (P (ψ t) x))) ∧
        EqOn F P (Ioo (c - ε) (c + ε)) ∧ EqOn F Ψ (Ioo a b)ᶜ ∧
        ∀ t, F t '' K = Ψ t '' K := by
  obtain ⟨ψ, ε, hε, hψ, hψrange, hεsub, hψid, hψout⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_range_subset_eqOn_nhds_Ioo hac hcb
  have hψn : ContDiff ℝ n ψ := hψ.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨F, hF, hFi, hFformula, hFU, hFout, hFK⟩ :=
    exists_contDiff_family_eqOn_of_time_map Ψ P hΨ hΨi hP hPi hc himage
      ψ hψn hψrange hψid hψout
  exact ⟨ψ, ε, hε, hψ, hψrange, hεsub, hψid, hψout,
    F, hF, hFi, hFformula, hFU, hFout, hFK⟩

theorem exists_contDiff_family_eqOn_of_isotopy
    (F C : ℝ → (E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E))
    (hF : ContDiff ℝ n (fun z : ℝ × E => F z.1 z.2))
    (hFi : ContDiff ℝ n (fun z : ℝ × E => (F z.1).symm z.2))
    (hC : ContDiff ℝ n (fun z : ℝ × E => C z.1 z.2))
    (hCi : ContDiff ℝ n (fun z : ℝ × E => (C z.1).symm z.2))
    {a b : ℝ} (hab : a < b) {K S : Set E}
    (hCK : ∀ t ∈ Icc (0 : ℝ) 1, C t '' K = K)
    (hCS : ∀ t ∈ Icc (0 : ℝ) 1, EqOn (C t) (C 0) S) :
    ∃ G : ℝ → (E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E),
      ContDiff ℝ n (fun z : ℝ × E => G z.1 z.2) ∧
      ContDiff ℝ n (fun z : ℝ × E => (G z.1).symm z.2) ∧
      (∀ t ≤ a, G t = F t) ∧
      (∀ t, b ≤ t → G t = (C 1).trans ((C 0).symm.trans (F t))) ∧
      (∀ t, EqOn (G t) (F t) S) ∧
      (∀ t, G t '' K = F t '' K) := by
  let θ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a))
  have hθ : ContDiff ℝ n θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))
  have hθmem (t : ℝ) : θ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθzero (t : ℝ) (ht : t ≤ a) : θ t = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)
  have hθone (t : ℝ) (ht : b ≤ t) : θ t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
  let G : ℝ → (E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) := fun t => (C (θ t)).trans ((C 0).symm.trans (F t))
  have hG : ContDiff ℝ n (fun z : ℝ × E => G z.1 z.2) :=
    hF.comp (contDiff_fst.prodMk ((C 0).symm.contDiff.comp
      (hC.comp ((hθ.comp contDiff_fst).prodMk contDiff_snd))))
  have hGi : ContDiff ℝ n (fun z : ℝ × E => (G z.1).symm z.2) :=
    hCi.comp ((hθ.comp contDiff_fst).prodMk ((C 0).contDiff.comp hFi))
  have hCzeroK : (C 0).symm '' K = K := by
    rw [← hCK 0 ⟨le_rfl, zero_le_one⟩, (C 0).symm_image_image, hCK 0 ⟨le_rfl, zero_le_one⟩]
  refine ⟨G, hG, hGi, ?_, ?_, ?_, ?_⟩
  · intro t ht
    ext x
    change F t ((C 0).symm (C (θ t) x)) = F t x
    rw [hθzero t ht, (C 0).symm_apply_apply]
  · intro t ht
    dsimp only [G]
    rw [hθone t ht]
  · intro t x hx
    change F t ((C 0).symm (C (θ t) x)) = F t x
    rw [hCS (θ t) (hθmem t) hx, (C 0).symm_apply_apply]
  · intro t
    calc
      G t '' K = F t '' ((C 0).symm '' (C (θ t) '' K)) := by
        rw [image_image, image_image]
        rfl
      _ = F t '' K := by rw [hCK (θ t) (hθmem t), hCzeroK]

private theorem contDiff_ite_fst_le_of_eqOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞ω} {L R : ℝ × E → F}
    (hL : ContDiff ℝ n L) (hR : ContDiff ℝ n R)
    {c ε : ℝ} (hε : 0 < ε)
    (heq : ∀ t ∈ Ioo (c - ε) (c + ε), ∀ x, L (t, x) = R (t, x)) :
    ContDiff ℝ n (fun z : ℝ × E => if z.1 ≤ c then L z else R z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 < c + ε
  · apply hL.contDiffAt.congr_of_eventuallyEq
    have hnear : ∀ᶠ y : ℝ × E in 𝓝 z, y.1 < c + ε :=
      (isOpen_Iio.preimage continuous_fst).mem_nhds hz
    filter_upwards [hnear] with y hy
    split_ifs with h
    · rfl
    · exact (heq y.1 ⟨by linarith, hy⟩ y.2).symm
  · apply hR.contDiffAt.congr_of_eventuallyEq
    have hzc : c - ε < z.1 := by linarith
    have hnear : ∀ᶠ y : ℝ × E in 𝓝 z, c - ε < y.1 :=
      (isOpen_Ioi.preimage continuous_fst).mem_nhds hzc
    filter_upwards [hnear] with y hy
    split_ifs with h
    · exact heq y.1 ⟨hy, by linarith⟩ y.2
    · rfl

theorem exists_contDiff_family_eqOn_Iio_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}
    (P F : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E)
    (hP : ContDiff ℝ n (fun z : ℝ × E => P z.1 z.2))
    (hPi : ContDiff ℝ n (fun z : ℝ × E => (P z.1).symm z.2))
    (hF : ContDiff ℝ n (fun z : ℝ × E => F z.1 z.2))
    (hFi : ContDiff ℝ n (fun z : ℝ × E => (F z.1).symm z.2))
    {c ε : ℝ} (hε : 0 < ε) (heq : EqOn P F (Ioo (c - ε) (c + ε))) :
    ∃ H : ℝ → E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      ContDiff ℝ n (fun z : ℝ × E => H z.1 z.2) ∧
      ContDiff ℝ n (fun z : ℝ × E => (H z.1).symm z.2) ∧
      EqOn H P (Iio (c + ε)) ∧ EqOn H F (Ioi (c - ε)) := by
  let H (t : ℝ) := if t ≤ c then P t else F t
  have hH : ContDiff ℝ n (fun z : ℝ × E => H z.1 z.2) := by
    have hh := contDiff_ite_fst_le_of_eqOn hP hF hε
      (fun t ht x => congrArg (fun f : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E => f x) (heq ht))
    convert hh using 1
    funext z
    simp only [H]
    split_ifs <;> rfl
  have hHi : ContDiff ℝ n (fun z : ℝ × E => (H z.1).symm z.2) := by
    have hh := contDiff_ite_fst_le_of_eqOn hPi hFi hε
      (fun t ht x => congrArg (fun f : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E => f.symm x) (heq ht))
    convert hh using 1
    funext z
    simp only [H]
    split_ifs <;> rfl
  refine ⟨H, hH, hHi, ?_, ?_⟩
  · intro t ht
    dsimp only [H]
    split_ifs with h
    · rfl
    · exact (heq ⟨by linarith, ht⟩).symm
  · intro t ht
    dsimp only [H]
    split_ifs with h
    · exact heq ⟨ht, by linarith⟩
    · rfl

end Diffeomorph

namespace Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem exists_contDiff_family_eqOn_sphere_radial_collar
    (F : ℝ → (E ≃ₘ[ℝ] E)) (L U : E ≃ₘ[ℝ] E)
    (hF : ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2))
    (hFi : ContDiff ℝ ∞ (fun z : ℝ × E => (F z.1).symm z.2))
    {a b c r : ℝ} (hab : a < b) (hr : 0 < r)
    (hball : F c '' (L '' closedBall 0 r) = U '' closedBall 0 r) :
    ∃ C : E ≃ₘ[ℝ] E, C '' closedBall 0 r = closedBall 0 r ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ x ∈ sphere (0 : E) r, ∀ s ∈ Icc (1 - δ) (1 + δ),
        C (s • x) = s • U.symm (F c (L x)) ∧
        C.symm (s • x) = s • L.symm ((F c).symm (U x))) ∧
      ∃ G : ℝ → (E ≃ₘ[ℝ] E),
        ContDiff ℝ ∞ (fun z : ℝ × E => G z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2) ∧
        (∀ t ≤ a, ∀ x, G t x = F t (L x)) ∧
        (∀ t, b ≤ t → ∀ x, G t x = F t ((F c).symm (U (C x)))) ∧
        (∀ t, EqOn (G t) (fun x => F t (L x)) (sphere 0 r)) ∧
        (∀ t, G t '' closedBall 0 r = F t '' (L '' closedBall 0 r)) := by
  let B := L.trans ((F c).trans U.symm)
  have hB : B '' closedBall 0 r = closedBall 0 r := by
    calc
      _ = U.symm '' (F c '' (L '' closedBall 0 r)) := by
        rw [image_image, image_image]
        rfl
      _ = closedBall 0 r := by rw [hball, U.symm_image_image]
  obtain ⟨C, hC, hCi, hCzero, hCKS, δ, hδ, hδhalf, hrad⟩ :=
    B.exists_contDiff_isotopy_radial_collar_of_image_closedBall_eq 0 hr hB
  have hCL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      EqOn (C t) (C 0) (sphere 0 r) := by rw [hCzero]; exact (hCKS t ht).2
  have hFL : ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 (L z.2)) :=
    hF.comp (contDiff_fst.prodMk (L.contDiff.comp contDiff_snd))
  have hFLi : ContDiff ℝ ∞ (fun z : ℝ × E => L.symm ((F z.1).symm z.2)) :=
    L.symm.contDiff.comp hFi
  obtain ⟨G, hG, hGi, hGa, hGb, hGS, hGK⟩ :=
    exists_contDiff_family_eqOn_of_isotopy (fun t => L.trans (F t)) C
      hFL hFLi hC hCi hab (fun t ht => (hCKS t ht).1) hCL
  refine ⟨C 1, (hCKS 1 ⟨zero_le_one, le_rfl⟩).1, δ, hδ, hδhalf, ?_,
    G, hG, hGi, ?_, ?_, hGS, ?_⟩
  · intro x hx s hs
    have hBi : B.symm x = L.symm ((F c).symm (U x)) := by
      apply B.injective
      change B (B.symm x) = U.symm (F c (L (L.symm ((F c).symm (U x)))))
      rw [B.apply_symm_apply, L.apply_symm_apply, (F c).apply_symm_apply, U.symm_apply_apply]
    simpa only [zero_add, sub_zero, hBi, show B x = U.symm (F c (L x)) from rfl]
      using hrad x hx s hs
  · intro t ht x
    rw [hGa t ht]
    rfl
  · intro t ht x
    rw [hGb t ht, hCzero]
    change F t (L (L.symm ((F c).symm (U (C 1 x))))) = _
    rw [L.apply_symm_apply]
  · intro t
    rw [hGK t, image_image]
    rfl

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/IsotopyInterpolation.lean ======
