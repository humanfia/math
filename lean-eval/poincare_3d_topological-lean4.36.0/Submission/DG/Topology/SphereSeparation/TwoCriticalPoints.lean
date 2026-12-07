-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Handle/QuadraticCapsule.lean, DifferentialGeometry/Topology/Diffeomorph/GraphCap.lean, DifferentialGeometry/Topology/Diffeomorph/QuadraticCapCollar.lean, DifferentialGeometry/Topology/Manifold/BallChartGluing.lean, DifferentialGeometry/Topology/Diffeomorph/QuadraticCaps.lean, DifferentialGeometry/Topology/SphereSeparation/TwoCriticalPoints.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Submission.DG.Analysis.Calculus.SmoothMax
import Submission.DG.Analysis.InnerProductSpace.EuclideanSplit
import Submission.DG.Topology.Diffeomorph.Convex
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Submission.DG.Topology.Diffeomorph.LocalizedGraph
import Submission.DG.Topology.Diffeomorph.Fiberwise
import Submission.DG.Topology.Homeomorph.LevelIsotopy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Submission.DG.Topology.Manifold.BallDiffeomorphExtension
import Submission.DG.Topology.Manifold.PartialDiffeomorph.CompactGluing
import Submission.DG.Analysis.ODE.QuadraticLevelScaling
import Submission.DG.Topology.SphereSeparation.HeightDiskFamily
import Submission.DG.Topology.Morse.SurfaceEulerCharacteristic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Handle/QuadraticCapsule.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Handle

noncomputable def quadraticCapsuleFunction (n : ℕ) (ε r h : ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 +
    Real.smoothMax ε (-(r ^ 2))
      (Real.smoothMax ε (-2 * ((EuclideanSpace.equivProdLast n z).2 + h))
        (2 * ((EuclideanSpace.equivProdLast n z).2 - h)))

theorem convexOn_quadraticCapsuleFunction (n : ℕ) {ε : ℝ} (hε : 0 < ε) (r h : ℝ) :
    ConvexOn ℝ univ (quadraticCapsuleFunction n ε r h) := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  let L := (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp A.toLinearMap
  have hx : ConvexOn ℝ univ (fun z => ‖(A z).1‖) := by
    convert! (convexOn_norm (E := EuclideanSpace ℝ (Fin n)) convex_univ).comp_linearMap
      ((LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp A.toLinearMap) using 1
  apply (hx.pow (fun _ _ => norm_nonneg _) 2).add
  apply Real.smoothMax.comp_convexOn hε (convexOn_const _ convex_univ)
  apply Real.smoothMax.comp_convexOn hε
  · convert! (((-2 : ℝ) • L).convexOn convex_univ).add_const (-2 * h) using 1
    funext z
    dsimp [L, A]
    ring
  · convert! (((2 : ℝ) • L).convexOn convex_univ).add_const (-2 * h) using 1
    funext z
    dsimp [L, A]
    ring

theorem contDiff_quadraticCapsuleFunction (n : ℕ) (ε r h : ℝ) :
    ContDiff ℝ ∞ (quadraticCapsuleFunction n ε r h) := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  apply ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp A.contDiff)).add
  exact ((Real.smoothMax.contDiff ε).comp (contDiff_const.prodMk
    ((Real.smoothMax.contDiff ε).comp
      ((contDiff_const.mul ((contDiff_snd.comp A.contDiff).add contDiff_const)).prodMk
        (contDiff_const.mul ((contDiff_snd.comp A.contDiff).sub contDiff_const))))) :)

theorem quadraticCapsuleFunction_nonpos_bounds (n : ℕ) {ε r h : ℝ}
    (hε : 0 < ε) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : quadraticCapsuleFunction n ε r h z ≤ 0) :
    ‖(EuclideanSpace.equivProdLast n z).1‖ ≤ |r| ∧
      (EuclideanSpace.equivProdLast n z).2 ∈ Icc (-h) h := by
  let t := (EuclideanSpace.equivProdLast n z).2
  let v := Real.smoothMax ε (-2 * (t + h)) (2 * (t - h))
  have h₀ := (le_max_left (-(r ^ 2)) v).trans (Real.smoothMax.max_le hε _ _)
  have h₁ := (le_max_right (-(r ^ 2)) v).trans (Real.smoothMax.max_le hε _ _)
  have h₂ := (le_max_left (-2 * (t + h)) (2 * (t - h))).trans (Real.smoothMax.max_le hε _ _)
  have h₃ := (le_max_right (-2 * (t + h)) (2 * (t - h))).trans (Real.smoothMax.max_le hε _ _)
  change ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 + Real.smoothMax ε (-(r ^ 2)) v ≤ 0 at hz
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [norm_nonneg (EuclideanSpace.equivProdLast n z).1, sq_abs r, abs_nonneg r]
  · change -h ≤ t
    change -2 * (t + h) ≤ v at h₂
    nlinarith [sq_nonneg ‖(EuclideanSpace.equivProdLast n z).1‖]
  · change t ≤ h
    change 2 * (t - h) ≤ v at h₃
    nlinarith [sq_nonneg ‖(EuclideanSpace.equivProdLast n z).1‖]

theorem isCompact_sublevel_quadraticCapsuleFunction (n : ℕ) {ε r h : ℝ} (hε : 0 < ε) :
    IsCompact {z | quadraticCapsuleFunction n ε r h z ≤ 0} := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  have hcompact := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) |r|).prod
    (isCompact_Icc (a := -h) (b := h))
  apply (hcompact.image A.symm.continuous).of_isClosed_subset
    (isClosed_le (contDiff_quadraticCapsuleFunction n ε r h).continuous continuous_const)
  intro z hz
  obtain ⟨hx, ht⟩ := quadraticCapsuleFunction_nonpos_bounds n hε hz
  exact ⟨A z, ⟨mem_closedBall_zero_iff.mpr hx, ht⟩, A.symm_apply_apply z⟩

theorem quadraticCapsuleFunction_eq_lower (n : ℕ) {ε r h : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (ht : (EuclideanSpace.equivProdLast n z).2 ≤ -ε / 4)
    (hcap : 2 * ((EuclideanSpace.equivProdLast n z).2 + h) ≤ r ^ 2 - ε) :
    quadraticCapsuleFunction n ε r h z =
      ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 -
        2 * ((EuclideanSpace.equivProdLast n z).2 + h) := by
  let t := (EuclideanSpace.equivProdLast n z).2
  have hsep : ε ≤ |(-2 * (t + h)) - 2 * (t - h)| :=
    (show ε ≤ (-2 * (t + h)) - 2 * (t - h) by
      change t ≤ -ε / 4 at ht
      linarith).trans (le_abs_self _)
  have hmax : max (-2 * (t + h)) (2 * (t - h)) = -2 * (t + h) :=
    max_eq_left (by change t ≤ -ε / 4 at ht; linarith)
  have hsep' : ε ≤ |-(r ^ 2) - (-2 * (t + h))| :=
    (show ε ≤ -(-(r ^ 2) - (-2 * (t + h))) by
      change 2 * (t + h) ≤ r ^ 2 - ε at hcap
      linarith).trans (neg_le_abs _)
  change ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 +
    Real.smoothMax ε (-(r ^ 2)) (Real.smoothMax ε (-2 * (t + h)) (2 * (t - h))) = _
  rw [Real.smoothMax.eq_max_of_le hε hsep, hmax,
    Real.smoothMax.eq_max_of_le hε hsep',
    max_eq_right (by
      change 2 * (t + h) ≤ r ^ 2 - ε at hcap
      linarith : -(r ^ 2) ≤ -2 * (t + h))]
  ring

theorem quadraticCapsuleFunction_eq_upper (n : ℕ) {ε r h : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (ht : ε / 4 ≤ (EuclideanSpace.equivProdLast n z).2)
    (hcap : 2 * (h - (EuclideanSpace.equivProdLast n z).2) ≤ r ^ 2 - ε) :
    quadraticCapsuleFunction n ε r h z =
      ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 +
        2 * ((EuclideanSpace.equivProdLast n z).2 - h) := by
  let t := (EuclideanSpace.equivProdLast n z).2
  have hsep : ε ≤ |(-2 * (t + h)) - 2 * (t - h)| :=
    (show ε ≤ -((-2 * (t + h)) - 2 * (t - h)) by
      change ε / 4 ≤ t at ht
      linarith).trans (neg_le_abs _)
  have hmax : max (-2 * (t + h)) (2 * (t - h)) = 2 * (t - h) :=
    max_eq_right (by change ε / 4 ≤ t at ht; linarith)
  have hsep' : ε ≤ |-(r ^ 2) - 2 * (t - h)| :=
    (show ε ≤ -(-(r ^ 2) - 2 * (t - h)) by
      change 2 * (h - t) ≤ r ^ 2 - ε at hcap
      linarith).trans (neg_le_abs _)
  change ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 +
    Real.smoothMax ε (-(r ^ 2)) (Real.smoothMax ε (-2 * (t + h)) (2 * (t - h))) = _
  rw [Real.smoothMax.eq_max_of_le hε hsep, hmax,
    Real.smoothMax.eq_max_of_le hε hsep',
    max_eq_right (by
      change 2 * (h - t) ≤ r ^ 2 - ε at hcap
      linarith : -(r ^ 2) ≤ 2 * (t - h))]

theorem quadraticCapsuleFunction_eq_cylinder (n : ℕ) {ε r h : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin (n + 1))}
    (ht : |(EuclideanSpace.equivProdLast n z).2| ≤ h - r ^ 2 / 2 - ε) :
    quadraticCapsuleFunction n ε r h z =
      ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 - r ^ 2 := by
  let t := (EuclideanSpace.equivProdLast n z).2
  let v := Real.smoothMax ε (-2 * (t + h)) (2 * (t - h))
  have htv : v ≤ -(r ^ 2) - ε := by
    apply (Real.smoothMax.le_max_add hε _ _).trans
    have hl : -2 * (t + h) ≤ -(r ^ 2) - 2 * ε := by
      have habs := neg_le_abs t
      change |t| ≤ h - r ^ 2 / 2 - ε at ht
      linarith
    have hu : 2 * (t - h) ≤ -(r ^ 2) - 2 * ε := by
      have habs := le_abs_self t
      change |t| ≤ h - r ^ 2 / 2 - ε at ht
      linarith
    linarith [max_le hl hu]
  have hsep : ε ≤ |-(r ^ 2) - v| := (show ε ≤ -(r ^ 2) - v by linarith).trans (le_abs_self _)
  change ‖(EuclideanSpace.equivProdLast n z).1‖ ^ 2 + Real.smoothMax ε (-(r ^ 2)) v = _
  rw [Real.smoothMax.eq_max_of_le hε hsep, max_eq_left (by linarith : v ≤ -(r ^ 2))]
  ring

theorem exists_quadraticCapsuleFunction_eq_on_cap_collars (n : ℕ)
    {ε r h ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hr : ρ ^ 2 + ε < r ^ 2) (hh : ρ ^ 2 + ε / 2 < 2 * h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      ‖x‖ ≤ ρ + δ → |s| ≤ δ →
        quadraticCapsuleFunction n ε r h
          ((EuclideanSpace.equivProdLast n).symm (x, -h + ‖x‖ ^ 2 / 2 + s)) = -2 * s ∧
        quadraticCapsuleFunction n ε r h
          ((EuclideanSpace.equivProdLast n).symm (x, h - ‖x‖ ^ 2 / 2 + s)) = 2 * s := by
  let R := min (r ^ 2 - ε) (2 * h - ε / 2)
  have hR : ρ ^ 2 < R := lt_min (by linarith) (by linarith)
  let δ := min 1 ((R - ρ ^ 2) / (2 * (2 * ρ + 3)))
  have hden : 0 < 2 * (2 * ρ + 3) := by linarith
  have hδ : 0 < δ := lt_min one_pos (div_pos (sub_pos.mpr hR) hden)
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδbound : δ * (2 * (2 * ρ + 3)) ≤ R - ρ ^ 2 :=
    (le_div_iff₀ hden).mp (min_le_right _ _)
  have hsmall : (ρ + δ) ^ 2 + 2 * δ < R := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδone)]
  have hsmallr : (ρ + δ) ^ 2 + 2 * δ < r ^ 2 - ε :=
    hsmall.trans_le (min_le_left _ _)
  have hsmallh : (ρ + δ) ^ 2 + 2 * δ < 2 * h - ε / 2 :=
    hsmall.trans_le (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro x s hx hs
  have hx2 : ‖x‖ ^ 2 ≤ (ρ + δ) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg x) (by linarith)).mpr hx
  obtain ⟨hsl, hsu⟩ := abs_le.mp hs
  constructor
  · rw [quadraticCapsuleFunction_eq_lower n hε]
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      ring
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      nlinarith
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      nlinarith
  · rw [quadraticCapsuleFunction_eq_upper n hε]
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      ring
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      nlinarith
    · simp only [ContinuousLinearEquiv.apply_symm_apply]
      nlinarith

private theorem quadraticCapsuleFunction_zero_lt_zero (n : ℕ) {ε r h : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) :
    quadraticCapsuleFunction n ε r h 0 < 0 := by
  have hinner := Real.smoothMax.le_max_add hε (-2 * h) (-2 * h)
  simp only [max_self] at hinner
  have houter := Real.smoothMax.le_max_add hε (-(r ^ 2))
    (Real.smoothMax ε (-2 * h) (-2 * h))
  have hnegative : max (-(r ^ 2)) (Real.smoothMax ε (-2 * h) (-2 * h)) < -ε :=
    max_lt (by linarith) (by linarith)
  simp only [neg_mul] at houter hnegative
  simp only [quadraticCapsuleFunction, map_zero, Prod.fst_zero, norm_zero,
    zero_pow (by decide : 2 ≠ 0), Prod.snd_zero, zero_add, zero_sub, mul_neg, neg_mul]
  linarith

theorem exists_diffeomorph_quadraticCapsule (n : ℕ) {ε r h : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) :
    ∃ D : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin (n + 1))),
      D 0 = 0 ∧
      D '' closedBall 0 1 = {z | quadraticCapsuleFunction n ε r h z ≤ 0} ∧
      D '' ball 0 1 = {z | quadraticCapsuleFunction n ε r h z < 0} ∧
      D '' sphere 0 1 = {z | quadraticCapsuleFunction n ε r h z = 0} := by
  have hneg := quadraticCapsuleFunction_zero_lt_zero n hε hr hh
  obtain ⟨D, hD0, _, hclosed, hopen, hsphere⟩ :=
    Diffeomorph.exists_diffeomorph_convex_sublevel (convexOn_quadraticCapsuleFunction n hε r h)
      (contDiff_quadraticCapsuleFunction n ε r h)
      (isCompact_sublevel_quadraticCapsuleFunction n hε).isBounded hneg
  exact ⟨D, hD0, hclosed, hopen, hsphere⟩

noncomputable def quadraticCapsuleRadius (ε r h t : ℝ) : ℝ :=
  Real.sqrt (-Real.smoothMax ε (-(r ^ 2))
    (Real.smoothMax ε (-2 * (t + h)) (2 * (t - h))))

private theorem quadraticCapsuleFunction_axis_lt_zero (n : ℕ) {ε r h t : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (ht : t ∈ Ioo (-h) h) :
    quadraticCapsuleFunction n ε r h
      ((EuclideanSpace.equivProdLast n).symm (0, t)) < 0 := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    A.symm.toLinearMap.comp (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  let f : ℝ → ℝ := quadraticCapsuleFunction n ε r h ∘ L
  have hf : ConvexOn ℝ univ f :=
    (convexOn_quadraticCapsuleFunction n hε r h).comp_linearMap L
  have hzero : f 0 < 0 := by
    simpa only [f, Function.comp_apply, map_zero] using
      quadraticCapsuleFunction_zero_lt_zero n hε hr hh
  have hleft : f (-h) = 0 := by
    change quadraticCapsuleFunction n ε r h (A.symm (0, -h)) = 0
    rw [quadraticCapsuleFunction_eq_lower n hε]
    · simp only [A, ContinuousLinearEquiv.apply_symm_apply, norm_zero,
        zero_pow (by decide : 2 ≠ 0), neg_add_cancel, mul_zero, sub_zero]
    · simp only [A, ContinuousLinearEquiv.apply_symm_apply]
      linarith
    · simp only [A, ContinuousLinearEquiv.apply_symm_apply]
      linarith
  have hright : f h = 0 := by
    change quadraticCapsuleFunction n ε r h (A.symm (0, h)) = 0
    rw [quadraticCapsuleFunction_eq_upper n hε]
    · simp only [A, ContinuousLinearEquiv.apply_symm_apply, norm_zero,
        zero_pow (by decide : 2 ≠ 0), sub_self, mul_zero, add_zero]
    · simp only [A, ContinuousLinearEquiv.apply_symm_apply]
      linarith
    · simp only [A, ContinuousLinearEquiv.apply_symm_apply]
      linarith
  have hchord (q s : ℝ) (hq : f q = 0) (hs : s ∈ Ico (0 : ℝ) 1) : f (s * q) < 0 := by
    have hc := hf.2 (mem_univ 0) (mem_univ q) (sub_nonneg.mpr hs.2.le) hs.1
      (by ring : (1 - s) + s = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, hq, add_zero] at hc
    exact hc.trans_lt (mul_neg_of_pos_of_neg (sub_pos.mpr hs.2) hzero)
  change f t < 0
  have hhpos : 0 < h := hε.trans hh
  rcases le_total 0 t with hpos | hneg
  · have hs : t / h ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg hpos hhpos.le, (div_lt_one hhpos).mpr ht.2⟩
    simpa only [div_mul_cancel₀ _ hhpos.ne'] using hchord h (t / h) hright hs
  · have hs : (-t) / h ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (neg_nonneg.mpr hneg) hhpos.le, (div_lt_one hhpos).mpr (by linarith [ht.1])⟩
    have heq : (-t) / h * (-h) = t := by field_simp
    simpa only [heq] using hchord (-h) ((-t) / h) hleft hs

private theorem contDiff_quadraticCapsule_vertical (ε r h : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ => Real.smoothMax ε (-(r ^ 2))
      (Real.smoothMax ε (-2 * (t + h)) (2 * (t - h)))) :=
  ((Real.smoothMax.contDiff ε).comp (contDiff_const.prodMk
    ((Real.smoothMax.contDiff ε).comp
      ((contDiff_const.mul (contDiff_id.add contDiff_const)).prodMk
        (contDiff_const.mul (contDiff_id.sub contDiff_const))))) :)

theorem quadraticCapsuleRadius_pos {ε r h t : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (ht : t ∈ Ioo (-h) h) :
    0 < quadraticCapsuleRadius ε r h t := by
  apply Real.sqrt_pos.mpr
  have hn := quadraticCapsuleFunction_axis_lt_zero 0 hε hr hh ht
  simpa only [quadraticCapsuleFunction, ContinuousLinearEquiv.apply_symm_apply,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add, neg_pos] using hn

theorem quadraticCapsuleRadius_sq {ε r h t : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (ht : t ∈ Icc (-h) h) :
    quadraticCapsuleRadius ε r h t ^ 2 = -Real.smoothMax ε (-(r ^ 2))
      (Real.smoothMax ε (-2 * (t + h)) (2 * (t - h))) := by
  apply Real.sq_sqrt
  have hsub : Ioo (-h) h ⊆ {t | 0 ≤ -Real.smoothMax ε (-(r ^ 2))
      (Real.smoothMax ε (-2 * (t + h)) (2 * (t - h)))} := by
    intro t ht
    exact ((Real.sqrt_pos.mp (quadraticCapsuleRadius_pos hε hr hh ht))).le
  apply closure_minimal hsub
    (isClosed_le continuous_const (contDiff_quadraticCapsule_vertical ε r h).continuous.neg)
  rw [closure_Ioo (by linarith : -h ≠ h)]
  exact ht

theorem contDiffOn_quadraticCapsuleRadius {ε r h : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) :
    ContDiffOn ℝ ∞ (quadraticCapsuleRadius ε r h) (Ioo (-h) h) :=
  (contDiff_quadraticCapsule_vertical ε r h).neg.contDiffOn.sqrt
    (fun _ ht => (Real.sqrt_pos.mp (quadraticCapsuleRadius_pos hε hr hh ht)).ne')

theorem quadraticCapsuleFunction_eq_norm_sq_sub_radius_sq (n : ℕ) {ε r h t : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (ht : t ∈ Icc (-h) h)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadraticCapsuleFunction n ε r h ((EuclideanSpace.equivProdLast n).symm (x, t)) =
      ‖x‖ ^ 2 - quadraticCapsuleRadius ε r h t ^ 2 := by
  rw [quadraticCapsuleRadius_sq hε hr hh ht]
  simp only [quadraticCapsuleFunction, ContinuousLinearEquiv.apply_symm_apply, sub_neg_eq_add]

theorem quadraticCapsuleFunction_nonpos_iff (n : ℕ) {ε r h : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    quadraticCapsuleFunction n ε r h z ≤ 0 ↔
      (EuclideanSpace.equivProdLast n z).2 ∈ Icc (-h) h ∧
        ‖(EuclideanSpace.equivProdLast n z).1‖ ≤
          quadraticCapsuleRadius ε r h (EuclideanSpace.equivProdLast n z).2 := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  have heq (ht : (A z).2 ∈ Icc (-h) h) :
      quadraticCapsuleFunction n ε r h z = ‖(A z).1‖ ^ 2 -
        quadraticCapsuleRadius ε r h (A z).2 ^ 2 := by
    simpa only [A, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] using
      quadraticCapsuleFunction_eq_norm_sq_sub_radius_sq n hε hr hh ht (A z).1
  constructor
  · intro hz
    have ht := (quadraticCapsuleFunction_nonpos_bounds n hε hz).2
    refine ⟨ht, ?_⟩
    rw [heq ht, sub_nonpos] at hz
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hz
  · rintro ⟨ht, hx⟩
    rw [heq ht, sub_nonpos]
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hx

theorem quadraticCapsuleRadius_sq_eq_lower {ε r h t : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (ht : t ∈ Icc (-h) h)
    (htcap : t ≤ -ε / 4) (hcap : 2 * (t + h) ≤ r ^ 2 - ε) :
    quadraticCapsuleRadius ε r h t ^ 2 = 2 * (t + h) := by
  have heq := quadraticCapsuleFunction_eq_lower 0 hε
    (z := (EuclideanSpace.equivProdLast 0).symm (0, t))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using htcap)
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hcap)
  rw [quadraticCapsuleFunction_eq_norm_sq_sub_radius_sq 0 hε hr hh ht] at heq
  simp only [ContinuousLinearEquiv.apply_symm_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_sub] at heq
  linarith

theorem quadraticCapsuleRadius_sq_eq_upper {ε r h t : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (ht : t ∈ Icc (-h) h)
    (htcap : ε / 4 ≤ t) (hcap : 2 * (h - t) ≤ r ^ 2 - ε) :
    quadraticCapsuleRadius ε r h t ^ 2 = 2 * (h - t) := by
  have heq := quadraticCapsuleFunction_eq_upper 0 hε
    (z := (EuclideanSpace.equivProdLast 0).symm (0, t))
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using htcap)
    (by simpa only [ContinuousLinearEquiv.apply_symm_apply] using hcap)
  rw [quadraticCapsuleFunction_eq_norm_sq_sub_radius_sq 0 hε hr hh ht] at heq
  simp only [ContinuousLinearEquiv.apply_symm_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
    zero_sub, zero_add] at heq
  linarith

theorem quadraticCapsuleFunction_eq_zero_iff (n : ℕ) {ε r h : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    quadraticCapsuleFunction n ε r h z = 0 ↔
      (EuclideanSpace.equivProdLast n z).2 ∈ Icc (-h) h ∧
        ‖(EuclideanSpace.equivProdLast n z).1‖ =
          quadraticCapsuleRadius ε r h (EuclideanSpace.equivProdLast n z).2 := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  have heq (ht : (A z).2 ∈ Icc (-h) h) :
      quadraticCapsuleFunction n ε r h z = ‖(A z).1‖ ^ 2 -
        quadraticCapsuleRadius ε r h (A z).2 ^ 2 := by
    simpa only [A, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] using
      quadraticCapsuleFunction_eq_norm_sq_sub_radius_sq n hε hr hh ht (A z).1
  constructor
  · intro hz
    have ht := (quadraticCapsuleFunction_nonpos_bounds n hε hz.le).2
    refine ⟨ht, ?_⟩
    rw [heq ht, sub_eq_zero] at hz
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hz
  · rintro ⟨ht, hx⟩
    rw [heq ht, hx, sub_self]

theorem exists_quadraticCapsule_cap_intervals {c₀ c₁ r η : ℝ}
    (hr : 0 < r) (hab : c₀ + r ^ 2 / 2 < c₁ - r ^ 2 / 2) (hη : 0 < η) :
    ∃ ε τ : ℝ, 0 < ε ∧ ε < (2 * r) ^ 2 ∧ ε < (c₁ - c₀) / 2 ∧
      0 < τ ∧ τ ≤ η ∧ τ ≤ r ^ 2 / 8 ∧
      2 * τ < (c₁ - r ^ 2 / 2) - (c₀ + r ^ 2 / 2) ∧
      (∀ t ∈ Icc c₀ (c₀ + r ^ 2 / 2 + τ),
        quadraticCapsuleRadius ε (2 * r) ((c₁ - c₀) / 2) (t - (c₀ + c₁) / 2) ^ 2 =
          2 * (t - c₀)) ∧
      (∀ t ∈ Icc (c₁ - r ^ 2 / 2 - τ) c₁,
        quadraticCapsuleRadius ε (2 * r) ((c₁ - c₀) / 2) (t - (c₀ + c₁) / 2) ^ 2 =
          2 * (c₁ - t)) := by
  let g := (c₁ - r ^ 2 / 2) - (c₀ + r ^ 2 / 2)
  have hg : 0 < g := sub_pos.mpr hab
  have hr₂ : 0 < r ^ 2 := sq_pos_of_pos hr
  let τ := min η (min (g / 8) (r ^ 2 / 8))
  let ε := min (g / 2) (r ^ 2 / 2)
  have hτ : 0 < τ := lt_min hη (lt_min (by positivity) (by positivity))
  have hτη : τ ≤ η := min_le_left _ _
  have hτg : τ ≤ g / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hτr : τ ≤ r ^ 2 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεg : ε ≤ g / 2 := min_le_left _ _
  have hεr : ε ≤ r ^ 2 / 2 := min_le_right _ _
  have hεR : ε < (2 * r) ^ 2 := by nlinarith
  have hεh : ε < (c₁ - c₀) / 2 := by dsimp [g] at hg; linarith
  refine ⟨ε, τ, hε, hεR, hεh, hτ, hτη, hτr, by change 2 * τ < g; linarith, ?_, ?_⟩
  · intro t ht
    have heq := quadraticCapsuleRadius_sq_eq_lower hε hεR hεh
      (t := t - (c₀ + c₁) / 2)
      (show t - (c₀ + c₁) / 2 ∈ Icc (-((c₁ - c₀) / 2)) ((c₁ - c₀) / 2) by
        constructor <;> dsimp [g] at hτg <;> linarith [ht.1, ht.2])
      (by dsimp [g] at hεg hτg; linarith [ht.2])
      (by nlinarith [ht.2])
    convert heq using 1
    ring
  · intro t ht
    have heq := quadraticCapsuleRadius_sq_eq_upper hε hεR hεh
      (t := t - (c₀ + c₁) / 2)
      (show t - (c₀ + c₁) / 2 ∈ Icc (-((c₁ - c₀) / 2)) ((c₁ - c₀) / 2) by
        constructor <;> dsimp [g] at hτg <;> linarith [ht.1, ht.2])
      (by dsimp [g] at hεg hτg; linarith [ht.1])
      (by nlinarith [ht.1])
    convert heq using 1
    ring


theorem exists_diffeomorph_quadraticCapsule_eq_radius (n : ℕ) {ε r h : ℝ}
    (hε : 0 < ε) (hr : ε < r ^ 2) (hh : ε < h) (m : ℝ) :
    ∃ D : (EuclideanSpace ℝ (Fin (n + 1))) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin n) × ℝ),
      D '' closedBall 0 1 = {p | p.2 ∈ Icc (m - h) (m + h) ∧
        ‖p.1‖ ≤ quadraticCapsuleRadius ε r h (p.2 - m)} ∧
      D '' sphere 0 1 = {p | p.2 ∈ Icc (m - h) (m + h) ∧
        ‖p.1‖ = quadraticCapsuleRadius ε r h (p.2 - m)} := by
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) n
  let T := translateDiffeomorph ((0 : EuclideanSpace ℝ (Fin n)), m)
  obtain ⟨D, _, hclosed, _, hsphere⟩ := exists_diffeomorph_quadraticCapsule n hε hr hh
  have hT (z : EuclideanSpace ℝ (Fin n) × ℝ) : T z = (z.1, z.2 + m) := by
    change z + (0, m) = _
    exact Prod.ext (add_zero _) rfl
  have hTi (z : EuclideanSpace ℝ (Fin n) × ℝ) : T.symm z = (z.1, z.2 - m) := by
    apply T.injective
    change T (T.symm z) = T (z.1, z.2 - m)
    rw [T.apply_symm_apply, hT]
    simp only [sub_add_cancel, Prod.eta]
  refine ⟨(D.trans A.toDiffeomorph).trans T, ?_, ?_⟩
  · change (T ∘ A ∘ D) '' closedBall 0 1 = _
    rw [image_comp, image_comp, hclosed]
    ext p
    rw [← image_comp]
    change p ∈ (A.toDiffeomorph.trans T).toEquiv '' _ ↔ _
    rw [mem_image_equiv]
    change quadraticCapsuleFunction n ε r h (A.symm (T.symm p)) ≤ 0 ↔ _
    rw [quadraticCapsuleFunction_nonpos_iff n hε hr hh, ContinuousLinearEquiv.apply_symm_apply, hTi]
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨ht, hx⟩ <;> refine ⟨?_, hx⟩ <;> constructor <;> linarith [ht.1, ht.2]
  · change (T ∘ A ∘ D) '' sphere 0 1 = _
    rw [image_comp, image_comp, hsphere]
    ext p
    rw [← image_comp]
    change p ∈ (A.toDiffeomorph.trans T).toEquiv '' _ ↔ _
    rw [mem_image_equiv]
    change quadraticCapsuleFunction n ε r h (A.symm (T.symm p)) = 0 ↔ _
    rw [quadraticCapsuleFunction_eq_zero_iff n hε hr hh,
      ContinuousLinearEquiv.apply_symm_apply, hTi]
    simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨ht, hx⟩ <;> refine ⟨?_, hx⟩ <;> constructor <;> linarith [ht.1, ht.2]

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/QuadraticCapsule.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/GraphCap.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Diffeomorph

private theorem exists_pos_halfspace_disjoint_of_isCompact
    {E : Type*} [TopologicalSpace E] {K : Set (E × ℝ)} (hK : IsCompact K)
    {b : ℝ} (hKb : ∀ p ∈ K, b < p.2) :
    ∃ ε > 0, ∀ p : E × ℝ, p.2 ≤ b + ε → p ∉ K := by
  rcases K.eq_empty_or_nonempty with hK0 | hKne
  · exact ⟨1, zero_lt_one, fun _ _ => by simp only [hK0, mem_empty_iff_false, not_false_eq_true]⟩
  · obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKne continuous_snd.continuousOn
    refine ⟨(p.2 - b) / 2, by linarith [hKb p hp], ?_⟩
    intro q hq hqK
    have hle : p.2 ≤ q.2 := hmin hqK
    linarith [hKb p hp]

theorem exists_diffeomorph_graph_cap_eqOn_halfspace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : E ≃ₘ[ℝ] E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {r δ b : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hC : C '' closedBall 0 r = closedBall 0 r)
    (habove : ∀ x ∈ ball (0 : E) r, b < f x)
    (hnear : ∀ x ∈ closedBall (0 : E) r, r - δ ≤ ‖x‖ → f (C.symm x) = f x) :
    ∃ ε > 0, ∃ G : (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
      (∀ p : E × ℝ, (G p).1 = C p.1) ∧
      (∀ p : E × ℝ, p.2 ≤ b + ε → G p = (C p.1, p.2)) ∧
      (∀ p : E × ℝ, b ≤ (G p).2 ↔ b ≤ p.2) ∧
      (∀ p : E × ℝ, b < (G p).2 ↔ b < p.2) ∧
      (∀ x ∈ closedBall (0 : E) r, G (x, f x) = (C x, f (C x))) ∧
      G '' {p : E × ℝ | p.1 ∈ closedBall 0 r ∧ b ≤ p.2 ∧ p.2 ≤ f p.1} =
        {p : E × ℝ | p.1 ∈ closedBall 0 r ∧ b ≤ p.2 ∧ p.2 ≤ f p.1} := by
  let a := max (r / 2) (r - δ / 2)
  let d := (a + r) / 2
  have ha : 0 < a := (half_pos hr).trans_le (le_max_left _ _)
  have har : a < r := max_lt (by linarith) (by linarith)
  have had : a < d := by dsimp [d]; linarith
  have hdr : d < r := by dsimp [d]; linarith
  have hda : r - δ ≤ a := by dsimp [a]; linarith [le_max_right (r / 2) (r - δ / 2)]
  let χ : ContDiffBump (0 : E) := ⟨a, d, ha, had⟩
  let u : E → ℝ := fun y => f (C.symm y)
  let v : E → ℝ := fun y => u y + χ y * (f y - u y)
  have hu : ContDiff ℝ ∞ u := hf.comp C.symm.contDiff
  have hv : ContDiff ℝ ∞ v := hu.add (χ.contDiff.mul (hf.sub hu))
  have hCi : C.symm '' closedBall 0 r = closedBall 0 r := by
    calc
      C.symm '' closedBall 0 r = C.symm '' (C '' closedBall 0 r) :=
        congrArg (fun s => C.symm '' s) hC.symm
      _ = closedBall 0 r := C.symm_image_image _
  have hCball : C.symm '' ball 0 r = ball 0 r := by
    have h := C.symm.toHomeomorph.image_interior (closedBall 0 r)
    change C.symm '' interior (closedBall 0 r) = interior (C.symm '' closedBall 0 r) at h
    simpa only [interior_closedBall (0 : E) hr.ne', hCi] using h
  have hCmem (x : E) (hx : x ∈ closedBall 0 r) : C x ∈ closedBall 0 r := by
    rw [← hC]
    exact mem_image_of_mem C hx
  have hCimem (x : E) (hx : x ∈ closedBall 0 r) : C.symm x ∈ closedBall 0 r := by
    rw [← hCi]
    exact mem_image_of_mem C.symm hx
  have hvf (y : E) (hy : y ∈ closedBall 0 r) : v y = f y := by
    by_cases hya : ‖y‖ ≤ a
    · rw [show v y = u y + χ y * (f y - u y) from rfl,
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hya)]
      ring
    · have heq := hnear y hy (hda.trans (le_of_not_ge hya))
      simp only [v, u, heq, sub_self, mul_zero, add_zero]
  have hχzero (y : E) (hy : y ∉ closedBall 0 d) : χ y = 0 := by
    apply χ.zero_of_le_dist
    change d ≤ dist y 0
    rw [dist_zero_right]
    exact le_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
  let g : ℝ × E → ℝ := fun z => u z.2 + z.1 * (v z.2 - u z.2)
  have hg : ContDiff ℝ ∞ g := (hu.comp contDiff_snd).add
    (contDiff_fst.mul ((hv.sub hu).comp contDiff_snd))
  have hg0 (y : E) : g (0, y) = u y := by simp only [g, zero_mul, add_zero]
  have hg1 (y : E) : g (1, y) = v y := by dsimp [g]; ring
  have hfixed : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ closedBall 0 d, g (t, y) = g (0, y) := by
    intro t _ y hy
    simp only [g, v, hχzero y hy, zero_mul, add_zero, sub_self, mul_zero]
  have htrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : E) d,
      (y, g (t, y)) ∈ {p : E × ℝ | b < p.2} := by
    intro t ht y hy
    have hyr : y ∈ ball (0 : E) r := mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hy).trans_lt hdr)
    have hiyr : C.symm y ∈ ball (0 : E) r := by
      rw [← hCball]
      exact mem_image_of_mem C.symm hyr
    have hbu : b < u y := habove _ hiyr
    have hbv : b < v y := by rw [hvf y (ball_subset_closedBall hyr)]; exact habove y hyr
    change b < u y + t * (v y - u y)
    by_cases ht0 : t = 0
    · simpa only [ht0, zero_mul, add_zero] using hbu
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      nlinarith [mul_pos htpos (sub_pos.mpr hbv),
        mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hbu.le)]
  obtain ⟨H, _, _, _, hHfst, hHgraph, _, hHstrict, K, hK, hKb, hHfix⟩ :=
    exists_isotopy_graphOn_endpoints_in_open hg (isCompact_closedBall (0 : E) d)
      hfixed (isOpen_lt continuous_const continuous_snd) htrace
  obtain ⟨ε, hε, hεK⟩ := exists_pos_halfspace_disjoint_of_isCompact hK hKb
  let P : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := C.toEquiv.prodCongr (Equiv.refl ℝ)
      contMDiff_toFun := ((C.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := ((C.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
  let G := P.trans (H 1)
  have hGfst (p : E × ℝ) : (G p).1 = C p.1 := hHfst 1 (P p)
  have hGfix (p : E × ℝ) (hp : p.2 ≤ b + ε) : G p = (C p.1, p.2) :=
    (hHfix 1).1 (hεK (P p) hp)
  have hGgraph (x : E) (hx : x ∈ closedBall 0 r) :
      G (x, f x) = (C x, f (C x)) := by
    have h := hHgraph (C x)
    rw [hg0, hg1, hvf _ (hCmem x hx)] at h
    change H 1 (C x, f x) = (C x, f (C x))
    simpa only [u, C.symm_apply_apply] using h
  have hHupper (p : E × ℝ) : p.2 ≤ u p.1 ↔ (H 1 p).2 ≤ v p.1 := by
    have hmem : H 1 p ∈ (H 1) '' {q : E × ℝ | q.1 ∈ univ ∧ u q.1 < q.2} ↔
        p ∈ {q : E × ℝ | q.1 ∈ univ ∧ u q.1 < q.2} :=
      (H 1).injective.mem_set_image
    rw [show {q : E × ℝ | q.1 ∈ univ ∧ u q.1 < q.2} =
      {q : E × ℝ | q.1 ∈ univ ∧ g (0, q.1) < q.2} by simp only [hg0],
      hHstrict univ] at hmem
    simp only [mem_ofPred_eq, mem_univ, true_and, hg0, hg1, hHfst] at hmem
    exact not_lt.symm.trans (hmem.not.symm.trans not_lt)
  have hGupper (p : E × ℝ) (hp : p.1 ∈ closedBall 0 r) :
      p.2 ≤ f p.1 ↔ (G p).2 ≤ f (C p.1) := by
    have h := hHupper (P p)
    change p.2 ≤ u (C p.1) ↔ (G p).2 ≤ v (C p.1) at h
    simpa only [u, C.symm_apply_apply, hvf _ (hCmem _ hp)] using h
  have hGlower (p : E × ℝ) : b ≤ p.2 ↔ b ≤ (G p).2 := by
    constructor
    · intro hp
      by_contra hn
      have hlt : (G p).2 < b := lt_of_not_ge hn
      have hfix : H 1 (G p) = G p := (hHfix 1).1 (hεK (G p) (by linarith))
      have heq : P p = G p := (H 1).injective hfix.symm
      have ht := congrArg Prod.snd heq
      change p.2 = (G p).2 at ht
      linarith
    · intro hp
      by_contra hn
      have hlt : p.2 < b := lt_of_not_ge hn
      rw [hGfix p (by linarith)] at hp
      exact (not_le_of_gt hlt) hp
  have hGlt (p : E × ℝ) : b < (G p).2 ↔ b < p.2 := by
    constructor
    · intro hp
      by_contra hn
      have hle : p.2 ≤ b := le_of_not_gt hn
      rw [hGfix p (by linarith)] at hp
      exact (not_lt_of_ge hle) hp
    · intro hp
      by_contra hn
      have hle : (G p).2 ≤ b := le_of_not_gt hn
      have hfix : H 1 (G p) = G p := (hHfix 1).1 (hεK (G p) (by linarith))
      have heq : P p = G p := (H 1).injective hfix.symm
      have ht := congrArg Prod.snd heq
      change p.2 = (G p).2 at ht
      linarith
  refine ⟨ε, hε, G, hGfst, hGfix, fun p => (hGlower p).symm, hGlt, hGgraph, ?_⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, (hGlower q).mp hq.2.1, ?_⟩
    · rw [hGfst]
      exact hCmem q.1 hq.1
    · rw [hGfst]
      exact (hGupper q hq.1).mp hq.2.2
  · intro hp
    have hpre : (G.symm p).1 = C.symm p.1 := by
      apply C.injective
      change C (G.symm p).1 = C (C.symm p.1)
      rw [C.apply_symm_apply, ← hGfst, G.apply_symm_apply]
    have hmem : (G.symm p).1 ∈ closedBall 0 r := by
      rw [hpre]
      exact hCimem p.1 hp.1
    refine ⟨G.symm p, ⟨hmem, ?_, ?_⟩, G.apply_symm_apply p⟩
    · apply (hGlower (G.symm p)).mpr
      simpa only [G.apply_symm_apply] using hp.2.1
    · apply (hGupper (G.symm p) hmem).mpr
      simpa only [G.apply_symm_apply, hpre, C.apply_symm_apply] using hp.2.2

theorem exists_diffeomorph_quadratic_cap_eqOn_halfspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : E ≃ₘ[ℝ] E) {r δ c : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hC : C '' closedBall 0 r = closedBall 0 r)
    (hnear : ∀ x ∈ closedBall (0 : E) r, r - δ ≤ ‖x‖ → ‖C.symm x‖ = ‖x‖) :
    ∃ ε > 0, ∃ G : (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
      (∀ p : E × ℝ, (G p).1 = C p.1) ∧
      (∀ p : E × ℝ, p.2 ≤ c - r ^ 2 / 2 + ε → G p = (C p.1, p.2)) ∧
      (∀ p : E × ℝ, c - r ^ 2 / 2 ≤ (G p).2 ↔ c - r ^ 2 / 2 ≤ p.2) ∧
      (∀ p : E × ℝ, c - r ^ 2 / 2 < (G p).2 ↔ c - r ^ 2 / 2 < p.2) ∧
      (∀ x ∈ closedBall (0 : E) r,
        G (x, c - ‖x‖ ^ 2 / 2) = (C x, c - ‖C x‖ ^ 2 / 2)) ∧
      G '' {p : E × ℝ | p.1 ∈ closedBall 0 r ∧
        c - r ^ 2 / 2 ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
        {p : E × ℝ | p.1 ∈ closedBall 0 r ∧
          c - r ^ 2 / 2 ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} := by
  apply exists_diffeomorph_graph_cap_eqOn_halfspace C
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)) hr hδ hC
  · intro x hx
    have hx' := mem_ball_zero_iff.mp hx
    have hsq : ‖x‖ ^ 2 < r ^ 2 := sq_lt_sq₀ (norm_nonneg x) hr.le |>.mpr hx'
    linarith
  · intro x hx hxr
    rw [hnear x hx hxr]

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/GraphCap.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/QuadraticCapCollar.lean ======
section


open Set Metric Filter
open scoped ContDiff Manifold Topology

namespace Diffeomorph

private theorem exists_smooth_quadratic_scaling
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (c : ℝ) :
    ∃ s : ℝ × ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ p, 0 < s p) ∧
      (∀ t, s (0, t) = 1) ∧
      (∃ η > 0, ∀ t, |t - (c - r ^ 2 / 2)| ≤ η →
        s (1, t) = Real.sqrt ((c - t) / (r ^ 2 / 2))) ∧
      ∀ τ t, s (τ, t) ≠ 1 →
        t < c ∧ Real.sqrt (2 * (c - t)) / r ∈ Ioo (1 - δ) (1 + δ) ∧
          Real.sqrt (2 * (c - t)) / (r * s (τ, t)) ∈ Ioo (1 - δ) (1 + δ) := by
  let b := c - r ^ 2 / 2
  let d := r ^ 2 / 2
  let A : ℝ × ℝ → ℝ := fun p => 1 - p.2 * (p.1 - b) / d
  let R : ℝ → ℝ := fun t => Real.sqrt (2 * (c - t)) / r
  have hd : 0 < d := by dsimp [d]; positivity
  have hA : Continuous A := by fun_prop
  have hR : Continuous R := by fun_prop
  have hAb (u : ℝ) : A (b, u) = 1 := by simp only [A, sub_self, mul_zero, zero_div, sub_zero]
  have hRb : R b = 1 := by
    have hsq : 2 * (c - b) = r ^ 2 := by dsimp [b]; ring
    simp only [R, hsq, Real.sqrt_sq hr.le, div_self hr.ne']
  have hnb : ∀ᶠ t in 𝓝 b, ∀ u ∈ Icc (0 : ℝ) 1,
      0 < A (t, u) ∧ t < c ∧ R t ∈ Ioo (1 - δ) (1 + δ) ∧
        R t / Real.sqrt (A (t, u)) ∈ Ioo (1 - δ) (1 + δ) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro u _
    have hQ : ContinuousAt (fun p : ℝ × ℝ => R p.1 / Real.sqrt (A p)) (b, u) :=
      (hR.comp continuous_fst).continuousAt.div (Real.continuous_sqrt.comp hA).continuousAt
        (by rw [hAb, Real.sqrt_one]; exact one_ne_zero)
    have hQb : R b / Real.sqrt (A (b, u)) = 1 := by rw [hRb, hAb, Real.sqrt_one, div_one]
    filter_upwards [hA.continuousAt.eventually
      (eventually_gt_nhds (by rw [hAb]; exact zero_lt_one)),
      (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)).continuousAt.eventually
        (eventually_lt_nhds (show b < c by dsimp [b]; nlinarith [sq_pos_of_pos hr])),
      (hR.comp continuous_fst).continuousAt.eventually
        (isOpen_Ioo.mem_nhds (show R b ∈ Ioo (1 - δ) (1 + δ) by
          rw [hRb]; constructor <;> linarith)),
      hQ.eventually (isOpen_Ioo.mem_nhds
        (show R b / Real.sqrt (A (b, u)) ∈ Ioo (1 - δ) (1 + δ) by
          rw [hQb]; constructor <;> linarith))] with p hp hc hRmem hQmem
    exact ⟨hp, hc, hRmem, hQmem⟩
  obtain ⟨η, hη, hηnb⟩ := Metric.eventually_nhds_iff.mp hnb
  let χ : ContDiffBump b := ⟨η / 4, η / 2, by positivity, by linarith⟩
  let u : ℝ × ℝ → ℝ := fun p => Real.smoothTransition p.1 * χ p.2
  have hu : ContDiff ℝ ∞ u :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have humem (p : ℝ × ℝ) : u p ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact mul_nonneg (Real.smoothTransition.nonneg _) χ.nonneg
    · exact (mul_le_of_le_one_left χ.nonneg (Real.smoothTransition.le_one _)).trans χ.le_one
  have hloc (p : ℝ × ℝ) (hp : χ p.2 ≠ 0) : dist p.2 b < η := by
    have hlt : dist p.2 b < η / 2 := lt_of_not_ge (fun h => hp (χ.zero_of_le_dist h))
    linarith
  have hpos (p : ℝ × ℝ) : 0 < A (p.2, u p) := by
    by_cases hp : χ p.2 = 0
    · simp only [A, u, hp, mul_zero, zero_mul, zero_div, sub_zero, zero_lt_one]
    · exact (hηnb (hloc p hp) _ (humem p)).1
  let s : ℝ × ℝ → ℝ := fun p => Real.sqrt (A (p.2, u p))
  have hAs : ContDiff ℝ ∞ (fun p : ℝ × ℝ => A (p.2, u p)) :=
    contDiff_const.sub ((hu.mul (contDiff_snd.sub contDiff_const)).div_const d)
  refine ⟨s, hAs.sqrt (fun p => (hpos p).ne'), fun p => Real.sqrt_pos.mpr (hpos p), ?_,
    ⟨η / 4, by positivity, ?_⟩, ?_⟩
  · intro t
    simp only [s, A, u, Real.smoothTransition.zero, zero_mul, zero_div, sub_zero, Real.sqrt_one]
  · intro t ht
    have hχ : χ t = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, Real.dist_eq]
      exact ht)
    simp only [s, A, u, Real.smoothTransition.one, one_mul, hχ]
    congr 1
    dsimp [b, d]
    field_simp
    ring
  · intro τ t ht
    have hχ : χ t ≠ 0 := by
      intro hχ
      apply ht
      simp only [s, A, u, hχ, mul_zero, zero_mul, zero_div, sub_zero, Real.sqrt_one]
    have h := hηnb (hloc (τ, t) hχ) _ (humem (τ, t))
    refine ⟨h.2.1, h.2.2.1, ?_⟩
    simpa only [R, s, div_div] using h.2.2.2

private theorem radial_apply_of_norm_div_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E → E) {r δ : ℝ} (hr : 0 < r)
    (hrad : ∀ y ∈ sphere (0 : E) r, ∀ a ∈ Icc (1 - δ) (1 + δ), C (a • y) = a • C y)
    {x : E} (hx : 0 < ‖x‖) (hxr : ‖x‖ / r ∈ Icc (1 - δ) (1 + δ)) :
    C x = (‖x‖ / r) • C ((r / ‖x‖) • x) := by
  have hnorm : (r / ‖x‖) • x ∈ sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_pos hr hx).le]
    exact div_mul_cancel₀ r hx.ne'
  have hscalar : ‖x‖ / r * (r / ‖x‖) = 1 := by field_simp
  have h := hrad _ hnorm _ hxr
  simpa only [smul_smul, hscalar, one_smul] using h

private theorem radial_inv_smul_of_norm_div_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E → E) {r δ s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hrad : ∀ y ∈ sphere (0 : E) r, ∀ a ∈ Icc (1 - δ) (1 + δ), C (a • y) = a • C y)
    {x : E} (hx : 0 < ‖x‖)
    (hxr : ‖x‖ / r ∈ Icc (1 - δ) (1 + δ))
    (hxsr : ‖x‖ / (r * s) ∈ Icc (1 - δ) (1 + δ)) :
    C (s⁻¹ • x) = s⁻¹ • C x := by
  have hnorm : (r / ‖x‖) • x ∈ sphere (0 : E) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_pos hr hx).le]
    exact div_mul_cancel₀ r hx.ne'
  have hscalar : ‖x‖ / (r * s) * (r / ‖x‖) = s⁻¹ := by field_simp
  have h := hrad _ hnorm _ hxsr
  rw [smul_smul, hscalar] at h
  rw [h, radial_apply_of_norm_div_mem C hr hrad hx hxr, smul_smul]
  congr 1
  field_simp

theorem exists_diffeomorph_quadratic_cap_eqOn_radial_collar
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (C : E ≃ₘ[ℝ] E) {r δ c : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (hC : C '' closedBall 0 r = closedBall 0 r)
    (hrad : ∀ x ∈ sphere (0 : E) r, ∀ a ∈ Icc (1 - δ) (1 + δ), C (a • x) = a • C x)
    (hradi : ∀ x ∈ sphere (0 : E) r, ∀ a ∈ Icc (1 - δ) (1 + δ),
      C.symm (a • x) = a • C.symm x) :
    ∃ η > 0, ∃ F : (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
      (∀ p : E × ℝ, |p.2 - (c - r ^ 2 / 2)| ≤ η →
        let s := Real.sqrt ((c - p.2) / (r ^ 2 / 2))
        F p = (s • C (s⁻¹ • p.1), p.2)) ∧
      (∀ p : E × ℝ, c - r ^ 2 / 2 ≤ (F p).2 ↔ c - r ^ 2 / 2 ≤ p.2) ∧
      (∀ p : E × ℝ, c - r ^ 2 / 2 < (F p).2 ↔ c - r ^ 2 / 2 < p.2) ∧
      (∀ x ∈ closedBall (0 : E) r,
        F (x, c - ‖x‖ ^ 2 / 2) = (C x, c - ‖C x‖ ^ 2 / 2)) ∧
      F '' {p : E × ℝ | p.1 ∈ closedBall 0 r ∧
        c - r ^ 2 / 2 ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
        {p : E × ℝ | p.1 ∈ closedBall 0 r ∧
          c - r ^ 2 / 2 ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} := by
  let b := c - r ^ 2 / 2
  let q : E → ℝ := fun x => c - ‖x‖ ^ 2 / 2
  have hCs : C '' sphere 0 r = sphere 0 r := by
    have h := C.toHomeomorph.image_frontier (closedBall 0 r)
    change C '' frontier (closedBall 0 r) = frontier (C '' closedBall 0 r) at h
    simpa only [hC, frontier_closedBall (0 : E) hr.ne'] using h
  have hCis : C.symm '' sphere 0 r = sphere 0 r := by
    calc
      C.symm '' sphere 0 r = C.symm '' (C '' sphere 0 r) :=
        congrArg (fun s => C.symm '' s) hCs.symm
      _ = sphere 0 r := C.symm_image_image _
  have hnear (x : E) (hx : x ∈ closedBall 0 r) (hxr : r - r * δ ≤ ‖x‖) :
      ‖C.symm x‖ = ‖x‖ := by
    have hxpos : 0 < ‖x‖ := by nlinarith
    have ha : ‖x‖ / r ∈ Icc (1 - δ) (1 + δ) := by
      constructor
      · apply (le_div_iff₀ hr).mpr
        nlinarith
      · apply (div_le_iff₀ hr).mpr
        nlinarith [mem_closedBall_zero_iff.mp hx]
    rw [radial_apply_of_norm_div_mem C.symm hr hradi hxpos ha, norm_smul,
      Real.norm_of_nonneg (div_pos hxpos hr).le]
    have hy : (r / ‖x‖) • x ∈ sphere (0 : E) r := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (div_pos hr hxpos).le]
      exact div_mul_cancel₀ r hxpos.ne'
    have hz : C.symm ((r / ‖x‖) • x) ∈ sphere (0 : E) r := by
      rw [← hCis]
      exact mem_image_of_mem C.symm hy
    rw [mem_sphere_zero_iff_norm.mp hz]
    exact div_mul_cancel₀ ‖x‖ hr.ne'
  obtain ⟨ε, hε, G, _, hGslab, hGle, hGlt, hGgraph, hGsolid⟩ :=
    exists_diffeomorph_quadratic_cap_eqOn_halfspace C hr (mul_pos hr hδ) hC hnear (c := c)
  obtain ⟨s, hs, hspos, hs0, ⟨ζ, hζ, hseam⟩, hsrad⟩ :=
    exists_smooth_quadratic_scaling hr hδ c
  let P : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := C.toEquiv.prodCongr (Equiv.refl ℝ)
      contMDiff_toFun := ((C.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := ((C.symm.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff }
  let S (τ : ℝ) := fiberwiseSmul (E := E)
    (hs.comp (contDiff_const.prodMk contDiff_id)) (fun t => (hspos (τ, t)).ne')
  let T (τ : ℝ) := (((S τ).symm.trans P).trans (S τ)).trans P.symm
  have hT (τ : ℝ) (p : E × ℝ) :
      T τ p = (C.symm (s (τ, p.2) • C ((s (τ, p.2))⁻¹ • p.1)), p.2) := rfl
  have hTzero : T 0 = Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞ := by
    apply Diffeomorph.ext
    intro p
    change T 0 p = p
    rw [hT]
    simp only [hs0, inv_one, one_smul, C.symm_apply_apply, Prod.eta]
  have hTcont : Continuous (fun z : ℝ × (E × ℝ) => T z.1 z.2) := by
    have hS : Continuous (fun z : ℝ × (E × ℝ) => s (z.1, z.2.2)) :=
      hs.continuous.comp (continuous_fst.prodMk continuous_snd.snd)
    exact (C.symm.continuous.comp
      (hS.smul (C.continuous.comp
        ((hS.inv₀ (fun z => (hspos (z.1, z.2.2)).ne')).smul continuous_snd.fst)))).prodMk
          continuous_snd.snd
  have hTgraph (τ : ℝ) (x : E) : T τ (x, q x) = (x, q x) := by
    rw [hT]
    by_cases hseq : s (τ, q x) = 1
    · simp only [hseq, inv_one, one_smul, C.symm_apply_apply]
    · have hradial := hsrad τ (q x) hseq
      have hroot : Real.sqrt (2 * (c - q x)) = ‖x‖ := by
        have heq : 2 * (c - q x) = ‖x‖ ^ 2 := by dsimp [q]; ring
        rw [heq, Real.sqrt_sq (norm_nonneg x)]
      rw [hroot] at hradial
      have hx : 0 < ‖x‖ := by
        have := hradial.2.1.1
        have hratio : 0 < ‖x‖ / r := by linarith
        simpa only [zero_mul] using (lt_div_iff₀ hr).mp hratio
      have heq := radial_inv_smul_of_norm_div_mem C hr (hspos (τ, q x)) hrad hx
        ⟨hradial.2.1.1.le, hradial.2.1.2.le⟩ ⟨hradial.2.2.1.le, hradial.2.2.2.le⟩
      rw [heq, smul_smul, mul_inv_cancel₀ (hspos (τ, q x)).ne', one_smul,
        C.symm_apply_apply]
  have hTlevel (τ : ℝ) : T τ '' {p : E × ℝ | p.2 - q p.1 = 0} =
      {p : E × ℝ | p.2 - q p.1 = 0} := by
    have hfix (p : E × ℝ) (hp : p.2 - q p.1 = 0) : T τ p = p := by
      have hp' : p = (p.1, q p.1) := Prod.ext rfl (sub_eq_zero.mp hp)
      rw [hp']
      exact hTgraph τ p.1
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [hfix p hp]
      exact hp
    · intro p hp
      exact ⟨p, hp, hfix p hp⟩
  have hTsub : T 1 '' {p : E × ℝ | p.2 ≤ q p.1} = {p : E × ℝ | p.2 ≤ q p.1} := by
    have h := Homeomorph.image_sublevel_eq_of_image_level_eq (fun τ => (T τ).toHomeomorph)
      (f := fun p : E × ℝ => p.2 - q p.1) (c := 0) (a := 0) (b := 1)
      (by dsimp [q]; fun_prop)
      (fun p => (hTcont.comp (continuous_id.prodMk continuous_const)).continuousOn)
      (by rw [hTzero]; rfl) (fun τ _ => hTlevel τ) 1 ⟨zero_le_one, le_rfl⟩
    change T 1 '' {p : E × ℝ | p.2 - q p.1 ≤ 0} =
      {p : E × ℝ | p.2 - q p.1 ≤ 0} at h
    simpa only [sub_nonpos] using h
  let A : Set (E × ℝ) := {p | p.1 ∈ closedBall 0 r ∧ b ≤ p.2 ∧ p.2 ≤ q p.1}
  have hTupper (p : E × ℝ) : (T 1 p).2 ≤ q (T 1 p).1 ↔ p.2 ≤ q p.1 := by
    change T 1 p ∈ {p : E × ℝ | p.2 ≤ q p.1} ↔ p ∈ {p : E × ℝ | p.2 ≤ q p.1}
    conv_lhs => rw [← hTsub]
    exact (T 1).injective.mem_set_image
  have hnorm_of_bounds (p : E × ℝ) (hb : b ≤ p.2) (hq : p.2 ≤ q p.1) :
      p.1 ∈ closedBall 0 r := by
    rw [mem_closedBall_zero_iff]
    dsimp [b, q] at hb hq
    nlinarith [norm_nonneg p.1]
  have hTA : T 1 '' A = A := by
    have hmem (p : E × ℝ) : T 1 p ∈ A ↔ p ∈ A := by
      change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
      rw [hTupper]
      constructor
      · rintro ⟨_, hb, hq⟩
        exact ⟨hnorm_of_bounds p hb hq, hb, hq⟩
      · rintro ⟨_, hb, hq⟩
        exact ⟨hnorm_of_bounds (T 1 p) hb ((hTupper p).mpr hq), hb, hq⟩
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hmem z).mpr hz
    · intro hp
      exact ⟨(T 1).symm p, (hmem _).mp (by simpa only [(T 1).apply_symm_apply] using hp),
        (T 1).apply_symm_apply p⟩
  refine ⟨min ζ (ε / 2), lt_min hζ (half_pos hε), (T 1).trans G, ?_,
    fun p => hGle (T 1 p), fun p => hGlt (T 1 p), ?_, ?_⟩
  · intro p hp
    change G (T 1 p) = _
    rw [hGslab (T 1 p) (by
      change p.2 ≤ c - r ^ 2 / 2 + ε
      have hle := (abs_le.mp (hp.trans (min_le_right _ _))).2
      linarith), hT, C.apply_symm_apply, hseam p.2 (hp.trans (min_le_left _ _))]
  · intro x hx
    change G (T 1 (x, q x)) = _
    rw [hTgraph]
    exact hGgraph x hx
  · change (G ∘ T 1) '' A = A
    rw [image_comp, hTA]
    exact hGsolid

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/QuadraticCapCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BallChartGluing.lean ======
section


open Set Metric
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_diffeomorph_eqOn_of_partialDiffeomorphs_closedBall {ι : Type*}
    (φ : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {r : ℝ} (hr : 0 < r) {U : ι → Set E} (hU : ∀ i, IsOpen (U i))
    (hs : ∀ i, U i ⊆ (φ i).source) (hcover : closedBall 0 r ⊆ ⋃ i, U i)
    (heq : ∀ i j, EqOn (φ i) (φ j) (U i ∩ U j))
    (himage : ∀ i j, φ i '' (closedBall 0 r ∩ U i) ∩ φ j '' (closedBall 0 r ∩ U j) ⊆
      φ i '' (closedBall 0 r ∩ U i ∩ U j)) :
    ∃ D : E ≃ₘ[ℝ] E, ∀ i, EqOn D (φ i) (closedBall 0 r ∩ U i) := by
  obtain ⟨ψ, hsrc, hψ⟩ := PartialDiffeomorph.exists_gluing_of_isCompact φ
    (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hr.le⟩ hU hs hcover heq himage
  obtain ⟨D, hD⟩ := exists_diffeomorph_eqOn_of_partialDiffeomorph_closedBall ψ hr hsrc
  exact ⟨D, fun i x hx => (hD hx.1).trans (hψ i ⟨hsrc hx.1, hx.2⟩)⟩


theorem exists_diffeomorph_eqOn_of_partialDiffeomorphs_closedBall_of_fiber_preserving {ι : Type*}
    (φ : ι → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    {P : Type*} (f g : E → P) {r : ℝ} (hr : 0 < r) {Ω : Set E} {S : ι → Set P}
    (hU : ∀ i, IsOpen (Ω ∩ f ⁻¹' S i)) (hs : ∀ i, Ω ∩ f ⁻¹' S i ⊆ (φ i).source)
    (hΩ : closedBall 0 r ⊆ Ω) (hcover : f '' closedBall 0 r ⊆ ⋃ i, S i)
    (heq : ∀ i j, EqOn (φ i) (φ j) (Ω ∩ f ⁻¹' (S i ∩ S j)))
    (hf : ∀ i x, x ∈ Ω ∩ f ⁻¹' S i → g (φ i x) = f x) :
    ∃ D : E ≃ₘ[ℝ] E, ∀ i, EqOn D (φ i) (closedBall 0 r ∩ (Ω ∩ f ⁻¹' S i)) := by
  apply exists_diffeomorph_eqOn_of_partialDiffeomorphs_closedBall φ hr hU hs
  · intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcover ⟨x, hx, rfl⟩)
    exact mem_iUnion.mpr ⟨i, hΩ hx, hxi⟩
  · intro i j x hx
    exact heq i j ⟨hx.1.1, hx.1.2, hx.2.2⟩
  · intro i j
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    have hxy : f x = f y := (hf i x hx.2).symm.trans
      ((congrArg g hyx).symm.trans (hf j y hy.2))
    have hxj : x ∈ f ⁻¹' S j := by
      change f x ∈ S j
      rw [hxy]
      exact hy.2.2
    exact ⟨x, ⟨hx, hΩ hx.1, hxj⟩, rfl⟩

theorem exists_diffeomorph_eqOn_of_partialDiffeomorphs_closedBall_of_height_intervals
    (φ : Fin 3 → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E ∞)
    (f g : E → ℝ) {a b τ r : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hab : a + τ ≤ b - τ) {U : Fin 3 → Set E}
    (hU : ∀ i, IsOpen (U i)) (hs : ∀ i, U i ⊆ (φ i).source)
    (hband : ∀ i, ∀ x ∈ closedBall (0 : E) r,
      x ∈ U i ↔ f x ∈ ![Iio (a + τ), Ioo a b, Ioi (b - τ)] i)
    (heq : ∀ i j, EqOn (φ i) (φ j) (U i ∩ U j))
    (h₀ : ∀ x ∈ U 0, g (φ 0 x) = f x)
    (h₁ : ∀ x ∈ U 1, g (φ 1 x) = f x)
    (h₂ : ∀ x ∈ U 2, b ≤ g (φ 2 x) ↔ b ≤ f x) :
    ∃ D : E ≃ₘ[ℝ] E, ∀ i, EqOn D (φ i) (closedBall 0 r ∩ U i) := by
  have hb (i : Fin 3) {x : E} (hx : x ∈ closedBall 0 r ∩ U i) (hi : i ≠ 2) :
      g (φ i x) < b := by
    have h := (hband i x hx.1).mp hx.2
    fin_cases i
    · change g (φ 0 x) < b
      rw [h₀ x hx.2]
      change f x < a + τ at h
      linarith
    · change g (φ 1 x) < b
      rw [h₁ x hx.2]
      exact h.2
    · exact (hi rfl).elim
  have hheight (i : Fin 3) {x : E} (hx : x ∈ closedBall 0 r ∩ U i)
      (hlt : g (φ i x) < b) : g (φ i x) = f x := by
    fin_cases i
    · exact h₀ x hx.2
    · exact h₁ x hx.2
    · have hxb : f x < b := lt_of_not_ge (fun h => (not_le_of_gt hlt) ((h₂ x hx.2).mpr h))
      have hxa : b - τ < f x := (hband 2 x hx.1).mp hx.2
      have hx₁ : x ∈ U 1 := (hband 1 x hx.1).mpr ⟨by linarith, hxb⟩
      change g (φ 2 x) = f x
      rw [heq 2 1 ⟨hx.2, hx₁⟩]
      exact h₁ x hx₁
  apply exists_diffeomorph_eqOn_of_partialDiffeomorphs_closedBall φ hr hU hs
  · intro x hx
    by_cases hlo : f x < a + τ
    · exact mem_iUnion.mpr ⟨0, (hband 0 x hx).mpr hlo⟩
    · by_cases hhi : b - τ < f x
      · exact mem_iUnion.mpr ⟨2, (hband 2 x hx).mpr hhi⟩
      · exact mem_iUnion.mpr ⟨1, (hband 1 x hx).mpr ⟨by linarith, by linarith⟩⟩
  · exact heq
  · intro i j
    rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    by_cases hij : i = j
    · subst j
      exact ⟨x, ⟨hx, hx.2⟩, rfl⟩
    · have hlt : g (φ i x) < b := by
        by_cases hi : i = 2
        · have hj : j ≠ 2 := fun hj => hij (hi.trans hj.symm)
          rw [← hyx]
          exact hb j hy hj
        · exact hb i hx hi
      have hxy : f x = f y := (hheight i hx hlt).symm.trans
        ((congrArg g hyx).symm.trans (hheight j hy (by rw [hyx]; exact hlt)))
      have hxj : x ∈ U j := (hband j x hx.1).mpr (by
        rw [hxy]
        exact (hband j y hy.1).mp hy.2)
      exact ⟨x, ⟨hx, hxj⟩, rfl⟩

end DifferentialGeometry.Topology.Manifold
end
-- ====== end DifferentialGeometry/Topology/Manifold/BallChartGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/QuadraticCaps.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.ODE

namespace Diffeomorph

private theorem exists_rescaled_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E ≃ₘ[ℝ] E)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × E => G z.1 z.2))
    (hGi : ContDiff ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2))
    {U : Set ℝ} (hU : IsOpen U) {R : ℝ → ℝ} (hR : ContDiffOn ℝ ∞ R U)
    (hRne : ∀ t ∈ U, R t ≠ 0) {r : ℝ} (hr : r ≠ 0) :
    ∃ φ : PartialDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (E × ℝ) (E × ℝ) ∞,
      φ.source = Prod.snd ⁻¹' U ∧
      ∀ z, φ z = (G z.2 ((r / R z.2) • z.1), z.2) := by
  let S := PartialDiffeomorph.fiberwiseSmulOn (E := E) hU
    (contDiffOn_const.div hR hRne) (fun t ht => div_ne_zero hr (hRne t ht))
  let P : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := Equiv.prodCongrLeft (fun t => (G t).toEquiv)
      contMDiff_toFun :=
        ((hG.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd).contMDiff
      contMDiff_invFun :=
        ((hGi.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_snd).contMDiff }
  refine ⟨S.trans P.toPartialDiffeomorph, ?_, fun _ => rfl⟩
  change (Prod.snd ⁻¹' U) ∩ S ⁻¹' univ = Prod.snd ⁻¹' U
  simp

open DifferentialGeometry.Topology.Manifold in
theorem exists_diffeomorph_eqOn_quadratic_cap_charts
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (Q : H ≃ₘ[ℝ] (E × ℝ)) (A₀ A₁ F : (E × ℝ) ≃ₘ[ℝ] (E × ℝ))
    (C : E ≃ₘ[ℝ] E) (G : ℝ → E ≃ₘ[ℝ] E)
    (hA₀ : ∀ z, (A₀ z).2 = z.2) (hA₁ : ∀ z, (A₁ z).2 = z.2)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × E => G z.1 z.2))
    (hGi : ContDiff ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2))
    {a b c₀ c₁ r η τ ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (ha : a = c₀ + r ^ 2 / 2) (hb : b = c₁ - r ^ 2 / 2)
    (hτ : 0 < τ) (hτη : τ ≤ η) (hab : a + τ ≤ b - τ)
    {R : ℝ → ℝ} (hR : ContDiffOn ℝ ∞ R (Ioo c₀ c₁))
    (hRpos : ∀ t ∈ Ioo c₀ c₁, 0 < R t)
    (hR₀ : ∀ t ∈ Icc c₀ (a + τ), R t ^ 2 = 2 * (t - c₀))
    (hR₁ : ∀ t ∈ Icc (b - τ) c₁, R t ^ 2 = 2 * (c₁ - t))
    (hQ : ∀ z ∈ closedBall (0 : H) ρ,
      (Q z).2 ∈ Icc c₀ c₁ ∧ ‖(Q z).1‖ ≤ R (Q z).2)
    {V : Set E} (hV : IsOpen V) (hVr : closedBall 0 r ⊆ V)
    (h₀ : ∀ t ∈ Icc (a - η) (a + η), ∀ x ∈ V,
      G t x = (A₀ (quadraticLevelScaling a c₀ x t, t)).1)
    (h₁ : ∀ t ∈ Icc (b - η) (b + η), ∀ x ∈ V,
      G t x = (A₁ (quadraticLevelScaling b c₁ (C x) t, t)).1)
    (hF : ∀ z : E × ℝ, |z.2 - b| ≤ τ →
      F z = (Real.sqrt ((c₁ - z.2) / (r ^ 2 / 2)) •
        C ((Real.sqrt ((c₁ - z.2) / (r ^ 2 / 2)))⁻¹ • z.1), z.2))
    (hFside : ∀ z, b ≤ (F z).2 ↔ b ≤ z.2) :
    ∃ D : H ≃ₘ[ℝ] (E × ℝ),
      (∀ z ∈ closedBall (0 : H) ρ, (Q z).2 < a + τ → D z = A₀ (Q z)) ∧
      (∀ z ∈ closedBall (0 : H) ρ, (Q z).2 ∈ Ioo a b →
        D z = (G (Q z).2 ((r / R (Q z).2) • (Q z).1), (Q z).2)) ∧
      (∀ z ∈ closedBall (0 : H) ρ, b - τ < (Q z).2 → D z = A₁ (F (Q z))) := by
  have hca : c₀ < a := by rw [ha]; nlinarith [sq_pos_of_pos hr]
  have hbc : b < c₁ := by rw [hb]; nlinarith [sq_pos_of_pos hr]
  have hab' : a < b := by linarith
  have hsub : Ioo a b ⊆ Ioo c₀ c₁ := fun _ ht => ⟨hca.trans ht.1, ht.2.trans hbc⟩
  obtain ⟨M, hMs, hM⟩ := exists_rescaled_family G hG hGi isOpen_Ioo (hR.mono hsub)
    (fun t ht => (hRpos t (hsub ht)).ne') hr.ne'
  let W : Set (E × ℝ) := Prod.snd ⁻¹' Ioo c₀ c₁
  let N : E × ℝ → E := fun z => (r / R z.2) • z.1
  have hW : IsOpen W := isOpen_Ioo.preimage continuous_snd
  have hN : ContDiffOn ℝ ∞ N W :=
    (contDiffOn_const.div (hR.comp contDiff_snd.contDiffOn (fun _ hz => hz))
      (fun z hz => (hRpos z.2 hz).ne')).smul contDiff_fst.contDiffOn
  let Ω : Set (E × ℝ) := {z | z.2 < a} ∪ {z | b < z.2} ∪ (W ∩ N ⁻¹' V)
  have hΩ : IsOpen Ω := ((isOpen_lt continuous_snd continuous_const).union
    (isOpen_lt continuous_const continuous_snd)).union
      (hN.continuousOn.isOpen_inter_preimage hW hV)
  have hQΩ : ∀ z ∈ closedBall (0 : H) ρ, Q z ∈ Ω := by
    intro z hz
    by_cases hlow : (Q z).2 < a
    · exact Or.inl (Or.inl hlow)
    by_cases hhigh : b < (Q z).2
    · exact Or.inl (Or.inr hhigh)
    have ht : (Q z).2 ∈ Ioo c₀ c₁ :=
      ⟨hca.trans_le (le_of_not_gt hlow), (le_of_not_gt hhigh).trans_lt hbc⟩
    refine Or.inr ⟨ht, hVr ?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖(r / R (Q z).2) • (Q z).1‖ ≤ r
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr (hRpos _ ht)).le]
    calc
      _ ≤ (r / R (Q z).2) * R (Q z).2 :=
        mul_le_mul_of_nonneg_left (hQ z hz).2 (div_pos hr (hRpos _ ht)).le
      _ = r := div_mul_cancel₀ _ (hRpos _ ht).ne'
  have hΩmid {z : E × ℝ} (hz : z ∈ Ω) (ht : z.2 ∈ Ioo a b) : N z ∈ V := by
    rcases hz with (hz | hz) | hz
    · exact False.elim ((not_lt_of_gt ht.1) hz)
    · exact False.elim ((not_lt_of_gt ht.2) hz)
    · exact hz.2
  have hscale₀ (t : ℝ) (ht : t ∈ Ioo a (a + τ)) (x : E) :
      quadraticLevelScaling a c₀ ((r / R t) • x) t = x := by
    have htc : t ∈ Ioo c₀ c₁ := ⟨hca.trans ht.1, by linarith [ht.2]⟩
    apply quadraticLevelScaling_smul_div_of_sq hr (hRpos t htc)
    rw [hR₀ t ⟨htc.1.le, ht.2.le⟩, ha]
    field_simp
    ring
  have hscale₁ (t : ℝ) (ht : t ∈ Ioo (b - τ) b) (x : E) :
      quadraticLevelScaling b c₁ x t = (R t / r) • x := by
    have htc : t ∈ Ioo c₀ c₁ := ⟨by linarith [ht.1], ht.2.trans hbc⟩
    apply quadraticLevelScaling_eq_smul_of_sq hr (hRpos t htc).le
    rw [hR₁ t ⟨ht.1.le, htc.2.le⟩, hb]
    field_simp
    ring
  have hsqrt (t : ℝ) (ht : t ∈ Ioo (b - τ) b) :
      Real.sqrt ((c₁ - t) / (r ^ 2 / 2)) = R t / r := by
    have htc : t ∈ Ioo c₀ c₁ := ⟨by linarith [ht.1], ht.2.trans hbc⟩
    have heq : (c₁ - t) / (r ^ 2 / 2) = (R t / r) ^ 2 := by
      rw [div_pow, hR₁ t ⟨ht.1.le, htc.2.le⟩]
      field_simp
    rw [heq, Real.sqrt_sq (div_pos (hRpos t htc) hr).le]
  have hM₀ {z : E × ℝ} (hz : z ∈ Ω) (ht : z.2 ∈ Ioo a (a + τ)) : M z = A₀ z := by
    have htab : z.2 ∈ Ioo a b := ⟨ht.1, by linarith [ht.2]⟩
    rw [hM, h₀ z.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ (hΩmid hz htab), hscale₀ z.2 ht]
    exact Prod.ext rfl (hA₀ z).symm
  have hM₁ {z : E × ℝ} (hz : z ∈ Ω) (ht : z.2 ∈ Ioo (b - τ) b) : M z = A₁ (F z) := by
    have htab : z.2 ∈ Ioo a b := ⟨by linarith [ht.1], ht.2⟩
    rw [hM, h₁ z.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ (hΩmid hz htab), hscale₁ z.2 ht,
      hF z (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩), hsqrt z.2 ht, inv_div]
    exact Prod.ext rfl (hA₁ ((R z.2 / r) • C ((r / R z.2) • z.1), z.2)).symm
  let S := Q
  let φ : Fin 3 → PartialDiffeomorph 𝓘(ℝ, H) 𝓘(ℝ, H) H H ∞ :=
    ![(Q.trans (A₀.trans S.symm)).toPartialDiffeomorph,
      (Q.toPartialDiffeomorph.trans M).trans S.symm.toPartialDiffeomorph,
      (Q.trans (F.trans (A₁.trans S.symm))).toPartialDiffeomorph]
  let f : H → ℝ := fun z => (Q z).2
  let g : H → ℝ := fun z => (S z).2
  let U : Fin 3 → Set H := fun i =>
    Q ⁻¹' (Ω ∩ Prod.snd ⁻¹' (![Iio (a + τ), Ioo a b, Ioi (b - τ)] i))
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact (hΩ.inter (isOpen_Iio.preimage continuous_snd)).preimage Q.continuous
    · exact (hΩ.inter (isOpen_Ioo.preimage continuous_snd)).preimage Q.continuous
    · exact (hΩ.inter (isOpen_Ioi.preimage continuous_snd)).preimage Q.continuous
  have hUs : ∀ i, U i ⊆ (φ i).source := by
    intro i z hz
    fin_cases i
    · exact mem_univ _
    · change (z ∈ univ ∧ Q z ∈ M.source) ∧ _ ∈ univ
      exact ⟨⟨mem_univ _, by rw [hMs]; exact hz.2⟩, mem_univ _⟩
    · exact mem_univ _
  have hband : ∀ i, ∀ z ∈ closedBall (0 : H) ρ,
      z ∈ U i ↔ f z ∈ ![Iio (a + τ), Ioo a b, Ioi (b - τ)] i := by
    intro i z hz
    exact and_iff_right (hQΩ z hz)
  have heq₀₁ : EqOn (φ 0) (φ 1) (U 0 ∩ U 1) := by
    intro z hz
    change S.symm (A₀ (Q z)) = S.symm (M (Q z))
    rw [hM₀ hz.1.1 ⟨hz.2.2.1, hz.1.2⟩]
  have heq₁₂ : EqOn (φ 1) (φ 2) (U 1 ∩ U 2) := by
    intro z hz
    change S.symm (M (Q z)) = S.symm (A₁ (F (Q z)))
    rw [hM₁ hz.1.1 ⟨hz.2.2, hz.1.2.2⟩]
  have hempty : U 0 ∩ U 2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hlow : (Q z).2 < a + τ := hz.1.2
    have hhigh : b - τ < (Q z).2 := hz.2.2
    linarith
  have heq : ∀ i j, EqOn (φ i) (φ j) (U i ∩ U j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact fun _ _ => rfl
    · exact heq₀₁
    · change EqOn (φ 0) (φ 2) (U 0 ∩ U 2)
      rw [hempty]; exact eqOn_empty _ _
    · exact fun _ hz => (heq₀₁ ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
    · exact heq₁₂
    · change EqOn (φ 2) (φ 0) (U 2 ∩ U 0)
      rw [inter_comm, hempty]; exact eqOn_empty _ _
    · exact fun _ hz => (heq₁₂ ⟨hz.2, hz.1⟩).symm
    · exact fun _ _ => rfl
  obtain ⟨D, hD⟩ :=
    exists_diffeomorph_eqOn_of_partialDiffeomorphs_closedBall_of_height_intervals
      φ f g hρ hτ hab hU hUs hband heq
      (by intro z _; change (S (S.symm (A₀ (Q z)))).2 = _; rw [S.apply_symm_apply, hA₀])
      (by intro z _; change (S (S.symm (M (Q z)))).2 = _; rw [S.apply_symm_apply, hM])
      (by intro z _; change (b ≤ (S (S.symm (A₁ (F (Q z))))).2 ↔ b ≤ (Q z).2)
          rw [S.apply_symm_apply, hA₁]; exact hFside (Q z))
  refine ⟨D.trans S, ?_, ?_, ?_⟩
  · intro z hz ht
    change S (D z) = A₀ (Q z)
    rw [hD 0 ⟨hz, (hband 0 z hz).mpr ht⟩]
    exact S.apply_symm_apply _
  · intro z hz ht
    change S (D z) = _
    rw [hD 1 ⟨hz, (hband 1 z hz).mpr ht⟩]
    change S (S.symm (M (Q z))) = _
    rw [S.apply_symm_apply, hM]
  · intro z hz ht
    change S (D z) = A₁ (F (Q z))
    rw [hD 2 ⟨hz, (hband 2 z hz).mpr ht⟩]
    exact S.apply_symm_apply _

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/QuadraticCaps.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/TwoCriticalPoints.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle

namespace DifferentialGeometry.Topology.SphereSeparation

open Schoenflies (Plane)

private theorem exists_diffeomorph_image_sphere_of_nondegenerate_extrema
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p q : SphereTwo}
    (hp : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hq : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) q)
    (hmin : ∀ x, x ≠ p → e p 2 < e x 2)
    (hmax : ∀ x, x ≠ q → e x 2 < e q 2) (hpq : p ≠ q)
    (hcrit : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x = p ∨ x = q) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range e := by
  obtain ⟨r, hr, hab, A₀, A₁, hA₀, hA₁, hcap₀, hcap₁, C, hC,
      δ, hδ, hδhalf, hrad, G, hG, hGi, hlevels, η, hη, _, _, V, hV, hVr, h₀, h₁⟩ :=
    exists_height_disk_family_eqOn_extremum_neighborhoods he hp hq hmin hmax hpq hcrit
  obtain ⟨ηF, hηF, F, hF, hFside, _, hFgraph, _⟩ :=
    Diffeomorph.exists_diffeomorph_quadratic_cap_eqOn_radial_collar
      (c := e q 2) C hr hδ hδhalf hC
      (fun x hx s hs => (hrad x hx s hs).1) (fun x hx s hs => (hrad x hx s hs).2)
  obtain ⟨ε, τ, hε, hεr, hεh, hτ, hτmin, _, hτgap, hR₀, hR₁⟩ :=
    exists_quadraticCapsule_cap_intervals hr hab (lt_min hη hηF)
  let c₀ := e p 2
  let c₁ := e q 2
  let a := c₀ + r ^ 2 / 2
  let b := c₁ - r ^ 2 / 2
  let R : ℝ → ℝ := fun t =>
    quadraticCapsuleRadius ε (2 * r) ((c₁ - c₀) / 2) (t - (c₀ + c₁) / 2)
  have hshift (t : ℝ) : t ∈ Ioo c₀ c₁ →
      t - (c₀ + c₁) / 2 ∈ Ioo (-((c₁ - c₀) / 2)) ((c₁ - c₀) / 2) := by
    intro ht
    constructor <;> linarith [ht.1, ht.2]
  have hR : ContDiffOn ℝ ∞ R (Ioo c₀ c₁) :=
    (contDiffOn_quadraticCapsuleRadius hε hεr hεh).comp
      (contDiff_id.sub contDiff_const).contDiffOn hshift
  have hRpos : ∀ t ∈ Ioo c₀ c₁, 0 < R t := fun t ht =>
    quadraticCapsuleRadius_pos hε hεr hεh (hshift t ht)
  have hRnonneg : ∀ t, 0 ≤ R t := fun _ => Real.sqrt_nonneg _
  obtain ⟨Q, hQball, hQsphere⟩ :=
    exists_diffeomorph_quadraticCapsule_eq_radius 2 hε hεr hεh ((c₀ + c₁) / 2)
  have hleft : (c₀ + c₁) / 2 - (c₁ - c₀) / 2 = c₀ := by ring
  have hright : (c₀ + c₁) / 2 + (c₁ - c₀) / 2 = c₁ := by ring
  rw [hleft, hright] at hQball hQsphere
  have hQ : ∀ z ∈ closedBall (0 : EuclideanThree) 1,
      (Q z).2 ∈ Icc c₀ c₁ ∧ ‖(Q z).1‖ ≤ R (Q z).2 := by
    intro z hz
    exact hQball.subset (mem_image_of_mem Q hz)
  obtain ⟨D, hD₀, hDmid, hD₁⟩ :=
    Diffeomorph.exists_diffeomorph_eqOn_quadratic_cap_charts
      Q A₀ A₁ F C G hA₀ hA₁ hG hGi hr zero_lt_one (a := a) (b := b) rfl rfl
      hτ (hτmin.trans (min_le_left _ _)) (by dsimp [a, b, c₀, c₁]; linarith)
      hR hRpos hR₀ hR₁ hQ hV hVr h₀ h₁
      (fun z hz => hF z (hz.trans (hτmin.trans (min_le_right _ _)))) hFside
  have hca : c₀ < a := by dsimp [a]; nlinarith [sq_pos_of_pos hr]
  have hbc : b < c₁ := by dsimp [b]; nlinarith [sq_pos_of_pos hr]
  have hDs := Function.image_eq_union_of_quadratic_cap_formulas Q D (sphere 0 1)
    A₀ A₁ F (fun t => G t) C R hr hab.le hQsphere
    (fun t _ => hRnonneg t) (fun t ht => hRpos t ⟨hca.trans ht.1, ht.2.trans hbc⟩)
    (fun t ht => hR₀ t ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => hR₁ t ⟨by linarith [ht.1], ht.2⟩) hC hFgraph
    (fun z hz ht => hD₀ z (sphere_subset_closedBall hz) (by dsimp [a, c₀]; linarith))
    (fun z hz ht => hDmid z (sphere_subset_closedBall hz) ht)
    (fun z hz ht => hD₁ z (sphere_subset_closedBall hz) (by dsimp [b, c₁]; linarith))
  let S := (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2).toDiffeomorph
  let f : SphereTwo → Plane × ℝ := S ∘ e
  have hfheight (x : SphereTwo) : (f x).2 = e x 2 := by
    exact EuclideanSpace.equivProdLast_snd 2 (e x)
  have hmiddle : (fun z : Plane × ℝ => (G z.2 z.1, z.2)) ''
      (sphere 0 r ×ˢ Ioo a b) = f '' {x | (f x).2 ∈ Ioo a b} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      obtain ⟨x, hx, heq⟩ := (hlevels t ⟨ht.1.le, ht.2.le⟩).subset ⟨y, hy, rfl⟩
      have hxt : (f x).2 = t := (hfheight x).trans hx
      exact ⟨x, by change (f x).2 ∈ Ioo a b; rw [hxt]; exact ht, Prod.ext heq hxt⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, heq⟩ := (hlevels (f x).2 ⟨hx.1.le, hx.2.le⟩).symm.subset
        ⟨x, (hfheight x).symm, rfl⟩
      exact ⟨(y, (f x).2), ⟨hy, hx⟩, Prod.ext heq rfl⟩
  have hcap₀' : f '' {x | (f x).2 ≤ a} =
      (fun x => A₀ (x, c₀ + ‖x‖ ^ 2 / 2)) '' closedBall 0 r := by
    simp only [hfheight]
    change (EuclideanSpace.equivProdLast 2 ∘ e) '' _ = _
    simpa only [one_div, inv_mul_eq_div] using hcap₀
  have hcap₁' : f '' {x | b ≤ (f x).2} =
      (fun x => A₁ (x, c₁ - ‖x‖ ^ 2 / 2)) '' closedBall 0 r := by
    simp only [hfheight]
    change (EuclideanSpace.equivProdLast 2 ∘ e) '' _ = _
    simpa only [neg_div, one_div, neg_mul, inv_mul_eq_div, ← sub_eq_add_neg] using hcap₁
  have hDrange : D '' sphere 0 1 = range f := by
    rw [hDs, ← hcap₀', ← hcap₁', hmiddle, ← image_union, ← image_union]
    have hcover : {x | (f x).2 ≤ a} ∪ {x | (f x).2 ∈ Ioo a b} ∪
        {x | b ≤ (f x).2} = univ := by
      ext x
      simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases hlo : (f x).2 ≤ a
      · exact Or.inl (Or.inl hlo)
      · by_cases hhi : b ≤ (f x).2
        · exact Or.inr hhi
        · exact Or.inl (Or.inr ⟨lt_of_not_ge hlo, lt_of_not_ge hhi⟩)
    rw [hcover, image_univ]
  refine ⟨D.trans S.symm, ?_⟩
  change (S.symm ∘ D) '' sphere 0 1 = range e
  rw [image_comp, hDrange, show f = S ∘ e from rfl, range_comp]
  exact S.symm_image_image (range e)


theorem exists_diffeomorph_image_sphere_of_ncard_criticalPoints_eq_two
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun y => e y 2) x)
    (hcard : {x | IsCriticalPointAt (𝓡 2) (fun y => e y 2) x}.ncard = 2) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range e := by
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  let : Infinite SphereTwo := by
    let p : SphereTwo := ⟨EuclideanSpace.single 0 1, by simp⟩
    exact Infinite.of_injective (f := (stereographic' 2 p).symm)
      ((stereographic' 2 p).symm.isOpenEmbedding (by simp)).injective
  have hinj := injOn_criticalPoints_of_ncard_eq_two hf.continuous hcard
  obtain ⟨p, q, hpq, hset, hb, hp, hq⟩ :=
    exists_min_max_of_ncard_criticalPoints_eq_two hf.continuous hinj hcard
  have hpc : IsCriticalPointAt (𝓡 2) (fun y => e y 2) p := by
    change p ∈ {x | IsCriticalPointAt (𝓡 2) (fun y => e y 2) x}
    rw [hset]
    exact mem_insert p {q}
  have hqc : IsCriticalPointAt (𝓡 2) (fun y => e y 2) q := by
    change q ∈ {x | IsCriticalPointAt (𝓡 2) (fun y => e y 2) x}
    rw [hset]
    exact mem_insert_of_mem p (mem_singleton q)
  refine exists_diffeomorph_image_sphere_of_nondegenerate_extrema he (hnd p hpc) (hnd q hqc)
    (fun x hx => lt_of_le_of_ne (hb x).1 (fun h => hx ((hp x).mp h.symm)))
    (fun x hx => lt_of_le_of_ne (hb x).2 (fun h => hx ((hq x).mp h)))
    (fun h => hpq.ne (congrArg (fun x => e x 2) h)) ?_
  intro x hx
  have hmem : x ∈ ({p, q} : Set SphereTwo) := hset.subset hx
  simpa only [mem_insert_iff, mem_singleton_iff] using hmem

theorem exists_diffeomorph_image_sphere_of_no_saddles
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun y => e y 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun y => e y 2) x})
    (hno : ∀ p, IsCriticalPointAt (𝓡 2) (fun y => e y 2) p → sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) ≠ 1) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range e := by
  apply exists_diffeomorph_image_sphere_of_ncard_criticalPoints_eq_two he hnd
  exact ncard_criticalPoints_sphere_two_of_no_saddles
    ((EuclideanSpace.proj 2).contMDiff.comp he.contMDiff) hnd hinj hno

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/TwoCriticalPoints.lean ======
