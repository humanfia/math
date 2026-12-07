-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Inverse.lean, DifferentialGeometry/Topology/Homeomorph/NormShift.lean, DifferentialGeometry/Topology/Manifold/ComplementarySectorRounding.lean, DifferentialGeometry/Topology/Homeomorph/ChartExtension.lean, DifferentialGeometry/Topology/Manifold/AmbientCornerRounding.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Submission.DG.Topology.Diffeomorph.Perturbation
import Submission.DG.Topology.Manifold.InverseFunction.ContDiffOn
import Submission.DG.Analysis.Calculus.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Topology.Manifold.SectorRoundingComparison
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Inverse.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Homeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {n : WithTop ℕ∞}

theorem isLocalDiffeomorphAt_symm (h : M ≃ₜ N) {x : M}
    (hx : IsLocalDiffeomorphAt I J n h x) :
    IsLocalDiffeomorphAt J I n h.symm (h x) := by
  obtain ⟨e, hxe, he⟩ := hx
  refine ⟨e.symm, ?_, ?_⟩
  · change h x ∈ e.target
    rw [he hxe]
    exact e.map_source hxe
  · intro y hy
    apply h.injective
    rw [h.apply_symm_apply]
    have hy' : y ∈ e.target := hy
    exact ((he (e.map_target hy')).trans (e.right_inv hy')).symm

theorem isLocalDiffeomorphAt_symm_iff (h : M ≃ₜ N) {y : N} :
    IsLocalDiffeomorphAt J I n h.symm y ↔
      IsLocalDiffeomorphAt I J n h (h.symm y) := by
  constructor
  · intro hy
    exact h.symm.isLocalDiffeomorphAt_symm hy
  · intro hx
    simpa only [h.apply_symm_apply] using h.isLocalDiffeomorphAt_symm hx

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/LocalDiffeomorph/Inverse.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/NormShift.lean ======
section


open Set
open scoped ContDiff Manifold NNReal

private theorem lipschitz_smoothAbs_sub_norm
    {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith 1 (fun x : E => Real.smoothAbs ε ‖x‖ - ‖x‖) := by
  have hbound (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
      |(Real.smoothAbs ε a - a) - (Real.smoothAbs ε b - b)| ≤ b - a := by
    have hm := (Real.smoothAbs.strictMonoOn_Ici hε).monotoneOn ha hb hab
    have hl := (Real.smoothAbs.lipschitzWith ε).dist_le_mul a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr hm)] at hl
    rw [abs_le]
    constructor <;> linarith
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · exact (hbound ‖x‖ ‖y‖ (norm_nonneg _) (norm_nonneg _) hxy).trans
      (by simpa only [norm_sub_rev] using norm_sub_norm_le y x)
  · rw [abs_sub_comm]
    exact (hbound ‖y‖ ‖x‖ (norm_nonneg _) (norm_nonneg _) hyx).trans (norm_sub_norm_le x y)

private theorem lipschitz_smoothAbs_norm_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) (v : E) :
    LipschitzWith ‖v‖₊ (fun x : E => (Real.smoothAbs ε ‖x‖ - ‖x‖) • v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul]
  have hb := (lipschitz_smoothAbs_sub_norm (E := E) hε).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hb
  change |(Real.smoothAbs ε ‖x‖ - ‖x‖) - (Real.smoothAbs ε ‖y‖ - ‖y‖)| * ‖v‖ ≤ ‖v‖ * dist x y
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hb (norm_nonneg v)

noncomputable def Homeomorph.smoothAbsNormShift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) (v : E) (hv : ‖v‖ < 1) : E ≃ₜ E :=
  (Diffeomorph.addLipschitz (𝕜 := ℝ) (n := 0)
    (contDiff_zero.mpr (lipschitz_smoothAbs_norm_shift hε v).continuous)
    (lipschitz_smoothAbs_norm_shift hε v) (show ‖v‖₊ < 1 from hv)).toHomeomorph

@[simp] theorem Homeomorph.smoothAbsNormShift_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) (v : E) (hv : ‖v‖ < 1) (x : E) :
    Homeomorph.smoothAbsNormShift hε v hv x = x + (Real.smoothAbs ε ‖x‖ - ‖x‖) • v := rfl

theorem Homeomorph.isLocalDiffeomorphAt_smoothAbsNormShift
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) (v : E) (hv : ‖v‖ < 1) {x : E} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Homeomorph.smoothAbsNormShift hε v hv) x := by
  let f : E → E := fun y => (Real.smoothAbs ε ‖y‖ - ‖y‖) • v
  have hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set E) := by
    intro y hy
    have hn : ContDiffAt ℝ ∞ (norm : E → ℝ) y := contDiffAt_norm ℝ hy
    exact (((Real.smoothAbs.contDiff ε).contDiffAt.comp y hn).sub hn).smul
      contDiffAt_const |>.contDiffWithinAt
  have hfAt := hf.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)
  have hb : ‖-fderiv ℝ f x‖ < 1 := by
    rw [norm_neg]
    exact (norm_fderiv_le_of_lipschitz ℝ (lipschitz_smoothAbs_norm_shift hε v)).trans_lt hv
  have hi : IsUnit (1 + fderiv ℝ f x) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hb
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit hi.unit
  have hL : (L : E →L[ℝ] E) = 1 + fderiv ℝ f x := hi.unit_spec
  apply
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    _ (contDiff_id.contDiffOn.add hf).contMDiffOn isClosed_singleton.isOpen_compl x hx L
  rw [hL]
  exact ((hasFDerivAt_id x).add (hfAt.differentiableAt (by simp)).hasFDerivAt).hasMFDerivAt

theorem Homeomorph.smoothAbsNormShift_apply_eq_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) (v : E) (hv : ‖v‖ < 1) {x : E} (hx : ε ≤ ‖x‖) :
    smoothAbsNormShift hε v hv x = x := by
  rw [smoothAbsNormShift_apply, Real.smoothAbs.eq_self_of_le hε hx, sub_self, zero_smul, add_zero]
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/NormShift.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/ComplementarySectorRounding.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Homeomorph

private noncomputable def planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

private noncomputable def diagonal : EuclideanSpace ℝ (Fin 2) :=
  planeCoordinates.symm ((1 : ℝ) / 2, (1 : ℝ) / 2)

private theorem norm_diagonal_lt : ‖diagonal‖ < 1 := by
  have h : ‖diagonal‖ ^ 2 = (1 : ℝ) / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two, diagonal, planeCoordinates]
  nlinarith [norm_nonneg diagonal]

private theorem norm_planeCoordinates_symm_sq (p : ℝ × ℝ) :
    ‖planeCoordinates.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two]
  rfl

noncomputable def smoothAbsCorner {ε : ℝ} (hε : 0 < ε) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  planeCoordinates.symm.toHomeomorph.trans
    ((smoothAbsNormShift hε diagonal norm_diagonal_lt).trans planeCoordinates.toHomeomorph)

private theorem smoothAbsCorner_apply_norm {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    smoothAbsCorner hε p =
      (p.1 + (Real.smoothAbs ε ‖planeCoordinates.symm p‖ - ‖planeCoordinates.symm p‖) / 2,
       p.2 + (Real.smoothAbs ε ‖planeCoordinates.symm p‖ - ‖planeCoordinates.symm p‖) / 2) := by
  change planeCoordinates (planeCoordinates.symm p +
    (Real.smoothAbs ε ‖planeCoordinates.symm p‖ - ‖planeCoordinates.symm p‖) • diagonal) = _
  rw [map_add, map_smul, planeCoordinates.apply_symm_apply]
  change (p.1 + _ * (1 / 2), p.2 + _ * (1 / 2)) = _
  simp only [div_eq_mul_inv, one_mul]

@[simp] theorem smoothAbsCorner_apply {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    smoothAbsCorner hε p =
      (p.1 + (Real.smoothAbs ε (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) -
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / 2,
       p.2 + (Real.smoothAbs ε (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) -
        Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) / 2) := by
  rw [smoothAbsCorner_apply_norm, ← norm_planeCoordinates_symm_sq,
    Real.sqrt_sq (norm_nonneg _)]

theorem smoothAbsCorner_sub {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    (smoothAbsCorner hε p).1 - (smoothAbsCorner hε p).2 = p.1 - p.2 := by
  rw [smoothAbsCorner_apply_norm]
  dsimp
  ring

private theorem smoothAbsCorner_sum_mem {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    (smoothAbsCorner hε p).1 + (smoothAbsCorner hε p).2 ∈ Icc (p.1 + p.2) (p.1 + p.2 + 2 * ε) := by
  have h := Real.smoothAbs.sub_abs_mem_Icc hε ‖planeCoordinates.symm p‖
  rw [abs_of_nonneg (norm_nonneg _)] at h
  rw [smoothAbsCorner_apply_norm]
  constructor <;> dsimp <;> linarith [h.1, h.2]

private theorem strictMono_smoothAbsCorner_sum {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    StrictMono (fun s : ℝ =>
      (smoothAbsCorner hε ((d + s) / 2, (s - d) / 2)).1 +
      (smoothAbsCorner hε ((d + s) / 2, (s - d) / 2)).2) := by
  let q : ℝ → ℝ × ℝ := fun s => ((d + s) / 2, (s - d) / 2)
  let F := fun s : ℝ => (smoothAbsCorner hε (q s)).1 + (smoothAbsCorner hε (q s)).2
  have hq : Continuous q := by dsimp [q]; fun_prop
  have hF : Continuous F := ((smoothAbsCorner hε).continuous.comp hq).fst.add
    ((smoothAbsCorner hε).continuous.comp hq).snd
  have hFi : Function.Injective F := by
    intro s t heq
    have hsub : (smoothAbsCorner hε (q s)).1 - (smoothAbsCorner hε (q s)).2 =
        (smoothAbsCorner hε (q t)).1 - (smoothAbsCorner hε (q t)).2 := by
      rw [smoothAbsCorner_sub, smoothAbsCorner_sub]
      dsimp [q]
      ring
    have heq' : smoothAbsCorner hε (q s) = smoothAbsCorner hε (q t) := by
      apply Prod.ext <;> dsimp [F] at heq <;> linarith
    have he := congrArg Prod.fst ((smoothAbsCorner hε).injective heq')
    dsimp [q] at he
    linarith
  rcases hF.strictMono_of_inj hFi with hm | hm
  · exact hm
  · have hh := hm (show (0 : ℝ) < 2 * ε + 1 by linarith)
    have hzero := (smoothAbsCorner_sum_mem hε (q 0)).2
    have hbig := (smoothAbsCorner_sum_mem hε (q (2 * ε + 1))).1
    dsimp [F, q] at hh hzero hbig
    linarith

theorem smoothAbsCorner_eq_smoothAbsQuadrant {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) (hp : p.val.1 = 0 ∨ p.val.2 = 0) :
    smoothAbsCorner hε p.val = (smoothAbsQuadrant hε p).val := by
  have hn : ‖planeCoordinates.symm p.val‖ = p.val.1 + p.val.2 := by
    have hs := norm_planeCoordinates_symm_sq p.val
    rcases hp with hp | hp <;> rw [hp] at hs ⊢ <;>
      nlinarith [norm_nonneg (planeCoordinates.symm p.val), p.property.1, p.property.2]
  rw [smoothAbsCorner_apply_norm, hn, smoothAbsQuadrant_apply]
  ext <;> dsimp <;> ring

private theorem smoothAbsCorner_boundary_sum {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    (smoothAbsCorner hε ((d + |d|) / 2, (|d| - d) / 2)).1 +
    (smoothAbsCorner hε ((d + |d|) / 2, (|d| - d) / 2)).2 = Real.smoothAbs ε d := by
  have hq : 0 ≤ (d + |d|) / 2 ∧ 0 ≤ (|d| - d) / 2 := by
    constructor <;> linarith [neg_abs_le d, le_abs_self d]
  let p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := ⟨((d + |d|) / 2, (|d| - d) / 2), hq⟩
  have hp : p.val.1 = 0 ∨ p.val.2 = 0 := by
    rcases le_total 0 d with hd | hd
    · right; simp [p, abs_of_nonneg hd]
    · left; simp [p, abs_of_nonpos hd]
  change (smoothAbsCorner hε p.val).1 + (smoothAbsCorner hε p.val).2 = _
  rw [smoothAbsCorner_eq_smoothAbsQuadrant hε p hp, smoothAbsQuadrant_sum]
  have hs : p.val.1 + p.val.2 = |d| := by dsimp [p]; ring
  rw [hs, Real.smoothAbs.abs hε.ne']

theorem smoothAbsCorner_mem_quadrant_iff {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    Real.smoothAbs ε ((smoothAbsCorner hε p).1 - (smoothAbsCorner hε p).2) ≤
      (smoothAbsCorner hε p).1 + (smoothAbsCorner hε p).2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  have hm := (strictMono_smoothAbsCorner_sum hε (p.1 - p.2)).le_iff_le
    (a := |p.1 - p.2|) (b := p.1 + p.2)
  rw [smoothAbsCorner_boundary_sum] at hm
  have hp : ((p.1 - p.2 + (p.1 + p.2)) / 2, (p.1 + p.2 - (p.1 - p.2)) / 2) = p := by
    ext <;> dsimp <;> ring
  rw [hp] at hm
  rw [smoothAbsCorner_sub, hm, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem smoothAbsCorner_mem_complementary_quadrant_iff {ε : ℝ} (hε : 0 < ε) (p : ℝ × ℝ) :
    (smoothAbsCorner hε p).1 + (smoothAbsCorner hε p).2 ≤
      Real.smoothAbs ε ((smoothAbsCorner hε p).1 - (smoothAbsCorner hε p).2) ↔ p.1 ≤ 0 ∨ p.2 ≤ 0 := by
  have hm := (strictMono_smoothAbsCorner_sum hε (p.1 - p.2)).le_iff_le
    (a := p.1 + p.2) (b := |p.1 - p.2|)
  rw [smoothAbsCorner_boundary_sum] at hm
  have hp : ((p.1 - p.2 + (p.1 + p.2)) / 2, (p.1 + p.2 - (p.1 - p.2)) / 2) = p := by
    ext <;> dsimp <;> ring
  rw [hp] at hm
  rw [smoothAbsCorner_sub, hm, le_abs]
  constructor
  · rintro (h | h)
    · right; linarith
    · left; linarith
  · rintro (h | h)
    · right; linarith
    · left; linarith


theorem smoothAbsCorner_apply_eq_self {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2) : smoothAbsCorner hε p = p := by
  have hn : ε ≤ ‖planeCoordinates.symm p‖ := by
    have hs := norm_planeCoordinates_symm_sq p
    nlinarith [norm_nonneg (planeCoordinates.symm p)]
  change planeCoordinates (smoothAbsNormShift hε diagonal norm_diagonal_lt
    (planeCoordinates.symm p)) = p
  rw [smoothAbsNormShift_apply_eq_self hε diagonal norm_diagonal_lt hn,
    planeCoordinates.apply_symm_apply]

theorem smoothAbsCorner_eqOn_compl {ε : ℝ} (hε : 0 < ε) :
    EqOn (smoothAbsCorner hε) id (Metric.closedBall (0 : ℝ × ℝ) ε)ᶜ ∧
      EqOn (smoothAbsCorner hε).symm id (Metric.closedBall (0 : ℝ × ℝ) ε)ᶜ := by
  have hfix : EqOn (smoothAbsCorner hε) id (Metric.closedBall (0 : ℝ × ℝ) ε)ᶜ := by
    intro p hp
    apply smoothAbsCorner_apply_eq_self hε
    by_contra hn
    apply hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    have hs : p.1 ^ 2 + p.2 ^ 2 < ε ^ 2 := lt_of_not_ge hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le, abs_le]
    constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  refine ⟨hfix, ?_⟩
  intro p hp
  exact (congrArg (smoothAbsCorner hε).symm (hfix hp)).symm.trans
    ((smoothAbsCorner hε).symm_apply_apply p)

theorem smoothAbsCorner_image_quadrant {ε : ℝ} (hε : 0 < ε) :
    smoothAbsCorner hε '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} =
      {p | Real.smoothAbs ε (p.1 - p.2) ≤ p.1 + p.2} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (smoothAbsCorner_mem_quadrant_iff hε q).mpr hq
  · intro hp
    refine ⟨(smoothAbsCorner hε).symm p, ?_, (smoothAbsCorner hε).apply_symm_apply p⟩
    apply (smoothAbsCorner_mem_quadrant_iff hε _).mp
    simpa only [(smoothAbsCorner hε).apply_symm_apply, mem_ofPred_eq] using hp

theorem smoothAbsCorner_image_complementary_quadrant {ε : ℝ} (hε : 0 < ε) :
    smoothAbsCorner hε '' {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} =
      {p | p.1 + p.2 ≤ Real.smoothAbs ε (p.1 - p.2)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (smoothAbsCorner_mem_complementary_quadrant_iff hε q).mpr hq
  · intro hp
    refine ⟨(smoothAbsCorner hε).symm p, ?_, (smoothAbsCorner hε).apply_symm_apply p⟩
    apply (smoothAbsCorner_mem_complementary_quadrant_iff hε _).mp
    simpa only [(smoothAbsCorner hε).apply_symm_apply, mem_ofPred_eq] using hp

theorem smoothAbsCorner_image_boundary {ε : ℝ} (hε : 0 < ε) :
    smoothAbsCorner hε '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = 0)} =
      {p | Real.smoothAbs ε (p.1 - p.2) = p.1 + p.2} := by
  have hraw : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (p.1 = 0 ∨ p.2 = 0)} =
      {p | 0 ≤ p.1 ∧ 0 ≤ p.2} ∩ {p | p.1 ≤ 0 ∨ p.2 ≤ 0} := by
    ext p
    constructor
    · rintro ⟨hu, hv, hp | hp⟩
      · exact ⟨⟨hu, hv⟩, Or.inl hp.le⟩
      · exact ⟨⟨hu, hv⟩, Or.inr hp.le⟩
    · rintro ⟨⟨hu, hv⟩, hp | hp⟩
      · exact ⟨hu, hv, Or.inl (le_antisymm hp hu)⟩
      · exact ⟨hu, hv, Or.inr (le_antisymm hp hv)⟩
  rw [hraw, Set.image_inter (smoothAbsCorner hε).injective,
    smoothAbsCorner_image_quadrant, smoothAbsCorner_image_complementary_quadrant]
  ext p
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩

theorem isLocalDiffeomorphAt_smoothAbsCorner {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (smoothAbsCorner hε) p := by
  have hp' : planeCoordinates.symm p ≠ 0 := by
    intro h
    apply hp
    simpa only [map_zero, planeCoordinates.apply_symm_apply] using congrArg planeCoordinates h
  exact ((planeCoordinates.symm.toDiffeomorph.isLocalDiffeomorph p).comp _ _
    (isLocalDiffeomorphAt_smoothAbsNormShift hε diagonal norm_diagonal_lt hp')).comp _ _
    (planeCoordinates.toDiffeomorph.isLocalDiffeomorph _)

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/ComplementarySectorRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/ChartExtension.lean ======
section


open Set

namespace OpenPartialHomeomorph

theorem exists_homeomorph_extension {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (e : OpenPartialHomeomorph X Y) (F : Y ≃ₜ Y)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target) (hfix : EqOn F id Kᶜ) :
    ∃ H : X ≃ₜ X,
      (∀ x ∈ e.source, H x = e.symm (F (e x))) ∧
      (∀ x ∈ e.source, H.symm x = e.symm (F.symm (e x))) ∧
      IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source ∧
      EqOn H id (e.symm '' K)ᶜ ∧ EqOn H.symm id (e.symm '' K)ᶜ ∧
      ∀ A : Set X, H '' A = (A \ e.source) ∪
        e.symm '' (F '' (e '' (A ∩ e.source))) := by
  have hfixi : EqOn F.symm id Kᶜ := by
    intro p hp
    apply F.injective
    exact (F.apply_symm_apply p).trans (hfix hp).symm
  have hmap : MapsTo F e.target e.target := by
    intro p hp
    by_contra hn
    have hFK : F p ∉ K := fun h => hn (hKt h)
    have heq : F p = p := F.injective (hfix hFK)
    exact hn (heq.symm ▸ hp)
  have hmapi : MapsTo F.symm e.target e.target := by
    intro p hp
    by_contra hn
    have hFK : F.symm p ∉ K := fun h => hn (hKt h)
    have heq : F.symm p = p := F.symm.injective (hfixi hFK)
    exact hn (heq.symm ▸ hp)
  have himage : F '' e.target = e.target := by
    apply Subset.antisymm hmap.image_subset
    exact fun p hp => ⟨F.symm p, hmapi hp, F.apply_symm_apply p⟩
  have heU : e '' ((univ : Set X) ∩ e.source) = e.target := by
    rw [univ_inter, e.image_source_eq_target]
  obtain ⟨H₀, hH₀, hH₀fix⟩ := e.exists_homeomorph_eqOn_of_isClosed isClosed_univ
    F.continuous.continuousOn F.injective.injOn (heU.symm ▸ hmap) hK hKt
    (fun p hp => hfix hp.2)
  have hwhole : ((univ : Set X) \ e.source) ∪
      e.symm '' (F '' (e '' (univ ∩ e.source))) = univ := by
    rw [heU, himage, e.symm_image_target_eq_source]
    simp
  let H := (Homeomorph.Set.univ X).symm.trans
    (H₀.trans ((Homeomorph.setCongr hwhole).trans (Homeomorph.Set.univ X)))
  have hH (x : X) (hx : x ∈ e.source) : H x = e.symm (F (e x)) := hH₀ ⟨x, mem_univ x⟩ hx
  have hHfix : EqOn H id (e.symm '' K)ᶜ := fun x hx => hH₀fix ⟨x, mem_univ x⟩ hx
  have hKs : e.symm '' K ⊆ e.source := by
    rintro x ⟨p, hp, rfl⟩
    exact e.map_target (hKt hp)
  refine ⟨H, hH, ?_, hK.image_of_continuousOn (e.continuousOn_symm.mono hKt),
    hKs, hHfix, ?_, ?_⟩
  · intro x hx
    apply H.injective
    rw [H.apply_symm_apply, hH _ (e.map_target (hmapi (e.map_source hx))),
      e.right_inv (hmapi (e.map_source hx)), F.apply_symm_apply, e.left_inv hx]
  · intro x hx
    apply H.injective
    exact (H.apply_symm_apply x).trans (hHfix hx).symm
  · intro A
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxs : x ∈ e.source
      · exact Or.inr ⟨F (e x), ⟨e x, ⟨x, ⟨hx, hxs⟩, rfl⟩, rfl⟩, (hH x hxs).symm⟩
      · have hxe : x ∉ e.symm '' K := fun h => hxs (hKs h)
        rw [hHfix hxe]
        exact Or.inl ⟨hx, hxs⟩
    · rintro (hy | ⟨p, ⟨q, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩)
      · exact ⟨y, hy.1, hHfix (fun h => hy.2 (hKs h))⟩
      · exact ⟨x, hx.1, hH x hx.2⟩

theorem eqOn_comp_of_chart_extensions
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (c : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph X Z)
    (F : Z → Z) {K : Set Z} (hK : K ⊆ (c.symm.trans e).target)
    (R₀ : X → X) (R₁ : Y → Y)
    (hR₀ : ∀ x ∈ e.source, R₀ x = e.symm (F (e x)))
    (hR₁ : ∀ y ∈ (c.symm.trans e).source,
      R₁ y = (c.symm.trans e).symm (F ((c.symm.trans e) y)))
    (hfix₀ : EqOn R₀ id (e.symm '' K)ᶜ)
    (hfix₁ : EqOn R₁ id ((c.symm.trans e).symm '' K)ᶜ) :
    EqOn (R₁ ∘ c) (c ∘ R₀) c.source := by
  let f := c.symm.trans e
  intro x hx
  change R₁ (c x) = c (R₀ x)
  by_cases hxe : x ∈ e.source
  · have hcf : c x ∈ f.source := by
      refine ⟨c.map_source hx, ?_⟩
      change c.symm (c x) ∈ e.source
      rwa [c.left_inv hx]
    have hfx : f (c x) = e x := by
      change e (c.symm (c x)) = e x
      rw [c.left_inv hx]
    rw [hR₁ _ hcf, hfx, hR₀ _ hxe]
    rfl
  · have hxc : x ∉ e.symm '' K := by
      rintro ⟨p, hp, hpx⟩
      exact hxe (hpx ▸ e.map_target (hK hp).1)
    have hcxf : c x ∉ f.symm '' K := by
      rintro ⟨p, hp, hpc⟩
      have hec : e.symm p ∈ c.source := (hK hp).2
      have he : e.symm p = x := c.injOn hec hx hpc
      exact hxc ⟨p, hp, he⟩
    rw [hfix₀ hxc, hfix₁ hcxf]
    rfl

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/ChartExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/AmbientCornerRounding.lean ======
section


open Set Metric
open scoped ContDiff Manifold Topology

namespace OpenPartialHomeomorph

private theorem prod_smoothAbsCorner_image {P : Type*} [TopologicalSpace P]
    {ε : ℝ} (hε : 0 < ε) {U : Set (P × (ℝ × ℝ))}
    (hstrip : (univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ U) :
    ((Homeomorph.refl P).prodCongr (Homeomorph.smoothAbsCorner hε)) '' U = U := by
  let F := (Homeomorph.refl P).prodCongr (Homeomorph.smoothAbsCorner hε)
  have hfix : EqOn F id Uᶜ := by
    intro p hp
    have hp' : p.2 ∉ closedBall (0 : ℝ × ℝ) ε := fun h => hp (hstrip ⟨mem_univ _, h⟩)
    exact Prod.ext rfl ((Homeomorph.smoothAbsCorner_eqOn_compl hε).1 hp')
  have hc := hfix.image_eq_self
  rw [F.image_compl] at hc
  exact compl_injective hc

theorem exists_homeomorph_smoothAbs_corner {X P : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace P] [CompactSpace P]
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε)
    (hstrip : (univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ e.target) :
    ∃ H : X ≃ₜ X,
      (∀ x ∈ e.source, H x = e.symm ((e x).1, Homeomorph.smoothAbsCorner hε (e x).2)) ∧
      (∀ x ∈ e.source, H.symm x = e.symm ((e x).1, (Homeomorph.smoothAbsCorner hε).symm (e x).2)) ∧
      IsCompact (e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε)) ∧
      e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε) ⊆ e.source ∧
      EqOn H id (e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε))ᶜ ∧
      EqOn H.symm id (e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε))ᶜ ∧
      (∀ A : Set X, (∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
        H '' A = e.smoothAbsQuadrantSet A ε) ∧
      (∀ A : Set X, (∀ p ∈ e.target, e.symm p ∈ A ↔ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0) →
        H '' A = (A \ e.source) ∪ e.symm ''
          (e.target ∩ {p | p.2.1 + p.2.2 ≤ Real.smoothAbs ε (p.2.1 - p.2.2)})) := by
  let F := (Homeomorph.refl P).prodCongr (Homeomorph.smoothAbsCorner hε)
  let K := (univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε
  have hK : IsCompact K := isCompact_univ.prod (isCompact_closedBall 0 ε)
  have hfix : EqOn F id Kᶜ := by
    intro p hp
    have hp' : p.2 ∉ closedBall (0 : ℝ × ℝ) ε := fun h => hp ⟨mem_univ _, h⟩
    exact Prod.ext rfl ((Homeomorph.smoothAbsCorner_eqOn_compl hε).1 hp')
  have hFtarget : F '' e.target = e.target :=
    prod_smoothAbsCorner_image hε hstrip
  obtain ⟨H, hH, hHi, hC, hCs, hHfix, hHifix, hImage⟩ :=
    e.exists_homeomorph_extension F hK hstrip hfix
  have hsector (A : Set X) (S T : Set (ℝ × ℝ))
      (hraw : ∀ p ∈ e.target, e.symm p ∈ A ↔ p.2 ∈ S)
      (hST : ∀ p, Homeomorph.smoothAbsCorner hε p ∈ T ↔ p ∈ S) :
      F '' (e '' (A ∩ e.source)) = e.target ∩ {p | p.2 ∈ T} := by
    have hsource : e '' (A ∩ e.source) = e.target ∩ {p | p.2 ∈ S} := by
      ext p
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨e.map_source hx.2, (hraw _ (e.map_source hx.2)).mp ?_⟩
        rw [e.left_inv hx.2]
        exact hx.1
      · intro hp
        exact ⟨e.symm p, ⟨(hraw p hp.1).mpr hp.2, e.map_target hp.1⟩, e.right_inv hp.1⟩
    have hshape : F '' {p : P × (ℝ × ℝ) | p.2 ∈ S} = {p | p.2 ∈ T} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (hST q.2).mpr hq
      · intro hp
        refine ⟨F.symm p, ?_, F.apply_symm_apply p⟩
        apply (hST _).mp
        change Homeomorph.smoothAbsCorner hε ((Homeomorph.smoothAbsCorner hε).symm p.2) ∈ T
        rw [(Homeomorph.smoothAbsCorner hε).apply_symm_apply]
        exact hp
    rw [hsource, image_inter F.injective, hFtarget, hshape]
  refine ⟨H, hH, hHi, hC, hCs, hHfix, hHifix, ?_, ?_⟩
  · intro A hraw
    rw [hImage, hsector A {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
      {p | Real.smoothAbs ε (p.1 - p.2) ≤ p.1 + p.2} hraw
      (Homeomorph.smoothAbsCorner_mem_quadrant_iff hε)]
    rfl
  · intro A hraw
    rw [hImage, hsector A {p | p.1 ≤ 0 ∨ p.2 ≤ 0}
      {p | p.1 + p.2 ≤ Real.smoothAbs ε (p.1 - p.2)} hraw
      (Homeomorph.smoothAbsCorner_mem_complementary_quadrant_iff hε)]
    rfl

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology.Manifold

theorem isLocalDiffeomorphAt_prod_smoothAbsCorner
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E G}
    {P : Type*} [TopologicalSpace P] [ChartedSpace G P]
    {ε : ℝ} (hε : 0 < ε) {p : P × (ℝ × ℝ)} (hp : p.2 ≠ 0) :
    IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℝ × ℝ)) (J.prod 𝓘(ℝ, ℝ × ℝ)) ∞
      (fun z : P × (ℝ × ℝ) => (z.1, Homeomorph.smoothAbsCorner hε z.2)) p := by
  obtain ⟨φ, hφ, heq⟩ := Homeomorph.isLocalDiffeomorphAt_smoothAbsCorner hε hp
  let ψ := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (Diffeomorph.refl J P ∞).toPartialDiffeomorph φ
  exact ⟨ψ, ⟨mem_univ _, hφ⟩, fun z hz => Prod.ext rfl (heq hz.2)⟩

end DifferentialGeometry.Topology.Manifold

namespace PartialDiffeomorph

theorem exists_homeomorph_smoothAbs_corner
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E G} {J : ModelWithCorners ℝ F H}
    {M P : Type*} [TopologicalSpace M] [ChartedSpace G M] [T2Space M]
    [TopologicalSpace P] [ChartedSpace H P] [CompactSpace P]
    (e : PartialDiffeomorph I (J.prod 𝓘(ℝ, ℝ × ℝ)) M (P × (ℝ × ℝ)) ∞)
    {ε : ℝ} (hε : 0 < ε)
    (hstrip : (univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε ⊆ e.target) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ e.source, H x = e.symm ((e x).1, Homeomorph.smoothAbsCorner hε (e x).2)) ∧
      (∀ x ∈ e.source, H.symm x = e.symm ((e x).1, (Homeomorph.smoothAbsCorner hε).symm (e x).2)) ∧
      IsCompact (e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε)) ∧
      e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε) ⊆ e.source ∧
      EqOn H id (e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε))ᶜ ∧
      EqOn H.symm id (e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε))ᶜ ∧
      (∀ A : Set M, (∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) →
        H '' A = e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε) ∧
      (∀ A : Set M, (∀ p ∈ e.target, e.symm p ∈ A ↔ p.2.1 ≤ 0 ∨ p.2.2 ≤ 0) →
        H '' A = (A \ e.source) ∪ e.symm ''
          (e.target ∩ {p | p.2.1 + p.2.2 ≤ Real.smoothAbs ε (p.2.1 - p.2.2)})) ∧
      ∀ x : M, x ∉ e.symm '' ((univ : Set P) ×ˢ {(0 : ℝ × ℝ)}) →
        IsLocalDiffeomorphAt I I ∞ H x ∧ IsLocalDiffeomorphAt I I ∞ H.symm (H x) := by
  obtain ⟨H, hH, hHi, hC, hCs, hfix, hfixi, hquad, hreflex⟩ :=
    e.toOpenPartialHomeomorph.exists_homeomorph_smoothAbs_corner hε hstrip
  refine ⟨H, hH, hHi, hC, hCs, hfix, hfixi, hquad, hreflex, ?_⟩
  intro x hx
  have hloc : IsLocalDiffeomorphAt I I ∞ H x := by
    by_cases hxs : x ∈ e.source
    · have hp : (e x).2 ≠ 0 := by
        intro hh
        exact hx ⟨e x, ⟨mem_univ _, hh⟩, e.toPartialEquiv.left_inv hxs⟩
      have ht : ((e x).1, Homeomorph.smoothAbsCorner hε (e x).2) ∈ e.target := by
        rw [← OpenPartialHomeomorph.prod_smoothAbsCorner_image hε hstrip]
        exact ⟨e x, e.map_source hxs, rfl⟩
      have hl := ((e.isLocalDiffeomorphAt _ _ ∞ hxs).comp _ _
        (DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_prod_smoothAbsCorner hε hp)).comp
        _ _ (e.symm.isLocalDiffeomorphAt _ _ ∞ ht)
      apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq (hg := hl)
      filter_upwards [e.open_source.mem_nhds hxs] with y hy
      exact hH y hy
    · have hxC : x ∉ e.symm '' ((univ : Set P) ×ˢ closedBall (0 : ℝ × ℝ) ε) :=
        fun h => hxs (hCs h)
      apply DifferentialGeometry.IsLocalDiffeomorphAt.of_eventuallyEq
        (hg := (Diffeomorph.refl I M ∞).isLocalDiffeomorph x)
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
      exact hfix hy
  exact ⟨hloc, H.isLocalDiffeomorphAt_symm hloc⟩

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/AmbientCornerRounding.lean ======
