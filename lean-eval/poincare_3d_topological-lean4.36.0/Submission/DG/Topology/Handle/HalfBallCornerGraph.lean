-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Handle/HalfBallInversion.lean, DifferentialGeometry/Topology/Handle/HalfBallShear.lean, DifferentialGeometry/Topology/Handle/HalfBallCornerGraph.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Submission.DG.Analysis.Calculus.SmoothMax
import Submission.DG.Analysis.Calculus.Inverse.LocalInverse
import Submission.DG.Topology.Diffeomorph.Fiberwise
import Submission.DG.Topology.Diffeomorph.LocalizedGraph
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Submission.DG.Analysis.Calculus.Inverse.MonotoneGraph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Handle/HalfBallInversion.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace PartialDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def halfBallInversionMap (r : ℝ) (p : E × ℝ) : E × ℝ :=
  ((2 * r ^ 2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2)) • p.1,
    (2 * r ^ 2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2)) * (p.2 + r) - r)

omit [InnerProductSpace ℝ E] in
private theorem halfBallInversion_denominator {r : ℝ} {p : E × ℝ}
    (hp : p ≠ (0, -r)) : 0 < ‖p.1‖ ^ 2 + (p.2 + r) ^ 2 := by
  have hnonneg := sq_nonneg ‖p.1‖
  have hnonneg' := sq_nonneg (p.2 + r)
  by_contra hh
  have hsum : ‖p.1‖ ^ 2 + (p.2 + r) ^ 2 = 0 := by linarith
  have hx : ‖p.1‖ = 0 := by nlinarith
  have ht : p.2 = -r := by nlinarith
  exact hp (Prod.ext (norm_eq_zero.mp hx) ht)

private theorem halfBallInversion_denominator_apply (r : ℝ) {p : E × ℝ}
    (hp : p ≠ (0, -r)) :
    ‖(halfBallInversionMap r p).1‖ ^ 2 + ((halfBallInversionMap r p).2 + r) ^ 2 =
      4 * r ^ 4 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2) := by
  have hd := (halfBallInversion_denominator hp).ne'
  simp only [halfBallInversionMap, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

private theorem halfBallInversionMap_mem {r : ℝ} (hr : r ≠ 0) {p : E × ℝ}
    (hp : p ≠ (0, -r)) : halfBallInversionMap r p ≠ (0, -r) := by
  have heq := halfBallInversion_denominator_apply r hp
  intro hh
  rw [hh] at heq
  have hpos : 0 < 4 * r ^ 4 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2) :=
    div_pos (mul_pos (by norm_num) (by
      simpa only [← pow_mul] using (pow_pos (sq_pos_of_ne_zero hr) 2)))
      (halfBallInversion_denominator hp)
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), neg_add_cancel, add_zero] at heq
  linarith

private theorem halfBallInversionMap_involutive {r : ℝ} (hr : r ≠ 0) {p : E × ℝ}
    (hp : p ≠ (0, -r)) : halfBallInversionMap r (halfBallInversionMap r p) = p := by
  have hd := (halfBallInversion_denominator hp).ne'
  have heq := halfBallInversion_denominator_apply r hp
  apply Prod.ext
  · change (2 * r ^ 2 / _) • ((2 * r ^ 2 / _) • p.1) = p.1
    rw [heq, smul_smul]
    have hc : (2 * r ^ 2 / (4 * r ^ 4 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2))) *
        (2 * r ^ 2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2)) = 1 := by
      field_simp
      ring
    rw [hc, one_smul]
  · change (2 * r ^ 2 / _) * ((2 * r ^ 2 / _) * (p.2 + r) - r + r) - r = p.2
    rw [heq]
    field_simp
    ring

private theorem contDiffOn_halfBallInversionMap (r : ℝ) :
    ContDiffOn ℝ ∞ (halfBallInversionMap (E := E) r) {(0, -r)}ᶜ := by
  have hd : ContDiff ℝ ∞ (fun p : E × ℝ => ‖p.1‖ ^ 2 + (p.2 + r) ^ 2) :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).add ((contDiff_snd.add contDiff_const).pow 2)
  have hq : ContDiffOn ℝ ∞ (fun p : E × ℝ => 2 * r ^ 2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2))
      {(0, -r)}ᶜ := contDiffOn_const.div hd.contDiffOn
        (fun _ hp => (halfBallInversion_denominator hp).ne')
  exact (hq.smul contDiffOn_fst).prodMk
    ((hq.mul (contDiffOn_snd.add contDiffOn_const)).sub contDiffOn_const)

noncomputable def halfBallInversion (r : ℝ) (hr : r ≠ 0) :
    PartialDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (E × ℝ) (E × ℝ) ∞ where
  toFun := halfBallInversionMap r
  invFun := halfBallInversionMap r
  source := {(0, -r)}ᶜ
  target := {(0, -r)}ᶜ
  map_source' _ hp := halfBallInversionMap_mem hr hp
  map_target' _ hp := halfBallInversionMap_mem hr hp
  left_inv' _ hp := halfBallInversionMap_involutive hr hp
  right_inv' _ hp := halfBallInversionMap_involutive hr hp
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun := (contDiffOn_halfBallInversionMap r).contMDiffOn
  contMDiffOn_invFun := (contDiffOn_halfBallInversionMap r).contMDiffOn

theorem halfBallInversion_apply (r : ℝ) (hr : r ≠ 0) (p : E × ℝ) :
    halfBallInversion r hr p =
      ((2 * r ^ 2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2)) • p.1,
        (2 * r ^ 2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2)) * (p.2 + r) - r) := rfl

@[simp] theorem halfBallInversion_symm (r : ℝ) (hr : r ≠ 0) :
    (halfBallInversion (E := E) r hr).symm = halfBallInversion r hr := rfl

@[simp] theorem halfBallInversion_source (r : ℝ) (hr : r ≠ 0) :
    (halfBallInversion (E := E) r hr).source = {(0, -r)}ᶜ := rfl

@[simp] theorem halfBallInversion_target (r : ℝ) (hr : r ≠ 0) :
    (halfBallInversion (E := E) r hr).target = {(0, -r)}ᶜ := rfl

theorem halfBallInversion_snd (r : ℝ) (hr : r ≠ 0) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr).source) :
    (halfBallInversion r hr p).2 =
      r * (r ^ 2 - (‖p.1‖ ^ 2 + p.2 ^ 2)) / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2) := by
  have hd := (halfBallInversion_denominator hp).ne'
  rw [halfBallInversion_apply]
  dsimp only
  field_simp
  ring

theorem norm_sq_halfBallInversion (r : ℝ) (hr : r ≠ 0) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr).source) :
    ‖(halfBallInversion r hr p).1‖ ^ 2 + (halfBallInversion r hr p).2 ^ 2 - r ^ 2 =
      -4 * r ^ 3 * p.2 / (‖p.1‖ ^ 2 + (p.2 + r) ^ 2) := by
  have hd := (halfBallInversion_denominator hp).ne'
  simp only [halfBallInversion_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp
  ring

theorem halfBallInversion_snd_nonneg_iff {r : ℝ} (hr : 0 < r) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr.ne').source) :
    0 ≤ (halfBallInversion r hr.ne' p).2 ↔ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 := by
  rw [halfBallInversion_snd r hr.ne' hp, le_div_iff₀ (halfBallInversion_denominator hp)]
  simp only [zero_mul, mul_nonneg_iff_of_pos_left hr, sub_nonneg]

theorem norm_sq_halfBallInversion_le_iff {r : ℝ} (hr : 0 < r) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr.ne').source) :
    ‖(halfBallInversion r hr.ne' p).1‖ ^ 2 + (halfBallInversion r hr.ne' p).2 ^ 2 ≤ r ^ 2 ↔
      0 ≤ p.2 := by
  rw [← sub_nonpos, norm_sq_halfBallInversion r hr.ne' hp,
    div_le_iff₀ (halfBallInversion_denominator hp), zero_mul]
  have hc : 0 < 4 * r ^ 3 := by positivity
  constructor <;> intro hh <;> nlinarith

theorem halfBallInversion_snd_nonpos_iff {r : ℝ} (hr : 0 < r) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr.ne').source) :
    (halfBallInversion r hr.ne' p).2 ≤ 0 ↔ r ^ 2 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  rw [halfBallInversion_snd r hr.ne' hp, div_le_iff₀ (halfBallInversion_denominator hp)]
  simp only [zero_mul]
  constructor <;> intro hh <;> nlinarith

theorem norm_sq_halfBallInversion_ge_iff {r : ℝ} (hr : 0 < r) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr.ne').source) :
    r ^ 2 ≤ ‖(halfBallInversion r hr.ne' p).1‖ ^ 2 + (halfBallInversion r hr.ne' p).2 ^ 2 ↔
      p.2 ≤ 0 := by
  rw [← sub_nonneg, norm_sq_halfBallInversion r hr.ne' hp,
    le_div_iff₀ (halfBallInversion_denominator hp), zero_mul]
  have hc : 0 < 4 * r ^ 3 := by positivity
  constructor <;> intro hh <;> nlinarith

theorem mem_halfBallInversion_source_of_snd_nonneg {r : ℝ} (hr : 0 < r)
    {p : E × ℝ} (hp : 0 ≤ p.2) : p ∈ (halfBallInversion r hr.ne').source := by
  intro heq
  change p = (0, -r) at heq
  rw [heq] at hp
  exact (not_le_of_gt hr) (by simpa using hp)

theorem halfBall_subset_halfBallInversion_source {r : ℝ} (hr : 0 < r) :
    {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} ⊆
      (halfBallInversion r hr.ne').source := by
  exact fun _ hp => mem_halfBallInversion_source_of_snd_nonneg hr hp.2

theorem halfBallInversion_isImage_halfBall {r : ℝ} (hr : 0 < r) :
    (halfBallInversion (E := E) r hr.ne').toOpenPartialHomeomorph.IsImage
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2}
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} := by
  intro p hp
  exact ((norm_sq_halfBallInversion_le_iff hr hp).and
    (halfBallInversion_snd_nonneg_iff hr hp)).trans and_comm

theorem halfBallInversion_image_halfBall {r : ℝ} (hr : 0 < r) :
    halfBallInversion (E := E) r hr.ne' ''
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} =
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} := by
  have h := (halfBallInversion_isImage_halfBall (E := E) hr).image_eq
  change halfBallInversion r hr.ne' '' ((halfBallInversion r hr.ne').source ∩
    {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2}) =
    (halfBallInversion r hr.ne').source ∩ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ r ^ 2 ∧ 0 ≤ p.2} at h
  rw [inter_eq_right.mpr (halfBall_subset_halfBallInversion_source hr)] at h
  exact h

theorem norm_sq_halfBallInversion_eq_iff {r : ℝ} (hr : 0 < r) {p : E × ℝ}
    (hp : p ∈ (halfBallInversion r hr.ne').source) :
    ‖(halfBallInversion r hr.ne' p).1‖ ^ 2 + (halfBallInversion r hr.ne' p).2 ^ 2 = r ^ 2 ↔
      p.2 = 0 := by
  rw [← sub_eq_zero, norm_sq_halfBallInversion r hr.ne' hp, div_eq_zero_iff,
    mul_eq_zero]
  have hc : -4 * r ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hr.ne')
  simp only [hc, false_or, (halfBallInversion_denominator hp).ne', or_false]

theorem halfBallInversion_isImage_disk {r : ℝ} (hr : 0 < r) :
    (halfBallInversion (E := E) r hr.ne').toOpenPartialHomeomorph.IsImage
      (closedBall 0 r ×ˢ {(0 : ℝ)})
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2} := by
  intro p hp
  change (‖(halfBallInversion r hr.ne' p).1‖ ^ 2 +
    (halfBallInversion r hr.ne' p).2 ^ 2 = r ^ 2 ∧
    0 ≤ (halfBallInversion r hr.ne' p).2) ↔ _
  rw [norm_sq_halfBallInversion_eq_iff hr hp, halfBallInversion_snd_nonneg_iff hr hp]
  simp only [mem_prod, mem_closedBall_zero_iff, mem_singleton_iff]
  constructor
  · rintro ⟨ht, hx⟩
    rw [ht] at hx
    exact ⟨by nlinarith [norm_nonneg p.1], ht⟩
  · rintro ⟨hx, ht⟩
    refine ⟨ht, ?_⟩
    rw [ht]
    nlinarith [norm_nonneg p.1]

theorem halfBallInversion_image_disk {r : ℝ} (hr : 0 < r) :
    halfBallInversion (E := E) r hr.ne' '' (closedBall 0 r ×ˢ {(0 : ℝ)}) =
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2} := by
  have h := (halfBallInversion_isImage_disk (E := E) hr).image_eq
  change halfBallInversion r hr.ne' '' ((halfBallInversion r hr.ne').source ∩
    closedBall (0 : E) r ×ˢ {(0 : ℝ)}) =
    (halfBallInversion r hr.ne').target ∩ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2} at h
  rw [inter_eq_right.mpr (show closedBall (0 : E) r ×ˢ {(0 : ℝ)} ⊆
    (halfBallInversion r hr.ne').source from fun p hp =>
      mem_halfBallInversion_source_of_snd_nonneg hr (le_of_eq hp.2.symm)),
    inter_eq_right.mpr (show {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2} ⊆
      (halfBallInversion r hr.ne').target from fun _ hp =>
        mem_halfBallInversion_source_of_snd_nonneg hr hp.2)] at h
  exact h

theorem halfBallInversion_image_hemisphere {r : ℝ} (hr : 0 < r) :
    halfBallInversion (E := E) r hr.ne' ''
      {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2} =
      closedBall 0 r ×ˢ {(0 : ℝ)} := by
  have h := (halfBallInversion_isImage_disk (E := E) hr).symm.image_eq
  change halfBallInversion r hr.ne' '' ((halfBallInversion r hr.ne').target ∩
    {p | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2}) =
    (halfBallInversion r hr.ne').source ∩ closedBall (0 : E) r ×ˢ {(0 : ℝ)} at h
  rw [inter_eq_right.mpr (show {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 = r ^ 2 ∧ 0 ≤ p.2} ⊆
    (halfBallInversion r hr.ne').target from fun _ hp =>
      mem_halfBallInversion_source_of_snd_nonneg hr hp.2),
    inter_eq_right.mpr (show closedBall (0 : E) r ×ˢ {(0 : ℝ)} ⊆
      (halfBallInversion r hr.ne').source from fun p hp =>
        mem_halfBallInversion_source_of_snd_nonneg hr (le_of_eq hp.2.symm))] at h
  exact h

theorem halfBallInversion_eq_self_of_norm_eq {r : ℝ} (hr : r ≠ 0) {x : E}
    (hx : ‖x‖ = r) : halfBallInversion r hr (x, 0) = (x, 0) := by
  rw [halfBallInversion_apply, hx]
  have hc : 2 * r ^ 2 / (r ^ 2 + r ^ 2) = 1 := by
    field_simp
    ring
  simp only [hc, one_smul, zero_add, one_mul, sub_self]

end PartialDiffeomorph
end
-- ====== end DifferentialGeometry/Topology/Handle/HalfBallInversion.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/HalfBallShear.lean ======
section


open Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Handle

noncomputable def halfBallShearRadiusSq (t : ℝ) : ℝ := (1 - t / 2) ^ 2 * (1 - t ^ 2)

theorem hasDerivAt_halfBallShearRadiusSq (t : ℝ) :
    HasDerivAt halfBallShearRadiusSq (-(1 - t / 2) * (1 + 2 * t - 2 * t ^ 2)) t := by
  have h := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)).pow 2).mul
    ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).pow 2))
  convert! h using 1
  norm_num [halfBallShearRadiusSq, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  ring

theorem deriv_halfBallShearRadiusSq_neg {t : ℝ} (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4)) :
    deriv halfBallShearRadiusSq t < 0 := by
  rw [(hasDerivAt_halfBallShearRadiusSq t).deriv]
  have hfirst : 0 < 1 - t / 2 := by linarith [ht.2]
  have hsecond : 0 < 1 + 2 * t - 2 * t ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hfirst) hsecond

theorem contDiff_halfBallShearRadiusSq : ContDiff ℝ ∞ halfBallShearRadiusSq := by
  unfold halfBallShearRadiusSq
  fun_prop

theorem strictAntiOn_halfBallShearRadiusSq :
    StrictAntiOn halfBallShearRadiusSq (Ioo (-(1 / 4 : ℝ)) (5 / 4)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) contDiff_halfBallShearRadiusSq.continuous.continuousOn
  intro t ht
  exact deriv_halfBallShearRadiusSq_neg (interior_subset ht)

private theorem exists_halfBallShearRadiusSq_inverse :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞,
      e.source = Ioo (-(1 / 4 : ℝ)) (5 / 4) ∧
      e.target = halfBallShearRadiusSq '' Ioo (-(1 / 4 : ℝ)) (5 / 4) ∧
      ∀ t, e t = halfBallShearRadiusSq t := by
  have hlocal : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ halfBallShearRadiusSq
      (Ioo (-(1 / 4 : ℝ)) (5 / 4)) := by
    intro t
    have hd := (deriv_halfBallShearRadiusSq_neg t.property).ne
    have hdf := ((hasDerivAt_halfBallShearRadiusSq t).hasFDerivAt_equiv
      (by rwa [← (hasDerivAt_halfBallShearRadiusSq t).deriv]))
    obtain ⟨e, ht, _, he, hei, heq⟩ :=
      DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv
        contDiff_halfBallShearRadiusSq.contDiffOn isOpen_univ (mem_univ t) hdf
    let e' : PartialDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
      { e with contMDiffOn_toFun := he.contMDiffOn, contMDiffOn_invFun := hei.contMDiffOn }
    exact ⟨e', ht, fun x _ => (heq x).symm⟩
  obtain ⟨e, hs, ht, he⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    hlocal isOpen_Ioo (by use 0; norm_num) strictAntiOn_halfBallShearRadiusSq.injOn
  exact ⟨e, hs, ht, congrFun he⟩

private theorem halfBallShearRadiusSq_image_Ioo :
    halfBallShearRadiusSq '' Ioo (-(1 / 4 : ℝ)) (5 / 4) =
      Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4))) := by
  apply contDiff_halfBallShearRadiusSq.continuous.continuousOn.image_Ioo_of_strictAntiOn
    (by norm_num)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_halfBallShearRadiusSq.continuous.continuousOn
  intro t ht
  rw [interior_Icc] at ht
  exact deriv_halfBallShearRadiusSq_neg ht

private noncomputable def halfBallShearRadiusDiffeomorph :=
  Classical.choose exists_halfBallShearRadiusSq_inverse

private theorem halfBallShearRadiusDiffeomorph_source :
    halfBallShearRadiusDiffeomorph.source = Ioo (-(1 / 4 : ℝ)) (5 / 4) :=
  (Classical.choose_spec exists_halfBallShearRadiusSq_inverse).1

private theorem halfBallShearRadiusDiffeomorph_target :
    halfBallShearRadiusDiffeomorph.target =
      Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4))) :=
  (Classical.choose_spec exists_halfBallShearRadiusSq_inverse).2.1.trans halfBallShearRadiusSq_image_Ioo

private theorem halfBallShearRadiusDiffeomorph_apply (t : ℝ) :
    halfBallShearRadiusDiffeomorph t = halfBallShearRadiusSq t :=
  (Classical.choose_spec exists_halfBallShearRadiusSq_inverse).2.2 t

noncomputable def halfBallShearHeight (s : ℝ) : ℝ := halfBallShearRadiusDiffeomorph.symm s

theorem halfBallShearHeight_mem_Ioo {s : ℝ}
    (hs : s ∈ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4)))) :
    halfBallShearHeight s ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) := by
  rw [← halfBallShearRadiusDiffeomorph_source]
  exact halfBallShearRadiusDiffeomorph.map_target (halfBallShearRadiusDiffeomorph_target ▸ hs)

theorem halfBallShearHeight_radiusSq {t : ℝ} (ht : t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4)) :
    halfBallShearHeight (halfBallShearRadiusSq t) = t := by
  rw [halfBallShearHeight, ← halfBallShearRadiusDiffeomorph_apply]
  exact halfBallShearRadiusDiffeomorph.left_inv (halfBallShearRadiusDiffeomorph_source ▸ ht)

theorem halfBallShearRadiusSq_height {s : ℝ}
    (hs : s ∈ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4)))) :
    halfBallShearRadiusSq (halfBallShearHeight s) = s := by
  rw [← halfBallShearRadiusDiffeomorph_apply]
  exact halfBallShearRadiusDiffeomorph.right_inv (halfBallShearRadiusDiffeomorph_target ▸ hs)

theorem contDiffOn_halfBallShearHeight : ContDiffOn ℝ ∞ halfBallShearHeight
    (Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4)))) := by
  rw [← halfBallShearRadiusDiffeomorph_target]
  exact contMDiffOn_iff_contDiffOn.mp halfBallShearRadiusDiffeomorph.contMDiffOn_invFun

theorem strictAntiOn_halfBallShearHeight : StrictAntiOn halfBallShearHeight
    (Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4)))) := by
  intro s hs t ht hst
  apply (strictAntiOn_halfBallShearRadiusSq.lt_iff_gt
    (halfBallShearHeight_mem_Ioo hs) (halfBallShearHeight_mem_Ioo ht)).mp
  rwa [halfBallShearRadiusSq_height hs, halfBallShearRadiusSq_height ht]

@[simp] theorem halfBallShearHeight_zero : halfBallShearHeight 0 = 1 := by
  have h := halfBallShearHeight_radiusSq (t := 1) (by norm_num)
  simpa only [halfBallShearRadiusSq, one_pow, sub_self, mul_zero] using h

@[simp] theorem halfBallShearHeight_one : halfBallShearHeight 1 = 0 := by
  have h := halfBallShearHeight_radiusSq (t := 0) (by norm_num)
  simpa only [halfBallShearRadiusSq, zero_pow (by decide : 2 ≠ 0), zero_div,
    sub_zero, one_pow, one_mul] using h

theorem Icc_subset_halfBallShearHeight_domain :
    Icc (0 : ℝ) 1 ⊆ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4))) := by
  intro s hs
  norm_num [halfBallShearRadiusSq] at *
  constructor <;> linarith [hs.1, hs.2]

theorem halfBallShearHeight_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    halfBallShearHeight s ∈ Icc (0 : ℝ) 1 := by
  have hzero := strictAntiOn_halfBallShearHeight.antitoneOn
    (Icc_subset_halfBallShearHeight_domain (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1))
    (Icc_subset_halfBallShearHeight_domain hs) hs.1
  have hone := strictAntiOn_halfBallShearHeight.antitoneOn
    (Icc_subset_halfBallShearHeight_domain hs)
    (Icc_subset_halfBallShearHeight_domain (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)) hs.2
  exact ⟨by simpa only [halfBallShearHeight_one] using hone,
    by simpa only [halfBallShearHeight_zero] using hzero⟩

end DifferentialGeometry.Topology.Handle

namespace PartialDiffeomorph

open DifferentialGeometry.Topology.Handle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def halfBallShear :
    PartialDiffeomorph 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E × ℝ) (E × ℝ) (E × ℝ) ∞ :=
  fiberwiseSmulOn (f := fun t : ℝ => 1 - t / 2) (U := Iio (2 : ℝ)) isOpen_Iio
    ((contDiff_const.sub (contDiff_id.div_const 2)).contDiffOn)
    (fun t ht => ne_of_gt (by change t < 2 at ht; linarith))

theorem halfBallShear_apply (p : E × ℝ) :
    halfBallShear p = ((1 - p.2 / 2) • p.1, p.2) := rfl

theorem halfBallShear_symm_apply (p : E × ℝ) :
    halfBallShear.symm p = ((1 - p.2 / 2)⁻¹ • p.1, p.2) := rfl

@[simp] theorem halfBallShear_source : (halfBallShear (E := E)).source = {p | p.2 < 2} := rfl

@[simp] theorem halfBallShear_target : (halfBallShear (E := E)).target = {p | p.2 < 2} := rfl

theorem halfBall_subset_halfBallShear_source :
    {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} ⊆ halfBallShear.source := by
  intro p hp
  change p.2 < 2
  nlinarith [hp.1, sq_nonneg ‖p.1‖]

private theorem halfBallShear_norm_sq (p : E × ℝ) :
    ‖(halfBallShear p).1‖ ^ 2 = (1 - p.2 / 2) ^ 2 * ‖p.1‖ ^ 2 := by
  simp only [halfBallShear_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private theorem halfBallShear_height_le {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : t ≤ halfBallShearHeight s ↔ s ≤ halfBallShearRadiusSq t := by
  have hti : t ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hh := strictAntiOn_halfBallShearRadiusSq.le_iff_ge
    (halfBallShearHeight_mem_Ioo (Icc_subset_halfBallShearHeight_domain hs)) hti
  rw [halfBallShearRadiusSq_height (Icc_subset_halfBallShearHeight_domain hs)] at hh
  exact hh.symm

theorem halfBallShear_image_halfBall :
    halfBallShear (E := E) '' {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} =
      {p | ‖p.1‖ ^ 2 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ halfBallShearHeight (‖p.1‖ ^ 2)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    have ht : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hq.2, by nlinarith [hq.1, sq_nonneg ‖q.1‖]⟩
    have hineq : ‖(halfBallShear q).1‖ ^ 2 ≤ halfBallShearRadiusSq q.2 := by
      rw [halfBallShear_norm_sq, halfBallShearRadiusSq]
      exact mul_le_mul_of_nonneg_left (by linarith [hq.1]) (sq_nonneg _)
    have hqbound : halfBallShearRadiusSq q.2 ≤ 1 := by
      have hh := strictAntiOn_halfBallShearRadiusSq.antitoneOn
        (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4))
        (show q.2 ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) from ⟨by linarith [ht.1], by linarith [ht.2]⟩) ht.1
      simpa [halfBallShearRadiusSq] using hh
    exact ⟨hineq.trans hqbound, hq.2,
      (halfBallShear_height_le ⟨sq_nonneg _, hineq.trans hqbound⟩ ht).mpr hineq⟩
  · intro hp
    have hs : ‖p.1‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, hp.1⟩
    have ht : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp.2.1,
      hp.2.2.trans (halfBallShearHeight_mem_Icc hs).2⟩
    have hscale : 0 < 1 - p.2 / 2 := by linarith [ht.2]
    have hineq := (halfBallShear_height_le hs ht).mp hp.2.2
    let q : E × ℝ := ((1 - p.2 / 2)⁻¹ • p.1, p.2)
    refine ⟨q, ⟨?_, hp.2.1⟩, ?_⟩
    · have hratio : ‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 ≤ 1 - p.2 ^ 2 := by
        apply (div_le_iff₀ (sq_pos_of_pos hscale)).mpr
        simpa only [halfBallShearRadiusSq, mul_comm] using hineq
      have hn : ‖q.1‖ ^ 2 = ‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 := by
        simp only [q, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_inv_mul]
      change ‖q.1‖ ^ 2 + p.2 ^ 2 ≤ 1
      rw [hn]
      linarith
    · ext <;> simp [halfBallShear_apply, q, smul_smul, hscale.ne']

theorem halfBallShear_image_halfspace :
    halfBallShear (E := E) '' {p | p.2 ≤ 0} = {p | p.2 ≤ 0} := by
  apply Subset.antisymm
  · rintro _ ⟨q, hq, rfl⟩
    exact hq
  · intro p hp
    have hscale : 1 - p.2 / 2 ≠ 0 := by change p.2 ≤ 0 at hp; linarith
    refine ⟨((1 - p.2 / 2)⁻¹ • p.1, p.2), hp, ?_⟩
    ext <;> simp [halfBallShear_apply, smul_smul, hscale]

end PartialDiffeomorph

namespace DifferentialGeometry.Topology.Handle

variable {E : Type*} [NormedAddCommGroup E]

noncomputable def halfBallShearRoof (x : E) : ℝ :=
  if ‖x‖ ^ 2 ≤ 1 then halfBallShearHeight (‖x‖ ^ 2) else 0

theorem halfBallShearRoof_nonneg (x : E) : 0 ≤ halfBallShearRoof x := by
  unfold halfBallShearRoof
  split_ifs with hx
  · exact (halfBallShearHeight_mem_Icc ⟨sq_nonneg _, hx⟩).1
  · rfl

theorem halfBallShear_image_halfspace_union_halfBall [NormedSpace ℝ E] :
    PartialDiffeomorph.halfBallShear (E := E) ''
      ({p | p.2 ≤ 0} ∪ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2}) =
      {p | p.2 ≤ halfBallShearRoof p.1} := by
  rw [image_union, PartialDiffeomorph.halfBallShear_image_halfspace,
    PartialDiffeomorph.halfBallShear_image_halfBall]
  ext p
  constructor
  · rintro (hp | hp)
    · exact hp.trans (halfBallShearRoof_nonneg p.1)
    · simpa only [mem_ofPred_eq, halfBallShearRoof, ite_eq_left hp.1] using hp.2.2
  · intro hp
    by_cases ht : p.2 ≤ 0
    · exact Or.inl ht
    · have hx : ‖p.1‖ ^ 2 ≤ 1 := by
        by_contra hh
        simp only [mem_ofPred_eq, halfBallShearRoof, ite_eq_right hh] at hp
        exact ht hp
      exact Or.inr ⟨hx, (lt_of_not_ge ht).le,
        by simpa only [mem_ofPred_eq, halfBallShearRoof, ite_eq_left hx] using hp⟩

theorem halfBallShearRoof_le_apply_iff [NormedSpace ℝ E] {p : E × ℝ} (hp : p.2 < 2) :
    halfBallShearRoof (PartialDiffeomorph.halfBallShear p).1 ≤ p.2 ↔
      0 ≤ p.2 ∧ 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
  let s := ‖(PartialDiffeomorph.halfBallShear p).1‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg _
  have hscale : 0 < (1 - p.2 / 2) ^ 2 := sq_pos_of_pos (by linarith)
  have hseq : s = (1 - p.2 / 2) ^ 2 * ‖p.1‖ ^ 2 := by
    simp only [s, PartialDiffeomorph.halfBallShear_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases ht : 0 ≤ p.2
  · simp only [ht, true_and]
    by_cases ht1 : p.2 ≤ 1
    · by_cases hs1 : s ≤ 1
      · have hsi := Icc_subset_halfBallShearHeight_domain ⟨hs, hs1⟩
        have hti : p.2 ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith, by linarith⟩
        have hh := strictAntiOn_halfBallShearRadiusSq.le_iff_ge hti
          (halfBallShearHeight_mem_Ioo hsi)
        rw [halfBallShearRadiusSq_height hsi] at hh
        change (if s ≤ 1 then halfBallShearHeight s else 0) ≤ p.2 ↔ _
        rw [ite_eq_left hs1, ← hh, halfBallShearRadiusSq, hseq,
          mul_le_mul_iff_right₀ hscale]
        exact ⟨fun h => by linarith, fun h => by linarith⟩
      · have hnorm : 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by
          have hsc : (1 - p.2 / 2) ^ 2 ≤ 1 := by nlinarith
          have hmul := mul_le_mul_of_nonneg_right hsc (sq_nonneg ‖p.1‖)
          nlinarith
        simp only [halfBallShearRoof, show ¬ ‖(PartialDiffeomorph.halfBallShear p).1‖ ^ 2 ≤ 1 from hs1,
          ite_false, ht, hnorm]
    · have hroof : halfBallShearRoof (PartialDiffeomorph.halfBallShear p).1 ≤ 1 := by
        unfold halfBallShearRoof
        split_ifs with h
        · exact (halfBallShearHeight_mem_Icc ⟨sq_nonneg _, h⟩).2
        · norm_num
      have hr : halfBallShearRoof (PartialDiffeomorph.halfBallShear p).1 ≤ p.2 := by linarith
      have hn : 1 ≤ ‖p.1‖ ^ 2 + p.2 ^ 2 := by nlinarith [sq_nonneg ‖p.1‖]
      exact iff_of_true hr hn
  · have hroof := halfBallShearRoof_nonneg (PartialDiffeomorph.halfBallShear p).1
    constructor
    · intro h
      exact (ht (hroof.trans h)).elim
    · exact fun h => (ht h.1).elim

theorem le_halfBallShearRoof_apply_iff [NormedSpace ℝ E] {p : E × ℝ} (hp : p.2 < 2) :
    p.2 ≤ halfBallShearRoof (PartialDiffeomorph.halfBallShear p).1 ↔
      p.2 ≤ 0 ∨ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 := by
  let A : Set (E × ℝ) := {p | p.2 ≤ 0} ∪ {p | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2}
  have hA : A ⊆ PartialDiffeomorph.halfBallShear.source := by
    rintro x (hx | hx)
    · change x.2 < 2
      change x.2 ≤ 0 at hx
      linarith
    · exact PartialDiffeomorph.halfBall_subset_halfBallShear_source hx
  have hmem : PartialDiffeomorph.halfBallShear p ∈ PartialDiffeomorph.halfBallShear '' A ↔ p ∈ A := by
    constructor
    · rintro ⟨q, hq, heq⟩
      exact PartialDiffeomorph.halfBallShear.toPartialEquiv.injOn (hA hq) hp heq ▸ hq
    · exact fun h => ⟨p, h, rfl⟩
  rw [halfBallShear_image_halfspace_union_halfBall] at hmem
  change p.2 ≤ halfBallShearRoof (PartialDiffeomorph.halfBallShear p).1 ↔ _ at hmem
  rw [hmem]
  change (p.2 ≤ 0 ∨ ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2) ↔ _
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · by_cases ht : p.2 ≤ 0
      · exact Or.inl ht
      · exact Or.inr ⟨h, le_of_not_ge ht⟩

theorem halfBallShearRoof_le_iff_symm [NormedSpace ℝ E] {p : E × ℝ} (hp : p.2 < 2) :
    halfBallShearRoof p.1 ≤ p.2 ↔ 0 ≤ p.2 ∧
      1 ≤ ‖(PartialDiffeomorph.halfBallShear.symm p).1‖ ^ 2 + p.2 ^ 2 := by
  have h := halfBallShearRoof_le_apply_iff (p := PartialDiffeomorph.halfBallShear.symm p) hp
  have heq : PartialDiffeomorph.halfBallShear (PartialDiffeomorph.halfBallShear.symm p) = p :=
    PartialDiffeomorph.halfBallShear.right_inv hp
  rw [heq] at h
  exact h

theorem le_halfBallShearRoof_iff_symm [NormedSpace ℝ E] {p : E × ℝ} (hp : p.2 < 2) :
    p.2 ≤ halfBallShearRoof p.1 ↔ p.2 ≤ 0 ∨
      ‖(PartialDiffeomorph.halfBallShear.symm p).1‖ ^ 2 + p.2 ^ 2 ≤ 1 := by
  have h := le_halfBallShearRoof_apply_iff (p := PartialDiffeomorph.halfBallShear.symm p) hp
  have heq : PartialDiffeomorph.halfBallShear (PartialDiffeomorph.halfBallShear.symm p) = p :=
    PartialDiffeomorph.halfBallShear.right_inv hp
  rw [heq] at h
  exact h

private theorem mem_halfBallShearHeight_domain_of_nonneg_lt {s : ℝ}
    (hs : 0 ≤ s) (hu : s < 9 / 8) :
    s ∈ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4))) := by
  norm_num [halfBallShearRadiusSq]
  constructor <;> linarith

theorem halfBallShearRoof_eq_max {x : E} (hx : ‖x‖ ^ 2 < 9 / 8) :
    halfBallShearRoof x = max (halfBallShearHeight (‖x‖ ^ 2)) 0 := by
  have hs := mem_halfBallShearHeight_domain_of_nonneg_lt (sq_nonneg ‖x‖) hx
  by_cases hle : ‖x‖ ^ 2 ≤ 1
  · rw [halfBallShearRoof, ite_eq_left hle,
      max_eq_left (halfBallShearHeight_mem_Icc ⟨sq_nonneg _, hle⟩).1]
  · have hneg := strictAntiOn_halfBallShearHeight.antitoneOn
      (Icc_subset_halfBallShearHeight_domain (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1))
      hs (le_of_not_ge hle)
    rw [halfBallShearHeight_one] at hneg
    rw [halfBallShearRoof, ite_eq_right hle, max_eq_right hneg]

theorem continuous_halfBallShearRoof : Continuous (halfBallShearRoof (E := E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hn : Continuous (fun y : E => ‖y‖ ^ 2) := continuous_norm.pow 2
  by_cases hx : ‖x‖ ^ 2 < 9 / 8
  · have hg := contDiffOn_halfBallShearHeight.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds (mem_halfBallShearHeight_domain_of_nonneg_lt (sq_nonneg ‖x‖) hx))
    have hc : ContinuousAt (fun y : E => halfBallShearHeight (‖y‖ ^ 2)) x :=
      hg.comp (f := fun y : E => ‖y‖ ^ 2) hn.continuousAt
    have hm : ContinuousAt (fun y : E => max (halfBallShearHeight (‖y‖ ^ 2)) 0) x :=
      hc.max continuousAt_const
    apply hm.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hn continuous_const).mem_nhds hx] with y hy
    exact halfBallShearRoof_eq_max hy
  · apply (show ContinuousAt (fun _ : E => (0 : ℝ)) x from continuousAt_const).congr_of_eventuallyEq
    have hlow : 1 < ‖x‖ ^ 2 := by linarith
    filter_upwards [(isOpen_lt continuous_const hn).mem_nhds (Set.mem_ofPred.mpr hlow)] with y hy
    exact ite_eq_right (not_le_of_gt hy)

noncomputable def roundedHalfBallShearRoof (ε : ℝ) (x : E) : ℝ :=
  if ‖x‖ ^ 2 < 9 / 8 then Real.smoothMax ε (halfBallShearHeight (‖x‖ ^ 2)) 0 else 0

theorem roundedHalfBallShearRoof_bounds {ε : ℝ} (hε : 0 < ε) (x : E) :
    halfBallShearRoof x ≤ roundedHalfBallShearRoof ε x ∧
      roundedHalfBallShearRoof ε x ≤ halfBallShearRoof x + ε := by
  by_cases hx : ‖x‖ ^ 2 < 9 / 8
  · rw [roundedHalfBallShearRoof, ite_eq_left hx, halfBallShearRoof_eq_max hx]
    exact ⟨Real.smoothMax.max_le hε _ _, Real.smoothMax.le_max_add hε _ _⟩
  · have hle : ¬ ‖x‖ ^ 2 ≤ 1 := by linarith
    rw [roundedHalfBallShearRoof, ite_eq_right hx, halfBallShearRoof, ite_eq_right hle]
    exact ⟨le_rfl, by linarith⟩

theorem roundedHalfBallShearRoof_nonneg {ε : ℝ} (hε : 0 < ε) (x : E) :
    0 ≤ roundedHalfBallShearRoof ε x :=
  (halfBallShearRoof_nonneg x).trans (roundedHalfBallShearRoof_bounds hε x).1

theorem roundedHalfBallShearRoof_eq_zero {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4)
    {x : E} (hx : halfBallShearRadiusSq (-ε) ≤ ‖x‖ ^ 2) : roundedHalfBallShearRoof ε x = 0 := by
  unfold roundedHalfBallShearRoof
  split_ifs with hcut
  · have hs := mem_halfBallShearHeight_domain_of_nonneg_lt (sq_nonneg ‖x‖) hcut
    have he : -ε ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith, by linarith⟩
    have hh : halfBallShearHeight (‖x‖ ^ 2) ≤ -ε := by
      apply (strictAntiOn_halfBallShearRadiusSq.le_iff_ge he (halfBallShearHeight_mem_Ioo hs)).mp
      rwa [halfBallShearRadiusSq_height hs]
    rw [Real.smoothMax.eq_max_of_le hε, max_eq_right (by linarith)]
    rw [sub_zero, abs_of_nonpos (by linarith)]
    linarith
  · rfl

private theorem halfBallShearRadiusSq_neg_lt {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) :
    halfBallShearRadiusSq (-ε) < 17 / 16 := by
  have he : -ε ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith, by linarith⟩
  have hh := strictAntiOn_halfBallShearRadiusSq
    (by norm_num : (-(1 / 16 : ℝ)) ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4)) he (by linarith)
  norm_num [halfBallShearRadiusSq] at hh ⊢
  linarith

theorem contDiff_roundedHalfBallShearRoof [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 16) :
    ContDiff ℝ ∞ (roundedHalfBallShearRoof (E := E) ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hn : Continuous (fun y : E => ‖y‖ ^ 2) := continuous_norm.pow 2
  by_cases hx : ‖x‖ ^ 2 < 9 / 8
  · have hg := contDiffOn_halfBallShearHeight.contDiffAt
      (isOpen_Ioo.mem_nhds (mem_halfBallShearHeight_domain_of_nonneg_lt (sq_nonneg ‖x‖) hx))
    have hh : ContDiffAt ℝ ∞ (fun y : E => Real.smoothMax ε (halfBallShearHeight (‖y‖ ^ 2)) 0) x := by
      have h := (Real.smoothMax.contDiff ε).contDiffAt.comp x
        ((hg.comp x (contDiff_norm_sq ℝ).contDiffAt).prodMk (contDiffAt_const (c := (0 : ℝ))))
      exact h
    apply hh.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt hn continuous_const).mem_nhds hx] with y hy
    exact ite_eq_left hy
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hlow : 17 / 16 < ‖x‖ ^ 2 := by linarith
    filter_upwards [(isOpen_lt continuous_const hn).mem_nhds (Set.mem_ofPred.mpr hlow)] with y hy
    exact roundedHalfBallShearRoof_eq_zero hε (by linarith)
      ((halfBallShearRadiusSq_neg_lt hε hsmall).trans hy).le

theorem hasCompactSupport_roundedHalfBallShearRoof [ProperSpace E] {ε : ℝ} :
    HasCompactSupport (roundedHalfBallShearRoof (E := E) ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : E) 2)
  intro x hx
  have hn : 2 < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
  have hcut : ¬ ‖x‖ ^ 2 < (9 / 8 : ℝ) := by nlinarith [sq_nonneg (‖x‖ - 2)]
  rw [roundedHalfBallShearRoof, ite_eq_right hcut]

private theorem one_lt_halfBallShearRadiusSq_neg {ε : ℝ} (hε : 0 < ε) (hsmall : ε < 1 / 4) :
    1 < halfBallShearRadiusSq (-ε) := by
  have hh := strictAntiOn_halfBallShearRadiusSq
    (show -ε ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) from ⟨by linarith, by linarith⟩)
    (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4)) (neg_neg_of_pos hε)
  simpa only [halfBallShearRadiusSq, zero_div, sub_zero, one_pow,
    zero_pow (by decide : 2 ≠ 0), one_mul] using hh

theorem roundedHalfBallShearRoof_eq_halfBallShearRoof {ε : ℝ}
    (hε : 0 < ε) (hsmall : ε < 1 / 4) {x : E}
    (hx : ‖x‖ ^ 2 ∉ Ioo (halfBallShearRadiusSq ε) (halfBallShearRadiusSq (-ε))) :
    roundedHalfBallShearRoof ε x = halfBallShearRoof x := by
  have he : ε ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4) := ⟨by linarith, by linarith⟩
  have hq : halfBallShearRadiusSq ε < 1 := by
    have hh := strictAntiOn_halfBallShearRadiusSq
      (by norm_num : (0 : ℝ) ∈ Ioo (-(1 / 4 : ℝ)) (5 / 4)) he hε
    simpa only [halfBallShearRadiusSq, zero_div, sub_zero, one_pow,
      zero_pow (by decide : 2 ≠ 0), one_mul] using hh
  simp only [mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with hx | hx
  · have hxcut : ‖x‖ ^ 2 < 9 / 8 := by linarith
    have hs := mem_halfBallShearHeight_domain_of_nonneg_lt (sq_nonneg ‖x‖) hxcut
    have hg : ε ≤ halfBallShearHeight (‖x‖ ^ 2) := by
      apply (strictAntiOn_halfBallShearRadiusSq.le_iff_ge (halfBallShearHeight_mem_Ioo hs) he).mp
      rwa [halfBallShearRadiusSq_height hs]
    rw [roundedHalfBallShearRoof, ite_eq_left hxcut, halfBallShearRoof_eq_max hxcut,
      Real.smoothMax.eq_max_of_le hε]
    simpa only [sub_zero, abs_of_nonneg (hε.le.trans hg)] using hg
  · rw [roundedHalfBallShearRoof_eq_zero hε hsmall hx]
    have hnot : ¬ ‖x‖ ^ 2 ≤ 1 := not_le_of_gt ((one_lt_halfBallShearRadiusSq_neg hε hsmall).trans_le hx)
    exact (ite_eq_right hnot).symm

theorem exists_halfBallShearRoof_band_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {O : Set (E × ℝ)} (hO : IsOpen O)
    (hP : PartialDiffeomorph.halfBallShear ''
      {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} ⊆ O) :
    ∃ η > 0, {p : E × ℝ | ‖p.1‖ ^ 2 ≤ 1 + η ∧
      p.2 ∈ Icc 0 (halfBallShearRoof p.1 + η)} ⊆ O := by
  let ρ : ℝ → ℝ := fun η => Real.sqrt (1 + η)
  have hρ : Continuous ρ := Real.continuous_sqrt.comp (continuous_const.add continuous_id)
  have hρzero : ρ 0 = 1 := by norm_num [ρ]
  let Q : Set (E × ℝ) := Metric.closedBall 0 1 ×ˢ Icc (0 : ℝ) 1
  have hQ : IsCompact Q := (isCompact_closedBall (0 : E) 1).prod isCompact_Icc
  let T : ℝ × (E × ℝ) → E × ℝ := fun p =>
    (ρ p.1 • p.2.1, p.2.2 * (halfBallShearRoof (ρ p.1 • p.2.1) + p.1))
  have hc : Continuous (fun p : ℝ × (E × ℝ) => ρ p.1 • p.2.1) :=
    (hρ.comp continuous_fst).smul continuous_snd.fst
  have hT : Continuous T := hc.prodMk
    (continuous_snd.snd.mul ((continuous_halfBallShearRoof.comp hc).add continuous_fst))
  have hzero (q : E × ℝ) (hq : q ∈ Q) : T (0, q) ∈ O := by
    apply hP
    rw [PartialDiffeomorph.halfBallShear_image_halfBall]
    have hn : ‖q.1‖ ^ 2 ≤ 1 := by
      have hh := mem_closedBall_zero_iff.mp hq.1
      nlinarith [norm_nonneg q.1]
    have hg := halfBallShearHeight_mem_Icc ⟨sq_nonneg ‖q.1‖, hn⟩
    simp only [T, hρzero, one_smul, add_zero, halfBallShearRoof, ite_eq_left hn, mem_ofPred_eq]
    refine ⟨hn, mul_nonneg hq.2.1 hg.1, ?_⟩
    nlinarith [hq.2.2, hg.1]
  have hnear : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ q ∈ Q, T (η, q) ∈ O := by
    apply hQ.eventually_forall_of_forall_eventually
    intro q hq
    exact (hO.preimage hT).mem_nhds (hzero q hq)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let η := δ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨η, hη, ?_⟩
  intro p hp
  have hηnear : η ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη]
    dsimp [η]
    linarith
  have hρpos : 0 < ρ η := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < halfBallShearRoof p.1 + η :=
    add_pos_of_nonneg_of_pos (halfBallShearRoof_nonneg p.1) hη
  let q : E × ℝ := ((ρ η)⁻¹ • p.1, p.2 / (halfBallShearRoof p.1 + η))
  have hq : q ∈ Q := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_, div_nonneg hp.2.1 hden.le, ?_⟩
    · change ‖(ρ η)⁻¹ • p.1‖ ≤ 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρpos.le)]
      apply (inv_mul_le_iff₀ hρpos).mpr
      rw [mul_one]
      exact (Real.le_sqrt (norm_nonneg _) (by linarith)).mpr hp.1
    · exact (div_le_one hden).mpr hp.2.2
  have hTq : T (η, q) = p := by
    have hx : ρ η • q.1 = p.1 := by simp only [q, smul_smul, mul_inv_cancel₀ hρpos.ne', one_smul]
    change (ρ η • q.1, q.2 * (halfBallShearRoof (ρ η • q.1) + η)) = p
    rw [hx]
    exact Prod.ext rfl (div_mul_cancel₀ p.2 hden.ne')
  exact hTq ▸ hsub hηnear q hq

theorem exists_roundedHalfBallShearRoof_band_subset [NormedSpace ℝ E] [ProperSpace E]
    {O : Set (E × ℝ)} (hO : IsOpen O)
    (hP : PartialDiffeomorph.halfBallShear ''
      {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} ⊆ O) :
    ∃ δ > 0, δ ≤ 1 / 16 ∧ ∀ ε ∈ Ioo (0 : ℝ) δ,
      {p : E × ℝ | p.1 ∈ Metric.closedBall 0 (Real.sqrt (halfBallShearRadiusSq (-ε))) ∧
        p.2 ∈ Icc 0 (roundedHalfBallShearRoof ε p.1)} ⊆ O := by
  obtain ⟨η, hη, hband⟩ := exists_halfBallShearRoof_band_subset hO hP
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), halfBallShearRadiusSq (-ε) < 1 + η := by
    apply (contDiff_halfBallShearRadiusSq.continuous.comp continuous_neg).continuousAt.eventually
      (isOpen_Iio.mem_nhds _)
    norm_num [halfBallShearRadiusSq]
    exact hη
  obtain ⟨δ, hδ, hδnear⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨min δ (min η (1 / 16)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro ε hε p hp
  have hεδ : ε < δ := hε.2.trans_le (min_le_left _ _)
  have hεη : ε < η := hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεsmall : ε < 1 / 16 := hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hqpos : 0 < halfBallShearRadiusSq (-ε) :=
    zero_lt_one.trans (one_lt_halfBallShearRadiusSq_neg hε.1 (by linarith))
  have hqbound : halfBallShearRadiusSq (-ε) < 1 + η := hδnear (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hε.1] using hεδ)
  apply hband
  refine ⟨?_, hp.2.1, ?_⟩
  · have hnorm := mem_closedBall_zero_iff.mp hp.1
    have hsq := (sq_le_sq₀ (norm_nonneg p.1) (Real.sqrt_nonneg _)).mpr hnorm
    rw [Real.sq_sqrt hqpos.le] at hsq
    exact hsq.trans hqbound.le
  · exact hp.2.2.trans ((roundedHalfBallShearRoof_bounds hε.1 p.1).2.trans
      (add_le_add_right hεη.le _))

theorem exists_isotopy_roundedHalfBallShearRoof [InnerProductSpace ℝ E] [ProperSpace E]
    {O : Set (E × ℝ)} (hO : IsOpen O)
    (hP : PartialDiffeomorph.halfBallShear ''
      {p : E × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1 ∧ 0 ≤ p.2} ⊆ O) :
    ∃ δ > 0, δ ≤ 1 / 16 ∧ ∀ ε ∈ Ioo (0 : ℝ) δ,
      ∃ Φ : ℝ → ((E × ℝ) ≃ₘ[ℝ] (E × ℝ)),
        ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => Φ z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => (Φ z.1).symm z.2) ∧
        Φ 0 = Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞ ∧
        (∀ t p, (Φ t p).1 = p.1) ∧
        (∀ x, Φ 1 (x, roundedHalfBallShearRoof ε x) = (x, 0)) ∧
        Φ 1 '' {p : E × ℝ | roundedHalfBallShearRoof ε p.1 ≤ p.2} = {p | 0 ≤ p.2} ∧
        Φ 1 '' {p : E × ℝ | roundedHalfBallShearRoof ε p.1 < p.2} = {p | 0 < p.2} ∧
        Φ 1 '' {p : E × ℝ | p.2 ≤ roundedHalfBallShearRoof ε p.1} = {p | p.2 ≤ 0} ∧
        Φ 1 '' {p : E × ℝ | p.2 < roundedHalfBallShearRoof ε p.1} = {p | p.2 < 0} ∧
        ∃ C : Set (E × ℝ), IsCompact C ∧ C ⊆ O ∧ ∀ t : ℝ,
          EqOn (Φ t) id Cᶜ ∧ EqOn (Φ t).symm id Cᶜ := by
  obtain ⟨δ, hδ, hδsmall, hband⟩ := exists_roundedHalfBallShearRoof_band_subset hO hP
  refine ⟨δ, hδ, hδsmall, ?_⟩
  intro ε hε
  have hsmall : ε < 1 / 16 := hε.2.trans_le hδsmall
  let k := roundedHalfBallShearRoof (E := E) ε
  let r := Real.sqrt (halfBallShearRadiusSq (-ε))
  have hrad : 0 ≤ halfBallShearRadiusSq (-ε) :=
    (zero_lt_one.trans (one_lt_halfBallShearRadiusSq_neg hε.1 (by linarith))).le
  have hk : ContDiff ℝ ∞ k := contDiff_roundedHalfBallShearRoof hε.1 hsmall
  have hzero (x : E) (hx : x ∉ Metric.closedBall 0 r) : k x = 0 := by
    apply roundedHalfBallShearRoof_eq_zero hε.1 (by linarith)
    have hn : r < ‖x‖ := lt_of_not_ge (fun h => hx (mem_closedBall_zero_iff.mpr h))
    have hr : r ^ 2 = halfBallShearRadiusSq (-ε) := Real.sq_sqrt hrad
    nlinarith [Real.sqrt_nonneg (halfBallShearRadiusSq (-ε))]
  let g : ℝ × E → ℝ := fun p => (1 - p.1) * k p.2
  have hg : ContDiff ℝ ∞ g := (contDiff_const.sub contDiff_fst).mul (hk.comp contDiff_snd)
  obtain ⟨Φ, hΦ, hΦi, hΦ0, hfst, hgraph, hepi, hstrict, hsupport⟩ :=
    Diffeomorph.exists_isotopy_graphOn_endpoints_in_open hg
      (isCompact_closedBall (0 : E) r)
      (by intro t _ x hx; simp only [g, hzero x hx, mul_zero]) hO (by
        intro t ht x hx
        apply hband ε hε
        refine ⟨hx, mul_nonneg (sub_nonneg.mpr ht.2) (roundedHalfBallShearRoof_nonneg hε.1 x), ?_⟩
        have hn : 0 ≤ k x := roundedHalfBallShearRoof_nonneg hε.1 x
        change (1 - t) * k x ≤ k x
        nlinarith [ht.1])
  have hepi' : Φ 1 '' {p : E × ℝ | k p.1 ≤ p.2} = {p | 0 ≤ p.2} := by
    simpa only [mem_univ, true_and, g, sub_zero, one_mul, sub_self, zero_mul] using hepi univ
  have hstrict' : Φ 1 '' {p : E × ℝ | k p.1 < p.2} = {p | 0 < p.2} := by
    simpa only [mem_univ, true_and, g, sub_zero, one_mul, sub_self, zero_mul] using hstrict univ
  refine ⟨Φ, hΦ, hΦi, hΦ0, hfst, ?_, hepi', hstrict', ?_, ?_, hsupport⟩
  · simpa only [g, sub_zero, one_mul, sub_self, zero_mul] using hgraph
  · have hh := (Φ 1).toHomeomorph.image_compl {p : E × ℝ | k p.1 < p.2}
    change Φ 1 '' {p : E × ℝ | ¬ k p.1 < p.2} = (Φ 1 '' {p : E × ℝ | k p.1 < p.2})ᶜ at hh
    simpa only [hstrict', not_lt, compl_ofPred] using hh
  · have hh := (Φ 1).toHomeomorph.image_compl {p : E × ℝ | k p.1 ≤ p.2}
    change Φ 1 '' {p : E × ℝ | ¬ k p.1 ≤ p.2} = (Φ 1 '' {p : E × ℝ | k p.1 ≤ p.2})ᶜ at hh
    simpa only [hepi', not_le, compl_ofPred] using hh

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/HalfBallShear.lean ======

-- ====== begin DifferentialGeometry/Topology/Handle/HalfBallCornerGraph.lean ======
section


open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Topology.Handle

noncomputable def halfBallShearCornerCoordinates (s t : ℝ) : ℝ × ℝ :=
  (4 * t * (1 - t / 2) ^ 2 / (s + (1 - t / 2) ^ 2 * (t + 1) ^ 2),
    (halfBallShearRadiusSq t - s) / (s + (1 - t / 2) ^ 2 * (t + 1) ^ 2))

private noncomputable def halfBallShearCornerDenom (s t : ℝ) : ℝ :=
  s + (1 - t / 2) ^ 2 * (t + 1) ^ 2

private noncomputable def halfBallShearCornerDenomDeriv (t : ℝ) : ℝ :=
  -(1 - t / 2) * (t + 1) ^ 2 + 2 * (1 - t / 2) ^ 2 * (t + 1)

private noncomputable def halfBallShearCornerDeriv (s t : ℝ) : ℝ × ℝ :=
  (((4 * (1 - t / 2) ^ 2 - 4 * t * (1 - t / 2)) * halfBallShearCornerDenom s t -
      4 * t * (1 - t / 2) ^ 2 * halfBallShearCornerDenomDeriv t) /
      (halfBallShearCornerDenom s t) ^ 2,
    (-(1 - t / 2) * (1 + 2 * t - 2 * t ^ 2) * halfBallShearCornerDenom s t -
      (halfBallShearRadiusSq t - s) * halfBallShearCornerDenomDeriv t) /
      (halfBallShearCornerDenom s t) ^ 2)

private theorem hasDerivAt_halfBallShearCornerDenom (s t : ℝ) :
    HasDerivAt (halfBallShearCornerDenom s) (halfBallShearCornerDenomDeriv t) t := by
  have hb := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)
  have h := (((hb.pow 2).mul (((hasDerivAt_id t).add_const 1).pow 2)).const_add s)
  convert! h using 1
  norm_num [halfBallShearCornerDenom, halfBallShearCornerDenomDeriv]
  ring

private theorem hasDerivAt_halfBallShearCornerCoordinates {s t : ℝ}
    (h : halfBallShearCornerDenom s t ≠ 0) :
    HasDerivAt (fun r => (halfBallShearCornerCoordinates s r).1)
      (halfBallShearCornerDeriv s t).1 t ∧
    HasDerivAt (fun r => (halfBallShearCornerCoordinates s r).2)
      (halfBallShearCornerDeriv s t).2 t := by
  have hb := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const 2)
  have hn := (((hasDerivAt_id t).const_mul 4).mul (hb.pow 2))
  have hd := hasDerivAt_halfBallShearCornerDenom s t
  constructor
  · convert! hn.div hd h using 1
    norm_num [halfBallShearCornerCoordinates, halfBallShearCornerDeriv]
    ring
  · exact ((hasDerivAt_halfBallShearRadiusSq t).sub_const s).div hd h

private theorem contDiffOn_halfBallShearCornerCoordinates :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => halfBallShearCornerCoordinates p.1 p.2)
      {p | halfBallShearCornerDenom p.1 p.2 ≠ 0} := by
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => halfBallShearCornerDenom p.1 p.2) := by
    unfold halfBallShearCornerDenom
    fun_prop
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 4 * p.2 * (1 - p.2 / 2) ^ 2) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => halfBallShearRadiusSq p.2 - p.1) :=
    (contDiff_halfBallShearRadiusSq.comp contDiff_snd).sub contDiff_fst
  exact (h1.contDiffOn.div hd.contDiffOn (fun _ h => h)).prodMk
    (h2.contDiffOn.div hd.contDiffOn (fun _ h => h))

private theorem continuousAt_halfBallShearCornerDeriv :
    ContinuousAt (fun p : ℝ × ℝ => halfBallShearCornerDeriv p.1 p.2) (1, 0) := by
  unfold halfBallShearCornerDeriv halfBallShearCornerDenom halfBallShearCornerDenomDeriv
    halfBallShearRadiusSq
  fun_prop (disch := norm_num)

private theorem exists_halfBallShearCornerCoordinates_deriv :
    ∃ r > 0, r < 1 ∧ ∀ s ∈ Ioo (1 - r) (1 + r), ∀ t ∈ Ioo (-r) r,
      0 < halfBallShearCornerDenom s t ∧
      0 < (halfBallShearCornerDeriv s t).1 ∧
      (halfBallShearCornerDeriv s t).2 < 0 := by
  have hd : Continuous (fun p : ℝ × ℝ => halfBallShearCornerDenom p.1 p.2) := by
    unfold halfBallShearCornerDenom
    fun_prop
  have hnh : ∀ᶠ p : ℝ × ℝ in 𝓝 (1, 0),
      0 < halfBallShearCornerDenom p.1 p.2 ∧
      0 < (halfBallShearCornerDeriv p.1 p.2).1 ∧
      (halfBallShearCornerDeriv p.1 p.2).2 < 0 := by
    have h1 := (hd.continuousAt (x := (1, 0))).eventually (isOpen_Ioi.mem_nhds
      (Set.mem_Ioi.mpr (show 0 < halfBallShearCornerDenom 1 0 by norm_num [halfBallShearCornerDenom])))
    have h2 := continuousAt_halfBallShearCornerDeriv.fst.eventually (isOpen_Ioi.mem_nhds
      (Set.mem_Ioi.mpr (show 0 < (halfBallShearCornerDeriv 1 0).1 by
        norm_num [halfBallShearCornerDeriv, halfBallShearCornerDenom, halfBallShearCornerDenomDeriv])))
    have h3 := continuousAt_halfBallShearCornerDeriv.snd.eventually (isOpen_Iio.mem_nhds
      (Set.mem_Iio.mpr (show (halfBallShearCornerDeriv 1 0).2 < 0 by
        norm_num [halfBallShearCornerDeriv, halfBallShearCornerDenom, halfBallShearCornerDenomDeriv,
          halfBallShearRadiusSq])))
    exact h1.and (h2.and h3)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnh
  refine ⟨min r 1 / 2, by positivity, by have := min_le_right r 1; linarith, ?_⟩
  intro s hs t ht
  apply hball (y := (s, t))
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
  constructor
  · rw [abs_lt]
    have := min_le_left r 1
    constructor <;> linarith [hs.1, hs.2]
  · rw [abs_lt]
    have := min_le_left r 1
    constructor <;> linarith [ht.1, ht.2]

noncomputable def roundedHalfBallShearCorner (ε s t : ℝ) : ℝ :=
  Real.smoothMax ε (-(halfBallShearCornerCoordinates s t).1)
    (halfBallShearCornerCoordinates s t).2

theorem roundedHalfBallShearCorner_nonpos_iff {ε : ℝ} (hε : ε ≠ 0) (s t : ℝ) :
    roundedHalfBallShearCorner ε s t ≤ 0 ↔
      Real.smoothAbs ε ((halfBallShearCornerCoordinates s t).1 +
        (halfBallShearCornerCoordinates s t).2) ≤
      (halfBallShearCornerCoordinates s t).1 - (halfBallShearCornerCoordinates s t).2 := by
  unfold roundedHalfBallShearCorner Real.smoothMax
  rw [show -(halfBallShearCornerCoordinates s t).1 - (halfBallShearCornerCoordinates s t).2 =
    -((halfBallShearCornerCoordinates s t).1 + (halfBallShearCornerCoordinates s t).2) by ring,
    Real.smoothAbs.neg hε]
  constructor <;> intro h <;> linarith

theorem roundedHalfBallShearCorner_eq_zero_iff {ε : ℝ} (hε : ε ≠ 0) (s t : ℝ) :
    roundedHalfBallShearCorner ε s t = 0 ↔
      Real.smoothAbs ε ((halfBallShearCornerCoordinates s t).1 +
        (halfBallShearCornerCoordinates s t).2) =
      (halfBallShearCornerCoordinates s t).1 - (halfBallShearCornerCoordinates s t).2 := by
  unfold roundedHalfBallShearCorner Real.smoothMax
  rw [show -(halfBallShearCornerCoordinates s t).1 - (halfBallShearCornerCoordinates s t).2 =
    -((halfBallShearCornerCoordinates s t).1 + (halfBallShearCornerCoordinates s t).2) by ring,
    Real.smoothAbs.neg hε]
  constructor <;> intro h <;> linarith

private theorem contDiffOn_roundedHalfBallShearCorner (ε : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => roundedHalfBallShearCorner ε p.1 p.2)
      {p | halfBallShearCornerDenom p.1 p.2 ≠ 0} := by
  have h := (Real.smoothMax.contDiff ε).comp_contDiffOn
    (contDiffOn_halfBallShearCornerCoordinates.fst.neg.prodMk
      contDiffOn_halfBallShearCornerCoordinates.snd)
  exact h

private theorem deriv_roundedHalfBallShearCorner_neg {s t : ℝ}
    (hd : halfBallShearCornerDenom s t ≠ 0)
    (h1 : 0 < (halfBallShearCornerDeriv s t).1)
    (h2 : (halfBallShearCornerDeriv s t).2 < 0) (ε : ℝ) :
    deriv (roundedHalfBallShearCorner ε s) t < 0 := by
  obtain ⟨hu, hv⟩ := hasDerivAt_halfBallShearCornerCoordinates hd
  exact Real.smoothMax.deriv_comp_neg hu.neg.differentiableAt hv.differentiableAt
    (by rw [hu.neg.deriv]; exact neg_neg_of_pos h1) (by rwa [hv.deriv]) ε

private theorem halfBallShearCornerCoordinates_continuousAt {s t : ℝ}
    (h : halfBallShearCornerDenom s t ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => halfBallShearCornerCoordinates p.1 p.2) (s, t) := by
  unfold halfBallShearCornerCoordinates halfBallShearRadiusSq
  unfold halfBallShearCornerDenom at h
  fun_prop (disch := exact h)

theorem exists_roundedHalfBallShearCorner_graph :
    ∃ r > 0, ∃ a < 0, ∃ b > 0, ∃ δ > 0,
      ∀ ε ∈ Ioo 0 δ, ∃ g : ℝ → ℝ,
        ContDiffOn ℝ ∞ g (Ioo (1 - r) (1 + r)) ∧
        (∀ s ∈ Ioo (1 - r) (1 + r), g s ∈ Ioo a b ∧
          roundedHalfBallShearCorner ε s (g s) = 0) ∧
        ∀ s ∈ Ioo (1 - r) (1 + r), ∀ t ∈ Icc a b,
          (roundedHalfBallShearCorner ε s t = 0 ↔ t = g s) ∧
          (0 ≤ roundedHalfBallShearCorner ε s t ↔ t ≤ g s) ∧
          (0 < roundedHalfBallShearCorner ε s t ↔ t < g s) := by
  obtain ⟨r, hr, hr1, hderiv⟩ := exists_halfBallShearCornerCoordinates_deriv
  let a := -r / 2
  let b := r / 2
  have ha : a ∈ Ioo (-r) r := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hb : b ∈ Ioo (-r) r := ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  have ha0 : a < 0 := by dsimp [a]; linarith
  have hb0 : 0 < b := by dsimp [b]; linarith
  have h10 : (1 : ℝ) ∈ Ioo (1 - r) (1 + r) := ⟨by linarith, by linarith⟩
  have h00 : (0 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hanti1 : StrictAntiOn (fun t => -(halfBallShearCornerCoordinates 1 t).1)
      (Ioo (-r) r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro t ht
      exact ((hasDerivAt_halfBallShearCornerCoordinates
        (hderiv 1 h10 t ht).1.ne').1.neg.continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      change deriv (-(fun t => (halfBallShearCornerCoordinates 1 t).1)) t < 0
      rw [(hasDerivAt_halfBallShearCornerCoordinates (hderiv 1 h10 t ht).1.ne').1.neg.deriv]
      exact neg_neg_of_pos (hderiv 1 h10 t ht).2.1
  have hanti2 : StrictAntiOn (fun t => (halfBallShearCornerCoordinates 1 t).2)
      (Ioo (-r) r) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro t ht
      exact ((hasDerivAt_halfBallShearCornerCoordinates
        (hderiv 1 h10 t ht).1.ne').2.continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hasDerivAt_halfBallShearCornerCoordinates (hderiv 1 h10 t ht).1.ne').2.deriv]
      exact (hderiv 1 h10 t ht).2.2
  have hzero : halfBallShearCornerCoordinates 1 0 = (0, 0) := by
    norm_num [halfBallShearCornerCoordinates, halfBallShearRadiusSq]
  let M : ℝ × ℝ → ℝ := fun p =>
    max (-(halfBallShearCornerCoordinates p.1 p.2).1) (halfBallShearCornerCoordinates p.1 p.2).2
  have hMa : 0 < M (1, a) := by
    have hh := hanti1 ha h00 ha0
    simpa only [hzero, neg_zero] using hh.trans_le (le_max_left _ _)
  have hMb : M (1, b) < 0 := by
    have h1 := hanti1 h00 hb hb0
    have h2 := hanti2 h00 hb hb0
    dsimp [M]
    rw [max_lt_iff]
    simpa only [hzero, neg_zero] using And.intro h1 h2
  have hcont (t : ℝ) (ht : t ∈ Ioo (-r) r) : ContinuousAt (fun s => M (s, t)) 1 := by
    have hc := (halfBallShearCornerCoordinates_continuousAt
      (hderiv 1 h10 t ht).1.ne').comp (f := fun s : ℝ => (s, t))
        (continuousAt_id.prodMk continuousAt_const)
    exact hc.fst.neg.max hc.snd
  let δ := -M (1, b) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hevent : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < M (s, a) ∧ M (s, b) < -δ := by
    exact ((hcont a ha).eventually (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hMa))).and
      ((hcont b hb).eventually (isOpen_Iio.mem_nhds (show M (1, b) < -δ by dsimp [δ]; linarith)))
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp hevent
  let R := min ρ r / 2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRρ : R < ρ := by dsimp [R]; have := min_le_left ρ r; linarith
  have hRr : R < r := by dsimp [R]; have := min_le_right ρ r; linarith
  have hsub : Ioo (1 - R) (1 + R) ⊆ Ioo (1 - r) (1 + r) := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsubt : Icc a b ⊆ Ioo (-r) r := by
    intro t ht
    exact ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  refine ⟨R, hR, a, ha0, b, hb0, δ, hδ, ?_⟩
  intro ε hε
  apply DifferentialGeometry.Analysis.exists_contDiffOn_implicit_graph_of_deriv_neg
    (F := fun p => roundedHalfBallShearCorner ε p.1 p.2)
    (U := Ioo (1 - R) (1 + R)) (by simp : (∞ : ℕ∞ω) ≠ 0) isOpen_Ioo (lt_trans ha0 hb0)
  · apply (contDiffOn_roundedHalfBallShearCorner ε).mono
    intro p hp
    exact (hderiv p.1 (hsub hp.1) p.2 (hsubt (Ioo_subset_Icc_self hp.2))).1.ne'
  · intro s hs t ht
    have hd := (hderiv s (hsub hs) t (hsubt ht)).1.ne'
    have hc : ContinuousAt (fun t => halfBallShearCornerCoordinates s t) t :=
      (halfBallShearCornerCoordinates_continuousAt hd).comp (f := fun t : ℝ => (s, t))
        (continuousAt_const.prodMk continuousAt_id)
    exact (((Real.smoothMax.contDiff ε).continuous.continuousAt).comp
      (hc.fst.neg.prodMk hc.snd)).continuousWithinAt
  · intro s hs t ht
    exact deriv_roundedHalfBallShearCorner_neg
      (hderiv s (hsub hs) t (hsubt (Ioo_subset_Icc_self ht))).1.ne'
      (hderiv s (hsub hs) t (hsubt (Ioo_subset_Icc_self ht))).2.1
      (hderiv s (hsub hs) t (hsubt (Ioo_subset_Icc_self ht))).2.2 ε
  · intro s hs
    have hdist : dist s 1 < ρ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hρball hdist).1.trans_le (Real.smoothMax.max_le hε.1 _ _)
  · intro s hs
    have hdist : dist s 1 < ρ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    have hh := Real.smoothMax.le_max_add hε.1
      (-(halfBallShearCornerCoordinates s b).1) (halfBallShearCornerCoordinates s b).2
    have hm := (hρball hdist).2
    change roundedHalfBallShearCorner ε s b < 0
    dsimp [roundedHalfBallShearCorner]
    dsimp [M] at hm
    linarith [hε.2]

theorem max_halfBallShearCornerCoordinates_roof {s : ℝ} (hs : 0 ≤ s)
    (hdom : s ∈ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4)))) :
    let t := max (halfBallShearHeight s) 0
    max (-(halfBallShearCornerCoordinates s t).1) (halfBallShearCornerCoordinates s t).2 = 0 := by
  have h1 : (1 : ℝ) ∈ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4))) :=
    Icc_subset_halfBallShearHeight_domain ⟨by norm_num, le_rfl⟩
  by_cases hs1 : s ≤ 1
  · have hg : 0 ≤ halfBallShearHeight s := by
      rw [← halfBallShearHeight_one]
      exact strictAntiOn_halfBallShearHeight.antitoneOn hdom h1 hs1
    dsimp only
    rw [max_eq_left hg]
    have hq := halfBallShearRadiusSq_height hdom
    have ht := halfBallShearHeight_mem_Icc ⟨hs, hs1⟩
    have hd : 0 < s + (1 - halfBallShearHeight s / 2) ^ 2 * (halfBallShearHeight s + 1) ^ 2 := by
      have hb : 0 < 1 - halfBallShearHeight s / 2 := by linarith [ht.2]
      have hb' : 0 < halfBallShearHeight s + 1 := by linarith
      exact add_pos_of_nonneg_of_pos hs (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos hb'))
    dsimp [halfBallShearCornerCoordinates]
    rw [hq, sub_self, zero_div, max_eq_right]
    exact neg_nonpos.mpr (div_nonneg (by positivity) hd.le)
  · have hg : halfBallShearHeight s ≤ 0 := by
      rw [← halfBallShearHeight_one]
      exact strictAntiOn_halfBallShearHeight.antitoneOn h1 hdom (le_of_not_ge hs1)
    dsimp only
    rw [max_eq_right hg]
    norm_num only [halfBallShearCornerCoordinates, halfBallShearRadiusSq, div_zero,
      zero_div, sub_zero, zero_mul, mul_zero, one_pow, zero_pow (by decide : 2 ≠ 0),
      add_zero, zero_add, mul_one, neg_zero]
    apply max_eq_left
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem roundedHalfBallShearCorner_eq_zero_of_le {ε s : ℝ} (hε : 0 < ε) (hs : 0 ≤ s)
    (hdom : s ∈ Ioo (halfBallShearRadiusSq (5 / 4)) (halfBallShearRadiusSq (-(1 / 4))))
    (hsep : ε ≤ |(halfBallShearCornerCoordinates s (max (halfBallShearHeight s) 0)).1 +
      (halfBallShearCornerCoordinates s (max (halfBallShearHeight s) 0)).2|) :
    roundedHalfBallShearCorner ε s (max (halfBallShearHeight s) 0) = 0 := by
  unfold roundedHalfBallShearCorner
  rw [Real.smoothMax.eq_max_of_le hε]
  · exact max_halfBallShearCornerCoordinates_roof hs hdom
  · rwa [show -(halfBallShearCornerCoordinates s (max (halfBallShearHeight s) 0)).1 -
      (halfBallShearCornerCoordinates s (max (halfBallShearHeight s) 0)).2 =
      -((halfBallShearCornerCoordinates s (max (halfBallShearHeight s) 0)).1 +
      (halfBallShearCornerCoordinates s (max (halfBallShearHeight s) 0)).2) by ring, abs_neg]

theorem halfBallShearCornerCoordinates_eq_inversion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E × ℝ} (hp : p.2 < 2)
    (hJ : (PartialDiffeomorph.halfBallShear (E := E)).symm p ∈
      (PartialDiffeomorph.halfBallInversion 1 (by norm_num : (1 : ℝ) ≠ 0)).source) :
    let q := PartialDiffeomorph.halfBallInversion 1 (by norm_num : (1 : ℝ) ≠ 0)
      ((PartialDiffeomorph.halfBallShear (E := E)).symm p)
    halfBallShearCornerCoordinates (‖p.1‖ ^ 2) p.2 =
      (1 - ‖q.1‖ ^ 2 - q.2 ^ 2, q.2) := by
  let z := (PartialDiffeomorph.halfBallShear (E := E)).symm p
  let q := PartialDiffeomorph.halfBallInversion 1 (by norm_num : (1 : ℝ) ≠ 0) z
  have hB : 1 - p.2 / 2 ≠ 0 := by linarith
  have h2 : 2 - p.2 ≠ 0 := by linarith
  have hz : ‖z.1‖ ^ 2 = ‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 := by
    simp only [z, PartialDiffeomorph.halfBallShear_symm_apply, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
    ring
  have hzt : z.2 = p.2 := rfl
  have hnorm := PartialDiffeomorph.norm_sq_halfBallInversion 1 (by norm_num : (1 : ℝ) ≠ 0) hJ
  have hsnd := PartialDiffeomorph.halfBallInversion_snd 1 (by norm_num : (1 : ℝ) ≠ 0) hJ
  change ‖q.1‖ ^ 2 + q.2 ^ 2 - 1 ^ 2 = -4 * 1 ^ 3 * z.2 / (‖z.1‖ ^ 2 + (z.2 + 1) ^ 2) at hnorm
  change q.2 = 1 * (1 ^ 2 - (‖z.1‖ ^ 2 + z.2 ^ 2)) / (‖z.1‖ ^ 2 + (z.2 + 1) ^ 2) at hsnd
  rw [hz, hzt] at hnorm hsnd
  have hd : 0 < ‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 + (p.2 + 1) ^ 2 := by
    have h0 : 0 ≤ ‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    by_contra hh
    have ht : p.2 = -1 := by nlinarith [sq_nonneg (p.2 + 1)]
    have hx : ‖p.1‖ ^ 2 = 0 := by
      have heq : ‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.2 + 1)]
      exact (div_eq_zero_iff.mp heq).resolve_right (pow_ne_zero 2 hB)
    have hx0 : p.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
    apply hJ
    exact Prod.ext (by
      change (1 - p.2 / 2)⁻¹ • p.1 = 0
      rw [hx0, smul_zero]) (by exact ht)
  have hd' : ‖p.1‖ ^ 2 + (1 - p.2 / 2) ^ 2 * (p.2 + 1) ^ 2 ≠ 0 := by
    have h := mul_pos hd (sq_pos_of_ne_zero hB)
    have heq : (‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 + (p.2 + 1) ^ 2) * (1 - p.2 / 2) ^ 2 =
        ‖p.1‖ ^ 2 + (1 - p.2 / 2) ^ 2 * (p.2 + 1) ^ 2 := by
      rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hB)]
      ring
    rw [heq] at h
    exact h.ne'
  apply Prod.ext
  · change (halfBallShearCornerCoordinates (‖p.1‖ ^ 2) p.2).1 = 1 - ‖q.1‖ ^ 2 - q.2 ^ 2
    have heq : (halfBallShearCornerCoordinates (‖p.1‖ ^ 2) p.2).1 =
        4 * p.2 / (‖p.1‖ ^ 2 / (1 - p.2 / 2) ^ 2 + (p.2 + 1) ^ 2) := by
      dsimp [halfBallShearCornerCoordinates]
      field_simp [hB, h2, hd.ne', hd']
    rw [heq]
    norm_num only [one_pow, mul_one] at hnorm
    rw [neg_mul, neg_div] at hnorm
    linarith
  · change (halfBallShearCornerCoordinates (‖p.1‖ ^ 2) p.2).2 = q.2
    rw [hsnd]
    dsimp [halfBallShearCornerCoordinates, halfBallShearRadiusSq]
    field_simp [hB, h2, hd.ne', hd']
    ring

end DifferentialGeometry.Topology.Handle
end
-- ====== end DifferentialGeometry/Topology/Handle/HalfBallCornerGraph.lean ======
