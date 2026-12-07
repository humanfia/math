import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Coordinates
import Submission.Lib.KnotTrace

namespace Submission.Obl.Piccirillo__sliceOfTraceEmbedding

open LeanEval.KnotTheory Submission.Lib.KnotTrace Set Function Metric Filter
open scoped Topology ContDiff

/-- The part of the zero-handle that will be kept clear of the disk interior.
Its top face contains the attaching knot. -/
noncomputable def slab (R : ℝ) : Set FourSpace := closedBall (0 : R3) R ×ˢ Icc 0 1

private noncomputable def squareLength (q : FourSpace) := ‖q.1‖^2 + q.2^2

private theorem squareLength_pos {q : FourSpace} (h : q ≠ 0) : 0 < squareLength q := by
  by_contra! hle
  apply h
  have h₁ : ‖q.1‖ = 0 := by dsimp [squareLength] at hle; nlinarith [sq_nonneg q.2, sq_nonneg ‖q.1‖]
  have h₂ : q.2 = 0 := by dsimp [squareLength] at hle; nlinarith [sq_nonneg ‖q.1‖,sq_nonneg q.2]
  exact Prod.ext (norm_eq_zero.mp h₁) h₂

/-- A smooth homogeneous denominator for inversion. On the cone through the
knot it equals the square of the height, giving the excision surface a flat face. -/
private noncomputable def gauge (R : ℝ) (q : FourSpace) :=
  q.2^2 + Real.smoothTransition (2 - R * q.2^2 / squareLength q) * ‖q.1‖^2

private theorem height_sq_le_gauge (R : ℝ) (q : FourSpace) : q.2^2 ≤ gauge R q :=
  le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _) (sq_nonneg _))

private theorem gauge_pos (R : ℝ) {q : FourSpace} (hq : q ≠ 0) : 0 < gauge R q := by
  by_cases h : q.2 = 0
  · have h₁ : q.1 ≠ 0 := fun hz => hq (Prod.ext hz h)
    simpa [gauge,h,Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)] using
      sq_pos_of_pos (norm_pos_iff.mpr h₁)
  · exact lt_of_lt_of_le (sq_pos_of_ne_zero h) (height_sq_le_gauge R q)

private theorem gauge_smul (R : ℝ) {a : ℝ} (ha : 0 < a) {q : FourSpace} (hq : q ≠ 0) :
    gauge R (a • q) = a^2 * gauge R q := by
  have hnorm : ‖a • q.1‖ = a * ‖q.1‖ := by simp [norm_smul,Real.norm_of_nonneg ha.le]
  have hs : squareLength (a • q) = a^2 * squareLength q := by
    simp only [squareLength,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hnorm]
    ring
  have ha' := ha.ne'
  have hlen := (squareLength_pos hq).ne'
  have hangle : R * (a * q.2)^2 / (a^2 * squareLength q) = R * q.2^2 / squareLength q := by
    field_simp
  simp only [gauge,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hs,hangle,hnorm]
  ring

private noncomputable def inversion (R : ℝ) (q : FourSpace) := (gauge R q)⁻¹ • q

private theorem inversion_involutive (R : ℝ) : Involutive (inversion R) := by
  intro q
  by_cases hz : q = 0
  · simp [hz,inversion]
  · have h := gauge_pos R hz
    simp only [inversion,gauge_smul R (inv_pos.mpr h) hz,smul_smul]
    rw [show ((gauge R q)⁻¹ ^ 2 * gauge R q)⁻¹ * (gauge R q)⁻¹ = 1 by field_simp]
    exact one_smul _ _

private theorem inversion_smooth (R : ℝ) {q : FourSpace} (hq : q ≠ 0) :
    ContDiffAt ℝ ∞ (inversion R) q := by
  have hn : ContDiff ℝ ∞ (fun p : FourSpace => ‖p.1‖^2) := contDiff_fst.norm_sq ℝ
  have hlen : ContDiff ℝ ∞ squareLength := hn.add (contDiff_snd.pow 2)
  have h₁ := (squareLength_pos hq).ne'
  have h₂ := (gauge_pos R hq).ne'
  have hang : ContDiffAt ℝ ∞ (fun p : FourSpace => 2-R*p.2^2/squareLength p) q :=
    contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).div hlen.contDiffAt h₁)
  have hg : ContDiffAt ℝ ∞ (gauge R) q := (contDiffAt_snd.pow 2).add
    ((Real.smoothTransition.contDiffAt.comp q hang).mul hn.contDiffAt)
  exact (hg.inv h₂).smul (contDiffAt_id (x := q))

private def reflectHeight (q : FourSpace) : FourSpace := (q.1, 1-q.2)

private theorem reflectHeight_involutive : Involutive reflectHeight := by
  rintro ⟨x,t⟩
  simp [reflectHeight]

noncomputable def excise (R : ℝ) : FourSpace → FourSpace := reflectHeight ∘ inversion R

theorem excise_injective (R : ℝ) : Injective (excise R) :=
  reflectHeight_involutive.injective.comp (inversion_involutive R).injective

theorem excise_regular (R : ℝ) {q : FourSpace} (hq : q ≠ 0) : RegularAt (excise R) q := by
  have hr (y : FourSpace) : RegularAt reflectHeight y := by
    apply regularAt_of_leftInverse (g := reflectHeight)
    · unfold reflectHeight
      fun_prop
    · unfold reflectHeight
      fun_prop
    · exact Eventually.of_forall reflectHeight_involutive
  apply (hr _).comp
  apply regularAt_of_leftInverse (g := inversion R) (inversion_smooth R hq)
  · apply (inversion_smooth R _).differentiableAt (by simp)
    exact smul_ne_zero (inv_ne_zero (gauge_pos R hq).ne') hq
  · exact Eventually.of_forall (inversion_involutive R)

theorem excise_face {R : ℝ} (x : R3) (hx : 2 * (‖x‖^2+1) ≤ R) :
    excise R (x,1) = (x,0) := by
  have hs : 0 < ‖x‖^2+1 := by positivity
  have h : 2-R/(‖x‖^2+1) ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ hs).mpr hx)
  have hden : gauge R (x,1) = 1 := by
    simp [gauge,squareLength,Real.smoothTransition.zero_of_nonpos h]
  simp [excise,inversion,hden,reflectHeight]

theorem excise_above {R : ℝ} (hR : 2 ≤ R) {q : FourSpace} (hout : q ∉ slab R) :
    0 < (excise R q).2 := by
  have hR₀ : 0 ≤ R := by linarith
  have hq : q ≠ 0 := by
    rintro rfl
    exact hout ⟨mem_closedBall_self hR₀, by norm_num⟩
  have hden := gauge_pos R hq
  by_contra! hn
  change 1 - (gauge R q)⁻¹ * q.2 ≤ 0 at hn
  have ht : gauge R q ≤ q.2 := by
    have hp := sub_nonpos.mp hn
    rwa [← div_eq_inv_mul, le_div_iff₀ hden, one_mul] at hp
  have ht₀ := hden.trans_le ht
  have ht₂ := height_sq_le_gauge R q
  have ht₁ : q.2 ≤ 1 := by nlinarith
  apply hout
  refine ⟨?_,ht₀.le,ht₁⟩
  rw [mem_closedBall, dist_zero_right]
  by_contra! hbig
  have hs : R * q.2^2 ≤ squareLength q := by
    have hq₂ : q.2^2 ≤ 1 := by nlinarith
    have := mul_le_mul_of_nonneg_left hq₂ hR₀
    dsimp [squareLength]
    nlinarith [sq_nonneg q.2, sq_nonneg (‖q.1‖-1)]
  have hone : 1 ≤ 2-R*q.2^2/squareLength q := by
    have : R * q.2^2 / squareLength q ≤ 1 := (div_le_iff₀ (squareLength_pos hq)).mpr (by simpa using hs)
    linarith
  rw [gauge,Real.smoothTransition.one_of_one_le hone,one_mul] at ht
  nlinarith [sq_nonneg q.2, sq_nonneg (‖q.1‖-1)]

end Submission.Obl.Piccirillo__sliceOfTraceEmbedding
