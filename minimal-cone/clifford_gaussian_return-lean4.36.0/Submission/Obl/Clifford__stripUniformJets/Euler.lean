import Submission.Obl.Clifford__stripUniformJets.Energy
import Submission.Obl.Clifford__stripUniformJets.Uniform

/-! # Recovering time derivatives

In the differentiated Euler identity each spatial derivative has weight one
and each time derivative has weight two. The identity controls the full next
jet multiplied by the height using the spatial derivatives of the current jet.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

namespace Bernstein
open CollarMax
variable {p : Point} {U F : Profile} {m n : ℕ}

def dilation : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod ((2:ℝ) • ContinuousLinearMap.snd ℝ X ℝ)

def weight : I → ℝ
  | none => 2
  | some _ => 1

theorem dil_basis (i : I) : dilation (basis i) = weight i • basis i := by
  cases i <;> simp [dilation,weight,basis,space,timeDir]

def Hom (U : Profile) (p : Point) :=
  ∀ᶠ y in 𝓝 p, fderiv ℝ U y (dilation y) = U y

theorem euler_diff (h : ContDiffAt ℝ ∞ F p) {a : ℝ}
    (he : ∀ᶠ y in 𝓝 p, fderiv ℝ F y (dilation y) = a * F y) (i : I) :
    let G := dir (basis i) F
    fderiv ℝ G p (dilation p) = (a-weight i)*G p := by
  have hd := (((deriv_smooth h).differentiableAt (by simp)).hasFDerivAt.clm_apply
    dilation.hasFDerivAt)
  have ht : (fun x => a * F x) =ᶠ[𝓝 p] (fun x => fderiv ℝ F x (dilation x)) :=
    EventuallyEq.symm he
  have hh := DFunLike.congr_fun ((hd.congr_of_eventuallyEq ht).unique
    (((h.differentiableAt (by simp)).hasFDerivAt).const_mul a)) (basis i)
  change fderiv ℝ F p (dilation (basis i)) + fderiv ℝ (fderiv ℝ F) p (basis i) (dilation p) =
      a * fderiv ℝ F p (basis i) at hh
  rw [dil_basis,map_smul,smul_eq_mul,← dir_dir h,CliffordJacobi.commute h] at hh
  change dir (dilation p) (dir (basis i) F) p = (a - weight i) * dir (basis i) F p
  rw [sub_mul,eq_sub_iff_add_eq']
  exact hh

def eulerCost (n : ℕ) (B M : ℝ) :=
  M^2 + (words (n+1)).card * (M + 5*M*B + M*B)^2

theorem euler_bound (n : ℕ) (B : ℝ) (hB : 1 ≤ B) (S : Set Point) (hs : IsCompact S) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ p ∈ S, 0 ≤ p.2 → ∀ U : Profile,
      (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ U y) → Hom U p →
      ∀ (L : Law) (l t r d : ℝ), RimWeight.Bounds L l t U p B r d →
      p.2^2 * energy (n+1) U p ≤ W * RimWeight.total n U p (RimWeight.matrixAt L l t U p) := by
  let a : Word → ℝ := fun w => 1 - (w.map weight).sum
  obtain ⟨m,hm⟩ := hs.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨c,hc⟩ := ((words n).finite_toSet.image (fun w => |a w|)).bddAbove
  let M := max 1 (max m c)
  have hM : 1 ≤ M := le_max_left ..
  have h₁ := zero_lt_one.trans_le hM
  have h₂ := zero_lt_one.trans_le hB
  refine ⟨eulerCost n B M,(one_le_pow₀ hM).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro p hp hp' U hu he L l t r d hb
  let T := RimWeight.total n U p (RimWeight.matrixAt L l t U p)
  let R := √T
  have hT : 1 ≤ T := RimWeight.total_ge n U p hb.psd
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr hT
  have hR := zero_lt_one.trans_le hr
  have hq : R^2 = T := Real.sq_sqrt (zero_le_one.trans hT)
  have hm' : ‖p‖ ≤ M := (hm p hp).trans ((le_max_left ..).trans (le_max_right ..))
  have hsp := (norm_snd_le p).trans hm'
  rw [Real.norm_eq_abs,abs_of_nonneg hp'] at hsp
  have hctrl := RimWeight.control hb U n
  have hw (w : Word) (hw : w.length ≤ n) :
      |p.2 * partials U (none :: w) p| ≤ M*R + 5*M*B*R := by
    have hj : ∀ w : Word, ∀ᶠ y in 𝓝 p,
        fderiv ℝ (partials U w) y (dilation y) = a w * partials U w y := by
      intro v
      induction v with
      | nil => exact he.mono fun y hy => by simpa [partials,a] using hy
      | cons i v ih =>
        have eq : a (i :: v) = a v - weight i := by simp [a]; ring
        rw [eq]
        filter_upwards [hu,ih.eventually_nhds] with y hy hy' using
          euler_diff (smooth_word hy v) hy' i
    have hv := (hj w).self_of_nhds
    have hd : dilation p = (p.1,(0:ℝ)) + (2*p.2) • timeDir := by
      simp [dilation,Prod.mk_add_mk,timeDir]
    rw [hd,map_add,map_smul,smul_eq_mul,fderiv_dot] at hv
    have ha : |a w| ≤ M := (hc (mem_image_of_mem _ (mem_words.mpr hw))).trans
      ((le_max_right ..).trans (le_max_right ..))
    have ht : |a w * partials U w p| ≤ M*R := by
      rw [abs_mul]
      exact mul_le_mul ha (hctrl.low _ hw) (abs_nonneg _) h₁.le
    have hx : |dot p.1 (gx (partials U w) p)| ≤ 5*M*B*R := by
      have h (j : Fin 5) : |p.1 j * gx (partials U w) p j| ≤ M*(B*R) := by
        rw [abs_mul]
        exact mul_le_mul ((norm_le_pi_norm _ j).trans ((norm_fst_le _).trans hm'))
          (hctrl.space _ hw j) (abs_nonneg _) h₁.le
      simpa [dot,mul_assoc] using RimWeight.sum_bound h
    change _ + 2*p.2 * partials U (none :: w) p = _ at hv
    rw [abs_le] at ht hx ⊢
    constructor <;> linarith
  have bound (w : Word) (hw' : w ∈ words (n+1)) :
      p.2^2 * partials U w p ^ 2 ≤ (M + 5*M*B + M*B)^2 * T := by
    rw [← hq,← mul_pow,← mul_pow]
    apply sq_le_sq.mpr
    rw [abs_of_pos (show 0 < (M + 5*M*B + M*B)*R by positivity)]
    have hv := mem_words.mp hw'
    rcases w with _|⟨_|j,w⟩
    · rw [abs_mul,abs_of_nonneg hp']
      apply (mul_le_mul hsp (hctrl.low [] (by simp)) (abs_nonneg _) h₁.le).trans
      exact mul_le_mul_of_nonneg_right (by linarith [mul_pos h₁ h₂]) hR.le
    · exact (hw w (by simpa using hv)).trans (by linarith [mul_pos (mul_pos h₁ h₂) hR])
    · rw [abs_mul,abs_of_nonneg hp']
      exact (mul_le_mul hsp (hctrl.space w (by simpa using hv) j) (abs_nonneg _) h₁.le).trans
        (by change M*(B*R) ≤ _; linarith [mul_pos (mul_pos h₁ h₂) hR,mul_pos h₁ hR])
  have hh := Finset.sum_le_sum bound
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hh
  rw [energy,mul_add,mul_one,eulerCost,add_mul]
  exact add_le_add ((pow_le_pow_left₀ hp' hsp 2).trans (le_mul_of_one_le_right (sq_nonneg _) hT))
    (by rwa [mul_assoc _ (_^2) T])

variable {L : Law} {l t B r d K M W S : ℝ}

theorem lower (hu : ContDiffAt ℝ ∞ U p) (hb : RimWeight.Bounds L l t U p B r d)
    (hr : Remainder L l t U U p (n+1) K)
    (hm : energy n U p ≤ M) (hs : |p.2| ≤ S) (hp : 0 ≤ p.2)
    (hw : 1 ≤ W)
    (he : p.2^2 * energy (n+1) U p ≤ W * RimWeight.total n U p (RimWeight.matrixAt L l t U p))
    (haa : (RimWeight.matrixAt L l t U p) none none ≤ B) :
    p.2^4 * energy (n+1) U p -
      (2*W*(14*B+S^2)*M + (2*W*price n B K M)^2) ≤
      2*W * op (RimWeight.matrixAt L l t U p) (speed L l t U p (n+1) d) (cut height n U) p := by
  let A := RimWeight.matrixAt L l t U p
  let b := speed L l t U p (n+1) d
  have h₀ := zero_lt_one.trans_le hw
  have h₁ := zero_lt_one.trans_le hb.big
  have h₂ := zero_lt_one.trans_le (energy_one n U p)
  have h₃ := zero_lt_one.trans_le (energy_one (n+1) U p)
  have hM := h₂.trans_le hm
  have hd : 0 ≤ drift L l t U p none := nonneg_of_mul_nonneg_right
    (zero_le_one.trans hb.drift_pos) h₁
  have hb' : 0 ≤ b := add_nonneg hd (mul_nonneg (Nat.cast_nonneg _) hb.inward)
  have hl : -(14*B) ≤ loss A b height p := by
    rw [loss,op_height,grad_height]
    change -(14*B) ≤ 2 * p.2 * b - 14*A none none
    linarith only [show A none none ≤ B from haa,mul_nonneg hp hb']
  have hcut := cut_op hb.psd (F := height) contDiffAt_snd hu b n
  change loss A b height p * energy n U p + p.2^2 * (2*mix A b n U p + grad A n U p) ≤ _ at hcut
  have hmix := neg_le_of_abs_le (low_mix hb hr hm)
  change -(price n B K M * _) ≤ mix A b n U p at hmix
  have hx := sq_nonneg (p.2^2 * √(energy (n+1) U p) - 2*W*price n B K M)
  rw [sub_sq,mul_pow,Real.sq_sqrt h₃.le] at hx
  have hs' := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hs'
  change _ ≤ W * (energy n U p + grad A n U p) at he
  change _ ≤ 2*W * op A b (cut height n U) p
  linarith only [hx,mul_le_mul_of_nonneg_left he (show 0 ≤ 2*p.2^2 by positivity),
    mul_le_mul_of_nonneg_left hcut (show 0 ≤ 2*W by positivity),
    mul_le_mul_of_nonneg_left hmix (show 0 ≤ 4*W*p.2^2 by positivity),
    mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*W*energy n U p by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul hs' hm h₂.le (sq_nonneg _)) (show 0 ≤ 2*W by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 28*W*B by positivity)]

end Bernstein
end Submission.Obl.Clifford__stripUniformJets
