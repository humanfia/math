import Submission.Obl.Clifford__collarJetBounds.CollarMax
import Submission.Obl.Clifford__collarJetBounds.RimWeight

/-! # Weighted derivative energies

Apply the linearized operator to a cutoff squared times the sum of squares
of the coordinate partial derivatives. The estimate keeps a positive part
of the gradient energy so it can absorb the differentiated equation.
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
variable {A : Form} {b : ℝ} {p : Point} {U F G : Profile} {m n : ℕ}

def cross (A : Form) (F G : Profile) (p : Point) :=
  ∑ i, ∑ j, A i j * (dir (basis i) F p * dir (basis j) G p +
    dir (basis i) G p * dir (basis j) F p)

theorem op_mul (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p) :
    op A b (F * G) p = F p * op A b G p + G p * op A b F p + cross A F G p := by
  have hd (u v : Point) : dir u (dir v (F * G)) p =
      F p * dir u (dir v G) p + G p * dir u (dir v F) p +
      (dir u F p * dir v G p + dir u G p * dir v F p) := by
    rw [dir_dir (F := F * G) (hf.mul hg),dir_dir hf,dir_dir hg]
    change CliffordElliptic.dd (fun z => F z * G z) p u v = _
    rw [CliffordElliptic.dd_mul hf hg]
    simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,dir,
      CliffordElliptic.dd]
    ring
  have ht : ds (F * G) p = F p * ds G p + G p * ds F p :=
    by
      rw [ds, fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
      rfl
  simp only [op,cross,hd,ht,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
  ring

theorem mixed_nonneg (ha : A.PosSemidef) (F G : Profile) (p : Point) (x y : ℝ) :
    0 ≤ x^2 * gradSq A F p + y^2 * gradSq A G p + x*y*cross A F G p := by
  apply (RimWeight.quad_nonneg ha
    (fun i => x * dir (basis i) F p + y * dir (basis i) G p)).trans
  apply le_of_eq
  simp only [gradSq,quad,cross,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem dir_mul (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p) (u : Point) :
    dir u (F * G) p = F p * dir u G p + G p * dir u F p :=
  by
    rw [dir, fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
    rfl

theorem cross_sq (hf : ContDiffAt ℝ ∞ F p) (hg : ContDiffAt ℝ ∞ G p) :
    cross A (fun z => F z^2) (fun z => G z^2) p =
      4*F p*G p*cross A F G p := by
  rw [show (fun z => F z^2) = F * F by ext; simp [sq],
    show (fun z => G z^2) = G * G by ext; simp [sq]]
  simp only [cross,dir_mul hf hf,dir_mul hg hg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def cut (F : Profile) (n : ℕ) (U : Profile) := (fun y => F y ^ 2) * energy n U

def loss (A : Form) (b : ℝ) (F : Profile) (p : Point) :=
  2 * F p * op A b F p - 14 * gradSq A F p

def grad (A : Form) (n : ℕ) (U : Profile) (p : Point) :=
  ∑ w ∈ words n, gradSq A (partials U w) p

def mix (A : Form) (b : ℝ) (n : ℕ) (U : Profile) (p : Point) :=
  ∑ w ∈ words n, partials U w p * op A b (partials U w) p

theorem cut_sm (hf : ContDiffAt ℝ ∞ F p) (hu : ContDiffAt ℝ ∞ U p) (n : ℕ) :
    ContDiffAt ℝ ∞ (cut F n U) p := (hf.pow 2).mul (energy_smooth hu n)

theorem cut_op (ha : A.PosSemidef) (hf : ContDiffAt ℝ ∞ F p) (hu : ContDiffAt ℝ ∞ U p)
    (b : ℝ) (n : ℕ) :
    loss A b F p * energy n U p + (F p)^2 * (2 * mix A b n U p + grad A n U p) ≤
      op A b (cut F n U) p := by
  let f := fun y => F y ^ 2
  let g := fun w y => partials U w y ^ 2
  have hs (w : Word) (_ : w ∈ words n) : ContDiffAt ℝ ∞ (g w) p := (smooth_word hu w).pow 2
  have he : cut F n U = f + (fun y => ∑ w ∈ words n, (f * g w) y) := by
    ext y
    simp [cut,f,g,energy,mul_add,Finset.mul_sum]
  have ht : 0 ≤ gradSq A F p := RimWeight.quad_nonneg ha _
  have hc (w : Word) (hw : w ∈ words n) :
      loss A b F p * partials U w p ^ 2 +
        F p^2 * (2 * (partials U w p * op A b (partials U w) p) + gradSq A (partials U w) p) ≤
        op A b (f * g w) p := by
    rw [op_mul (hf.pow 2) (hs _ hw)]
    unfold g loss
    rw [op_sq hf,op_sq (smooth_word hu w),cross_sq hf (smooth_word hu w)]
    linarith only [mixed_nonneg ha F (partials U w) p (4*partials U w p) (F p)]
  have hh := Finset.sum_le_sum hc
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have hm (w : Word) (hw : w ∈ words n) : ContDiffAt ℝ ∞ (f * g w) p :=
    (hf.pow 2).mul (hs w hw)
  have hhf : ContDiffAt ℝ ∞ f p := hf.pow 2
  rw [he,op_add hhf (ContDiffAt.sum hm),op_sum hm]
  unfold f
  rw [op_sq hf]
  unfold loss at hh
  unfold loss energy mix grad
  linarith only [hh,ht]

theorem upper (ha : A.PosSemidef) (hf : ContDiffAt ℝ ∞ F p) (hu : ContDiffAt ℝ ∞ U p)
    {C : ℝ} (hc : 1 ≤ C)
    (h : ∑ w ∈ words n, op A b (partials U w) p ^ 2 ≤ C * (energy n U p + grad A n U p)) :
    (loss A b F p - (C+1) * (F p)^2) * energy n U p ≤ op A b (cut F n U) p := by
  have hC := zero_lt_one.trans_le hc
  have ht : -(C+1) * energy n U p ≤ 2 * mix A b n U p + grad A n U p := by
    have he := squares (words n) (fun w => partials U w p)
      (fun w => op A b (partials U w) p) (2*C)
    apply le_of_mul_le_mul_left _ hC
    unfold mix
    unfold energy at *
    linarith only [he,h,sq_nonneg C]
  apply le_trans _ (cut_op ha hf hu b n)
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (F p))]

theorem word_bound (U : Profile) (p : Point) {w : Word} (hw : w.length ≤ n) :
    |partials U w p| ≤ √(energy n U p) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Finset.single_le_sum (f := fun u => partials U u p ^ 2)
    (fun _ _ => sq_nonneg _) (mem_words.mpr hw)).trans (le_add_of_nonneg_left zero_le_one)

open RimWeight (Bounds matrixAt)
variable {L : Law} {l t B r d K : ℝ}
def speed (L : Law) (l t : ℝ) (U : Profile) (p : Point) (n : ℕ) (d : ℝ) :=
  drift L l t U p none + n*d

theorem low_op (hb : Bounds L l t U p B r d) (hr : Remainder L l t U U p (n+1) K)
    {w : Word} (hw : w.length ≤ n) :
    |op (matrixAt L l t U p) (speed L l t U p (n+1) d) (partials U w) p| ≤
      (K + 5*B + n*36*B + ((n:ℝ)+1)*B) * √(energy (n+1) U p) := by
  let R := √(energy (n+1) U p)
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (energy_one ..)
  have ha := zero_le_one.trans hb.big
  have hh := zero_le_one.trans hR
  have h₁ := hr R hR (fun _ h => word_bound _ _ h) w (by omega)
  have h₂ : |RimWeight.spaceDrift L l t U U p w| ≤ 5*B*R := by
    have h (i : Fin 5) : |drift L l t U p (some i) * partials U (some i :: w) p| ≤ B*R := by
      rw [abs_mul]
      exact mul_le_mul (hb.drift_bdd _) (word_bound _ _ (by simp [hw])) (abs_nonneg _) ha
    simpa [RimWeight.spaceDrift,mul_assoc] using RimWeight.sum_bound h
  have h₃ : |∑ k : Fin w.length, RimWeight.comm L l t U U p w k| ≤ n*36*B*R := by
    have h (k : Fin w.length) (i j : Index) :
        |RimWeight.coeffDeriv L l t U p (w.get k) i j *
          partials U (i :: j :: w.eraseIdx k.val) p| ≤ B*R := by
      rw [abs_mul]
      apply mul_le_mul (hb.diff ..) (word_bound _ _ ?_) (abs_nonneg _) ha
      simp only [List.length_cons,List.length_eraseIdx_add_one k.isLt]
      omega
    have hh' := RimWeight.sum_bound (fun k => RimWeight.sum_bound
      (fun i => RimWeight.sum_bound (h k i)))
    simp only [Index,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh'
    apply hh'.trans
    have hw' : (w.length : ℝ) ≤ n := by exact_mod_cast hw
    push_cast
    linarith only [mul_le_mul_of_nonneg_right hw' (show 0 ≤ 36*B*R by positivity)]
  have h₄ : |(((n:ℝ)+1)*d) * partials U (none :: w) p| ≤ ((n:ℝ)+1)*B*R := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by positivity) hb.inward)]
    exact mul_le_mul (by gcongr; exact hb.add_bdd) (word_bound _ _ (by simp [hw]))
      (abs_nonneg _) (by positivity)
  have he : op (matrixAt L l t U p) (speed L l t U p (n+1) d) (partials U w) p =
      row L l t U U p w - RimWeight.spaceDrift L l t U U p w -
        (∑ k : Fin w.length, RimWeight.comm L l t U U p w k) +
        (((n:ℝ)+1)*d) * partials U (none :: w) p := by
    unfold speed
    rw [RimWeight.identity,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [add_mul _ _ (√_),add_mul (K+5*B),add_mul K]
  exact add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃)) h₄

def price (n : ℕ) (B K M : ℝ) :=
  (words n).card * (√M * (K + 5*B + n*36*B + ((n:ℝ)+1)*B))

theorem low_mix (hb : Bounds L l t U p B r d) (hr : Remainder L l t U U p (n+1) K)
    {M : ℝ} (hm : energy n U p ≤ M) :
    |mix (matrixAt L l t U p) (speed L l t U p (n+1) d) n U p| ≤
      price n B K M * √(energy (n+1) U p) := by
  unfold price mix
  rw [mul_assoc,mul_assoc,← nsmul_eq_mul,← Finset.sum_const]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun w hw => ?_
  rw [abs_mul]
  exact mul_le_mul ((word_bound _ _ (mem_words.mp hw)).trans (Real.sqrt_le_sqrt hm))
    (low_op hb hr (mem_words.mp hw)) (abs_nonneg _) (Real.sqrt_nonneg _)

def height : Profile := Prod.snd

theorem op_height (A : Form) (b : ℝ) (p : Point) : op A b height p = b := by
  simpa [height,timeDir] using op_affine (A := A) (b := b) (p := p)
    (ContinuousLinearMap.snd ℝ X ℝ) 0

theorem grad_height (A : Form) (p : Point) : gradSq A height p = A none none := by
  have he (j : I) : dir (basis j) height p = if j = none then 1 else 0 := by
    change fderiv ℝ (ContinuousLinearMap.snd ℝ X ℝ) p (basis j) = _
    rw [ContinuousLinearMap.fderiv]
    cases j <;> rfl
  simp [gradSq,quad,he]

end Bernstein
end Submission.Obl.Clifford__stripUniformJets
