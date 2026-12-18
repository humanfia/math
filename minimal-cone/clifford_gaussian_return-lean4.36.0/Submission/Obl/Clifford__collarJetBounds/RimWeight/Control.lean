import Submission.Lib.CliffordRimJets
import Submission.Lib.CliffordCollarForm

/-! # Terms controlled by the weighted gradient energy -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordCollarForm Submission.Lib.CliffordSamples
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimWeight
open Submission.Lib

variable {L : Law} {p o : Point} {V W u : Profile} {n : ℕ}
  {l t B r d K R : ℝ} {w : Word}

def matrixAt (L : Law) (l t : ℝ) (u : Profile) (p : Point) : Form :=
  Matrix.of (fun i j => principal L l t u i j p)

def coeffDeriv (L : Law) (l t : ℝ) (u : Profile) (p : Point) (k i j : I) :=
  partials (principal L l t u i j) [k] p

def scaled (r : ℝ) (x : I → ℝ) : I → ℝ
  | none => r * x none
  | some i => x (some i)

def unitTime (i : I) : ℝ := (basis i).2

/-- The pure height commutator consists of the leading drift d and a controlled error. -/
structure Bounds (L : Law) (l t : ℝ) (u : Profile) (p : Point) (B r d : ℝ) : Prop where
  big : 1 ≤ B
  weight : 0 ≤ r
  drift_pos : 1 ≤ B * drift L l t u p none
  drift_bdd : ∀ i, |drift L l t u p (some i)| ≤ B
  inward : 0 ≤ d
  add_bdd : d ≤ B
  diag : (∑ i, matrixAt L l t u p i i) ≤ B
  psd : (matrixAt L l t u p).PosSemidef
  face : p.2 = 0 → ∀ i, matrixAt L l t u p none i = 0
  coercive : ∀ x : I → ℝ, ‖scaled r x‖ ^ 2 ≤ B * quad (matrixAt L l t u p) x
  diff : ∀ k i j, |coeffDeriv L l t u p k i j| ≤ B
  time : ∀ k, |coeffDeriv L l t u p k none none - unitTime k * d| ≤ B * r

theorem smooth_word (h : ContDiffAt ℝ ∞ W p) (w : Word) :
    ContDiffAt ℝ ∞ (partials W w) p := by
  induction w with
  | nil => exact h
  | cons i w ih => exact CliffordJacobi.dir_smooth ih _

theorem commute_word (h : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y) {v : Word} (he : w.Perm v) :
    partials W w =ᶠ[𝓝 p] partials W v := by
  induction he with
  | nil => rfl
  | cons i _ ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    exact DFunLike.congr_fun hy (basis i)
  | swap i j w =>
    filter_upwards [h] with y hy
    exact CliffordJacobi.commute (smooth_word hy w) _ _
  | trans _ _ ih ih' => exact ih.trans ih'

theorem erase_perm (w : Word) (k : Fin w.length) :
    w.Perm (w.get k :: w.eraseIdx k.val) := by
  rw [List.get_eq_getElem]
  exact (List.perm_cons_erase (List.getElem_mem k.isLt)).trans
    ((List.erase_getElem k.isLt).cons _)

structure Controlled (W : Profile) (p : Point) (n : ℕ) (B r R : ℝ) : Prop where
  one : 1 ≤ R
  low : ∀ w : Word, w.length ≤ n → |partials W w p| ≤ R
  space : ∀ w : Word, w.length ≤ n → ∀ i, |partials W (some i :: w) p| ≤ B * R
  time : ∀ w : Word, w.length ≤ n → r * |partials W (none :: w) p| ≤ B * R

def total (n : ℕ) (W : Profile) (p : Point) (A : Form) :=
  energy n W p + ∑ w ∈ words n, gradSq A (partials W w) p

theorem quad_nonneg {A : Form} (h : A.PosSemidef) (x : I → ℝ) : 0 ≤ quad A x := by
  have he : star x ⬝ᵥ A.mulVec x = quad A x := by
    delta quad
    simp only [Matrix.mulVec,dotProduct,star_trivial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact he ▸ h.dotProduct_mulVec_nonneg x

theorem total_ge (n : ℕ) (W : Profile) (p : Point) {A : Form} (h : A.PosSemidef) :
    1 ≤ total n W p A :=
  le_add_of_le_of_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => quad_nonneg h _)

theorem control (hb : Bounds L l t u p B r d) (W : Profile) (n : ℕ) :
    Controlled W p n B r (Real.sqrt (total n W p (matrixAt L l t u p))) := by
  let A := matrixAt L l t u p
  have hR := total_ge n W p hb.psd
  have hB := zero_le_one.trans hb.big
  have he : 1 ≤ energy n W p := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn (w : Word) (_ : w ∈ words n) : 0 ≤ gradSq A (partials W w) p := quad_nonneg hb.psd _
  have h (w : Word) (hw : w.length ≤ n) (i : I) :
      |scaled r (fun j => partials W (j :: w) p) i| ≤ B * Real.sqrt (total n W p A) := by
    let x : I → ℝ := fun j => partials W (j :: w) p
    rw [← Real.norm_eq_abs]
    apply (norm_le_pi_norm (scaled r x) i).trans
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans hR)]
    have hg : quad A x ≤ total n W p A :=
      (Finset.single_le_sum hn (mem_words.mpr hw)).trans
        (le_add_of_nonneg_left (zero_le_one.trans he))
    exact (hb.coercive x).trans (mul_le_mul (le_self_pow₀ hb.big (by norm_num : 2 ≠ 0)) hg
      (quad_nonneg hb.psd _) (sq_nonneg _))
  refine ⟨Real.one_le_sqrt.mpr hR,?_,fun w hw i => h w hw (some i),?_⟩
  · intro w hw
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun w => partials W w p ^ 2)
      (fun _ _ => sq_nonneg _) (mem_words.mpr hw)).trans
        ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (Finset.sum_nonneg hn)))
  · intro w hw
    have hh := h w hw none
    rw [scaled,abs_mul,abs_of_nonneg hb.weight] at hh
    exact hh

theorem mul_bound {a x : ℝ} (hb : 1 ≤ B) (ha : |a| ≤ B) (hx : |x| ≤ B * R) :
    |a * x| ≤ B^2 * R := by
  rw [abs_mul,sq,mul_assoc]
  exact mul_le_mul ha hx (abs_nonneg _) (zero_le_one.trans hb)

theorem time_bound (hb : Bounds L l t u p B r d) (hc : Controlled W p n B r R)
    (hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y) (hw : w.length ≤ n) (k : Fin w.length) :
    |coeffDeriv L l t u p (w.get k) none none *
        partials W (none :: none :: w.eraseIdx k.val) p -
      d * partials W (none :: w) p| ≤ 2 * (B^2 * R) := by
  have hlen : (none :: w.eraseIdx k.val).length ≤ n := by
    rw [List.length_cons,List.length_eraseIdx_add_one k.isLt]
    exact hw
  have hB := zero_le_one.trans hb.big
  have hR := zero_le_one.trans hc.one
  let x := partials W (none :: none :: w.eraseIdx k.val) p
  let a := coeffDeriv L l t u p (w.get k) none none
  have h₁ : |(a - unitTime (w.get k) * d) * x| ≤ B^2 * R := by
    rw [abs_mul,sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_right (hb.time _) (abs_nonneg x)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.time _ hlen) hB
  have hh := (commute_word hs ((erase_perm w k).cons none)).eq_of_nhds
  have h₂ : |unitTime (w.get k) * d * x - d * partials W (none :: w) p| ≤ B^2 * R := by
    rw [hh]
    cases he : w.get k with
    | none =>
      change |1 * d * x - d * x| ≤ _
      rw [one_mul,sub_self,abs_zero]
      positivity
    | some i =>
      change |0 * d * x - d * partials W (none :: some i :: w.eraseIdx k.val) p| ≤ _
      rw [zero_mul,zero_mul,zero_sub,abs_neg,
        (commute_word hs (List.Perm.swap _ _ _)).eq_of_nhds]
      exact mul_bound hb.big ((abs_of_nonneg hb.inward).trans_le hb.add_bdd) (hc.space _ hlen _)
  rw [two_mul]
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_mul,sub_add_sub_cancel] at h
  exact h

theorem sum_bound {α : Type} [Fintype α] {f : α → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ Fintype.card α * C := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)

def comm (L : Law) (l t : ℝ) (u W : Profile) (p : Point) (w : Word) (k : Fin w.length) :=
  ∑ i, ∑ j, coeffDeriv L l t u p (w.get k) i j *
    partials W (i :: j :: w.eraseIdx k.val) p

theorem comm_bound (hb : Bounds L l t u p B r d) (hc : Controlled W p n B r R)
    (hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y) (hw : w.length ≤ n) (k : Fin w.length) :
    |comm L l t u W p w k - d * partials W (none :: w) p| ≤ 72 * B^2 * R := by
  let f (i j : I) := coeffDeriv L l t u p (w.get k) i j *
    partials W (i :: j :: w.eraseIdx k.val) p
  let g (i j : I) := f i j - if i = none ∧ j = none then d * partials W (none :: w) p else 0
  have hlen (j : I) : (j :: w.eraseIdx k.val).length ≤ n := by
    rw [List.length_cons,List.length_eraseIdx_add_one k.isLt]
    exact hw
  have hR := zero_le_one.trans hc.one
  have h (i j : I) : |g i j| ≤ 2 * (B^2 * R) := by
    cases i with
    | some i =>
      simp only [g,Option.some_ne_none,false_and,ite_false,sub_zero]
      exact (mul_bound hb.big (hb.diff _ _ _) (hc.space _ (hlen j) i)).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num))
    | none =>
      cases j with
      | none => simpa only [g,f,and_self,ite_true] using time_bound hb hc hs hw k
      | some j =>
        simp only [g,Option.some_ne_none,and_false,ite_false,sub_zero,f]
        rw [(commute_word hs (List.Perm.swap _ _ _)).eq_of_nhds]
        exact (mul_bound hb.big (hb.diff _ _ _) (hc.space _ (hlen none) j)).trans
          (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hh := sum_bound fun i => sum_bound (h i)
  have he : (∑ i, ∑ j, g i j) = comm L l t u W p w k - d * partials W (none :: w) p := by
    simp only [g,Finset.sum_sub_distrib]
    congr 1
    simp
  rw [he] at hh
  norm_num [I] at hh
  exact hh.trans (le_of_eq (by ring))

def spaceDrift (L : Law) (l t : ℝ) (u W : Profile) (p : Point) (w : Word) :=
  ∑ i : Fin 5, drift L l t u p (some i) * partials W (some i :: w) p

def cost (n : ℕ) (B K : ℝ) := K + 5 * B^2 + n * (72 * B^2) + n * B

theorem identity (L : Law) (l t : ℝ) (u W : Profile) (p : Point) (w : Word) (n : ℕ) (d : ℝ) :
    op (matrixAt L l t u p) (drift L l t u p none + n * d) (partials W w) p =
    row L l t u W p w - spaceDrift L l t u W p w -
      (∑ k : Fin w.length, (comm L l t u W p w k - d * partials W (none :: w) p)) +
      ((n:ℝ) - w.length) * d * partials W (none :: w) p := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  let P := ∑ i, ∑ j, principal L l t u i j p * partials W (i :: j :: w) p
  have he : row L l t u W p w = P +
      (drift L l t u p none * partials W (none :: w) p + spaceDrift L l t u W p w) +
        ∑ k : Fin w.length, comm L l t u W p w k := by
    delta row
    rw [Fintype.sum_option (f := fun i => drift L l t u p i * partials W (i :: w) p)]
    rfl
  rw [he]
  change P + (drift L l t u p none + n*d) * partials W (none :: w) p = _
  ring

theorem op_bound (hb : Bounds L l t u p B r d) (hc : Controlled W p n B r R)
    (hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y) (hw : w.length ≤ n)
    (hr : Remainder L l t u W p n K) :
    |op (matrixAt L l t u p) (drift L l t u p none + n * d) (partials W w) p| ≤ cost n B K * R := by
  have hB := zero_le_one.trans hb.big
  have hR := zero_le_one.trans hc.one
  have hl : (w.length : ℝ) ≤ n := by exact_mod_cast hw
  have hx : |spaceDrift L l t u W p w| ≤ 5 * (B^2 * R) := by
    simpa only [spaceDrift,Fintype.card_fin,Nat.cast_ofNat] using
      sum_bound (fun i => mul_bound hb.big (hb.drift_bdd i) (hc.space w hw i))
  have hd : |((n:ℝ) - w.length) * d * partials W (none :: w) p| ≤ n * B * R := by
    rcases hw.eq_or_lt with he|he
    · rw [he,sub_self,zero_mul,zero_mul,abs_zero]
      positivity
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg hb.inward]
    exact mul_le_mul (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) hb.add_bdd hb.inward
      (by positivity)) (hc.low _ he) (abs_nonneg _) (by positivity)
  have hh := sum_bound (comm_bound hb hc hs hw)
  rw [Fintype.card_fin] at hh
  have hw' := hh.trans (mul_le_mul_of_nonneg_right hl (by positivity))
  rw [identity]
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_sub _ _) hd).trans
  apply (add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add
    (hr R hc.one hc.low w hw) hx)) hw') le_rfl).trans
  exact le_of_eq (by unfold cost; ring)

def constant (n : ℕ) (B K : ℝ) := B + (words n).card * (cost n B K)^2

theorem estimate (hb : Bounds L l t u p B r d) (hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y)
    (hr : Remainder L l t u W p n K) : Estimate n (constant n B K) W p := by
  let A := matrixAt L l t u p
  let b := drift L l t u p none + n * d
  have ht : B ≤ constant n B K := le_add_of_nonneg_right (by positivity)
  have hB := zero_le_one.trans hb.big
  have hd : 0 ≤ drift L l t u p none := by
    by_contra! hn
    linarith only [hb.drift_pos,mul_nonpos_of_nonneg_of_nonpos hB hn.le]
  refine ⟨A,b,hb.psd,hb.face,hb.diag.trans ht,?_,?_⟩
  · rw [mul_comm]
    exact hb.drift_pos.trans (mul_le_mul ht
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hb.inward)) hd (hB.trans ht))
  have htot := zero_le_one.trans (total_ge n W p hb.psd)
  have h (w : Word) (hw : w ∈ words n) :
      op A b (partials W w) p ^ 2 ≤ cost n B K ^ 2 * total n W p A := by
    have he := pow_le_pow_left₀ (abs_nonneg _)
      (op_bound hb (control hb W n) hs (mem_words.mp hw) hr) 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt htot] at he
  apply (Finset.sum_le_sum h).trans
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) htot

end Submission.Obl.Clifford__collarJetBounds.RimWeight
