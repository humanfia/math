import Submission.Lib.CliffordRotations.RotationEnergy

/-! # Rotational estimates with derivative counts

At most one factor in a differentiated product needs an integral
estimate. Place every other factor in the sup norm, using the
available energies at strictly lower orders and the Sobolev bound.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular hiding word
open Submission.Lib.CliffordRound (word Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {α : Type*}

structure Scale (k : ℕ) (α : Type*) where
  m : ℕ
  R : α → ℝ
  order : 2*k+20 ≤ m
  one_le : ∀ x, 1 ≤ R x

def Sup (f : α → Fn k) := ∃ C : ℝ, ∀ x p, p ∈ shell k → |f x p| ≤ C

def L2 (S : Scale k α) (f : α → Fn k) :=
  ∃ C : ℝ, ∀ x, energy (f x) ≤ C * (S.R x)^2

structure Bound (S : Scale k α) (d : ℕ) (f : α → Fn k) : Prop where
  sm : ∀ x, smooth (f x)
  low : d + (k + 4) ≤ S.m → Sup f
  high : d ≤ S.m + 1 → L2 S f

variable {S : Scale k α} {f g : α → Fn k} {a b d : ℕ}

theorem Scale.pos (S : Scale k α) (x : α) : 0 < S.R x :=
  lt_of_lt_of_le zero_lt_one (S.one_le x)

theorem Sup.l2 (h : Sup f) (hs : ∀ x, smooth (f x)) (S : Scale k α) : L2 S f := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C^2 * energy (1 : Fn k),fun x => ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_right
    (mul_nonneg (sq_nonneg C) (energy_nonneg _)) (one_le_pow₀ (S.one_le x)))
  rw [← mean_square, ← mean_square, ← mean_scale]
  refine mean_mono (smooth_sq (hs x)) (fun _ _ => contDiffAt_const.smul
    (smooth_sq (f := (1 : Fn k)) (fun _ _ => contDiffAt_const) _ ‹_›)) ?_
  intro p hp
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Pi.one_apply,mul_one]
  rw [← sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x p hp) _

theorem Sup.add (h : Sup f) (h' : Sup g) : Sup (f+g) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  exact ⟨C+D,fun x p hp => (abs_add_le _ _).trans (add_le_add (hC x p hp) (hD x p hp))⟩

theorem Sup.mul (h : Sup f) (h' : Sup g) : Sup (f*g) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨C*D,fun x p hp => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul]
  exact mul_le_mul (hC x p hp) (hD x p hp) (abs_nonneg _) ((abs_nonneg _).trans (hC x p hp))

theorem L2.add (h : L2 S f) (h' : L2 S g) (hf : ∀ x, smooth (f x))
    (hg : ∀ x, smooth (g x)) : L2 S (f+g) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨2*(C+D),fun x => ?_⟩
  rw [mul_assoc,add_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add (hC x) (hD x)) (by norm_num : (0:ℝ) ≤ 2))
  rw [← mean_square,← mean_square,← mean_square,← mean_add (smooth_sq (hf x)) (smooth_sq (hg x)),
    ← mean_scale]
  refine mean_mono (smooth_sq (fun p hp => (hf x p hp).add (hg x p hp)))
    (fun p hp => contDiffAt_const.smul ((smooth_sq (hf x) p hp).add (smooth_sq (hg x) p hp))) ?_
  intro p _
  simp only [Pi.smul_apply,Pi.mul_apply,Pi.add_apply,smul_eq_mul]
  nlinarith [sq_nonneg (f x p - g x p)]

theorem L2.mul (h : L2 S f) (h' : Sup g) (hf : ∀ x, smooth (f x))
    (hg : ∀ x, smooth (g x)) : L2 S (f*g) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  refine ⟨D^2*C,fun x => ?_⟩
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC x) (sq_nonneg D))
  rw [← mean_square,← mean_square,← mean_scale]
  refine mean_mono (smooth_sq (smooth_mul (hf x) (hg x)))
    (fun p hp => contDiffAt_const.smul (smooth_sq (hf x) p hp)) ?_
  intro p hp
  simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,← sq]
  rw [mul_pow,mul_comm _ (g x p ^ 2),← sq_abs (g x p)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hD x p hp) _) (sq_nonneg _)


theorem Bound.of_sup (hs : ∀ x, smooth (f x)) (h : Sup f) : Bound S d f :=
  ⟨hs,fun _ => h,fun _ => h.l2 hs S⟩

theorem Bound.mono (hf : Bound S a f) (h : a ≤ d) : Bound S d f :=
  ⟨hf.sm,fun e => hf.low (by omega),fun e => hf.high (by omega)⟩

theorem Bound.congr (hf : Bound S a f) (hg : ∀ x, smooth (g x))
    (he : ∀ x p, p ∈ shell k → f x p = g x p) : Bound S a g := by
  refine ⟨hg,fun h => ?_,fun h => ?_⟩
  · obtain ⟨C,hC⟩ := hf.low h
    exact ⟨C,fun x p hp => by rw [← he x p hp]; exact hC x p hp⟩
  · obtain ⟨C,hC⟩ := hf.high h
    refine ⟨C,fun x => Eq.trans_le ?_ (hC x)⟩
    rw [← mean_square,← mean_square]
    apply mean_congr
    intro p hp
    simp only [Pi.mul_apply,he x p hp]

theorem Bound.add (hf : Bound S d f) (hg : Bound S d g) : Bound S d (f+g) :=
  ⟨fun x p hp => (hf.sm x p hp).add (hg.sm x p hp),
    fun h => (hf.low h).add (hg.low h),fun h => (hf.high h).add (hg.high h) hf.sm hg.sm⟩

theorem Bound.mul (hf : Bound S a f) (hg : Bound S b g) (ha : a ≤ d)
    (hb : b ≤ d) (hab : a+b ≤ d+2) : Bound S d (f*g) := by
  refine ⟨fun x => smooth_mul (hf.sm x) (hg.sm x),
    fun h => ((hf.mono ha).low h).mul ((hg.mono hb).low h), fun h => ?_⟩
  have hm := S.order
  by_cases hlow : b + (k+4) ≤ S.m
  · exact ((hf.mono ha).high h).mul (hg.low hlow) hf.sm hg.sm
  · rw [mul_comm]
    exact ((hg.mono hb).high h).mul (hf.low (by omega)) hg.sm hf.sm

theorem word_append (I J : List (Spin k)) (u : Fn k) :
    word (I ++ J) u = word I (word J u) := by
  induction I with
  | nil => rfl
  | cons i I ih => exact congrArg (rot i) ih

theorem within_low {m : ℕ} (hu : ∀ x, smooth (f x)) (hb : Within m 1 f)
    (I : List (Spin k)) (hi : I.length + (k+4) ≤ m) :
    Sup (fun x => word I (f x)) := by
  obtain ⟨B,hB⟩ := hb
  simp only [Pi.one_apply,one_pow,mul_one] at hB
  obtain ⟨C,hC⟩ := sobolev (Submission.Lib.CliffordRound.Index k) B
  refine ⟨C,fun x p hp => hC _ ⟨smooth_word (hu x) I,fun J hJ => ?_⟩ p hp⟩
  change energy (word J (word I (f x))) ≤ B
  rw [← word_append]
  simp only [Submission.Lib.CliffordRound.Index,Fintype.card_sum,Fintype.card_fin] at hJ
  exact hB x _ (by rw [List.length_append]; omega)

theorem bound_word (hu : ∀ x, smooth (f x)) (hb : Within S.m 1 f)
    (ht : Within (S.m + 1) S.R f) (I : List (Spin k)) :
    Bound S I.length (fun x => word I (f x)) := by
  refine ⟨fun x => smooth_word (hu x) I,within_low hu hb I,fun h => ?_⟩
  obtain ⟨C,hC⟩ := ht
  exact ⟨C,fun x => hC x I h⟩


def spin (i : Spin k) (f : α → Fn k) : α → Fn k := fun x => rot i (f x)

def Jets (S : Scale k α) (n d : ℕ) (f : α → Fn k) : Prop :=
  ∀ I : List (Spin k), I.length ≤ n →
    Bound S (d + I.length) (fun x => word I (f x))

variable {n : ℕ}

theorem Jets.base (h : Jets S n d f) : Bound S d f := h [] (Nat.zero_le n)

theorem Jets.weaken (h : Jets S n d f) {l : ℕ} (hl : l ≤ n) : Jets S l d f :=
  fun I hi => h I (hi.trans hl)

theorem Jets.raise (h : Jets S n a f) (ha : a ≤ d) : Jets S n d f :=
  fun I hi => (h I hi).mono (Nat.add_le_add_right ha _)

theorem word_last (I : List (Spin k)) (j : Spin k) (u : Fn k) :
    word (I ++ [j]) u = word I (rot j u) := word_snoc I j

theorem Jets.spin (h : Jets S (n+1) d f) (i : Spin k) :
    Jets S n (d+1) (CliffordRotations.spin i f) := by
  intro I hi
  have hz := h (I++[i]) (by simpa)
  simp only [List.length_append,List.length_cons,List.length_nil,word_last] at hz
  exact hz.mono (by omega)

theorem Jets.zero_order (h : Bound S d f) : Jets S 0 d f := by
  intro I hi
  have : I = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hi)
  subst I
  exact h

theorem Jets.step (h : Bound S d f) (hs : ∀ i, Jets S n (d+1) (CliffordRotations.spin i f)) :
    Jets S (n+1) d f := by
  intro I hi
  cases I using List.reverseRecOn with
  | nil => exact h
  | append_singleton I i =>
    simp only [List.length_append,List.length_cons,List.length_nil,word_last] at hi ⊢
    exact (hs i I (by omega)).mono (by omega)

theorem word_congr {u v : Fn k} (hu : smooth u) (hv : smooth v)
    (he : ∀ p ∈ shell k, u p = v p) (I : List (Spin k)) :
    ∀ p ∈ shell k, word I u p = word I v p := by
  induction I with
  | nil => exact he
  | cons i I ih =>
    exact fun _ hp => rot_congr (smooth_word hu I) (smooth_word hv I) ih i hp

theorem Jets.congr (hf : Jets S n d f) (hg : ∀ x, smooth (g x))
    (he : ∀ x p, p ∈ shell k → f x p = g x p) : Jets S n d g :=
  fun I hi => (hf I hi).congr (fun x => smooth_word (hg x) I)
    (fun x => word_congr (hf.base.sm x) (hg x) (he x) I)

theorem rot_add {u v : Fn k} (hu : smooth u) (hv : smooth v)
    (i : Spin k) {p : Pt k} (hp : p ∈ shell k) :
    rot i (u + v) p = rot i u p + rot i v p := by
  delta rot
  rw [fderiv_add ((hu p hp).differentiableAt (by simp)) ((hv p hp).differentiableAt (by simp))]
  rfl

theorem Jets.add (hf : Jets S n d f) (hg : Jets S n d g) : Jets S n d (f+g) := by
  induction n generalizing f g d with
  | zero => exact Jets.zero_order (hf.base.add hg.base)
  | succ n ih =>
    refine Jets.step (hf.base.add hg.base) fun i => ?_
    refine (ih (hf.spin i) (hg.spin i)).congr (fun x => ((hf.base.add hg.base).sm x).rot i) ?_
    exact fun x _ hp => (rot_add (hf.base.sm x) (hg.base.sm x) i hp).symm

theorem Jets.mul (hf : Jets S n a f) (hg : Jets S n b g) (ha : a ≤ d) (hb : b ≤ d)
    (hab : a+b ≤ d+2) : Jets S n d (f*g) := by
  induction n generalizing f g a b d with
  | zero => exact Jets.zero_order (hf.base.mul hg.base ha hb hab)
  | succ n ih =>
    refine Jets.step (hf.base.mul hg.base ha hb hab) fun i => ?_
    have he := ih (d := d+1) (hf.weaken (Nat.le_succ n)) (hg.spin i)
      (by omega) (by omega) (by omega)
    have he' := ih (d := d+1) (hf.spin i) (hg.weaken (Nat.le_succ n))
      (by omega) (by omega) (by omega)
    refine (he.add he').congr (fun x => (smooth_mul (hf.base.sm x) (hg.base.sm x)).rot i) ?_
    exact fun x _ hp => (rot_mul (hf.base.sm x) (hg.base.sm x) i hp).symm


theorem Jets.const (S : Scale k α) (n d : ℕ) (c : ℝ) :
    Jets S n d (fun _ _ => c) := by
  induction n generalizing d c with
  | zero =>
    exact Jets.zero_order (Bound.of_sup (fun _ _ _ => contDiffAt_const)
      ⟨|c|,fun _ _ _ => le_rfl⟩)
  | succ n ih =>
    refine Jets.step (Bound.of_sup (fun _ _ _ => contDiffAt_const)
      ⟨|c|,fun _ _ _ => le_rfl⟩) fun i => ?_
    have he : CliffordRotations.spin i (fun _ : α => fun _ : Pt k => c) = 0 := by
      funext x p
      delta CliffordRotations.spin rot
      simp
    rw [he]
    exact ih _ 0

theorem Jets.smul (hf : Jets S n d f) (c : ℝ) : Jets S n d (c • f) :=
  (Jets.const S n 0 c).mul hf (Nat.zero_le _) le_rfl (by omega)

theorem Jets.sub (hf : Jets S n d f) (hg : Jets S n d g) : Jets S n d (f-g) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ g]
  exact hf.add (hg.smul _)

theorem Jets.sum {β : Type} {F : β → α → Fn k} (s : Finset β)
    (h : ∀ i, Jets S n d (F i)) : Jets S n d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact Jets.const S n d 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem Jets.of_within (hu : ∀ x, smooth (f x)) (hb : Within S.m 1 f)
    (ht : Within (S.m+1) S.R f) : Jets S n 0 f := by
  intro I _
  rw [zero_add]
  exact bound_word hu hb ht I

end Submission.Lib.CliffordRotations
