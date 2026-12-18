import Submission.Lib.CliffordRotations.RotationBounds

/-! # Commuting the principal part with rotations

The bracket of two rotation fields is a constant linear combination
of rotation fields. Thus a commutator loses one derivative relative
to the original composition, including at every subsequent order.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular hiding word
open Submission.Lib.CliffordRound (word Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {α : Type*}
open Submission.Lib.CliffordRound (Index)
variable {w v : Fn k} {p : Pt k}

theorem axis_comm (i j : Index k) : basisDir i j = basisDir j i := by
  delta basisDir axis
  simp [Pi.single_apply,eq_comm]

theorem turn_comm (i j : Spin k) (x : Pt k) :
    turn j (turn i x) - turn i (turn j x) =
      basisDir i.2 j.1 • turn (i.1,j.2) x - basisDir i.1 j.1 • turn (i.2,j.2) x -
      basisDir i.2 j.2 • turn (i.1,j.1) x + basisDir i.1 j.2 • turn (i.2,j.1) x := by
  ext r
  delta turn
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  rw [axis_comm j.1 i.2,axis_comm j.2 i.2,axis_comm j.1 i.1,axis_comm j.2 i.1]
  ring

theorem rotation_twice (hw : smooth w) (i j : Spin k) (hp : p ∈ shell k) :
    rot i (rot j w) p =
      fderiv ℝ w p (turn j (turn i p)) +
      fderiv ℝ (fderiv ℝ w) p (turn i p) (turn j p) := by
  have ht := ((hasFDerivAt_apply (𝕜 := ℝ) j.1 p).smul_const (basisDir j.2)).fun_sub
    ((hasFDerivAt_apply (𝕜 := ℝ) j.2 p).smul_const (basisDir j.1))
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ w) p := (hw p hp).fderiv_right (by simp)
  have h := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply ht
  delta rot
  rw [show fderiv ℝ (fun x => fderiv ℝ w x (turn j x)) p = _ from h.fderiv]
  rfl

theorem rot_comm (hw : smooth w) (i j : Spin k) (hp : p ∈ shell k) :
    rot i (rot j w) p - rot j (rot i w) p =
      basisDir i.2 j.1 * rot (i.1,j.2) w p - basisDir i.1 j.1 * rot (i.2,j.2) w p -
      basisDir i.2 j.2 * rot (i.1,j.1) w p + basisDir i.1 j.2 * rot (i.2,j.1) w p := by
  rw [rotation_twice hw i j hp,rotation_twice hw j i hp,
    (hw p hp).isSymmSndFDerivAt (by simp) (turn i p) (turn j p), add_sub_add_right_eq_sub,
    ← map_sub,turn_comm,map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul]
  rfl

theorem rot_sub (hw : smooth w) (hv : smooth v) (i : Spin k) (hp : p ∈ shell k) :
    rot i (w-v) p = rot i w p - rot i v p := by
  delta rot
  rw [fderiv_sub ((hw p hp).differentiableAt (by simp)) ((hv p hp).differentiableAt (by simp))]
  rfl

theorem rot_sum {β : Type} [Fintype β] {g : β → Fn k} (hg : ∀ i, smooth (g i))
    (i : Spin k) (hp : p ∈ shell k) : rot i (∑ j, g j) p = ∑ j, rot i (g j) p := by
  delta rot
  rw [fderiv_sum (fun j _ => (hg j p hp).differentiableAt (by simp)), sum_apply]


/-- Estimates with initial derivative count d, stable under further rotations. -/
def Tame (S : Scale k α) (d : ℕ) (f : α → Fn k) := ∀ n, Jets S n d f

variable {S : Scale k α} {f g : α → Fn k} {a b d : ℕ}

theorem Tame.base (hf : Tame S d f) : Bound S d f := (hf 0).base

theorem Tame.raise (hf : Tame S a f) (h : a ≤ d) : Tame S d f :=
  fun n => (hf n).raise h

theorem Tame.congr (hf : Tame S a f) (hg : ∀ x, smooth (g x))
    (he : ∀ x p, p ∈ shell k → f x p = g x p) : Tame S a g :=
  fun n => (hf n).congr hg he

theorem Tame.diff (hf : Tame S a f) (i : Spin k) : Tame S (a+1) (spin i f) :=
  fun n => (hf (n+1)).spin i

theorem Tame.add (hf : Tame S d f) (hg : Tame S d g) : Tame S d (f+g) :=
  fun n => (hf n).add (hg n)

theorem Tame.sub (hf : Tame S d f) (hg : Tame S d g) : Tame S d (f-g) :=
  fun n => (hf n).sub (hg n)

theorem Tame.smul (hf : Tame S d f) (t : ℝ) : Tame S d (t • f) :=
  fun n => (hf n).smul t

theorem Tame.mul (hf : Tame S a f) (hg : Tame S b g) (ha : a ≤ d) (hb : b ≤ d)
    (hab : a+b ≤ d+2) : Tame S d (f*g) :=
  fun n => (hf n).mul (hg n) ha hb hab

theorem Tame.sum {β : Type} [Fintype β] {F : β → α → Fn k}
    (h : ∀ i, Tame S d (F i)) : Tame S d (∑ i, F i) :=
  fun n => Jets.sum _ (fun i => h i n)

theorem Tame.word (hf : Tame S 0 f) (I : List (Spin k)) :
    Tame S I.length (fun x => word I (f x)) := by
  induction I with
  | nil => exact hf
  | cons i I ih => exact ih.diff i

theorem smooth_sub (hw : smooth w) (hv : smooth v) : smooth (w-v) :=
  fun x hx => (hw x hx).sub (hv x hx)

theorem Tame.comm (hf : Tame S d f) (i j : Spin k) :
    Tame S (d+1) (spin i (spin j f) - spin j (spin i f)) := by
  have h :=
    ((((hf.diff (i.1,j.2)).smul (basisDir i.2 j.1)).sub
        ((hf.diff (i.2,j.2)).smul (basisDir i.1 j.1))).sub
        ((hf.diff (i.1,j.1)).smul (basisDir i.2 j.2))).add
        ((hf.diff (i.2,j.1)).smul (basisDir i.1 j.2))
  exact h.congr (fun x => smooth_sub (((hf.base.sm x).rot j).rot i)
    (((hf.base.sm x).rot i).rot j)) (fun x _ hp => (rot_comm (hf.base.sm x) i j hp).symm)

theorem Tame.comm_two (hf : Tame S d f) (l i j : Spin k) :
    Tame S (d+2) (spin l (spin i (spin j f)) - spin i (spin j (spin l f))) := by
  have h := ((hf.diff j).comm l i).add ((hf.comm l j).diff i)
  refine h.congr (fun x => smooth_sub ((((hf.base.sm x).rot j).rot i).rot l)
    ((((hf.base.sm x).rot l).rot j).rot i)) ?_
  intro x p hp
  simp only [spin,Pi.sub_apply,Pi.add_apply]
  rw [rot_sub (((hf.base.sm x).rot j).rot l) (((hf.base.sm x).rot l).rot j) i hp]
  ring


def principal (A : Coeff k) (w : Fn k) : Fn k :=
  ∑ i, ∑ j, A i j * rot i (rot j w)

variable {A : Coeff k}

theorem principal_sm (ha : ∀ i j, smooth (A i j)) (hw : smooth w) :
    smooth (principal A w) :=
  smooth_sum fun i => smooth_sum fun j => smooth_mul (ha i j) ((hw.rot j).rot i)

theorem rot_principal (ha : ∀ i j, smooth (A i j)) (hw : smooth w)
    (l : Spin k) (hp : p ∈ shell k) :
    rot l (principal A w) p = ∑ i, ∑ j,
      (A i j p * rot l (rot i (rot j w)) p + rot l (A i j) p * rot i (rot j w) p) := by
  have hs i j := smooth_mul (ha i j) ((hw.rot j).rot i)
  rw [principal,rot_sum (fun i => smooth_sum (hs i)) l hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rot_sum (hs i) l hp]
  exact Finset.sum_congr rfl fun j _ => rot_mul (ha i j) ((hw.rot j).rot i) l hp

theorem div_formula (ha : ∀ i j, smooth (A i j)) (hw : smooth w) (hp : p ∈ shell k) :
    divOp A w p = ∑ i, ∑ j,
      (A i j p * rot i (rot j w) p + rot i (A i j) p * rot j w p) := by
  rw [divOp,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [flow,rot_sum (fun j => smooth_mul (ha i j) (hw.rot j)) i hp]
  exact Finset.sum_congr rfl fun j _ => rot_mul (ha i j) (hw.rot j) i hp

variable {M : α → Coeff k} {u F : α → Fn k}

theorem principal_comm (ha : ∀ i j, Tame S 1 (fun x => M x i j))
    (hu : Tame S d u) (l : Spin k) :
    Tame S (d+2) (fun x => rot l (principal (M x) (u x)) - principal (M x) (rot l (u x))) := by
  have hs (x : α) (i j : Spin k) := (ha i j).base.sm x
  have ht (i j : Spin k) :=
    ((ha i j).mul (hu.comm_two l i j) (d := d+2) (by omega) le_rfl (by omega)).add
      (((ha i j).diff l).mul ((hu.diff j).diff i) (by omega) le_rfl (by omega))
  refine (Tame.sum fun i => Tame.sum (ht i)).congr (fun x =>
    smooth_sub ((principal_sm (hs x) (hu.base.sm x)).rot l)
      (principal_sm (hs x) ((hu.base.sm x).rot l))) ?_
  intro x p hp
  simp only [Pi.sub_apply,rot_principal (hs x) (hu.base.sm x) l hp]
  simp only [principal,spin,Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem principal_div (ha : ∀ i j, Tame S 1 (fun x => M x i j))
    (hu : Tame S d u) :
    Tame S (max 2 (d+1)) (fun x => divOp (M x) (u x) - principal (M x) (u x)) := by
  have hs (x : α) (i j : Spin k) := (ha i j).base.sm x
  have ht (i j : Spin k) :=
    ((ha i j).diff i).mul (hu.diff j) (d := max 2 (d+1)) (by omega) (by omega) (by omega)
  refine (Tame.sum fun i => Tame.sum (ht i)).congr (fun x =>
    smooth_sub (div_smooth (hs x) (hu.base.sm x)) (principal_sm (hs x) (hu.base.sm x))) ?_
  intro x p hp
  simp only [Pi.sub_apply,div_formula (hs x) (hu.base.sm x) hp]
  simp only [principal,spin,Finset.sum_apply,Pi.mul_apply,← Finset.sum_sub_distrib,add_sub_cancel_left]


theorem word_error (ha : ∀ i j, Tame S 1 (fun x => M x i j))
    (hu : Tame S 0 u) (hf : ∀ x, smooth (F x))
    (hb : Tame S 1 (fun x => F x - principal (M x) (u x))) (I : List (Spin k)) :
    Tame S (I.length+1) (fun x => word I (F x) - principal (M x) (word I (u x))) := by
  have hs (x : α) (i j : Spin k) := (ha i j).base.sm x
  induction I with
  | nil => exact hb
  | cons l I ih =>
    have hw x := smooth_word (hu.base.sm x) I
    refine ((ih.diff l).add (principal_comm ha (hu.word I) l)).congr (fun x =>
      smooth_sub ((smooth_word (hf x) I).rot l) (principal_sm (hs x) ((hw x).rot l))) ?_
    intro x p hp
    change rot l (word I (F x) - principal (M x) (word I (u x))) p +
        (rot l (principal (M x) (word I (u x))) p - principal (M x) (rot l (word I (u x))) p) =
      rot l (word I (F x)) p - principal (M x) (rot l (word I (u x))) p
    rw [rot_sub (smooth_word (hf x) I) (principal_sm (hs x) (hw x)) l hp]
    ring

theorem tame_remainder (ha : ∀ i j, Tame S 1 (fun x => M x i j))
    (hu : Tame S 0 u) (hf : ∀ x, smooth (F x))
    (hb : Tame S 1 (fun x => F x - principal (M x) (u x))) :
    Remainder S.m S.R u F M := by
  intro I hI
  have h₁ := word_error ha hu hf hb I
  have h₂ := principal_div ha (hu.word I)
  have he := ((h₁.raise (le_max_right 2 _)).sub h₂).base.high
    (show max 2 (I.length+1) ≤ S.m+1 by have := S.order; omega)
  obtain ⟨C,hC⟩ := he
  refine ⟨C,fun x => ?_⟩
  simpa only [Pi.sub_apply,sub_sub_sub_cancel_right] using hC x

/-- All-order bounds for quasilinear equations from estimates on the
coefficients and on the lower-order term. Each may depend on first jets. -/
theorem energy_of_tame {c : ℝ} (hc : 0 < c) (ha : ∀ x, Elliptic c (M x))
    (hb : ∀ x, UnitBall (u x)) (hf : ∀ x, smooth (F x))
    (ht : ∀ x, ∃ n, PolynomialTrace n (u x) ∧ Orthogonal n (F x))
    (he : ∀ S : Scale k α, Tame S 0 u →
      (∀ i j, Tame S 1 (fun x => M x i j)) ∧
      Tame S 1 (fun x => F x - principal (M x) (u x))) :
    ∃ B : ℕ → ℝ, ∀ x, Energy B (u x) := by
  have hsm (x : α) := (hb x).1
  obtain ⟨R,hR,hR',_⟩ := scale_words u (2*k+20+1)
  let S : Scale k α := ⟨2*k+20,R,le_rfl,hR⟩
  have h0 : Tame S 0 u := fun _ => Jets.of_within hsm (within_unit hb) hR'
  have hs x i j := ((he S h0).1 i j).base.sm x
  refine energy_of_remainder hc ha hs hb hf ht ?_
  intro m hm hw T hT hv
  let S' : Scale k α := ⟨m,T,hm,hT⟩
  have h1 : Tame S' 0 u := fun _ => Jets.of_within hsm hw hv
  exact tame_remainder (he S' h1).1 h1 hf (he S' h1).2

end Submission.Lib.CliffordRotations
