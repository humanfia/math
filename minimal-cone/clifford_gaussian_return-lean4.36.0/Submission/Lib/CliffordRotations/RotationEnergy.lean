import Submission.Lib.CliffordRotations.RotationPoly

/-! # The energy inequality after differentiation

Test against the differentiated unknown itself and move one
derivative onto it. This works also for a nonsymmetric matrix
of coefficients, provided its quadratic form is positive.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular hiding word
open Submission.Lib.CliffordRound (word Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {w f g : Fn k}

theorem mean_mono (hf : smooth f) (hg : smooth g)
    (h : ∀ p ∈ shell k, f p ≤ g p) : mean f ≤ mean g :=
  setIntegral_mono_on (hf.projected.integrableOn_compact band_compact)
    (hg.projected.integrableOn_compact band_compact) band_compact.measurableSet
    (fun _ hp => h _ (proj_mem (lt_of_lt_of_le zero_lt_one hp.1)))

theorem mean_sub (hf : smooth f) (hg : smooth g) : mean (f - g) = mean f - mean g :=
  integral_sub (hf.projected.integrableOn_compact band_compact)
    (hg.projected.integrableOn_compact band_compact)

theorem mean_scale (a : ℝ) (f : Fn k) : mean (a • f) = a * mean f :=
  integral_const_mul a _

theorem smooth_sum {β : Type} [Fintype β] {F : β → Fn k}
    (h : ∀ i, smooth (F i)) : smooth (∑ i, F i) := by
  intro x hx
  rw [show (∑ i, F i) = fun x => ∑ i, F i x from funext fun x => Finset.sum_apply x _ F]
  exact ContDiffAt.sum (fun i _ => h i x hx)

theorem mean_sum {β : Type} [Fintype β] {F : β → Fn k}
    (h : ∀ i, smooth (F i)) : mean (∑ i, F i) = ∑ i, mean (F i) := by
  delta mean
  simp only [Finset.sum_apply]
  exact integral_finsetSum _ fun i _ => (h i).projected.integrableOn_compact band_compact

theorem smooth_sq (hf : smooth f) : smooth (f * f) := smooth_mul hf hf

theorem mean_square (f : Fn k) : mean (f * f) = energy f := by
  delta mean energy
  simp only [Pi.mul_apply,sq]

theorem mean_product_le (hf : smooth f) (hg : smooth g) (R : ℝ) :
    R * mean (f * g) ≤ R^2 * energy f + energy g := by
  rw [← mean_square, ← mean_square, ← mean_scale, ← mean_scale]
  have hu : smooth (R^2 • (f * f)) :=
    fun x hx => contDiffAt_const.smul (smooth_sq hf x hx)
  rw [← mean_add hu (smooth_sq hg)]
  refine mean_mono (fun x hx => contDiffAt_const.smul (smooth_mul hf hg x hx))
    (fun x hx => (hu x hx).add (smooth_sq hg x hx)) (fun x _ => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
  nlinarith [sq_nonneg (R * f x - g x), sq_nonneg (R * f x), sq_nonneg (g x)]

abbrev Coeff (k : ℕ) := Spin k → Spin k → Fn k

def flow (A : Coeff k) (w : Fn k) (i : Spin k) : Fn k := ∑ j, A i j * rot j w

def divOp (A : Coeff k) (w : Fn k) : Fn k := ∑ i, rot i (flow A w i)

def Elliptic (c : ℝ) (A : Coeff k) := ∀ p ∈ shell k, ∀ z : E (Spin k),
  c * ∑ i, (z i)^2 ≤ ∑ i, ∑ j, A i j p * z i * z j

variable {A : Coeff k} {c : ℝ}

theorem flow_smooth (hA : ∀ i j, smooth (A i j)) (hw : smooth w) (i : Spin k) :
    smooth (flow A w i) := smooth_sum (fun j => smooth_mul (hA i j) (hw.rot j))

theorem div_smooth (hA : ∀ i j, smooth (A i j)) (hw : smooth w) : smooth (divOp A w) :=
  smooth_sum (fun i => (flow_smooth hA hw i).rot i)

theorem div_integral (hA : ∀ i j, smooth (A i j)) (hw : smooth w) :
    mean (w * divOp A w) = -mean (∑ i, rot i w * flow A w i) := by
  delta divOp
  rw [Finset.mul_sum,
    mean_sum (fun i => smooth_mul hw ((flow_smooth hA hw i).rot i)),
    mean_sum (fun i => smooth_mul (hw.rot i) (flow_smooth hA hw i)),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp hw (flow_smooth hA hw i) i

theorem coercive (hc : 0 < c) (ha : Elliptic c A) (i : Spin k) (w : Fn k)
    (p : Pt k) (hp : p ∈ shell k) :
    (c • (rot i w * rot i w)) p ≤ (∑ j, rot j w * flow A w j) p := by
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Finset.sum_apply,← sq]
  refine (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => (rot j w p)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hc.le).trans ?_
  refine (ha p hp (fun j => rot j w p)).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [flow,Finset.sum_apply,Pi.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem gain_one (hc : 0 < c) (ha : Elliptic c A) (hA : ∀ i j, smooth (A i j))
    (hw : smooth w) (hf : smooth f) (ht : mean (w * f) = 0) (i : Spin k) :
    c * energy (rot i w) ≤ mean (w * (f - divOp A w)) := by
  rw [mul_sub,mean_sub (smooth_mul hw hf) (smooth_mul hw (div_smooth hA hw)),ht,div_integral hA hw,
    zero_sub,neg_neg,← mean_square,← mean_scale]
  exact mean_mono (fun x hx => contDiffAt_const.smul (smooth_sq (hw.rot i) x hx))
    (smooth_sum fun j => smooth_mul (hw.rot j) (flow_smooth hA hw j)) (coercive hc ha i w)


theorem energy_nonneg (w : Fn k) : 0 ≤ energy w := integral_nonneg fun _ => sq_nonneg _

theorem gain_bound (hc : 0 < c) (ha : Elliptic c A) (hA : ∀ i j, smooth (A i j))
    (hw : smooth w) (hf : smooth f) (ht : mean (w * f) = 0) (i : Spin k)
    {R B D : ℝ} (hr : 0 < R) (hb : energy w ≤ B)
    (hd : energy (f - divOp A w) ≤ D * R^2) :
    energy (rot i w) ≤ (B+D)/c * R := by
  have hs : smooth (f - divOp A w) := fun p hp => (hf p hp).sub (div_smooth hA hw p hp)
  have h := (mul_le_mul_of_nonneg_left (gain_one hc ha hA hw hf ht i) hr.le).trans
    (mean_product_le hw hs R)
  apply le_of_mul_le_mul_left _ (mul_pos hr hc)
  calc
    _ = R * (c * energy (rot i w)) := mul_assoc _ _ _
    _ ≤ R^2 * B + D * R^2 := h.trans (add_le_add
      (mul_le_mul_of_nonneg_left hb (sq_nonneg R)) hd)
    _ = _ := by field_simp

variable {α : Type*}

def Within (m : ℕ) (R : α → ℝ) (u : α → Fn k) : Prop :=
  ∃ C : ℝ, ∀ x, ∀ I : List (Spin k), I.length ≤ m → energy (word I (u x)) ≤ C * (R x)^2

def Remainder (m : ℕ) (R : α → ℝ) (u F : α → Fn k) (a : α → Coeff k) : Prop :=
  ∀ I : List (Spin k), I.length ≤ m → ∃ D : ℝ, ∀ x,
    energy (word I (F x) - divOp (a x) (word I (u x))) ≤ D * (R x)^2

theorem uniform_words {m : ℕ} {G : List (Spin k) → α → ℝ} {R : α → ℝ}
    (h : ∀ I, I.length ≤ m → ∃ C : ℝ, ∀ x, G I x ≤ C * (R x)^2) :
    ∃ C : ℝ, ∀ I, I.length ≤ m → ∀ x, G I x ≤ C * (R x)^2 := by
  let S := {I : List (Spin k) | I.length ≤ m}
  have hs : S.Finite := List.finite_length_le _ _
  choose B hB using (fun I : S => h I I.property)
  have := hs.fintype
  obtain ⟨C,hC⟩ := (Set.finite_range B).bddAbove
  refine ⟨C,fun I hI x => ?_⟩
  exact (hB ⟨I,hI⟩ x).trans
    (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self _)) (sq_nonneg _))

/-- Choose a scale dominating all energies up to a given order, and attained
up to the additive constant at one word. -/
theorem scale_words (u : α → Fn k) (m : ℕ) :
    ∃ R : α → ℝ, (∀ x, 1 ≤ R x) ∧ Within m R u ∧
      ∀ x, ∃ I : List (Spin k), I.length ≤ m ∧ (R x)^2 = 1 + energy (word I (u x)) := by
  let S := (List.finite_length_le (Spin k) m).toFinset
  have hs (I : List (Spin k)) : I ∈ S ↔ I.length ≤ m := by simp [S]
  have hne : S.Nonempty := ⟨[],(hs _).mpr (Nat.zero_le _)⟩
  choose J hJ hmax using (fun x => S.exists_max_image (fun I => energy (word I (u x))) hne)
  let R (x : α) := Real.sqrt (1 + energy (word (J x) (u x)))
  have hr (x : α) : (R x)^2 = 1 + energy (word (J x) (u x)) :=
    Real.sq_sqrt (add_nonneg zero_le_one (energy_nonneg _))
  refine ⟨R, fun x => ?_, ⟨1, fun x I hi => ?_⟩,
    fun x => ⟨J x,(hs _).mp (hJ x),hr x⟩⟩
  · exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (energy_nonneg _))
  · rw [one_mul,hr]
    exact (hmax x I ((hs _).mpr hi)).trans (le_add_of_nonneg_left zero_le_one)


variable {u F : α → Fn k} {a : α → Coeff k} {m : ℕ}

/-- To gain a full derivative it suffices to control the terms left
over from conversion to divergence form on the scale of that derivative. -/
theorem gain_order (hc : 0 < c) (ha : ∀ x, Elliptic c (a x))
    (hs : ∀ x i j, smooth (a x i j)) (hu : ∀ x, smooth (u x)) (hf : ∀ x, smooth (F x))
    (ht : ∀ x I, mean (word I (u x) * word I (F x)) = 0)
    (hb : Within m 1 u)
    (he : ∀ R : α → ℝ, (∀ x, 1 ≤ R x) → Within (m+1) R u → Remainder m R u F a) :
    Within (m+1) 1 u := by
  obtain ⟨R,hR,hfull,hmax⟩ := scale_words u (m+1)
  obtain ⟨B,hB⟩ := hb
  simp only [Pi.one_apply,one_pow,mul_one] at hB
  obtain ⟨D,hD⟩ := uniform_words
    (G := fun I x => energy (word I (F x) - divOp (a x) (word I (u x))))
    (he R hR hfull)
  let C := max |B| ((B+D)/c)
  have hC : 0 ≤ C := (abs_nonneg B).trans (le_max_left _ _)
  have hg (x : α) (I : List (Spin k)) (hI : I.length ≤ m+1) :
      energy (word I (u x)) ≤ C * R x := by
    cases I with
    | nil =>
      have h : energy (word [] (u x)) ≤ C := (hB x [] (Nat.zero_le m)).trans ((le_abs_self B).trans (le_max_left _ _))
      exact h.trans (le_mul_of_one_le_right hC (hR x))
    | cons i I =>
      have hi : I.length ≤ m := Nat.le_of_succ_le_succ hI
      have hr := lt_of_lt_of_le zero_lt_one (hR x)
      exact (gain_bound hc (ha x) (hs x) (smooth_word (hu x) I) (smooth_word (hf x) I)
        (ht x I) i hr (hB x I hi) (hD I hi x)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)
  refine ⟨C * (1+C), fun x I hI => ?_⟩
  obtain ⟨J,hJ,heq⟩ := hmax x
  have hr : R x ≤ 1 + C := by
    apply le_of_mul_le_mul_right _ (lt_of_lt_of_le zero_lt_one (hR x))
    rw [← sq,heq,add_mul,one_mul]
    exact add_le_add (hR x) (hg x J hJ)
  simp only [Pi.one_apply,one_pow,mul_one]
  exact (hg x I hI).trans (mul_le_mul_of_nonneg_left hr hC)

theorem within_unit (hb : ∀ x, UnitBall (u x)) : Within (2*k+20) 1 u := by
  refine ⟨mean (1 : Fn k),fun x I hI => ?_⟩
  rw [← mean_square,Pi.one_apply,one_pow,mul_one]
  refine mean_mono (smooth_sq (smooth_word (hb x).1 I)) (fun _ _ => contDiffAt_const)
    (fun p hp => ?_)
  have h := (hb x).2.2 I hI p hp
  rw [Pi.mul_apply,Pi.one_apply]
  nlinarith [sq_abs (word I (u x) p), abs_nonneg (word I (u x) p)]

theorem Within.mono {R : α → ℝ} {n : ℕ} (h : Within m R u) (hn : n ≤ m) :
    Within n R u := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x I hi => hC x I (hi.trans hn)⟩

/-- Abstract Galerkin energy estimate for a family of projected fields.
The degree of the test space may vary with the member of the family. -/
theorem energy_of_remainder (hc : 0 < c) (ha : ∀ x, Elliptic c (a x))
    (hs : ∀ x i j, smooth (a x i j)) (hb : ∀ x, UnitBall (u x))
    (hf : ∀ x, smooth (F x))
    (ht : ∀ x, ∃ n, PolynomialTrace n (u x) ∧ Orthogonal n (F x))
    (he : ∀ m, 2*k+20 ≤ m → Within m 1 u →
      ∀ R : α → ℝ, (∀ x, 1 ≤ R x) → Within (m+1) R u → Remainder m R u F a) :
    ∃ M : ℕ → ℝ, ∀ x, Energy M (u x) := by
  have hh (x : α) (I : List (Spin k)) : mean (word I (u x) * word I (F x)) = 0 := by
    obtain ⟨n,hp,ho⟩ := ht x
    exact test_word (hb x).1 hp (hf x) ho I I
  have step (j : ℕ) : Within j 1 u := by
    induction j with
    | zero => exact (within_unit hb).mono (Nat.zero_le _)
    | succ j ih =>
      rcases le_or_gt (2*k+20) j with hj | hj
      · exact gain_order hc ha hs (fun x => (hb x).1) hf hh ih (he j hj ih)
      · exact (within_unit hb).mono hj
  choose M hM using step
  refine ⟨M,fun x I => ?_⟩
  simpa using hM I.length x I le_rfl

end Submission.Lib.CliffordRotations
