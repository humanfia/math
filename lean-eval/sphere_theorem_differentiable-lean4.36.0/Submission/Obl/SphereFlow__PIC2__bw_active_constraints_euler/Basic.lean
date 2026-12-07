import Submission.Obl.SphereFlow__PIC2__strict_pic2_margin

namespace Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

open Submission.Obl.SphereFlow__PIC2__shifted_pinching_remainder
open Submission.Obl.SphereFlow__PIC2__strict_pic2_margin
open scoped BigOperators

noncomputable section

abbrev Tensor (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Frame (n : ℕ) := Fin 4 → Vec n

variable {n : ℕ}

/-- The literal four-index test in the frozen statement. -/
def test (R : Tensor n) (e : Frame n) (x y : ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l) +
  x ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l) +
  y ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l) +
  x ^ 2 * y ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l) -
  2 * x * y * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)

def PIC (R : Tensor n) : Prop := Algebraic R ∧
  ∀ e : Frame n, IsFrame e → ∀ x y : ℝ,
    x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ test R e x y

lemma test_eq (R : Tensor n) (e : Frame n) (x y : ℝ) :
    test R e x y = SphereFlow__PIC2__strict_pic2_margin.test R e x y := by
  simp only [test, SphereFlow__PIC2__strict_pic2_margin.test, form_apply]

lemma continuous_test (n : ℕ) :
    Continuous (fun q : (Tensor n × Frame n) × (ℝ × ℝ) =>
      test q.1.1 q.1.2 q.2.1 q.2.2) := by
  simpa only [test_eq] using SphereFlow__PIC2__strict_pic2_margin.continuous_test n

def ric (R : Tensor n) (i j : Fin n) : ℝ := ∑ k, R i k j k

def scal (R : Tensor n) : ℝ := ∑ i, ∑ j, R i j i j

def reaction (R : Tensor n) : Tensor n := fun i j k l =>
  ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q -
    2 * R i p l q * R j p k q)

def b (s : ℝ) : ℝ := if s ≤ 1 / 2 then s else 1 / 2

def a (n : ℕ) (s : ℝ) : ℝ := if s ≤ 1 / 2 then
  (2 * s + ((n : ℝ) - 2) * s ^ 2) / (2 * (1 + ((n : ℝ) - 2) * s ^ 2)) else s

def p (n : ℕ) (s : ℝ) : ℝ := if s ≤ 1 / 2 then
  1 - 1 / (1 + ((n : ℝ) - 2) * s ^ 2) else 1 - 4 / ((n : ℝ) - 2 + 8 * s)

def kn (R : Tensor n) : Tensor n := fun i j k l =>
  ric R i k * (if j = l then 1 else 0) - ric R i l * (if j = k then 1 else 0) -
    ric R j k * (if i = l then 1 else 0) + ric R j l * (if i = k then 1 else 0)

def deform (s : ℝ) (R : Tensor n) : Tensor n := fun i j k l =>
  R i j k l + b s * kn R i j k l +
    (2 * (a n s - b s) * scal R / (n : ℝ)) * round n i j k l

def undo (s : ℝ) (R : Tensor n) : Tensor n := fun i j k l =>
  R i j k l - (b s / (1 + ((n : ℝ) - 2) * b s)) * kn R i j k l +
    (2 * (b s / (1 + ((n : ℝ) - 2) * b s) -
      a n s / (1 + 2 * ((n : ℝ) - 1) * a n s)) * scal R / (n : ℝ)) * round n i j k l

def X (s : ℝ) (R : Tensor n) : Tensor n := undo s (reaction (deform s R))

def gap (s : ℝ) (R : Tensor n) (v : Vec n) : ℝ :=
  (∑ i, ∑ j, ric R i j * v i * v j) - p n s * scal R / (n : ℝ) * (∑ i, v i * v i)

def Pinch (s : ℝ) (R : Tensor n) : Prop :=
  ∀ v : Vec n, p n s * scal R / (n : ℝ) * (∑ i, v i * v i) ≤
    ∑ i, ∑ j, ric R i j * v i * v j

def Cone (s : ℝ) : Set (Tensor n) := {R | ∃ S, PIC S ∧ Pinch s S ∧ R = deform s S}

def LinearFacts (n : ℕ) : Prop :=
  (∀ s : ℝ, 0 < s → ∀ R : Tensor n, Algebraic R →
    Algebraic (deform s R) ∧ Algebraic (undo s R) ∧
    undo s (deform s R) = R ∧ deform s (undo s R) = R) ∧
  (∀ R : Tensor n, Algebraic R → Algebraic (reaction R)) ∧
  ContinuousOn (fun z : ℝ × Tensor n => deform z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  ContinuousOn (fun z : ℝ × Tensor n => undo z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ)

def ActivePIC (n : ℕ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ R : Tensor n, PIC R → Pinch s R → R ≠ 0 →
    ∀ e : Frame n, IsFrame e → ∀ x y : ℝ,
      x ∈ Set.Icc (-1 : ℝ) 1 → y ∈ Set.Icc (-1 : ℝ) 1 →
      test R e x y = 0 → 0 < test (X s R) e x y

def ActiveRicci (n : ℕ) : Prop :=
  ∀ s : ℝ, 0 < s → ∀ R : Tensor n, PIC R → Pinch s R → R ≠ 0 →
    ∀ v : Vec n, (∑ i, v i * v i) = 1 → gap s R v = 0 → 0 < gap s (X s R) v

lemma continuous_reaction : Continuous (reaction (n := n)) := by
  unfold reaction
  fun_prop

lemma continuous_p (hn : 4 ≤ n) : Continuous (p n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold p
  apply continuous_if
  · intro s hs
    have hs' : s = (1 : ℝ) / 2 := by
      simpa only [show {s : ℝ | s ≤ 1 / 2} = Set.Iic (1 / 2) from rfl,
        frontier_Iic, Set.mem_singleton_iff] using hs
    subst s
    congr 1
    have h1 : 1 + ((n : ℝ) - 2) * (1 / 2) ^ 2 ≠ 0 := by nlinarith
    have h2 : (n : ℝ) - 2 + 8 * (1 / 2) ≠ 0 := by linarith
    apply (div_eq_div_iff h1 h2).mpr
    ring
  · apply Continuous.continuousOn
    apply continuous_const.fun_sub
    apply continuous_const.div₀
    · fun_prop
    · intro s
      have h : 0 ≤ ((n : ℝ) - 2) * s ^ 2 := mul_nonneg (by linarith) (sq_nonneg s)
      linarith
  · apply ContinuousOn.fun_sub continuousOn_const
    apply ContinuousOn.div₀ continuousOn_const
    · fun_prop
    · intro s hs
      have hs' : (1 : ℝ) / 2 ≤ s := by
        simpa only [not_le, show {s : ℝ | 1 / 2 < s} = Set.Ioi (1 / 2) from rfl,
          closure_Ioi, Set.mem_Ici] using hs
      linarith

lemma ric_add (R S : Tensor n) : ric (R + S) = ric R + ric S := by
  ext i j
  simp [ric, Finset.sum_add_distrib]

lemma ric_smul (c : ℝ) (R : Tensor n) : ric (c • R) = c • ric R := by
  ext i j
  simp [ric, Finset.mul_sum]

lemma scal_add (R S : Tensor n) : scal (R + S) = scal R + scal S := by
  simp [scal, Finset.sum_add_distrib]

lemma scal_smul (c : ℝ) (R : Tensor n) : scal (c • R) = c * scal R := by
  simp [scal, Finset.mul_sum]

lemma kn_add (R S : Tensor n) : kn (R + S) = kn R + kn S := by
  ext i j k l
  simp only [kn, ric_add, Pi.add_apply]
  ring

lemma kn_smul (c : ℝ) (R : Tensor n) : kn (c • R) = c • kn R := by
  ext i j k l
  simp only [kn, ric_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The explicit inverse deformation is linear even off the curvature subspace. -/
def undoLinear (s : ℝ) : Tensor n →ₗ[ℝ] Tensor n where
  toFun := undo s
  map_add' R S := by
    ext i j k l
    simp only [undo, kn_add, scal_add, Pi.add_apply]
    ring
  map_smul' c R := by
    ext i j k l
    simp only [undo, kn_smul, scal_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma deform_zero (s : ℝ) : deform s (0 : Tensor n) = 0 := by
  ext i j k l
  simp [deform, kn, ric, scal]

/-- The PIC2 functional as a linear map on the ambient tensor space. -/
def testLinear (e : Frame n) (x y : ℝ) : Tensor n →ₗ[ℝ] ℝ where
  toFun R := test R e x y
  map_add' R S := by
    simp only [test_eq, SphereFlow__PIC2__strict_pic2_margin.test, form_add]
    ring
  map_smul' c R := by
    simp only [test_eq, SphereFlow__PIC2__strict_pic2_margin.test, form_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- The Ricci pinching functional as a linear map in the tensor. -/
def gapLinear (s : ℝ) (v : Vec n) : Tensor n →ₗ[ℝ] ℝ where
  toFun R := gap s R v
  map_add' R S := by
    simp only [gap, ric_add, scal_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c R := by
    simp only [gap, ric_smul, scal_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]
    ring

lemma continuous_gap (hn : 4 ≤ n) :
    Continuous (fun z : (ℝ × Tensor n) × Vec n => gap z.1.1 z.1.2 z.2) := by
  unfold gap ric scal
  apply Continuous.fun_sub
  · fun_prop
  · exact (((continuous_p hn).comp continuous_fst.fst |>.mul (by fun_prop)).div_const _).mul
      (by fun_prop)

end
end Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler
