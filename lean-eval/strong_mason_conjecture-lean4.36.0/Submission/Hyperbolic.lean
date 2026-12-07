import Mathlib
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Submission.Hyperbolic

open LinearMap (BilinForm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric bilinear form is hyperbolic at `w` when it is positive on `w`
and nonpositive on the orthogonal complement of `w`.  Equivalently (in finite
dimension), the form has at most one positive direction and `w` is one. -/
def IsHyperbolicAt (B : BilinForm ℝ V) (w : V) : Prop :=
  0 < B w w ∧ ∀ x, B w x = 0 → B x x ≤ 0

theorem IsHyperbolicAt.pos {B : BilinForm ℝ V} {w : V}
    (h : IsHyperbolicAt B w) : 0 < B w w :=
  h.1

theorem IsHyperbolicAt.nonpos_of_orthogonal {B : BilinForm ℝ V} {w x : V}
    (h : IsHyperbolicAt B w) (horth : B w x = 0) : B x x ≤ 0 :=
  h.2 x horth

/-- Reverse Cauchy--Schwarz for a symmetric form with one positive direction. -/
theorem IsHyperbolicAt.reverse_cauchy_schwarz {B : BilinForm ℝ V} {w : V}
    (hB : B.IsSymm) (h : IsHyperbolicAt B w) (x : V) :
    B w w * B x x ≤ B w x ^ 2 := by
  let a := B w w
  let b := B w x
  let z := a • x - b • w
  have horth : B w z = 0 := by
    simp [z, a, b]
    ring
  have hz := h.nonpos_of_orthogonal horth
  have hsymm : B x w = B w x := hB.eq x w
  simp [z, a, b] at hz
  rw [hsymm] at hz
  nlinarith [h.pos]

/-- Once a symmetric form is known to have one positive direction, every
other vector on which it is positive is also a hyperbolicity direction. -/
theorem IsHyperbolicAt.of_pos {B : BilinForm ℝ V} {w v : V}
    (hB : B.IsSymm) (h : IsHyperbolicAt B w) (hv : 0 < B v v) :
    IsHyperbolicAt B v := by
  refine ⟨hv, ?_⟩
  intro x hvx
  let c := B w v
  let b := B w x
  have hc_sq : B w w * B v v ≤ c ^ 2 := by
    simpa only [c] using h.reverse_cauchy_schwarz hB v
  have hc : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hc_sq
    nlinarith [h.pos]
  let z := c • x - b • v
  have horth : B w z = 0 := by
    simp [z, c, b]
    ring
  have hz := h.nonpos_of_orthogonal horth
  have hsymm : B x v = B v x := hB.eq x v
  simp [z, c, b] at hz
  rw [hsymm, hvx] at hz
  ring_nf at hz
  have hc' : B w v ≠ 0 := by simpa only [c] using hc
  by_contra hxx
  have hxxpos : 0 < B x x := lt_of_not_ge hxx
  have hleftpos : 0 < (B w v) ^ 2 * B x x :=
    mul_pos (sq_pos_of_ne_zero hc') hxxpos
  have hrightnonneg : 0 ≤ (B w x) ^ 2 * B v v :=
    mul_nonneg (sq_nonneg _) hv.le
  nlinarith

/-- A positive scalar multiple has the same hyperbolicity directions. -/
theorem IsHyperbolicAt.smul {B : BilinForm ℝ V} {w : V}
    (h : IsHyperbolicAt B w) {c : ℝ} (hc : 0 < c) :
    IsHyperbolicAt (c • B) w := by
  refine ⟨?_, ?_⟩
  · simpa using mul_pos hc h.pos
  intro x hx
  have horth : B w x = 0 := by
    simpa [hc.ne'] using hx
  simpa using mul_nonpos_of_nonneg_of_nonpos hc.le
    (h.nonpos_of_orthogonal horth)

/-- A positive value together with reverse Cauchy--Schwarz characterizes a
hyperbolicity direction. -/
theorem isHyperbolicAt_of_reverse_cauchy {B : BilinForm ℝ V} {w : V}
    (hpos : 0 < B w w)
    (hreverse : ∀ x, B w w * B x x ≤ B w x ^ 2) :
    IsHyperbolicAt B w := by
  refine ⟨hpos, ?_⟩
  intro x hx
  have h := hreverse x
  rw [hx, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  nlinarith

section Congruence

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Pulling a hyperbolic form back along a linear map preserves
hyperbolicity at every chosen preimage of its positive direction.  No
injectivity is needed; directions in the kernel simply become null. -/
theorem IsHyperbolicAt.comp {B : BilinForm ℝ V} {w : V}
    (h : IsHyperbolicAt B w) (e : W →ₗ[ℝ] V) {v : W} (hv : e v = w) :
    IsHyperbolicAt (B.comp e e) v := by
  refine ⟨?_, ?_⟩
  · simpa [BilinForm.comp_apply, hv] using h.pos
  intro x hx
  have horth : B w (e x) = 0 := by
    simpa [BilinForm.comp_apply, hv] using hx
  simpa [BilinForm.comp_apply] using h.nonpos_of_orthogonal horth

/-- Hyperbolicity is preserved by an invertible linear change of variables. -/
theorem IsHyperbolicAt.comp_equiv {B : BilinForm ℝ V} {w : V}
    (h : IsHyperbolicAt B w) (e : W ≃ₗ[ℝ] V) :
    IsHyperbolicAt (B.comp e e) (e.symm w) := by
  exact h.comp (e : W →ₗ[ℝ] V) (e.apply_symm_apply w)

end Congruence

section CompleteMultipartite

variable {C : Type*} [Fintype C]

/-- The Hessian form of the homogenized rank-two independence polynomial.
The coordinates indexed by `C` are sums over the parallel classes. -/
noncomputable def completeMultipartiteForm (D : ℝ) :
    BilinForm ℝ (ℝ × (C → ℝ)) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦
      D * (D - 1) * x.1 * y.1 +
        (D - 1) * (x.1 * ∑ i, y.2 i + y.1 * ∑ i, x.2 i) +
        (∑ i, x.2 i) * (∑ i, y.2 i) - ∑ i, x.2 i * y.2 i)
    (fun x y z ↦ by
      simp [Finset.sum_add_distrib, add_mul]
      ring)
    (fun c x y ↦ by
      change
        D * (D - 1) * (c * x.1) * y.1 +
              (D - 1) * ((c * x.1) * ∑ i, y.2 i +
                y.1 * ∑ i, c * x.2 i) +
              (∑ i, c * x.2 i) * (∑ i, y.2 i) -
                ∑ i, (c * x.2 i) * y.2 i =
            c * (D * (D - 1) * x.1 * y.1 +
              (D - 1) * (x.1 * ∑ i, y.2 i +
                y.1 * ∑ i, x.2 i) +
              (∑ i, x.2 i) * (∑ i, y.2 i) -
                ∑ i, x.2 i * y.2 i)
      have hs : (∑ i, c * x.2 i) = c * ∑ i, x.2 i := by
        rw [Finset.mul_sum]
      have hxy : (∑ i, (c * x.2 i) * y.2 i) =
          c * ∑ i, x.2 i * y.2 i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs, hxy]
      ring)
    (fun x y z ↦ by
      simp [Finset.sum_add_distrib, mul_add]
      ring)
    (fun c x y ↦ by
      change
        D * (D - 1) * x.1 * (c * y.1) +
              (D - 1) * (x.1 * ∑ i, c * y.2 i +
                (c * y.1) * ∑ i, x.2 i) +
              (∑ i, x.2 i) * (∑ i, c * y.2 i) -
                ∑ i, x.2 i * (c * y.2 i) =
            c * (D * (D - 1) * x.1 * y.1 +
              (D - 1) * (x.1 * ∑ i, y.2 i +
                y.1 * ∑ i, x.2 i) +
              (∑ i, x.2 i) * (∑ i, y.2 i) -
                ∑ i, x.2 i * y.2 i)
      have hs : (∑ i, c * y.2 i) = c * ∑ i, y.2 i := by
        rw [Finset.mul_sum]
      have hxy : (∑ i, x.2 i * (c * y.2 i)) =
          c * ∑ i, x.2 i * y.2 i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hs, hxy]
      ring)

theorem completeMultipartiteForm_isSymm (D : ℝ) :
    (completeMultipartiteForm (C := C) D).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [completeMultipartiteForm, LinearMap.mk₂_apply]
  rw [show (∑ i, x.2 i * y.2 i) = ∑ i, y.2 i * x.2 i by
    apply Finset.sum_congr rfl
    intro i _
    ring]
  ring

/-- The complete-multipartite Hessian has one positive direction.  The only
numerical input is that the number of nonempty parallel classes is at most the
number `D` of remaining ground elements. -/
theorem completeMultipartiteForm_hyperbolic (D : ℝ) (hD : 1 < D)
    (hcard : (Fintype.card C : ℝ) ≤ D) :
    IsHyperbolicAt (completeMultipartiteForm (C := C) D)
      ((1, 0) : ℝ × (C → ℝ)) := by
  refine ⟨?_, ?_⟩
  · simp [completeMultipartiteForm]
    nlinarith
  intro x hx
  let s : ℝ := ∑ i, x.2 i
  let q : ℝ := ∑ i, x.2 i ^ 2
  have hq : 0 ≤ q := by
    dsimp only [q]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (x.2 i)
  have hsum : s = -D * x.1 := by
    have hx' : D * (D - 1) * x.1 + (D - 1) * s = 0 := by
      simpa [completeMultipartiteForm, s] using hx
    nlinarith
  have hcs : s ^ 2 ≤ (Fintype.card C : ℝ) * q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset C)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ x.2 i)
    simpa [s, q] using h
  have hDq : (Fintype.card C : ℝ) * q ≤ D * q :=
    mul_le_mul_of_nonneg_right hcard hq
  have hDx : D * x.1 ^ 2 ≤ q := by
    have hDpos : 0 < D := by linarith
    have hbound := hcs.trans hDq
    rw [hsum] at hbound
    by_contra hnot
    have hlt : q < D * x.1 ^ 2 := lt_of_not_ge hnot
    have hmul := mul_lt_mul_of_pos_left hlt hDpos
    nlinarith [hbound, hmul]
  simp only [completeMultipartiteForm, LinearMap.mk₂_apply]
  have hq' : (∑ i, x.2 i * x.2 i) = q := by
    dsimp only [q]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hq']
  change D * (D - 1) * x.1 * x.1 +
      (D - 1) * (x.1 * s + x.1 * s) + s * s - q ≤ 0
  rw [hsum]
  nlinarith

end CompleteMultipartite

end Submission.Hyperbolic
