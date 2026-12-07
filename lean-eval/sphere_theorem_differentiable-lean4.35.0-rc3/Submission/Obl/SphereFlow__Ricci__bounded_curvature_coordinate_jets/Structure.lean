import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Commutator
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Base

/-!
# The structure of `(∂ₜ - Δ) ∇ᵐ Rm`

It is a sum of parallel bilinear expressions in `∇ⁱ Rm` and `∇ʲ Rm` with `i + j = m`. Hence it
is bounded by `C Σᵢ |∇ⁱ Rm| |∇ᵐ⁻ⁱ Rm|`, with `C` depending only on `n`, `m` and a bound for
the inverse metric.
-/

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Finset
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

universe u

/-! ### Helpers (prefixed `st_`) -/

/-- The two terms `⟨i + 1, j, passL op⟩`, `⟨i, j + 1, passR op⟩` of the Leibniz rule for an
entry `⟨i, j, op⟩`. -/
def st_lift {m : ℕ} (x : Σ i j : ℕ, BOp (i + 4) (j + 4) (m + 4)) :
    List (Σ i j : ℕ, BOp (i + 4) (j + 4) (m + 1 + 4)) :=
  [⟨x.1 + 1, x.2.1, x.2.2.passL⟩, ⟨x.1, x.2.1 + 1, x.2.2.passR⟩]

theorem st_lift_index {m : ℕ} (x : Σ i j : ℕ, BOp (i + 4) (j + 4) (m + 4))
    (hx : x.1 + x.2.1 = m) : ∀ y ∈ st_lift x, y.1 + y.2.1 = m + 1 := by
  intro y hy
  simp only [st_lift, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · show x.1 + 1 + x.2.1 = m + 1
    omega
  · show x.1 + (x.2.1 + 1) = m + 1
    omega

/-- `∇` of a list of bilinear expressions in `∇ⁱ Rm`, `∇ʲ Rm`. -/
theorem st_step {R : Type*} [CommRing R] [Algebra ℝ R] {n m : ℕ} (D : RFData R n)
    (L : List (Σ i j : ℕ, BOp (i + 4) (j + 4) (m + 4))) (I : Fin (m + 4 + 1) → Fin n) :
    D.cv (fun I => (L.map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum) I =
      ((L.flatMap st_lift).map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil, List.flatMap_nil]
    exact congrFun D.cv_zero I
  | cons x L ih =>
    have e : (fun I => ((x :: L).map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum) =
        x.2.2.eval D.P (D.N x.1) (D.N x.2.1) +
          fun I => (L.map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum := by
      funext I
      simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    rw [e, D.cv_add, Pi.add_apply, ih, BOp.cv_eval]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, st_lift, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rfl

/-! ### The main statements -/

theorem heat_N_struct (n m : ℕ) :
    ∃ L : List (Σ i j : ℕ, BOp (i + 4) (j + 4) (m + 4)), (∀ x ∈ L, x.1 + x.2.1 = m) ∧
      ∀ (R : Type u) [CommRing R] [Algebra ℝ R] (D : RFData R n),
        D.heat (D.N m) = fun I => (L.map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum := by
  induction m with
  | zero =>
    refine ⟨[⟨0, 0, Qop⟩], ?_, fun R _ _ D => ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      rfl
    · funext I
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact congrFun D.heat_rm I
  | succ m ih =>
    obtain ⟨L, hL, hD⟩ := ih
    refine ⟨L.flatMap st_lift ++ [⟨1, m, E1op (m + 4)⟩, ⟨0, m + 1, E2op (m + 4)⟩], ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨y, hy, hx⟩ := List.mem_flatMap.1 hx
        exact st_lift_index y (hL y hy) x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · show 1 + m = m + 1
          omega
        · show 0 + (m + 1) = m + 1
          omega
    · intro R _ _ D
      funext I
      have h1 := congrFun (D.heat_cv (D.N m)) I
      have h2 := st_step D L I
      rw [← hD R D] at h2
      rw [List.map_append, List.sum_append, ← h2]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← add_assoc]
      exact h1

theorem heat_N_bound (n m : ℕ) :
    ∃ C : ℝ → ℝ, ∀ (R : Type u) [CommRing R] [Algebra ℝ R] (D : RFData R n)
      (ev : R →ₐ[ℝ] ℝ) (B : ℝ) (Nb : ℕ → ℝ), 0 ≤ B → (∀ a b, |ev (D.P a b)| ≤ B) →
      (∀ j, 0 ≤ Nb j) → (∀ j ≤ m, ∀ I, |ev (D.N j I)| ≤ Nb j) →
      ∀ I, |ev (D.heat (D.N m) I)| ≤ C B * ∑ i ∈ range (m + 1), Nb i * Nb (m - i) := by
  obtain ⟨L, hL, hD⟩ := heat_N_struct.{u} n m
  refine ⟨fun B => (L.map fun x => |x.2.2.bnd n B|).sum, ?_⟩
  intro R _ _ D ev B Nb hB hP hNb hN I
  rw [hD R D]
  have key : ∀ L' : List (Σ i j : ℕ, BOp (i + 4) (j + 4) (m + 4)),
      (∀ x ∈ L', x.1 + x.2.1 = m) →
      |ev ((L'.map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum)| ≤
        (L'.map fun x => |x.2.2.bnd n B|).sum * ∑ i ∈ range (m + 1), Nb i * Nb (m - i) := by
    intro L' hL'
    induction L' with
    | nil => simp
    | cons x L' ih =>
      have hx : x.1 + x.2.1 = m := hL' x (by simp)
      have h2 := ih (fun y hy => hL' y (by simp [hy]))
      have h1 : |ev (x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I)| ≤
          |x.2.2.bnd n B| * ∑ i ∈ range (m + 1), Nb i * Nb (m - i) := by
        have hb := BOp.abs_eval_le D.P ev B hB hP x.2.2 (D.N x.1) (D.N x.2.1) (Nb x.1)
          (Nb x.2.1) (hNb _) (hNb _) (hN x.1 (by omega)) (hN x.2.1 (by omega)) I
        have hle : Nb x.1 * Nb x.2.1 ≤ ∑ i ∈ range (m + 1), Nb i * Nb (m - i) := by
          have e : x.2.1 = m - x.1 := by omega
          rw [e]
          exact Finset.single_le_sum (f := fun i => Nb i * Nb (m - i))
            (fun i _ => mul_nonneg (hNb i) (hNb (m - i))) (Finset.mem_range.2 (by omega))
        calc |ev (x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I)|
            ≤ x.2.2.bnd n B * Nb x.1 * Nb x.2.1 := hb
          _ ≤ |x.2.2.bnd n B| * (Nb x.1 * Nb x.2.1) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (hNb _) (hNb _))
          _ ≤ |x.2.2.bnd n B| * ∑ i ∈ range (m + 1), Nb i * Nb (m - i) :=
              mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      simp only [List.map_cons, List.sum_cons, map_add]
      calc _ ≤ |ev (x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I)| +
            |ev ((L'.map fun x => x.2.2.eval D.P (D.N x.1) (D.N x.2.1) I).sum)| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
        _ = _ := by ring
  exact key L hL

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
