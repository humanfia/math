import Mathlib
import ChallengeDeps

/-!
# The lift and the normalized family of §3, for the glue of o004

* `coordLift u`: the lift `U(y, b) = u(y) + b` of paper Lemma 2.1, in the coordinates of
  `Submission.Lib.IHarmRegularityTail.holder_bridge`; `verticalUnit d` is the added direction
  `e_b`. The lemmas below show that the lift of a normalized `u` vanishes at `0`, has exact unit
  increments along `e_b` and is bounded by two on the unit ball.
* `CylFit U z r l`: a cylinder fit (paper (3.3)) in the spelling of the children's statements
  (unit axis `N`, slope `c > 0`).
* `InFamily e L U`: the abstract normalized family of §3 used by the children
  `iharm_flatness_modulus` and `iharm_nonaffine_limit`.
-/

namespace Submission.Obl.iharm_c1alpha_of_liouville

open Filter
open scoped Topology

/-! ### The lift `U(y, b) = u(y) + b` (paper, Lemma 2.1) in coordinates -/

/-- The lift of `u`, in the coordinates of `Submission.Lib.IHarmRegularityTail.holder_bridge`. -/
noncomputable def coordLift {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
  fun Z => u (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i))) + Z (Fin.last d)

/-- The added unit direction `e_b` of the lift. -/
noncomputable def verticalUnit (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  EuclideanSpace.single (Fin.last d) 1

theorem norm_verticalUnit (d : ℕ) : ‖verticalUnit d‖ = 1 := by
  simp [verticalUnit]

theorem norm_toLp_castSucc_le {d : ℕ} (Z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖(WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i)) : EuclideanSpace ℝ (Fin d))‖ ≤ ‖Z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs]
  simp
  positivity

theorem abs_last_le {d : ℕ} (Z : EuclideanSpace ℝ (Fin (d + 1))) : |Z (Fin.last d)| ≤ ‖Z‖ := by
  simpa using PiLp.norm_apply_le Z (Fin.last d)

theorem coordLift_zero {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu0 : u 0 = 0) :
    coordLift u 0 = 0 := by
  have h : (WithLp.toLp 2 (fun i : Fin d => (0 : EuclideanSpace ℝ (Fin (d + 1))) (Fin.castSucc i)) :
      EuclideanSpace ℝ (Fin d)) = 0 := by
    ext i
    simp
  simp only [coordLift]
  rw [h, hu0]
  simp

theorem coordLift_add_verticalUnit {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (Z : EuclideanSpace ℝ (Fin (d + 1))) (s : ℝ) :
    coordLift u (Z + s • verticalUnit d) = coordLift u Z + s := by
  have h : (WithLp.toLp 2 (fun i : Fin d => (Z + s • verticalUnit d) (Fin.castSucc i)) :
      EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i)) := by
    ext i
    simp [verticalUnit, Fin.castSucc_ne_last]
  simp only [coordLift, h]
  simp [verticalUnit]
  ring

/-- A normalized `u` is bounded by one on the unit ball. -/
theorem abs_le_one_of_normalized {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu0 : u 0 = 0)
    (hosc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, u x - u y ≤ 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |u x| ≤ 1 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    simp
  have h1 := hosc x hx 0 h0
  have h2 := hosc 0 h0 x hx
  rw [hu0] at h1 h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The lift of a normalized `u` is bounded by two on the unit ball. -/
theorem abs_coordLift_le_two {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu0 : u 0 = 0)
    (hosc : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, u x - u y ≤ 1)
    {Z : EuclideanSpace ℝ (Fin (d + 1))}
    (hZ : Z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    |coordLift u Z| ≤ 2 := by
  have hZ' : ‖Z‖ < 1 := by simpa using hZ
  have hy : (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i)) : EuclideanSpace ℝ (Fin d)) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    have := norm_toLp_castSucc_le Z
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have h1 := abs_le_one_of_normalized hu0 hosc hy
  have h2 := abs_last_le Z
  calc |coordLift u Z|
      ≤ |u (WithLp.toLp 2 (fun i : Fin d => Z (Fin.castSucc i)))| + |Z (Fin.last d)| :=
        abs_add_le _ _
    _ ≤ 2 := by linarith

/-! ### The family of §3 and its cylinder fits, in the children's spelling -/

/-- A cylinder fit (paper (3.3)) of parameter `l` at `(z, r)`, with a unit axis `N` and a
slope `c > 0` (the paper's `P = c • N`). -/
def CylFit {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n))
    (r l : ℝ) : Prop :=
  ∃ (N : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖N‖ = 1 ∧ 0 < c ∧
    ∀ Z : EuclideanSpace ℝ (Fin n), |inner ℝ N (Z - z)| ≤ r →
      ‖Z - z - inner ℝ N (Z - z) • N‖ ≤ Real.sqrt l * r →
        |U Z - U z - c * inner ℝ N (Z - z)| ≤ l * r

/-- The family of §3, abstracted: infinity-harmonic on the unit ball, zero at the origin,
exact unit increments along `e`, and `L`-Lipschitz on the closed ball of radius `7/8`. -/
def InFamily {n : ℕ} (e : EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (U : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsInfinityHarmonic (Metric.ball 0 1) U ∧ U 0 = 0 ∧
    (∀ (Z : EuclideanSpace ℝ (Fin n)) (s : ℝ), U (Z + s • e) = U Z + s) ∧
    ∀ Z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8),
      ∀ W ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (7 / 8), |U Z - U W| ≤ L * ‖Z - W‖

end Submission.Obl.iharm_c1alpha_of_liouville
