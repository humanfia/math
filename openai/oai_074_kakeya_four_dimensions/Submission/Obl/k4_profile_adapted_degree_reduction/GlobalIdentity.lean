import Submission.Obl.k4_profile_adapted_degree_reduction.BranchLines
import Submission.Obl.k4_profile_adapted_degree_reduction.Multilinear
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm
import Submission.Lib.K4PotentialPlaneMenus.Basic

/-!
# A global quadratic identity from a local quadratic branch

Step F1 of the broad engine. Parametrize a small parallelepiped by
`zmap s = zc + ρ P s`, `s ∈ [-1,1]³`.

* `exists_local_quadratic_branch`: if the hidden branch of `a w² + b w + c₀ = 0` is regular on
  the parallelepiped (discriminant floor `m₀²`, nonzero rationalized denominator, bounded by
  `M₀`), and the cleared rows in the three column directions of `P` and in one diagonal
  direction `P α` are at most `R₀`, then the branch is within
  `localError ρ R₀ m₀ α₀ = 10 (ρ² R₀ / m₀³) / α₀³` of a quadratic polynomial `φ₂` in `s`.
  The chord constant is exactly `K = ρ² R₀ / m₀³`, because the cleared row is homogeneous of
  degree two in the direction (`clearedRow_smul_dir`).
* `abs_eval_le_of_unitCube`: a polynomial of degree at most `D` bounded by `η` on `[-1,1]³` is
  at most `growthConst D · R^D · η` on `[-R,R]³`.
* `exists_global_identity`: the polynomial `identityPoly = a φ₂² + b(zmap s) φ₂ + c₀(zmap s)` in
  `s` is small on the cube, since the branch is a root, and hence on every larger cube.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

namespace ConicEngine

open MvPolynomial Set
open Submission.Lib.K4CubicTests

noncomputable section

local notation "Dd" => polynomialDirectionalDerivative

/-! ### Homogeneity of the cleared rows in the direction -/

theorem dirDeriv_smul_dir (c : ℝ) (d : Fin 3 → ℝ) (Q : MvPolynomial (Fin 3) ℝ) :
    Dd (fun k => c * d k) Q = C c * Dd d Q := by
  unfold polynomialDirectionalDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ring

theorem dirDeriv_C_mul (c : ℝ) (d : Fin 3 → ℝ) (Q : MvPolynomial (Fin 3) ℝ) :
    Dd d (C c * Q) = C c * Dd d Q := by
  unfold polynomialDirectionalDerivative
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_C_mul]
  ring

/-- The cleared row is homogeneous of degree two in the direction. -/
theorem clearedRow_smul_dir (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (c : ℝ) (d : Fin 3 → ℝ) :
    clearedRow a b c₀ (fun k => c * d k) = C (c ^ 2) * clearedRow a b c₀ d := by
  unfold clearedRow
  simp only [dirDeriv_smul_dir, dirDeriv_C_mul, map_pow]
  ring

theorem eval_clearedRow_smul_dir (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (c : ℝ)
    (d z : Fin 3 → ℝ) :
    eval z (clearedRow a b c₀ (fun k => c * d k)) = c ^ 2 * eval z (clearedRow a b c₀ d) := by
  rw [clearedRow_smul_dir, eval_mul, eval_C]

/-! ### The parallelepiped -/

/-- The affine parametrization `s ↦ zc + ρ P s` of a parallelepiped. -/
def zmap (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun k => zc k + ρ * (P.mulVec s) k

theorem zmap_add_single (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin 3 → ℝ) (c : ℝ) (i : Fin 3) :
    zmap zc ρ P (x + c • Pi.single i (1 : ℝ)) = fun k => zmap zc ρ P x k + c * (ρ * P k i) := by
  funext k
  simp only [zmap, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply]
  ring

theorem zmap_smul (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ)
    (α : Fin 3 → ℝ) :
    zmap zc ρ P (u • α) = fun k => zc k + u * (ρ * (P.mulVec α) k) := by
  funext k
  simp only [zmap, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The segment between two cube points along a coordinate axis stays in the cube. -/
theorem axis_segment_mem {x : Fin 3 → ℝ} (hx : x ∈ unitCube) {i : Fin 3} {h : ℝ}
    (hxh : x + h • Pi.single i (1 : ℝ) ∈ unitCube) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    x + (t * h) • Pi.single i (1 : ℝ) ∈ unitCube := by
  intro j
  by_cases hj : j = i
  · subst hj
    have h1 := hx j
    have h2 := hxh j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2 ⊢
    obtain ⟨ht0, ht1⟩ := ht
    constructor
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_eq_mul, mul_zero,
      add_zero]
    exact hx j

/-- Points on the diagonal line `t • α` with `|t| ≤ 1` and `|α i| ≤ 1` are in the cube. -/
theorem diag_mem {α : Fin 3 → ℝ} (hα : ∀ i, |α i| ≤ 1) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    u • α ∈ unitCube := by
  intro j
  have hu' : |u| ≤ 1 := abs_le.mpr hu
  have h : |u * α j| ≤ 1 := by
    rw [abs_mul]
    calc |u| * |α j| ≤ 1 * 1 := mul_le_mul hu' (hα j) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  simp only [Pi.smul_apply, smul_eq_mul]
  exact abs_le.mp h

theorem convex_comb_mem {t₁ t₂ θ : ℝ} (h₁ : t₁ ∈ Icc (-1 : ℝ) 1) (h₂ : t₂ ∈ Icc (-1 : ℝ) 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) : (1 - θ) * t₁ + θ * t₂ ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The error of the local quadratic approximation of the branch. -/
def localError (ρ R₀ m₀ α₀ : ℝ) : ℝ := 10 * (ρ ^ 2 * R₀ / m₀ ^ 3) / α₀ ^ 3

/-- **The branch is locally quadratic.** -/
theorem exists_local_quadratic_branch (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (zc : Fin 3 → ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ)
    {α₀ ρ m₀ R₀ M₀ : ℝ} (hα₀ : 0 < α₀) (hα : ∀ i, α₀ ≤ |α i| ∧ |α i| ≤ 1)
    (hρ : 0 < ρ) (hm₀ : 0 < m₀)
    (hD : ∀ s ∈ unitCube, m₀ ^ 2 ≤ eval (zmap zc ρ P s) (disc a b c₀))
    (hden : ∀ s ∈ unitCube, eval (zmap zc ρ P s) b +
      σ * Real.sqrt (eval (zmap zc ρ P s) (disc a b c₀)) ≠ 0)
    (hM : ∀ s ∈ unitCube, |branch a b c₀ σ (zmap zc ρ P s)| ≤ M₀)
    (hrow : ∀ s ∈ unitCube, ∀ i : Fin 3,
      |eval (zmap zc ρ P s) (clearedRow a b c₀ (fun k => P k i))| ≤ R₀)
    (hrowα : ∀ s ∈ unitCube,
      |eval (zmap zc ρ P s) (clearedRow a b c₀ (P.mulVec α))| ≤ R₀) :
    ∃ φ₂ : MvPolynomial (Fin 3) ℝ, φ₂.totalDegree ≤ 2 ∧
      (∀ e, |φ₂.coeff e| ≤ 10 * (M₀ + ρ ^ 2 * R₀ / m₀ ^ 3 / α₀ ^ 3)) ∧
      ∀ s ∈ unitCube, |branch a b c₀ σ (zmap zc ρ P s) - eval s φ₂| ≤
        localError ρ R₀ m₀ α₀ := by
  set f : (Fin 3 → ℝ) → ℝ := fun s => branch a b c₀ σ (zmap zc ρ P s) with hf
  set K : ℝ := ρ ^ 2 * R₀ / m₀ ^ 3 with hKdef
  have h0 : (0 : Fin 3 → ℝ) ∈ unitCube := fun j => by simp
  have hR₀ : 0 ≤ R₀ := (abs_nonneg _).trans (hrowα 0 h0)
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  -- axis chords
  have hax : AxisChords f K := by
    intro i x hx h hxh θ hθ
    set z₀ := zmap zc ρ P x with hz₀
    set p : Fin 3 → ℝ := fun k => (ρ * h) * P k i with hp
    have hpt (t : ℝ) : (fun k => z₀ k + t * p k) = zmap zc ρ P (x + (t * h) • Pi.single i 1) := by
      rw [zmap_add_single]
      funext k
      simp only [hz₀, hp]
      ring
    have hend : (fun k => z₀ k + p k) = zmap zc ρ P (x + h • Pi.single i 1) := by
      rw [zmap_add_single]
      funext k
      simp only [hz₀, hp]
      ring
    have hseg := fun t (ht : t ∈ Icc (0 : ℝ) 1) => axis_segment_mem hx hxh ht
    have hDl : ∀ t ∈ Icc (0 : ℝ) 1, m₀ ^ 2 ≤ eval (fun k => z₀ k + t * p k) (disc a b c₀) := by
      intro t ht
      rw [hpt t]
      exact hD _ (hseg t ht)
    have hdenl : ∀ t ∈ Icc (0 : ℝ) 1, eval (fun k => z₀ k + t * p k) b +
        σ * Real.sqrt (eval (fun k => z₀ k + t * p k) (disc a b c₀)) ≠ 0 := by
      intro t ht
      rw [hpt t]
      exact hden _ (hseg t ht)
    have hrowl : ∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun k => z₀ k + t * p k) (clearedRow a b c₀ p)| ≤ (ρ * h) ^ 2 * R₀ := by
      intro t ht
      rw [hpt t, hp, eval_clearedRow_smul_dir, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hrow _ (hseg t ht) i) (sq_nonneg _)
    have hc := branch_chord_bound a b c₀ hb σ hσ z₀ p hm₀ hDl hdenl hrowl θ hθ
    rw [hpt θ, hend] at hc
    have hrhs : (ρ * h) ^ 2 * R₀ / m₀ ^ 3 * (θ * (1 - θ)) / 2 = K * h ^ 2 * (θ * (1 - θ)) / 2 := by
      rw [hKdef]
      ring
    rw [hrhs] at hc
    simpa only [hf, hz₀] using hc
  -- diagonal chords
  have hdiag : DiagonalChords f K α := by
    intro t₁ ht₁ t₂ ht₂ θ hθ
    have hα1 : ∀ i, |α i| ≤ 1 := fun i => (hα i).2
    set z₀ := zmap zc ρ P (t₁ • α) with hz₀
    set p : Fin 3 → ℝ := fun k => (ρ * (t₂ - t₁)) * (P.mulVec α) k with hp
    have hpt (t : ℝ) :
        (fun k => z₀ k + t * p k) = zmap zc ρ P (((1 - t) * t₁ + t * t₂) • α) := by
      rw [zmap_smul, hz₀, zmap_smul]
      funext k
      simp only [hp]
      ring
    have hend : (fun k => z₀ k + p k) = zmap zc ρ P (t₂ • α) := by
      rw [zmap_smul, hz₀, zmap_smul]
      funext k
      simp only [hp]
      ring
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) * t₁ + t * t₂) • α ∈ unitCube :=
      fun t ht => diag_mem hα1 (convex_comb_mem ht₁ ht₂ ht)
    have hDl : ∀ t ∈ Icc (0 : ℝ) 1, m₀ ^ 2 ≤ eval (fun k => z₀ k + t * p k) (disc a b c₀) := by
      intro t ht
      rw [hpt t]
      exact hD _ (hseg t ht)
    have hdenl : ∀ t ∈ Icc (0 : ℝ) 1, eval (fun k => z₀ k + t * p k) b +
        σ * Real.sqrt (eval (fun k => z₀ k + t * p k) (disc a b c₀)) ≠ 0 := by
      intro t ht
      rw [hpt t]
      exact hden _ (hseg t ht)
    have hrowl : ∀ t ∈ Icc (0 : ℝ) 1,
        |eval (fun k => z₀ k + t * p k) (clearedRow a b c₀ p)| ≤
          (ρ * (t₂ - t₁)) ^ 2 * R₀ := by
      intro t ht
      rw [hpt t, hp, eval_clearedRow_smul_dir, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hrowα _ (hseg t ht)) (sq_nonneg _)
    have hc := branch_chord_bound a b c₀ hb σ hσ z₀ p hm₀ hDl hdenl hrowl θ hθ
    rw [hpt θ, hend] at hc
    have hrhs : (ρ * (t₂ - t₁)) ^ 2 * R₀ / m₀ ^ 3 * (θ * (1 - θ)) / 2 =
        K * (t₂ - t₁) ^ 2 * (θ * (1 - θ)) / 2 := by
      rw [hKdef]
      ring
    rw [hrhs] at hc
    have h0t : (1 - (0 : ℝ)) * t₁ + 0 * t₂ = t₁ := by ring
    simpa only [hf, hz₀] using hc
  have hMf : ∀ s ∈ unitCube, |f s| ≤ M₀ := fun s hs => hM s hs
  obtain ⟨φ₂, hdeg, hcoeff, happrox⟩ :=
    exists_quadratic_of_chords f K M₀ α₀ α hK hα₀ hα hMf hax hdiag
  refine ⟨φ₂, hdeg, fun e => ?_, fun s hs => ?_⟩
  · simpa only [hKdef] using hcoeff e
  · have h := happrox s hs
    simpa only [hf, localError, hKdef, mul_div_assoc] using h

/-! ### Polynomial growth outside the unit cube -/

theorem eval_bind₁_fun (y : Fin 3 → ℝ) (g : Fin 3 → MvPolynomial (Fin 3) ℝ)
    (E : MvPolynomial (Fin 3) ℝ) : eval y (bind₁ g E) = eval (fun i => eval y (g i)) E :=
  eval₂Hom_bind₁ (RingHom.id ℝ) y g E

/-- Real evaluation from coefficient bounds. -/
theorem abs_eval_le_of_coeff_bound_real (D : ℕ) (Q : MvPolynomial (Fin 3) ℝ)
    (hQ : Q.totalDegree ≤ D) {E R : ℝ} (hE : 0 ≤ E) (hR : 1 ≤ R)
    (hcoeff : ∀ d, |Q.coeff d| ≤ E) (x : Fin 3 → ℝ) (hx : ∀ i, |x i| ≤ R) :
    |eval x Q| ≤ ((D + 1 : ℕ) : ℝ) ^ 3 * R ^ D * E := by
  classical
  rw [eval_eq']
  have hterm : ∀ d ∈ Q.support, |Q.coeff d * ∏ i, x i ^ d i| ≤ R ^ D * E := by
    intro d hd
    rw [abs_mul, Finset.abs_prod]
    have hprod : ∏ i, |x i ^ d i| ≤ R ^ D := by
      calc ∏ i, |x i ^ d i| ≤ ∏ i, R ^ d i := by
            apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
            intro i _
            rw [abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
        _ = R ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ ≤ R ^ D := by
            apply pow_le_pow_right₀ hR
            have h1 := le_totalDegree hd
            have h2 : (d.sum fun _ e => e) = ∑ i, d i :=
              Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)
            omega
    calc |Q.coeff d| * ∏ i, |x i ^ d i| ≤ E * R ^ D :=
          mul_le_mul (hcoeff d) hprod (Finset.prod_nonneg fun i _ => abs_nonneg _) hE
      _ = R ^ D * E := mul_comm _ _
  calc |∑ d ∈ Q.support, Q.coeff d * ∏ i, x i ^ d i|
      ≤ ∑ d ∈ Q.support, |Q.coeff d * ∏ i, x i ^ d i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Q.support, R ^ D * E := Finset.sum_le_sum hterm
    _ = (Q.support.card : ℝ) * (R ^ D * E) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((D + 1 : ℕ) : ℝ) ^ 3 * (R ^ D * E) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (pow_nonneg (by linarith) _) hE)
        have hc := Submission.Lib.K4PolynomialRemezThree.card_support_le_degree_box 3 D Q hQ
        exact_mod_cast hc
    _ = _ := by ring

/-- The affine substitution `y ↦ 2 y - 1` from `[0,1]³` onto `[-1,1]³`. -/
def unitShift : Fin 3 → MvPolynomial (Fin 3) ℝ := fun i => C (2 : ℝ) * X i - 1

theorem totalDegree_unitShift_le (i : Fin 3) : (unitShift i).totalDegree ≤ 1 := by
  unfold unitShift
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_mul _ _).trans
    simp
  · simp

theorem exists_unitCube_growth (D : ℕ) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ (E : MvPolynomial (Fin 3) ℝ), E.totalDegree ≤ D →
      ∀ η : ℝ, 0 ≤ η → (∀ s ∈ unitCube, |eval s E| ≤ η) →
      ∀ R : ℝ, 1 ≤ R → ∀ s : Fin 3 → ℝ, (∀ i, |s i| ≤ R) → |eval s E| ≤ Cg * R ^ D * η := by
  obtain ⟨C₀, hC₀, hcoef⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 D
  refine ⟨((D + 1 : ℕ) : ℝ) ^ 3 * C₀, by positivity, ?_⟩
  intro E hE η hη hb R hR s hs
  set Q := bind₁ unitShift E with hQdef
  have hQdeg : Q.totalDegree ≤ D :=
    (Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine unitShift
      totalDegree_unitShift_le E).trans hE
  have hQeval (y : Fin 3 → ℝ) : eval y Q = eval (fun i => 2 * y i - 1) E := by
    rw [hQdef, eval_bind₁_fun]
    have hfun : (fun i => eval y (unitShift i)) = fun i => 2 * y i - 1 := by
      funext i
      simp [unitShift]
    rw [hfun]
  have hQbox : ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1, |eval y Q| ≤ η := by
    intro y hy
    rw [hQeval]
    apply hb
    intro j
    have h0 : 0 ≤ y j := hy.1 j
    have h1 : y j ≤ 1 := hy.2 j
    constructor <;> linarith
  have hcoeffQ : ∀ d, |Q.coeff d| ≤ C₀ * η := hcoef Q hQdeg η hη hQbox
  have hy : ∀ i, |(s i + 1) / 2| ≤ R := by
    intro i
    have h := hs i
    rw [abs_le] at h ⊢
    constructor <;> linarith
  have hval := abs_eval_le_of_coeff_bound_real D Q hQdeg (mul_nonneg hC₀.le hη) hR hcoeffQ
    (fun i => (s i + 1) / 2) hy
  have hrewrite : eval (fun i => (s i + 1) / 2) Q = eval s E := by
    rw [hQeval]
    have hfun : (fun i => 2 * ((s i + 1) / 2) - 1) = s := by
      funext i
      ring
    rw [hfun]
  rw [hrewrite] at hval
  calc |eval s E| ≤ ((D + 1 : ℕ) : ℝ) ^ 3 * R ^ D * (C₀ * η) := hval
    _ = ((D + 1 : ℕ) : ℝ) ^ 3 * C₀ * R ^ D * η := by ring

/-- The degree-only growth constant. -/
def growthConst (D : ℕ) : ℝ := Classical.choose (exists_unitCube_growth D)

theorem growthConst_pos (D : ℕ) : 0 < growthConst D :=
  (Classical.choose_spec (exists_unitCube_growth D)).1

/-- **Growth outside the cube.** -/
theorem abs_eval_le_of_unitCube (D : ℕ) (E : MvPolynomial (Fin 3) ℝ) (hE : E.totalDegree ≤ D)
    (η : ℝ) (hη : 0 ≤ η) (hb : ∀ s ∈ unitCube, |eval s E| ≤ η)
    (R : ℝ) (hR : 1 ≤ R) (s : Fin 3 → ℝ) (hs : ∀ i, |s i| ≤ R) :
    |eval s E| ≤ growthConst D * R ^ D * η :=
  (Classical.choose_spec (exists_unitCube_growth D)).2 E hE η hη hb R hR s hs

/-! ### The global identity -/

/-- The affine substitution polynomials of `zmap`. -/
def zmapPoly (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun k => C (zc k) + ∑ j, C (ρ * P k j) * X j

theorem eval_zmapPoly (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (s : Fin 3 → ℝ) : (fun k => eval s (zmapPoly zc ρ P k)) = zmap zc ρ P s := by
  funext k
  simp only [zmapPoly, zmap, eval_add, eval_C, map_sum, eval_mul, eval_X, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem totalDegree_zmapPoly_le (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (k : Fin 3) : (zmapPoly zc ρ P k).totalDegree ≤ 1 := by
  unfold zmapPoly
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · apply totalDegree_finsetSum_le
    intro j _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, totalDegree_X]

/-- The pullback of a base polynomial to the parameters `s`. -/
def pull (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (Q : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  bind₁ (zmapPoly zc ρ P) Q

theorem eval_pull (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (Q : MvPolynomial (Fin 3) ℝ) (s : Fin 3 → ℝ) :
    eval s (pull zc ρ P Q) = eval (zmap zc ρ P s) Q := by
  rw [pull, eval_bind₁_fun, eval_zmapPoly]

theorem totalDegree_pull_le (zc : Fin 3 → ℝ) (ρ : ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ)
    (Q : MvPolynomial (Fin 3) ℝ) : (pull zc ρ P Q).totalDegree ≤ Q.totalDegree :=
  Submission.Lib.K4PotentialPlaneMenus.totalDegree_bind_affine _
    (totalDegree_zmapPoly_le zc ρ P) Q

/-- The global identity polynomial `a φ₂² + b φ₂ + c₀`, in the parameters `s`. -/
def identityPoly (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (φ₂ : MvPolynomial (Fin 3) ℝ) : MvPolynomial (Fin 3) ℝ :=
  C a * φ₂ ^ 2 + pull zc ρ P b * φ₂ + pull zc ρ P c₀

theorem eval_identityPoly (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ) (zc : Fin 3 → ℝ) (ρ : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (φ₂ : MvPolynomial (Fin 3) ℝ) (s : Fin 3 → ℝ) :
    eval s (identityPoly a b c₀ zc ρ P φ₂) =
      a * eval s φ₂ ^ 2 + eval (zmap zc ρ P s) b * eval s φ₂ + eval (zmap zc ρ P s) c₀ := by
  simp only [identityPoly, eval_add, eval_mul, eval_pow, eval_C, eval_pull]

theorem totalDegree_identityPoly_le (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) {Dc : ℕ} (hc₀ : c₀.totalDegree ≤ Dc) (zc : Fin 3 → ℝ) (ρ : ℝ)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (φ₂ : MvPolynomial (Fin 3) ℝ) (hφ : φ₂.totalDegree ≤ 2) :
    (identityPoly a b c₀ zc ρ P φ₂).totalDegree ≤ max 4 Dc := by
  unfold identityPoly
  have h1 : (C a * φ₂ ^ 2).totalDegree ≤ 4 := by
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_pow _ _).trans
    omega
  have h2 : (pull zc ρ P b * φ₂).totalDegree ≤ 3 := by
    apply (totalDegree_mul _ _).trans
    have := (totalDegree_pull_le zc ρ P b).trans hb
    omega
  have h3 : (pull zc ρ P c₀).totalDegree ≤ Dc := (totalDegree_pull_le zc ρ P c₀).trans hc₀
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · exact h1.trans (le_max_left _ _)
    · exact h2.trans ((by norm_num : 3 ≤ 4).trans (le_max_left _ _))
  · exact h3.trans (le_max_right _ _)

/-- **The global identity.** A locally quadratic branch makes `a φ₂² + b φ₂ + c₀` small on the
cube, hence on every larger cube `[-R,R]³`, with the degree-only growth constant. -/
theorem exists_global_identity (a : ℝ) (b c₀ : MvPolynomial (Fin 3) ℝ)
    (hb : b.totalDegree ≤ 1) {Dc : ℕ} (hc₀ : c₀.totalDegree ≤ Dc)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (zc : Fin 3 → ℝ) (P : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ)
    {α₀ ρ m₀ R₀ M₀ Bb : ℝ} (hα₀ : 0 < α₀) (hα : ∀ i, α₀ ≤ |α i| ∧ |α i| ≤ 1)
    (hρ : 0 < ρ) (hm₀ : 0 < m₀)
    (hD : ∀ s ∈ unitCube, m₀ ^ 2 ≤ eval (zmap zc ρ P s) (disc a b c₀))
    (hden : ∀ s ∈ unitCube, eval (zmap zc ρ P s) b +
      σ * Real.sqrt (eval (zmap zc ρ P s) (disc a b c₀)) ≠ 0)
    (hM : ∀ s ∈ unitCube, |branch a b c₀ σ (zmap zc ρ P s)| ≤ M₀)
    (hrow : ∀ s ∈ unitCube, ∀ i : Fin 3,
      |eval (zmap zc ρ P s) (clearedRow a b c₀ (fun k => P k i))| ≤ R₀)
    (hrowα : ∀ s ∈ unitCube,
      |eval (zmap zc ρ P s) (clearedRow a b c₀ (P.mulVec α))| ≤ R₀)
    (hB : ∀ s ∈ unitCube, |eval (zmap zc ρ P s) b| ≤ Bb) :
    ∃ φ₂ : MvPolynomial (Fin 3) ℝ, φ₂.totalDegree ≤ 2 ∧
      (∀ e, |φ₂.coeff e| ≤ 10 * (M₀ + ρ ^ 2 * R₀ / m₀ ^ 3 / α₀ ^ 3)) ∧
      (∀ s ∈ unitCube, |branch a b c₀ σ (zmap zc ρ P s) - eval s φ₂| ≤
        localError ρ R₀ m₀ α₀) ∧
      (identityPoly a b c₀ zc ρ P φ₂).totalDegree ≤ max 4 Dc ∧
      (∀ s ∈ unitCube, |eval s (identityPoly a b c₀ zc ρ P φ₂)| ≤
        localError ρ R₀ m₀ α₀ * (|a| * (2 * M₀ + localError ρ R₀ m₀ α₀) + Bb)) ∧
      ∀ R : ℝ, 1 ≤ R → ∀ s : Fin 3 → ℝ, (∀ i, |s i| ≤ R) →
        |eval s (identityPoly a b c₀ zc ρ P φ₂)| ≤
          growthConst (max 4 Dc) * R ^ (max 4 Dc) *
            (localError ρ R₀ m₀ α₀ * (|a| * (2 * M₀ + localError ρ R₀ m₀ α₀) + Bb)) := by
  obtain ⟨φ₂, hdeg, hcoeff, happrox⟩ := exists_local_quadratic_branch a b c₀ hb σ hσ zc P α
    hα₀ hα hρ hm₀ hD hden hM hrow hrowα
  set δ := localError ρ R₀ m₀ α₀ with hδdef
  have h0 : (0 : Fin 3 → ℝ) ∈ unitCube := fun j => by simp
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (happrox 0 h0)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (hM 0 h0)
  have hBb : 0 ≤ Bb := (abs_nonneg _).trans (hB 0 h0)
  have hcube : ∀ s ∈ unitCube, |eval s (identityPoly a b c₀ zc ρ P φ₂)| ≤
      δ * (|a| * (2 * M₀ + δ) + Bb) := by
    intro s hs
    set w := branch a b c₀ σ (zmap zc ρ P s) with hw
    set v := eval s φ₂ with hv
    set Bz := eval (zmap zc ρ P s) b with hBz
    set cz := eval (zmap zc ρ P s) c₀ with hcz
    have hDs : 0 ≤ eval (zmap zc ρ P s) (disc a b c₀) :=
      (pow_nonneg hm₀.le 2).trans (hD s hs)
    have hroot := (branch_root a b c₀ σ hσ (zmap zc ρ P s) hDs (hden s hs)).1
    rw [← hw, ← hBz, ← hcz] at hroot
    have hfac : a * v ^ 2 + Bz * v + cz = (v - w) * (a * (v + w) + Bz) := by
      linear_combination hroot
    rw [eval_identityPoly, ← hv, ← hBz, ← hcz, hfac, abs_mul]
    have hvw : |v - w| ≤ δ := by
      rw [abs_sub_comm]
      exact happrox s hs
    have hwM : |w| ≤ M₀ := hM s hs
    have hsum : |v + w| ≤ 2 * M₀ + δ := by
      calc |v + w| = |(v - w) + 2 * w| := by ring_nf
        _ ≤ |v - w| + |2 * w| := abs_add_le _ _
        _ = |v - w| + 2 * |w| := by rw [abs_mul, abs_two]
        _ ≤ δ + 2 * M₀ := by linarith
        _ = 2 * M₀ + δ := by ring
    have hsecond : |a * (v + w) + Bz| ≤ |a| * (2 * M₀ + δ) + Bb := by
      calc |a * (v + w) + Bz| ≤ |a * (v + w)| + |Bz| := abs_add_le _ _
        _ = |a| * |v + w| + |Bz| := by rw [abs_mul]
        _ ≤ |a| * (2 * M₀ + δ) + Bb :=
          add_le_add (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)) (hB s hs)
    exact mul_le_mul hvw hsecond (abs_nonneg _) hδ
  have hdegE := totalDegree_identityPoly_le a b c₀ hb hc₀ zc ρ P φ₂ hdeg
  refine ⟨φ₂, hdeg, hcoeff, happrox, hdegE, hcube, ?_⟩
  intro R hR s hs
  exact abs_eval_le_of_unitCube (max 4 Dc) _ hdegE _
    (mul_nonneg hδ (add_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hBb)) hcube R hR s hs

end

end ConicEngine

end Submission.Obl.k4_profile_adapted_degree_reduction
