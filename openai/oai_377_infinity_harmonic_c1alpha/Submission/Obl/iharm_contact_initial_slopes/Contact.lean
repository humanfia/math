import Mathlib
import Submission.Obl.iharm_contact_initial_slopes.Defs

/-!
# The extremal contact configuration (Proposition 5.4, finite slope step)

For a solution `v` with the global Jensen bound `κ` whose barycentric gap `C₁ v - v` at
`z* = (0, 1)` equals `κ² / 2`:

* `Cenv_bounds`: the barycentric sandwich `v ≤ C_r v ≤ v + κ² r / 2`;
* `contact_config`: an attaining configuration with a supporting paraboloid has root mean
  square radius `κ`, Jensen defect `κ²`, and all its points are forward optimizers of `P₁ v`
  from the common point `(b, 0)`, `b = -p`;
* `endpoint_backward_lower`: the backward slopes at those points are bounded below by
  `P₁ v (b, 0) - v (b, 0)`, given monotone forward slopes at `(b, 0)`;
* `transfer`: the weighted-displacement estimate
  `∑ θᵢ (P_ℓ v (yᵢ, 1) - v (yᵢ, 1)) ≤ P_ℓ v z* - v z* + κ² ℓ / 2`.
-/

open Filter Set
open scoped Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.iharm_contact_initial_slopes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The barycentric envelope, spelled as in the frozen statement. -/
noncomputable def Cenv (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧
    Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧
    s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) -
      Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}

/-- The global Jensen bound with constant `κ`, as in the frozen statement. -/
def JensenBound (κ : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) →
    Finset.univ.sum θ = 1 →
    Finset.univ.sum (fun i => θ i * v (y i, t)) - v (Finset.univ.sum (fun i => θ i • y i), t) ≤
      κ * Real.sqrt (Finset.univ.sum
        (fun i => θ i * ‖y i - Finset.univ.sum (fun j => θ j • y j)‖ ^ 2))

/-- Completing the square: `κ ρ - ρ² / (2 r) ≤ κ² r / 2`. -/
lemma complete_square (κ ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    κ * ρ - ρ ^ 2 / (2 * r) ≤ κ ^ 2 * r / 2 := by
  have h : κ ^ 2 * r / 2 - (κ * ρ - ρ ^ 2 / (2 * r)) = (κ * r - ρ) ^ 2 / (2 * r) := by
    field_simp
    ring
  have : 0 ≤ (κ * r - ρ) ^ 2 / (2 * r) := by positivity
  linarith

/-- Every configuration value is at most `v z + κ² r / 2` under the Jensen bound. -/
lemma config_le_of_jensen {κ : ℝ} {v : E × ℝ → ℝ} (hJ : JensenBound κ v) {r : ℝ} (hr : 0 < r)
    (z : E × ℝ) {n : ℕ} {θ : Fin n → ℝ} {y : Fin n → E} (hθ : ∀ i, 0 < θ i)
    (hθ1 : Finset.univ.sum θ = 1) (hy : Finset.univ.sum (fun i => θ i • y i) = z.1) :
    Finset.univ.sum (fun i => θ i * v (y i, z.2)) -
      Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r) ≤ v z + κ ^ 2 * r / 2 := by
  have h := hJ z.2 n θ y hθ hθ1
  rw [hy] at h
  have hQ : 0 ≤ Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hθ i).le (sq_nonneg _)
  have hsq := Real.sq_sqrt hQ
  have hc := complete_square κ (Real.sqrt (Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2))) hr
  rw [hsq] at hc
  have hz : v (z.1, z.2) = v z := rfl
  linarith

/-- The barycentric sandwich `v z ≤ C_r v z ≤ v z + κ² r / 2`. -/
lemma Cenv_bounds {κ : ℝ} {v : E × ℝ → ℝ} (hJ : JensenBound κ v) {r : ℝ} (hr : 0 < r)
    (z : E × ℝ) : v z ≤ Cenv r v z ∧ Cenv r v z ≤ v z + κ ^ 2 * r / 2 := by
  have hmem : v z ∈ {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧
      Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧
      s = Finset.univ.sum (fun i => θ i * v (y i, z.2)) -
        Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)} :=
    ⟨1, fun _ => 1, fun _ => z.1, fun _ => one_pos, by simp, by simp, by simp⟩
  have hub : ∀ s ∈ {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧
      Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧
      s = Finset.univ.sum (fun i => θ i * v (y i, z.2)) -
        Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)},
      s ≤ v z + κ ^ 2 * r / 2 := by
    rintro s ⟨n, θ, y, hθ, hθ1, hy, rfl⟩
    exact config_le_of_jensen hJ hr z hθ hθ1 hy
  exact ⟨le_csSup ⟨_, hub⟩ hmem, csSup_le ⟨_, hmem⟩ hub⟩

/-- The weighted variance identity `∑ θᵢ ‖uᵢ‖² = ‖m‖² + ∑ θᵢ ‖uᵢ - m‖²`, `m = ∑ θᵢ uᵢ`. -/
lemma weighted_variance {n : ℕ} {θ : Fin n → ℝ} (hθ1 : Finset.univ.sum θ = 1)
    (u : Fin n → E) :
    Finset.univ.sum (fun i => θ i * ‖u i‖ ^ 2) =
      ‖Finset.univ.sum (fun i => θ i • u i)‖ ^ 2 +
        Finset.univ.sum (fun i => θ i * ‖u i - Finset.univ.sum (fun j => θ j • u j)‖ ^ 2) := by
  set m := Finset.univ.sum (fun i => θ i • u i) with hm
  have hin : Finset.univ.sum (fun i => θ i * inner ℝ (u i) m) = ‖m‖ ^ 2 := by
    have : Finset.univ.sum (fun i => θ i * inner ℝ (u i) m) = inner ℝ m m := by
      rw [hm, sum_inner]
      exact Finset.sum_congr rfl fun i _ => (real_inner_smul_left _ _ _).symm
    rw [this, real_inner_self_eq_norm_sq]
  have e : ∀ i, θ i * ‖u i - m‖ ^ 2 =
      θ i * ‖u i‖ ^ 2 - 2 * (θ i * inner ℝ (u i) m) + θ i * ‖m‖ ^ 2 := fun i => by
    rw [norm_sub_sq_real]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hin, hθ1]
  ring

/-- The reverse triangle inequality in the weighted Euclidean space. -/
lemma weighted_reverse_triangle {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (a b : Fin n → E) :
    (Real.sqrt (Finset.univ.sum (fun i => θ i * ‖a i‖ ^ 2)) -
        Real.sqrt (Finset.univ.sum (fun i => θ i * ‖b i‖ ^ 2))) ^ 2 ≤
      Finset.univ.sum (fun i => θ i * ‖a i - b i‖ ^ 2) := by
  have hCS := Real.sum_sqrt_mul_sqrt_le Finset.univ (f := fun i => θ i * ‖a i‖ ^ 2)
    (g := fun i => θ i * ‖b i‖ ^ 2) (fun i => mul_nonneg (hθ i) (sq_nonneg _))
    (fun i => mul_nonneg (hθ i) (sq_nonneg _))
  have hterm : ∀ i, Real.sqrt (θ i * ‖a i‖ ^ 2) * Real.sqrt (θ i * ‖b i‖ ^ 2) =
      θ i * (‖a i‖ * ‖b i‖) := by
    intro i
    rw [← Real.sqrt_mul (mul_nonneg (hθ i) (sq_nonneg _)),
      show θ i * ‖a i‖ ^ 2 * (θ i * ‖b i‖ ^ 2) = (θ i * (‖a i‖ * ‖b i‖)) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (hθ i) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  simp only [hterm] at hCS
  have hZ : Finset.univ.sum (fun i => θ i * inner ℝ (a i) (b i)) ≤
      Finset.univ.sum (fun i => θ i * (‖a i‖ * ‖b i‖)) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (hθ i)
  have e : ∀ i, θ i * ‖a i - b i‖ ^ 2 =
      θ i * ‖a i‖ ^ 2 - 2 * (θ i * inner ℝ (a i) (b i)) + θ i * ‖b i‖ ^ 2 := fun i => by
    rw [norm_sub_sq_real]; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hX : 0 ≤ Finset.univ.sum (fun i => θ i * ‖a i‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _)
  have hY : 0 ≤ Finset.univ.sum (fun i => θ i * ‖b i‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hθ i) (sq_nonneg _)
  have h1 := Real.sq_sqrt hX
  have h2 := Real.sq_sqrt hY
  nlinarith

/-- The extremal configuration: radius `κ`, defect `κ²`, and a common forward optimizer
structure from `(-p, 0)`. -/
lemma contact_config {κ : ℝ} {v : E × ℝ → ℝ} (hJ : JensenBound κ v) (hκ : 0 < κ)
    {c : ℝ} (hgap : c - v (0, 1) = κ ^ 2 / 2)
    {n : ℕ} {θ : Fin n → ℝ} {y : Fin n → E} {p : E} (hθ : ∀ i, 0 < θ i)
    (hθ1 : Finset.univ.sum θ = 1) (hy : Finset.univ.sum (fun i => θ i • y i) = 0)
    (hC : c = Finset.univ.sum (fun i => θ i * v (y i, 1)) -
      Finset.univ.sum (fun i => θ i * ‖y i - 0‖ ^ 2) / (2 * 1))
    (hp : ∀ w : E, v (w, 1) - ‖w‖ ^ 2 / (2 * 1) - inner ℝ p (w - 0) ≤
      c - ‖(0 : E)‖ ^ 2 / (2 * 1)) :
    Finset.univ.sum (fun i => θ i * ‖y i‖ ^ 2) = κ ^ 2 ∧
    Finset.univ.sum (fun i => θ i * v (y i, 1)) = v (0, 1) + κ ^ 2 ∧
    (∀ w : E, v (w, 1) - ‖w - (-p)‖ ^ 2 / 2 ≤ c - ‖p‖ ^ 2 / 2) ∧
    (∀ i, v (y i, 1) - ‖y i - (-p)‖ ^ 2 / 2 = c - ‖p‖ ^ 2 / 2) := by
  simp only [sub_zero, norm_zero] at hC hp
  have hp' : ∀ w : E, v (w, 1) - ‖w‖ ^ 2 / 2 - inner ℝ p w ≤ c := by
    intro w; have := hp w; norm_num at this ⊢; linarith
  set R2 := Finset.univ.sum (fun i => θ i * ‖y i‖ ^ 2) with hR2def
  set Sv := Finset.univ.sum (fun i => θ i * v (y i, 1)) with hSvdef
  have hJ1 := hJ 1 n θ y hθ hθ1
  rw [hy] at hJ1
  simp only [sub_zero] at hJ1
  have hR2 : 0 ≤ R2 := Finset.sum_nonneg fun i _ => mul_nonneg (hθ i).le (sq_nonneg _)
  have hsq := Real.sq_sqrt hR2
  have hle : (Real.sqrt R2 - κ) ^ 2 ≤ 0 := by nlinarith
  have hρ : Real.sqrt R2 = κ := by
    have h0 : (Real.sqrt R2 - κ) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    linarith
  have hR2κ : R2 = κ ^ 2 := by rw [← hsq, hρ]
  have hSv : Sv = v (0, 1) + κ ^ 2 := by
    have : c = Sv - R2 / 2 := by rw [hC]; norm_num
    linarith
  have hsupp : ∀ w : E, v (w, 1) - ‖w - (-p)‖ ^ 2 / 2 ≤ c - ‖p‖ ^ 2 / 2 := by
    intro w
    have h := hp' w
    rw [sub_neg_eq_add, norm_add_sq_real, real_inner_comm]
    linarith
  refine ⟨hR2κ, hSv, hsupp, ?_⟩
  -- every point of the configuration attains the supporting paraboloid
  have hin : Finset.univ.sum (fun i => θ i * inner ℝ p (y i)) = 0 := by
    have : Finset.univ.sum (fun i => θ i * inner ℝ p (y i)) =
        inner ℝ p (Finset.univ.sum (fun i => θ i • y i)) := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => (real_inner_smul_right _ _ _).symm
    rw [this, hy, inner_zero_right]
  have hsumT : Finset.univ.sum
      (fun i => θ i * (c - (v (y i, 1) - ‖y i‖ ^ 2 / 2 - inner ℝ p (y i)))) = 0 := by
    have e : ∀ i, θ i * (c - (v (y i, 1) - ‖y i‖ ^ 2 / 2 - inner ℝ p (y i))) =
        c * θ i - θ i * v (y i, 1) + θ i * ‖y i‖ ^ 2 / 2 + θ i * inner ℝ p (y i) :=
      fun i => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_div, hin]
    rw [← hR2def, ← hSvdef, hθ1]
    have : c = Sv - R2 / 2 := by rw [hC]; norm_num
    linarith
  have hnn : ∀ i ∈ Finset.univ,
      0 ≤ θ i * (c - (v (y i, 1) - ‖y i‖ ^ 2 / 2 - inner ℝ p (y i))) :=
    fun i _ => mul_nonneg (hθ i).le (by linarith [hp' (y i)])
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsumT
  intro i
  have hi := hz i (Finset.mem_univ i)
  have hci : c - (v (y i, 1) - ‖y i‖ ^ 2 / 2 - inner ℝ p (y i)) = 0 := by
    rcases mul_eq_zero.1 hi with h | h
    · exact absurd h (hθ i).ne'
    · exact h
  rw [sub_neg_eq_add, norm_add_sq_real, real_inner_comm]
  linarith

/-- Backward slopes at a forward optimizer of `P₁ v (b, 0)` are bounded below by the chord
slope `P₁ v (b, 0) - v (b, 0)`, once the forward slopes at `(b, 0)` are monotone. -/
lemma endpoint_backward_lower {v : E × ℝ → ℝ} (hv : SubquadGrowth v Set.univ) {b y₀ : E}
    {h1 : ℝ} (hsupp : ∀ w : E, v (w, 1) - ‖w - b‖ ^ 2 / 2 ≤ h1)
    (hatt : v (y₀, 1) - ‖y₀ - b‖ ^ 2 / 2 = h1)
    (hmono : ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 →
      (Penv (1 - ℓ) v (b, 0) - v (b, 0)) / (1 - ℓ) ≤ (Penv 1 v (b, 0) - v (b, 0)) / 1)
    {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ < 1) :
    h1 - v (b, 0) ≤ (v (y₀, 1) - Menv ℓ v (y₀, 1)) / ℓ := by
  have hP1 : Penv 1 v (b, 0) = h1 := by
    apply le_antisymm
    · apply Penv_le
      intro w
      have := hsupp w
      norm_num
      linarith
    · have := le_Penv hv one_pos (b, 0) (Set.mem_univ _) y₀
      norm_num at this
      linarith
  have h1ℓ : 0 < 1 - ℓ := by linarith
  set ym : E := b + (1 - ℓ) • (y₀ - b) with hym
  have hM := Menv_le hv hℓ0 (y₀, 1) (Set.mem_univ _) ym
  have hP := le_Penv hv h1ℓ (b, 0) (Set.mem_univ _) ym
  have e1 : ‖ym - b‖ = (1 - ℓ) * ‖y₀ - b‖ := by
    rw [hym, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h1ℓ]
  have e2 : ‖ym - y₀‖ = ℓ * ‖y₀ - b‖ := by
    have : ym - y₀ = (-ℓ) • (y₀ - b) := by
      rw [hym]
      module
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hℓ0]
  simp only at hM hP
  rw [e2] at hM
  rw [e1, zero_add] at hP
  have q1 : ((1 - ℓ) * ‖y₀ - b‖) ^ 2 / (2 * (1 - ℓ)) = (1 - ℓ) * ‖y₀ - b‖ ^ 2 / 2 := by
    field_simp
  have q2 : (ℓ * ‖y₀ - b‖) ^ 2 / (2 * ℓ) = ℓ * ‖y₀ - b‖ ^ 2 / 2 := by
    field_simp
  rw [q1] at hP
  rw [q2] at hM
  have hm := hmono ℓ hℓ0 hℓ1
  rw [hP1, div_one, div_le_iff₀ h1ℓ] at hm
  rw [le_div_iff₀ hℓ0]
  nlinarith

/-- The weighted-displacement estimate transferring forward slopes from the configuration
points to their barycenter `z* = (0, 1)`. -/
lemma transfer {κ : ℝ} {v : E × ℝ → ℝ} (hJ : JensenBound κ v) (hv : SubquadGrowth v Set.univ)
    (hκ : 0 ≤ κ) {n : ℕ} {θ : Fin n → ℝ} {y : Fin n → E} (hθ : ∀ i, 0 < θ i)
    (hθ1 : Finset.univ.sum θ = 1) (hy : Finset.univ.sum (fun i => θ i • y i) = 0)
    (hR : Finset.univ.sum (fun i => θ i * ‖y i‖ ^ 2) = κ ^ 2)
    (hD : Finset.univ.sum (fun i => θ i * v (y i, 1)) = v (0, 1) + κ ^ 2)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Finset.univ.sum (fun i => θ i * (Penv ℓ v (y i, 1) - v (y i, 1))) ≤
      Penv ℓ v (0, 1) - v (0, 1) + κ ^ 2 * ℓ / 2 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hnear : ∀ i, ∃ w : E,
      Penv ℓ v (y i, 1) - ε < v (w, 1 + ℓ) - ‖w - y i‖ ^ 2 / (2 * ℓ) := fun i => by
    simpa using exists_near_Penv ℓ (y i, (1 : ℝ)) hε
  choose yh hyh using hnear
  set xh : E := Finset.univ.sum (fun i => θ i • yh i) with hxh
  have hPc := le_Penv hv hℓ ((0 : E), (1 : ℝ)) (Set.mem_univ _) xh
  simp only [sub_zero] at hPc
  have hJl := hJ (1 + ℓ) n θ yh hθ hθ1
  rw [← hxh] at hJl
  -- the displacement decomposition
  set ρ' := Real.sqrt (Finset.univ.sum (fun i => θ i * ‖yh i - xh‖ ^ 2)) with hρ'
  have hmean : Finset.univ.sum (fun i => θ i • (yh i - y i)) = xh := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, sub_zero, hxh]
  have hvar := weighted_variance hθ1 (fun i => yh i - y i)
  rw [hmean] at hvar
  have hrev := weighted_reverse_triangle (fun i => (hθ i).le) (fun i => yh i - xh) y
  rw [hR, Real.sqrt_sq hκ, ← hρ'] at hrev
  have e3 : ∀ i, yh i - y i - xh = (yh i - xh) - y i := fun i => by abel
  simp only [e3] at hvar
  -- hQ : ‖xh‖² + (ρ' - κ)² ≤ ∑ θ ‖yh - y‖²
  have hQ : ‖xh‖ ^ 2 + (ρ' - κ) ^ 2 ≤
      Finset.univ.sum (fun i => θ i * ‖yh i - y i‖ ^ 2) := by
    rw [hvar]; linarith
  have hQd : (‖xh‖ ^ 2 + (ρ' - κ) ^ 2) / (2 * ℓ) ≤
      Finset.univ.sum (fun i => θ i * ‖yh i - y i‖ ^ 2) / (2 * ℓ) :=
    div_le_div_of_nonneg_right hQ (by positivity)
  rw [add_div] at hQd
  -- sum the near-optimality
  have hsum : Finset.univ.sum (fun i => θ i * (Penv ℓ v (y i, 1) - ε)) ≤
      Finset.univ.sum (fun i => θ i * (v (yh i, 1 + ℓ) - ‖yh i - y i‖ ^ 2 / (2 * ℓ))) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hyh i).le (hθ i).le
  have e4 : ∀ i, θ i * (Penv ℓ v (y i, 1) - ε) = θ i * Penv ℓ v (y i, 1) - ε * θ i :=
    fun i => by ring
  have e5 : ∀ i, θ i * (v (yh i, 1 + ℓ) - ‖yh i - y i‖ ^ 2 / (2 * ℓ)) =
      θ i * v (yh i, 1 + ℓ) - θ i * ‖yh i - y i‖ ^ 2 / (2 * ℓ) := fun i => by ring
  have e6 : ∀ i, θ i * (Penv ℓ v (y i, 1) - v (y i, 1)) =
      θ i * Penv ℓ v (y i, 1) - θ i * v (y i, 1) := fun i => by ring
  simp only [e4, e5, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hθ1] at hsum
  simp only [e6, Finset.sum_sub_distrib, hD]
  have hcs := complete_square κ (ρ' - κ) hℓ
  nlinarith

end Submission.Obl.iharm_contact_initial_slopes
