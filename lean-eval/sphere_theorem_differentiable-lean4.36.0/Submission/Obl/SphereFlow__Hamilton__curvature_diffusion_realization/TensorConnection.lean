import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bianchi

open Finset Function
open scoped Matrix
set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization

namespace TensorConnection

variable {A : Type*} [CommRing A] [Algebra ℝ A]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev Components (κ ι A : Type*) := (κ → ι) → A

/-- An endomorphism acts on one covariant tensor slot by substitution. -/
def slot (B : Matrix ι ι A) (s : κ) : Module.End ℝ (Components κ ι A) where
  toFun T v := ∑ q, B q (v s) * T (update v s q)
  map_add' T U := by ext v; simp [mul_add, sum_add_distrib]
  map_smul' r T := by ext v; simp [smul_sum]

theorem slot_apply (B : Matrix ι ι A) (s : κ) (T : Components κ ι A) (v : κ → ι) :
    slot B s T v = ∑ q, B q (v s) * T (update v s q) := rfl

theorem slot_add (B C : Matrix ι ι A) (s : κ) : slot (B + C) s = slot B s + slot C s := by
  apply LinearMap.ext; intro T; funext v; simp [slot_apply, add_mul, sum_add_distrib]

theorem slot_sub (B C : Matrix ι ι A) (s : κ) : slot (B - C) s = slot B s - slot C s := by
  apply LinearMap.ext; intro T; funext v; simp [slot_apply, sub_mul, sum_sub_distrib]

theorem slot_neg (B : Matrix ι ι A) (s : κ) : slot (-B) s = -slot B s := by
  apply LinearMap.ext; intro T; funext v; simp [slot_apply]

theorem slot_zero (s : κ) : slot (0 : Matrix ι ι A) s = 0 := by
  apply LinearMap.ext; intro T; funext v; simp [slot_apply]

/-- Substitutions in the same covariant slot compose in reverse order. -/
theorem slot_mul_self (B C : Matrix ι ι A) (s : κ) :
    slot B s * slot C s = slot (C * B) s := by
  apply LinearMap.ext; intro T; funext v
  simp only [Module.End.mul_apply, slot_apply, update_self, update_idem,
    Matrix.mul_apply, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun r _ => by ring

/-- Substitutions in different slots commute. -/
theorem slot_mul_comm (B C : Matrix ι ι A) {s r : κ} (h : s ≠ r) :
    slot B s * slot C r = slot C r * slot B s := by
  apply LinearMap.ext; intro T; funext v
  simp only [Module.End.mul_apply, slot_apply, update_of_ne h, update_of_ne h.symm, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [update_comm h]
  ring

/-- The induced infinitesimal action on all the covariant slots. -/
def action (B : Matrix ι ι A) : Module.End ℝ (Components κ ι A) := ∑ s, slot B s

theorem action_apply (B : Matrix ι ι A) (T : Components κ ι A) (v : κ → ι) :
    action B T v = ∑ s, ∑ q, B q (v s) * T (update v s q) := by
  simp [action, slot_apply]

theorem action_add (B C : Matrix ι ι A) :
    action (κ := κ) (B + C) = action B + action C := by simp [action, slot_add, sum_add_distrib]

theorem action_sub (B C : Matrix ι ι A) :
    action (κ := κ) (B - C) = action B - action C := by simp [action, slot_sub, sum_sub_distrib]

theorem action_neg (B : Matrix ι ι A) : action (κ := κ) (-B) = -action B := by
  simp [action, slot_neg]

theorem action_zero : action (κ := κ) (0 : Matrix ι ι A) = 0 := by simp [action, slot_zero]

/-- The action on covariant slots is an anti-representation of the matrix algebra. -/
theorem action_commutator (B C : Matrix ι ι A) :
    action (κ := κ) B * action C - action C * action B = action (C * B - B * C) := by
  calc
    _ = ∑ s, ∑ r, (slot B s * slot C r - slot C r * slot B s) := by
      simp only [action, sum_mul, mul_sum, sum_sub_distrib]
      congr 1
      exact sum_comm
    _ = ∑ s, (slot B s * slot C s - slot C s * slot B s) := by
      apply sum_congr rfl
      intro s _
      apply sum_eq_single s
      · intro r _ hrs
        rw [slot_mul_comm B C hrs.symm, sub_self]
      · simp
    _ = _ := by simp only [slot_mul_self, action, slot_sub]

/-- The componentwise derivative of a tensor. -/
def derivative (δ : Derivation ℝ A A) : Module.End ℝ (Components κ ι A) where
  toFun T v := δ (T v)
  map_add' T U := by ext v; simp
  map_smul' r T := by ext v; simp

theorem derivative_apply (δ : Derivation ℝ A A) (T : Components κ ι A) (v : κ → ι) :
    derivative δ T v = δ (T v) := rfl

/-- A componentwise derivation differentiates the matrix of a slot action. -/
theorem derivative_slot (δ : Derivation ℝ A A) (B : Matrix ι ι A) (s : κ) :
    derivative δ * slot B s - slot B s * derivative δ = slot (B.map δ) s := by
  apply LinearMap.ext; intro T; funext v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, derivative_apply,
    slot_apply, map_sum, Derivation.leibniz, smul_eq_mul, Matrix.map_apply,
    sum_add_distrib, add_sub_cancel_left]
  exact sum_congr rfl fun q _ => mul_comm _ _

theorem derivative_action (δ : Derivation ℝ A A) (B : Matrix ι ι A) :
    derivative δ * action (κ := κ) B - action B * derivative δ = action (B.map δ) := by
  simp only [action, mul_sum, sum_mul, ← sum_sub_distrib, derivative_slot]

theorem derivative_commute (δ ε : Derivation ℝ A A) (h : ∀ f, δ (ε f) = ε (δ f)) :
    derivative (κ := κ) (ι := ι) δ * derivative ε = derivative ε * derivative δ := by
  apply LinearMap.ext; intro T; funext v
  exact h (T v)

/-- The covariant derivative on covariant tensors in a coordinate frame. -/
def nabla (δ : Derivation ℝ A A) (B : Matrix ι ι A) : Module.End ℝ (Components κ ι A) :=
  derivative δ - action B

/-- Curvature acts with a minus sign on each covariant slot. -/
theorem nabla_commutator (δ ε : Derivation ℝ A A) (h : ∀ f, δ (ε f) = ε (δ f))
    (B C : Matrix ι ι A) :
    nabla (κ := κ) δ B * nabla ε C - nabla ε C * nabla δ B =
      -action (C.map δ - B.map ε + B * C - C * B) := by
  calc
    _ = (derivative δ * derivative ε - derivative ε * derivative δ) -
        (derivative δ * action C - action C * derivative δ) +
        (derivative ε * action B - action B * derivative ε) +
        (action B * action C - action C * action B) := by
      unfold nabla
      simp only [sub_mul, mul_sub]
      abel
    _ = _ := by
      rw [derivative_commute δ ε h, sub_self, derivative_action, derivative_action,
        action_commutator, action_sub, action_sub, action_add, action_sub]
      abel

end TensorConnection

end Submission.Obl.SphereFlow__Hamilton__curvature_diffusion_realization
