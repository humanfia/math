import Submission.Lib.CliffordElliptic

/-! # Uniform jet estimates under division by a coordinate

For a linear coordinate L with L e = 1, the first derivative of L f
in the direction e is the Euler operator f + L Dₑ f. At the origin the
Euler operator a f + L Dₑ f is invertible on finite jets whenever a > 0.
Commuting Dₑ raises a by one, so one induction controls the whole family. -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Orbit

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : I → E → ℝ} {n : ℕ} {L : Dual E} {e : E} {a : ℝ}

def Smooth (u : I → E → ℝ) : Prop := ∀ i, ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ (u i) x

def diff (u : I → E → ℝ) (e : E) (i : I) := dir e (u i)

theorem Smooth.diff (h : Smooth u) (w : E) : Smooth (Orbit.diff u w) :=
  fun i => (h i).mono fun _ hx => dir_smooth hx w

theorem uj_zero (h : Smooth u) {B : ℝ} (hb : ∀ i, |u i 0| ≤ B) : UJ {0} 0 u := by
  refine ⟨?_,fun j hj => ⟨max B 0,le_max_right _ _,?_⟩⟩
  · rintro i x (rfl : x = 0)
    exact (h i).self_of_nhds
  · obtain rfl := Nat.eq_zero_of_le_zero hj
    rintro i x (rfl : x = 0)
    simpa [Real.norm_eq_abs] using (hb i).trans (le_max_left B 0)

theorem uj_const_mul (h : UJ {0} n u) (r : ℝ) :
    UJ {0} n (fun i x => r * u i x) :=
  h.linear (r • ContinuousLinearMap.id ℝ ℝ)

theorem uj_value (h : UJ {0} n u) : ∃ B : ℝ, ∀ i, |u i 0| ≤ B := by
  obtain ⟨B,_,hB⟩ := UJ.bound h 0 (Nat.zero_le _)
  exact ⟨B,fun i => by simpa [Real.norm_eq_abs] using hB i 0 rfl⟩

theorem uj_succ [FiniteDimensional ℝ E] (h : UJ {0} 0 u)
    (hd : ∀ e, UJ {0} n (diff u e)) : UJ {0} (n+1) u := by
  refine ⟨h.sm,fun j hj => ?_⟩
  cases j with
  | zero => exact h.bd 0 le_rfl
  | succ j =>
    have hu (z : Fin (j+1) → E) : ∃ M : ℝ, ∀ i, |compJet z (u i) 0| ≤ M := by
      obtain ⟨B,_,hb⟩ := UJ.bound (hd (z (Fin.last j))) j (by omega)
      refine ⟨‖ev (Fin.init z)‖ * B,fun i => ?_⟩
      rw [jet_succ (h.sm i 0 rfl) z]
      exact ((val_grad ((hd (z (Fin.last j))).sm i 0 rfl) (Fin.init z)).1).trans
        (mul_le_mul_of_nonneg_left (hb i 0 rfl) (norm_nonneg _))
    obtain ⟨S,b,_,hb,_,hl,_⟩ := frame E (j+1)
    choose M hm using hu
    refine ⟨Real.sqrt ((∑ z ∈ S, M z ^ 2) / b),Real.sqrt_nonneg _,?_⟩
    rintro i x (rfl : x = 0)
    simp only [Pi.one_apply,mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hb,mul_comm]
    apply (hl _).trans
    exact Finset.sum_le_sum fun z _ => by
      simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) (hm z i) 2

def euler (L : Dual E) (e : E) (a : ℝ) (u : I → E → ℝ) (i : I) (x : E) :=
  a * u i x + L x * diff u e i x

theorem euler_diff {i : I} {x : E} (hu : ContDiffAt ℝ ∞ (u i) x) (w : E) :
    diff (euler L e a u) w i x =
      euler L e a (diff u w) i x + L w * diff u e i x := by
  have hd := hu.differentiableAt (by simp)
  have he := (dir_smooth hu e).differentiableAt (by simp)
  have hf : DifferentiableAt ℝ L x := L.differentiableAt
  change fderiv ℝ (fun y => a * u i y + L y * dir e (u i) y) x w =
    a * dir w (u i) x + L x * dir e (dir w (u i)) x + L w * dir e (u i) x
  rw [fderiv_fun_add (hd.const_mul a) (hf.fun_mul he),fderiv_const_mul hd,
    fderiv_fun_mul hf he,L.fderiv,commute hu e w]
  simp only [add_apply,smul_apply,smul_eq_mul,dir]
  ring

theorem euler_zero (ha : 0 < a) (hu : Smooth u) (hh : UJ {0} n (euler L e a u)) :
    UJ {0} 0 u := by
  obtain ⟨B,hB⟩ := uj_value hh
  apply uj_zero hu (B := B/a)
  intro i
  rw [le_div_iff₀ ha,mul_comm]
  simpa [euler,abs_mul,abs_of_pos ha] using hB i

theorem euler_inv [FiniteDimensional ℝ E] (hl : L e = 1) (ha : 0 < a) (hu : Smooth u)
    (hh : UJ {0} n (euler L e a u)) : UJ {0} n u := by
  induction n generalizing a u with
  | zero => exact euler_zero ha hu hh
  | succ n ih =>
    have hd (w) : UJ {0} n (diff (euler L e a u) w) := hh.dir le_rfl w
    have h₁ : UJ {0} n (diff u e) := by
      apply ih (a := a+1) (by positivity) (hu.diff e)
      apply (hd e).congr
      rintro i x (rfl : x = 0)
      filter_upwards [hu i] with y hy
      rw [euler_diff hy,hl]
      unfold euler
      ring
    apply uj_succ (euler_zero ha hu hh)
    intro w
    apply ih ha (hu.diff w)
    apply ((hd w).sub (uj_const_mul h₁ (L w))).congr
    rintro i x (rfl : x = 0)
    filter_upwards [hu i] with y hy
    rw [euler_diff hy,add_sub_cancel_right]

theorem divide [FiniteDimensional ℝ E] (hl : L e = 1) (hu : Smooth u)
    (hh : UJ {0} (n+1) (fun i x => L x * u i x)) : UJ {0} n u := by
  apply euler_inv hl zero_lt_one hu
  apply (hh.dir le_rfl e).congr
  rintro i x (rfl : x = 0)
  filter_upwards [hu i] with y hy
  rw [fderiv_fun_mul L.differentiableAt (hy.differentiableAt (by simp)),L.fderiv]
  simp only [euler,diff,dir,add_apply,smul_apply,smul_eq_mul,hl]
  ring

end Submission.Obl.Clifford__gaussianProfile.Orbit
