import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1L2

/-!
# Helpers on `M`: reference integral, energies, monotone envelopes (worker CoreB1)
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

/-! ### Monotone envelopes -/

/-- A monotone envelope of a sequence of constants. -/
noncomputable def env (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑ m ∈ Finset.range (⌈s⌉₊ + 1), |c m|

theorem env_mono (c : ℕ → ℝ) : Monotone (env c) := by
  intro s t hst
  unfold env
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.range_subset_range.2 (by have := Nat.ceil_mono hst; omega)
  · intro _ _ _; exact abs_nonneg _

theorem env_ge (c : ℕ → ℝ) (s : ℝ) : c ⌈s⌉₊ ≤ env c s := by
  unfold env
  exact (le_abs_self _).trans (Finset.single_le_sum (f := fun m => |c m|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_self _)))

theorem env_nonneg (c : ℕ → ℝ) (s : ℝ) : 0 ≤ env c s :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-! ### Words and congruence -/

theorem hs2_congr {f g : R2 → ℝ} {z : R2} (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    hs2 j f z = hs2 j g z := by
  unfold hs2
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem nD_congr {f g : R2 → ℝ} {z : R2} (h : f =ᶠ[𝓝 z] g) (j : ℕ) : nD j f z = nD j g z := by
  unfold nD
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem dw_congr {f g : R2 → ℝ} {z : R2} (h : f =ᶠ[𝓝 z] g) {j : ℕ} (wd : Fin j → Fin 2) :
    dw wd f z = dw wd g z := by
  unfold dw
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-! ### The reference integral -/

theorem int_add' (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g) :
    A.integral (fun x => f x + g x) = A.integral f + A.integral g :=
  integral_add A f g hf hg

theorem int_const_mul (c : ℝ) (f : M → ℝ) :
    A.integral (fun x => c * f x) = c * A.integral f :=
  integral_smul A c f

theorem int_sub' (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g) :
    A.integral (fun x => f x - g x) = A.integral f - A.integral g := by
  have e : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  have h1 : A.integral (fun x => f x + (-1) * g x) =
      A.integral f + A.integral (fun x => (-1) * g x) :=
    int_add' A f (fun x => (-1) * g x) hf (by fun_prop)
  rw [e, h1, int_const_mul]
  ring

theorem int_mono' (f g : M → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ≤ g x) : A.integral f ≤ A.integral g :=
  integral_mono A f g hf hg h

theorem int_two_mul_le (a b : M → ℝ) (ha : Continuous a) (hb : Continuous b) :
    2 * A.integral (fun x => a x * b x) ≤
      A.integral (fun x => a x ^ 2) + A.integral (fun x => b x ^ 2) := by
  have h1 : 2 * A.integral (fun x => a x * b x) = A.integral (fun x => 2 * (a x * b x)) :=
    (int_const_mul A 2 _).symm
  have h2 : A.integral (fun x => a x ^ 2) + A.integral (fun x => b x ^ 2) =
      A.integral (fun x => a x ^ 2 + b x ^ 2) :=
    (int_add' A (fun x => a x ^ 2) (fun x => b x ^ 2) (by fun_prop) (by fun_prop)).symm
  rw [h1, h2]
  apply int_mono' A _ _ (by fun_prop) (by fun_prop)
  intro x
  nlinarith [sq_nonneg (a x - b x)]

theorem int_sq_sub_le (a b : M → ℝ) (ha : Continuous a) (hb : Continuous b) :
    A.integral (fun x => (a x - b x) ^ 2) ≤
      2 * A.integral (fun x => a x ^ 2) + 2 * A.integral (fun x => b x ^ 2) := by
  have h1 : 2 * A.integral (fun x => a x ^ 2) = A.integral (fun x => 2 * a x ^ 2) :=
    (int_const_mul A 2 _).symm
  have h2 : 2 * A.integral (fun x => b x ^ 2) = A.integral (fun x => 2 * b x ^ 2) :=
    (int_const_mul A 2 _).symm
  have h3 : A.integral (fun x => 2 * a x ^ 2) + A.integral (fun x => 2 * b x ^ 2) =
      A.integral (fun x => 2 * a x ^ 2 + 2 * b x ^ 2) :=
    (int_add' A (fun x => 2 * a x ^ 2) (fun x => 2 * b x ^ 2) (by fun_prop) (by fun_prop)).symm
  rw [h1, h2, h3]
  apply int_mono' A _ _ (by fun_prop) (by fun_prop)
  intro x
  nlinarith [sq_nonneg (a x + b x)]

theorem int_sq_add3_le (a b c : M → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) :
    A.integral (fun x => (a x + b x + c x) ^ 2) ≤
      3 * A.integral (fun x => a x ^ 2) + 3 * A.integral (fun x => b x ^ 2) +
        3 * A.integral (fun x => c x ^ 2) := by
  have h1 : 3 * A.integral (fun x => a x ^ 2) = A.integral (fun x => 3 * a x ^ 2) :=
    (int_const_mul A 3 _).symm
  have h2 : 3 * A.integral (fun x => b x ^ 2) = A.integral (fun x => 3 * b x ^ 2) :=
    (int_const_mul A 3 _).symm
  have h3 : 3 * A.integral (fun x => c x ^ 2) = A.integral (fun x => 3 * c x ^ 2) :=
    (int_const_mul A 3 _).symm
  have h4 : A.integral (fun x => 3 * a x ^ 2) + A.integral (fun x => 3 * b x ^ 2) =
      A.integral (fun x => 3 * a x ^ 2 + 3 * b x ^ 2) :=
    (int_add' A (fun x => 3 * a x ^ 2) (fun x => 3 * b x ^ 2) (by fun_prop) (by fun_prop)).symm
  have h5 : A.integral (fun x => 3 * a x ^ 2 + 3 * b x ^ 2) +
      A.integral (fun x => 3 * c x ^ 2) =
      A.integral (fun x => 3 * a x ^ 2 + 3 * b x ^ 2 + 3 * c x ^ 2) :=
    (int_add' A (fun x => 3 * a x ^ 2 + 3 * b x ^ 2) (fun x => 3 * c x ^ 2) (by fun_prop)
      (by fun_prop)).symm
  rw [h1, h2, h3, h4, h5]
  apply int_mono' A _ _ (by fun_prop) (by fun_prop)
  intro x
  nlinarith [sq_nonneg (a x - b x), sq_nonneg (b x - c x), sq_nonneg (a x - c x)]

theorem int_sq_nonneg (a : M → ℝ) : 0 ≤ A.integral (fun x => a x ^ 2) :=
  integral_nonneg A _ fun x => sq_nonneg _

/-! ### Energies -/

theorem dpart_sub {a b : M → ℝ} (ha : A.Smooth a) (hb : A.Smooth b) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin 2) :
    A.dpart i wd (a - b) = fun x => A.dpart i wd a x - A.dpart i wd b x := by
  funext x
  by_cases hx : x ∈ (A.ch i).source
  · have hz := (A.ch i).map_source hx
    rw [dpart_eq, dpart_eq, dpart_eq, hat_sub,
      dw_sub (hat_contDiffAt A ha i hz) (hat_contDiffAt A hb i hz) wd]
    ring
  · have : A.σ i x = 0 := sig_zero_of A (fun h => hx (A.σ_supp i h))
    rw [dpart_eq, dpart_eq, dpart_eq, this]
    ring

theorem energy_sub_le (k : ℕ) {a b : M → ℝ} (ha : A.Smooth a) (hb : A.Smooth b) :
    A.energy k (a - b) ≤ 2 * A.energy k a + 2 * A.energy k b := by
  rw [energy_eq A k _ (smooth_sub A ha hb), energy_eq A k _ ha, energy_eq A k _ hb,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun wd _ => ?_
  rw [dpart_sub A ha hb]
  exact int_sq_sub_le A _ _ (dpart_cont A ha i wd) (dpart_cont A hb i wd)

theorem energy_le_of_mono {k k' : ℕ} (h : k ≤ k') {f : M → ℝ} (hf : A.Smooth f) :
    A.energy k f ≤ A.energy k' f := energy_mono A h f hf

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
