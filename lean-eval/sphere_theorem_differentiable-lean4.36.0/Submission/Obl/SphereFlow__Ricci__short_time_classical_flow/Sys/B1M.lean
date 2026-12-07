import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Ibp

/-!
# Helpers on `M`: reference integral, energies, monotone envelopes (layer B1)

Port of o071's `An/CoreB1M.lean` to `Rn d` (the congruence lemmas `hs2_congr`, `nD_congr`,
`dw_congr` of that file are in `Sys/B1Tame.lean`). Importing this file gives the whole
pointwise/chart layer `B1Gen → B1Tame → B1Chart → B1Ibp → B1M`.

* `env c`: a monotone envelope of a sequence of constants (`env_mono`, `env_ge`, `env_nonneg`).
* The reference integral: `int_add'`, `int_const_mul`, `int_sub'`, `int_mono'`, `int_two_mul_le`,
  `int_sq_sub_le`, `int_sq_add3_le`, `int_sq_nonneg`.
* Energies: `dpart_sub`, `energy_sub_le : energy k (a - b) ≤ 2 energy k a + 2 energy k b`,
  `energy_le_of_mono`, and for tuples `venergy_le_of_mono`, `energy_le_sum`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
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

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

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
    (int_add' A (fun x => 2 * a x ^ 2) (fun x => 2 * b x ^ 2) (by fun_prop)
      (by fun_prop)).symm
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
    (int_add' A (fun x => 3 * a x ^ 2) (fun x => 3 * b x ^ 2) (by fun_prop)
      (by fun_prop)).symm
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
  integral_nonneg A _ fun _ => sq_nonneg _

/-! ### Energies -/

theorem dpart_sub {a b : M → ℝ} (ha : A.Smooth a) (hb : A.Smooth b) (i : A.ι) {j : ℕ}
    (wd : Fin j → Fin d) :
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

/-- Monotonicity of the energy of a tuple in the order. -/
theorem venergy_le_of_mono {N : ℕ} {k k' : ℕ} (h : k ≤ k') {u : Fin N → M → ℝ}
    (hu : ∀ β, A.Smooth (u β)) : ∑ β, A.energy k (u β) ≤ ∑ β, A.energy k' (u β) :=
  Finset.sum_le_sum fun β _ => energy_mono A h (u β) (hu β)

/-- The energy of one component is bounded by the energy of the tuple. -/
theorem energy_le_sum {N : ℕ} (k : ℕ) (u : Fin N → M → ℝ) (β : Fin N) :
    A.energy k (u β) ≤ ∑ β, A.energy k (u β) :=
  Finset.single_le_sum (f := fun β => A.energy k (u β)) (fun β _ => energy_nonneg A k (u β))
    (Finset.mem_univ β)

end B1
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
