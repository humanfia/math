import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Euclid
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1E5

/-!
# The energy inequality (worker CoreB1)

The regularized vector field `Gr ε f = J_ε (F (J_ε f))`, with `F f = k + e^{-2f} (L f - K)`, and
the two estimates the time-dependent argument needs:

* `energy_ineq`: the derivative of the energy of order `n` along `Gr ε` is bounded by
  `C (energy (max (n-1) n₀)) * (1 + energy n)` for `n ≥ 10`, uniformly in `ε ∈ (0,1]` (here `n₀ = 10`);
* `l2_diff`: the `L²` distance of two regularized flows grows at most exponentially, up to
  `O(ε + δ)`.

The helper lemmas live in the files `An/CoreB1*.lean` (namespace `B1`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- The pairing of the `j`-th derivatives of `g` and `h` at `z` (Hilbert–Schmidt, standard
basis). -/
noncomputable def hsPair (j : ℕ) (g h : R2 → ℝ) (z : R2) : ℝ :=
  ∑ wd : Fin j → Fin 2,
    iteratedFDeriv ℝ j g z (fun m => eb (wd m)) * iteratedFDeriv ℝ j h z (fun m => eb (wd m))

/-- The fixed base order of the energy estimates. -/
def n₀ : ℕ := 10

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

namespace Atlas

/-- The nonlinearity `F f = k + e^{-2f} (L f - K)`. -/
noncomputable def Fop (P : EllOp A) (K : M → ℝ) (k : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  k + Real.exp (-2 * f x) * (P.op f x - K x)

/-- The regularized vector field `J_ε (F (J_ε f))`. -/
noncomputable def Gr (P : EllOp A) (K : M → ℝ) (k : ℝ) (ε : ℝ) (f : M → ℝ) : M → ℝ :=
  A.J ε (A.Fop P K k (A.J ε f))

/-- The derivative of `energy n` at `f` in the direction `g`. -/
noncomputable def denergy (n : ℕ) (f g : M → ℝ) : ℝ :=
  ∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1), 2 * hsPair j (A.hat i f) (A.hat i g) z

end Atlas

/-- The energy inequality along the regularized vector field. -/
theorem energy_ineq (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ)
    (n : ℕ) (hn : 10 ≤ n) : ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f : M → ℝ, A.Smooth f →
    A.denergy n f (A.Gr P K k ε f) ≤ C (A.energy (max (n - 1) n₀) f) * (1 + A.energy n f) := by
  choose c hc using fun N : ℕ => B1.regularized_energy_bound A P hP hK k n hn (N : ℝ)
  refine ⟨B1.env c, B1.env_mono c, ?_⟩
  intro ε hε hε1 f hf
  have hR : A.energy (max (n - 1) 10) f ≤ (⌈A.energy (max (n - 1) 10) f⌉₊ : ℝ) := Nat.le_ceil _
  have hb := (hc ⌈A.energy (max (n - 1) 10) f⌉₊).2 hε hε1 f hf hR
  change A.denergy n f (A.Gr P K k ε f) ≤ c ⌈A.energy (max (n - 1) 10) f⌉₊ *
    (1 + A.energy n f) at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (B1.env_ge c _) (by
    have := energy_nonneg A n f
    linarith))

/-- The `L²` difference inequality for two regularized flows. -/
theorem l2_diff (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ) :
    ∃ C : ℝ → ℝ, Monotone C ∧ ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∀ f g : M → ℝ, A.Smooth f → A.Smooth g →
    2 * A.integral ((f - g) * (A.Gr P K k ε f - A.Gr P K k δ g)) ≤
      C (max (A.energy n₀ f) (A.energy n₀ g)) * (A.integral ((f - g) ^ 2) + ε + δ) := by
  have h := fun N : ℕ => B1.l2_main A P hP hK k (N : ℝ)
  choose c hc using h
  refine ⟨B1.env c, B1.env_mono c, ?_⟩
  intro ε δ hε hε1 hδ hδ1 f g hf hg
  set q := max (A.energy n₀ f) (A.energy n₀ g) with hq_def
  have hq : q ≤ (⌈q⌉₊ : ℝ) := Nat.le_ceil q
  have hRf : A.energy 10 f ≤ (⌈q⌉₊ : ℝ) := (le_max_left (A.energy n₀ f) _).trans hq
  have hRg : A.energy 10 g ≤ (⌈q⌉₊ : ℝ) := (le_max_right _ (A.energy n₀ g)).trans hq
  have key := hc ⌈q⌉₊ hε hε1 hδ hδ1 f g hf hg hRf hRg
  have hW : 0 ≤ A.integral ((f - g) ^ 2) + ε + δ := by
    have := B1.int_sq_nonneg A (fun x => f x - g x)
    have h1 : A.integral (fun x => (f x - g x) ^ 2) = A.integral ((f - g) ^ 2) := rfl
    linarith
  calc 2 * A.integral ((f - g) * (A.Gr P K k ε f - A.Gr P K k δ g))
      = 2 * A.integral ((f - g) * (A.J ε (B1.Fx A P K k (A.J ε f)) -
          A.J δ (B1.Fx A P K k (A.J δ g)))) := rfl
    _ ≤ c ⌈q⌉₊ * (A.integral ((f - g) ^ 2) + ε + δ) := key
    _ ≤ B1.env c q * (A.integral ((f - g) ^ 2) + ε + δ) :=
        mul_le_mul_of_nonneg_right (B1.env_ge c q) hW

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
