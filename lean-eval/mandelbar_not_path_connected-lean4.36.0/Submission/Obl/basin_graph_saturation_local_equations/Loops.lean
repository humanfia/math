import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Rotation

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Loops of period-one curves and their mutual position

A continuous `η : ℝ → ℂ` with `η (s + 1) = η s + 1` projects to the loop `exp (2πi η)` in `ℂ*`,
which winds once around `0` (`periodLoop`). Two disjoint loops cannot each wind around every point
of the other: at a point of largest modulus of their union, the outward radial ray misses the
other loop (`not_mutually_inside`).
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Submission.Seed.MandelbrotConnected.Winding
open Complex Set Filter Topology
open scoped unitInterval

noncomputable section

/-- **Two disjoint loops are not each inside the other.** -/
theorem not_mutually_inside (g g' : C(Circle, ℂ)) (hdisj : ∀ s t, g s ≠ g' t)
    (h1 : ∀ t, windAbout g (g' t) (fun s => hdisj s t) ≠ 0)
    (h2 : ∀ s, windAbout g' (g s) (fun t h => hdisj s t h.symm) ≠ 0) : False := by
  obtain ⟨s₀, -, hs₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp g.continuous).continuousOn
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp g'.continuous).continuousOn
  have hmax : ∀ s, ‖g s‖ ≤ ‖g s₀‖ := fun s => hs₀ (mem_univ s)
  have hmax' : ∀ t, ‖g' t‖ ≤ ‖g' t₀‖ := fun t => ht₀ (mem_univ t)
  -- the radial ray from a point `P` of largest modulus of `L` misses the loop `L'`
  have key : ∀ (L L' : C(Circle, ℂ)) (P : ℂ), (∀ t, L' t ≠ P) → (∀ t, ‖L' t‖ ≤ ‖P‖) →
      ∀ hP : (∀ t, L' t ≠ P), windAbout L' P hP = 0 := by
    intro L L' P hP hle _
    have hPpos : 0 < ‖P‖ := by
      rcases (norm_nonneg P).eq_or_lt with h | h
      · exfalso
        have h0 : P = 0 := norm_eq_zero.mp h.symm
        have := hle 1
        rw [← h, norm_le_zero_iff] at this
        exact hP 1 (this.trans h0.symm)
      · exact h
    let p : C(I, ℂ) := ⟨fun τ => ((1 + (τ : ℝ) : ℝ) : ℂ) * P, by fun_prop⟩
    have hp : ∀ τ t, L' t ≠ p τ := by
      intro τ t h
      rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
      · have hτ : (τ : ℝ) = 0 := h0.symm
        simp only [p, ContinuousMap.coe_mk, hτ, add_zero, ofReal_one, one_mul] at h
        exact hP t h
      · have h1 : ‖L' t‖ = (1 + τ) * ‖P‖ := by
          rw [h]; simp only [p, ContinuousMap.coe_mk, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          rw [abs_of_pos (by linarith)]
        have := hle t
        nlinarith
    have hW1 : windAbout L' (p 1) (hp 1) = 0 := by
      apply windAbout_eq_zero_of_large
      intro t
      have := hle t
      simp only [p, ContinuousMap.coe_mk, Set.Icc.coe_one, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      norm_num
      linarith
    have h01 := windAbout_path L' p hp
    have e0 : p 0 = P := by simp [p]
    have hc : windAbout L' (p 0) (hp 0) =
        windAbout L' P (fun t h => hp 0 t (h.trans e0.symm)) := by
      unfold windAbout; exact winding_congr (by rw [e0]) _ _
    rw [hc, hW1] at h01
    exact h01
  rcases le_total ‖g' t₀‖ ‖g s₀‖ with h | h
  · -- the largest modulus is attained on `g`
    exact h2 s₀ (key g g' (g s₀) (fun t ht => hdisj s₀ t ht.symm)
      (fun t => (hmax' t).trans h) _)
  · exact h1 t₀ (key g' g (g' t₀) (fun s hs => hdisj s t₀ hs) (fun s => (hmax s).trans h) _)

section PeriodLoop

variable {η : ℝ → ℂ}

/-- The periodic part of the logarithm of `exp (2πi η)`. -/
def periodLog (η : ℝ → ℂ) (hη : Continuous η) : C(ℝ, ℂ) :=
  ⟨fun t => 2 * Real.pi * Complex.I * (η (t / (2 * Real.pi)) - ((t / (2 * Real.pi) : ℝ) : ℂ)),
    by fun_prop⟩

lemma periodLog_periodic (hη : Continuous η) (h1 : ∀ s, η (s + 1) = η s + 1) (t : ℝ) :
    periodLog η hη (t + 2 * Real.pi) = periodLog η hη t := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [periodLog, ContinuousMap.coe_mk]
  rw [show (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 by field_simp, h1]
  push_cast
  ring

/-- The periodic factor `exp (2πi (η - id))` of the loop, as a map on the circle. -/
def periodFactor (η : ℝ → ℂ) (hη : Continuous η) (h1 : ∀ s, η (s + 1) = η s + 1) :
    C(Circle, ℂ) :=
  let hper : Function.Periodic (fun t : ℝ => Complex.exp (periodLog η hη t)) (2 * Real.pi) :=
    fun t => by simp only [periodLog_periodic hη h1]
  let A' : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr
      (Complex.continuous_exp.comp (periodLog η hη).continuous)⟩
  A'.comp ⟨AddCircle.homeomorphCircle'.symm, AddCircle.homeomorphCircle'.symm.continuous⟩

/-- The loop `exp (2πi η)` of a period-one curve, as a map on the circle. -/
def periodLoop (η : ℝ → ℂ) (hη : Continuous η) (h1 : ∀ s, η (s + 1) = η s + 1) :
    C(Circle, ℂ) :=
  periodFactor η hη h1 * circleCoe

variable (hη : Continuous η) (h1 : ∀ s, η (s + 1) = η s + 1)

lemma periodFactor_exp (t : ℝ) :
    periodFactor η hη h1 (Circle.exp t) = Complex.exp (periodLog η hη t) := by
  have he : AddCircle.homeomorphCircle'.symm (Circle.exp t) = (t : AddCircle (2 * Real.pi)) := by
    rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
  simp only [periodFactor, ContinuousMap.comp_apply, ContinuousMap.coe_mk, he]
  rfl

lemma periodLoop_exp (t : ℝ) :
    periodLoop η hη h1 (Circle.exp t) =
      Complex.exp (2 * Real.pi * Complex.I * η (t / (2 * Real.pi))) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [periodLoop, ContinuousMap.mul_apply, periodFactor_exp, circleCoe_apply,
    Circle.coe_exp, periodLog, ContinuousMap.coe_mk, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

/-- Every point of the loop is `exp (2πi η s)`, and conversely. -/
lemma periodLoop_eq_iff (p : ℂ) :
    (∃ z, periodLoop η hη h1 z = p) ↔ ∃ s : ℝ, Complex.exp (2 * Real.pi * Complex.I * η s) = p := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * Real.pi), (periodLoop_exp hη h1 t).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨Circle.exp (s * (2 * Real.pi)), ?_⟩
    rw [periodLoop_exp hη h1]
    congr 3
    field_simp

lemma periodLoop_ne_zero (z : Circle) : periodLoop η hη h1 z ≠ 0 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [periodLoop_exp hη h1]; exact Complex.exp_ne_zero _

/-- The loop of a period-one curve winds once around `0`. -/
theorem winding_periodLoop :
    winding (periodLoop η hη h1) (periodLoop_ne_zero hη h1) = 1 := by
  set A := periodFactor η hη h1 with hAdef
  have hA0 : ∀ z, A z ≠ 0 := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hAdef, periodFactor_exp]; exact Complex.exp_ne_zero _
  have hAw : winding A hA0 = 0 := by
    apply winding_eq_of_hasWinding
    refine ⟨periodLog η hη, fun t => (periodFactor_exp hη h1 t).symm, ?_⟩
    have := periodLog_periodic hη h1 (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    rw [this]; simp
  have heq : periodLoop η hη h1 = A * circleCoe := rfl
  rw [winding_congr heq _ (fun z => mul_ne_zero (hA0 z) (circleCoe_ne_zero z)),
    winding_mul A circleCoe hA0 circleCoe_ne_zero, hAw, winding_circleCoe, zero_add]

/-- Points closer to `0` than the whole loop are wound around once. -/
theorem windAbout_periodLoop_of_small {p : ℂ}
    (hp : ∀ z, ‖p‖ < ‖periodLoop η hη h1 z‖) :
    windAbout (periodLoop η hη h1) p (fun z h => (hp z).ne' (by rw [h])) = 1 := by
  set Γ := periodLoop η hη h1 with hΓ
  let q : C(I, ℂ) := ⟨fun τ => ((τ : ℝ) : ℂ) * p, by fun_prop⟩
  have hq : ∀ τ z, Γ z ≠ q τ := by
    intro τ z h
    have h2 : ‖Γ z‖ ≤ ‖p‖ := by
      rw [h]; simp only [q, ContinuousMap.coe_mk, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg τ.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) τ.2.2
    exact absurd (hp z) (not_lt.mpr h2)
  have hpath := windAbout_path Γ q hq
  have e0 : q 0 = 0 := by simp [q]
  have e1 : q 1 = p := by simp [q]
  have hc0 : windAbout Γ (q 0) (hq 0) = windAbout Γ 0 (periodLoop_ne_zero hη h1) := by
    unfold windAbout; exact winding_congr (by rw [e0]) _ _
  have hc1 : windAbout Γ (q 1) (hq 1) = windAbout Γ p (fun z h => (hp z).ne' (by rw [h])) := by
    unfold windAbout; exact winding_congr (by rw [e1]) _ _
  rw [hc0, hc1, windAbout_zero, winding_periodLoop] at hpath
  exact hpath.symm

end PeriodLoop

end

end Submission.Obl.basin_graph_saturation_local_equations
