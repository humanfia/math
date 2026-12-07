import Submission.Port.RealIrreducible
import Mathlib
import Submission.Seed.MandelbrotConnected.Winding
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

-- v4.36 port: noncomputable section
noncomputable section


/-!
# A curve of period one meets its half-translate

If `η : ℝ → ℂ` is continuous with `η (s + 1) = η s + 1`, then `η s = η t + 1/2` for some
`s, t`. The loop `Γ = exp (2πi η)` winds once around `0`. If `Γ` missed `-Γ`, the winding number
of `Γ` would be constant along `-Γ`; it is `0` at the image of a point of maximal modulus (the
outward ray misses `Γ`) and `1` at the image of a point of minimal modulus (the segment to `0`
misses `Γ`).
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Submission.Seed.MandelbrotConnected.Winding
open Complex Set Filter Topology
open scoped unitInterval

noncomputable section

/-- The winding number of a loop about a point it misses. -/
def windAbout (g : C(Circle, ℂ)) (p : ℂ) (hp : ∀ z, g z ≠ p) : ℤ :=
  winding (g - ContinuousMap.const Circle p) (fun z => by
    simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
    exact sub_ne_zero.2 (hp z))

/-- The winding number is constant along a path of points missed by the loop. -/
theorem windAbout_path (g : C(Circle, ℂ)) (p : C(I, ℂ)) (hp : ∀ τ z, g z ≠ p τ) :
    windAbout g (p 0) (hp 0) = windAbout g (p 1) (hp 1) := by
  let H : C(I × Circle, ℂ) :=
    ⟨fun x => g x.2 - p x.1, (g.continuous.comp continuous_snd).sub (p.continuous.comp continuous_fst)⟩
  have hH : ∀ x, H x ≠ 0 := fun x => sub_ne_zero.2 (hp x.1 x.2)
  have h := winding_homotopy H hH
  dsimp only at h
  have e0 : g - ContinuousMap.const Circle (p 0) =
      H.comp ((ContinuousMap.const Circle (0 : I)).prodMk (ContinuousMap.id Circle)) := by
    ext z; simp [H]
  have e1 : g - ContinuousMap.const Circle (p 1) =
      H.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id Circle)) := by
    ext z; simp [H]
  unfold windAbout
  rw [winding_congr e0 _ (fun z => by exact hH (0, z)),
    winding_congr e1 _ (fun z => by exact hH (1, z))]
  exact h

/-- Points beyond the maximal modulus of the loop have winding number zero. -/
theorem windAbout_eq_zero_of_large (g : C(Circle, ℂ)) (p : ℂ) (hlt : ∀ z, ‖g z‖ < ‖p‖) :
    windAbout g p (fun z h => (hlt z).ne (by rw [h])) = 0 := by
  have hp0 : p ≠ 0 := by
    intro h
    have := hlt 1
    rw [h, norm_zero] at this
    exact absurd this (not_lt.2 (norm_nonneg _))
  let H : C(I × Circle, ℂ) :=
    ⟨fun x => ((x.1 : ℝ) : ℂ) * g x.2 - p,
      ((continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
        (g.continuous.comp continuous_snd)).sub continuous_const⟩
  have hH : ∀ x, H x ≠ 0 := by
    intro x h
    have h1 : ((x.1 : ℝ) : ℂ) * g x.2 = p := sub_eq_zero.1 h
    have h2 : ‖((x.1 : ℝ) : ℂ) * g x.2‖ ≤ ‖g x.2‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.1.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) x.1.2.2
    rw [h1] at h2
    exact absurd (hlt x.2) (not_lt.2 h2)
  have h := winding_homotopy H hH
  dsimp only at h
  have e1 : g - ContinuousMap.const Circle p =
      H.comp ((ContinuousMap.const Circle (1 : I)).prodMk (ContinuousMap.id Circle)) := by
    ext z; simp [H]
  unfold windAbout
  rw [winding_congr e1 _ (fun z => by exact hH (1, z)), ← h]
  apply winding_eq_of_hasWinding
  refine ⟨ContinuousMap.const ℝ (Complex.log (-p)), fun t => ?_, by simp⟩
  simp [H, Complex.exp_log (neg_ne_zero.2 hp0)]

/-- The winding number about `0`. -/
theorem windAbout_zero (g : C(Circle, ℂ)) (hg : ∀ z, g z ≠ 0) :
    windAbout g 0 hg = winding g hg :=
  winding_congr (by ext z; simp) _ _

/-- The integer translates of a curve of period one. -/
lemma add_int_of_add_one {η : ℝ → ℂ} (h1 : ∀ s, η (s + 1) = η s + 1) (s : ℝ) (k : ℤ) :
    η (s + k) = η s + k := by
  induction k using Int.induction_on generalizing s with
  | zero => simp
  | succ n ih =>
    have := h1 (s + n)
    push_cast at ih ⊢
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := h1 (s + (-(n : ℝ) - 1))
    rw [show s + (-(n : ℝ) - 1) + 1 = s + -(n : ℝ) by ring] at this
    push_cast at ih ⊢
    rw [ih] at this
    linear_combination -this

/-- **A curve of period one meets each of its real translates.** -/
theorem exists_translate {η : ℝ → ℂ} (hη : Continuous η)
    (h1 : ∀ s, η (s + 1) = η s + 1) (c : ℝ) : ∃ s t : ℝ, η s = η t + c := by
  by_contra hne
  push Not at hne
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  -- the periodic part of the logarithm of `Γ`
  let L0 : C(ℝ, ℂ) :=
    ⟨fun t => 2 * Real.pi * Complex.I * (η (t / (2 * Real.pi)) - ((t / (2 * Real.pi) : ℝ) : ℂ)),
      by fun_prop⟩
  have hL0per : ∀ t, L0 (t + 2 * Real.pi) = L0 t := by
    intro t
    simp only [L0, ContinuousMap.coe_mk]
    rw [show (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 by field_simp, h1]
    push_cast
    ring
  have hper : Function.Periodic (fun t : ℝ => Complex.exp (L0 t)) (2 * Real.pi) := by
    intro t; simp only [hL0per]
  let A' : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hper.lift, continuous_coinduced_dom.mpr (Complex.continuous_exp.comp L0.continuous)⟩
  let A : C(Circle, ℂ) := A'.comp
    ⟨AddCircle.homeomorphCircle'.symm, AddCircle.homeomorphCircle'.symm.continuous⟩
  have hA : ∀ t : ℝ, A (Circle.exp t) = Complex.exp (L0 t) := by
    intro t
    have he : AddCircle.homeomorphCircle'.symm (Circle.exp t) = (t : AddCircle (2 * Real.pi)) := by
      rw [← AddCircle.homeomorphCircle'_apply_mk, Homeomorph.symm_apply_apply]
    simp only [A, A', ContinuousMap.comp_apply, ContinuousMap.coe_mk, he,
      Function.Periodic.lift_coe]
  have hA0 : ∀ z, A z ≠ 0 := by
    intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hA]; exact Complex.exp_ne_zero _
  have hAw : winding A hA0 = 0 := by
    apply winding_eq_of_hasWinding
    refine ⟨L0, fun t => (hA t).symm, ?_⟩
    have := hL0per (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this
    rw [this]; simp
  -- the loop `Γ = exp (2πi η)`
  let Γ : C(Circle, ℂ) := A * circleCoe
  have hΓ : ∀ t : ℝ, Γ (Circle.exp t) =
      Complex.exp (2 * Real.pi * Complex.I * η (t / (2 * Real.pi))) := by
    intro t
    simp only [Γ, ContinuousMap.mul_apply, hA, circleCoe_apply, Circle.coe_exp, L0,
      ContinuousMap.coe_mk, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hΓ0 : ∀ z, Γ z ≠ 0 := fun z => mul_ne_zero (hA0 z) (circleCoe_ne_zero z)
  have hΓw : winding Γ hΓ0 = 1 := by
    rw [winding_mul A circleCoe hA0 circleCoe_ne_zero, hAw, winding_circleCoe, zero_add]
  -- `Γ` misses its rotation by `λ = exp (2πic)`
  set lam : ℂ := Complex.exp (2 * Real.pi * Complex.I * c) with hlam
  have hlamn : ‖lam‖ = 1 := by
    rw [hlam, Complex.norm_exp]; simp
  have hanti : ∀ z w : Circle, Γ z ≠ lam * Γ w := by
    intro z w heq
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    obtain ⟨t', rfl⟩ := Circle.exp_surjective w
    have hneg : ∀ x : ℂ, lam * Complex.exp x =
        Complex.exp (x + 2 * Real.pi * Complex.I * c) := by
      intro x; rw [hlam, Complex.exp_add]; ring
    rw [hΓ, hΓ, hneg] at heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
    apply hne (t / (2 * Real.pi)) (t' / (2 * Real.pi) + k)
    rw [add_int_of_add_one h1]
    have hI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    apply mul_left_cancel₀ hI
    linear_combination hk
  -- points of maximal and minimal modulus
  obtain ⟨zM, -, hzM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_norm.comp Γ.continuous).continuousOn
  obtain ⟨zm, -, hzm⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_norm.comp Γ.continuous).continuousOn
  set P := Γ zM with hP
  set Q := Γ zm with hQ
  have hPmax : ∀ z, ‖Γ z‖ ≤ ‖P‖ := fun z => hzM (mem_univ z)
  have hQmin : ∀ z, ‖Q‖ ≤ ‖Γ z‖ := fun z => hzm (mem_univ z)
  have hPpos : 0 < ‖P‖ := norm_pos_iff.2 (hΓ0 zM)
  have hQpos : 0 < ‖Q‖ := norm_pos_iff.2 (hΓ0 zm)
  -- winding about `λ P` vanishes: move radially outwards
  let p₁ : C(I, ℂ) := ⟨fun τ => lam * (((1 + (τ : ℝ) : ℝ) : ℂ) * P), by fun_prop⟩
  have hp₁ : ∀ τ z, Γ z ≠ p₁ τ := by
    intro τ z h
    rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
    · have hτ : (τ : ℝ) = 0 := h0.symm
      simp only [p₁, ContinuousMap.coe_mk, hτ, add_zero, ofReal_one, one_mul] at h
      exact hanti z zM h
    · have h1 : ‖Γ z‖ = (1 + τ) * ‖P‖ := by
        rw [h]; simp only [p₁, ContinuousMap.coe_mk, norm_mul, hlamn, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by linarith)]
      have := hPmax z
      nlinarith
  have hW1 : windAbout Γ (p₁ 1) (hp₁ 1) = 0 := by
    have h := windAbout_eq_zero_of_large Γ (p₁ 1) (fun z => by
      have := hPmax z
      simp only [p₁, ContinuousMap.coe_mk, Set.Icc.coe_one, norm_mul, hlamn, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
      norm_num
      linarith)
    exact h
  have hWP : windAbout Γ (p₁ 0) (hp₁ 0) = 0 := (windAbout_path Γ p₁ hp₁).trans hW1
  -- winding about `λ Q` is one: move radially to `0`
  let p₂ : C(I, ℂ) := ⟨fun τ => lam * (((τ : ℝ) : ℂ) * Q),
    continuous_const.mul ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
      continuous_const)⟩
  have hp₂ : ∀ τ z, Γ z ≠ p₂ τ := by
    intro τ z h
    rcases eq_or_lt_of_le τ.2.2 with h1 | hlt
    · have hτ : (τ : ℝ) = 1 := h1
      simp only [p₂, ContinuousMap.coe_mk, hτ, ofReal_one, one_mul] at h
      exact hanti z zm h
    · have h2 : ‖Γ z‖ = τ * ‖Q‖ := by
        rw [h]; simp only [p₂, ContinuousMap.coe_mk, norm_mul, hlamn, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg τ.2.1]
      have := hQmin z
      nlinarith
  have hW0 : windAbout Γ (p₂ 0) (hp₂ 0) = 1 := by
    have he : p₂ 0 = 0 := by simp [p₂]
    have := windAbout_zero Γ hΓ0
    rw [hΓw] at this
    have hc : windAbout Γ (p₂ 0) (hp₂ 0) = windAbout Γ 0 hΓ0 := by
      unfold windAbout; exact winding_congr (by rw [he]) _ _
    rw [hc, this]
  have hWQ : windAbout Γ (p₂ 1) (hp₂ 1) = 1 := (windAbout_path Γ p₂ hp₂).symm.trans hW0
  -- along `λ Γ`, from `λ P` to `λ Q`
  obtain ⟨tM, htM⟩ := Circle.exp_surjective zM
  obtain ⟨tm, htm⟩ := Circle.exp_surjective zm
  let p₃ : C(I, ℂ) := ⟨fun τ => lam * Γ (Circle.exp (tM + (τ : ℝ) * (tm - tM))), by fun_prop⟩
  have hp₃ : ∀ τ z, Γ z ≠ p₃ τ := fun τ z => hanti z _
  have hW3 := windAbout_path Γ p₃ hp₃
  have e0 : p₃ 0 = p₁ 0 := by
    simp only [p₃, p₁, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_mul, add_zero, htM,
      ofReal_one, one_mul, hP]
  have e1 : p₃ 1 = p₂ 1 := by
    simp only [p₃, p₂, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul,
      add_sub_cancel, htm, ofReal_one, hQ]
  have hA3 : windAbout Γ (p₃ 0) (hp₃ 0) = windAbout Γ (p₁ 0) (hp₁ 0) := by
    unfold windAbout; exact winding_congr (by rw [e0]) _ _
  have hB3 : windAbout Γ (p₃ 1) (hp₃ 1) = windAbout Γ (p₂ 1) (hp₂ 1) := by
    unfold windAbout; exact winding_congr (by rw [e1]) _ _
  rw [hA3, hB3, hWP, hWQ] at hW3
  exact absurd hW3 (by norm_num)

/-- **A curve of period one meets its half-translate.** -/
theorem exists_half_translate {η : ℝ → ℂ} (hη : Continuous η)
    (h1 : ∀ s, η (s + 1) = η s + 1) : ∃ s t : ℝ, η s = η t + 1 / 2 := by
  obtain ⟨s, t, h⟩ := exists_translate hη h1 (1 / 2)
  exact ⟨s, t, by rw [h]; push_cast; ring⟩

end

end Submission.Obl.basin_graph_saturation_local_equations
