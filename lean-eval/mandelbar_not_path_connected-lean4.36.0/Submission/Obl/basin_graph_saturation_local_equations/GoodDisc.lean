import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.AboveLoops
import Submission.Obl.basin_graph_saturation_local_equations.Boxes
import Submission.Obl.basin_graph_saturation_local_equations.SquareRoot
import Submission.Obl.basin_graph_saturation_local_equations.Extension

-- v4.36 port: noncomputable section
noncomputable section


/-!
# A good disc for the Böttcher conjugacy

Let `y` be a Julia point of the repelling cylinder above all loops of the accesses to `z`
(`AboveLoops.lean`). Every escaping point `w` near `y` lies in the box of some access `ξ`
(box covering); a path in that box from `w` to the ray of `ξ`, projected to the cylinder, misses
the loops of the other accesses, so the loop of `ξ` lies inside all other loops. Two disjoint loops
cannot each lie inside the other (`not_mutually_inside`), so all escaping points near `y` lie in
the box of one access, where `E = b'⁻¹ (θ b)` (box formula). Hence `y` is the centre of a good disc.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open Submission.Obl.root_parabolic_basin_boettcher (Escapes)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)
open Submission.Obl.periodic_escaping_access_fundamental_loop (Petal Outgoing Access exists_lift)
open scoped unitInterval

lemma cyl_eq_cyl_iff {ζ ζ' : ℂ} : cyl ζ = cyl ζ' ↔ ∃ m : ℤ, ζ = ζ' + m := by
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    refine ⟨m, mul_left_cancel₀ h2pi ?_⟩
    linear_combination hm
  · rintro ⟨m, rfl⟩
    rw [cyl, cyl, mul_add, Complex.exp_add]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * m = m * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The loop of `ξ` lies inside every other loop. -/
def InsideAll (A : Set ℂ) (Γ : ℂ → C(Circle, ℂ)) (ξ : ℂ) : Prop :=
  ∀ ξ' ∈ A, ξ' ≠ ξ → ∀ s : Circle, ∀ h : (∀ t, Γ ξ' t ≠ Γ ξ s), windAbout (Γ ξ') (Γ ξ s) h = 1

/-- **At most one loop lies inside all others.** -/
theorem insideAll_unique {A : Set ℂ} {Γ : ℂ → C(Circle, ℂ)}
    (hdisj : ∀ ξ ∈ A, ∀ ξ' ∈ A, ξ ≠ ξ' → ∀ s t, Γ ξ s ≠ Γ ξ' t)
    {ξ₁ ξ₂ : ℂ} (h₁ : ξ₁ ∈ A) (h₂ : ξ₂ ∈ A) (hi₁ : InsideAll A Γ ξ₁) (hi₂ : InsideAll A Γ ξ₂) :
    ξ₁ = ξ₂ := by
  by_contra hne
  apply not_mutually_inside (Γ ξ₁) (Γ ξ₂) (hdisj ξ₁ h₁ ξ₂ h₂ hne)
  · intro t
    rw [hi₂ ξ₁ h₁ hne t _]; exact one_ne_zero
  · intro s
    rw [hi₁ ξ₂ h₂ (Ne.symm hne) s _]; exact one_ne_zero

/-- The winding number about points near a point at distance `≥ ε` from a loop. -/
lemma windAbout_eq_of_near (g : C(Circle, ℂ)) {p₀ p : ℂ} {ε : ℝ}
    (hfar : ∀ t, ε ≤ dist (g t) p₀) (hp : dist p p₀ < ε)
    (h0 : ∀ t, g t ≠ p₀) (h1 : ∀ t, g t ≠ p) : windAbout g p h1 = windAbout g p₀ h0 := by
  let q : C(I, ℂ) := ⟨fun τ => p₀ + (τ : ℝ) * (p - p₀), by fun_prop⟩
  have hq : ∀ τ t, g t ≠ q τ := by
    intro τ t h
    have h2 := hfar t
    rw [h] at h2
    simp only [q, ContinuousMap.coe_mk, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg τ.2.1] at h2
    rw [dist_eq_norm] at hp
    have := mul_le_of_le_one_left (norm_nonneg (p - p₀)) τ.2.2
    linarith
  have hpath := windAbout_path g q hq
  have e0 : q 0 = p₀ := by simp [q]
  have e1 : q 1 = p := by simp [q]
  have hc0 : windAbout g (q 0) (hq 0) = windAbout g p₀ h0 := by
    unfold windAbout
    exact Submission.Seed.MandelbrotConnected.Winding.winding_congr (by rw [e0]) _ _
  have hc1 : windAbout g (q 1) (hq 1) = windAbout g p h1 := by
    unfold windAbout
    exact Submission.Seed.MandelbrotConnected.Winding.winding_congr (by rw [e1]) _ _
  rw [← hc0, ← hc1, hpath]

/-- **A box point wound around once by the other loops puts its loop inside them.** -/
theorem insideAll_of_box_point {A : Set ℂ} {Γ : ℂ → C(Circle, ℂ)} {ξ : ℂ} {f : ℂ → ℂ} {δ : ℝ}
    (hfc : ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → ContinuousAt f W)
    (hfray : ∀ t : ℝ, 0 < t → t < δ → ∃ s : Circle, Γ ξ s = f t)
    (havoid : ∀ ξ' ∈ A, ξ' ≠ ξ → ∀ W : ℂ, 0 < W.re → ‖W‖ < δ → ∀ t, Γ ξ' t ≠ f W)
    (hdisj : ∀ ξ' ∈ A, ξ' ≠ ξ → ∀ s t, Γ ξ' s ≠ Γ ξ t)
    {Z : ℂ} (hZ : 0 < Z.re) (hZδ : ‖Z‖ < δ)
    (hwind : ∀ ξ' (hξ' : ξ' ∈ A) (hne : ξ' ≠ ξ),
      windAbout (Γ ξ') (f Z) (havoid ξ' hξ' hne Z hZ hZδ) = 1) :
    InsideAll A Γ ξ := by
  intro ξ' hξ' hne s hs
  -- the vertical segment of the box from `Z` down to the real point `Re Z`
  set W : ℝ → ℂ := fun τ => (Z.re : ℂ) + (((1 - τ) * Z.im : ℝ) : ℂ) * Complex.I with hW
  have hWre : ∀ τ, (W τ).re = Z.re := fun τ => by simp [hW]
  have hWnorm : ∀ τ ∈ Icc (0 : ℝ) 1, ‖W τ‖ ≤ ‖Z‖ := by
    intro τ hτ
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [hW, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    have h1 : 0 ≤ 1 - τ := by linarith [hτ.2]
    have h2 : 1 - τ ≤ 1 := by linarith [hτ.1]
    have h3 : ((1 - τ) * Z.im) * ((1 - τ) * Z.im) ≤ Z.im * Z.im := by
      have : (1 - τ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg Z.im]
    linarith
  have hWbox : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < (W τ).re ∧ ‖W τ‖ < δ := fun τ hτ =>
    ⟨by rw [hWre]; exact hZ, (hWnorm τ hτ).trans_lt hZδ⟩
  have hWc : Continuous W := by rw [hW]; fun_prop
  let pth : C(I, ℂ) := ⟨fun τ => f (W τ), by
    refine continuous_iff_continuousAt.mpr fun τ => ?_
    have := hWbox τ τ.2
    exact ContinuousAt.comp (g := f) (f := fun τ : I => W τ) (hfc _ this.1 this.2)
      (hWc.comp continuous_subtype_val).continuousAt⟩
  have hσ : ∀ τ t, Γ ξ' t ≠ pth τ := fun τ t => by
    have := hWbox τ τ.2
    exact havoid ξ' hξ' hne _ this.1 this.2 t
  have hpath1 := windAbout_path (Γ ξ') pth hσ
  have e0 : pth 0 = f Z := by
    simp only [pth, ContinuousMap.coe_mk, Set.Icc.coe_zero]
    congr 1
    apply Complex.ext <;> simp [hW]
  have hRe : Z.re < δ := (Complex.re_le_norm Z).trans_lt hZδ
  obtain ⟨s₀, hs₀⟩ := hfray Z.re hZ hRe
  have e1 : pth 1 = Γ ξ s₀ := by
    rw [hs₀]
    simp only [pth, ContinuousMap.coe_mk, Set.Icc.coe_one]
    congr 1
    simp [hW]
  -- along the loop of `ξ` from `s₀` to `s`
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective s₀
  obtain ⟨t₁, rfl⟩ := Circle.exp_surjective s
  let lp : C(I, ℂ) := ⟨fun τ => Γ ξ (Circle.exp (t₀ + (τ : ℝ) * (t₁ - t₀))), by fun_prop⟩
  have hlp : ∀ τ t, Γ ξ' t ≠ lp τ := fun τ t => hdisj ξ' hξ' hne t _
  have hpath2 := windAbout_path (Γ ξ') lp hlp
  have f0 : lp 0 = pth 1 := by rw [e1]; simp [lp]
  have f1 : lp 1 = Γ ξ (Circle.exp t₁) := by simp [lp]
  have c1 : windAbout (Γ ξ') (pth 0) (hσ 0) = 1 := by
    have := hwind ξ' hξ' hne
    rw [← this]
    unfold windAbout
    exact Submission.Seed.MandelbrotConnected.Winding.winding_congr (by rw [e0]) _ _
  have c2 : windAbout (Γ ξ') (lp 0) (hlp 0) = windAbout (Γ ξ') (pth 1) (hσ 1) := by
    unfold windAbout
    exact Submission.Seed.MandelbrotConnected.Winding.winding_congr (by rw [f0]) _ _
  have c3 : windAbout (Γ ξ') (lp 1) (hlp 1) = windAbout (Γ ξ') (Γ ξ (Circle.exp t₁)) hs := by
    unfold windAbout
    exact Submission.Seed.MandelbrotConnected.Winding.winding_congr (by rw [f1]) _ _
  rw [← c3, ← hpath2, c2, ← hpath1, c1]

end Submission.Obl.basin_graph_saturation_local_equations
