import Mathlib
import ChallengeDeps

/-!
# Static closing with an explicit rate

If a smooth function `q` equals one at some point, the sectional curvature of `h` is within `δ`
of `q`, and `|dq| ≤ δ` on unit vectors, then `|K - 1| ≤ (2π + 1) δ` everywhere, as soon as
`(2π + 1) δ ≤ 1/2`.  The constant is explicit, which is what a rate argument needs (the frozen
o102 statement only says `∀ η, ∃ δ`).

The three geometric inputs are the conclusions of the frozen o121 (minimizing curves),
o122 (Myers along a minimizing segment) and o123 (integrating a gradient bound along a curve),
taken here as hypotheses about the given `h`, `A`, `q`; once those obligations are accepted
they are applied to `h` directly.
-/

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__pic2_rounding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The `h`-length of a curve on `[a, b]`. -/
noncomputable def curveLength (h : RiemannianMetric (TangentSpace I : M → Type _))
    (σ : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)
    (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))

/-- The conclusion of the frozen o121 for the metric `h`: distinct points are joined by a
unit-speed smooth curve whose initial arcs minimize length. -/
def MinimizingCurves (h : RiemannianMetric (TangentSpace I : M → Type _)) : Prop :=
  ∀ x y : M, x ≠ y → ∃ (L : ℝ) (γ : ℝ → M), 0 < L ∧
    ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ ∧ γ 0 = x ∧ γ L = y ∧
    (∀ t ∈ Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) ∧
    ∀ t ∈ Icc (0 : ℝ) L, ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b →
      ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Icc a b) → σ a = x → σ b = γ t →
      t ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))

/-- The conclusion of the frozen o122 for `h` and `A`: a minimizing unit-speed segment of
length `L` along which every sectional curvature is at least `k > 0` has `k L² ≤ π²`. -/
def MyersBound [IsManifold I ∞ M] (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _)) : Prop :=
  ∀ (k L : ℝ) (γ : ℝ → M), 0 < k → 0 ≤ L →
    ContMDiff (modelWithCornersSelf ℝ ℝ) I (⊤ : ℕ∞) γ →
    (∀ t ∈ Icc (0 : ℝ) L, h.inner (γ t) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ t 1) = 1) →
    (∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiffOn (modelWithCornersSelf ℝ ℝ) I 1 σ (Icc a b) →
      σ a = γ 0 → σ b = γ L →
      L ≤ ∫ u in a..b, Real.sqrt (h.inner (σ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))) →
    (∀ t ∈ Icc (0 : ℝ) L, ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (Y x)) →
      h.inner (γ t) (X (γ t)) (X (γ t)) = 1 → h.inner (γ t) (Y (γ t)) (Y (γ t)) = 1 →
      h.inner (γ t) (X (γ t)) (Y (γ t)) = 0 →
      k ≤ h.inner (γ t) (LeanEval.Geometry.SphereTheorem.curv A X Y Y (γ t)) (X (γ t))) →
    k * L ^ 2 ≤ Real.pi ^ 2

/-- The conclusion of the frozen o123 for `h`, `q`, `δ`: `q` changes by at most `δ` times the
length along every `C¹` curve. -/
def GradientAlongCurves (h : RiemannianMetric (TangentSpace I : M → Type _)) (q : M → ℝ)
    (δ : ℝ) : Prop :=
  ∀ (σ : ℝ → M) (a b : ℝ), a ≤ b → ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 σ →
    |q (σ b) - q (σ a)| ≤ δ * ∫ u in a..b, Real.sqrt (h.inner (σ u)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1) (mfderiv (modelWithCornersSelf ℝ ℝ) I σ u 1))

variable [IsManifold I ∞ M]

/-- **Explicit closing.** With the three geometric inputs, `q x₀ = 1`, sectional defect
`|K - q| ≤ δ`, and `(2π + 1) δ ≤ 1/2`, every value of `q` is within `2π δ` of one. -/
theorem abs_sub_one_le_of_closing (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _)) (q : M → ℝ) (δ : ℝ)
    (hmin : MinimizingCurves h) (hmyers : MyersBound h A) (hgrad : GradientAlongCurves h q δ)
    (x₀ : M) (hx₀ : q x₀ = 1) (hδ : 0 ≤ δ) (hsmall : (2 * Real.pi + 1) * δ ≤ 1 / 2)
    (hK : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| ≤ δ)
    (x : M) : |q x - 1| ≤ 2 * Real.pi * δ := by
  by_cases hx : x = x₀
  · subst hx
    rw [hx₀, sub_self, abs_zero]
    positivity
  obtain ⟨L, γ, hL, hγ, hγ0, hγL, hunit, hminγ⟩ := hmin x₀ x (Ne.symm hx)
  have hγ1 : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ :=
    hγ.of_le (by exact_mod_cast le_top)
  -- the length of the unit-speed arc `γ|[0, t]` is `t`
  have hlen : ∀ t ∈ Icc (0 : ℝ) L,
      (∫ u in (0 : ℝ)..t, Real.sqrt (h.inner (γ u)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1)
        (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1))) = t := by
    intro t ht
    rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ))]
    · simp
    · intro u hu
      rw [uIcc_of_le ht.1] at hu
      simp only
      rw [hunit u ⟨hu.1, hu.2.trans ht.2⟩, Real.sqrt_one]
  have hqγ : ∀ t ∈ Icc (0 : ℝ) L, |q (γ t) - 1| ≤ δ * t := by
    intro t ht
    have hc := hgrad γ 0 t ht.1 hγ1
    rwa [hlen t ht, hγ0, hx₀] at hc
  -- the segment has length at most `2π`: otherwise Myers with `k = 1/2` fails on `[0, 2π]`
  have hL2 : L ≤ 2 * Real.pi := by
    by_contra hcon
    replace hcon := not_le.mp hcon
    have h2π : 2 * Real.pi ∈ Icc (0 : ℝ) L := ⟨by positivity, hcon.le⟩
    have hM := hmyers (1 / 2) (2 * Real.pi) γ (by norm_num) (by positivity) hγ
      (fun t ht => hunit t ⟨ht.1, ht.2.trans hcon.le⟩)
      (fun σ a b hab hσ ha hb => hminγ (2 * Real.pi) h2π σ a b hab hσ (ha.trans hγ0) hb)
      (fun t ht X' Y' hX' hY' h1 h2 h3 => by
        have hK' := hK X' Y' hX' hY' (γ t) h1 h2 h3
        have hq' := hqγ t ⟨ht.1, ht.2.trans hcon.le⟩
        have hδt : δ * t ≤ δ * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht.2 hδ
        rw [abs_le] at hK' hq'
        nlinarith)
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hc := hqγ L ⟨hL.le, le_rfl⟩
  rw [hγL] at hc
  calc |q x - 1| ≤ δ * L := hc
    _ ≤ δ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hL2 hδ
    _ = 2 * Real.pi * δ := by ring

/-- **Explicit closing**, curvature form: `|K - 1| ≤ (2π + 1) δ` at every orthonormal pair. -/
theorem sectional_abs_sub_one_le_of_closing
    (h : RiemannianMetric (TangentSpace I : M → Type _))
    (A : CovariantDerivative I E (TangentSpace I : M → Type _)) (q : M → ℝ) (δ : ℝ)
    (hmin : MinimizingCurves h) (hmyers : MyersBound h A) (hgrad : GradientAlongCurves h q δ)
    (x₀ : M) (hx₀ : q x₀ = 1) (hδ : 0 ≤ δ) (hsmall : (2 * Real.pi + 1) * δ ≤ 1 / 2)
    (hK : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 →
      h.inner x (X x) (Y x) = 0 →
      |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| ≤ δ)
    (X Y : (x : M) → TangentSpace I x)
    (hX : ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (X x)))
    (hY : ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => TotalSpace.mk' E x (Y x)))
    (x : M) (hXX : h.inner x (X x) (X x) = 1) (hYY : h.inner x (Y x) (Y x) = 1)
    (hXY : h.inner x (X x) (Y x) = 0) :
    |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1| ≤
      (2 * Real.pi + 1) * δ := by
  have hq := abs_sub_one_le_of_closing h A q δ hmin hmyers hgrad x₀ hx₀ hδ hsmall hK x
  have hK0 := hK X Y hX hY x hXX hYY hXY
  calc |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1|
      = |(h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x) +
          (q x - 1)| := by ring_nf
    _ ≤ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| +
          |q x - 1| := abs_add_le _ _
    _ ≤ δ + 2 * Real.pi * δ := add_le_add hK0 hq
    _ = (2 * Real.pi + 1) * δ := by ring

end Submission.Obl.SphereFlow__pic2_rounding
