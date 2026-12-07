import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GeodesicClosing
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.GradientNorm

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Bundle Set Filter
open scoped Manifold ContDiff Topology

/-- A subcubic power bound becomes small relative to the cube of the spatial maximum. -/
theorem power_gradient_eventually_relative {X : Type*}
    (S G : ℝ → X → ℝ) {T C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p) (hp3 : p < 3)
    (hS : ∀ t ∈ Ico 0 T, ∀ x, 1 ≤ S t x)
    (hlarge : ∀ B : ℝ, ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀,
      (∀ y, S t y ≤ S t x₀) → B ≤ S t x₀)
    (hG : ∀ t ∈ Ico 0 T, ∀ x, G t x ≤ C * S t x ^ p)
    (η : ℝ) (hη : 0 < η) :
    ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x₀,
      (∀ y, S t y ≤ S t x₀) → ∀ x, G t x ≤ η ^ 2 * S t x₀ ^ (3 : ℕ) := by
  have hlim : Tendsto (fun q : ℝ => C * q ^ (p - 3)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show 0 < 3 - p by linarith)).const_mul C
    convert h using 1 <;> simp only [neg_sub, mul_zero]
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (η ^ 2) (sq_pos_of_pos hη))
  obtain ⟨a, ha, hbig⟩ := hlarge B
  refine ⟨a, ha, ?_⟩
  intro t ht x₀ hx₀ x
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans ht.1, ht.2⟩
  have hx : 0 ≤ S t x := le_trans zero_le_one (hS t ht0 x)
  have h0 : 0 < S t x₀ := lt_of_lt_of_le zero_lt_one (hS t ht0 x₀)
  have hsmall := (hB _ (hbig t ht x₀ hx₀)).le
  have heq : S t x₀ ^ p = S t x₀ ^ (p - 3) * S t x₀ ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h0]
    congr 1
    ring
  calc
    G t x ≤ C * S t x ^ p := hG t ht0 x
    _ ≤ C * S t x₀ ^ p := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (hx₀ x) hp) hC
    _ = (C * S t x₀ ^ (p - 3)) * S t x₀ ^ (3 : ℕ) := by rw [heq]; ring
    _ ≤ η ^ 2 * S t x₀ ^ (3 : ℕ) := mul_le_mul_of_nonneg_right hsmall (pow_nonneg h0.le _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Myers' length bound and a gradient estimate give a quantitative spatial oscillation bound. -/
theorem sectional_gradient_oscillation
    (h121 : GeodesicInterfaces.MinimizingCurveExists I M)
    (h122 : GeodesicInterfaces.MyersLengthBound I M)
    (hn : 2 ≤ Module.finrank ℝ E)
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (S : M → ℝ) {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (hg : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (fun x => g.inner x (X x) (Y x)))
    (htor : D.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g) D)
    (hS : ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ S)
    (hsec : ∀ X Y : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
      ∀ x, g.inner x (X x) (X x) = 1 → g.inner x (Y x) (Y x) = 1 →
      g.inner x (X x) (Y x) = 0 → k ≤ g.inner x (LeanEval.Geometry.SphereTheorem.curv D X Y Y x) (X x))
    (hgrad : ∀ x (v : TangentSpace I x), g.inner x v v = 1 → (mvfderiv I S x v) ^ 2 ≤ B)
    (x y : M) : k * |S y - S x| ^ 2 ≤ B * Real.pi ^ 2 := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
    exact mul_nonneg hB (sq_nonneg _)
  obtain ⟨L, γ, hL, hγ, hγ0, hγL, hspeed, hmin⟩ := h121 g hg x y hxy
  have hBsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  have hvar := scalar_variation_of_unit_speed_global g hL (Real.sqrt_nonneg B)
    (hS.mdifferentiable (by simp)) (hγ.mdifferentiable (by simp)) hspeed
    (fun x v hv => by rw [hBsq]; exact hgrad x v hv) L ⟨hL.le, le_rfl⟩
  simp only [hγ0, hγL, sub_zero] at hvar
  have hmy := h122 hn g D hg htor hmet k L γ hk hL.le hγ hspeed
    (fun σ a b hab hσ hσa hσb => hmin L ⟨hL.le, le_rfl⟩ σ a b hab hσ (hσa.trans hγ0) hσb)
    (fun t _ X Y hX hY hXX hYY hXY => hsec X Y hX hY (γ t) hXX hYY hXY)
  have hs := pow_le_pow_left₀ (abs_nonneg (S y - S x)) hvar 2
  rw [mul_pow, hBsq] at hs
  have h₁ := mul_le_mul_of_nonneg_left hs hk.le
  have h₂ := mul_le_mul_of_nonneg_left hmy hB
  nlinarith only [h₁, h₂]

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
