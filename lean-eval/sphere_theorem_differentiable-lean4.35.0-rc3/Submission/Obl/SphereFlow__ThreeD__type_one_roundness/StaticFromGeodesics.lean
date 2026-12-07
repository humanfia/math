import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.SectionalFlow
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GeodesicInterfaces

/-!
# The static closing lemma from the three geodesic facts

`staticClosing_of_geodesic_facts` proves `StaticClosing I M` from the frozen statements of
o121 (a unit-speed curve from `x₀` to `y` whose initial arcs minimize length), o122 (Myers: a
minimizing unit-speed arc with sectional curvature `≥ k` has `k L² ≤ π²`) and o123 (integration
of a gradient bound along a curve), in the forms of `GeodesicInterfaces`.

Argument, with `S₀ = S(x₀)`, `k = κ S₀`, `Λ = π/√k`, `δ = η S₀^{3/2}`, `η = θ √κ / (2π)`, so
that `δ Λ = θ S₀ / 2`: along the curve `γ` from `x₀` to `y` of length `L`, `|S(γ t) - S₀| ≤ δ t`;
on its initial arc of length `ℓ = min L (2Λ)` this keeps `S ≥ (1 - θ) S₀`, hence `K ≥ k`, so Myers
gives `ℓ ≤ Λ < 2Λ`; thus `L = ℓ ≤ Λ` and `S(y) ≥ S₀ - δ Λ ≥ (1 - θ) S₀`.

`type_one_roundness_of_geodesic_facts` is the frozen conclusion of o083 from the three facts.
-/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open GeodesicInterfaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A curve of unit speed on `[0, L]` has length `t` on `[0, t]`, `t ≤ L`. -/
theorem length_of_unit_speed (h : RiemannianMetric (TangentSpace I : M → Type _)) (γ : ℝ → M)
    {L t : ℝ}
    (hunit : ∀ s ∈ Icc (0 : ℝ) L, h.inner (γ s) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ s 1) = 1)
    (ht0 : 0 ≤ t) (htL : t ≤ L) :
    ∫ u in (0 : ℝ)..t, Real.sqrt (h.inner (γ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1)) = t := by
  have hone : EqOn (fun u => Real.sqrt (h.inner (γ u) (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1)
      (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1))) (fun _ => (1 : ℝ)) (uIcc 0 t) := by
    intro u hu
    rw [uIcc_of_le ht0] at hu
    simp only
    rw [hunit u ⟨hu.1, hu.2.trans htL⟩, Real.sqrt_one]
  rw [intervalIntegral.integral_congr hone, intervalIntegral.integral_const]
  simp

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- The static closing lemma from o121, o122, o123. -/
theorem staticClosing_of_geodesic_facts (hdim : 2 ≤ Module.finrank ℝ E)
    (h121 : MinimizingCurveExists I M) (h122 : MyersLengthBound I M)
    (h123 : GradientBoundAlongCurve I M) : StaticClosing I M := by
  intro κ θ hκ hθ
  have hπ : 0 < Real.pi := Real.pi_pos
  refine ⟨θ * Real.sqrt κ / (2 * Real.pi), by positivity, ?_⟩
  intro h D S hweak htor hmet hS hSpos x₀ hx₀ hsec hgrad y
  have hS₀ : 0 < S x₀ := hSpos x₀
  have hk : 0 < κ * S x₀ := mul_pos hκ hS₀
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ : ℝ, Λ = Real.pi / Real.sqrt (κ * S x₀) := ⟨_, rfl⟩
  have hΛ : 0 < Λ := by rw [hΛdef]; exact div_pos hπ (Real.sqrt_pos.2 hk)
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ,
      δ = θ * Real.sqrt κ / (2 * Real.pi) * S x₀ * Real.sqrt (S x₀) := ⟨_, rfl⟩
  have hδ : 0 ≤ δ := by rw [hδdef]; positivity
  have hδΛ : δ * Λ = θ * S x₀ / 2 := by
    rw [hδdef, hΛdef, Real.sqrt_mul hκ.le]
    have h1 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    have h2 : Real.sqrt (S x₀) ≠ 0 := (Real.sqrt_pos.2 hS₀).ne'
    field_simp
  have hδsq : δ ^ 2 = (θ * Real.sqrt κ / (2 * Real.pi)) ^ 2 * S x₀ ^ 3 := by
    rw [hδdef, mul_pow, mul_pow, Real.sq_sqrt hS₀.le]
    ring
  have hgrad' : ∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 →
      |mvfderiv I S x v| ≤ δ := by
    intro x v hv
    have h1 := hgrad x v hv
    rw [← hδsq] at h1
    exact abs_le_of_sq_le_sq h1 hδ
  have hθS : 0 < θ * S x₀ := mul_pos hθ hS₀
  by_cases hy : y = x₀
  · rw [hy]
    linarith
  -- the minimizing curve from `x₀` to `y`
  obtain ⟨L, γ, hL, hγ, hγ0, hγL, hunit, hmin⟩ := h121 h hweak x₀ y (Ne.symm hy)
  have hγ1 : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ := hγ.of_le (by exact_mod_cast le_top)
  -- the variation of `S` along it
  have hvar : ∀ t ∈ Icc (0 : ℝ) L, |S (γ t) - S x₀| ≤ δ * t := by
    intro t ht
    have h1 := h123 h S δ hweak hS hδ hgrad' γ 0 t ht.1 hγ1
    rwa [length_of_unit_speed h γ hunit ht.1 ht.2, hγ0] at h1
  have hlow : ∀ t ∈ Icc (0 : ℝ) L, t ≤ 2 * Λ → (1 - θ) * S x₀ ≤ S (γ t) := by
    intro t ht ht2
    have h1 := (abs_le.mp (hvar t ht)).1
    have h2 : δ * t ≤ δ * (2 * Λ) := mul_le_mul_of_nonneg_left ht2 hδ
    linarith
  -- Myers on the initial arc of length `ℓ = min L (2Λ)`
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ℓ = min L (2 * Λ) := ⟨_, rfl⟩
  have hℓL : ℓ ≤ L := hℓdef ▸ min_le_left _ _
  have hℓΛ : ℓ ≤ 2 * Λ := hℓdef ▸ min_le_right _ _
  have hℓ0 : 0 ≤ ℓ := by rw [hℓdef]; exact le_min hL.le (by positivity)
  have hmy := h122 hdim h D hweak htor hmet (κ * S x₀) ℓ γ hk hℓ0 hγ
    (fun t ht => hunit t ⟨ht.1, ht.2.trans hℓL⟩)
    (fun σ a b hab hσ hσa hσb => hmin ℓ ⟨hℓ0, hℓL⟩ σ a b hab hσ (hσa.trans hγ0) hσb)
    (fun t ht X Y hX hY hXX hYY hXY =>
      hsec (γ t) (hlow t ⟨ht.1, ht.2.trans hℓL⟩ (ht.2.trans hℓΛ)) X Y hX hY hXX hYY hXY)
  have hℓle : ℓ ≤ Λ := by
    by_contra hcon
    push_neg at hcon
    have hsk : 0 < Real.sqrt (κ * S x₀) := Real.sqrt_pos.2 hk
    have h1 : Real.pi < ℓ * Real.sqrt (κ * S x₀) := by
      rw [hΛdef, div_lt_iff₀ hsk] at hcon
      exact hcon
    have h2 : Real.pi ^ 2 < (ℓ * Real.sqrt (κ * S x₀)) ^ 2 :=
      pow_lt_pow_left₀ h1 hπ.le (by norm_num)
    rw [mul_pow, Real.sq_sqrt hk.le] at h2
    linarith
  have hLΛ : L ≤ Λ := by
    rcases min_choice L (2 * Λ) with hc | hc
    · rw [hc] at hℓdef
      rw [← hℓdef]
      exact hℓle
    · rw [hc] at hℓdef
      linarith
  -- the conclusion at `y = γ L`
  have h1 := (abs_le.mp (hvar L ⟨hL.le, le_rfl⟩)).1
  have h2 : δ * L ≤ δ * Λ := mul_le_mul_of_nonneg_left hLΛ hδ
  rw [hγL] at h1
  linarith

/-- Type I roundness from the three geodesic facts o121, o122, o123. -/
theorem type_one_roundness_of_geodesic_facts
    (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) (hT : 0 < T)
    (hg : ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
      (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun p : ℝ × M => @TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hper : ∀ t ∈ Ico 0 T,
      (c t).ContMDiffCovariantDerivative ∞ ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (RiemannianBundle.mk (g t)) (c t) ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (X x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Y x)) →
        ContMDiff I I.tangent ∞ (fun x => TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v)
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
      ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
        ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (h121 : MinimizingCurveExists I M) (h122 : MyersLengthBound I M)
    (h123 : GradientBoundAlongCurve I M) :
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T, ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
        ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v) :=
  type_one_roundness_of_static_closing T g c R hdim hT hg hper hblow hpinch
    (staticClosing_of_geodesic_facts (by rw [hdim]; norm_num) h121 h122 h123)

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
