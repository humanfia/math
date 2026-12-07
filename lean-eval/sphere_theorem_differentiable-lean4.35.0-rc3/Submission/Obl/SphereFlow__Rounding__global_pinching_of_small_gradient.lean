import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
import Submission.Obl.SphereFlow__Geodesic__myers_length_bound
import Submission.Obl.SphereFlow__Geodesic__gradient_bound_along_curve
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Rounding.global_pinching_of_small_gradient`

Glue of the split of o102. With `δ = min η (1/2) / (2π + 1)`:

* `SphereFlow.Geodesic.minimizing_curve_exists` joins the point `x0` with `q x0 = 1` to `x`
  by a unit-speed curve `γ` of length `L` whose initial arcs minimize length;
* `SphereFlow.Geodesic.gradient_bound_along_curve` gives `|q (γ t) - 1| ≤ δ t`;
* if `L > 2π`, then `K ≥ 1/2` along `γ` on `[0, 2π]`, and
  `SphereFlow.Geodesic.myers_length_bound` with `k = 1/2` gives `2π² ≤ π²`, absurd;
* hence `|q x - 1| ≤ 2πδ` and `|K - 1| ≤ (2π + 1)δ ≤ η`.
-/

theorem Submission.SphereFlow.Rounding.global_pinching_of_small_gradient : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M], 2 ≤ Module.finrank ℝ E → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (A : CovariantDerivative I E (TangentSpace I : M → Type _)) (q : M → ℝ), (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun x : M => h.inner x (X x) (Y x))) → A.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk h) A → ContMDiff I (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) q → (∃ x : M, q x = 1) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 → |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| ≤ δ) → (∀ (x : M) (v : TangentSpace I x), h.inner x v v = 1 → |mvfderiv I q x v| ≤ δ) → (∀ X Y : (x : M) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ x : M, h.inner x (X x) (X x) = 1 → h.inner x (Y x) (Y x) = 1 → h.inner x (X x) (Y x) = 0 → |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1| ≤ η) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ hdim η hη
  have hπ : 0 < 2 * Real.pi + 1 := by positivity
  have hmin_pos : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  refine ⟨min η (1 / 2) / (2 * Real.pi + 1), div_pos hmin_pos hπ, ?_⟩
  intro h A q hh htor hcomp hq hx0 hK hdq X Y hX hY x hXX hYY hXY
  obtain ⟨x0, hqx0⟩ := hx0
  set δ := min η (1 / 2) / (2 * Real.pi + 1) with hδ
  have hδpos : 0 < δ := div_pos hmin_pos hπ
  have hδmul : (2 * Real.pi + 1) * δ = min η (1 / 2) := by
    rw [hδ]; field_simp
  have hmin_le : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have key : |q x - 1| ≤ 2 * Real.pi * δ := by
    by_cases hx : x = x0
    · subst hx
      rw [hqx0, sub_self, abs_zero]
      positivity
    · obtain ⟨L, γ, hL, hγ, hγ0, hγL, hunit, hmin⟩ :=
        Submission.SphereFlow.Geodesic.minimizing_curve_exists h hh x0 x (Ne.symm hx)
      have hγ1 : ContMDiff (modelWithCornersSelf ℝ ℝ) I 1 γ :=
        hγ.of_le (by exact_mod_cast le_top)
      have hlen : ∀ t ∈ Set.Icc (0 : ℝ) L,
          (∫ u in (0 : ℝ)..t, Real.sqrt (h.inner (γ u)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1)
            (mfderiv (modelWithCornersSelf ℝ ℝ) I γ u 1))) = t := by
        intro t ht
        rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) ?_]
        · simp
        · intro u hu
          rw [Set.uIcc_of_le ht.1] at hu
          simp only
          rw [hunit u ⟨hu.1, hu.2.trans ht.2⟩, Real.sqrt_one]
      have hqγ : ∀ t ∈ Set.Icc (0 : ℝ) L, |q (γ t) - 1| ≤ δ * t := by
        intro t ht
        have hc := Submission.SphereFlow.Geodesic.gradient_bound_along_curve h q δ hh hq hδpos.le hdq γ 0 t ht.1 hγ1
        rwa [hlen t ht, hγ0, hqx0] at hc
      have hL2 : L ≤ 2 * Real.pi := by
        by_contra hcon
        replace hcon := not_le.mp hcon
        have h2π : 2 * Real.pi ∈ Set.Icc (0 : ℝ) L := ⟨by positivity, hcon.le⟩
        have hM := Submission.SphereFlow.Geodesic.myers_length_bound hdim h A hh htor hcomp (1 / 2) (2 * Real.pi) γ
          (by norm_num) (by positivity) hγ
          (fun t ht => hunit t ⟨ht.1, ht.2.trans hcon.le⟩)
          (fun σ a b hab hσ ha hb => hmin (2 * Real.pi) h2π σ a b hab hσ (ha.trans hγ0) hb)
          (fun t ht X' Y' hX' hY' h1 h2 h3 => by
            have hK' := hK X' Y' hX' hY' (γ t) h1 h2 h3
            have hq' := hqγ t ⟨ht.1, ht.2.trans hcon.le⟩
            have hδt : δ * t ≤ δ * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht.2 hδpos.le
            rw [abs_le] at hK' hq'
            nlinarith)
        have hpi2 : 0 < Real.pi ^ 2 := by positivity
        nlinarith
      have hc := hqγ L ⟨hL.le, le_rfl⟩
      rw [hγL] at hc
      calc |q x - 1| ≤ δ * L := hc
        _ ≤ δ * (2 * Real.pi) := mul_le_mul_of_nonneg_left hL2 hδpos.le
        _ = 2 * Real.pi * δ := by ring
  have hK0 := hK X Y hX hY x hXX hYY hXY
  calc |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - 1|
      = |(h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x) + (q x - 1)| := by
        ring_nf
    _ ≤ |h.inner x (LeanEval.Geometry.SphereTheorem.curv A X Y Y x) (X x) - q x| + |q x - 1| :=
        abs_add_le _ _
    _ ≤ δ + 2 * Real.pi * δ := add_le_add hK0 key
    _ = (2 * Real.pi + 1) * δ := by ring
    _ = min η (1 / 2) := hδmul
    _ ≤ η := min_le_left _ _
