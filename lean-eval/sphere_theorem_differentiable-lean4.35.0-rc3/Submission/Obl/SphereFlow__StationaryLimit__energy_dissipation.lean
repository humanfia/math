import Mathlib
import ChallengeDeps
import Submission.Seed.SphereBridge
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Energy
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Measure
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Symmetry
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.ChartPDE
import Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation.Regularity
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.StationaryLimit.energy_dissipation`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__StationaryLimit__energy_dissipation/`
belong to this obligation.
-/

theorem Submission.SphereFlow.StationaryLimit.energy_dissipation : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)), Module.finrank ℝ E = 2 → ContMDiff I (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ (cov : CovariantDerivative I E (TangentSpace I : M → Type _)), CovariantDerivative.ContMDiffCovariantDerivative cov ((⊤ : ℕ∞) : WithTop ℕ∞) → cov.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk g₀) cov → ∀ (k : ℝ) (w : ℝ → M → ℝ), ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1} → (∀ t : ℝ, 0 < t → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) → (∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ x : M, |w t x| ≤ C) → (∀ x₀ : M, ∃ U ∈ nhds x₀, ∀ m : ℕ, ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t → ∀ y ∈ U, ‖iteratedFDeriv ℝ m (fun z : E => w t ((extChartAt I x₀).symm z)) (extChartAt I x₀ y)‖ ≤ B ∧ ‖iteratedFDeriv ℝ m (fun z : E => deriv (fun s : ℝ => w s ((extChartAt I x₀).symm z)) t) (extChartAt I x₀ y)‖ ≤ B) → ∀ T ε : ℝ, 0 < ε → ∃ t : ℝ, T ≤ t ∧ ∀ x : M, |deriv (fun s : ℝ => w s x) t| ≤ ε := by
  open Bundle Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation in
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ hdim hg cov hcov htor hmet k w hw hRF hC hLB T ε hε
  let : Bundle.RiemannianBundle (TangentSpace I : M → Type _) := ⟨g₀⟩
  let : IsContMDiffRiemannianBundle I ((⊤ : ℕ∞) : WithTop ℕ∞) E (TangentSpace I : M → Type _) :=
    ⟨g₀.inner, hg, fun _ _ _ ↦ rfl⟩
  have hLC : cov.IsLeviCivitaConnection :=
    Submission.Seed.SphereBridge.isLeviCivitaConnection cov htor hmet
  let b : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨n, x, ρ, hρ, hρs, hρ1, -⟩ := exists_chart_partition (I := I) (M := M)
  obtain ⟨μ, hfin, hpos, hcons⟩ := exists_riemannian_measure (I := I) (M := M)
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure E) b
  have := hfin
  have hJS : JointSmooth I w := hw
  have hLB' : LBHyp I w := hLB
  obtain ⟨C, hCb⟩ := hC
  obtain ⟨B, hB⟩ := exists_bound_deriv hLB'
  have hsl : ∀ t : ℝ, 0 < t → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (w t) := fun t ht => slice_smooth hJS ht
  have hdsl : ∀ t : ℝ, 0 < t → ContMDiff I (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y => deriv (fun s => w s y) t) := fun t ht => deriv_slice_smooth hJS ht
  -- the evolution equation at times `t` and `1`, read in the charts of the partition
  have hPDE : ∀ (i : Fin n) (z : E), z ∈ (extChartAt I (x i)).target → ∀ t : ℝ, 0 < t →
      lapC b (Gc I (x i)) ((fun y => w t y - w 1 y) ∘ (extChartAt I (x i)).symm) z =
        Real.exp (2 * w t ((extChartAt I (x i)).symm z)) *
            (deriv (fun s => w s ((extChartAt I (x i)).symm z)) t - k)
          - Real.exp (2 * w 1 ((extChartAt I (x i)).symm z)) *
            (deriv (fun s => w s ((extChartAt I (x i)).symm z)) 1 - k) :=
    fun i z hz t ht => pde_chart hLC b hsl
      (fun X Y y => g₀.inner y (LeanEval.Geometry.SphereTheorem.curv cov X Y Y y) (X y))
      (fun t' ht' X Y hX hY y h1 h2 h3 => hRF t' ht' X Y hX hY y h1 h2 h3) (x i) hz ht
  -- the right-hand sides are continuous
  have hRcont : ∀ t : ℝ, 0 < t → Continuous (fun y =>
      Real.exp (2 * w t y) * (deriv (fun s => w s y) t - k)
        - Real.exp (2 * w 1 y) * (deriv (fun s => w s y) 1 - k)) := by
    intro t ht
    have h1 : Continuous (w t) := (hsl t ht).continuous
    have h2 : Continuous (fun y => deriv (fun s => w s y) t) := (hdsl t ht).continuous
    have h3 : Continuous (w 1) := (hsl 1 one_pos).continuous
    have h4 : Continuous (fun y => deriv (fun s => w s y) 1) := (hdsl 1 one_pos).continuous
    exact (((continuous_const.mul h1).rexp).mul (h2.sub continuous_const)).sub
      (((continuous_const.mul h3).rexp).mul (h4.sub continuous_const))
  -- symmetry of the Laplacian, applied to `w s - w 1` and `w t - w 1`
  have hsymm : ∀ s t : ℝ, 1 ≤ s → 1 ≤ t →
      ∫ y, (w s y - w 1 y) *
          (Real.exp (2 * w t y) * (deriv (fun s' => w s' y) t - k)
            - Real.exp (2 * w 1 y) * (deriv (fun s' => w s' y) 1 - k)) ∂μ =
        ∫ y, (w t y - w 1 y) *
          (Real.exp (2 * w s y) * (deriv (fun s' => w s' y) s - k)
            - Real.exp (2 * w 1 y) * (deriv (fun s' => w s' y) 1 - k)) ∂μ := by
    intro s t hs ht
    have hs0 : 0 < s := by linarith
    have ht0 : 0 < t := by linarith
    exact laplacian_symm (I := I) (MeasureTheory.Measure.addHaar : MeasureTheory.Measure E) b μ
      hcons x ρ hρ hρs hρ1
      (a := fun y => w s y - w 1 y) (c := fun y => w t y - w 1 y)
      (Ra := fun y => Real.exp (2 * w s y) * (deriv (fun s' => w s' y) s - k)
        - Real.exp (2 * w 1 y) * (deriv (fun s' => w s' y) 1 - k))
      (Rc := fun y => Real.exp (2 * w t y) * (deriv (fun s' => w s' y) t - k)
        - Real.exp (2 * w 1 y) * (deriv (fun s' => w s' y) 1 - k))
      ((hsl s hs0).sub (hsl 1 one_pos)) ((hsl t ht0).sub (hsl 1 one_pos))
      (hRcont s hs0) (hRcont t ht0)
      (fun i z hz => hPDE i z hz s hs0) (fun i z hz => hPDE i z hz t ht0)
  exact energy_abstract μ k C B w (fun t y => deriv (fun s => w s y) t)
    (fun t ht => (hsl t (by linarith)).continuous)
    (fun t ht => (hdsl t (by linarith)).continuous)
    (fun y t ht => hasDerivAt_time hJS y ht)
    (fun y t ht => continuousAt_deriv_time hJS y ht)
    (fun t ht y => hCb t (by linarith) y)
    hB hsymm (lower_bound_of_LB μ hpos hJS hLB') T ε hε
