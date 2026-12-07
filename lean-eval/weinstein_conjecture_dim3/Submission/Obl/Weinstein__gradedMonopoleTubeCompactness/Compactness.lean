import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Limit
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Gauge

/-! # From ungraded compactness in gauge to compactness of fixed-degree critical values -/

noncomputable section
namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__hessianSpectralWindows (gaugeChange solves_gaugeChange)
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The analytic compactness needed at one coupling. The spinor of the limit
may vanish, and the input and the limit carry no grading assumption. -/
def CompactModuloGaugeAt (h : OneForm I (M := M)) (r : ℝ) : Prop :=
  ∀ (s : ℕ → ℝ), Tendsto s atTop (𝓝 r) → ∀ w : ℕ → Configuration I M,
    (∀ n, Solves g h (s n) (w n)) →
    ∃ (k : ℕ → ℕ) (_ : StrictMono k) (q : ℕ → M → ℂ)
      (hq : ∀ n, ContMDiff I 𝓘(ℝ,ℂ) ∞ (q n)), (∀ n x, q n x * star (q n x) = 1) ∧
      ∃ u, Solves g h r u ∧
        (∀ ε > (0:ℝ), ∀ᶠ n in atTop, InTube g.frame u (gaugeChange (hq n) (w (k n))) ε) ∧
        ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i x, x ∈ box →
          ‖fderiv ℝ ((gaugeChange (hq n) (w (k n))).spinor ∘ c.chart i) x‖ ≤ C

theorem tubes_of_compact_modulo_gauge (h : OneForm I (M := M)) (d : ℤ) (T K p : ℝ) (hp : p < 2)
    (hbound : ChargeBound g h d T K p) (hcompact : ∀ᶠ r in atTop, CompactModuloGaugeAt g h r) :
    ∃ B : ℝ, ∀ r, B < r → ∀ ρ : Fiber g h r → ℝ, (∀ u, 0 < ρ u) →
      ∃ F : Finset (Fiber g h r), ∀ᶠ s in 𝓝 r, ∀ w, IrreducibleAt g h s w → HasGrading g s w d →
        ∃ u ∈ F, ∃ v, IrreducibleAt g h s v ∧ HasGrading g s v d ∧
          InTube g.frame u.1 v (ρ u) ∧ criticalValue g h s v = criticalValue g h s w := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (hcompact.and (eventually_reducible_charge_gt g h K hp))
  refine ⟨max B (max T 1),?_⟩
  intro r hr
  have hR := hB r ((le_max_left ..).trans hr.le)
  have hTr : T < r := (le_max_of_le_right (le_max_left ..)).trans_lt hr
  have hr1 : 1 < r := (le_max_of_le_right (le_max_right ..)).trans_lt hr
  apply finite_tubes_of_subsequences
  intro s hs w
  obtain ⟨k,hk,q,hq,h1,u,hu,hconv,C,hC⟩ :=
    hR.1 s hs (fun n => (w n).1) (fun n => (w n).2.1.1)
  let v (n : ℕ) := gaugeChange (hq n) (w (k n)).1
  have hv (n : ℕ) := gauge_representative g (hq n) (h1 n) (w (k n)).2.1 (w (k n)).2.2
  have hfield : Tendsto (fun n => fieldMap g (v n) (hv n).1.1.1.continuous) atTop
      (𝓝 (fieldMap g u hu.1.continuous)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hconv ε hε).mono fun n hn => (inTube_iff g _ _ hε).mp hn
  have hlim := irreducible_limit g h hr1 hTr hbound hR.2 (hs.comp hk.tendsto_atTop) v
    (fun n => (hv n).1.1) (fun n => (hv n).2.1) hu hfield ⟨C,hC⟩
  exact ⟨k,hk,fun n => ⟨v n,(hv n).1,(hv n).2.1⟩,⟨u,hlim⟩,hfield,fun n => (hv n).2.2⟩

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
