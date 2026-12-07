import Submission.Obl.Weinstein__irreducibleActionHalfArcs.ActionGerms

/-! # Action half-arcs from a parameterized chart of monopoles -/

noncomputable section

namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Filter Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c}
  {h : OneForm I (M := M)} {d : ℤ} {r σ : ℝ} {u : Configuration I M}

/-- The curve covers a field neighborhood modulo equivalence of graded action values.
The neighborhood may be shrunk after restricting the chart parameter. -/
def CoversTube (g : Background a c) (h : OneForm I (M := M)) (r : ℝ) (u : Configuration I M)
    (ρ : ℝ → ℝ) (U : ℝ → Configuration I M) : Prop :=
  ∀ S ∈ 𝓝 (0 : ℝ), ∃ δ > 0, ∀ᶠ s in 𝓝 r, ∀ w, IrreducibleAt g h s w →
    InTube g.frame u w δ → ∃ t ∈ S, ρ t = s ∧
      criticalValue g h s w = criticalValue g h (ρ t) (U t) ∧
      ∀ e : ℤ, HasGrading g s w e → HasGrading g (ρ t) (U t) e

/-- Extract the finite root germs from the coupling, action and graded coverage of
a chart. A realization supplied by the curve has precisely the derivative required
by the monopole energy formula. -/
theorem halfArcs_of_chart (hσ : σ ≠ 0) (ρ : ℝ → ℝ) (U : ℝ → Configuration I M)
    (hρ : AnalyticAt ℝ ρ 0) (hρ0 : ρ 0 = r)
    (hV : AnalyticAt ℝ (fun t => criticalValue g h (ρ t) (U t)) 0)
    (hsol : ∀ᶠ t in 𝓝 (0 : ℝ), Solves g h (ρ t) (U t))
    (hD : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun z => criticalValue g h (ρ z) (U z))
      ((-(energy g 0 (U t)) / 2) * deriv ρ t) t)
    (hG : ∀ᶠ t in 𝓝 (0 : ℝ), deriv ρ t ≠ 0 → ∀ᶠ z in 𝓝 t,
      HasGrading g (ρ z) (U z) d ↔ HasGrading g (ρ t) (U t) d)
    (hcov : CoversTube g h r u ρ U) :
    ∃ δ > 0, ∃ A : Finset C(ℝ, ℝ), (∀ v ∈ A, RootGerm r σ v) ∧
      ∀ᶠ s in side r σ, (∀ v ∈ A, Realized g h d s v) ∧
        ∀ w, IrreducibleAt g h s w → HasGrading g s w d → InTube g.frame u w δ →
          ∃ v ∈ A, v s = criticalValue g h s w := by
  let G := fun t => Solves g h (ρ t) (U t) ∧ HasGrading g (ρ t) (U t) d
  have hgrade : ∀ᶠ t in 𝓝 (0 : ℝ), deriv ρ t ≠ 0 → ∀ᶠ z in 𝓝 t, G z ↔ G t := by
    filter_upwards [hsol, eventually_eventually_nhds.mpr hsol, hG] with t hst hsz hgt ht
    filter_upwards [hsz, hgt ht] with z hs hg
    simp only [G, hst, hs, true_and, hg]
  obtain ⟨A, hroot, hreal, hcover⟩ := analytic_curve_action_germs hσ hρ hρ0 hV hD hgrade
  obtain ⟨δ, hδ, htube⟩ := hcov _ (hcover.and hsol)
  refine ⟨δ, hδ, A, hroot, ?_⟩
  filter_upwards [hreal, htube.filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : ∀ᶠ s in side r σ, 0 < σ * (s - r))] with s hreal' ht hs
  constructor
  · intro v hv
    obtain ⟨t, hgt, hts, he, hd⟩ := hreal' v hv
    subst s
    exact ⟨U t, hgt.1, hgt.2, he, hd⟩
  · intro w hw hg hwδ
    obtain ⟨t, ⟨hct, hst⟩, hts, hact, hgr⟩ := ht w hw hwδ
    subst s
    obtain ⟨v, hv, hev⟩ := hct hs ⟨hst, hgr _ hg⟩
    exact ⟨v, hv, hev.trans hact.symm⟩

end Submission.Obl.Weinstein__irreducibleActionHalfArcs
