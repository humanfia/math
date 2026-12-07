import Submission.Lib.FramedRampEstimate.ContinuationEnergy
import Submission.Obl.Weinstein__boundedCoulombGauge
import Submission.Obl.Weinstein__hessianSpectralWindows.UnitaryGauge
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalCoulomb
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.CurlFamily
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.DiracContinuation
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.PhaseTransport
import Submission.Obl.Weinstein__parametricIrreducibleTransversality.Selection

/-! # Regular perturbations from local charts on divergence-free representatives -/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalCoulomb

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.MonopoleSliceCover Submission.Lib.MonopoleProjection Submission.Lib.MonopoleCoulomb
open Submission.Obl.Weinstein__hessianSpectralWindows
open Filter Function MeasureTheory Set
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c} {F : CurlFamily g}

-- From the proof of irreducible_of_phase in o054/x0124, Cover.lean at af5458e.
omit [CompactSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] in
private theorem phase_irreducible {h : OneForm I (M := M)} {r : ℝ} {u v : Configuration I M}
    (hu : IrreducibleAt g h r u) (hp : PhaseRelated u v) : IrreducibleAt g h r v := by
  obtain ⟨q,hq,h1,hF,hψ,hA⟩ := hp
  have hv : v = gaugeChange hq u := by
    cases v with
    | mk P F ψ =>
      congr
      · ext x X
        exact hA x X
      · exact funext hψ
  refine ⟨hv ▸ solves_gaugeChange g hq h1 hu.1, fun hz => hu.2 ?_⟩
  funext x
  have h0 : q x • u.spinor x = 0 := (hψ x).symm.trans (congrFun hz x)
  exact (smul_eq_zero.mp h0).resolve_left fun h => by simpa [h] using h1 x

theorem representative (z : Point F) : ∃ w : Point F,
    w.parameter = z.parameter ∧ w.coupling = z.coupling ∧ PhaseRelated z.config w.config ∧
      IsCoulomb w := by
  let B : C(M,Fin 3 → ℝ) :=
    ⟨_,continuous_pi fun j => Submission.Lib.FramedRampEstimate.magnetic_continuous g z.config.curvature j⟩
  obtain ⟨_,gauge⟩ := Submission.Weinstein.boundedCoulombGauge E H I M a c g ‖B‖
  have bound (x : M) (j : Fin 3) : |g.frame.magnetic z.config.curvature x j| ≤ ‖B‖ :=
    (norm_le_pi_norm (B x) j).trans (B.norm_coe_le_norm x)
  obtain ⟨v,hv,hd,_⟩ := gauge z.config z.irreducible.1.2.1 bound
  exact ⟨⟨z.parameter,z.coupling,v,z.above_one,phase_irreducible z.irreducible hv⟩,rfl,rfl,hv,hd⟩

def Detected (F : CurlFamily g) : Prop :=
  ∀ (z : Point F) (v : M → Variation), Eigen g z.coupling z.config 1 0 v →
    (∀ t : Parameters, (∫ x, ∑ j, (v x).1 j * F.force t x j ∂g.vol) = 0) → v = 0

def Represents (A : Chart) (z : Point F) : Prop :=
  ∃ x ∈ A.source, A.parameter x = z.parameter ∧ A.coupling x = z.coupling ∧
    (Surjective (fderiv ℝ A.parameter x) → ParameterRegular g z.coupling z.config) ∧
    (Surjective (fderiv ℝ (fun y => (A.parameter y,A.coupling y)) x) → inGap g z.coupling z.config 1 0)

def ChartsAt (F : CurlFamily g) : Prop :=
  ∀ o : Point F, IsCoulomb o → ∃ ε > 0, ∃ A : Chart, ∀ z : Point F,
    IsCoulomb z → Near o z ε → Represents A z

omit [Fact (Module.finrank ℝ E = 3)] in
private theorem detected (F : CurlFamily g) : Detected F := by
  intro z v hv ht
  let b : C(M, Fin 3 → ℝ) := ⟨fun x => (v x).1, continuous_fst.comp hv.1.continuous⟩
  have hnon : ∃ x, z.config.spinor x ≠ 0 := by
    by_contra! hz
    exact z.irreducible.2 (funext hz)
  exact DiracOperators.annihilator_zero g (zero_lt_one.trans z.above_one)
    z.irreducible.1 hnon hv (F.total b ht)

set_option maxHeartbeats 800000 in
theorem transverse_of_global_charts (g : Background a c)
    (localCharts : ∀ F : CurlFamily g, Detected F → ChartsAt F)
    {δ : ℝ} (hδ : 0 < δ) : ∃ h : OneForm I (M := M), g.frame.Small h δ ∧
      (∀ r u, 1 < r → IrreducibleAt g h r u → ParameterRegular g r u) ∧
      ∀ᵐ r : ℝ, 1 < r → ∀ u, IrreducibleAt g h r u → inGap g r u 1 0 := by
  classical
  obtain ⟨F⟩ := exists_curl_family g
  let Z := {z : Point F // IsCoulomb z}
  choose ρ hρ A hchart using fun o : Z => localCharts F (detected F) o.val o.property
  obtain ⟨S,hS,hcover⟩ := countable_near F ρ hρ
  let : Countable S := hS.to_subtype
  let atlas (o : S) := A o.val
  have represented (z : Point F) : ∃ o : S, Represents (atlas o) z := by
    obtain ⟨w,hp,hr,phase,hw⟩ := representative z
    obtain ⟨o,ho,near⟩ := hcover ⟨w,hw⟩
    obtain ⟨x,hx,hpx,hrx,hparam,hgap⟩ := hchart o w hw near
    rw [hr] at hparam hgap
    have ht := regularity_of_phaseRelated g z.coupling phase
    exact ⟨⟨o, ho⟩, x, hx, hpx.trans hp, hrx.trans hr, ht.1.comp hparam, ht.2.comp hgap⟩
  obtain ⟨p,hp,hparam,hcoupling⟩ := select_regular_parameter atlas δ hδ
  refine ⟨F.form p, fun j js hjs x => ((F.small p) j js hjs x).trans hp.le, ?_, ?_⟩
  · intro r u hr hu
    obtain ⟨o,x,hx,hpx,_,hreg,_⟩ := represented ⟨p,r,u,hr,hu⟩
    exact hreg (hparam o x hx hpx)
  · filter_upwards [hcoupling] with r hgood
    intro hr u hu
    obtain ⟨o,x,hx,hpx,hrx,_,hgap⟩ := represented ⟨p,r,u,hr,hu⟩
    exact hgap (hgood o x hx hpx hrx)

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalCoulomb
