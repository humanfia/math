import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryPruning
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MarkedReferenceFloors

/-! Critical cuts for the actual polynomial residual, made before any
intercept class. The bill uses the complete original packet reference and
can be encoded as one world exception for the actual source producer. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreCritical

open MeasureTheory Set Metric
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic (HasRealExtension)
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreDensity

noncomputable section
set_option autoImplicit false

def criticalEvent (base : Incidence → Base) (f : Base → ℝ) (g : SignalGradientData f)
    (A : ℝ) (J : ℕ) : Set Incidence :=
  if 0 < g.amplitude then {z | base z ∈ closedBall (0 : Base) 1 ∧
    |signalPartial f g.coordinate (base z)| ≤ g.amplitude/(2*A^J)} else ∅

theorem criticalEvent_measurable {D : ℕ} (base : Incidence → Base) (hb : Measurable base)
    (f : Base → ℝ) (g : SignalGradientData f)
    (hext : AlgebraicExtension D (signalPartial f g.coordinate)) (A : ℝ) (J : ℕ) :
    MeasurableSet (criticalEvent base f g A J) := by
  classical
  unfold criticalEvent
  split_ifs
  · exact (measurable_algebraic_sublevel hext _).preimage hb
  · exact MeasurableSet.empty

theorem criticalEvent_mass {D J : ℕ} (hjet : JetBound D J)
    (base : Incidence → Base) (hb : Measurable base) (f : Base → ℝ) (g : SignalGradientData f)
    (hext : AlgebraicExtension D (signalPartial f g.coordinate))
    (μ : Measure Incidence) (cap ref : ENNReal) (hcap : μ.map base ≤ (cap*ref) • volume)
    {A : ℝ} (hA : 2 ≤ A) : μ (criticalEvent base f g A J) ≤ cap*ref*ENNReal.ofReal A⁻¹ := by
  classical
  unfold criticalEvent
  split_ifs with hG
  · exact g.original_critical_mass_le hjet hG hext μ base hb cap ref hcap hA
  · simp

/-- The actual original law and its original density cuts supply the
entire critical-region estimate for every degree-q potential. -/
theorem residual_critical_event {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σp)
    (b : Fin p.C) (hrL : p.r (p.lev b) ≤ d.L)
    (μ : Measure Incidence)
    (hμ : μ ≤ ENNReal.ofReal (d.ω k (p.world b)) • d.incidenceMeasure k (p.world b))
    (hsupp : ∀ᵐ z ∂μ, z ∈ p.counted b) {loss τ : ℝ} (hloss : 0 < loss)
    (hpure : ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
      ∀ᵐ z ∂μ, d.g k (p.world b) t
        (observation (d.B k (p.world b)) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t+τ)))
    (Q R : Poly) (hQ : Q.totalDegree ≤ 2) (hR : R.totalDegree ≤ 2)
    (P : MvPolynomial (Fin 3) ℝ) {q : ℕ} (hP : P.totalDegree ≤ q)
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ^2=1) (hpos : DiscPosOn Q c (2*r))
    (g : SignalGradientData (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ))
    {D J : ℕ} (hD : 24*(24+q)+2 ≤ D) (hjet : JetBound D J) {A : ℝ} (hA : 2 ≤ A) :
    let V := criticalEvent
      (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r)
      (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ) g A J
    MeasurableSet V ∧ μ V ≤ quarterPacketBaseFactor (d.N k) loss τ p.κ r*
      originalReference p (d.ω k) (d.ν k) b*ENNReal.ofReal A⁻¹ := by
  have hex0 := (core_residual_first_extensions p b Q R hQ hR P hP c hr hσ hpos 1 one_ne_zero).2
    (Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets.basis g.coordinate)
  have hex1 : HasRealExtension (24*(24+q)+2)
      (signalPartial (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ) g.coordinate) := by
    change AlgebraicExtension (24*(24+q)+2) (fun x => iteratedFDeriv ℝ 1
      (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ) x
        (fun _ => Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets.basis g.coordinate))
    simpa only [div_one] using hex0
  have hex : AlgebraicExtension D
      (signalPartial (coreSheetSignal Q (unitNativeTest p b 1 (residual R P)) c r σ) g.coordinate) :=
    hex1.mono_degree hD
  have hbase := measurable_quarterNativePoint p b (hp.chart b).1
    (zero_lt_one.trans_le hp.one_le_slack) c r
  exact ⟨criticalEvent_measurable _ hbase _ g hex A J,
    criticalEvent_mass hjet _ hbase _ g hex μ _ _
      (quarter_reference_cap hd hp b hrL μ hμ hsupp hloss hpure c hr) hA⟩

/-- A finite family of preclass core cuts becomes one ORIGINAL world
exception. Its cardinality is the core menu size, never the intercept count. -/
theorem marked_world_exception {d : ProblemData} {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
    (hN : 0 ≤ d.N k) (hν : ∀ w, IsProbabilityMeasure (d.ν k w))
    (hω : ∀ w, 0 ≤ d.ω k w) (hω1 : ∑ w,d.ω k w=1)
    {ι : Type*} [Fintype ι]
    (marks : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Set Incidence)
    (hm : ∀ b i, MeasurableSet (marks b i)) (bill : ENNReal)
    (hbill : ∀ b i, ENNReal.ofReal (d.ω k (p.world b.1))*
      d.incidenceMeasure k (p.world b.1) (marks b i) ≤
        bill*originalReference p (d.ω k) (d.ν k) b.1) :
    ∃ bad : Fin (d.W k) → Set Incidence, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (bad w)) ≤
        (Fintype.card ι : ENNReal)*bill*(ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ)) ∧
      ∀ b i, marks b i ⊆ bad (p.world b.1) := by
  classical
  let world := fun z : MarkedOriginalPair a (d.N k) d.L α ι => p.world z.1.1
  let omitted := fun z : MarkedOriginalPair a (d.N k) d.L α ι => marks z.1 z.2
  refine ⟨worldOmission world omitted,worldOmission_measurable world omitted
    (fun z => hm z.1 z.2),?_,?_⟩
  · calc
      _ ≤ ∑ z : MarkedOriginalPair a (d.N k) d.L α ι,
          ENNReal.ofReal (d.ω k (world z))*d.incidenceMeasure k (world z) (omitted z) :=
        worldOmission_mass (d.incidenceMeasure k) (fun w => ENNReal.ofReal (d.ω k w)) world omitted
      _ ≤ ∑ z : MarkedOriginalPair a (d.N k) d.L α ι,
          bill*originalReference p (d.ω k) (d.ν k) z.1.1 :=
        Finset.sum_le_sum (fun z _ => hbill z.1 z.2)
      _ = bill*∑ z : MarkedOriginalPair a (d.N k) d.L α ι,
          originalReference p (d.ω k) (d.ν k) z.1.1 := by rw [Finset.mul_sum]
      _ ≤ bill*((Fintype.card ι : ENNReal)*(ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ))) :=
        mul_le_mul' le_rfl (marked_original_pair_reference_budget hp ha hN hν hω hω1 (ι := ι))
      _ = _ := by ring
  · intro b i z hz
    exact ⟨(b,i),rfl,hz⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreCritical
