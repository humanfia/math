import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalSafeWorld
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCriticalCut

/-! Four actual preclass world cuts. Their bills use complete original
references, and their events do not depend on an intercept class. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPreclassCatalog

noncomputable section
set_option autoImplicit false

def coarseEvents {W : ℕ} (p : OriginalPath W) (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p) (N L α : ℝ)
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (B : Fin W → ℝ) (Good : Fin W → Set Incidence) {r : ℝ}
    (b : OriginalPair (a := a) (Nk := N) (L := L) (α := α)) (i : CoreSignMark r) :
    Set Incidence :=
  if p.r (p.lev b.1) ≤ L then
    Good (p.world b.1) ∩ (p.counted b.1 ∩ coreSignMarks hframe hκ B r b i) else ∅

def fineEvents {W : ℕ} (p : OriginalPath W) (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p) (N L α : ℝ)
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (B : Fin W → ℝ) (Good : Fin W → Set Incidence) {r t : ℝ}
    (b : OriginalPair (a := a) (Nk := N) (L := L) (α := α)) (i : Mark r t) :
    Set Incidence :=
  if p.r (p.lev b.1) ≤ L then
    Good (p.world b.1) ∩ (p.counted b.1 ∩ markSet p a hframe hκ N B b.2 i b.1) else ∅

structure CoreCuts {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    (a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p) (α : ℝ) (Good : Fin (d.W k) → Set Incidence)
    (loss τ r t : ℝ) (hr : 0 < r) (ht : 0 < t)
    (θ₀ θc θf : ENNReal) (Acrit : ℝ) (J : ℕ) where
  safeBad : Fin (d.W k) → Set Incidence
  safeBad_meas : ∀ w, MeasurableSet (safeBad w)
  safeBad_cost : (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (safeBad w)) ≤
    θ₀*(ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ))
  safe : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
    p.r (p.lev b.1) ≤ d.L → originalReference p (d.ω k) (d.ν k) b.1 ≠ 0 →
    (∃ z ∈ Good (p.world b.1) ∩ p.counted b.1, z ∉ safeBad (p.world b.1)) →
    packetLowCurvature p b.1 (d.N k) (d.B k (p.world b.1)) →
    ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) z) ∈
        nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r
  coarseBad : Fin (d.W k) → Set Incidence
  coarseBad_meas : ∀ w, MeasurableSet (coarseBad w)
  coarseBad_cost : (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (coarseBad w)) ≤
    (Fintype.card (CoreSignMark r) : ENNReal)*θc*
      (ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ))
  coarse_floor : ∀ b (i : CoreSignMark r) z,
    z ∈ coarseEvents p a (d.N k) d.L α (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) Good b i → z ∉ coarseBad (p.world b.1) →
    θc*originalReference p (d.ω k) (d.ν k) b.1 ≤
      ENNReal.ofReal (d.ω k (p.world b.1))*d.incidenceMeasure k (p.world b.1)
        (coarseEvents p a (d.N k) d.L α (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) Good b i)
  fineBad : Fin (d.W k) → Set Incidence
  fineBad_meas : ∀ w, MeasurableSet (fineBad w)
  fineBad_cost : (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (fineBad w)) ≤
    (Fintype.card (Mark r t) : ENNReal)*θf*
      (ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ))
  fine_floor : ∀ b (i : Mark r t) z,
    z ∈ fineEvents p a (d.N k) d.L α (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) Good b i → z ∉ fineBad (p.world b.1) →
    θf*originalReference p (d.ω k) (d.ν k) b.1 ≤
      ENNReal.ofReal (d.ω k (p.world b.1))*d.incidenceMeasure k (p.world b.1)
        (fineEvents p a (d.N k) d.L α (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) Good b i)
  criticalBad : Fin (d.W k) → Set Incidence
  criticalBad_meas : ∀ w, MeasurableSet (criticalBad w)
  criticalBad_cost : (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (criticalBad w)) ≤
    (Fintype.card (RefinedMark r t) : ENNReal)*
      (quarterPacketBaseFactor (d.N k) loss τ p.κ (r*t)*ENNReal.ofReal Acrit⁻¹)*
        (ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ))
  critical : ∀ (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α))
    (i : RefinedMark r t), p.r (p.lev b.1) ≤ d.L →
    ∀ z ∈ Good (p.world b.1) ∩ p.counted b.1, z ∉ criticalBad (p.world b.1) →
    let x := quarterNativePoint p b.1 (hp.chart b.1).1 (zero_lt_one.trans_le hp.one_le_slack)
      (refinedCoreCenter r t i) (r*t) z
    let g := gradient p a (d.N k) (d.B k) b.1 b.2 (hp.chart b.1).2.2.2.2.1 hr ht i
    x ∈ closedBall (0 : Base) 1 → 0 < g.amplitude →
      g.amplitude/(2*Acrit^J) < |signalPartial
        (coreSheetSignal (preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
          (unitNativeTest p b.1 1 (OriginalPotentialCores.residual
            (p.test (a.original b.2)) (a.potential b.2)))
          (refinedCoreCenter r t i) (r*t) (preclassCoreSign p (d.N k) (d.B k) b.1 r t i))
        g.coordinate x|

theorem exists_core_cuts_constants :
    ∃ Ccoef Ccore : ℝ, 0 < Ccoef ∧ 0 < Ccore ∧
    ∀ {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m Mp Dp : ℕ}
      {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
      (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
      {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
      (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
      {loss τ r t : ℝ} (hloss : 0 < loss) (hr : 0 < r) (ht : 0 < t)
      (Good : Fin (d.W k) → Set Incidence) (hGood : ∀ w, MeasurableSet (Good w))
      (hpure : ∀ w z, z ∈ Good w →
        ∀ u ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
          d.g k w u (observation (d.B k w) (delta (d.N k) u) z) ≤
            ENNReal.ofReal (d.N k ^ (-d.f u+τ)))
      (θ₀ θc θf : ENNReal) (v : ℝ), 0 < v → v ≤ 1 →
      ENNReal.ofReal v*unitPacketBaseFactor (d.N k) loss τ p.κ ≤ θ₀ → r ≤ 1/32 →
      18*Ccore*(Ccoef*(96/v)^6*(3*p.κ^2))*r < 1/(2*p.κ^2) →
      ∀ {D J : ℕ}, 24*(24+q)+2 ≤ D → JetBound D J →
      ∀ Acrit : ℝ, 2 ≤ Acrit → Nonempty (CoreCuts hp a α Good loss τ r t hr ht θ₀ θc θf Acrit J) := by
  obtain ⟨Ccoef,Ccore,hCcoef,hCcore,hsafe⟩ := OriginalSafeWorld.exists_world_safe_core_constants
  refine ⟨Ccoef,Ccore,hCcoef,hCcore,?_⟩
  intro d S η hd k m Mp Dp p κ₁ δ₀ σp s hp a Ξ Mf Df q α e H ha loss τ r t hloss hr ht
    Good hGood hpure θ₀ θc θf v hv hv1 hbudget hr1 hsmall D J hD hjet Acrit hA
  classical
  obtain ⟨bs,hbs,hcs,hs⟩ := hsafe hd hp ha hloss Good hGood hpure θ₀ v r hv hv1 hbudget hr hr1 hsmall
  let cm := coarseEvents p a (d.N k) d.L α (fun b => (hp.chart b).1)
    (zero_lt_one.trans_le hp.one_le_slack) (d.B k) Good (r := r)
  let fm := fineEvents p a (d.N k) d.L α (fun b => (hp.chart b).1)
    (zero_lt_one.trans_le hp.one_le_slack) (d.B k) Good (r := r) (t := t)
  have hcm b i : MeasurableSet (cm b i) := by
    dsimp only [cm,coarseEvents]
    split_ifs
    · exact (hGood _).inter ((hp.counted_measurable _).inter
        (measurableSet_coreSignMarks _ _ _ _ _ _))
    · exact MeasurableSet.empty
  have hfm b i : MeasurableSet (fm b i) := by
    dsimp only [fm,fineEvents]
    split_ifs
    · exact (hGood _).inter ((hp.counted_measurable _).inter
        (measurableSet_markSet _ _ _ _ _ _ _ _ _))
    · exact MeasurableSet.empty
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hN : 0 ≤ d.N k := by linarith only [hd.1 k]
  have hν w := ((hdata k).2.2.2.1 w).1
  obtain ⟨bc,hbc,hcc,hc⟩ := OriginalMarkedFloors.preclass_floor_world_cut hp ha hN hν
    (hdata k).2.1 (hdata k).2.2.1 cm hcm θc
  obtain ⟨bf,hbf,hcf,hf⟩ := OriginalMarkedFloors.preclass_floor_world_cut hp ha hN hν
    (hdata k).2.1 (hdata k).2.2.1 fm hfm θf
  obtain ⟨bk,hbk,hck,hk⟩ := OriginalPotentialCriticalCut.world_critical_cut hd hp ha hloss
    (mul_pos hr ht) Good hGood hpure
    (fun b i => preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
    (fun _ i => refinedCoreCenter r t i)
    (fun b i => preclassCoreSign p (d.N k) (d.B k) b.1 r t i)
    (fun b _ => safeCoreTest_degree _ (originalGraphTest_degree p _ _ b.1
      (hp.chart b.1).2.2.2.2.1) _ _)
    (fun b i => originalGraphSign_sq p _ _ b.1 i.1.2)
    (fun _ _ => safeCoreTest_discPosOn _ _ _)
    (fun b i => gradient p a _ _ b.1 b.2 (hp.chart b.1).2.2.2.2.1 hr ht i) hD hjet hA
  exact ⟨⟨bs,hbs,hcs,hs,bc,hbc,hcc,hc,bf,hbf,hcf,hf,bk,hbk,hck,hk⟩⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCorePreparation
