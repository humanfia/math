import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalMarkedFloors

/-! An actual original-world critical cut for every polynomial potential
and every finite safe original-core catalog. All data precede the intercept
class, and the total bill contains only the core count and original references. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCriticalCut

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic (HasRealExtension)
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCores
open Submission.Obl.k4_profile_adapted_degree_reduction.OriginalCoreCritical

noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 16000000 in
theorem world_critical_cut {d : ProblemData} {S η : ℝ} (hd : d.Valid S η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasData p}
    {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df q α e H)
    {loss τ r : ℝ} (hloss : 0 < loss) (hr : 0 < r)
    (Good : Fin (d.W k) → Set Incidence) (hGood : ∀ w, MeasurableSet (Good w))
    (hpure : ∀ w z, z ∈ Good w →
      ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
        d.g k w t (observation (d.B k w) (delta (d.N k) t) z) ≤
          ENNReal.ofReal (d.N k ^ (-d.f t+τ)))
    {ι : Type*} [Fintype ι]
    (Q : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Poly)
    (c : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Base)
    (sign : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → ℝ)
    (hQ : ∀ b i, (Q b i).totalDegree ≤ 2) (hsign : ∀ b i, sign b i^2=1)
    (hsafe : ∀ b i, DiscPosOn (Q b i) (c b i) (2*r))
    (g : ∀ b i, SignalGradientData (coreSheetSignal (Q b i)
      (unitNativeTest p b.1 1 (residual (p.test (a.original b.2)) (a.potential b.2)))
        (c b i) r (sign b i)))
    {D J : ℕ} (hD : 24*(24+q)+2 ≤ D) (hjet : JetBound D J) {A : ℝ} (hA : 2 ≤ A) :
    let base := fun b i => quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) (c b i) r
    ∃ bad : Fin (d.W k) → Set Incidence, (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (d.ω k w)*d.incidenceMeasure k w (bad w)) ≤
        (Fintype.card ι : ENNReal)*(quarterPacketBaseFactor (d.N k) loss τ p.κ r*
          ENNReal.ofReal A⁻¹)*(ENNReal.ofReal (d.N k ^ α)*ENNReal.ofReal (m : ℝ)) ∧
      ∀ b i, p.r (p.lev b.1) ≤ d.L → ∀ z ∈ Good (p.world b.1) ∩ p.counted b.1,
        z ∉ bad (p.world b.1) → base b i z ∈ closedBall (0 : Base) 1 →
        0 < (g b i).amplitude → (g b i).amplitude/(2*A^J) <
          |signalPartial (coreSheetSignal (Q b i)
            (unitNativeTest p b.1 1 (residual (p.test (a.original b.2)) (a.potential b.2)))
              (c b i) r (sign b i)) (g b i).coordinate (base b i z)| := by
  classical
  dsimp only
  let base := fun b i => quarterNativePoint p b.1 (hp.chart b.1).1
    (zero_lt_one.trans_le hp.one_le_slack) (c b i) r
  let f := fun b i => coreSheetSignal (Q b i)
    (unitNativeTest p b.1 1 (residual (p.test (a.original b.2)) (a.potential b.2)))
      (c b i) r (sign b i)
  have hP (v : Fin a.n) : (a.potential v).totalDegree ≤ q := by
    obtain ⟨_,_,_,_,_,_,hP,_,_⟩ := ha.2.2.2.2.2.2.2.2.1 v
    exact hP
  have hex b i : AlgebraicExtension (24*(24+q)+2) (signalPartial (f b i) (g b i).coordinate) := by
    change AlgebraicExtension (24*(24+q)+2) (fun x => iteratedFDeriv ℝ 1 (f b i) x
      (fun _ => Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets.basis (g b i).coordinate))
    simpa only [div_one] using (core_residual_first_extensions p b.1 (Q b i)
      (p.test (a.original b.2)) (hQ b i) (hp.chart (a.original b.2)).2.2.2.2.1
      (a.potential b.2) (hP b.2) (c b i) hr (hsign b i) (hsafe b i) 1 one_ne_zero).2
        (Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets.basis (g b i).coordinate)
  let crit := fun b i => criticalEvent (base b i) (f b i) (g b i) A J
  have hcrit b i : MeasurableSet (crit b i) :=
    criticalEvent_measurable _ (measurable_quarterNativePoint _ _ _ _ _ _) _ (g b i) (hex b i) _ _
  let marks := fun b i => if p.r (p.lev b.1) ≤ d.L then
    crit b i ∩ (Good (p.world b.1) ∩ p.counted b.1) else ∅
  have hm b i : MeasurableSet (marks b i) := by
    dsimp only [marks]
    split_ifs
    · exact (hcrit b i).inter ((hGood _).inter (hp.counted_measurable _))
    · exact MeasurableSet.empty
  have hbill b i : ENNReal.ofReal (d.ω k (p.world b.1))*
      d.incidenceMeasure k (p.world b.1) (marks b i) ≤
        (quarterPacketBaseFactor (d.N k) loss τ p.κ r*ENNReal.ofReal A⁻¹)*
          originalReference p (d.ω k) (d.ν k) b.1 := by
    dsimp only [marks]
    split_ifs with hrL
    · let μ := (ENNReal.ofReal (d.ω k (p.world b.1)) • d.incidenceMeasure k (p.world b.1)).restrict
        (Good (p.world b.1) ∩ p.counted b.1)
      have hdom : μ ≤ ENNReal.ofReal (d.ω k (p.world b.1)) • d.incidenceMeasure k (p.world b.1) :=
        Measure.restrict_le_self
      have hsup : ∀ᵐ z ∂μ, z ∈ Good (p.world b.1) ∩ p.counted b.1 :=
        ae_restrict_mem ((hGood _).inter (hp.counted_measurable _))
      have hpure' : ∀ t ∈ Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss,
          ∀ᵐ z ∂μ, d.g k (p.world b.1) t
            (observation (d.B k (p.world b.1)) (delta (d.N k) t) z) ≤
              ENNReal.ofReal (d.N k ^ (-d.f t+τ)) := by
        intro t ht
        filter_upwards [hsup] with z hz
        exact hpure _ z hz.1 t ht
      have hh := (residual_critical_event hd hp b.1 hrL μ hdom
        (hsup.mono (fun _ hz => hz.2)) hloss hpure' (Q b i) (p.test (a.original b.2))
        (hQ b i) (hp.chart (a.original b.2)).2.2.2.2.1 (a.potential b.2) (hP b.2)
        (c b i) hr (hsign b i) (hsafe b i) (g b i) hD hjet hA).2
      change μ (crit b i) ≤ _ at hh
      rw [Measure.restrict_apply (hcrit b i),Measure.smul_apply,smul_eq_mul] at hh
      exact hh.trans_eq (by ring)
    · simp
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨bad,hbad,hcost,hsub⟩ := marked_world_exception hp ha (by linarith only [hd.1 k])
    (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 marks hm
    (quarterPacketBaseFactor (d.N k) loss τ p.κ r*ENNReal.ofReal A⁻¹) hbill
  refine ⟨bad,hbad,hcost,?_⟩
  intro b i hrL z hz hnot hcore hG
  by_contra hn
  apply hnot
  apply hsub b i
  dsimp only [marks]
  rw [if_pos hrL]
  refine ⟨?_,hz⟩
  change z ∈ criticalEvent (base b i) (f b i) (g b i) A J
  rw [criticalEvent,if_pos hG]
  exact ⟨hcore,le_of_not_gt hn⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OriginalPotentialCriticalCut
