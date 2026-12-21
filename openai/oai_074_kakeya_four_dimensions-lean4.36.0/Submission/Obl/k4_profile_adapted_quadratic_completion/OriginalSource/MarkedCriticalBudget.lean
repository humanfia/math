import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GraphCriticalCut
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MarkedReferenceFloors

/-!
# Simultaneous original-pair critical cuts before intercept classes

The finite marks are native cores and branches. Summing the actual packet estimates
costs their cardinality times the FULL original-reference budget. No intercept-class
mass appears in the cut or in its bill.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets
open scoped ENNReal BigOperators

noncomputable section

section Actual

variable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df qd : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df qd α e H)
    {Sdim τ : ℝ} {R U : Finset ℝ}

include hp ha in
/-- Remove the union of actual marked bad regions from the prepared original law.
The unchanged original-pair reference budget supplies the entire global loss. -/
theorem PreparedDensitySource.exists_remove_marked_original_bad
    (q : PreparedDensitySource d k p a H m α Sdim τ R U)
    (hNk : 0 ≤ d.N k) (hν : ∀ w, IsProbabilityMeasure (d.ν k w))
    (hω : ∀ w, 0 ≤ d.ω k w) (hω1 : ∑ w, d.ω k w = 1)
    {ι : Type*} [Fintype ι]
    (bad : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Set Incidence)
    (hbad : ∀ b i, MeasurableSet (bad b i)) (bill : ENNReal)
    (hbill : ∀ b i, q.packetLaw b.2 b.1 (bad b i) ≤
      bill * originalReference p (d.ω k) (d.ν k) b.1) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ q.law ∧
      q.law univ ≤ ρ univ + (Fintype.card ι : ENNReal) * bill *
        (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ᵐ z ∂ρ, ∀ b i, z ∈ originalPairEvent b → z.2 ∉ bad b i := by
  classical
  let Bad := ⋃ j : MarkedOriginalPair a (d.N k) d.L α ι, originalMarkedPairEvent bad j
  have hBad : MeasurableSet Bad :=
    MeasurableSet.iUnion (originalMarkedPairEvent_measurable hp bad hbad)
  have hevent (j : MarkedOriginalPair a (d.N k) d.L α ι) :
      q.law (originalMarkedPairEvent bad j) = q.packetLaw j.1.2 j.1.1 (bad j.1 j.2) := by
    rw [PreparedDensitySource.packetLaw, Measure.restrict_apply (hbad _ _),
      sourceSlice_apply _ _ ((hbad _ _).inter (hp.counted_measurable _))]
    congr 1
    ext z
    simp only [originalMarkedPairEvent, originalPairEvent,
      Submission.Obl.k4_general_compared_layers_velocity_lists.sliceEvent,
      mem_inter_iff, mem_preimage, mem_prod, mem_singleton_iff]
    tauto
  have hcost : q.law Bad ≤ (Fintype.card ι : ENNReal) * bill *
      (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) := by
    calc q.law Bad ≤ ∑ j : MarkedOriginalPair a (d.N k) d.L α ι,
          q.law (originalMarkedPairEvent bad j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j : MarkedOriginalPair a (d.N k) d.L α ι,
          bill * originalReference p (d.ω k) (d.ν k) j.1.1 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [hevent]
        exact hbill j.1 j.2
      _ = bill * ∑ j : MarkedOriginalPair a (d.N k) d.L α ι,
          originalReference p (d.ω k) (d.ν k) j.1.1 := (Finset.mul_sum _ _ _).symm
      _ ≤ bill * ((Fintype.card ι : ENNReal) *
          (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ))) :=
        mul_le_mul' le_rfl (marked_original_pair_reference_budget hp ha hNk hν hω hω1 (ι := ι))
      _ = _ := by ring
  refine ⟨q.law.restrict Badᶜ, Measure.restrict_le_self, ?_, ?_⟩
  · rw [Measure.restrict_apply_univ]
    calc q.law univ = q.law Badᶜ + q.law Bad := by
           simpa only [compl_compl] using (measure_add_measure_compl (μ := q.law) hBad.compl).symm
      _ ≤ _ := add_le_add le_rfl hcost
  · filter_upwards [ae_restrict_mem hBad.compl] with z hz
    intro b i hpair hmem
    exact hz (mem_iUnion.mpr ⟨(b, i), hpair, hmem⟩)

include hp ha in
set_option maxHeartbeats 12800000 in
/-- A finite catalog of genuine root/center cores supplies its own simultaneous critical
cut on the actual prepared source. Zero-gradient cores require no deletion. The chosen
signals and gradients precede every intercept class. -/
theorem PreparedDensitySource.exists_core_graph_critical_cut {η loss : ℝ}
    (hd : d.Valid Sdim η) (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α Sdim τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (hrL : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.r (p.lev b.1) ≤ d.L) {ι : Type*} [Fintype ι]
    (c : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Base)
    (Q P : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → Poly)
    (sign : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) → ι → ℝ)
    {r : ℝ} (hr : 0 < r)
    (hQ : ∀ b i, (Q b i).totalDegree ≤ 2) (hP : ∀ b i, (P b i).totalDegree ≤ 2)
    (hsign : ∀ b i, sign b i ^ 2 = 1)
    (hpos : ∀ b i, DiscPosOn (Q b i) (c b i) (2 * r))
    (g : ∀ b i, SignalGradientData (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i)))
    {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J) {A : ℝ} (hA : 2 ≤ A) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ q.law ∧
      q.law univ ≤ ρ univ + (Fintype.card ι : ENNReal) *
        (quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal A⁻¹) *
          (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ᵐ z ∂ρ, ∀ b i, z ∈ originalPairEvent b →
        let x := quarterNativePoint p b.1 (hp.chart b.1).1
          (zero_lt_one.trans_le hp.one_le_slack) (c b i) r z.2
        x ∈ closedBall (0 : Base) 1 → 0 < (g b i).amplitude →
          (g b i).amplitude / (2 * A ^ J) <
            |signalPartial (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i))
              (g b i).coordinate x| := by
  classical
  let base := fun b i => quarterNativePoint p b.1 (hp.chart b.1).1
    (zero_lt_one.trans_le hp.one_le_slack) (c b i) r
  let bad := fun b i => if 0 < (g b i).amplitude then
    {z : Incidence | base b i z ∈ closedBall (0 : Base) 1 ∧
      |signalPartial (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i))
        (g b i).coordinate (base b i z)| ≤ (g b i).amplitude / (2 * A ^ J)} else ∅
  have hbad : ∀ b i, MeasurableSet (bad b i) := by
    intro b i
    by_cases hG : 0 < (g b i).amplitude
    · dsimp only [bad]
      rw [if_pos hG]
      have hext := (coreSheetSignal_first_extensions (Q b i) (hQ b i) (c b i) hr
        (hsign b i) (hpos b i) (P b i) (hP b i) 1 one_ne_zero).2 (basis (g b i).coordinate)
      have hex0 : HasRealExtension 578 (signalPartial
          (fun x => coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i) x / 1)
          (g b i).coordinate) := hext
      have hex1 : HasRealExtension 578 (signalPartial
          (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i)) (g b i).coordinate) := by
        simpa only [div_one] using hex0
      have hex : AlgebraicExtension 578 (signalPartial
          (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i)) (g b i).coordinate) := hex1
      exact (measurable_algebraic_sublevel hex _).preimage
        (measurable_quarterNativePoint p b.1 (hp.chart b.1).1 _ (c b i) r)
    · dsimp only [bad]
      rw [if_neg hG]
      exact MeasurableSet.empty
  have hbill : ∀ b i, q.packetLaw b.2 b.1 (bad b i) ≤
      (quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal A⁻¹) *
        originalReference p (d.ω k) (d.ν k) b.1 := by
    intro b i
    by_cases hG : 0 < (g b i).amplitude
    · dsimp only [bad]
      rw [if_pos hG]
      have hcut := q.core_graph_gradient_critical_mass_le hd hp ha hloss b (hrL b)
        (q.packetLaw b.2 b.1) le_rfl (c b i) hr (hsign b i) (Q b i) (hQ b i)
        (hpos b i) (P b i) (hP b i) 1 one_ne_zero
      have heq : (fun x => coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i) x / 1) =
          coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i) := by funext x; exact div_one _
      rw [heq] at hcut
      exact (hcut (g b i) hG hD hjet hA).trans_eq (by ring)
    · dsimp only [bad]
      rw [if_neg hG, measure_empty]
      exact bot_le
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨ρ, hρ, hmass, hgood⟩ := q.exists_remove_marked_original_bad hp ha
    (by linarith only [hd.1 k]) (fun w => ((hdata k).2.2.2.1 w).1)
    (hdata k).2.1 (hdata k).2.2.1 bad hbad _ hbill
  refine ⟨ρ, hρ, hmass, ?_⟩
  filter_upwards [hgood] with z hz
  intro b i hpair
  dsimp only
  intro hx hG
  have hnot := hz b i hpair
  dsimp only [bad] at hnot
  rw [if_pos hG] at hnot
  exact lt_of_not_ge (fun hle => hnot ⟨hx, hle⟩)

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
