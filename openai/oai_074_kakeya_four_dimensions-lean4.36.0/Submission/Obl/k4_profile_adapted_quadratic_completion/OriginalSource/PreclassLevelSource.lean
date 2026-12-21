import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassSource

/-! Derivative preparation at the one selected middle level. No bound on
rounded depths at unrelated original levels is required. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_physical_parent_potential_candidates.Analytic
open Submission.Obl.k4_physical_parent_potential_candidates.FubiniJets
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000

section Actual

variable {d : ProblemData} {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)}
    {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {S τ : ℝ} {R U : Finset ℝ}

include hp ha in
set_option maxHeartbeats 8000000 in
theorem PreparedDensitySource.exists_core_graph_critical_cut_at_level {η loss : ℝ}
    (hd : d.Valid S η) (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (j : ℕ) (hrjL : p.r j ≤ d.L) {ι : Type*} [Fintype ι]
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
      ∀ᵐ z ∂ρ, ∀ b i, p.lev b.1 = j → z ∈ originalPairEvent b →
        let x := quarterNativePoint p b.1 (hp.chart b.1).1
          (zero_lt_one.trans_le hp.one_le_slack) (c b i) r z.2
        x ∈ closedBall (0 : Base) 1 → 0 < (g b i).amplitude →
          (g b i).amplitude / (2 * A ^ J) <
            |signalPartial (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i))
              (g b i).coordinate x| := by
  classical
  let base := fun b i => quarterNativePoint p b.1 (hp.chart b.1).1
    (zero_lt_one.trans_le hp.one_le_slack) (c b i) r
  let bad := fun b i => if p.lev b.1 = j ∧ 0 < (g b i).amplitude then
    {z : Incidence | base b i z ∈ closedBall (0 : Base) 1 ∧
      |signalPartial (coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i))
        (g b i).coordinate (base b i z)| ≤ (g b i).amplitude / (2 * A ^ J)} else ∅
  have hbad : ∀ b i, MeasurableSet (bad b i) := by
    intro b i
    by_cases hG : p.lev b.1 = j ∧ 0 < (g b i).amplitude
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
    by_cases hG : p.lev b.1 = j ∧ 0 < (g b i).amplitude
    · dsimp only [bad]
      rw [if_pos hG]
      have hcut := q.core_graph_gradient_critical_mass_le hd hp ha hloss b (by simpa only [hG.1] using hrjL)
        (q.packetLaw b.2 b.1) le_rfl (c b i) hr (hsign b i) (Q b i) (hQ b i)
        (hpos b i) (P b i) (hP b i) 1 one_ne_zero
      have heq : (fun x => coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i) x / 1) =
          coreSheetSignal (Q b i) (P b i) (c b i) r (sign b i) := by funext x; exact div_one _
      rw [heq] at hcut
      exact (hcut (g b i) hG.2 hD hjet hA).trans_eq (by ring)
    · dsimp only [bad]
      rw [if_neg hG, measure_empty]
      exact bot_le
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  obtain ⟨ρ, hρ, hmass, hgood⟩ := q.exists_remove_marked_original_bad hp ha
    (by linarith only [hd.1 k]) (fun w => ((hdata k).2.2.2.1 w).1)
    (hdata k).2.1 (hdata k).2.2.1 bad hbad _ hbill
  refine ⟨ρ, hρ, hmass, ?_⟩
  filter_upwards [hgood] with z hz
  intro b i hlev hpair
  dsimp only
  intro hx hG
  have hnot := hz b i hpair
  dsimp only [bad] at hnot
  rw [if_pos ⟨hlev,hG⟩] at hnot
  exact lt_of_not_ge (fun hle => hnot ⟨hx, hle⟩)

variable {η loss : ℝ} (hd : d.Valid S η)

include hd hp ha in
theorem PreparedDensitySource.exists_actual_preclass_critical_cut_at_level (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (j : ℕ) (hrjL : p.r j ≤ d.L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J) {A : ℝ} (hA : 2 ≤ A) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ q.law ∧
      q.law univ ≤ ρ univ + (Fintype.card (RefinedMark r t) : ENNReal) *
        (quarterPacketBaseFactor (d.N k) loss τ p.κ (r * t) * ENNReal.ofReal A⁻¹) *
          (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ᵐ z ∂ρ, ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
        ∀ i : RefinedMark r t, p.lev b.1 = j → z ∈ originalPairEvent b →
        let x := quarterNativePoint p b.1 (hp.chart b.1).1
          (zero_lt_one.trans_le hp.one_le_slack) (refinedCoreCenter r t i) (r * t) z.2
        let g := preclassGradient p a (d.N k) (d.B k) b.1 b.2
          (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree b.2) hr ht i
        x ∈ closedBall (0 : Base) 1 → 0 < g.amplitude →
          g.amplitude / (2 * A ^ J) <
            |signalPartial (coreSheetSignal (preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
              (unitNativeTest p b.1 1 (a.rulingResidual b.2)) (refinedCoreCenter r t i) (r * t)
              (preclassCoreSign p (d.N k) (d.B k) b.1 r t i)) g.coordinate x| := by
  exact q.exists_core_graph_critical_cut_at_level hp ha hd hloss j hrjL
    (fun _ i => refinedCoreCenter r t i)
    (fun b i => preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
    (fun b _ => unitNativeTest p b.1 1 (a.rulingResidual b.2))
    (fun b i => preclassCoreSign p (d.N k) (d.B k) b.1 r t i) (mul_pos hr ht)
    (fun b _ => safeCoreTest_degree _ (originalGraphTest_degree p _ _ b.1
      (hp.chart b.1).2.2.2.2.1) _ _)
    (fun b _ => (unitNativeTest_degree _ _ _ _).trans (ha.rulingResidual_degree b.2))
    (fun b i => originalGraphSign_sq p _ _ b.1 i.1.2)
    (fun _ _ => safeCoreTest_discPosOn _ _ _)
    (fun b i => preclassGradient p a _ _ b.1 b.2 (hp.chart b.1).2.2.2.2.1
      (ha.rulingResidual_degree b.2) hr ht i) hD hjet hA

def preclassPartialGoodAt {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (A : ℝ) (J j : ℕ)
    (z : Fin a.n × Incidence) : Prop :=
  ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
    ∀ i : RefinedMark r t, p.lev b.1 = j → z ∈ originalPairEvent b →
    let x := quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) (refinedCoreCenter r t i) (r * t) z.2
    let g := preclassGradient p a (d.N k) (d.B k) b.1 b.2
      (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree b.2) hr ht i
    x ∈ closedBall (0 : Base) 1 →
      g.amplitude / (2 * A ^ J) ≤
        |signalPartial (coreSheetSignal (preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
          (unitNativeTest p b.1 1 (a.rulingResidual b.2)) (refinedCoreCenter r t i) (r * t)
          (preclassCoreSign p (d.N k) (d.B k) b.1 r t i)) g.coordinate x|


include hd hp ha in
theorem PreparedDensitySource.exists_preclass_floors_at_level (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (j : ℕ) (hrjL : p.r j ≤ d.L)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {D J : ℕ} (hD : 578 ≤ D) (hjet : JetBound D J) {A : ℝ} (hA : 2 ≤ A)
    (θ θ₂ : ENNReal) :
    ∃ parent final : Measure (Fin a.n × Incidence), parent ≤ q.law ∧ final ≤ parent ∧
      q.law univ ≤ final univ + preclassLoss (d.N k) loss τ p.κ α m r t A θ θ₂ ∧
      (∀ z : MarkedOriginalPair a (d.N k) d.L α (CoreSignMark r),
        parent (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z) = 0 ∨
        θ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
          parent (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
            (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z)) ∧
      (∀ z : MarkedOriginalPair a (d.N k) d.L α (RefinedMark r t),
        final (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) z) = 0 ∨
        θ₂ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
          final (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
            (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) z)) ∧
      (∀ᵐ z ∂final, preclassPartialGoodAt hp ha hr ht A J j z) := by
  obtain ⟨cut, hcut, hcutMass, hcritical⟩ :=
    q.exists_actual_preclass_critical_cut_at_level hp ha hd hloss j hrjL hr ht hD hjet hA
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hN0 : 0 ≤ d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0 := fun b => (hp.chart b).1
  obtain ⟨parent, hparent, hparentMass, hparentFloor⟩ := exists_complete_marked_original_floors hp ha
    (coreSignMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r)
    (fun b i => measurableSet_coreSignMarks hframe hκ (d.B k) r b i)
    hN0 (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 cut θ
  obtain ⟨final, hfinal, hfinalMass, hfinalFloor⟩ := exists_complete_marked_original_floors hp ha
    (refinedMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r t)
    (fun b i => measurableSet_refinedMarks hframe hκ (d.B k) r t b i)
    hN0 (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 parent θ₂
  refine ⟨parent,final,hparent.trans hcut,hfinal,?_,hparentFloor,hfinalFloor,?_⟩
  · calc q.law univ ≤ cut univ + _ := hcutMass
         _ ≤ (parent univ + _) + _ := add_le_add hparentMass le_rfl
         _ ≤ ((final univ + _) + _) + _ := add_le_add (add_le_add hfinalMass le_rfl) le_rfl
         _ = _ := by unfold preclassLoss; ring
  · have hc := ae_mono (hfinal.trans hparent) hcritical
    filter_upwards [hc] with z hz
    intro b i hlev hpair
    dsimp only
    intro hx
    let g := preclassGradient p a (d.N k) (d.B k) b.1 b.2
      (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree b.2) hr ht i
    by_cases hG : 0 < g.amplitude
    · exact (hz b i hlev hpair hx hG).le
    · have hzero : g.amplitude = 0 := le_antisymm (le_of_not_gt hG) g.amplitude_nonneg
      change g.amplitude / (2 * A ^ J) ≤ _
      rw [hzero, zero_div]
      exact abs_nonneg _

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
