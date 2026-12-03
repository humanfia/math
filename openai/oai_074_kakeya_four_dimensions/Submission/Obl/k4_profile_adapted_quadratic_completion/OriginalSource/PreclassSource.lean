import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.PreclassCatalog

/-! The same preclass law has the critical cut and both full-reference floors. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric
open scoped ENNReal

noncomputable section

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

/-- A non-strict cutoff includes the zero-amplitude case automatically. -/
def preclassPartialGood {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (A : ℝ) (J : ℕ)
    (z : Fin a.n × Incidence) : Prop :=
  ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
    ∀ i : RefinedMark r t, z ∈ originalPairEvent b →
    let x := quarterNativePoint p b.1 (hp.chart b.1).1
      (zero_lt_one.trans_le hp.one_le_slack) (refinedCoreCenter r t i) (r * t) z.2
    let g := preclassGradient p a (d.N k) (d.B k) b.1 b.2
      (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree b.2) hr ht i
    x ∈ closedBall (0 : Base) 1 →
      g.amplitude / (2 * A ^ J) ≤
        |signalPartial (coreSheetSignal (preclassCoreTest p (d.N k) (d.B k) b.1 r t i)
          (unitNativeTest p b.1 1 (a.rulingResidual b.2)) (refinedCoreCenter r t i) (r * t)
          (preclassCoreSign p (d.N k) (d.B k) b.1 r t i)) g.coordinate x|

/-- All losses are paid against the same original reference budget. -/
def preclassLoss (N loss τ κ α : ℝ) (m : ℕ) (r t A : ℝ) (θ θ₂ : ENNReal) : ENNReal :=
  ((Fintype.card (RefinedMark r t) : ENNReal) *
      (quarterPacketBaseFactor N loss τ κ (r * t) * ENNReal.ofReal A⁻¹) +
    (Fintype.card (CoreSignMark r) : ENNReal) * θ +
    (Fintype.card (RefinedMark r t) : ENNReal) * θ₂) *
      (ENNReal.ofReal (N ^ α) * ENNReal.ofReal (m : ℝ))

include hd hp ha in
/-- Construct the derivative-cut law first, restore parent floors on it, and only
then restore refined floors. The two mesh norming steps can use the returned
parent measure, while all later operations use the final measure. -/
theorem PreparedDensitySource.exists_preclass_floors (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (hrL : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.r (p.lev b.1) ≤ d.L)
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
      (∀ᵐ z ∂final, preclassPartialGood hp ha hr ht A J z) := by
  obtain ⟨cut, hcut, hcutMass, hcritical⟩ :=
    q.exists_actual_preclass_critical_cut hd hp ha hloss hrL hr ht hD hjet hA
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
    intro b i hpair
    dsimp only
    intro hx
    let g := preclassGradient p a (d.N k) (d.B k) b.1 b.2
      (hp.chart b.1).2.2.2.2.1 (ha.rulingResidual_degree b.2) hr ht i
    by_cases hG : 0 < g.amplitude
    · exact (hz b i hpair hx hG).le
    · have hzero : g.amplitude = 0 := le_antisymm (le_of_not_gt hG) g.amplitude_nonneg
      change g.amplitude / (2 * A ^ J) ≤ _
      rw [hzero, zero_div]
      exact abs_nonneg _

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
