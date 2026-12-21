import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenCoreFloor
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.MarkedReferenceFloors
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.QuarterCoreMass

/-!
# Refined hidden-floor cores on the actual prepared source

The finite catalog of (safe native core, sheet sign) marks of each original pair is cut to
FULL original reference floors `θ * originalReference` (`exists_complete_marked_original_floors`).
On every surviving mark the inherited quarter-core packet cap turns the floor into a base volume
`θ / F`, so the dense-jet step of `ae_refined_core_hidden_floor` applies with `F A⁻¹ < θ`.

Order of choices: the core mesh `r` and `θ` come first. Then `A` with
`quarterPacketBaseFactor * A⁻¹ < θ`, and then the refined mesh `t` with
`A ^ J (2 N^α)(2 t) ≤ 1 / (4 N^α)`. Refined marks (`gridLabel t`) need no floor of their own
here. If a later consumer needs FULL floors on refined marks, take a second, much smaller floor
`θ₂ ≪ θ ^ (3 J)`, so that `#refined marks * θ₂` stays small.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization
open scoped ENNReal BigOperators

noncomputable section

/-- The finite (core label, sheet sign) catalog at core mesh `r`. -/
abbrev CoreSignMark (r : ℝ) := {j : Fin 3 → ℤ // j ∈ gridBox r 2} × Bool

/-- The sheet sign of a Boolean mark. -/
def boolSign (s : Bool) : ℝ := if s then 1 else -1

/-- The (core label, sheet sign) mark sets of the original pairs. -/
def coreSignMarks {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {Nk L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ) (r : ℝ)
    (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α)) (i : CoreSignMark r) :
    Set Incidence :=
  {z | gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z) = i.1.val ∧
    nativeRootSign (p.test b.1) (B (p.world b.1)) (point z.1 z.2) = boolSign i.2}

theorem measurableSet_coreSignMarks {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L α : ℝ} (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (B : Fin W → ℝ) (r : ℝ) (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α))
    (i : CoreSignMark r) : MeasurableSet (coreSignMarks hframe hκ B r b i) :=
  (((measurable_gridLabel r).comp (measurable_unitBasePoint p b.1 (hframe b.1) hκ))
      (measurableSet_singleton _)).inter
    (((measurable_nativeRootSign _ _).comp measurable_incidencePoint)
      (measurableSet_singleton _))

/-- Every incidence carries exactly the mark of its own core label and sheet sign. -/
theorem mem_coreSignMarks_self {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {Nk L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (B : Fin W → ℝ)
    {r : ℝ} (hr : 0 < r) (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α))
    (z : Incidence) (hz : ‖unitBasePoint p b.1 (hframe b.1) hκ z‖ ≤ 2) :
    ∃ i : CoreSignMark r, z ∈ coreSignMarks hframe hκ B r b i := by
  refine ⟨⟨⟨gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z),
    gridLabel_mem_gridBox hr hz⟩,
    decide (nativeRootSign (p.test b.1) (B (p.world b.1)) (point z.1 z.2) = 1)⟩, rfl, ?_⟩
  rcases nativeRootSign_mem (p.test b.1) (B (p.world b.1)) (point z.1 z.2) with h | h
  · simp [boolSign, h]
  · simp [boolSign, h]

/-- A marked original pair event is the fragment slice of its counted mark set. -/
theorem originalMarkedPairEvent_eq_prod {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L α : ℝ} {ι : Type*}
    (marks : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α) → ι → Set Incidence)
    (z : MarkedOriginalPair a Nk L α ι) :
    originalMarkedPairEvent marks z = {z.1.2.val} ×ˢ (p.counted z.1.1 ∩ marks z.1 z.2) := by
  ext x
  simp only [originalMarkedPairEvent, originalPairEvent,
    Submission.Obl.k4_general_compared_layers_velocity_lists.sliceEvent,
    mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod]
  tauto

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- **Refined hidden-floor cores, after the marked floor cut.** Let `ρ ≤ q.law` have FULL original
floors `θ` on the (core, sign) catalog; the cut itself is `exists_refined_hidden_core_floors`.
Then on every low-curvature pair, almost every retained event has a safe refined core, the one
at its grid label at mesh `t`. There the class hidden signal has size `B / (4 N^α)` and the sign
it has at the event's own core point. -/
theorem PreparedDensitySource.refined_hidden_core_floors_of_marked (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (hα : 0 ≤ α) {r : ℝ} (hr : 0 < r) (θ : ENNReal) {A : ℝ} (hA : 2 ≤ A)
    (hAθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal A⁻¹ < θ)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (ht : A ^ J * (2 * d.N k ^ α) * (2 * t) ≤ 1 / (4 * d.N k ^ α))
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law)
    (hfloor : ∀ z : MarkedOriginalPair a (d.N k) d.L α (CoreSignMark r),
      ρ (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
        (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z) = 0 ∨
      θ * originalReference p (d.ω k) (d.ν k) z.1.1 ≤
        ρ (originalMarkedPairEvent (coreSignMarks (fun b => (hp.chart b).1)
          (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r) z)) :
      ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
        p.r (p.lev b.1) ≤ d.L →
        0 < d.B k (p.world b.1) →
        |curvature (p.test b.1) 3| ≤
          d.B k (p.world b.1) ^ 2 / (8 * p.κ ^ 3 * delta (d.N k) (p.r (p.lev b.1))) →
        4 * (d.N k ^ α) ^ 2 * p.κ ^ 2 * delta (d.N k) (p.r (p.lev b.1)) ≤
          delta (d.N k) (p.r a.level) →
        (∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
            (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r) →
        ∀ᵐ z ∂(sourceSlice ρ b.2).restrict (p.counted b.1),
          DiscPosOn (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                  (zero_lt_one.trans_le hp.one_le_slack) z)) +
                (4 * r) • gridCenter t (gridLabel t
                  (quarterNativePoint p b.1 (hp.chart b.1).1
                    (zero_lt_one.trans_le hp.one_le_slack)
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
              (2 * (r * t)) ∧
            ∀ x ∈ closedBall (0 : Base) 1,
              d.B k (p.world b.1) / (4 * d.N k ^ α) ≤
                  |quarterNativeSignal p b.1 (d.B k (p.world b.1))
                    (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
                    (pderiv (3 : Fin 4) (a.rulingResidual b.2))
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                        (zero_lt_one.trans_le hp.one_le_slack) z)) +
                      (4 * r) • gridCenter t (gridLabel t
                        (quarterNativePoint p b.1 (hp.chart b.1).1
                          (zero_lt_one.trans_le hp.one_le_slack)
                          (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                            (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
                    (r * t) x| ∧
              decide (0 ≤ quarterNativeSignal p b.1 (d.B k (p.world b.1))
                  (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
                  (pderiv (3 : Fin 4) (a.rulingResidual b.2))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z)) +
                    (4 * r) • gridCenter t (gridLabel t
                      (quarterNativePoint p b.1 (hp.chart b.1).1
                        (zero_lt_one.trans_le hp.one_le_slack)
                        (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                          (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
                  (r * t) x) =
                decide (0 ≤ quarterNativeSignal p b.1 (d.B k (p.world b.1))
                  (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
                  (pderiv (3 : Fin 4) (a.rulingResidual b.2))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r
                  (quarterNativePoint p b.1 (hp.chart b.1).1
                    (zero_lt_one.trans_le hp.one_le_slack)
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r z)) := by
  classical
  obtain ⟨M, Dm, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hNk0 : 0 ≤ d.N k := by linarith [hd.1 k]
  have hNk1 : 1 ≤ d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0 := fun b => (hp.chart b).1
  let marks := coreSignMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r
  have hmarks : ∀ b i, MeasurableSet (marks b i) :=
    fun b i => measurableSet_coreSignMarks hframe hκ (d.B k) r b i
  intro b hrL hB hsmall hgap hmenu
  have hmem := b.2.property
  simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hw : p.world (a.original b.2) = p.world b.1 := hmem.2.1
  set ν := sourceSlice ρ b.2 with hν
  -- the fragment support survives the floor cut
  have hρsupp : ∀ᵐ x ∂ρ, x.2 ∈ a.counted x.1 :=
    (Measure.absolutelyContinuous_of_le hρ).ae_le (q.supported.mono fun x hx => hx.1)
  have hνsupp : ∀ᵐ z ∂ν, z ∈ a.counted b.2 :=
    sourceSlice_ae ρ b.2 (ha.counted_measurable _) (hρsupp.mono fun x hx htag => htag ▸ hx)
  -- each mark separately
  have hmark : ∀ i : CoreSignMark r, ∀ᵐ z ∂ν, z ∈ p.counted b.1 ∩ marks b i →
      DiscPosOn (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
          (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z)) +
            (4 * r) • gridCenter t (gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)))
          (2 * (r * t)) ∧
        ∀ x ∈ closedBall (0 : Base) 1,
          d.B k (p.world b.1) / (4 * d.N k ^ α) ≤
            |quarterNativeSignal p b.1 (d.B k (p.world b.1))
              (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
              (pderiv (3 : Fin 4) (a.rulingResidual b.2))
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z)) +
                (4 * r) • gridCenter t (gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)))
              (r * t) x| ∧
          decide (0 ≤ quarterNativeSignal p b.1 (d.B k (p.world b.1))
              (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
              (pderiv (3 : Fin 4) (a.rulingResidual b.2))
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z)) +
                (4 * r) • gridCenter t (gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)))
              (r * t) x) =
            decide (0 ≤ quarterNativeSignal p b.1 (d.B k (p.world b.1))
              (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
              (pderiv (3 : Fin 4) (a.rulingResidual b.2))
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r
              (quarterNativePoint p b.1 (hframe b.1) hκ
                (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)) := by
    intro i
    set Si := p.counted b.1 ∩ marks b i with hSi
    have hSim : MeasurableSet Si := (hp.counted_measurable _).inter (hmarks b i)
    have hνSi : ν Si = ρ (originalMarkedPairEvent marks (b, i)) := by
      rw [hν, sourceSlice_apply _ _ hSim, originalMarkedPairEvent_eq_prod]
    by_cases hzero : ν Si = 0
    · have hnull : ∀ᵐ z ∂ν, z ∉ Si := by
        rw [ae_iff]
        convert hzero using 2
        ext z
        simp
      exact hnull.mono fun z hz hzS => absurd hzS hz
    have hθfloor : θ * originalReference p (d.ω k) (d.ν k) b.1 ≤ ν Si := by
      rcases hfloor (b, i) with h0 | hθ
      · exact absurd (hνSi.trans h0) hzero
      · rw [hνSi]; exact hθ
    obtain ⟨z₀, hz₀⟩ := nonempty_of_measure_ne_zero hzero
    -- the core of this mark is safe
    have hj : i.1.val ∈ nativeSafeCoreMenu
        (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r := by
      have h := hmenu z₀ hz₀.1
      rw [show gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
          (zero_lt_one.trans_le hp.one_le_slack) z₀) = i.1.val from hz₀.2.1] at h
      exact h
    have hpos : DiscPosOn (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
        (gridCenter r i.1.val) (2 * r) := (Finset.mem_filter.mp hj).2
    have hσ : boolSign i.2 ^ 2 = 1 := by cases i.2 <;> simp [boolSign]
    set μ := ν.restrict Si with hμ
    have hμle : μ ≤ q.packetLaw b.2 b.1 := by
      refine (Measure.restrict_mono inter_subset_left le_rfl).trans ?_
      exact Measure.restrict_mono_measure (sourceSlice_mono hρ b.2) _
    have hμuniv : μ univ = ν Si := by rw [hμ, Measure.restrict_apply_univ]
    have hb : q.packetLaw b.2 b.1 univ ≠ 0 := by
      intro h0
      have := (hμle univ).trans_eq h0
      rw [hμuniv] at this
      exact hzero (le_antisymm this bot_le)
    have hsupp : ∀ᵐ z ∂μ, z ∈ a.counted b.2 ∧ z ∈ p.counted b.1 ∧
        nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2) = boolSign i.2 ∧
        quarterNativePoint p b.1 (hp.chart b.1).1 hκ (gridCenter r i.1.val) r z ∈
          closedBall (0 : Base) 1 := by
      filter_upwards [ae_restrict_of_ae hνsupp, ae_restrict_mem hSim] with z hzv hzS
      refine ⟨hzv, hzS.1, hzS.2.2, ?_⟩
      have hlab : gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1 hκ z) = i.1.val := hzS.2.1
      have hnear := norm_sub_gridCenter_le hr (unitBasePoint p b.1 (hp.chart b.1).1 hκ z)
      rw [hlab] at hnear
      have hq := nativeCoreCoordinates_norm (gridCenter r i.1.val) _ hr hnear
      rw [mem_closedBall, dist_zero_right]
      exact hq.trans (by norm_num)
    have hvol : ∀ V : Set Base, MeasurableSet V →
        (∀ᵐ z ∂μ, quarterNativePoint p b.1 (hp.chart b.1).1 hκ (gridCenter r i.1.val) r z ∈ V) →
        θ ≤ quarterPacketBaseFactor (d.N k) loss τ p.κ r * volume V := by
      intro V hV hVsupp
      exact q.quarter_packet_volume_floor hd hp ha hloss b hrL hb μ hμle (gridCenter r i.1.val)
        hr θ (hθfloor.trans hμuniv.symm.le) V hV hVsupp
    have hmain := ae_refined_core_hidden_floor hp ha hNk1 hα b.2 b.1 hw hB hsmall hgap
      (gridCenter r i.1.val) hr hσ hpos μ hsupp _ θ hvol hA hAθ hjet hD ht0 ht1 ht
    have hmain' := (ae_restrict_iff' hSim).mp hmain
    filter_upwards [hmain'] with z hz hzS
    have hlab : gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z) = i.1.val := hzS.2.1
    have hsg : nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2) =
        boolSign i.2 := hzS.2.2
    obtain ⟨hd1, hd2⟩ := hz hzS
    rw [hlab, hsg]
    exact ⟨hd1, hd2⟩
  -- combine the finitely many marks
  have hall := ae_all_iff.mpr hmark
  rw [ae_restrict_iff' (hp.counted_measurable _)]
  filter_upwards [hall] with z hz hzb
  have hunit := original_counted_unit_base_mem hp b.1 z hzb
  have hnorm : ‖unitBasePoint p b.1 (hframe b.1) hκ z‖ ≤ 2 :=
    norm_toLp_unit_le_two _ hunit
  obtain ⟨i, hi⟩ := mem_coreSignMarks_self (a := a) (Nk := d.N k) (L := d.L) (α := α)
    hframe hκ (d.B k) hr b z hnorm
  exact hz i ⟨hzb, hi⟩

include hd hp ha in
/-- **Refined hidden-floor cores on the actual prepared source.** The (core, sign) catalog is cut
to FULL original reference floors `θ`, at a loss of `#catalog * θ * N^α * m`. On every surviving
low-curvature pair, almost every retained event has a safe refined core, the one at its grid
label at mesh `t`. There the class hidden signal has size `B / (4 N^α)` and the sign it has at the
event's own core point. -/
theorem PreparedDensitySource.exists_refined_hidden_core_floors (hloss : 0 < loss)
    (q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U)
    (hα : 0 ≤ α) {r : ℝ} (hr : 0 < r) (θ : ENNReal) {A : ℝ} (hA : 2 ≤ A)
    (hAθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal A⁻¹ < θ)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (ht : A ^ J * (2 * d.N k ^ α) * (2 * t) ≤ 1 / (4 * d.N k ^ α)) :
    ∃ ρ : Measure (Fin a.n × Incidence), ρ ≤ q.law ∧
      q.law univ ≤ ρ univ + (Fintype.card (CoreSignMark r) : ENNReal) * θ *
        (ENNReal.ofReal (d.N k ^ α) * ENNReal.ofReal (m : ℝ)) ∧
      ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
        p.r (p.lev b.1) ≤ d.L →
        0 < d.B k (p.world b.1) →
        |curvature (p.test b.1) 3| ≤
          d.B k (p.world b.1) ^ 2 / (8 * p.κ ^ 3 * delta (d.N k) (p.r (p.lev b.1))) →
        4 * (d.N k ^ α) ^ 2 * p.κ ^ 2 * delta (d.N k) (p.r (p.lev b.1)) ≤
          delta (d.N k) (p.r a.level) →
        (∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
            (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r) →
        ∀ᵐ z ∂(sourceSlice ρ b.2).restrict (p.counted b.1),
          DiscPosOn (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1))
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                  (zero_lt_one.trans_le hp.one_le_slack) z)) +
                (4 * r) • gridCenter t (gridLabel t
                  (quarterNativePoint p b.1 (hp.chart b.1).1
                    (zero_lt_one.trans_le hp.one_le_slack)
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
              (2 * (r * t)) ∧
            ∀ x ∈ closedBall (0 : Base) 1,
              d.B k (p.world b.1) / (4 * d.N k ^ α) ≤
                  |quarterNativeSignal p b.1 (d.B k (p.world b.1))
                    (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
                    (pderiv (3 : Fin 4) (a.rulingResidual b.2))
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                        (zero_lt_one.trans_le hp.one_le_slack) z)) +
                      (4 * r) • gridCenter t (gridLabel t
                        (quarterNativePoint p b.1 (hp.chart b.1).1
                          (zero_lt_one.trans_le hp.one_le_slack)
                          (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                            (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
                    (r * t) x| ∧
              decide (0 ≤ quarterNativeSignal p b.1 (d.B k (p.world b.1))
                  (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
                  (pderiv (3 : Fin 4) (a.rulingResidual b.2))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z)) +
                    (4 * r) • gridCenter t (gridLabel t
                      (quarterNativePoint p b.1 (hp.chart b.1).1
                        (zero_lt_one.trans_le hp.one_le_slack)
                        (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                          (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
                  (r * t) x) =
                decide (0 ≤ quarterNativeSignal p b.1 (d.B k (p.world b.1))
                  (nativeRootSign (p.test b.1) (d.B k (p.world b.1)) (point z.1 z.2))
                  (pderiv (3 : Fin 4) (a.rulingResidual b.2))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r
                  (quarterNativePoint p b.1 (hp.chart b.1).1
                    (zero_lt_one.trans_le hp.one_le_slack)
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r z)) := by
  classical
  obtain ⟨M, Dm, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hNk0 : 0 ≤ d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0 := fun b => (hp.chart b).1
  have hmarks : ∀ b i, MeasurableSet
      (coreSignMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r b i) :=
    fun b i => measurableSet_coreSignMarks hframe hκ (d.B k) r b i
  obtain ⟨ρ, hρ, hmass, hfloor⟩ := exists_complete_marked_original_floors hp ha
    (coreSignMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r) hmarks
    hNk0 (fun w => ((hdata k).2.2.2.1 w).1) (hdata k).2.1 (hdata k).2.2.1 q.law θ
  exact ⟨ρ, hρ, hmass, q.refined_hidden_core_floors_of_marked hd hp ha hloss hα hr θ hA hAθ
    hjet hD ht0 ht1 ht ρ hρ hfloor⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
