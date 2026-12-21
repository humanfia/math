import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenCoreMarks
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GraphHiddenFloor
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.CenterHiddenBounds

/-!
# Refined hidden-floor cores on high-curvature centers

This is the high-curvature counterpart of `HiddenCoreMarks`. The graph test is the normalized
affine center `nativeCenterTest`. It is safe on every core and has one sheet, so the finite
catalog is the core label alone. At actual pair events, the class hidden derivative at the true
center keeps the atlas floor and ceiling (`actual_class_hidden_center_bounds`). The dense-jet
step is the generic `refined_graph_hidden_floor`.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization
open scoped ENNReal BigOperators

noncomputable section

/-- The finite core-label catalog at core mesh `r`. -/
abbrev CoreMark (r : ℝ) := {j : Fin 3 → ℤ // j ∈ gridBox r 2}

/-- The core-label mark sets of the original pairs. -/
def coreMarks {W : ℕ} {p : OriginalPath W} {a : AtlasData p} {Nk L α : ℝ}
    (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ) (r : ℝ)
    (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α)) (i : CoreMark r) :
    Set Incidence :=
  {z | gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z) = i.val}

theorem measurableSet_coreMarks {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L α : ℝ} (hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0) (hκ : 0 < p.κ)
    (r : ℝ) (b : OriginalPair (a := a) (Nk := Nk) (L := L) (α := α))
    (i : CoreMark r) : MeasurableSet (coreMarks hframe hκ r b i) :=
  ((measurable_gridLabel r).comp (measurable_unitBasePoint p b.1 (hframe b.1) hκ))
    (measurableSet_singleton _)

section Assembly

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- **Same-sign hidden floor on the refined center core of every source event.** Same as
`ae_refined_core_hidden_floor`, for a high-curvature deep packet, on its affine center sheet. -/
theorem ae_refined_center_hidden_floor (hNk : 1 ≤ Nk) (hα : 0 ≤ α)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) {Ac : ℝ} (hAc : 0 < Ac)
    (hcurv : B (p.world b) ^ 2 / (Ac * delta Nk (p.r (p.lev b))) ≤ |curvature (p.test b) 3|)
    (hgap : 2 * (Nk ^ α) ^ 2 * (p.κ * Ac * delta Nk (p.r (p.lev b))) ≤
      delta Nk (p.r a.level))
    (c : Base) {r : ℝ} (hr : 0 < r) (μ : Measure Incidence)
    (hsupp : ∀ᵐ z ∂μ, z ∈ a.counted v ∧ z ∈ p.counted b ∧
      quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
        closedBall (0 : Base) 1)
    (F θ : ENNReal)
    (hvol : ∀ V : Set Base, MeasurableSet V →
      (∀ᵐ z ∂μ, quarterNativePoint p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) c r z ∈ V) → θ ≤ F * volume V)
    {A : ℝ} (hA : 2 ≤ A) (hAθ : F * ENNReal.ofReal A⁻¹ < θ)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (ht : A ^ J * (2 * Nk ^ α) * (2 * t) ≤ 1 / (4 * Nk ^ α)) :
    ∀ᵐ z ∂μ,
      let x₀ := quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z
      let y := gridCenter t (gridLabel t x₀)
      DiscPosOn (nativeCenterTest p b) (c + (4 * r) • y) (2 * (r * t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        B (p.world b) / (4 * Nk ^ α) ≤
            |coreSheetSignal (nativeCenterTest p b)
              (unitNativeTest p b 1 (pderiv (3 : Fin 4) (a.rulingResidual v)))
              (c + (4 * r) • y) (r * t) 1 x| ∧
          decide (0 ≤ coreSheetSignal (nativeCenterTest p b)
              (unitNativeTest p b 1 (pderiv (3 : Fin 4) (a.rulingResidual v)))
              (c + (4 * r) • y) (r * t) 1 x) =
            decide (0 ≤ coreSheetSignal (nativeCenterTest p b)
              (unitNativeTest p b 1 (pderiv (3 : Fin 4) (a.rulingResidual v))) c r 1 x₀) := by
  set Bw := B (p.world b) with hBw
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hNα : 1 ≤ Nk ^ α := Real.one_le_rpow hNk hα
  have hNα0 : 0 < Nk ^ α := zero_lt_one.trans_le hNα
  have hQ : (p.test b).totalDegree ≤ 2 := (hp.chart b).2.2.2.2.1
  have hδ : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hc : curvature (p.test b) 3 ≠ 0 := abs_pos.mp
    ((div_pos (sq_pos_of_pos hB) (mul_pos hAc hδ)).trans_le hcurv)
  have hRv : (p.test (a.original v)).totalDegree ≤ 2 := (ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.1
  set Q := nativeCenterTest p b with hQdef
  have hQ2 : Q.totalDegree ≤ 2 := (nativeCenterTest_degree p b hQ).trans (by norm_num)
  set Z := quarterNativePoint p b (hp.chart b).1 hκ c r with hZ
  set P := pderiv (3 : Fin 4) (a.rulingResidual v) with hP
  have hPdeg : P.totalDegree ≤ 2 := by
    rw [hP, pderiv_rulingResidual]
    exact (Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred _ 3).trans (by omega)
  have hS : (unitNativeTest p b 1 P).totalDegree ≤ 2 := (unitNativeTest_degree _ _ _ _).trans hPdeg
  set g : Base → ℝ := fun x => coreSheetSignal Q (unitNativeTest p b 1 P) c r 1 x / Bw with hg
  have hpos : DiscPosOn Q c (2 * r) := nativeCenterTest_discPosOn p b hQ hc c (2 * r)
  have hext0 := (coreSheetSignal_first_extensions Q hQ2 c hr (show (1 : ℝ) ^ 2 = 1 by norm_num) hpos
    (unitNativeTest p b 1 P) hS Bw hB.ne').1
  have hext : AlgebraicExtension D g :=
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension.mono_degree
      hD hext0
  have hsrc : ∀ᵐ z ∂μ, Z z ∈ closedBall (0 : Base) 1 ∧
      1 / (2 * Nk ^ α) ≤ |g (Z z)| ∧ |g (Z z)| ≤ 2 * Nk ^ α := by
    filter_upwards [hsupp] with z hz
    obtain ⟨hzv, hzb, hzc⟩ := hz
    have heq := center_core_signal_at_original p b (hp.chart b).1 hκ hQ hc c hr 1 P z
    have hbnd := actual_class_hidden_center_bounds hp ha hNk hα v b hw hB z hzv hzb hAc hcurv hgap
    rw [← hP] at hbnd
    refine ⟨hzc, ?_, ?_⟩
    · change 1 / (2 * Nk ^ α) ≤ |coreSheetSignal Q (unitNativeTest p b 1 P) c r 1 (Z z) / Bw|
      rw [heq, abs_div, abs_of_pos hB, le_div_iff₀ hB]
      calc 1 / (2 * Nk ^ α) * Bw = Bw / (2 * Nk ^ α) := by ring
        _ ≤ _ := hbnd.1
    · change |coreSheetSignal Q (unitNativeTest p b 1 P) c r 1 (Z z) / Bw| ≤ 2 * Nk ^ α
      rw [heq, abs_div, abs_of_pos hB, div_le_iff₀ hB]
      exact hbnd.2
  set Esub := {x : Base | x ∈ closedBall (0 : Base) 1 ∧ |g x| ≤ 2 * Nk ^ α} with hEsub
  have hEm : MeasurableSet Esub := measurable_algebraic_sublevel hext _
  have hEvol : ENNReal.ofReal A⁻¹ ≤ volume Esub := by
    by_contra hlt
    have hlt' : volume Esub < ENNReal.ofReal A⁻¹ := lt_of_not_ge hlt
    have hθ := hvol Esub hEm (by
      filter_upwards [hsrc] with z hz
      exact ⟨hz.1, hz.2.2⟩)
    have hmono : F * volume Esub ≤ F * ENNReal.ofReal A⁻¹ := mul_le_mul' le_rfl hlt'.le
    exact absurd (hθ.trans hmono) (not_le.mpr hAθ)
  filter_upwards [hsrc] with z hz
  obtain ⟨hzc, hlo, -⟩ := hz
  dsimp only
  have hdist : ‖Z z - gridCenter t (gridLabel t (Z z))‖ ≤ t := norm_sub_gridCenter_le ht0 (Z z)
  have hy : gridCenter t (gridLabel t (Z z)) ∈ closedBall (0 : Base) (3 / 2) := by
    rw [mem_closedBall, dist_zero_right]
    have hz1 : ‖Z z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hzc
    have h1 := norm_sub_norm_le (gridCenter t (gridLabel t (Z z))) (Z z)
    rw [norm_sub_rev] at h1
    linarith [hdist.trans ht1]
  have hs' : A ^ J * (2 * Nk ^ α) * (2 * t) ≤ (1 / (2 * Nk ^ α)) / 2 := by
    calc _ ≤ 1 / (4 * Nk ^ α) := ht
      _ = (1 / (2 * Nk ^ α)) / 2 := by field_simp; ring
  have hbound : ∀ x ∈ Esub, |coreSheetSignal Q (unitNativeTest p b 1 P) c r 1 x / Bw| ≤
      2 * Nk ^ α := fun x hx => hx.2
  have hmain := refined_graph_hidden_floor Q (unitNativeTest p b 1 P) hQ2 hS c hr
    (show (1 : ℝ) ^ 2 = 1 by norm_num)
    hpos hB hjet hD hA (by positivity) hEm (fun x hx => hx.1) hEvol hbound ht0.le ht1 hs' hy
    hzc (by rw [norm_sub_rev] at hdist ⊢; exact hdist) hlo
  refine ⟨hmain.1, fun x hx => ?_⟩
  obtain ⟨hfl, hsg⟩ := hmain.2 x hx
  refine ⟨?_, hsg⟩
  calc Bw / (4 * Nk ^ α) = Bw * (1 / (2 * Nk ^ α) / 2) := by field_simp; ring
    _ ≤ _ := hfl

end Assembly

section Actual

variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k : ℕ}
    {m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}

include hd hp ha in
/-- **Refined hidden-floor center cores, after the marked floor cut.** The same `ρ` as in
`refined_hidden_core_floors_of_marked` serves the high-curvature pairs: almost every retained
event of such a pair has a refined center core with floor `B / (4 N^α)` and a fixed sign. -/
theorem PreparedDensitySource.refined_hidden_center_floors_of_marked (hloss : 0 < loss)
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
      ∀ {Ac : ℝ}, 0 < Ac →
      d.B k (p.world b.1) ^ 2 / (Ac * delta (d.N k) (p.r (p.lev b.1))) ≤
        |curvature (p.test b.1) 3| →
      2 * (d.N k ^ α) ^ 2 * (p.κ * Ac * delta (d.N k) (p.r (p.lev b.1))) ≤
        delta (d.N k) (p.r a.level) →
      ∀ᵐ z ∂(sourceSlice ρ b.2).restrict (p.counted b.1),
        DiscPosOn (nativeCenterTest p b.1)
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
                |coreSheetSignal (nativeCenterTest p b.1)
                  (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (a.rulingResidual b.2)))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z)) +
                    (4 * r) • gridCenter t (gridLabel t
                      (quarterNativePoint p b.1 (hp.chart b.1).1
                        (zero_lt_one.trans_le hp.one_le_slack)
                        (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                          (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
                  (r * t) 1 x| ∧
              decide (0 ≤ coreSheetSignal (nativeCenterTest p b.1)
                  (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (a.rulingResidual b.2)))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z)) +
                    (4 * r) • gridCenter t (gridLabel t
                      (quarterNativePoint p b.1 (hp.chart b.1).1
                        (zero_lt_one.trans_le hp.one_le_slack)
                        (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                          (zero_lt_one.trans_le hp.one_le_slack) z))) r z)))
                  (r * t) 1 x) =
                decide (0 ≤ coreSheetSignal (nativeCenterTest p b.1)
                  (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (a.rulingResidual b.2)))
                  (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r 1
                  (quarterNativePoint p b.1 (hp.chart b.1).1
                    (zero_lt_one.trans_le hp.one_le_slack)
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
                      (zero_lt_one.trans_le hp.one_le_slack) z))) r z)) := by
  classical
  have hNk1 : 1 ≤ d.N k := by linarith [hd.1 k]
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hframe : ∀ b : Fin p.C, (p.frame b).det ≠ 0 := fun b => (hp.chart b).1
  let marks := coreSignMarks (a := a) (Nk := d.N k) (L := d.L) (α := α) hframe hκ (d.B k) r
  have hmarks : ∀ b i, MeasurableSet (marks b i) :=
    fun b i => measurableSet_coreSignMarks hframe hκ (d.B k) r b i
  intro b hrL hB Ac hAc hcurv hgap
  have hmem := b.2.property
  simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hw : p.world (a.original b.2) = p.world b.1 := hmem.2.1
  set ν := sourceSlice ρ b.2 with hν
  have hρsupp : ∀ᵐ x ∂ρ, x.2 ∈ a.counted x.1 :=
    (Measure.absolutelyContinuous_of_le hρ).ae_le (q.supported.mono fun x hx => hx.1)
  have hνsupp : ∀ᵐ z ∂ν, z ∈ a.counted b.2 :=
    sourceSlice_ae ρ b.2 (ha.counted_measurable _) (hρsupp.mono fun x hx htag => htag ▸ hx)
  have hmark : ∀ i : CoreSignMark r, ∀ᵐ z ∂ν, z ∈ p.counted b.1 ∩ marks b i →
      DiscPosOn (nativeCenterTest p b.1)
          (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z)) +
            (4 * r) • gridCenter t (gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ
              (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)))
          (2 * (r * t)) ∧
        ∀ x ∈ closedBall (0 : Base) 1,
          d.B k (p.world b.1) / (4 * d.N k ^ α) ≤
              |coreSheetSignal (nativeCenterTest p b.1)
                (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (a.rulingResidual b.2)))
                (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z)) +
                  (4 * r) • gridCenter t (gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)))
                (r * t) 1 x| ∧
            decide (0 ≤ coreSheetSignal (nativeCenterTest p b.1)
                (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (a.rulingResidual b.2)))
                (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z)) +
                  (4 * r) • gridCenter t (gridLabel t (quarterNativePoint p b.1 (hframe b.1) hκ
                    (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r z)))
                (r * t) 1 x) =
              decide (0 ≤ coreSheetSignal (nativeCenterTest p b.1)
                (unitNativeTest p b.1 1 (pderiv (3 : Fin 4) (a.rulingResidual b.2)))
                (gridCenter r (gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z))) r 1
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
        quarterNativePoint p b.1 (hp.chart b.1).1 hκ (gridCenter r i.1.val) r z ∈
          closedBall (0 : Base) 1 := by
      filter_upwards [ae_restrict_of_ae hνsupp, ae_restrict_mem hSim] with z hzv hzS
      refine ⟨hzv, hzS.1, ?_⟩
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
    have hmain := ae_refined_center_hidden_floor hp ha hNk1 hα b.2 b.1 hw hB hAc hcurv hgap
      (gridCenter r i.1.val) hr μ hsupp _ θ hvol hA hAθ hjet hD ht0 ht1 ht
    have hmain' := (ae_restrict_iff' hSim).mp hmain
    filter_upwards [hmain'] with z hz hzS
    have hlab : gridLabel r (unitBasePoint p b.1 (hframe b.1) hκ z) = i.1.val := hzS.2.1
    rw [hlab]
    exact hz hzS
  have hall := ae_all_iff.mpr hmark
  rw [ae_restrict_iff' (hp.counted_measurable _)]
  filter_upwards [hall] with z hz hzb
  have hunit := original_counted_unit_base_mem hp b.1 z hzb
  have hnorm : ‖unitBasePoint p b.1 (hframe b.1) hκ z‖ ≤ 2 :=
    norm_toLp_unit_le_two _ hunit
  obtain ⟨i, hi⟩ := mem_coreSignMarks_self (a := a) (Nk := d.N k) (L := d.L) (α := α)
    hframe hκ (d.B k) hr b z hnorm
  exact hz i ⟨hzb, hi⟩

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
