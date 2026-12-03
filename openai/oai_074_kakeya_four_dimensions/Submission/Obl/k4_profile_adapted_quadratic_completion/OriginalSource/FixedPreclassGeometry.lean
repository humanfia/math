import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassSource

/-! Whole-mark geometry and reference floors of one fixed preclass source. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set Metric
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open scoped ENNReal
set_option autoImplicit false
noncomputable section

section Actual
variable {d : ProblemData} {S η : ℝ} (hd : d.Valid S η) {k m Mp Dp : ℕ}
    {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f
      κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e : ℝ} {Mf Df : ℕ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {τ loss : ℝ} {U : Finset ℝ}
    {q : PreparedDensitySource d k p a H m α S τ
      (Submission.Obl.k4_uncapped_native_capping.UWE.coarseDepthGrid d.L loss) U}
    {r t : ℝ} {hr : 0 < r} {ht : 0 < t} {θ : ENNReal} {θ₂ Acrit : ℝ} {J j : ℕ}
    (src : FixedPreclassSource hp ha q hr ht θ θ₂ Acrit J j)

 theorem mem_preclassPacketMenu {v : Fin a.n} {i : RefinedMark r t} {positive : Bool}
    {b : Fin p.C} (hb : b ∈ preclassPacketMenu hp ha src v j i positive) :
    p.lev b = j ∧ v ∈ a.originalMenus (d.N k) d.L α b ∧
      sourceSlice src.parent v (preclassPacketEvent hp i b) ≠ 0 ∧
      decide (0 ≤ preclassHidden p a (d.N k) (d.B k) b v r t i 0) = positive := by
  classical
  simpa only [preclassPacketMenu, Finset.mem_filter, Finset.mem_univ, true_and] using hb

 theorem preclass_mark_slice_eq (ρ : Measure (Fin a.n × Incidence))
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) (i : RefinedMark r t) :
    ρ (originalMarkedPairEvent (refinedMarks (fun b => (hp.chart b).1)
      (zero_lt_one.trans_le hp.one_le_slack) (d.B k) r t) (b,i)) =
        sourceSlice ρ b.2 (preclassPacketEvent hp i b.1) := by
  rw [originalMarkedPairEvent_eq_prod, sourceSlice_apply _ _ (measurableSet_preclassPacketEvent hp i b.1)]
  rfl

 theorem FixedPreclassSource.refined_slice_floor
    (b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α)) (i : RefinedMark r t) :
    sourceSlice src.final b.2 (preclassPacketEvent hp i b.1) = 0 ∨
      ENNReal.ofReal θ₂ * originalReference p (d.ω k) (d.ν k) b.1 ≤
        sourceSlice src.final b.2 (preclassPacketEvent hp i b.1) := by
  simpa only [preclass_mark_slice_eq hp] using src.refinedFloor (b,i)

include hd hp ha in
 theorem FixedPreclassSource.menu_whole_core (hloss : 0 < loss) (hα : 0 ≤ α)
    (ht1 : t ≤ 1 / 4) {Anorm : ℝ} (hAnorm : 2 ≤ Anorm)
    (hAnormθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal Anorm⁻¹ < θ)
    {D : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (htnorm : Anorm ^ J * (2 * d.N k ^ α) * (2 * t) ≤ 1 / (4 * d.N k ^ α))
    (hrjL : p.r j ≤ d.L)
    (hgap : 16 * (d.N k ^ α)^2 * p.κ^4 * delta (d.N k) (p.r j) ≤
      delta (d.N k) (p.r a.level))
    (hsafe : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.lev b.1 = j → q.packetLaw b.2 b.1 univ ≠ 0 →
      originalLowCurvature p (d.N k) (d.B k) b.1 →
      ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r)
    {v : Fin a.n} {i : RefinedMark r t} {positive : Bool} {b : Fin p.C}
    (hb : b ∈ preclassPacketMenu hp ha src v j i positive) :
    DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
        (refinedCoreCenter r t i) (2 * (r * t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        d.B k (p.world b) / (4 * d.N k ^ α) ≤
          |preclassHidden p a (d.N k) (d.B k) b v r t i x| ∧
        decide (0 ≤ preclassHidden p a (d.N k) (d.B k) b v r t i x) = positive := by
  obtain ⟨hlev, hm, hpos, hsign⟩ := mem_preclassPacketMenu hp ha src hb
  let bv : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) := ⟨b,⟨v,hm⟩⟩
  have hposq : q.packetLaw bv.2 bv.1 univ ≠ 0 := by
    intro hz
    have hle : sourceSlice src.parent v (preclassPacketEvent hp i b) ≤
        q.packetLaw bv.2 bv.1 univ := by
      rw [PreparedDensitySource.packetLaw,Measure.restrict_apply_univ]
      exact ((sourceSlice_mono src.parent_le v) _).trans (measure_mono inter_subset_left)
    exact hpos (le_antisymm (hle.trans_eq hz) bot_le)
  obtain ⟨Mν, Dν, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hB : 0 < d.B k (p.world b) := ((hdata k).2.2.2.1 _).2.1
  have hg := q.whole_preclass_core_of_positive hd hp ha hloss hα hr ht ht1 θ
    hAnorm hAnormθ hjet hD htnorm src.parent src.parent_le src.parentFloor bv
    (by simpa only [bv,hlev] using hrjL) hB (by simpa only [bv,hlev] using hgap)
    (hsafe bv hlev hposq) i hpos
  exact ⟨hg.1,fun x hx => ⟨(hg.2 x hx).1,(hg.2 x hx).2.trans hsign⟩⟩

include hd hp ha in
 theorem FixedPreclassSource.menu_packet_core (hloss : 0 < loss) (hα : 0 ≤ α)
    (ht1 : t ≤ 1 / 4) {Anorm : ℝ} (hAnorm : 2 ≤ Anorm)
    (hAnormθ : quarterPacketBaseFactor (d.N k) loss τ p.κ r * ENNReal.ofReal Anorm⁻¹ < θ)
    {D : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    (htnorm : Anorm ^ J * (2 * d.N k ^ α) * (2 * t) ≤ 1 / (4 * d.N k ^ α))
    (hrjL : p.r j ≤ d.L)
    (hgap : 16 * (d.N k ^ α)^2 * p.κ^4 * delta (d.N k) (p.r j) ≤
      delta (d.N k) (p.r a.level))
    (hsafe : ∀ b : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α),
      p.lev b.1 = j → q.packetLaw b.2 b.1 univ ≠ 0 →
      originalLowCurvature p (d.N k) (d.B k) b.1 →
      ∀ z ∈ p.counted b.1, gridLabel r (unitBasePoint p b.1 (hp.chart b.1).1
        (zero_lt_one.trans_le hp.one_le_slack) z) ∈
          nativeSafeCoreMenu (unitNativeTest p b.1 (d.B k (p.world b.1)) (p.test b.1)) r)
    {v : Fin a.n} {i : RefinedMark r t} {positive : Bool} {b : Fin p.C}
    (hb : b ∈ preclassPacketMenu hp ha src v j i positive) :
    DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
        (refinedCoreCenter r t i) (2 * (r * t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        d.B k (p.world b) / (4 * d.N k ^ α) ≤
          |coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
            (unitNativeTest p b 1 (MvPolynomial.pderiv (3 : Fin 4) (a.rulingResidual v)))
            (refinedCoreCenter r t i) (r * t) (preclassCoreSign p (d.N k) (d.B k) b r t i) x| ∧
        decide (0 ≤ coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
            (unitNativeTest p b 1 (MvPolynomial.pderiv (3 : Fin 4) (a.rulingResidual v)))
            (refinedCoreCenter r t i) (r * t) (preclassCoreSign p (d.N k) (d.B k) b r t i) x) = positive := by
  have hh := src.menu_whole_core hd hp ha hloss hα ht1 hAnorm hAnormθ hjet hD htnorm
    hrjL hgap hsafe hb
  refine ⟨hh.1,fun x hx => ⟨(hh.2 x hx).1,?_⟩⟩
  rw [← (hh.2 x hx).2]
  apply decide_eq_decide.mpr
  rfl

include hp hr ht in
 theorem preclassPacketEvent_core (i : RefinedMark r t) (b : Fin p.C)
    (hm : ∃ v : Fin a.n, v ∈ a.originalMenus (d.N k) d.L α b)
    (z : Incidence) (hz : z ∈ preclassPacketEvent hp i b) :
    quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
      (refinedCoreCenter r t i) (r * t) z ∈ closedBall (0 : Base) 1 := by
  obtain ⟨v,hv⟩ := hm
  let bv : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) := ⟨b,⟨v,hv⟩⟩
  exact refinedMark_core_mem (fun b => (hp.chart b).1)
    (zero_lt_one.trans_le hp.one_le_slack) (d.B k) hr ht bv i z hz.2

 theorem preclassPacketEvent_branch (i : RefinedMark r t) (b : Fin p.C)
    (z : Incidence) (hz : z ∈ preclassPacketEvent hp i b) :
    packetCoreSign p b (d.N k) (d.B k (p.world b)) z =
      preclassCoreSign p (d.N k) (d.B k) b r t i :=
  packetCoreSign_eq_originalGraphSign p (d.N k) (d.B k) b i.1.2 z hz.2.1.2

 theorem FixedPreclassSource.menu_world {v : Fin a.n} {i : RefinedMark r t} {positive : Bool}
    {b : Fin p.C} (hb : b ∈ preclassPacketMenu hp ha src v j i positive) :
    p.world b = p.world (a.original v) := by
  have hm := (mem_preclassPacketMenu hp ha src hb).2.1
  simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact hm.2.1.symm

 theorem FixedPreclassSource.menu_partial_good {v : Fin a.n} {i : RefinedMark r t}
    {positive : Bool} {b : Fin p.C}
    (hb : b ∈ preclassPacketMenu hp ha src v j i positive)
    (hsafe : DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
      (refinedCoreCenter r t i) (2 * (r * t)))
    (current : Measure Incidence) (hcurrent : current ≤ sourceSlice src.final v) :
    ∀ᵐ z ∂current.restrict (preclassPacketEvent hp i b),
      (actualPreclassGradient p a (d.N k) (d.B k) b v
        (hp.chart b).2.2.2.2.1 (ha.rulingResidual_degree v) hr ht i hsafe).amplitude /
          (2 * Acrit ^ J) ≤
        |signalPartial (coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
          (unitNativeTest p b 1 (a.rulingResidual v)) (refinedCoreCenter r t i) (r * t)
          (preclassCoreSign p (d.N k) (d.B k) b r t i))
          (actualPreclassGradient p a (d.N k) (d.B k) b v
            (hp.chart b).2.2.2.2.1 (ha.rulingResidual_degree v) hr ht i hsafe).coordinate
          (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
            (refinedCoreCenter r t i) (r * t) z)| := by
  obtain ⟨hlev, hm, _, _⟩ := mem_preclassPacketMenu hp ha src hb
  let bv : OriginalPair (a := a) (Nk := d.N k) (L := d.L) (α := α) := ⟨b,⟨v,hm⟩⟩
  have hc := ae_mono hcurrent (sourceSlice_ae_tagged src.final v src.critical)
  filter_upwards [ae_restrict_of_ae hc,
    ae_restrict_mem (measurableSet_preclassPacketEvent hp i b)] with z hz hzi
  have hx := preclassPacketEvent_core hp (hr := hr) (ht := ht) i b ⟨v,hm⟩ z hzi
  have hh := hz bv i hlev ⟨hzi.1,rfl⟩ hx
  have htest := preclassCoreTest_eq_packetCoreGraph p (d.N k) (d.B k) b r t i hsafe
  simpa only [bv, actualPreclassGradient_amplitude, actualPreclassGradient_coordinate, htest]
    using hh
 theorem FixedPreclassSource.menu_source_good {v : Fin a.n} {i : RefinedMark r t}
    {positive : Bool} {b : Fin p.C}
    (hb : b ∈ preclassPacketMenu hp ha src v j i positive)
    (hsafe : DiscPosOn (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
      (refinedCoreCenter r t i) (2 * (r * t)))
    (current : Measure Incidence) (hcurrent : current ≤ sourceSlice src.final v) :
    ∀ᵐ z ∂current.restrict (preclassPacketEvent hp i b),
      quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
        (refinedCoreCenter r t i) (r * t) z ∈ closedBall (0 : Base) 1 ∧
      packetCoreSign p b (d.N k) (d.B k (p.world b)) z =
        preclassCoreSign p (d.N k) (d.B k) b r t i ∧
      (actualPreclassGradient p a (d.N k) (d.B k) b v
        (hp.chart b).2.2.2.2.1 (ha.rulingResidual_degree v) hr ht i hsafe).amplitude /
          (2 * Acrit ^ J) ≤
        |signalPartial (coreSheetSignal (packetCoreGraph p b (d.N k) (d.B k (p.world b)))
          (unitNativeTest p b 1 (a.rulingResidual v)) (refinedCoreCenter r t i) (r * t)
          (preclassCoreSign p (d.N k) (d.B k) b r t i))
          (actualPreclassGradient p a (d.N k) (d.B k) b v
            (hp.chart b).2.2.2.2.1 (ha.rulingResidual_degree v) hr ht i hsafe).coordinate
          (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack)
            (refinedCoreCenter r t i) (r * t) z)| := by
  have hm := (mem_preclassPacketMenu hp ha src hb).2.1
  filter_upwards [src.menu_partial_good hp ha hb hsafe current hcurrent,
    ae_restrict_mem (measurableSet_preclassPacketEvent hp i b)] with z hz hzi
  exact ⟨preclassPacketEvent_core hp (hr := hr) (ht := ht) i b ⟨v,hm⟩ z hzi,
    preclassPacketEvent_branch hp i b z hzi,hz⟩

include hp ha in
 theorem FixedPreclassSource.slice_supported (v : Fin a.n) :
    ∀ᵐ z ∂sourceSlice src.final v, z ∈ a.counted v ∩ H (p.world (a.original v)) :=
  sourceSlice_ae_tagged src.final v
    (ae_mono (src.final_le.trans src.parent_le) q.supported)

include hp ha in
 theorem FixedPreclassSource.mark_regions_cover (hHm : ∀ w, MeasurableSet (H w))
    (hHsub : ∀ w, H w ⊆ {z | ∃ b : Fin p.C,
      p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b})
    (hj : j < m) (hdeep : a.level < j)
    (hclock : (2 : ℝ)^p.T a.level *
      d.N k ^ (a.gain * d.L + |p.nw a.level| + 4 * α) ≤ (2 : ℝ)^p.T j)
    (v : Fin a.n) (current : Measure Incidence)
    (hcurrent : current ≤ sourceSlice src.final v) :
    ∀ᵐ z ∂current, ∃ (i : RefinedMark r t) (positive : Bool),
      z ∈ preclassMarkRegion hp ha src v j i positive := by
  classical
  have hcov := original_source_pair_cover (hp := hp) (ha := ha) hHm hHsub j hj hdeep hclock
  have hcovf := sourceSlice_ae_tagged src.final v
    (ae_mono ((src.final_le.trans src.parent_le).trans q.dominated) hcov)
  have hpref := ae_positive_reference_events (sourceSlice src.parent v) current
    (hcurrent.trans (sourceSlice_mono src.final_le v))
    (fun u : RefinedMark r t × Fin p.C => preclassPacketEvent hp u.1 u.2)
  filter_upwards [ae_mono hcurrent hcovf,hpref] with z hz hpos
  obtain ⟨b,hlev,hpair⟩ := hz
  have htag : v = b.2.val := hpair.2
  obtain ⟨i,hi⟩ := exists_counted_refinedMark hp hr ht b z hpair.1
  have hzmark : z ∈ preclassPacketEvent hp i b.1 := ⟨hpair.1,hi⟩
  let positive := decide (0 ≤ preclassHidden p a (d.N k) (d.B k) b.1 v r t i 0)
  refine ⟨i,positive,mem_iUnion₂.mpr ⟨b.1,?_,hzmark⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,hlev,?_,hpos (i,b.1) hzmark,rfl⟩
  exact htag.symm ▸ b.2.property

include hd hp ha in
 theorem FixedPreclassSource.slice_velocity_bound (v : Fin a.n) :
    ∀ᵐ z ∂sourceSlice src.final v, ‖planarVelocity z.1‖ ≤ d.K k := by
  obtain ⟨Mν,Dν,hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  rcases (hdata k).2.2.2.1 (p.world (a.original v)) with
    ⟨hnu,hB,hBu,hBi,hP,hPc,hformat,hE,hEI,hEb,hEf,hprior,hfloor⟩
  letI := hnu
  have hlines := (Measure.quasiMeasurePreserving_fst
    (μ := d.ν k (p.world (a.original v))) (ν := (volume : Measure ℝ))).ae hprior
  have hdom := ha.sourceSlice_domination src.final
    ((src.final_le.trans src.parent_le).trans q.dominated) v
  have hs := (Measure.absolutelyContinuous_of_le_smul hdom).ae_le (ae_restrict_of_ae hlines)
  filter_upwards [hs] with z hz
  have hn := (hz 0 ⟨le_rfl,zero_le_one⟩).1
  change ‖planarPoint z.1 0‖ + ‖planarVelocity z.1‖ ≤ d.K k at hn
  exact le_trans (le_add_of_nonneg_left (norm_nonneg _)) hn

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
