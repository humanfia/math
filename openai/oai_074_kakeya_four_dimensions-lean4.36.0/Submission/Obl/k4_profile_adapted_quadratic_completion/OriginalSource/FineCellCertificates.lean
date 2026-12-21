import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ActualClassPinning
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.PhysicalCellCertificates

/-!
# Fine-cell certificates of the kept classes and the exception cut

For every label `l` of a finite carrier `Sl` (every assigned code is covered), the kept class source
of S1, moved to the original plank frame of its fragment, is dominated by the OLD native class law
(`ω q ≤ 1`). It has normalized base in the unit cube and the S1 raw-marginal floor. With a
flattened density at the fine mesh `Dc`, `physical_cell_certificates` gives a finite table
`Good l` of physical cells, each with OLD class mass at least `θ β |det D| / (4 Dc³)`.

The readable flag `fineCellFlag` keeps the points whose normalized physical cell is in their own
label's table. Removing the rest costs at most `3 #Sl err`, with `err` the flattening's L1 error.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
  (incBase measurable_incBase physicalStart physicalVelocity)
open Submission.Lib.K4ChartLifting (Frame)
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart pureMap)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell measurable_actualBaseCell)
open Submission.Obl.k4_native_base_flattening (baseCoordinates)
open scoped ENNReal

noncomputable section

theorem measurable_physicalStart : Measurable physicalStart := by
  unfold physicalStart
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem measurable_physicalVelocity : Measurable physicalVelocity := by
  unfold physicalVelocity
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  fin_cases i <;> dsimp <;> fun_prop

/-- The readable fine-cell flag: the normalized physical cell of a point is in its own label's
certified table. -/
def fineCellFlag {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ) (Dc : ℕ)
    (Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ))) : Set (Fin a.n × Incidence) :=
  {x | actualBaseCell Dc physicalStart physicalVelocity
      ((originalPlankFrame p (a.original x.1)).normInc x.2) ∈
        Good (x.1, a.interceptCode x.1 width x.2.1)}

theorem fineCellFlag_eq {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ) (Dc : ℕ)
    (Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ))) :
    fineCellFlag a width Dc Good = ⋃ l : Fin a.n × ℤ, {l.1} ×ˢ
      ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
        (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
          (actualBaseCell Dc physicalStart physicalVelocity ⁻¹' (Good l : Set _))) := by
  ext x
  simp only [fineCellFlag, mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, mem_inter_iff,
    mem_preimage, Finset.mem_coe]
  constructor
  · intro h
    exact ⟨(x.1, a.interceptCode x.1 width x.2.1), rfl, rfl, h⟩
  · rintro ⟨⟨v, c⟩, hv, hc, h⟩
    dsimp only at hv hc h
    subst hv
    rw [hc]
    exact h

theorem measurableSet_fineCellFlag {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    (Dc : ℕ) (Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ))) :
    MeasurableSet (fineCellFlag a width Dc Good) := by
  rw [fineCellFlag_eq]
  refine MeasurableSet.iUnion fun l => (measurableSet_singleton _).prod ?_
  refine ((measurableSet_singleton l.2).preimage
    ((a.interceptCode_measurable l.1 width).comp measurable_fst)).inter ?_
  exact ((measurable_actualBaseCell Dc physicalStart physicalVelocity measurable_physicalStart
    measurable_physicalVelocity) (Good l).measurableSet).preimage
      (originalPlankFrame p (a.original l.1)).measurable_normInc

/-- The OLD native class law of a label is finite: its normalized times lie in `[0, 1]`. -/
theorem isFiniteMeasure_oldNativeClassLaw {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) [hν : ∀ w, IsFiniteMeasure (ν w)] (width : ℝ)
    (l : Fin a.n × ℤ) : IsFiniteMeasure (a.oldNativeClassLaw ν width l) := by
  constructor
  rw [AtlasData.oldNativeClassLaw, Measure.restrict_apply_univ]
  calc _ ≤ ((((ν (p.world (a.original l.1))).restrict (a.assigned l.1)).map
          (originalPlankFrame p (a.original l.1)).normTraj).prod volume)
            (univ ×ˢ Icc (0 : ℝ) 1) := by apply measure_mono; intro x hx; exact ⟨mem_univ _, hx.2.1⟩
    _ < ⊤ := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top

/-- Equal floors at a mesh `c D` give equal floors at the coarser mesh `D`. -/
theorem floor_eq_of_finer {c D : ℕ} (hc : 0 < c) {x y : ℝ}
    (h : ⌊((c * D : ℕ) : ℝ) * x⌋ = ⌊((c * D : ℕ) : ℝ) * y⌋) :
    ⌊(D : ℝ) * x⌋ = ⌊(D : ℝ) * y⌋ := by
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  have key : ∀ t : ℝ, ⌊(D : ℝ) * t⌋ = ⌊((c * D : ℕ) : ℝ) * t⌋ / (c : ℤ) := by
    intro t
    rw [← Int.floor_div_natCast]
    congr 1
    push_cast
    field_simp
  rw [key x, key y, h]

/-- A density constant on the cells of a mesh `D` is constant on the cells of the finer mesh
`c D`. -/
theorem cell_constant_of_finer {c D : ℕ} (hc : 0 < c) {g : Raw → ℝ}
    (hcell : ∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
      (∀ i ∈ baseCoordinates, ⌊(D : ℝ) * x i⌋ = ⌊(D : ℝ) * y i⌋) → g x = g y) :
    ∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
      (∀ i ∈ baseCoordinates, ⌊((c * D : ℕ) : ℝ) * x i⌋ = ⌊((c * D : ℕ) : ℝ) * y i⌋) →
        g x = g y :=
  fun x y hout hin => hcell x y hout fun i hi => floor_eq_of_finer hc (hin i hi)

section Actual

variable {d : ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {S τ : ℝ} {R U : Finset ℝ}

include ha in
/-- Class incidences lie on assigned lines, inside the original packet's clock window. -/
theorem class_incidence_window (v : Fin a.n) (width : ℝ) (code : ℤ)
    (z : Incidence) (hz : z ∈ a.geometricInterceptClass v width code) :
    z.1 ∈ a.assigned v ∧ z.2 ∈ Icc (originalPlankFrame p (a.original v)).t₀
      ((originalPlankFrame p (a.original v)).t₀ + (originalPlankFrame p (a.original v)).q) := by
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hclock : (originalPlankFrame p (a.original v)).t₀ =
      (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level := by
    change (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original v)) = _
    rw [hv.1]
  have hqc : (originalPlankFrame p (a.original v)).q = a.clockLength := by
    change ((2 : ℝ) ^ p.T (p.lev (a.original v)))⁻¹ = ((2 : ℝ) ^ p.T a.level)⁻¹
    rw [hv.1]
  have hs := hv.2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1
  refine ⟨hs.2.1, ?_⟩
  rw [hclock, hqc]
  convert hs.2.2.1 using 1 <;> dsimp [AtlasData.clockLength] <;> ring

include hp ha in
set_option maxHeartbeats 3200000 in
/-- The normalized base of a class incidence lies in the unit cube. -/
theorem class_normInc_unit (v : Fin a.n) (width : ℝ) (code : ℤ)
    (z : Incidence) (hz : z ∈ a.geometricInterceptClass v width code) :
    ∀ i : Fin 3, |(pureMap 0 1 ((originalPlankFrame p (a.original v)).normInc z)).1 i| ≤ 1 := by
  obtain ⟨hA, ht⟩ := class_incidence_window ha v width code z hz
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hq : 0 < (originalPlankFrame p (a.original v)).q := originalClockLength_pos p (a.original v)
  set F := originalPlankFrame p (a.original v) with hF
  have hτ : (z.2 - F.t₀) / F.q ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [ht.1]) hq.le, (div_le_one hq).mpr (by linarith [ht.2])⟩
  have hl := (originalPlankFrame_lines hp (a.original v) z.1 (hv.2.2.1 hA)).1 _ hτ
  intro i
  fin_cases i
  · change |(z.2 - F.t₀) / F.q| ≤ 1
    rw [abs_of_nonneg hτ.1]
    exact hτ.2
  · have h := Submission.Lib.K4ChartLifting.plane_abs_le_norm
      (planarPoint (F.normTraj z.1) ((z.2 - F.t₀) / F.q)) 0
    exact h.trans (hl.trans (by norm_num))
  · have h := Submission.Lib.K4ChartLifting.plane_abs_le_norm
      (planarPoint (F.normTraj z.1) ((z.2 - F.t₀) / F.q)) 1
    exact h.trans (hl.trans (by norm_num))

include hd hp ha in
/-- **Fine-cell certificates and the exception cut.** For a finite carrier `Sl` covering every
assigned code, and flattened densities at the fine mesh `Dc` with L1 error `err`, every label of
`Sl` has a table `Good l` of physical cells of OLD class mass at least `θ β |det D| / (4 Dc³)`.
The kept points outside their label's table carry at most `3 #Sl err`. -/
theorem exists_fine_cell_certificate_cut (q : PreparedDensitySource d k p a H m α S τ R U)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law)
    {G : Set (Fin a.n × Incidence)} (hG : MeasurableSet G)
    {Sb : Fin a.n × ℤ → Set Base} (hSb : ∀ l, MeasurableSet (Sb l))
    {width θr β : ℝ} (hθr : 0 ≤ θr) (hβ : 0 ≤ β)
    (hfloor : ∀ l : Fin a.n × ℤ, (ENNReal.ofReal θr * ENNReal.ofReal β) • volume.restrict (Sb l) ≤
      (((d.ν k (p.world (a.original l.1))).prod volume).restrict
        (a.geometricInterceptClass l.1 width l.2)).map incBase)
    (hmem : ∀ x ∈ G, incBase x.2 ∈ Sb (x.1, a.interceptCode x.1 width x.2.1))
    (Sl : Finset (Fin a.n × ℤ))
    (hSl : ∀ v : Fin a.n, ∀ l ∈ a.assigned v, (v, a.interceptCode v width l) ∈ Sl)
    {Dc : ℕ} (hDc : 1 ≤ Dc) {err : ℝ≥0∞}
    (hflat : ∀ l ∈ Sl, ∃ raw g : Raw → ℝ, Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧
      Integrable raw volume ∧
      (a.oldNativeClassLaw (d.ν k) width l).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
        (∀ i ∈ baseCoordinates, ⌊(Dc : ℝ) * x i⌋ = ⌊(Dc : ℝ) * y i⌋) → g x = g y) ∧
      Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤ err) :
    ∃ Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ)),
      (∀ l ∈ Sl, ∀ cell ∈ Good l,
        ENNReal.ofReal (θr * β * |(originalPlankFrame p (a.original l.1)).D.det| /
          (4 * (Dc : ℝ) ^ 3)) ≤
          a.oldNativeClassLaw (d.ν k) width l
            (actualBaseCell Dc physicalStart physicalVelocity ⁻¹' {cell})) ∧
      MeasurableSet (fineCellFlag a width Dc Good) ∧
      (ρ.restrict G) (fineCellFlag a width Dc Good)ᶜ ≤ 3 * Sl.card * err := by
  classical
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hνfin : ∀ w, IsFiniteMeasure (d.ν k w) := fun w =>
    have := ((hdata k).2.2.2.1 w).1
    inferInstance
  obtain ⟨hω0, hω1⟩ :=
    Submission.Obl.k4_balanced_native_packet_transport.FullnessMass.valid_weights hd k
  have hcert : ∀ l : Fin a.n × ℤ, ∃ Gd : Finset (ℕ × (Fin 2 → ℤ)), l ∈ Sl →
      (∀ cell ∈ Gd,
        ENNReal.ofReal (θr * β * |(originalPlankFrame p (a.original l.1)).D.det| /
          (4 * (Dc : ℝ) ^ 3)) ≤
          a.oldNativeClassLaw (d.ν k) width l
            (actualBaseCell Dc physicalStart physicalVelocity ⁻¹' {cell})) ∧
      ((keptClassSource a ρ G width l).map (originalPlankFrame p (a.original l.1)).normInc)
        {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Gd} ≤ 3 * err := by
    intro l
    by_cases hl : l ∈ Sl
    · obtain ⟨raw, g, hraw, hraw0, hrawi, hlaw, hg, hg0, hcell, herr⟩ := hflat l hl
      obtain ⟨hdom', hfl⟩ := kept_class_rawMarginal_floor hd hp ha q ρ hρ hG hSb hθr hβ hfloor
        hmem l hraw hrawi hraw0 hlaw
      have hfin := isFiniteMeasure_oldNativeClassLaw a (d.ν k) width l
      set F := originalPlankFrame p (a.original l.1) with hF
      have hω1' : d.ω k (p.world (a.original l.1)) ≤ 1 := by
        rw [← hω1]
        exact Finset.single_le_sum (fun i _ => hω0 i) (Finset.mem_univ _)
      have hq1 : F.q ≤ 1 := by
        change ((2 : ℝ) ^ p.T (p.lev (a.original l.1)))⁻¹ ≤ 1
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hc1 : ENNReal.ofReal (d.ω k (p.world (a.original l.1))) * ENNReal.ofReal F.q ≤ 1 := by
        calc _ ≤ 1 * 1 := mul_le_mul' (ENNReal.ofReal_le_one.mpr hω1')
              (ENNReal.ofReal_le_one.mpr hq1)
          _ = 1 := one_mul 1
      have hdom : (keptClassSource a ρ G width l).map F.normInc ≤
          a.oldNativeClassLaw (d.ν k) width l := by
        refine hdom'.trans (Measure.le_iff'.mpr fun A => ?_)
        rw [Measure.smul_apply, smul_eq_mul]
        exact mul_le_of_le_one_left' hc1
      have hunit : ∀ᵐ y ∂(keptClassSource a ρ G width l).map F.normInc,
          ∀ i : Fin 3, |(pureMap 0 1 y).1 i| ≤ 1 := by
        have hmeas : MeasurableSet {y : Incidence | ∀ i : Fin 3, |(pureMap 0 1 y).1 i| ≤ 1} := by
          simp only [ofPred_forall]
          refine MeasurableSet.iInter fun i => measurableSet_le ?_ measurable_const
          exact continuous_abs.measurable.comp
            ((EuclideanSpace.proj i).continuous.measurable.comp
              ((Submission.Obl.k4_horizon_light_cell_mass.pureMap_measurable 0 1).fst))
        rw [ae_map_iff F.measurable_normInc.aemeasurable hmeas]
        have hsupp : ∀ᵐ z ∂(ENNReal.ofReal (d.ω k (p.world (a.original l.1))) •
            ((d.ν k (p.world (a.original l.1))).prod volume).restrict
              (a.geometricInterceptClass l.1 width l.2)),
            z ∈ a.geometricInterceptClass l.1 width l.2 :=
          Measure.ae_smul_measure
            (ae_restrict_mem (ha.geometricInterceptClass_measurable l.1 width l.2)) _
        filter_upwards [(Measure.absolutelyContinuous_of_le
          (keptClassSource_le q ρ hρ G width l)).ae_le hsupp] with z hz
        exact class_normInc_unit hp ha l.1 width l.2 z hz
      obtain ⟨Gd, hGd, hbad⟩ := Narrow.physical_cell_certificates
        (a.oldNativeClassLaw (d.ν k) width l) ((keptClassSource a ρ G width l).map F.normInc)
        hdom Dc hDc raw g hraw hg hrawi hraw0 hg0 hlaw hcell (by positivity)
        (hunit.and hfl)
      exact ⟨Gd, fun _ => ⟨hGd, hbad.trans (mul_le_mul' le_rfl herr)⟩⟩
    · exact ⟨∅, fun h => (hl h).elim⟩
  choose Good hGood using hcert
  refine ⟨Good, fun l hl => (hGood l hl).1, measurableSet_fineCellFlag a width Dc Good, ?_⟩
  -- the exception set lies in the label pieces of the carrier, up to unsupported points
  have hsub : (fineCellFlag a width Dc Good)ᶜ ⊆
      (⋃ l ∈ Sl, {l.1} ×ˢ ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
        (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
          {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l})) ∪
        {x | x.2 ∉ a.counted x.1} := by
    intro x hx
    by_cases hc : x.2 ∈ a.counted x.1
    · left
      have hA : x.2.1 ∈ a.assigned x.1 :=
        ((ha.2.2.2.2.2.2.2.2.1 x.1).2.1.2.2.2.2.2.2.2.2.2.2.1 x.2 hc).2.1
      refine mem_iUnion₂.mpr ⟨(x.1, a.interceptCode x.1 width x.2.1), hSl x.1 x.2.1 hA, ?_⟩
      exact ⟨rfl, rfl, hx⟩
    · right
      exact hc
  have hnull : (ρ.restrict G) {x | x.2 ∉ a.counted x.1} = 0 := by
    have h : ∀ᵐ x ∂(ρ.restrict G), x.2 ∈ a.counted x.1 :=
      (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self.trans hρ)).ae_le
        (q.supported.mono fun x hx => hx.1)
    exact ae_iff.mp h
  have hpiece : ∀ l ∈ Sl, (ρ.restrict G) ({l.1} ×ˢ
      ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
        (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
          {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l})) ≤ 3 * err := by
    intro l hl
    have hcell : MeasurableSet {y : Incidence |
        actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l} :=
      ((measurable_actualBaseCell Dc physicalStart physicalVelocity measurable_physicalStart
        measurable_physicalVelocity) (Good l).measurableSet).compl
    have hC : MeasurableSet {z : Incidence | a.interceptCode l.1 width z.1 = l.2} :=
      (measurableSet_singleton l.2).preimage
        ((a.interceptCode_measurable l.1 width).comp measurable_fst)
    have hpre := hcell.preimage (originalPlankFrame p (a.original l.1)).measurable_normInc
    rw [← sourceSlice_apply _ _ (hC.inter hpre)]
    calc sourceSlice (ρ.restrict G) l.1 ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
          (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
            {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l})
        = ((keptClassSource a ρ G width l).map (originalPlankFrame p (a.original l.1)).normInc)
            {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l} := by
          rw [Measure.map_apply (originalPlankFrame p (a.original l.1)).measurable_normInc hcell,
            keptClassSource, Measure.restrict_apply hpre, inter_comm]
      _ ≤ 3 * err := (hGood l hl).2
  calc (ρ.restrict G) (fineCellFlag a width Dc Good)ᶜ
      ≤ (ρ.restrict G) ((⋃ l ∈ Sl, {l.1} ×ˢ ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
          (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
            {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l})) ∪
          {x | x.2 ∉ a.counted x.1}) := measure_mono hsub
    _ ≤ (ρ.restrict G) (⋃ l ∈ Sl, {l.1} ×ˢ ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
          (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
            {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l})) +
          (ρ.restrict G) {x | x.2 ∉ a.counted x.1} := measure_union_le _ _
    _ ≤ ∑ l ∈ Sl, (ρ.restrict G) ({l.1} ×ˢ
          ({z : Incidence | a.interceptCode l.1 width z.1 = l.2} ∩
            (originalPlankFrame p (a.original l.1)).normInc ⁻¹'
              {y | actualBaseCell Dc physicalStart physicalVelocity y ∉ Good l})) := by
        rw [hnull, add_zero]
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ Sl, 3 * err := Finset.sum_le_sum hpiece
    _ = 3 * Sl.card * err := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

include hd hp ha in
/-- **The certificate cut from the flattening at mesh `⌈N⌉^H`**, performed at the finer mesh
`Dc = ⌈N⌉^(H+1)`, so that `N ≤ Dc`. The same flattened density serves, since it is constant on
the finer cells. -/
theorem exists_fine_cell_certificate_cut_succ (q : PreparedDensitySource d k p a H m α S τ R U)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law)
    {G : Set (Fin a.n × Incidence)} (hG : MeasurableSet G)
    {Sb : Fin a.n × ℤ → Set Base} (hSb : ∀ l, MeasurableSet (Sb l))
    {width θr β : ℝ} (hθr : 0 ≤ θr) (hβ : 0 ≤ β)
    (hfloor : ∀ l : Fin a.n × ℤ, (ENNReal.ofReal θr * ENNReal.ofReal β) • volume.restrict (Sb l) ≤
      (((d.ν k (p.world (a.original l.1))).prod volume).restrict
        (a.geometricInterceptClass l.1 width l.2)).map incBase)
    (hmem : ∀ x ∈ G, incBase x.2 ∈ Sb (x.1, a.interceptCode x.1 width x.2.1))
    (Sl : Finset (Fin a.n × ℤ))
    (hSl : ∀ v : Fin a.n, ∀ l ∈ a.assigned v, (v, a.interceptCode v width l) ∈ Sl)
    (meshPower : ℕ) {err : ℝ≥0∞}
    (hflat : ∀ l ∈ Sl, ∃ raw g : Raw → ℝ, Measurable raw ∧ (∀ x, 0 ≤ raw x) ∧
      Integrable raw volume ∧
      (a.oldNativeClassLaw (d.ν k) width l).map rawChart =
        volume.withDensity (fun x => ENNReal.ofReal (raw x)) ∧
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, (∀ i ∉ baseCoordinates, x i = y i) →
        (∀ i ∈ baseCoordinates,
          ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * x i)⌋ =
            ⌊(((⌈d.N k⌉₊ ^ meshPower : ℕ) : ℝ) * y i)⌋) → g x = g y) ∧
      Submission.Lib.K4ModelReduction.densityL1Distance volume g raw ≤ err) :
    d.N k ≤ ((⌈d.N k⌉₊ ^ (meshPower + 1) : ℕ) : ℝ) ∧
    ∃ Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ)),
      (∀ l ∈ Sl, ∀ cell ∈ Good l,
        ENNReal.ofReal (θr * β * |(originalPlankFrame p (a.original l.1)).D.det| /
          (4 * ((⌈d.N k⌉₊ ^ (meshPower + 1) : ℕ) : ℝ) ^ 3)) ≤
          a.oldNativeClassLaw (d.ν k) width l
            (actualBaseCell (⌈d.N k⌉₊ ^ (meshPower + 1)) physicalStart physicalVelocity ⁻¹'
              {cell})) ∧
      MeasurableSet (fineCellFlag a width (⌈d.N k⌉₊ ^ (meshPower + 1)) Good) ∧
      (ρ.restrict G) (fineCellFlag a width (⌈d.N k⌉₊ ^ (meshPower + 1)) Good)ᶜ ≤
        3 * Sl.card * err := by
  have hN2 : (2 : ℝ) ≤ d.N k := hd.1 k
  have hc : 0 < ⌈d.N k⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hpow : ⌈d.N k⌉₊ ^ (meshPower + 1) = ⌈d.N k⌉₊ * ⌈d.N k⌉₊ ^ meshPower := pow_succ' _ _
  have hDc : 1 ≤ ⌈d.N k⌉₊ ^ (meshPower + 1) := Nat.one_le_pow _ _ hc
  refine ⟨?_, exists_fine_cell_certificate_cut hd hp ha q ρ hρ hG hSb hθr hβ hfloor hmem Sl hSl
    hDc ?_⟩
  · calc d.N k ≤ (⌈d.N k⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ ((⌈d.N k⌉₊ ^ (meshPower + 1) : ℕ) : ℝ) := by
          rw [hpow]
          push_cast
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hc))
  · intro l hl
    obtain ⟨raw, g, hraw, hraw0, hrawi, hlaw, hg, hg0, hcell, herr⟩ := hflat l hl
    refine ⟨raw, g, hraw, hraw0, hrawi, hlaw, hg, hg0, ?_, herr⟩
    rw [hpow]
    exact cell_constant_of_finer hc hcell

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
