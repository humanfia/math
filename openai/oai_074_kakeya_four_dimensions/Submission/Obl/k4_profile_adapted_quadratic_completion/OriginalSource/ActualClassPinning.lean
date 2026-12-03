import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassSharePinning
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassReferenceBudget
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ClassFloorBridge
import Submission.Obl.k4_balanced_native_packet_transport.FullnessMass

/-!
# S1 on the actual retained source

A retained source `ρ ≤ q.law` is cut, readably, to the points whose class-query observation is a
good observation of their own label's OLD deep class: share at least `θ` in the unchanged world
law and world density inside the prepared band. Labels are intercept classes `(v, code)`.

* `PreparedDensitySource.exists_class_pinned_cut`: the cut loses at most `K θ`, with `K` the class
  list bound. Every label has a base floor `θ β` of its OLD full geometric class on a measurable
  footprint `Sb l`, and every kept point has its base in its own label's footprint. The band mass is
  zero because the class query depth is a prepared depth.
* `keptClassSource_le`, `ae_keptClassSource_mem`: the kept source of one label is dominated by the
  world weight times the OLD full class, and lives on its footprint.
* `pinned_class_rawMarginal_floor`: in the original plank frame of the label, the normalized
  current is dominated by the OLD native class law, and the class's normalized raw marginal is at
  least `θ β |det D|` along it. This is the `hsource` floor of `physical_cell_certificates`.

No lower density of the cut law is asserted: the floors are those of the OLD class.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4AngularCharge (labelShare)
open Submission.Lib.K4ObservedSourceShares (goodObservations codeFootprint)
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow (incBase measurable_incBase)
open Submission.Lib.K4ChartLifting (Frame)
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart pureMap)
open scoped ENNReal

noncomputable section

theorem observation_fst_eq_incBase (B δ : ℝ) (z : Incidence) :
    (observation B δ z).1 = incBase z := rfl

/-- The inverse Jacobian of a frame's observation map is the clock length times `|det D|`. -/
theorem abs_det_obsMatrix_inv (F : Frame) :
    |F.obsMatrix.det|⁻¹ = |F.q| * |F.D.det| := by
  rw [F.det_obsMatrix, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_mul, abs_inv, abs_inv,
    mul_inv, inv_inv, inv_inv]

/-- The kept source of one label: the slice of the cut law on the label's fragment and code. -/
def keptClassSource {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ρ : Measure (Fin a.n × Incidence)) (G : Set (Fin a.n × Incidence)) (width : ℝ)
    (l : Fin a.n × ℤ) : Measure Incidence :=
  (sourceSlice (ρ.restrict G) l.1).restrict {z | a.interceptCode l.1 width z.1 = l.2}

/-- A kept label source lives on the label's footprint when every kept point does. -/
theorem ae_keptClassSource_mem {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ρ : Measure (Fin a.n × Incidence)) {G : Set (Fin a.n × Incidence)} (hG : MeasurableSet G)
    {Sb : Fin a.n × ℤ → Set Base} (hSb : ∀ l, MeasurableSet (Sb l)) {width : ℝ}
    (hmem : ∀ x ∈ G, incBase x.2 ∈ Sb (x.1, a.interceptCode x.1 width x.2.1))
    (l : Fin a.n × ℤ) :
    ∀ᵐ z ∂keptClassSource a ρ G width l, incBase z ∈ Sb l := by
  have hC : MeasurableSet {z : Incidence | a.interceptCode l.1 width z.1 = l.2} :=
    (measurableSet_singleton l.2).preimage
      ((a.interceptCode_measurable l.1 width).comp measurable_fst)
  unfold keptClassSource
  rw [ae_restrict_iff' hC]
  have hP : MeasurableSet {z : Incidence |
      z ∈ {z : Incidence | a.interceptCode l.1 width z.1 = l.2} → incBase z ∈ Sb l} := by
    have heq : {z : Incidence |
        z ∈ {z : Incidence | a.interceptCode l.1 width z.1 = l.2} → incBase z ∈ Sb l} =
          {z : Incidence | a.interceptCode l.1 width z.1 = l.2}ᶜ ∪ incBase ⁻¹' Sb l := by
      ext z
      simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
      tauto
    rw [heq]
    exact hC.compl.union ((hSb l).preimage measurable_incBase)
  apply sourceSlice_ae (ρ.restrict G) l.1 hP
  filter_upwards [ae_restrict_mem hG] with x hxG hx1 hxC
  have h := hmem x hxG
  rw [hx1] at h
  have hc : a.interceptCode l.1 width x.2.1 = l.2 := hxC
  rw [hc] at h
  exact h

section Actual

variable {d : ProblemData} {S₀ η : ℝ} (hd : d.Valid S₀ η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σp : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin (d.W k) → Set Incidence}
    (ha : a.Valid (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) m s Ξ Mf Df 2 α e H)
    {S τ : ℝ} {R U : Finset ℝ}

include hd in
theorem isFiniteMeasure_incidenceMeasure (w : Fin (d.W k)) :
    IsFiniteMeasure (d.incidenceMeasure k w) :=
  ⟨(Submission.Obl.k4_balanced_native_packet_transport.FullnessMass.incidenceMeasure_univ_le_one
    hd k w).trans_lt ENNReal.one_lt_top⟩

include hp ha in
/-- The slice of a retained source on fragment `v` with intercept code `code` is dominated by the
world weight times the world law on the OLD deep class of the label. Retained points are in `H`,
hence in packets of level at least `j`, hence in their level-`j` ancestors. -/
theorem label_slice_le_oldDeepClass (q : PreparedDensitySource d k p a H m α S τ R U)
    (hHm : ∀ w, MeasurableSet (H w)) {j : ℕ}
    (hH : ∀ w, H w ⊆ ⋃ b ∈ {b : Fin p.C | j ≤ p.lev b ∧ p.world b = w}, p.counted b)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law) (width : ℝ) (l : Fin a.n × ℤ) :
    (sourceSlice ρ l.1).restrict {z | a.interceptCode l.1 width z.1 = l.2} ≤
      ENNReal.ofReal (d.ω k (p.world (a.original l.1))) •
        (d.incidenceMeasure k (p.world (a.original l.1))).restrict
          (oldDeepClass p a j (p.world (a.original l.1)) width l) := by
  set w := p.world (a.original l.1) with hw
  set C := {z : Incidence | a.interceptCode l.1 width z.1 = l.2} with hCdef
  have hC : MeasurableSet C :=
    (measurableSet_singleton l.2).preimage ((a.interceptCode_measurable l.1 width).comp measurable_fst)
  set Sup := a.counted l.1 ∩ H w with hSupdef
  have hSup : MeasurableSet Sup := (ha.counted_measurable _).inter (hHm _)
  have hae : ∀ᵐ z ∂sourceSlice ρ l.1, z ∈ Sup := by
    apply sourceSlice_ae ρ l.1 hSup
    filter_upwards [(Measure.absolutelyContinuous_of_le hρ).ae_le q.supported] with x hx hv
    rw [hv] at hx
    exact hx
  have hdom := ha.sourceSlice_domination ρ (hρ.trans q.dominated) l.1
  rw [← Measure.restrict_eq_self_of_ae_mem hae, Measure.restrict_restrict hC]
  calc (sourceSlice ρ l.1).restrict (C ∩ Sup)
      ≤ (ENNReal.ofReal (d.ω k w) • d.incidenceMeasure k w).restrict (C ∩ Sup) :=
        Measure.restrict_mono subset_rfl hdom
    _ = ENNReal.ofReal (d.ω k w) • (d.incidenceMeasure k w).restrict (C ∩ Sup) :=
        Measure.restrict_smul _ _ _
    _ ≤ _ := by
        apply smul_le_smul_left
        apply Measure.restrict_mono ?_ le_rfl
        rintro z ⟨hzC, hzv, hzH⟩
        refine ⟨⟨hzv, hzC⟩, ?_⟩
        have hz := hH w hzH
        simp only [mem_iUnion, mem_ofPred_eq] at hz
        obtain ⟨b, ⟨hjb, hbw⟩, hzb⟩ := hz
        obtain ⟨hlev, hwa, hsub⟩ := hp.ancestor b j hjb
        simp only [mem_iUnion, mem_ofPred_eq]
        exact ⟨_, ⟨hlev, hwa.trans hbw⟩, hsub hzb⟩

include hd in
/-- At a prepared depth, a retained slice has no mass where the world density leaves its band. -/
theorem label_slice_band_null (q : PreparedDensitySource d k p a H m α S τ R U)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law) {rc : ℝ} (hrc : rc ∈ insert d.L R)
    (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L) (v : Fin a.n) :
    sourceSlice ρ v (observation (d.B k (p.world (a.original v))) (delta (d.N k) rc) ⁻¹'
      {o | d.g k (p.world (a.original v)) rc o < ENNReal.ofReal (d.N k ^ (-d.f rc - τ)) ∨
        ENNReal.ofReal (d.N k ^ (-d.f rc + τ)) < d.g k (p.world (a.original v)) rc o}) = 0 := by
  have hg := hd.2.2.2.2.2.2.2.2.2.1 k (p.world (a.original v)) rc hrc0 hrcL
  have hobs : Measurable (observation (d.B k (p.world (a.original v))) (delta (d.N k) rc)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  have hbad : MeasurableSet {o | d.g k (p.world (a.original v)) rc o <
      ENNReal.ofReal (d.N k ^ (-d.f rc - τ)) ∨
        ENNReal.ofReal (d.N k ^ (-d.f rc + τ)) < d.g k (p.world (a.original v)) rc o} :=
    (measurableSet_lt hg.1 measurable_const).union (measurableSet_lt measurable_const hg.1)
  have hae := sourceSlice_ae ρ v (hobs hbad).compl (P := fun z => z ∈ (observation
    (d.B k (p.world (a.original v))) (delta (d.N k) rc) ⁻¹' {o | d.g k (p.world (a.original v)) rc o <
      ENNReal.ofReal (d.N k ^ (-d.f rc - τ)) ∨
        ENNReal.ofReal (d.N k ^ (-d.f rc + τ)) < d.g k (p.world (a.original v)) rc o})ᶜ) (by
    filter_upwards [(Measure.absolutelyContinuous_of_le hρ).ae_le q.pure] with x hx hv
    have h := hx rc hrc
    rw [hv] at h
    simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, not_or, not_lt]
    exact ⟨h.1, h.2⟩)
  have h0 := ae_iff.mp hae
  simpa only [mem_compl_iff, not_not, Set.ofPred_mem_eq] using h0

section Finite

variable [hfin : ∀ w, IsFiniteMeasure (d.incidenceMeasure k w)]

include hd hp ha in
/-- **One label's cut.** The retained slice of a label loses, when cut to the good observations
of the label's OLD deep class, at most the world weight times the low-share mass of that class. -/
theorem label_cut_le (q : PreparedDensitySource d k p a H m α S τ R U)
    (hHm : ∀ w, MeasurableSet (H w)) {j : ℕ}
    (hH : ∀ w, H w ⊆ ⋃ b ∈ {b : Fin p.C | j ≤ p.lev b ∧ p.world b = w}, p.counted b)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law) {rc : ℝ} (hrc : rc ∈ insert d.L R)
    (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L) (width : ℝ) (θ : ℝ≥0∞) (l : Fin a.n × ℤ) :
    sourceSlice ρ l.1 ({z | a.interceptCode l.1 width z.1 = l.2} ∩
      observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc) ⁻¹'
        (goodObservations (d.incidenceMeasure k (p.world (a.original l.1)))
          (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc))
          (oldDeepClass p a j (p.world (a.original l.1)) width l)
          (d.g k (p.world (a.original l.1)) rc) θ (ENNReal.ofReal (d.N k ^ (-d.f rc - τ)))
          (ENNReal.ofReal (d.N k ^ (-d.f rc + τ))))ᶜ) ≤
      ENNReal.ofReal (d.ω k (p.world (a.original l.1))) *
        d.incidenceMeasure k (p.world (a.original l.1))
          (oldDeepClass p a j (p.world (a.original l.1)) width l ∩
            {z | labelShare (d.incidenceMeasure k (p.world (a.original l.1)))
              (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc))
              (oldDeepClass p a j (p.world (a.original l.1)) width l) z < θ}) := by
  have hobs : Measurable (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  have hg := hd.2.2.2.2.2.2.2.2.2.1 k (p.world (a.original l.1)) rc hrc0 hrcL
  have hF := measurableSet_oldDeepClass hp ha j (p.world (a.original l.1)) width l
  have hC : MeasurableSet {z : Incidence | a.interceptCode l.1 width z.1 = l.2} :=
    (measurableSet_singleton l.2).preimage ((a.interceptCode_measurable l.1 width).comp measurable_fst)
  have hGood := Submission.Lib.K4ObservedSourceShares.measurableSet_goodObservations
    (d.incidenceMeasure k (p.world (a.original l.1)))
    (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc)) _ hF _ hg.1 θ
    (ENNReal.ofReal (d.N k ^ (-d.f rc - τ))) (ENNReal.ofReal (d.N k ^ (-d.f rc + τ)))
  have hcut := current_class_cut_le (d.incidenceMeasure k (p.world (a.original l.1)))
    (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc)) hobs _ hF
    (d.g k (p.world (a.original l.1)) rc) θ (ENNReal.ofReal (d.N k ^ (-d.f rc - τ)))
    (ENNReal.ofReal (d.N k ^ (-d.f rc + τ))) (ENNReal.ofReal (d.ω k (p.world (a.original l.1))))
    _ (label_slice_le_oldDeepClass hp ha q hHm hH ρ hρ width l)
  rw [Measure.restrict_apply (hobs hGood.compl), inter_comm] at hcut
  refine hcut.trans ?_
  have hnull : ((sourceSlice ρ l.1).restrict {z | a.interceptCode l.1 width z.1 = l.2})
      (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc) ⁻¹'
        {o | d.g k (p.world (a.original l.1)) rc o < ENNReal.ofReal (d.N k ^ (-d.f rc - τ)) ∨
          ENNReal.ofReal (d.N k ^ (-d.f rc + τ)) < d.g k (p.world (a.original l.1)) rc o}) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans
      (label_slice_band_null hd q ρ hρ hrc hrc0 hrcL l.1).le) bot_le
  rw [hnull, add_zero]

end Finite

include hd hp ha in
/-- **S1 on the actual retained source.** Retained points lie in packets of level at least `j`
(`hH`), all level-`j` packets are deep with `r_j ≤ r_c` (`hjc`), and the class query depth `r_c` is
a prepared depth. Then the readable cut `G` to good class observations loses at most `K θ`. Every
label `l` has a measurable base footprint `Sb l` on which its OLD full geometric class has base law
at least `θ β`, `β = N^(-f(r_c) - τ)`. Every kept point has its base in its own label's footprint. -/
theorem PreparedDensitySource.exists_class_pinned_cut
    (q : PreparedDensitySource d k p a H m α S τ R U)
    (hHm : ∀ w, MeasurableSet (H w)) {j : ℕ}
    (hH : ∀ w, H w ⊆ ⋃ b ∈ {b : Fin p.C | j ≤ p.lev b ∧ p.world b = w}, p.counted b)
    {rc : ℝ} (hrc : rc ∈ insert d.L R) (hrc0 : 0 ≤ rc) (hrcL : rc ≤ d.L)
    (hjc : ∀ b : Fin p.C, p.lev b = j → p.r j ≤ rc ∧ a.deep (d.N k) d.L α b)
    (hδc4 : delta (d.N k) rc ≤ 4 * delta (d.N k) (p.r a.level))
    (hα : 0 ≤ α) {width : ℝ} (hwid : 0 < width) (K : ℕ)
    (hK : p.κ * d.N k ^ α * (2 * (d.N k ^ α * delta (d.N k) (p.r a.level + e *
      (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log (d.N k))) + d.N k ^ α * delta (d.N k) rc) /
        width + 2) ≤ K)
    (θ : ℝ≥0∞) (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law) :
    ∃ G : Set (Fin a.n × Incidence), MeasurableSet G ∧ ρ Gᶜ ≤ K * θ ∧
      ∃ Sb : Fin a.n × ℤ → Set Base, (∀ l, MeasurableSet (Sb l)) ∧
        (∀ l : Fin a.n × ℤ,
          (θ * ENNReal.ofReal (d.N k ^ (-d.f rc - τ))) • volume.restrict (Sb l) ≤
            (((d.ν k (p.world (a.original l.1))).prod volume).restrict
              (a.geometricInterceptClass l.1 width l.2)).map incBase) ∧
        ∀ x ∈ G, incBase x.2 ∈ Sb (x.1, a.interceptCode x.1 width x.2.1) := by
  classical
  have hfin : ∀ w, IsFiniteMeasure (d.incidenceMeasure k w) :=
    isFiniteMeasure_incidenceMeasure hd
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have hNk : 1 ≤ d.N k := by linarith [hd.1 k]
  obtain ⟨hω0, hω1⟩ :=
    Submission.Obl.k4_balanced_native_packet_transport.FullnessMass.valid_weights hd k
  set β : ℝ≥0∞ := ENNReal.ofReal (d.N k ^ (-d.f rc - τ)) with hβ
  set ce : ℝ≥0∞ := ENNReal.ofReal (d.N k ^ (-d.f rc + τ)) with hce
  let Good : Fin a.n × ℤ → Set Observation := fun l =>
    goodObservations (d.incidenceMeasure k (p.world (a.original l.1)))
      (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc))
      (oldDeepClass p a j (p.world (a.original l.1)) width l)
      (d.g k (p.world (a.original l.1)) rc) θ β ce
  let C : Fin a.n × ℤ → Set Incidence := fun l => {z | a.interceptCode l.1 width z.1 = l.2}
  let G : Set (Fin a.n × Incidence) := ⋃ l : Fin a.n × ℤ, {l.1} ×ˢ
    (C l ∩ observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc) ⁻¹' Good l)
  have hobs : ∀ v : Fin a.n,
      Measurable (observation (d.B k (p.world (a.original v))) (delta (d.N k) rc)) :=
    fun v => Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  have hg : ∀ w, Measurable (d.g k w rc) := fun w =>
    (hd.2.2.2.2.2.2.2.2.2.1 k w rc hrc0 hrcL).1
  have hGood : ∀ l, MeasurableSet (Good l) := fun l =>
    Submission.Lib.K4ObservedSourceShares.measurableSet_goodObservations _ _ _
      (measurableSet_oldDeepClass hp ha j _ width l) _ (hg _) _ _ _
  have hC : ∀ l, MeasurableSet (C l) := fun l =>
    (measurableSet_singleton l.2).preimage
      ((a.interceptCode_measurable l.1 width).comp measurable_fst)
  have hG : MeasurableSet G := MeasurableSet.iUnion fun l =>
    (measurableSet_singleton _).prod ((hC l).inter ((hGood l).preimage (hobs _)))
  refine ⟨G, hG, ?_, fun l => codeFootprint (Good l),
    fun l => Submission.Lib.K4ObservedSourceShares.measurableSet_codeFootprint (hGood l), ?_, ?_⟩
  · have hsub : Gᶜ ⊆ ⋃ l : Fin a.n × ℤ, {l.1} ×ˢ (C l ∩
        observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc) ⁻¹' (Good l)ᶜ) := by
      intro x hx
      refine mem_iUnion.mpr ⟨(x.1, a.interceptCode x.1 width x.2.1), ?_⟩
      refine ⟨mem_singleton _, rfl, ?_⟩
      intro hgood
      exact hx (mem_iUnion.mpr ⟨(x.1, a.interceptCode x.1 width x.2.1), mem_singleton _, rfl,
        hgood⟩)
    calc ρ Gᶜ ≤ ∑' l : Fin a.n × ℤ, ρ ({l.1} ×ˢ (C l ∩
          observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc) ⁻¹' (Good l)ᶜ)) :=
          (measure_mono hsub).trans (measure_iUnion_le _)
      _ = ∑' l : Fin a.n × ℤ, sourceSlice ρ l.1 (C l ∩
          observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc) ⁻¹' (Good l)ᶜ) := by
          congr 1
          funext l
          rw [sourceSlice_apply _ _ ((hC l).inter ((hGood l).compl.preimage (hobs _)))]
      _ ≤ ∑' l : Fin a.n × ℤ, ENNReal.ofReal (d.ω k (p.world (a.original l.1))) *
          d.incidenceMeasure k (p.world (a.original l.1))
            (oldDeepClass p a j (p.world (a.original l.1)) width l ∩
              {z | labelShare (d.incidenceMeasure k (p.world (a.original l.1)))
                (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc))
                (oldDeepClass p a j (p.world (a.original l.1)) width l) z < θ}) :=
          ENNReal.tsum_le_tsum fun l =>
            label_cut_le hd hp ha q hHm hH ρ hρ hrc hrc0 hrcL width θ l
      _ ≤ K * θ := by
          rw [ENNReal.tsum_eq_iSup_sum]
          refine iSup_le fun t => ?_
          rw [← Finset.sum_fiberwise t (fun l => p.world (a.original l.1))]
          calc _ ≤ ∑ w : Fin (d.W k), ENNReal.ofReal (d.ω k w) * (K * θ) := by
                  refine Finset.sum_le_sum fun w _ => ?_
                  have hB : 0 < d.B k w := ((hdata k).2.2.2.1 w).2.1
                  have hjcw : ∀ b : Fin p.C, p.lev b = j → p.world b = w →
                      p.r (p.lev b) ≤ rc ∧ a.deep (d.N k) d.L α b := by
                    intro b hb _
                    rw [hb]
                    exact hjc b hb
                  have hshare := world_class_share_pruning hp ha hNk hα j w hB hjcw hδc4 hwid
                    (t.filter fun l => p.world (a.original l.1) = w)
                    (fun l hl => (Finset.mem_filter.mp hl).2) (d.incidenceMeasure k w) K hK θ
                  rw [Finset.sum_coe_sort (t.filter fun l => p.world (a.original l.1) = w)
                    (fun l => d.incidenceMeasure k w (oldDeepClass p a j w width l ∩
                      {z | labelShare (d.incidenceMeasure k w)
                        (observation (d.B k w) (delta (d.N k) rc))
                        (oldDeepClass p a j w width l) z < θ}))] at hshare
                  have hμ1 : d.incidenceMeasure k w univ ≤ 1 :=
                    Submission.Obl.k4_balanced_native_packet_transport.FullnessMass.incidenceMeasure_univ_le_one
                      hd k w
                  calc _ = ∑ l ∈ t.filter (fun l => p.world (a.original l.1) = w),
                        ENNReal.ofReal (d.ω k w) * d.incidenceMeasure k w
                          (oldDeepClass p a j w width l ∩
                            {z | labelShare (d.incidenceMeasure k w)
                              (observation (d.B k w) (delta (d.N k) rc))
                              (oldDeepClass p a j w width l) z < θ}) := by
                        refine Finset.sum_congr rfl fun l hl => ?_
                        rw [(Finset.mem_filter.mp hl).2]
                    _ = ENNReal.ofReal (d.ω k w) * ∑ l ∈ t.filter
                          (fun l => p.world (a.original l.1) = w),
                        d.incidenceMeasure k w (oldDeepClass p a j w width l ∩
                          {z | labelShare (d.incidenceMeasure k w)
                            (observation (d.B k w) (delta (d.N k) rc))
                            (oldDeepClass p a j w width l) z < θ}) :=
                        (Finset.mul_sum _ _ _).symm
                    _ ≤ ENNReal.ofReal (d.ω k w) * (K * θ * d.incidenceMeasure k w univ) :=
                        mul_le_mul' le_rfl hshare
                    _ ≤ ENNReal.ofReal (d.ω k w) * (K * θ) :=
                        mul_le_mul' le_rfl (mul_le_of_le_one_right' hμ1)
            _ = K * θ := by
                  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hω0 w), hω1,
                    ENNReal.ofReal_one, one_mul]
  · intro l
    have hlaw : (d.incidenceMeasure k (p.world (a.original l.1))).map
        (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc)) =
          (volume.prod Measure.count).withDensity (d.g k (p.world (a.original l.1)) rc) :=
      (hd.2.2.2.2.2.2.2.2.2.1 k (p.world (a.original l.1)) rc hrc0 hrcL).2
    have h := old_class_base_lower (d.incidenceMeasure k (p.world (a.original l.1)))
      (observation (d.B k (p.world (a.original l.1))) (delta (d.N k) rc)) (hobs _)
      (oldDeepClass p a j (p.world (a.original l.1)) width l)
      (measurableSet_oldDeepClass hp ha j _ width l) (d.g k (p.world (a.original l.1)) rc)
      (hg _) hlaw θ β ce
    refine h.trans (Measure.map_mono (Measure.restrict_mono ?_ Measure.restrict_le_self)
      measurable_incBase)
    rintro z ⟨⟨⟨hzv, hzc⟩, _⟩, _⟩
    exact ⟨hzv, hzc⟩
  · intro x hx
    rcases mem_iUnion.mp hx with ⟨⟨v, c⟩, hx1, hxC, hxG⟩
    have hv : x.1 = v := hx1
    have hc : a.interceptCode v width x.2.1 = c := hxC
    have hl : (x.1, a.interceptCode x.1 width x.2.1) = (v, c) := by rw [hv, hc]
    rw [hl]
    exact mem_iUnion.mpr ⟨_, hxG⟩

/-- A kept label source is dominated by its world weight times the OLD full geometric class. -/
theorem keptClassSource_le (q : PreparedDensitySource d k p a H m α S τ R U)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law) (G : Set (Fin a.n × Incidence))
    (width : ℝ) (l : Fin a.n × ℤ) :
    keptClassSource a ρ G width l ≤ ENNReal.ofReal (d.ω k (p.world (a.original l.1))) •
      ((d.ν k (p.world (a.original l.1))).prod volume).restrict
        (a.geometricInterceptClass l.1 width l.2) := by
  have hC : MeasurableSet {z : Incidence | a.interceptCode l.1 width z.1 = l.2} :=
    (measurableSet_singleton l.2).preimage
      ((a.interceptCode_measurable l.1 width).comp measurable_fst)
  have h1 : sourceSlice (ρ.restrict G) l.1 ≤
      sourceSlice (a.originalSourceLaw (d.ω k) (d.ν k) H) l.1 :=
    sourceSlice_mono (Measure.restrict_le_self.trans (hρ.trans q.dominated)) l.1
  rw [a.originalSourceLaw_slice] at h1
  unfold keptClassSource
  calc _ ≤ (ENNReal.ofReal (d.ω k (p.world (a.original l.1))) •
        ((d.ν k (p.world (a.original l.1))).prod volume).restrict
          (a.counted l.1 ∩ H (p.world (a.original l.1)))).restrict
            {z | a.interceptCode l.1 width z.1 = l.2} :=
        Measure.restrict_mono subset_rfl h1
    _ = ENNReal.ofReal (d.ω k (p.world (a.original l.1))) •
        (((d.ν k (p.world (a.original l.1))).prod volume).restrict
          (a.counted l.1 ∩ H (p.world (a.original l.1)))).restrict
            {z | a.interceptCode l.1 width z.1 = l.2} :=
        Measure.restrict_smul _ _ _
    _ ≤ _ := by
        apply smul_le_smul_left
        rw [Measure.restrict_restrict hC]
        apply Measure.restrict_mono ?_ le_rfl
        rintro z ⟨hzc, hzv, _⟩
        exact ⟨hzv, hzc⟩

include hd hp ha in
/-- **Normalized floor of a pinned class.** In the original plank frame `F` of the label's
fragment, a current class source `src`, dominated by `C` times the OLD full class and living on the
label's footprint, maps to a normalized current dominated by `C q` times the OLD native class law.
Along it the class's normalized raw marginal is at least `θ β |det D|`: the `hsource` floor of
`physical_cell_certificates`. -/
theorem pinned_class_rawMarginal_floor (v : Fin a.n) (width : ℝ) (code : ℤ)
    {Sb : Set Base} (hSb : MeasurableSet Sb) {θr β : ℝ} (hθr : 0 ≤ θr) (hβ : 0 ≤ β)
    (hlow : (ENNReal.ofReal θr * ENNReal.ofReal β) • volume.restrict Sb ≤
      (((d.ν k (p.world (a.original v))).prod volume).restrict
        (a.geometricInterceptClass v width code)).map incBase)
    {raw : Raw → ℝ} (hraw : Measurable raw) (hrawi : Integrable raw volume)
    (hraw0 : ∀ x, 0 ≤ raw x)
    (hlaw : (a.oldNativeClassLaw (d.ν k) width (v, code)).map rawChart =
      volume.withDensity (fun x => ENNReal.ofReal (raw x)))
    (src : Measure Incidence) {C : ℝ≥0∞}
    (hsrc : src ≤ C • ((d.ν k (p.world (a.original v))).prod volume).restrict
      (a.geometricInterceptClass v width code))
    (hsrcS : ∀ᵐ z ∂src, incBase z ∈ Sb) :
    src.map (originalPlankFrame p (a.original v)).normInc ≤
        (C * ENNReal.ofReal (originalPlankFrame p (a.original v)).q) •
          a.oldNativeClassLaw (d.ν k) width (v, code) ∧
      ∀ᵐ y ∂src.map (originalPlankFrame p (a.original v)).normInc,
        θr * β * |(originalPlankFrame p (a.original v)).D.det| ≤
          Narrow.rawClassMarginal 0 1 raw (pureMap 0 1 y) := by
  set F := originalPlankFrame p (a.original v) with hFdef
  obtain ⟨M, D, hdata⟩ := hd.2.2.2.2.2.2.2.2.1
  have : IsProbabilityMeasure (d.ν k (p.world (a.original v))) := ((hdata k).2.2.2.1 _).1
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hκ : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  have hq : 0 < F.q := originalClockLength_pos p (a.original v)
  have hD : IsUnit F.D.det := by
    apply isUnit_iff_ne_zero.mpr
    change (((4 * p.κ) • p.frame (a.original v)).det) ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hκ.ne') (hp.chart _).1
  have hclock : F.t₀ = (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level := by
    change (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original v)) = _
    rw [hv.1]
  have hqc : F.q = a.clockLength := by
    change ((2 : ℝ) ^ p.T (p.lev (a.original v)))⁻¹ = ((2 : ℝ) ^ p.T a.level)⁻¹
    rw [hv.1]
  have hsub : ∀ z ∈ a.geometricInterceptClass v width code,
      z.1 ∈ a.assigned v ∧ z.2 ∈ Icc F.t₀ (F.t₀ + F.q) := by
    intro z hz
    have hs := hv.2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1
    refine ⟨hs.2.1, ?_⟩
    rw [hclock, hqc]
    convert hs.2.2.1 using 1 <;> dsimp [AtlasData.clockLength] <;> ring
  have hold : ENNReal.ofReal F.q • a.oldNativeClassLaw (d.ν k) width (v, code) =
      (((d.ν k (p.world (a.original v))).prod volume).restrict
        (a.geometricInterceptClass v width code)).map F.normInc :=
    frame_original_incidence_law F hq hD (d.ν k (p.world (a.original v)))
      (ha.assigned_measurable v) (ha.geometricInterceptClass_measurable v width code) hsub
  have hcur : src.map F.normInc ≤
      (C * ENNReal.ofReal F.q) • a.oldNativeClassLaw (d.ν k) width (v, code) := by
    calc src.map F.normInc ≤ (C • ((d.ν k (p.world (a.original v))).prod volume).restrict
          (a.geometricInterceptClass v width code)).map F.normInc :=
          Measure.map_mono hsrc F.measurable_normInc
      _ = C • ((((d.ν k (p.world (a.original v))).prod volume).restrict
          (a.geometricInterceptClass v width code)).map F.normInc) :=
          Measure.map_smul C F.measurable_normInc.aemeasurable
      _ = (C * ENNReal.ofReal F.q) • a.oldNativeClassLaw (d.ν k) width (v, code) := by
          rw [← hold, smul_smul]
  refine ⟨hcur, ?_⟩
  have hcurS : ∀ᵐ y ∂src.map F.normInc, incBase y ∈ F.obsBaseInv ⁻¹' Sb := by
    rw [ae_map_iff F.measurable_normInc.aemeasurable
      ((F.measurable_obsBaseInv hSb).preimage measurable_incBase)]
    filter_upwards [hsrcS] with z hz
    rw [mem_preimage, Narrow.incBase_normInc F hq.ne' z, F.obsBaseInv_obsBase hq.ne' hD]
    exact hz
  have hφ : ENNReal.ofReal (θr * β * |F.D.det|) ≤
      ENNReal.ofReal θr * ENNReal.ofReal β * ENNReal.ofReal (|F.obsMatrix.det|⁻¹) /
        ENNReal.ofReal F.q := by
    rw [abs_det_obsMatrix_inv, abs_of_pos hq, ENNReal.ofReal_mul hq.le,
      show ENNReal.ofReal θr * ENNReal.ofReal β * (ENNReal.ofReal F.q * ENNReal.ofReal |F.D.det|) =
        ENNReal.ofReal θr * ENNReal.ofReal β * ENNReal.ofReal |F.D.det| * ENNReal.ofReal F.q by
          ring,
      ENNReal.mul_div_cancel_right (by simpa using hq) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hθr]
  exact Narrow.current_rawClassMarginal_floor F hq hD _ _ hold hraw hrawi hraw0 hlaw hSb _ hlow
    (src.map F.normInc) _ hcur hcurS hφ

include hd hp ha in
/-- **The kept source of a label, normalized.** With the outputs of
`PreparedDensitySource.exists_class_pinned_cut` at `θ = ofReal θr`, the kept source of label `l`,
moved to the original plank frame of its fragment, is dominated by `ω q` times the OLD native class
law, and the class's normalized raw marginal is at least `θr β |det D|` along it. -/
theorem kept_class_rawMarginal_floor (q : PreparedDensitySource d k p a H m α S τ R U)
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ q.law) {G : Set (Fin a.n × Incidence)}
    (hG : MeasurableSet G) {Sb : Fin a.n × ℤ → Set Base} (hSb : ∀ l, MeasurableSet (Sb l))
    {width θr β : ℝ} (hθr : 0 ≤ θr) (hβ : 0 ≤ β)
    (hfloor : ∀ l : Fin a.n × ℤ, (ENNReal.ofReal θr * ENNReal.ofReal β) • volume.restrict (Sb l) ≤
      (((d.ν k (p.world (a.original l.1))).prod volume).restrict
        (a.geometricInterceptClass l.1 width l.2)).map incBase)
    (hmem : ∀ x ∈ G, incBase x.2 ∈ Sb (x.1, a.interceptCode x.1 width x.2.1))
    (l : Fin a.n × ℤ) {raw : Raw → ℝ} (hraw : Measurable raw) (hrawi : Integrable raw volume)
    (hraw0 : ∀ x, 0 ≤ raw x)
    (hlaw : (a.oldNativeClassLaw (d.ν k) width l).map rawChart =
      volume.withDensity (fun x => ENNReal.ofReal (raw x))) :
    (keptClassSource a ρ G width l).map (originalPlankFrame p (a.original l.1)).normInc ≤
        (ENNReal.ofReal (d.ω k (p.world (a.original l.1))) *
          ENNReal.ofReal (originalPlankFrame p (a.original l.1)).q) •
          a.oldNativeClassLaw (d.ν k) width l ∧
      ∀ᵐ y ∂(keptClassSource a ρ G width l).map (originalPlankFrame p (a.original l.1)).normInc,
        θr * β * |(originalPlankFrame p (a.original l.1)).D.det| ≤
          Narrow.rawClassMarginal 0 1 raw (pureMap 0 1 y) :=
  pinned_class_rawMarginal_floor hd hp ha l.1 width l.2 (hSb l) hθr hβ (hfloor l) hraw hrawi
    hraw0 hlaw _ (keptClassSource_le q ρ hρ G width l)
    (ae_keptClassSource_mem a ρ hG hSb hmem l)

end Actual

/-- Points of terminal packets lie in packets of every lower level, through their ancestors. -/
theorem terminal_subset_levels {W m : ℕ} {p : OriginalPath W} {H : Fin W → Set Incidence}
    (hH : ∀ w, H w ⊆ {z | ∃ b : Fin p.C, p.lev b = m - 1 ∧ p.world b = w ∧ z ∈ p.counted b})
    {j : ℕ} (hj : j ≤ m - 1) (w : Fin W) :
    H w ⊆ ⋃ b ∈ {b : Fin p.C | j ≤ p.lev b ∧ p.world b = w}, p.counted b := by
  intro z hz
  obtain ⟨b, hb, hbw, hzb⟩ := hH w hz
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨b, ⟨hb ▸ hj, hbw⟩, hzb⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
