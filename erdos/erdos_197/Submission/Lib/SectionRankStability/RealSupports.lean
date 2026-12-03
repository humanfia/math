-- Adapted from: here:o009
import Mathlib

noncomputable section

namespace Submission.Lib.SectionRankStability

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

private abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

def overlap (A B : Set ℝ) (a : ℝ) := B ∩ (fun y : ℝ ↦ 2*y-a) ⁻¹' A

/-- Positive overlap of two reference sites persists when the reflected endpoint moves.
A compact part of the original overlap is enough, even for unbounded supports. -/
theorem isOpen_pos_overlap {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    IsOpen {a | 0 < volume (overlap A B a)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨K, hK, hc, hpos⟩ := (hB.inter (hA.preimage (by fun_prop :
    Measurable (fun y : ℝ ↦ 2*y-a)))).exists_lt_isCompact (show 0 < volume (overlap A B a) from ha)
  let shift (b : ℝ) : C(ℝ, ℝ) := ⟨fun x ↦ x+(a-b)/2, by fun_prop⟩
  have hshift : Continuous shift := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × ℝ ↦ z.2+(a-z.1)/2)
    fun_prop
  have hpres (b : ℝ) : MeasurePreserving (shift b) volume volume :=
    measurePreserving_add_right _ _
  have hlim := tendsto_measure_symmDiff_preimage_nhds_zero (hshift.tendsto a)
    (Eventually.of_forall hpres) (hpres a) hc.measurableSet.nullMeasurableSet (hc.measure_ne_top)
  have hid : (shift a) ⁻¹' K = K := by ext x; simp [shift]
  rw [hid] at hlim
  filter_upwards [hlim.eventually_lt_const hpos] with b hb
  apply pos_iff_ne_zero.mpr
  intro hz
  have hsubset : K ⊆ overlap A B b ∪ (((shift b) ⁻¹' K) ∆ K) := by
    intro x hx
    by_cases hxb : shift b x ∈ K
    · refine Or.inl ⟨(hK hx).1, ?_⟩
      have hmem := (hK hxb).2
      change 2*(x+(a-b)/2)-a ∈ A at hmem
      rwa [show 2*(x+(a-b)/2)-a = 2*x-b by ring] at hmem
    · exact Or.inr (Or.inr ⟨hx, hxb⟩)
  have hle := (measure_mono (μ := (volume : Measure ℝ)) hsubset).trans (measure_union_le _ _)
  rw [hz, zero_add] at hle
  exact hb.not_ge hle

def realSupport (A : Set ℝ) := ((volume : Measure ℝ).restrict A).support

private theorem swap_endpoints {A B C : Set ℝ}
    (h : ∀ᵐ z ∂plane, z.1 ∈ A → z.2 ∈ B → 2*z.2-z.1 ∉ C) :
    ∀ᵐ z ∂plane, z.1 ∈ C → z.2 ∈ B → 2*z.2-z.1 ∉ A := by
  let s (z : ℝ × ℝ) := (z.1, 2*z.1-z.2)
  have hs : MeasurePreserving s plane plane :=
    (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun y x : ℝ ↦ 2*y-x)
      (by fun_prop) (Eventually.of_forall fun y ↦ (Measure.measurePreserving_sub_left volume (2*y)).map_eq)
  have hswap : MeasurePreserving Prod.swap plane plane := Measure.measurePreserving_swap
  filter_upwards [(hswap.comp (hs.comp hswap)).quasiMeasurePreserving.ae h] with z hz hC hB hA
  have hne := hz hA hB
  change 2*z.2-(2*z.2-z.1) ∉ C at hne
  exact hne ((show 2*z.2-(2*z.2-z.1) = z.1 by ring).symm ▸ hC)

/-- If triples from A, B, C are forbidden, their endpoint overlap misses the
essential support of C. -/
theorem overlap_null_on_support {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C)
    (h : ∀ᵐ z ∂plane, z.1 ∈ A → z.2 ∈ B → 2*z.2-z.1 ∉ C) :
    ∀ x ∈ realSupport C, volume (overlap A B x) = 0 := by
  let O := {a | 0 < volume (overlap A B a)}
  have hO : IsOpen O := isOpen_pos_overlap hA hB
  have hae : ∀ᵐ x ∂volume, x ∈ C → x ∉ O := by
    filter_upwards [Measure.ae_ae_of_ae_prod (swap_endpoints h)] with x hx hc
    have hnull : volume (overlap A B x) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hx.mono fun _ hy hm ↦ hy hc hm.1 hm.2)
    exact (not_lt.mpr hnull.le)
  have hnone : (volume.restrict C) O = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr ((ae_restrict_iff' hC).mpr hae)
  intro x hx
  apply not_ne_iff.mp
  intro hn
  have hp := (Measure.mem_support_iff_forall _).mp hx O (hO.mem_nhds (pos_iff_ne_zero.mpr hn))
  exact hp.ne' hnone

theorem reflect_notMem_interior_support {A B C : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : ∀ᵐ z ∂plane, z.1 ∈ A → z.2 ∈ B → 2*z.2-z.1 ∉ C)
    {x y : ℝ} (hx : x ∈ realSupport A) (hy : y ∈ realSupport B) :
    2*y-x ∉ interior (realSupport C) := by
  let V := interior (realSupport C)
  have hno (z : ℝ) (hz : z ∈ V) : volume (overlap A B z) = 0 :=
    overlap_null_on_support hA hB hC h z (interior_subset hz)
  have hv : ∀ᵐ z ∂plane, z.1 ∈ V → z.2 ∈ B → 2*z.2-z.1 ∉ A := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · refine Eventually.of_forall fun a ↦ ?_
      by_cases ha : a ∈ V
      · exact (measure_eq_zero_iff_ae_notMem.mp (hno a ha)).mono fun _ hp _ hmid hlast ↦ hp ⟨hmid, hlast⟩
      · exact .of_forall fun _ hz ↦ (ha hz).elim
    · exact (measurable_fst isOpen_interior.measurableSet).imp ((measurable_snd hB).imp
        ((hA.preimage (by fun_prop : Measurable fun z : ℝ × ℝ ↦ 2*z.2-z.1)).compl))
  let W := (fun z : ℝ × ℝ ↦ 2*z.2-z.1) ⁻¹' V
  have hW : IsOpen W := isOpen_interior.preimage (by fun_prop)
  have hzero : ((volume.restrict A).prod (volume.restrict B)) W = 0 := by
    rw [Measure.prod_restrict, measure_eq_zero_iff_ae_notMem, ae_restrict_iff' (hA.prod hB)]
    exact (swap_endpoints hv).mono fun _ hh hu ↦ hh hu.1 hu.2
  intro hxy
  obtain ⟨U, hUx, T, hTy, hUT⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds (x := (x,y)) hxy)
  have hpos := ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp hx U hUx).ne'
    ((Measure.mem_support_iff_forall _).mp hy T hTy).ne'
  rw [← Measure.prod_prod] at hpos
  exact hpos.ne' (measure_mono_null hUT hzero)

/-- Positive overlap at a doubled pair of reference sites excludes all
disagreeing ranks on a rational band starting at zero. -/
theorem exists_initial_band_of_doubled_overlap {A B bad : Set ℝ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hbad : MeasurableSet bad)
    (hpos : 0 < volume (overlap A B 0))
    (href : ∀ᵐ z ∂plane, z.1 ∈ A → z.2 ∈ B → 2*z.2-z.1 ∉ bad) :
    ∃ b : ℚ, 0 < b ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 (b : ℝ)), x ∉ bad := by
  have hzero : (0 : ℝ) ∉ realSupport bad :=
    fun hz ↦ hpos.ne' (overlap_null_on_support hA hB hbad href 0 hz)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (show IsOpen (realSupport bad)ᶜ from
    Measure.isClosed_support.isOpen_compl) 0 hzero
  obtain ⟨b, hb, hbr⟩ := exists_rat_btwn hr
  have hgeneric : ∀ᵐ x ∂volume, x ∈ bad → x ∈ realSupport bad :=
    (ae_restrict_iff' hbad).mp Measure.support_mem_ae
  refine ⟨b, by exact_mod_cast hb, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  filter_upwards [hgeneric] with x hx hxI hxBad
  apply hball (a := x) _ (hx hxBad)
  simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hxI.1] using hxI.2.trans hbr

/-- In a densely supported interval, a positive rank level whose tied pairs
cannot reflect into other ranks occupies the entire supported colour. -/
theorem disjoint_support_of_tied_reflection {P Q I : Set ℝ}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hI : IsOpen I) (hord : I.OrdConnected)
    (hcover : I ⊆ realSupport P ∪ realSupport Q) (hpos : (I ∩ realSupport P).Nonempty)
    (href : ∀ᵐ z ∂plane, z.1 ∈ P → z.2 ∈ P → 2*z.2-z.1 ∉ Q) :
    Disjoint I (realSupport Q) := by
  obtain ⟨x, hxI, hxP⟩ := hpos
  have hmissing : ¬ I ⊆ realSupport Q := by
    intro hfull
    have hnot := reflect_notMem_interior_support hP hP hQ href hxP hxP
    rw [show 2*x-x = x by ring] at hnot
    exact hnot (interior_maximal hfull hI hxI)
  obtain ⟨c, hcI, hcQ⟩ := not_subset.mp hmissing
  have hclosed : IsClosed (realSupport Q) := Measure.isClosed_support
  have hopen : IsOpen (I \ realSupport Q) := hI.sdiff hclosed
  have hinside : I \ realSupport Q ⊆ interior (realSupport P) :=
    interior_maximal (fun a ha ↦ (hcover ha.1).resolve_right ha.2) hopen
  apply Set.disjoint_left.mpr
  intro d hdI hdQ
  let K := uIcc c d ∩ realSupport Q
  have hK : IsCompact K := isCompact_uIcc.inter_right hclosed
  have hne : K.Nonempty := ⟨d, right_mem_uIcc, hdQ⟩
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn hne
    (show ContinuousOn (fun z : ℝ ↦ |z-c|) K by fun_prop)
  have hbc : b ≠ c := fun he ↦ hcQ (he ▸ hb.2)
  let y := (b+c)/2
  have hyseg : y ∈ uIcc c b := by
    rcases le_total c b with hcb | hcb
    · rw [uIcc_of_le hcb]
      constructor <;> dsimp [y] <;> linarith
    · rw [uIcc_of_ge hcb]
      constructor <;> dsimp [y] <;> linarith
  have hyK : y ∈ uIcc c d := uIcc_subset_uIcc left_mem_uIcc hb.1 hyseg
  have hyI := hord.uIcc_subset hcI hdI hyK
  have hyQ : y ∉ realSupport Q := by
    intro hy
    have hle := hmin (show y ∈ K from ⟨hyK, hy⟩)
    change |b-c| ≤ |y-c| at hle
    rw [show y-c = (b-c)/2 by dsimp [y]; ring, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hle
    linarith [abs_pos.mpr (sub_ne_zero.mpr hbc)]
  have hnot := reflect_notMem_interior_support hQ hP hP (swap_endpoints href) hb.2
    (interior_subset (hinside ⟨hyI, hyQ⟩))
  rw [show 2*y-b = c by dsimp [y]; ring] at hnot
  exact hnot (hinside ⟨hcI, hcQ⟩)

/-- A countably valued rank with the adjacent-tie rule is constant on its
colour support in every nonempty open interval where that support is dense. -/
theorem constant_rank_on_dense_interval {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S I : Set ℝ} {f : ℝ → α} {D : Set α}
    (hS : MeasurableSet S) (hf : Measurable f) (hD : D.Countable)
    (hI : IsOpen I) (hord : I.OrdConnected) (hne : I.Nonempty) (hdense : I ⊆ realSupport S)
    (hvalues : ∀ᵐ x ∂volume, x ∈ I → x ∈ S → f x ∈ D)
    (href : ∀ᵐ z ∂plane, z.1 ∈ S → z.2 ∈ S → 2*z.2-z.1 ∈ S →
      f z.1 = f z.2 → f (2*z.2-z.1) = f z.1) :
    ∃ a ∈ D, ∀ᵐ x ∂volume.restrict I, x ∈ S → f x = a := by
  let L (a : α) := S ∩ f ⁻¹' {a}
  have hL (a : α) : MeasurableSet (L a) := hS.inter (hf (measurableSet_singleton a))
  obtain ⟨x, hx⟩ := hne
  have hmass := (Measure.mem_support_iff_forall _).mp (hdense hx) I (hI.mem_nhds hx)
  obtain ⟨a, ha, hpos⟩ : ∃ a ∈ D, (volume.restrict (L a)) I ≠ 0 := by
    by_contra! hall
    have hnone : ∀ᵐ x ∂(volume : Measure ℝ), ∀ a ∈ D, x ∉ I ∩ L a := by
      refine (ae_ball_iff hD).mpr fun a ha ↦ measure_eq_zero_iff_ae_notMem.mp ?_
      simpa only [Measure.restrict_apply hI.measurableSet] using hall a ha
    apply hmass.ne'
    rw [Measure.restrict_apply hI.measurableSet]
    exact measure_eq_zero_iff_ae_notMem.mpr ((hvalues.and hnone).mono fun x hp hh ↦
      hp.2 (f x) (hp.1 hh.1 hh.2) ⟨hh.1, hh.2, rfl⟩)
  let Q := S \ L a
  have hQ : MeasurableSet Q := hS.diff (hL a)
  have hunion : L a ∪ Q = S := by
    ext t
    by_cases hs : t ∈ S <;> simp [L, Q, hs]
  have hsupp : realSupport S = realSupport (L a) ∪ realSupport Q := by
    have hd : Disjoint (L a) Q := disjoint_sdiff_right
    change (volume.restrict S).support = (volume.restrict (L a)).support ∪ (volume.restrict Q).support
    conv_lhs => rw [← hunion, Measure.restrict_union hd hQ, Measure.support_add]
  have hdisj := disjoint_support_of_tied_reflection (hL a) hQ hI hord (hsupp ▸ hdense)
    (Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.mpr hpos)) (by
      filter_upwards [href] with z hz h₁ h₂ h₃
      exact h₃.2 ⟨h₃.1, (hz h₁.1 h₂.1 h₃.1 (h₁.2.trans h₂.2.symm)).trans h₁.2⟩)
  have ht : ∀ᵐ x ∂volume, x ∈ Q → x ∈ realSupport Q :=
    (ae_restrict_iff' hQ).mp Measure.support_mem_ae
  refine ⟨a, ha, (ae_restrict_iff' hI.measurableSet).mpr ?_⟩
  filter_upwards [ht] with t ht htI htS
  by_contra! hr
  exact disjoint_left.mp hdisj htI (ht ⟨htS, fun hh ↦ hr hh.2⟩)

end Submission.Lib.SectionRankStability
