import Submission.Obl.E197__full_phases_linked_at_origin.Compactness
import Submission.Lib.SectionRankStability.RealSupports

namespace Submission.Obl.E197__full_phases_linked_at_origin

open Set MeasureTheory Filter Submission.Lib.SectionRankStability
open scoped Topology ENNReal
noncomputable section

abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

theorem linear_pair_qmp (a b c d : ℝ) (h : a*d-b*c ≠ 0) :
    QuasiMeasurePreserving (fun p : ℝ × ℝ ↦ (a*p.1+b*p.2,c*p.1+d*p.2)) plane plane := by
  let f := (a • LinearMap.fst ℝ ℝ ℝ + b • LinearMap.snd ℝ ℝ ℝ).prod
    (c • LinearMap.fst ℝ ℝ ℝ + d • LinearMap.snd ℝ ℝ ℝ)
  apply (Measure.LinearMap.quasiMeasurePreserving plane f ?_).congr
    (Eventually.of_forall fun _ ↦ rfl)
  intro hz
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz (LinearMap.ker_eq_bot.mpr ?_)
  intro p q hpq
  change (a*p.1+b*p.2,c*p.1+d*p.2) = (a*q.1+b*q.2,c*q.1+d*q.2) at hpq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hpq
  apply Prod.ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*d-b*c)*(p.1-q.1) = 0 by linear_combination d*h₁-b*h₂)).resolve_left h
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a*d-b*c)*(p.2-q.2) = 0 by linear_combination a*h₂-c*h₁)).resolve_left h

def TieRule (S : Set ℝ) (f : ℝ → ℝ) :=
  ∀ᵐ p ∂plane, p.1 ∈ S → p.2 ∈ S → 2*p.2-p.1 ∈ S →
    (f p.1 = f p.2 ↔ f p.2 = f (2*p.2-p.1))

private theorem support_generic {S : Set ℝ} (hS : MeasurableSet S) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S → x ∈ realSupport S :=
  (ae_restrict_iff' hS).mp Measure.support_mem_ae

private theorem disjoint_support_of_ae {U S : Set ℝ} (hU : IsOpen U) (hS : MeasurableSet S)
    (hn : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ U → x ∉ S) : Disjoint U (realSupport S) := by
  apply disjoint_left.mpr
  apply Measure.subset_compl_support_of_isOpen hU
  rw [measure_eq_zero_iff_ae_notMem, ae_restrict_iff' hS]
  exact hn.mono fun _ h hs hu ↦ h hu hs

private theorem support_contains_open {U S : Set ℝ} (hU : IsOpen U) (hS : MeasurableSet S)
    (h : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ U → x ∈ S) : U ⊆ realSupport S := by
  have hopen : IsOpen (U \ realSupport S) := hU.sdiff Measure.isClosed_support
  have hnull : volume (U \ realSupport S) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((h.and (support_generic hS)).mono fun _ hx hm ↦ hm.2 (hx.2 (hx.1 hm.1)))
  exact fun x hx ↦ not_not.mp fun hn ↦ (hopen.measure_pos volume ⟨x,hx,hn⟩).ne' hnull

private theorem support_cover {A B C : Set ℝ} (h : A ⊆ B ∪ C) :
    realSupport A ⊆ realSupport B ∪ realSupport C := by
  change (volume.restrict A).support ⊆ (volume.restrict B).support ∪ (volume.restrict C).support
  rw [← Measure.support_add]
  exact Measure.support_mono ((Measure.restrict_mono h le_rfl).trans (Measure.restrict_union_le B C))

private theorem support_pair_avoids {A B U : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hU : IsOpen U) {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hr : ∀ᵐ z ∂plane, z.1 ∈ A → z.2 ∈ B → f z ∉ U)
    {x y : ℝ} (hx : x ∈ realSupport A) (hy : y ∈ realSupport B) : f (x,y) ∉ U := by
  intro hxy
  have hnull : ((volume.restrict A).prod (volume.restrict B)) (f ⁻¹' U) = 0 := by
    rw [Measure.prod_restrict,measure_eq_zero_iff_ae_notMem,ae_restrict_iff' (hA.prod hB)]
    exact hr.mono fun z hz h ↦ hz h.1 h.2
  obtain ⟨V,hV,W,hW,hin⟩ := mem_nhds_prod_iff.mp ((hU.preimage hf).mem_nhds hxy)
  have hv := (Measure.mem_support_iff_forall _).mp hx V hV
  have hw := (Measure.mem_support_iff_forall _).mp hy W hW
  have := ENNReal.mul_pos hv.ne' hw.ne'
  rw [← Measure.prod_prod] at this
  exact this.ne' (measure_mono_null hin hnull)

/-- Two real sections whose tested supports cover the positive line cannot both
have competing ranks in every initial interval. -/
theorem linked_real_sections (S : Bool → Set ℝ) (f : Bool → ℝ → ℝ)
    (hS : ∀ i, MeasurableSet (S i)) (hf : ∀ i, Measurable (f i))
    (hcover : ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ∈ S false ∪ S true)
    (htie : ∀ i, TieRule (S i) (f i))
    (hatom : ∀ i, ∃ A : Set ℝ, A.Countable ∧ ∀ᵐ x ∂volume, x ∈ S i → f i x ∈ A) :
    ∃ i b r, 0 < b ∧ ∀ᵐ x ∂volume.restrict (Ioo 0 b), x ∈ S i → f i x = r := by
  let good i r := S i ∩ (f i) ⁻¹' {r}
  let bad i r := S i ∩ ((f i) ⁻¹' {r})ᶜ
  have hg i r : MeasurableSet (good i r) := (hS i).inter (hf i (measurableSet_singleton r))
  have hb i r : MeasurableSet (bad i r) := (hS i).inter (hf i (measurableSet_singleton r)).compl
  have hsplit i r : realSupport (S i) ⊆ realSupport (good i r) ∪ realSupport (bad i r) :=
    support_cover fun x hx ↦ by by_cases he : f i x = r
                                · exact Or.inl ⟨hx,he⟩
                                · exact Or.inr ⟨hx,he⟩
  have hsc : Ioi (0:ℝ) ⊆ realSupport (S false) ∪ realSupport (S true) :=
    (support_contains_open (isOpen_Ioi (a := (0:ℝ))) ((hS false).union (hS true)) hcover).trans (support_cover Subset.rfl)
  have cover i (x : ℝ) (hx : 0 < x) (hn : x ∉ realSupport (S (!i))) : x ∈ realSupport (S i) := by
    cases i
    · exact (hsc hx).resolve_right hn
    · exact (hsc hx).resolve_left hn
  have denseRank i (a b : ℝ) (hab : a < b) (hd : Ioo a b ⊆ realSupport (S i)) :
      ∃ r, ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ S i → f i x = r := by
    obtain ⟨A,hA,hr⟩ := hatom i
    obtain ⟨r,-,h⟩ := constant_rank_on_dense_interval (hS i) (hf i) hA isOpen_Ioo
      ordConnected_Ioo (nonempty_Ioo.mpr hab) hd (hr.mono fun _ h _ ↦ h) <|
        (htie i).mono fun p h hx hy hz he ↦ ((h hx hy hz).mp he).symm.trans he.symm
    exact ⟨r,h⟩
  by_contra! hfail
  have anchors i r ε (hε : 0 < ε) : ∃ c ∈ realSupport (bad i r), 0 < c ∧ c < ε := by
    obtain ⟨x,hx,hm,hh⟩ := ((hfail i ε r hε).and_eventually
      ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and
        (ae_mono (Measure.restrict_le_self (s := Ioo 0 ε)) (support_generic (hb i r))))).exists
    exact ⟨x,hh hx,hm⟩
  have origin i r : 0 ∈ realSupport (bad i r) := by
    change 0 ∈ (volume.restrict (bad i r)).support
    rw [← (Measure.isClosed_support (μ := volume.restrict (bad i r))).closure_eq,
      Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x,hx,h₁,h₂⟩ := anchors i r ε hε
    exact ⟨x,hx,by simpa [Real.dist_eq,abs_of_pos h₁] using h₂⟩
  let D : Diagram ℝ := {
    sites := fun i ↦ realSupport (S i)
    bad := fun i r ↦ realSupport (bad i r)
    bad_closed := fun _ _ ↦ Measure.isClosed_support
    origin := origin
    cover := cover
    rank := by
      intro i a b ha hab h
      obtain ⟨r,hr⟩ := denseRank i _ _ hab (fun x hx ↦ cover i x (ha.trans hx.1) (disjoint_left.mp h hx))
      exact ⟨r,disjoint_support_of_ae isOpen_Ioo (hb i r) (((ae_restrict_iff' measurableSet_Ioo).mp hr).mono
        fun x hh hx hm ↦ hm.2 (hh hx hm.1))⟩
    exclude := by
      intro i r a b ha hp hr c hc x hx hn
      have hgood : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ Ioo a b → y ∈ good i r := by
        filter_upwards [support_generic (hb i r),support_generic (hS (!i)),hcover] with y hy hno hC hm
        have ho : y ∉ S (!i) := fun ho ↦ disjoint_left.mp hp hm (hno ho)
        have he := hC (ha.trans_lt hm.1)
        have hi : y ∈ S i := by
          cases i
          · exact he.resolve_right ho
          · exact he.resolve_left ho
        exact ⟨hi,not_not.mp fun hn ↦ disjoint_left.mp hr hm (hy ⟨hi,hn⟩)⟩
      have hgx := (hsplit i r hx).resolve_right hn
      have halfMp : QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ (z.2,(z.2+z.1)/2)) plane plane := by
        convert linear_pair_qmp 0 1 (1/2) (1/2) (by norm_num) using 1
        ext p <;> simp; ring
      have doubleMp : QuasiMeasurePreserving (fun z : ℝ × ℝ ↦ (z.2,2*z.2-z.1)) plane plane := by
        convert linear_pair_qmp 0 1 (-1) 2 (by norm_num) using 1
        ext p <;> simp; ring
      have sndMp : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) plane volume := Measure.quasiMeasurePreserving_snd
      constructor
      · apply support_pair_avoids (hb i r) (hg i r) isOpen_Ioo (f := fun z ↦ (z.2+z.1)/2)
          (by fun_prop) _ hc hgx
        filter_upwards [halfMp.ae (htie i),(sndMp.comp halfMp).ae hgood] with z hT hg hbad hx' hmid
        have hM : (z.2+z.1)/2 ∈ good i r := hg hmid
        change z.2 ∈ S i → _ at hT
        have hreflected : 2*((z.2+z.1)/2)-z.2 = z.1 := by ring
        simp only [hreflected] at hT
        exact hbad.2 (((hT hx'.1 hM.1 hbad.1).mp (hx'.2.trans hM.2.symm)).symm.trans hM.2)
      · apply support_pair_avoids (hb i r) (hg i r) isOpen_Ioo (f := fun z ↦ 2*z.2-z.1)
          (by fun_prop) _ hc hgx
        filter_upwards [htie i,(sndMp.comp doubleMp).ae hgood] with z hT hg hbad hx' hlast
        have hL : 2*z.2-z.1 ∈ good i r := hg hlast
        exact hbad.2 (((hT hbad.1 hx'.1 hL.1).mpr (hx'.2.trans hL.2.symm)).trans hx'.2)
  }
  have hsep i r s (hne : r ≠ s) : D.sites i ⊆ D.bad i r ∪ D.bad i s := by
    refine support_cover (A := S i) (B := bad i r) (C := bad i s) (fun x hx ↦ ?_)
    by_cases he : f i x = r
    · exact Or.inr ⟨hx,fun hh ↦ hne (he.symm.trans hh)⟩
    · exact Or.inl ⟨hx,he⟩
  have dense : Ioo (0:ℝ) 1 ⊆ D.sites false := by
    intro x hx
    by_contra hn
    have ho : IsOpen ((Ioo (0:ℝ) 1) \ D.sites false) :=
      isOpen_Ioo.sdiff Measure.isClosed_support
    obtain ⟨l,u,hx',hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds ⟨hx,hn⟩)
    obtain ⟨l',hl',hlx⟩ := exists_between (max_lt hx.1 hx'.1)
    apply D.no_pure_interval (fun _ ↦ Measure.isClosed_support) hsep anchors
      (i := true) ((le_max_left ..).trans_lt hl') (hlx.trans hx'.2)
    exact disjoint_left.mpr fun y hy ↦ (hsub
      ⟨((le_max_right ..).trans_lt hl').trans hy.1,hy.2⟩).2
  obtain ⟨r,hr⟩ := denseRank false _ _ zero_lt_one dense
  obtain ⟨x,hx,h⟩ := ((hfail false 1 r zero_lt_one).and_eventually hr).exists
  exact hx.2 (h hx.1)

end
end Submission.Obl.E197__full_phases_linked_at_origin
