import Submission.Obl.E197__exists_mixed_residues_of_invariant_means.RankTransport

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory ProbabilityTheory Set Submission.Lib.RankedDilation
open Submission.Lib.RankInheritance
open scoped ENNReal Topology
noncomputable section

private local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- A measurable test on a common rank can equally be imposed on the marked
entries or on the canonical rank representative over ordinary residues. -/
theorem ae_test_common_iff {P : Law} {H : Measure Phase} [IsFiniteMeasure H]
    {c : Bool} {I : Set ℝ} (hI : MeasurableSet I)
    (hmarg : (P : Measure Entry).map (fun u ↦ u.1.2) = H)
    {S : Set Phase} (hS : MeasurableSet S) (hdom : S ≤ᵐ[H] common P H c I)
    {test : Phase × ℝ → Prop} (ht : MeasurableSet {v | test v}) :
    (∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c → u.1.2 ∈ S → test (u.1.2,u.2.2)) ↔
      ∀ᵐ s ∂H, s ∈ S → test (s,bandRankField P c I s) := by
  let ν := bandRanks P c I
  have hac : ν.fst ≪ H := (bandRanks_fst_le hmarg).absolutelyContinuous
  rw [ae_band_iff (Q := fun v ↦ v.1 ∈ S → test v) ((measurable_fst hS).imp ht) hI]
  constructor
  · intro h
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae H h, hdom] with s hs hd hmem
    have hcom := hd hmem
    obtain ⟨v, hv, htest⟩ := ((ae_eq_bandRankField hcom.2).and (hs hcom.1.ne')).exists
    exact hv ▸ htest hmem
  · intro h
    filter_upwards [hac.ae_le h, hac.ae_le hdom] with s htest hd
    by_cases hs : s ∈ S
    · exact (ae_eq_bandRankField (hd hs).2).mono fun v hv _ ↦ hv ▸ htest hs
    · exact .of_forall fun _ h ↦ (hs h).elim

private theorem rank_field_transfer {t : ℝ} (ht : 0 < t) {P Q : Law}
    (hQ : (Q : Measure Entry) = dilate t P) (i : ℕ → ℕ) {H : Measure Phase} [IsFiniteMeasure H]
    (c : Bool) (hold : (projectLaw i P : Measure Entry).map (fun u ↦ u.1.2) = H)
    (hnew : (projectLaw i Q : Measure Entry).map (fun u ↦ u.1.2) = H) :
    ∀ᵐ s ∂H, s ∈ common (projectLaw i P) H c (Ioi 0) →
      bandRankField (projectLaw i Q) c (Ioi 0) s =
        rankMap (reweighted t P) c (bandRankField (projectLaw i P) c (Ioi 0) s) := by
  let S := common (projectLaw i P) H c (Ioi 0)
  let R := bandRankField (projectLaw i P) c (Ioi 0)
  let f := rankMap (reweighted t P) c
  have hS : MeasurableSet S := measurableSet_common
  have he : MeasurableSet {v : Phase × ℝ | v.2 = R v.1} :=
    measurableSet_eq_fun measurable_snd (measurable_bandRankField.comp measurable_fst)
  have hgraph := (ae_test_common_iff measurableSet_Ioi hold hS
    (Eventually.of_forall (fun _ hs ↦ hs) : S ≤ᵐ[H] S) he).mpr (.of_forall fun _ _ ↦ rfl)
  apply (ae_test_common_iff measurableSet_Ioi hnew hS (common_forward ht hQ i c hold hnew)
    (test := fun v ↦ v.2 = f (R v.1))
    (measurableSet_eq_fun measurable_snd ((measurable_rankMap _ _).comp
      (measurable_bandRankField.comp measurable_fst)))).mp
  have hocc : MeasurableSet {u : Entry | u.1.1 ∈ Ioi 0 ∧ u.2.1 = c} :=
    (measurable_fst.fst (measurableSet_Ioi (a := (0:ℝ)))).inter (measurable_snd.fst (measurableSet_singleton c))
  apply (ae_project_dilate_iff ht hQ i (F := fun u ↦ u.1.1 ∈ Ioi 0 ∧ u.2.1 = c →
    u.1.2 ∈ S → u.2.2 = f (R u.1.2)) (hocc.imp ((measurable_fst.snd hS).imp
    (measurableSet_eq_fun measurable_snd.snd ((measurable_rankMap _ _).comp
      (measurable_bandRankField.comp measurable_fst.snd)))))).mpr
  filter_upwards [hgraph] with u hu ⟨hx,hc⟩ hs
  change 0 < u.1.1/t at hx
  change u.2.1 = c at hc
  change rankMap (reweighted t P) u.2.1 u.2.2 = _
  rw [hc, hu ⟨(div_pos_iff_of_pos_right ht).mp hx,hc⟩ hs]
  rfl

/-- A fixed measurable set of ordered pairs records the strict common-rank
comparison in almost every state. -/
theorem exists_common_order {e : Bool → ℕ → ℕ} {X : System} {m : Model}
    (hm : m.Realizes e) (hr : X.Retained m e) (c : Bool) :
    ∃ D : Set (Phase × Phase), MeasurableSet D ∧ ∀ᵐ P ∂(X.invariant : Measure X.states),
      ∀ᵐ v ∂m.ordinaryHaar.prod m.ordinaryHaar,
        let Q := projectLaw m.ordinaryCoordinate P.1
        let A := common Q m.ordinaryHaar c (Ioi 0)
        let R := bandRankField Q c (Ioi 0)
        v ∈ D ↔ v.1 ∈ A ∧ v.2 ∈ A ∧ R v.1 < R v.2 := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  let H := m.ordinaryHaar
  let Q (P : X.states) := projectLaw m.ordinaryCoordinate P.1
  let A (P : X.states) := common (Q P) H c (Ioi 0)
  let R (P : X.states) := bandRankField (Q P) c (Ioi 0)
  have hmarg (P : X.states) := phase_marginal_of_base (state_ordinary_base hm hr P)
  obtain ⟨B, r, hB, hR, hfield⟩ := exists_measurable_common_event X m c (I := Ioi 0) measurableSet_Ioi
  let ord : Set (X.states × Phase × Phase) :=
    {v | (v.1,v.2.1) ∈ B ∧ (v.1,v.2.2) ∈ B ∧ r (v.1,v.2.1) < r (v.1,v.2.2)}
  have h₁ : Measurable (fun v : X.states × Phase × Phase ↦ (v.1,v.2.1)) := by fun_prop
  have h₂ : Measurable (fun v : X.states × Phase × Phase ↦ (v.1,v.2.2)) := by fun_prop
  have ho : MeasurableSet ord := (hB.preimage h₁).inter ((hB.preimage h₂).inter
    (measurableSet_lt (hR.comp h₁) (hR.comp h₂)))
  have hpairs {F : Phase → Prop} (h : ∀ᵐ s ∂H, F s) :
      ∀ᵐ v ∂H.prod H, F v.1 ∧ F v.2 :=
    (measurePreserving_fst.quasiMeasurePreserving.ae h).and (measurePreserving_snd.quasiMeasurePreserving.ae h)
  have hord (P : X.states) : ∀ᵐ v ∂H.prod H,
      (P,v) ∈ ord ↔ v.1 ∈ A P ∧ v.2 ∈ A P ∧ R P v.1 < R P v.2 := by
    have hval : ∀ᵐ s ∂H, ((P,s) ∈ B ↔ s ∈ A P) ∧ ((P,s) ∈ B → r (P,s) = R P s) := by
      filter_upwards [hfield P] with s h
      refine ⟨h.1, fun hmem ↦ ?_⟩
      obtain ⟨_, he, he'⟩ := ((h.2 hmem).and (ae_eq_bandRankField (h.1.mp hmem).2)).exists
      exact he.symm.trans he'
    filter_upwards [hpairs hval] with v ⟨h,h'⟩
    exact ⟨fun ⟨hs,ht,hlt⟩ ↦ ⟨h.1.mp hs,h'.1.mp ht,(h.2 hs) ▸ (h'.2 ht) ▸ hlt⟩,
      fun ⟨hs,ht,hlt⟩ ↦ ⟨h.1.mpr hs,h'.1.mpr ht,(h.2 (h.1.mpr hs)).symm ▸ (h'.2 (h'.1.mpr ht)).symm ▸ hlt⟩⟩
  have hinv (P : X.states) : ∀ᵐ v ∂H.prod H, (P,v) ∈ ord → (X.step P,v) ∈ ord := by
    obtain ⟨mass, _, hmass⟩ := state_rank_marginal hr P c
    have hvalid := ae_rank_mem_interval ((rankMarginal_project m.ordinaryCoordinate P.1 c).trans hmass)
    have hsupport : ∀ᵐ s ∂H, s ∈ A P → R P s ∈ Icc 0 mass :=
      (ae_test_common_iff measurableSet_Ioi (hmarg P) measurableSet_common
        (Eventually.of_forall (fun _ hs ↦ hs) : A P ≤ᵐ[H] A P)
        (test := fun v ↦ v.2 ∈ Icc 0 mass) (measurable_snd measurableSet_Icc)).mp
        (hvalid.mono fun _ h hoc _ ↦ h hoc.2)
    have ht : (0:ℝ) < 2 := by norm_num
    have hstep := (hr.2.2 P).1
    have hmono := strictMonoOn_rankMap ht hstep hmass
    have he := rank_field_transfer ht hstep m.ordinaryCoordinate c (hmarg P) (hmarg (X.step P))
    have hf := common_forward ht hstep m.ordinaryCoordinate c (hmarg P) (hmarg (X.step P))
    filter_upwards [hord P,hord (X.step P), hpairs hsupport, hpairs he, hpairs hf]
      with v hold hnew hv he' hf' hmem
    obtain ⟨hs,ht',hlt⟩ := hold.mp hmem
    apply hnew.mpr
    refine ⟨hf'.1 hs, hf'.2 ht', ?_⟩
    change bandRankField _ _ _ _ < bandRankField _ _ _ _
    rw [he'.1 hs, he'.2 ht']
    exact hmono (hv.1 hs) (hv.2 ht') hlt
  obtain ⟨D,hD,hfixed⟩ := exists_fixed_section hr.2.1 ho (Eventually.of_forall hinv)
  exact ⟨D,hD,hfixed.mono fun P h ↦ (h.and (hord P)).mono fun _ ⟨h₁,h₂⟩ ↦ h₁.symm.trans h₂⟩

/-- The common rank has no ties across independent residues, because every rank
singleton is null in the entry law. -/
theorem ae_ne_common_ranks {e : Bool → ℕ → ℕ} {X : System} {m : Model}
    (hm : m.Realizes e) (hr : X.Retained m e) (P : X.states) (c : Bool) :
    let Q := projectLaw m.ordinaryCoordinate P.1
    let A := common Q m.ordinaryHaar c (Ioi 0)
    let R := bandRankField Q c (Ioi 0)
    ∀ᵐ p ∂m.ordinaryHaar.prod m.ordinaryHaar, p.2 ∈ A → R p.1 ≠ R p.2 := by
  let : IsProbabilityMeasure m.ordinaryHaar := ordinaryHaar_probability hm
  let Q := projectLaw m.ordinaryCoordinate P.1
  let A := common Q m.ordinaryHaar c (Ioi 0)
  let R := bandRankField Q c (Ioi 0)
  obtain ⟨mass,_,hrank⟩ := state_rank_marginal hr P c
  have hR : Measurable R := measurable_bandRankField
  apply (Measure.ae_prod_iff_ae_ae ((measurable_snd (show MeasurableSet A from measurableSet_common)).imp
    (measurableSet_eq_fun (hR.comp measurable_fst) (hR.comp measurable_snd)).compl)).mpr
  apply Eventually.of_forall
  intro s
  apply (ae_test_common_iff measurableSet_Ioi (phase_marginal_of_base (state_ordinary_base hm hr P))
    measurableSet_common (Eventually.of_forall (fun _ hs ↦ hs) : A ≤ᵐ[m.ordinaryHaar] A)
    (test := fun p ↦ R s ≠ p.2) (measurableSet_eq_fun measurable_const measurable_snd).compl).mp
  have hin : ∀ᵐ z ∂rankMarginal Q c, z ≠ R s := by
    rw [rankMarginal_project, hrank]
    exact ae_restrict_of_ae ((volume : Measure ℝ).ae_ne _)
  have hh := (ae_restrict_iff' (measurable_snd.fst (measurableSet_singleton c))).mp
    (ae_of_ae_map measurable_snd.snd.aemeasurable hin)
  exact hh.mono fun _ h hoc _ ↦ (h hoc.2).symm

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
