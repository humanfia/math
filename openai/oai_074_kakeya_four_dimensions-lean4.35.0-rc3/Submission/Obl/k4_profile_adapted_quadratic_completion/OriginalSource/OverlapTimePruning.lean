/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OverlapTimePruning.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OverlapTimePruning.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_critical_switching_state_preparation.SimultaneousPruning

/-! Simultaneous floors for overlapping original events and trajectory sections.

The accepted o238 pruning theorem treats one state partition. Original packet
events at several depths overlap, so a state code cannot represent their full
reference budget. Here all events are tested in each round. The trajectory
charge is proved for an arbitrary decreasing sequence by a first-hit argument
inside each time fiber. The accepted section-mass definitions and measurability
lemmas are imported unchanged.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OverlapTimePruning

open MeasureTheory Set
open scoped ENNReal
open Submission.Obl.k4_critical_switching_state_preparation.Pruning

noncomputable section

variable {X I : Type*} [MeasurableSpace X] [Fintype I]

/-- Arbitrary overlap costs only the sum of the fixed original thresholds. -/
theorem decreasing_event_charge (μ : Measure (X × ℝ))
    (E : ℕ → Set (X × ℝ)) (hanti : Antitone E)
    (V : I → Set (X × ℝ)) (w : I → ENNReal) :
    μ {p | ∃ n, p ∈ E n ∧ ∃ i, p ∈ V i ∧ μ (E n ∩ V i) < w i} ≤ ∑ i, w i := by
  classical
  let L : I → Set (X × ℝ) := fun i =>
    {p | ∃ n, p ∈ E n ∩ V i ∧ μ (E n ∩ V i) < w i}
  have hsub : {p | ∃ n, p ∈ E n ∧ ∃ i, p ∈ V i ∧ μ (E n ∩ V i) < w i} ⊆ ⋃ i, L i := by
    rintro p ⟨n,hp,i,hpi,hi⟩
    exact mem_iUnion.mpr ⟨i,n,⟨hp,hpi⟩,hi⟩
  apply (measure_mono hsub).trans
  apply (measure_iUnion_le L).trans
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : ∃ n, μ (E n ∩ V i) < w i
  · have hLi : L i ⊆ E (Nat.find hi) ∩ V i := by
      rintro p ⟨n,hp,hn⟩
      exact ⟨hanti (Nat.find_min' hi hn) hp.1,hp.2⟩
    exact (measure_mono hLi).trans (Nat.find_spec hi).le
  · have hLi : L i = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro p ⟨n,_,hn⟩
      exact hi ⟨n,hn⟩
    rw [hLi, measure_empty]
    exact zero_le

/-- A first light time fiber is charged once, even when the shrinking
sequence was produced by arbitrarily overlapping event deletions. -/
theorem decreasing_trajectory_charge (m : Measure X) {h : X × ℝ → ENNReal}
    (hh : Measurable h) (E : ℕ → Set (X × ℝ))
    (hE : ∀ n, MeasurableSet (E n)) (hanti : Antitone E) (θ : ENNReal) :
    (m.prod volume).withDensity h
      {p | ∃ n, p ∈ E n ∧ sectionMass h (E n) p.1 < θ} ≤ θ * m univ := by
  classical
  let L : Set (X × ℝ) := {p | ∃ n, p ∈ E n ∧ sectionMass h (E n) p.1 < θ}
  have hL : MeasurableSet L := by
    have heq : L = ⋃ n, E n ∩ {p | sectionMass h (E n) p.1 < θ} := by
      ext p
      simp only [L, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rw [heq]
    apply MeasurableSet.iUnion
    intro n
    exact (hE n).inter
      (measurableSet_lt ((measurable_sectionMass hh (hE n)).comp measurable_fst) measurable_const)
  have hfiber (x : X) : (∫⁻ t : ℝ, L.indicator h (x,t)) ≤ θ := by
    by_cases hx : ∃ n, sectionMass h (E n) x < θ
    · have hpoint (t : ℝ) : L.indicator h (x,t) ≤ (E (Nat.find hx)).indicator h (x,t) := by
        by_cases ht : (x,t) ∈ L
        · obtain ⟨n,hn,hl⟩ := ht
          have hb : (x,t) ∈ E (Nat.find hx) := hanti (Nat.find_min' hx hl) hn
          have hmem : (x,t) ∈ L := ⟨n,hn,hl⟩
          rw [indicator_of_mem hmem,indicator_of_mem hb]
        · rw [indicator_of_notMem ht]
          exact zero_le
      exact (lintegral_mono hpoint).trans (Nat.find_spec hx).le
    · have heq (t : ℝ) : L.indicator h (x,t) = 0 := by
        apply indicator_of_notMem
        rintro ⟨n,_,hn⟩
        exact hx ⟨n,hn⟩
      simp only [heq,lintegral_zero]
      exact zero_le
  change (m.prod volume).withDensity h L ≤ _
  rw [withDensity_apply _ hL, ← lintegral_indicator hL,
    lintegral_prod _ (hh.indicator hL).aemeasurable]
  calc
    _ ≤ ∫⁻ _x, θ ∂m := lintegral_mono hfiber
    _ = _ := lintegral_const _

def step (μ : Measure (X × ℝ)) (h : X × ℝ → ENNReal)
    (V : I → Set (X × ℝ)) (w : I → ENNReal) (θ : ENNReal)
    (E : Set (X × ℝ)) : Set (X × ℝ) :=
  {p | p ∈ E ∧ (∀ i, p ∈ V i → w i ≤ μ (E ∩ V i)) ∧ θ ≤ sectionMass h E p.1}

def stages (μ : Measure (X × ℝ)) (h : X × ℝ → ENNReal)
    (V : I → Set (X × ℝ)) (w : I → ENNReal) (θ : ENNReal)
    (E₀ : Set (X × ℝ)) : ℕ → Set (X × ℝ)
  | 0 => E₀
  | n+1 => step μ h V w θ (stages μ h V w θ E₀ n)

theorem measurable_step (μ : Measure (X × ℝ)) {h : X × ℝ → ENNReal}
    (hh : Measurable h) (V : I → Set (X × ℝ)) (hV : ∀ i, MeasurableSet (V i))
    (w : I → ENNReal) (θ : ENNReal) {E : Set (X × ℝ)} (hE : MeasurableSet E) :
    MeasurableSet (step μ h V w θ E) := by
  classical
  have heq : step μ h V w θ E =
      E ∩ (⋂ i, {p | p ∈ V i → w i ≤ μ (E ∩ V i)}) ∩
        {p | θ ≤ sectionMass h E p.1} := by
    ext p
    simp only [step, mem_ofPred_eq, mem_inter_iff, mem_iInter, and_assoc]
  rw [heq]
  apply MeasurableSet.inter
  · apply hE.inter
    apply MeasurableSet.iInter
    intro i
    by_cases hi : w i ≤ μ (E ∩ V i)
    · simpa only [hi,implies_true,Set.ofPred_true] using MeasurableSet.univ (α := X × ℝ)
    · simpa only [hi,imp_false,Set.compl_def] using (hV i).compl
  · exact measurableSet_le measurable_const
      ((measurable_sectionMass hh hE).comp measurable_fst)

theorem stages_measurable (μ : Measure (X × ℝ)) {h : X × ℝ → ENNReal}
    (hh : Measurable h) (V : I → Set (X × ℝ)) (hV : ∀ i, MeasurableSet (V i))
    (w : I → ENNReal) (θ : ENNReal) {E₀ : Set (X × ℝ)} (hE₀ : MeasurableSet E₀) :
    ∀ n, MeasurableSet (stages μ h V w θ E₀ n) := by
  intro n
  induction n with
  | zero => exact hE₀
  | succ n ih => exact measurable_step μ hh V hV w θ ih

omit [Fintype I] in
theorem stages_antitone (μ : Measure (X × ℝ)) (h : X × ℝ → ENNReal)
    (V : I → Set (X × ℝ)) (w : I → ENNReal) (θ : ENNReal) (E₀ : Set (X × ℝ)) :
    Antitone (stages μ h V w θ E₀) :=
  antitone_nat_of_succ_le (fun _ _ hp => hp.1)

/-- A decreasing sequence has the expected section-mass limit. -/
theorem sectionMass_iInter {h : X × ℝ → ENNReal} (_hh : Measurable h)
    (E : ℕ → Set (X × ℝ)) (hE : ∀ n, MeasurableSet (E n)) (hanti : Antitone E)
    (x : X) (hfin : sectionMass h (E 0) x ≠ ⊤) :
    sectionMass h (⋂ n,E n) x = ⨅ n, sectionMass h (E n) x := by
  let μ : Measure ℝ := volume.withDensity (fun t => h (x,t))
  have hm (A : Set (X × ℝ)) (hA : MeasurableSet A) :
      sectionMass h A x = μ (Prod.mk x ⁻¹' A) := by
    rw [withDensity_apply _ (hA.preimage measurable_prodMk_left),
      ← lintegral_indicator (hA.preimage measurable_prodMk_left)]
    rfl
  rw [hm _ (MeasurableSet.iInter hE)]
  simp_rw [hm _ (hE _)]
  rw [preimage_iInter, Antitone.measure_iInter]
  · intro i j hij
    exact preimage_mono (hanti hij)
  · exact fun n => ((hE n).preimage measurable_prodMk_left).nullMeasurableSet
  · exact ⟨0,by rw [← hm _ (hE 0)]; exact hfin⟩

/-- Arbitrarily overlapping original events and continuous time sections
obtain their floors on ONE final restriction, at the sum of their budgets. -/
theorem exists_overlap_and_time_floors (m : Measure X) {h : X × ℝ → ENNReal}
    (hh : Measurable h) (V : I → Set (X × ℝ)) (hV : ∀ i, MeasurableSet (V i))
    (w : I → ENNReal) (θ : ENNReal) {E₀ : Set (X × ℝ)} (hE₀ : MeasurableSet E₀)
    (hfin : (m.prod volume).withDensity h E₀ ≠ ⊤)
    (hsec : ∀ x, sectionMass h E₀ x ≠ ⊤) :
    ∃ G : Set (X × ℝ), MeasurableSet G ∧ G ⊆ E₀ ∧
      (m.prod volume).withDensity h E₀ ≤
        (m.prod volume).withDensity h G + ((∑ i,w i) + θ * m univ) ∧
      (∀ p ∈ G, ∀ i, p ∈ V i → w i ≤ (m.prod volume).withDensity h (G ∩ V i)) ∧
      ∀ p ∈ G, θ ≤ sectionMass h G p.1 := by
  classical
  let μ := (m.prod volume).withDensity h
  let E := stages μ h V w θ E₀
  let G := ⋂ n,E n
  have hEm : ∀ n, MeasurableSet (E n) := stages_measurable μ hh V hV w θ hE₀
  have hanti : Antitone E := stages_antitone μ h V w θ E₀
  have hG : MeasurableSet G := MeasurableSet.iInter hEm
  have hGsub : G ⊆ E₀ := iInter_subset _ 0
  have hremove : E₀ \ G ⊆
      {p | ∃ n, p ∈ E n ∧ ∃ i, p ∈ V i ∧ μ (E n ∩ V i) < w i} ∪
      {p | ∃ n, p ∈ E n ∧ sectionMass h (E n) p.1 < θ} := by
    rintro p ⟨hp0,hpG⟩
    have hx : ∃ n,p ∉ E n := by simpa only [G,mem_iInter,not_forall] using hpG
    have hzero : Nat.find hx ≠ 0 := by
      intro heq
      have hnot := Nat.find_spec hx
      rw [heq] at hnot
      exact hnot hp0
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hp : p ∈ E n := by
      by_contra hc
      have hh := Nat.find_min' hx hc
      omega
    have hfail := Nat.find_spec hx
    rw [hn] at hfail
    change ¬ (p ∈ E n ∧ (∀ i,p ∈ V i → w i ≤ μ (E n ∩ V i)) ∧
      θ ≤ sectionMass h (E n) p.1) at hfail
    have hbad : (∃ i,p ∈ V i ∧ μ (E n ∩ V i) < w i) ∨
        sectionMass h (E n) p.1 < θ := by
      simpa only [hp,true_and,not_and_or,not_forall,not_imp,not_le,exists_prop] using hfail
    exact hbad.elim (fun hi => Or.inl ⟨n,hp,hi⟩) (fun ht => Or.inr ⟨n,hp,ht⟩)
  have hcost : μ (E₀ \ G) ≤ (∑ i,w i) + θ * m univ := by
    apply (measure_mono hremove).trans
    apply (measure_union_le _ _).trans
    exact add_le_add (decreasing_event_charge μ E hanti V w)
      (decreasing_trajectory_charge m hh E hEm hanti θ)
  refine ⟨G,hG,hGsub,?_,?_,?_⟩
  · apply (measure_le_inter_add_sdiff μ E₀ G).trans
    exact add_le_add (measure_mono inter_subset_right) hcost
  · intro p hp i hpi
    have hpall : ∀ n,p ∈ E n := mem_iInter.mp hp
    have heq : G ∩ V i = ⋂ n,(E n ∩ V i) := by
      simp only [G,iInter_inter]
    rw [heq, Antitone.measure_iInter]
    · exact le_iInf (fun n => (hpall (n+1)).2.1 i hpi)
    · intro i j hij
      exact inter_subset_inter_left _ (hanti hij)
    · exact fun n => ((hEm n).inter (hV i)).nullMeasurableSet
    · exact ⟨0,ne_top_of_le_ne_top hfin (measure_mono inter_subset_left)⟩
  · intro p hp
    rw [sectionMass_iInter hh E hEm hanti p.1 (hsec p.1)]
    exact le_iInf (fun n => (mem_iInter.mp hp (n+1)).2.2)

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.OverlapTimePruning
