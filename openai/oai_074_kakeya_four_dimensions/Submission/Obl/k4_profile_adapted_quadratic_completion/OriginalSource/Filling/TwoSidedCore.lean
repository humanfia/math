/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/Filling/TwoSidedCore.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/Filling/TwoSidedCore.lean.
   Concrete original-law construction; no completion end theorem is used. -/
-- Adapted from this LOT tree, o267, session x1028, commit 4316121bf6f0e665480e4dc793a0b157f9e74aeb,
-- file Submission/Obl/k4_original_potential_reference_completion/TwoSidedCore.lean. Existing attributions are retained below.
import Mathlib

/-!
# The two-sided core of a source

A finite set `T` of incidences (pairs (line, time)) is partitioned into countably many states.
Alternately delete every line whose remaining time is below `r` and every state whose remaining
mass is below `θ` times its ORIGINAL mass. Each line and each state is deleted at most once, so
the deleted mass is at most `r ν(A) + θ μ(T)`; on the intersection of the steps every time slice
is empty or of length at least `r`, and every state is empty or keeps at least `θ` of its original
mass (continuity from above). (x0945's suggestion, DM 2026-10-21 19:35Z.)
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling

noncomputable section

open MeasureTheory Set
open scoped ENNReal

section Core

variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
  {ι : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  (state : X × ℝ → ι) (T : Set (X × ℝ)) (r θ : ℝ≥0∞)

/-- One pruning step: keep the incidences whose line keeps time `≥ r` and whose state keeps
`θ` of its original mass. -/
def coreStep (U : Set (X × ℝ)) : Set (X × ℝ) :=
  U ∩ {p | r ≤ volume (Prod.mk p.1 ⁻¹' U)} ∩
    {p | θ * (ν.prod volume) (T ∩ state ⁻¹' {state p}) ≤
      (ν.prod volume) (U ∩ state ⁻¹' {state p})}

/-- The pruning sequence. -/
def coreSeq : ℕ → Set (X × ℝ)
  | 0 => T
  | k + 1 => coreStep ν state T r θ (coreSeq k)

lemma coreSeq_succ_subset (k : ℕ) : coreSeq ν state T r θ (k + 1) ⊆ coreSeq ν state T r θ k :=
  fun _ hp => hp.1.1

lemma coreSeq_antitone : Antitone (coreSeq ν state T r θ) :=
  antitone_nat_of_succ_le (coreSeq_succ_subset ν state T r θ)

lemma measurableSet_coreSeq (hstate : Measurable state) (hT : MeasurableSet T) :
    ∀ k, MeasurableSet (coreSeq ν state T r θ k)
  | 0 => hT
  | k + 1 => by
    have hU := measurableSet_coreSeq hstate hT k
    refine (hU.inter ?_).inter ?_
    · exact measurable_fst (measurableSet_le measurable_const (measurable_measure_prodMk_left hU))
    · show MeasurableSet (state ⁻¹' {s | θ * (ν.prod volume) (T ∩ state ⁻¹' {s}) ≤
        (ν.prod volume) (coreSeq ν state T r θ k ∩ state ⁻¹' {s})})
      exact hstate (Set.to_countable _).measurableSet

/-- **The two-sided core.** -/
theorem two_sided_core (hstate : Measurable state) (hT : MeasurableSet T)
    (hTfin : (ν.prod volume) T ≠ ∞) (hslfin : ∀ l : X, volume (Prod.mk l ⁻¹' T) ≠ ∞)
    {A : Set X} (hA : MeasurableSet A) (hTA : ∀ p ∈ T, p.1 ∈ A) :
    ∃ Tc ⊆ T, MeasurableSet Tc ∧
      (∀ l : X, Prod.mk l ⁻¹' Tc = ∅ ∨ r ≤ volume (Prod.mk l ⁻¹' Tc)) ∧
      (∀ s : ι, Tc ∩ state ⁻¹' {s} = ∅ ∨
        θ * (ν.prod volume) (T ∩ state ⁻¹' {s}) ≤ (ν.prod volume) (Tc ∩ state ⁻¹' {s})) ∧
      (ν.prod volume) (T \ Tc) ≤ r * ν A + θ * (ν.prod volume) T := by
  classical
  set μ : Measure (X × ℝ) := ν.prod (volume : Measure ℝ) with hμ
  set U := coreSeq ν state T r θ with hU
  have hUm : ∀ k, MeasurableSet (U k) := measurableSet_coreSeq ν state T r θ hstate hT
  have hUa : Antitone U := coreSeq_antitone ν state T r θ
  have hU0 : U 0 = T := rfl
  have hUsucc : ∀ k, U (k + 1) = coreStep ν state T r θ (U k) := fun k => rfl
  have hUT : ∀ k, U k ⊆ T := fun k => (hUa (Nat.zero_le k)).trans_eq hU0
  have hsm : ∀ s, MeasurableSet (state ⁻¹' {s}) := fun s => hstate (measurableSet_singleton s)
  refine ⟨⋂ k, U k, (iInter_subset _ 0).trans_eq hU0, MeasurableSet.iInter hUm, ?_, ?_, ?_⟩
  · -- slices
    intro l
    by_cases hne : (Prod.mk l ⁻¹' ⋂ k, U k).Nonempty
    · right
      obtain ⟨t, ht⟩ := hne
      have hk : ∀ k, r ≤ volume (Prod.mk l ⁻¹' U k) := by
        intro k
        have h1 : (l, t) ∈ U (k + 1) := mem_iInter.mp ht (k + 1)
        rw [hUsucc] at h1
        exact h1.1.2
      rw [preimage_iInter]
      rw [Antitone.measure_iInter (fun i j hij => preimage_mono (hUa hij))
        (fun k => (measurable_prodMk_left (hUm k)).nullMeasurableSet) ⟨0, by rw [hU0]; exact hslfin l⟩]
      exact le_iInf hk
    · left
      exact not_nonempty_iff_eq_empty.mp hne
  · -- states
    intro s
    by_cases hne : ((⋂ k, U k) ∩ state ⁻¹' {s}).Nonempty
    · right
      obtain ⟨p, hp, hps⟩ := hne
      have hk : ∀ k, θ * μ (T ∩ state ⁻¹' {s}) ≤ μ (U k ∩ state ⁻¹' {s}) := by
        intro k
        have h1 : p ∈ U (k + 1) := mem_iInter.mp hp (k + 1)
        rw [hUsucc] at h1
        have h2 := h1.2
        rw [mem_preimage, mem_singleton_iff] at hps
        simp only [mem_setOf_eq, hps] at h2
        exact h2
      rw [iInter_inter]
      rw [Antitone.measure_iInter (fun i j hij => inter_subset_inter_left _ (hUa hij))
        (fun k => ((hUm k).inter (hsm s)).nullMeasurableSet)
        ⟨0, ne_top_of_le_ne_top hTfin (measure_mono (by rw [hU0]; exact inter_subset_left))⟩]
      exact le_iInf hk
    · left
      exact not_nonempty_iff_eq_empty.mp hne
  · -- the deleted mass
    set LD : Set (X × ℝ) := ⋃ k, (U k ∩ {p | volume (Prod.mk p.1 ⁻¹' U k) < r}) with hLD
    set SD : Set (X × ℝ) := ⋃ k, (U k ∩
      {p | μ (U k ∩ state ⁻¹' {state p}) < θ * μ (T ∩ state ⁻¹' {state p})}) with hSD
    have hcover : T \ ⋂ k, U k ⊆ LD ∪ SD := by
      intro p ⟨hpT, hpn⟩
      have hex : ∃ k, p ∉ U k := by
        by_contra h
        push_neg at h
        exact hpn (mem_iInter.mpr h)
      set k₁ := Nat.find hex with hk₁
      have hk₁spec : p ∉ U k₁ := Nat.find_spec hex
      have hk₁pos : k₁ ≠ 0 := by
        intro h0
        rw [h0, hU0] at hk₁spec
        exact hk₁spec hpT
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk₁pos
      have hpk : p ∈ U k := by
        by_contra h
        have := Nat.find_min' hex h
        omega
      rw [hk, hUsucc] at hk₁spec
      simp only [coreStep, mem_inter_iff, mem_setOf_eq, not_and_or, not_le] at hk₁spec
      rcases hk₁spec with (h | h) | h
      · exact absurd hpk h
      · exact Or.inl (mem_iUnion.mpr ⟨k, hpk, h⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨k, hpk, h⟩)
    -- line deletions
    have hLDm : MeasurableSet LD := by
      refine MeasurableSet.iUnion fun k => (hUm k).inter ?_
      exact measurable_fst (measurableSet_lt (measurable_measure_prodMk_left (hUm k))
        measurable_const)
    have hLDslice : ∀ l, volume (Prod.mk l ⁻¹' LD) ≤ A.indicator (fun _ => r) l := by
      intro l
      by_cases hdel : ∃ k, volume (Prod.mk l ⁻¹' U k) < r
      · set k₀ := Nat.find hdel with hk₀
        have hk₀spec : volume (Prod.mk l ⁻¹' U k₀) < r := Nat.find_spec hdel
        have hsub : Prod.mk l ⁻¹' LD ⊆ Prod.mk l ⁻¹' U k₀ := by
          intro t ht
          obtain ⟨k, hk, hkr⟩ := mem_iUnion.mp ht
          have hk0k : k₀ ≤ k := Nat.find_min' hdel hkr
          exact hUa hk0k hk
        by_cases hlA : l ∈ A
        · rw [indicator_of_mem hlA]
          exact (measure_mono hsub).trans hk₀spec.le
        · rw [indicator_of_notMem hlA]
          have hempty : Prod.mk l ⁻¹' LD = ∅ := by
            refine eq_empty_of_forall_notMem fun t ht => ?_
            obtain ⟨k, hk, -⟩ := mem_iUnion.mp ht
            exact hlA (hTA _ (hUT k hk))
          rw [hempty, measure_empty]
      · push_neg at hdel
        have hempty : Prod.mk l ⁻¹' LD = ∅ := by
          refine eq_empty_of_forall_notMem fun t ht => ?_
          obtain ⟨k, -, hkr⟩ := mem_iUnion.mp ht
          exact absurd (hdel k) (not_le.mpr hkr)
        rw [hempty, measure_empty]
        exact zero_le
    have hLDmass : μ LD ≤ r * ν A := by
      rw [hμ, Measure.prod_apply hLDm]
      calc ∫⁻ l, volume (Prod.mk l ⁻¹' LD) ∂ν ≤ ∫⁻ l, A.indicator (fun _ => r) l ∂ν :=
            lintegral_mono hLDslice
        _ = r * ν A := by rw [lintegral_indicator_const hA]
    -- state deletions
    have hSDstate : ∀ s, μ (SD ∩ state ⁻¹' {s}) ≤ θ * μ (T ∩ state ⁻¹' {s}) := by
      intro s
      by_cases hdel : ∃ k, μ (U k ∩ state ⁻¹' {s}) < θ * μ (T ∩ state ⁻¹' {s})
      · set k₀ := Nat.find hdel with hk₀
        have hk₀spec : μ (U k₀ ∩ state ⁻¹' {s}) < θ * μ (T ∩ state ⁻¹' {s}) :=
          Nat.find_spec hdel
        have hsub : SD ∩ state ⁻¹' {s} ⊆ U k₀ ∩ state ⁻¹' {s} := by
          intro p ⟨hp, hps⟩
          obtain ⟨k, hk, hkr⟩ := mem_iUnion.mp hp
          rw [mem_preimage, mem_singleton_iff] at hps
          simp only [mem_setOf_eq, hps] at hkr
          have hk0k : k₀ ≤ k := Nat.find_min' hdel hkr
          exact ⟨hUa hk0k hk, by rw [mem_preimage, mem_singleton_iff]; exact hps⟩
        exact (measure_mono hsub).trans hk₀spec.le
      · push_neg at hdel
        have hempty : SD ∩ state ⁻¹' {s} = ∅ := by
          refine eq_empty_of_forall_notMem fun p ⟨hp, hps⟩ => ?_
          obtain ⟨k, -, hkr⟩ := mem_iUnion.mp hp
          rw [mem_preimage, mem_singleton_iff] at hps
          simp only [mem_setOf_eq, hps] at hkr
          exact absurd (hdel k) (not_le.mpr hkr)
        rw [hempty, measure_empty]
        exact zero_le
    have hSDmass : μ SD ≤ θ * μ T := by
      have hSDu : SD = ⋃ s, SD ∩ state ⁻¹' {s} := by
        ext p
        simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
        exact ⟨fun h => ⟨state p, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
      have hTu : μ T = ∑' s, μ (T ∩ state ⁻¹' {s}) := by
        have hTeq : T = ⋃ s, T ∩ state ⁻¹' {s} := by
          ext p
          simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
          exact ⟨fun h => ⟨state p, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
        conv_lhs => rw [hTeq]
        refine measure_iUnion ?_ (fun s => hT.inter (hsm s))
        intro s s' hss'
        refine Set.disjoint_left.mpr fun p hp hp' => hss' ?_
        exact (hp.2 : state p = s).symm.trans hp'.2
      calc μ SD = μ (⋃ s, SD ∩ state ⁻¹' {s}) := by rw [← hSDu]
        _ ≤ ∑' s, μ (SD ∩ state ⁻¹' {s}) := measure_iUnion_le _
        _ ≤ ∑' s, θ * μ (T ∩ state ⁻¹' {s}) := ENNReal.tsum_le_tsum hSDstate
        _ = θ * μ T := by rw [ENNReal.tsum_mul_left, hTu]
    calc μ (T \ ⋂ k, U k) ≤ μ (LD ∪ SD) := measure_mono hcover
      _ ≤ μ LD + μ SD := measure_union_le _ _
      _ ≤ r * ν A + θ * μ T := add_le_add hLDmass hSDmass

end Core

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.Filling
