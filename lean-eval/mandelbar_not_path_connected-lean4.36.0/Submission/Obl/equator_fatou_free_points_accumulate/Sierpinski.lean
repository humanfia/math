import Submission.Port.RealIrreducible
import Mathlib

open Set Filter Topology Function

namespace Submission.Obl.equator_fatou_free_points_accumulate

/-- Before first meeting one closed set, an interval leaving a disjoint closed set
contains a smaller closed interval which has already left the latter. -/
lemma closed_gap_right {C D : Set ℝ} (hC : IsClosed C) (hD : IsClosed D)
    (hCD : Disjoint C D) {a b : ℝ} (hab : a < b) (ha : a ∈ D) (hb : b ∈ C) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ D ∧ Disjoint (Icc a t) C := by
  let S := C ∩ Icc a b
  have hSne : S.Nonempty := ⟨b, hb, hab.le, le_rfl⟩
  have hSbdd : BddBelow S := ⟨a, fun x hx => hx.2.1⟩
  have hz : sInf S ∈ S := (hC.inter isClosed_Icc).csInf_mem hSne hSbdd
  have haz : a < sInf S := lt_of_le_of_ne hz.2.1 (by
    intro h
    exact Set.disjoint_left.mp hCD (h ▸ hz.1) ha)
  have hzD : sInf S ∉ D := fun h => Set.disjoint_left.mp hCD hz.1 h
  have hzcl : sInf S ∈ closure (Ioo a (sInf S)) := by
    rw [closure_Ioo haz.ne]
    exact ⟨haz.le, le_rfl⟩
  obtain ⟨t, htD, hat, htz⟩ :=
    (mem_closure_iff_nhds.mp hzcl) Dᶜ (hD.isOpen_compl.mem_nhds hzD)
  refine ⟨t, hat, htz.trans_le hz.2.2, htD, Set.disjoint_left.mpr ?_⟩
  intro x hx hxC
  have hxs : x ∈ S := ⟨hxC, hx.1, hx.2.trans (htz.le.trans hz.2.2)⟩
  exact (not_le_of_gt (hx.2.trans_lt htz)) (csInf_le hSbdd hxs)

lemma closed_gap_left {C D : Set ℝ} (hC : IsClosed C) (hD : IsClosed D)
    (hCD : Disjoint C D) {a b : ℝ} (hab : a < b) (ha : a ∈ C) (hb : b ∈ D) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ D ∧ Disjoint (Icc t b) C := by
  have hdis : Disjoint (Neg.neg ⁻¹' C) (Neg.neg ⁻¹' D) := hCD.preimage _
  obtain ⟨t, hbt, hta, htD, htC⟩ := closed_gap_right
    (hC.preimage continuous_neg) (hD.preimage continuous_neg) hdis
    (neg_lt_neg hab) (by simpa using hb) (by simpa using ha)
  refine ⟨-t, by linarith, by linarith, htD, Set.disjoint_left.mpr ?_⟩
  intro x hx hxC
  exact Set.disjoint_left.mp htC (show -x ∈ Icc (-b) t by constructor <;> linarith [hx.1, hx.2])
    (by simpa using hxC)

/-- A partition by disjoint closed sets cannot bridge both ends of an interval
without leaving any prescribed one of its pieces. -/
lemma partition_interval_step {C : ℕ → Set ℝ} (hC : ∀ n, IsClosed (C n))
    (hdis : Pairwise (Disjoint on C)) {a b : ℝ} (hab : a < b)
    (hcover : ∀ x ∈ Icc a b, ∃ n, x ∈ C n)
    (hend : ∀ n, ¬ (a ∈ C n ∧ b ∈ C n)) (k : ℕ) :
    ∃ p q : ℝ, p < q ∧ Icc p q ⊆ Icc a b ∧
      Disjoint (Icc p q) (C k) ∧ ∀ n, ¬ (p ∈ C n ∧ q ∈ C n) := by
  classical
  by_cases hi : Disjoint (Icc a b) (C k)
  · exact ⟨a, b, hab, Subset.rfl, hi, hend⟩
  obtain ⟨y, hy, hyk⟩ := Set.not_disjoint_iff.mp hi
  obtain ⟨i, hai⟩ := hcover a ⟨le_rfl, hab.le⟩
  by_cases hik : i = k
  · subst i
    obtain ⟨j, hbj⟩ := hcover b ⟨hab.le, le_rfl⟩
    have hkj : k ≠ j := by
      rintro rfl
      exact hend k ⟨hai, hbj⟩
    have hyb : y < b := lt_of_le_of_ne hy.2 (by
      intro h
      exact Set.disjoint_left.mp (hdis hkj) (h ▸ hyk) hbj)
    obtain ⟨t, hyt, htb, htj, htk⟩ := closed_gap_left (hC k) (hC j)
      (hdis hkj) hyb hyk hbj
    refine ⟨t, b, htb, Icc_subset_Icc (hy.1.trans hyt.le) le_rfl, htk, ?_⟩
    rintro n ⟨htn, hbn⟩
    have hnj : n = j := hdis.eq (Set.not_disjoint_iff.mpr ⟨b, hbn, hbj⟩)
    exact htj (hnj ▸ htn)
  · have hay : a < y := lt_of_le_of_ne hy.1 (by
      intro h
      exact Set.disjoint_left.mp (hdis (Ne.symm hik)) (h ▸ hyk) hai)
    obtain ⟨t, hat, hty, hti, htk⟩ := closed_gap_right (hC k) (hC i)
      (hdis (Ne.symm hik)) hay hai hyk
    refine ⟨a, t, hat, Icc_subset_Icc le_rfl (hty.le.trans hy.2), htk, ?_⟩
    rintro n ⟨han, htn⟩
    have hni : n = i := hdis.eq (Set.not_disjoint_iff.mpr ⟨a, han, hai⟩)
    exact hti (hni ▸ htn)

/-- Sierpinski's theorem for real intervals: a countable partition by closed
sets is constant. The argument uses nested intervals, with no local-finiteness
or connectedness assumption on the partition pieces. -/
theorem interval_subset_one_of_closed_partition {C : ℕ → Set ℝ}
    (hC : ∀ n, IsClosed (C n)) (hdis : Pairwise (Disjoint on C))
    {a b : ℝ} (hab : a ≤ b) (hcover : ∀ x ∈ Icc a b, ∃ n, x ∈ C n) :
    ∃ n, Icc a b ⊆ C n := by
  classical
  obtain ⟨i, hai⟩ := hcover a ⟨le_rfl, hab⟩
  by_contra hn
  push Not at hn
  obtain ⟨b', hb', hb'i⟩ := Set.not_subset.mp (hn i)
  have hab' : a < b' := lt_of_le_of_ne hb'.1 (by
    intro h
    exact hb'i (h ▸ hai))
  have hend : ∀ n, ¬ (a ∈ C n ∧ b' ∈ C n) := by
    rintro n ⟨han, hbn⟩
    have hni : n = i := hdis.eq (Set.not_disjoint_iff.mpr ⟨a, han, hai⟩)
    exact hb'i (hni ▸ hbn)
  let State := {p : ℝ × ℝ // p.1 < p.2 ∧ Icc p.1 p.2 ⊆ Icc a b ∧
    ∀ n, ¬ (p.1 ∈ C n ∧ p.2 ∈ C n)}
  have hstep : ∀ (n : ℕ) (p : State), ∃ q : State,
      Icc q.val.1 q.val.2 ⊆ Icc p.val.1 p.val.2 ∧
      Disjoint (Icc q.val.1 q.val.2) (C n) := by
    intro n p
    obtain ⟨l, r, hlr, hsub, hd, he⟩ := partition_interval_step hC hdis p.property.1
      (fun x hx => hcover x (p.property.2.1 hx)) p.property.2.2 n
    exact ⟨⟨(l, r), hlr, hsub.trans p.property.2.1, he⟩, hsub, hd⟩
  choose next hnext using hstep
  let p0 : State := ⟨(a, b'), hab', Icc_subset_Icc le_rfl hb'.2, hend⟩
  let p : ℕ → State := fun n => Nat.rec p0 (fun k v => next k v) n
  let J : ℕ → Set ℝ := fun n => Icc (p n).val.1 (p n).val.2
  have hJs : ∀ n, J (n + 1) ⊆ J n := fun n => (hnext n (p n)).1
  have hJd : ∀ n, Disjoint (J (n + 1)) (C n) := fun n => (hnext n (p n)).2
  have hJne : ∀ n, (J n).Nonempty := fun n => nonempty_Icc.mpr (p n).property.1.le
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    J hJs hJne isCompact_Icc (fun _ => isClosed_Icc)
  have hxJ : ∀ n, x ∈ J n := Set.mem_iInter.mp hx
  obtain ⟨n, hxn⟩ := hcover x ((p 0).property.2.1 (hxJ 0))
  exact Set.disjoint_left.mp (hJd n) (hxJ (n + 1)) hxn

/-- The same partition theorem for any countable index type. -/
theorem interval_subset_one_of_countable_closed_partition {ι : Type*} [Countable ι]
    {C : ι → Set ℝ} (hC : ∀ i, IsClosed (C i)) (hdis : Pairwise (Disjoint on C))
    {a b : ℝ} (hab : a ≤ b) (hcover : ∀ x ∈ Icc a b, ∃ i, x ∈ C i) :
    ∃ i, Icc a b ⊆ C i := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let D : ℕ → Set ℝ := Function.extend e C (fun _ => ∅)
  have hDe (i : ι) : D (e i) = C i := he.extend_apply _ _ _
  have hDnone (n : ℕ) (hn : ¬ ∃ i, e i = n) : D n = ∅ :=
    Function.extend_apply' _ _ _ hn
  have hDc : ∀ n, IsClosed (D n) := by
    intro n
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i, rfl⟩ := hn
      rw [hDe]
      exact hC i
    · rw [hDnone n hn]
      exact isClosed_empty
  have hDd : Pairwise (Disjoint on D) := by
    intro m n hmn
    change Disjoint (D m) (D n)
    by_cases hm : ∃ i, e i = m
    · obtain ⟨i, rfl⟩ := hm
      rw [hDe]
      by_cases hn : ∃ j, e j = n
      · obtain ⟨j, rfl⟩ := hn
        rw [hDe]
        exact hdis (fun h => hmn (congrArg e h))
      · rw [hDnone n hn]
        exact disjoint_empty _
    · rw [hDnone m hm]
      exact empty_disjoint _
  obtain ⟨n, hn⟩ := interval_subset_one_of_closed_partition hDc hDd hab (by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact ⟨e i, hDe i ▸ hi⟩)
  by_cases hne : ∃ i, e i = n
  · obtain ⟨i, rfl⟩ := hne
    exact ⟨i, hDe i ▸ hn⟩
  · have := hn (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
    rw [hDnone n hne] at this
    exact this.elim

end Submission.Obl.equator_fatou_free_points_accumulate
