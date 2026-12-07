-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraClaws.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraHoles.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactFaceRuns.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraCircle.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34CompactClawBall
import Submission.DG.Topology.PiecewiseLinear.BallUnionMeetingDisk
import Submission.DG.Topology.PiecewiseLinear.CircleArcSplit
import Submission.DG.Topology.PiecewiseLinear.SphereCircleCapSplit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraClaws.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3}

theorem segment_inter_segment_subset_singleton_of_mem_faces {t : Finset E3} (ht : t ∈ K.faces)
    {a b c : E3} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hbc : b ≠ c) :
    segment ℝ a b ∩ segment ℝ a c ⊆ {a} := by
  have hface : ∀ {u v : E3}, u ∈ t → v ∈ t → ({u, v} : Finset E3) ∈ K.faces := fun hu hv =>
    K.down_closed ht (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (Finset.insert_nonempty _ _)
  intro z hz
  have h := segment_inter_segment_subset_of_mem_faces (hface ha hb) (hface ha hc) hz
  have hset : ({a, b} : Set E3) ∩ {a, c} ⊆ {a} := by
    rintro u ⟨hu1, hu2⟩
    rcases hu1 with hu1 | hu1
    · rw [hu1]
      exact mem_singleton _
    · rw [mem_singleton_iff.mp hu1] at hu2 ⊢
      rcases hu2 with h' | h'
      · rw [h']
        exact mem_singleton _
      · exact absurd (mem_singleton_iff.mp h') hbc
  have h' := convexHull_mono hset h
  rwa [convexHull_singleton] at h'

theorem disjoint_segment_segment_of_mem_faces {t : Finset E3} (ht : t ∈ K.faces)
    {a b c d : E3} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hd : d ∈ t) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) : Disjoint (segment ℝ a b) (segment ℝ c d) := by
  have hface : ∀ {u v : E3}, u ∈ t → v ∈ t → ({u, v} : Finset E3) ∈ K.faces := fun hu hv =>
    K.down_closed ht (Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv))
      (Finset.insert_nonempty _ _)
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have h := segment_inter_segment_subset_of_mem_faces (hface ha hb) (hface hc hd) ⟨hz, hz'⟩
  have hset : ({a, b} : Set E3) ∩ {c, d} = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    rcases hu.1 with hu1 | hu1 <;> rcases hu.2 with hu2 | hu2
    · exact hac (hu1.symm.trans hu2)
    · exact had (hu1.symm.trans (mem_singleton_iff.mp hu2))
    · exact hbc ((mem_singleton_iff.mp hu1).symm.trans hu2)
    · exact hbd ((mem_singleton_iff.mp hu1).symm.trans (mem_singleton_iff.mp hu2))
  rw [hset, convexHull_empty] at h
  exact h

theorem mem_claw_or_mem_claw_of_mem_segment {t : Finset E3} {a b c d : E3}
    (htabcd : t = {a, b, c, d}) {x y p : E3} (hx : x ∈ t) (hy : y ∈ t)
    (hp : p ∈ segment ℝ x y) :
    (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
  have hab : p ∈ segment ℝ a b → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := fun h =>
    Or.inl (Or.inl h)
  have hdc : p ∈ segment ℝ d c → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := fun h =>
    Or.inr (Or.inl h)
  have hac : p ∈ segment ℝ a c → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpc : p = c
    · exact Or.inr (Or.inl (hpc ▸ right_mem_segment ℝ d c))
    · exact Or.inl (Or.inr (Or.inl ⟨h, hpc⟩))
  have had : p ∈ segment ℝ d a → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpa : p = a
    · exact Or.inl (Or.inl (hpa ▸ left_mem_segment ℝ a b))
    · exact Or.inr (Or.inr (Or.inl ⟨h, hpa⟩))
  have hcb : p ∈ segment ℝ c b → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpb : p = b
    · exact Or.inl (Or.inl (hpb ▸ right_mem_segment ℝ a b))
    · exact Or.inr (Or.inr (Or.inr ⟨h, hpb⟩))
  have hbd : p ∈ segment ℝ b d → (p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨
      (p ∈ segment ℝ b d ∧ p ≠ d)) ∨
      (p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) := by
    intro h
    by_cases hpd : p = d
    · exact Or.inr (Or.inl (hpd ▸ left_mem_segment ℝ d c))
    · exact Or.inl (Or.inr (Or.inr ⟨h, hpd⟩))
  rw [htabcd] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  have hsymm : ∀ u v : E3, p ∈ segment ℝ u v → p ∈ segment ℝ v u := fun u v h => by
    rwa [segment_symm]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact hab hp
    | exact hab (hsymm _ _ hp)
    | exact hdc hp
    | exact hdc (hsymm _ _ hp)
    | exact hac hp
    | exact hac (hsymm _ _ hp)
    | exact had hp
    | exact had (hsymm _ _ hp)
    | exact hcb hp
    | exact hcb (hsymm _ _ hp)
    | exact hbd hp
    | exact hbd (hsymm _ _ hp)
    | (rw [segment_same, mem_singleton_iff] at hp
       first
        | exact hab (hp ▸ left_mem_segment ℝ _ _)
        | exact hab (hp ▸ right_mem_segment ℝ _ _)
        | exact hdc (hp ▸ left_mem_segment ℝ _ _)
        | exact hdc (hp ▸ right_mem_segment ℝ _ _))

theorem not_mem_claw_and_mem_claw {t : Finset E3} (ht : t ∈ K.faces) {a b c d : E3}
    (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) (hd : d ∈ t) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {p : E3}
    (h₁ : p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d))
    (h₂ : p ∈ segment ℝ d c ∨ (p ∈ segment ℝ d a ∧ p ≠ a) ∨ (p ∈ segment ℝ c b ∧ p ≠ b)) :
    False := by
  have hsymm : ∀ {u v : E3}, p ∈ segment ℝ u v → p ∈ segment ℝ v u := fun h => by
    rwa [segment_symm]
  have hone : ∀ {u v w : E3}, u ∈ t → v ∈ t → w ∈ t → v ≠ w → p ∈ segment ℝ u v →
      p ∈ segment ℝ u w → p = u := fun hu hv hw hvw h h' =>
    mem_singleton_iff.mp (segment_inter_segment_subset_singleton_of_mem_faces ht hu hv hw hvw
      ⟨h, h'⟩)
  rcases h₁ with h₁ | ⟨h₁, h₁c⟩ | ⟨h₁, h₁d⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂a⟩ | ⟨h₂, h₂b⟩
  · exact Set.disjoint_left.mp (disjoint_segment_segment_of_mem_faces ht ha hb hd hc had hac
      hbd hbc) h₁ h₂
  · exact h₂a (hone ha hb hd hbd h₁ (hsymm h₂))
  · exact h₂b (hone hb ha hc hac (hsymm h₁) (hsymm h₂))
  · exact h₁c (hone hc ha hd had (hsymm h₁) (hsymm h₂))
  · exact h₂a (hone ha hc hd hcd h₁ (hsymm h₂))
  · exact h₁c (hone hc ha hb hab (hsymm h₁) h₂)
  · exact h₁d (hone hd hb hc hbc (hsymm h₁) h₂)
  · exact h₁d (hone hd hb ha hab.symm (hsymm h₁) h₂)
  · exact h₂b (hone hb hd hc hcd.symm h₁ (hsymm h₂))

theorem Section34CompactCutFrame.exists_edgeIndex_mem_subset_segment
    (hcut : Section34CompactCutFrame C K K' src srcBd) {u v : E3} (huv : u ≠ v)
    (huvK : ({u, v} : Finset E3) ∈ K.faces) :
    ∃ e : Section34CompactEdgeIndex K K', u ∈ e.1 ∧
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ u v ∧
      ∀ e' : Section34CompactEdgeIndex K K', u ∈ e'.1 →
        convexHull ℝ (e'.1 : Set E3) ⊆ segment ℝ u v → e' = e := by
  classical
  obtain ⟨n, w, e, hn, hw0, -, hwpt, he, -, hsurj, hfar⟩ := hcut.exists_vertexIndex_path huv huvK
  obtain ⟨p₁, hp₁, hw1, -⟩ := hwpt 1 hn
  have he0 : (e 0).1 = {u, p₁} := by
    rw [he 0 hn, hw0, hw1]
    exact (Finset.insert_eq u {p₁}).symm
  refine ⟨e 0, ?_, ?_, ?_⟩
  · rw [he0]
    exact Finset.mem_insert_self u {p₁}
  · rw [he0, Finset.coe_pair, convexHull_pair]
    exact (convex_segment u v).segment_subset (left_mem_segment ℝ u v) hp₁
  · intro e' hue' he'
    obtain ⟨q, hq, hsub⟩ := exists_subset_pair_of_card_le_two e'.2.2.1.le hue'
    have hqu : q ≠ u := by
      intro hqu'
      rw [hqu'] at hsub
      have hcard : e'.1.card ≤ ({u} : Finset E3).card := by
        refine Finset.card_le_card fun z hz => ?_
        have hz' := hsub (Finset.mem_coe.mpr hz)
        simp only [mem_insert_iff, mem_singleton_iff, or_self] at hz'
        exact Finset.mem_singleton.mpr hz'
      rw [e'.2.2.1, Finset.card_singleton] at hcard
      omega
    have hqseg : q ∈ segment ℝ u v := he' (subset_convexHull ℝ _ hq)
    have hqK' : ({q} : Finset E3) ∈ K'.faces :=
      K'.down_closed e'.2.1 (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_nonempty q)
    obtain ⟨wq, hwq⟩ := exists_section34CompactVertexIndex_eq_singleton hqK'
      (e'.2.2.2 (subset_convexHull ℝ _ hq))
    obtain ⟨j, hj, hjq⟩ := hsurj wq ⟨q, hqseg, hwq⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [← hjq, hwq] at hw0
      exact hqu (Finset.singleton_injective hw0)
    have hj1 : j = 1 := by
      by_contra hj1
      refine hfar 0 (Nat.zero_le n) j hj (by omega) e' ?_ ?_
      · rw [hw0]
        exact Finset.singleton_subset_iff.mpr hue'
      · rw [← hjq, hwq]
        exact Finset.singleton_subset_iff.mpr hq
    subst hj1
    have hqp : q = p₁ := by
      rw [← hjq, hwq] at hw1
      exact Finset.singleton_injective hw1
    subst hqp
    refine Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · rw [he0]
      exact Finset.insert_subset hue' (Finset.singleton_subset_iff.mpr hq)
    · rw [he0, e'.2.2.1, Finset.card_pair hqu.symm]

theorem Section34CompactCutFrame.mem_segment_of_mem_claw_of_mem_claw
    (hcut : Section34CompactCutFrame C K K' src srcBd) {t : Finset E3} (ht : t ∈ K.faces)
    {a b c d : E3} (htabcd : t = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) {e : Section34CompactEdgeIndex K K'} {p p' : E3}
    (hpe : p ∈ e.1) (hp'e : p' ∈ e.1)
    (hp : p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d))
    (hp' : p' ∈ segment ℝ d c ∨ (p' ∈ segment ℝ d a ∧ p' ≠ a) ∨
      (p' ∈ segment ℝ c b ∧ p' ≠ b)) :
    (a ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a d) ∨
      (b ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ b c) ∨
      (c ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ c a) ∨
      (d ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ d b) := by
  classical
  obtain ⟨-, -, -, -, hsub, -⟩ := id hcut
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  have hsegt : ∀ {u v : E3}, u ∈ t → v ∈ t → segment ℝ u v ⊆ convexHull ℝ (t : Set E3) :=
    fun hu hv => (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hu)
      (subset_convexHull ℝ _ hv)
  have hpt : p ∈ convexHull ℝ (t : Set E3) := by
    rcases hp with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt ha hb h
    · exact hsegt ha hc h
    · exact hsegt hb hd h
  have hp't : p' ∈ convexHull ℝ (t : Set E3) := by
    rcases hp' with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact hsegt hd hc h
    · exact hsegt hd ha h
    · exact hsegt hc hb h
  have hpp' : p ≠ p' := by
    rintro rfl
    exact not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd hp hp'
  have hinc : Section34Incident e.1 t := by
    intro z hz
    have hpair : ({p, p'} : Finset E3) = e.1 := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hpe (Finset.singleton_subset_iff.mpr hp'e))
      (by rw [e.2.2.1, Finset.card_pair hpp'])
    rw [← hpair] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hpt
    · rw [Finset.mem_singleton.mp hz]
      exact hp't
  obtain ⟨x, hx, y, hy, hxy, hconv⟩ :=
    exists_segment_of_incident_section34CompactEdgeIndex hsub ht e hinc
  have hq : ∀ {q : E3}, q ∈ e.1 → ∀ {u v : E3}, convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ u v →
      q ∈ segment ℝ u v := fun hq _ _ h => h (subset_convexHull ℝ _ hq)
  have hnot : ∀ {q : E3},
      (q ∈ segment ℝ a b ∨ (q ∈ segment ℝ a c ∧ q ≠ c) ∨ (q ∈ segment ℝ b d ∧ q ≠ d)) →
      (q ∈ segment ℝ d c ∨ (q ∈ segment ℝ d a ∧ q ≠ a) ∨ (q ∈ segment ℝ c b ∧ q ≠ b)) →
      False := fun h₁ h₂ => not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd h₁ h₂
  have hsab : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a b → False := fun h =>
    hnot (Or.inl (hq hp'e h)) hp'
  have hscd : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ d c → False := fun h =>
    hnot hp (Or.inl (hq hpe h))
  have hsac : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ c a →
      c ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ c a := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpc : p' = c
    · exact hpc ▸ hp'e
    · have h' : p' ∈ segment ℝ a c := by
        rw [segment_symm]
        exact hq hp'e h
      exact (hnot (Or.inr (Or.inl ⟨h', hpc⟩)) hp').elim
  have hsad : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a d →
      a ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a d := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpa : p = a
    · exact hpa ▸ hpe
    · have h' : p ∈ segment ℝ d a := by
        rw [segment_symm]
        exact hq hpe h
      exact (hnot hp (Or.inr (Or.inl ⟨h', hpa⟩))).elim
  have hsbc : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ b c →
      b ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ b c := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpb : p = b
    · exact hpb ▸ hpe
    · have h' : p ∈ segment ℝ c b := by
        rw [segment_symm]
        exact hq hpe h
      exact (hnot hp (Or.inr (Or.inr ⟨h', hpb⟩))).elim
  have hsbd : convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ d b →
      d ∈ e.1 ∧ convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ d b := by
    intro h
    refine ⟨?_, h⟩
    by_cases hpd : p' = d
    · exact hpd ▸ hp'e
    · have h' : p' ∈ segment ℝ b d := by
        rw [segment_symm]
        exact hq hp'e h
      exact (hnot (Or.inr (Or.inr ⟨h', hpd⟩)) hp').elim
  have hsw : ∀ {u v : E3}, convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ u v →
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ v u := fun h => by
    rwa [segment_symm]
  rw [htabcd] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hxy
    | exact (hsab hconv).elim
    | exact (hsab (hsw hconv)).elim
    | exact (hscd hconv).elim
    | exact (hscd (hsw hconv)).elim
    | exact Or.inr (Or.inr (Or.inl (hsac hconv)))
    | exact Or.inr (Or.inr (Or.inl (hsac (hsw hconv))))
    | exact Or.inl (hsad hconv)
    | exact Or.inl (hsad (hsw hconv))
    | exact Or.inr (Or.inl (hsbc hconv))
    | exact Or.inr (Or.inl (hsbc (hsw hconv)))
    | exact Or.inr (Or.inr (Or.inr (hsbd hconv)))
    | exact Or.inr (Or.inr (Or.inr (hsbd (hsw hconv))))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraClaws.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraHoles.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}

theorem Section34CompactCutFrame.disjoint_interior_vertexBallImage
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {w u : Section34CompactVertexIndex K K'} (hwu : w ≠ u) :
    Disjoint (interior (section34CompactVertexBallImage src f₁ w))
      (section34CompactVertexBallImage src f₁ u) := by
  refine Set.disjoint_left.mpr fun z hz hzu => ?_
  obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ hwu (interior_subset hz) hzu
  have hwe := hcut.subset_of_mem_splitDiskImage hf₁ hze (interior_subset hz)
  exact (hcut.splitDiskImage_subset_frontier hf₁ hwe hze).2 hz

theorem Section34CompactCutFrame.splitDiskImage_subset_frontier_clawBall
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {t : Finset E3} (ht : t ∈ K.faces) {a b c d : E3} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
    (hd : d ∈ t) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) {e : Section34CompactEdgeIndex K K'} {w w' : Section34CompactVertexIndex K K'}
    {p p' : E3} (hw : w.1 = {p}) (hw' : w'.1 = {p'})
    (hp : p ∈ segment ℝ a b ∨ (p ∈ segment ℝ a c ∧ p ≠ c) ∨ (p ∈ segment ℝ b d ∧ p ≠ d))
    (hp' : p' ∈ segment ℝ d c ∨ (p' ∈ segment ℝ d a ∧ p' ≠ a) ∨
      (p' ∈ segment ℝ c b ∧ p' ≠ b))
    (hwe : w.1 ⊆ e.1) (hw'e : w'.1 ⊆ e.1) :
    section34CompactSplitDiskImage src f₁ e ⊆
        section34CompactClawBall (section34CompactVertexBallImage src f₁) a b c d ∩
          section34CompactClawBall (section34CompactVertexBallImage src f₁) d c a b ∧
      section34CompactSplitDiskImage src f₁ e ⊆
        frontier (section34CompactClawBall (section34CompactVertexBallImage src f₁) a b c d) ∧
      section34CompactSplitDiskImage src f₁ e ⊆
        frontier (section34CompactClawBall (section34CompactVertexBallImage src f₁) d c a b) ∧
      section34CompactSplitDiskImage src f₁ e \ section34CompactSplitDiskImage srcBd f₁ e ⊆
        interior (section34CompactClawBall (section34CompactVertexBallImage src f₁) a b c d ∪
          section34CompactClawBall (section34CompactVertexBallImage src f₁) d c a b) := by
  set V := section34CompactVertexBallImage src f₁
  set B₁ := section34CompactClawBall V a b c d
  set B₂ := section34CompactClawBall V d c a b
  have hnot : ∀ {q : E3},
      (q ∈ segment ℝ a b ∨ (q ∈ segment ℝ a c ∧ q ≠ c) ∨ (q ∈ segment ℝ b d ∧ q ≠ d)) →
      (q ∈ segment ℝ d c ∨ (q ∈ segment ℝ d a ∧ q ≠ a) ∨ (q ∈ segment ℝ c b ∧ q ≠ b)) →
      False := fun h₁ h₂ => not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd h₁ h₂
  have hww : w ≠ w' := by
    intro h
    have hpp : p = p' := by
      rw [h, hw'] at hw
      exact (Finset.singleton_injective hw).symm
    rw [hpp] at hp
    exact hnot hp hp'
  have hwB₁ : V w ⊆ B₁ := fun z hz => mem_iUnion₂.mpr ⟨w, ⟨p, hw, hp⟩, hz⟩
  have hw'B₂ : V w' ⊆ B₂ := fun z hz => mem_iUnion₂.mpr ⟨w', ⟨p', hw', hp'⟩, hz⟩
  have hE : V w ∩ V w' = section34CompactSplitDiskImage src f₁ e :=
    hcut.vertexBallImage_inter_eq_splitDiskImage hf₁ hww hwe hw'e
  have hint₁ : Disjoint (interior (V w')) B₁ := by
    refine Set.disjoint_left.mpr fun z hz hzB => ?_
    obtain ⟨u, ⟨q, hu, hq⟩, hzu⟩ := mem_iUnion₂.mp hzB
    have hu' : w' ≠ u := by
      intro h
      rw [← h, hw'] at hu
      rw [← Finset.singleton_injective hu] at hq
      exact hnot hq hp'
    exact Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hu') hz hzu
  have hint₂ : Disjoint (interior (V w)) B₂ := by
    refine Set.disjoint_left.mpr fun z hz hzB => ?_
    obtain ⟨u, ⟨q, hu, hq⟩, hzu⟩ := mem_iUnion₂.mp hzB
    have hu' : w ≠ u := by
      intro h
      rw [← h, hw] at hu
      rw [← Finset.singleton_injective hu] at hq
      exact hnot hp hq
    exact Set.disjoint_left.mp (hcut.disjoint_interior_vertexBallImage hf₁ hu') hz hzu
  have hfr : ∀ {P W : Set E3}, P ⊆ closure (interior W) → Disjoint (interior W) B₁ →
      P ⊆ B₁ → P ⊆ frontier B₁ := by
    intro P W hPW hWB hPB z hz
    refine ⟨subset_closure (hPB hz), fun hzi => ?_⟩
    obtain ⟨y, hyo, hyW⟩ := mem_closure_iff.mp (hPW hz) _ isOpen_interior hzi
    exact Set.disjoint_left.mp hWB hyW (interior_subset hyo)
  have hfr₂ : ∀ {P W : Set E3}, P ⊆ closure (interior W) → Disjoint (interior W) B₂ →
      P ⊆ B₂ → P ⊆ frontier B₂ := by
    intro P W hPW hWB hPB z hz
    refine ⟨subset_closure (hPB hz), fun hzi => ?_⟩
    obtain ⟨y, hyo, hyW⟩ := mem_closure_iff.mp (hPW hz) _ isOpen_interior hzi
    exact Set.disjoint_left.mp hWB hyW (interior_subset hyo)
  have hVw : IsPLBall 3 (V w) := (hcut.isPLCellOn_vertexBallImage hf₁ w).isPLBall_three
  have hVw' : IsPLBall 3 (V w') := (hcut.isPLCellOn_vertexBallImage hf₁ w').isPLBall_three
  have hEfw : section34CompactSplitDiskImage src f₁ e ⊆ frontier (V w) :=
    hcut.splitDiskImage_subset_frontier hf₁ hwe
  have hEfw' : section34CompactSplitDiskImage src f₁ e ⊆ frontier (V w') :=
    hcut.splitDiskImage_subset_frontier hf₁ hw'e
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by simp
  have hcl : ∀ W : Set E3, IsPLBall 3 W → frontier W ⊆ closure (interior W) := fun W hW => by
    rw [hW.closure_interior_of_finrank hdim]
    exact hW.isPolyhedron.isClosed.frontier_subset
  have hEB : section34CompactSplitDiskImage src f₁ e ⊆ B₁ ∩ B₂ := by
    rw [← hE]
    exact inter_subset_inter hwB₁ hw'B₂
  refine ⟨hEB, hfr (hEfw'.trans (hcl _ hVw')) hint₁ (hEB.trans inter_subset_left),
    hfr₂ (hEfw.trans (hcl _ hVw)) hint₂ (hEB.trans inter_subset_right), ?_⟩
  obtain ⟨q, hq, hqb⟩ :=
    (hcut.isPLCellOn_splitDiskImage hf₁ e).exists_isPLHomeomorphOn_stdSimplex
  rw [hqb]
  exact (sdiff_subset_interior_union_of_inter_eq hVw hVw' hq hE hEfw hEfw').trans
    (interior_mono (union_subset_union hwB₁ hw'B₂))

theorem exists_vertexIndex_pair_of_mem_edgeIndex
    (e : Section34CompactEdgeIndex K K') {u : E3} (hu : u ∈ e.1) :
    ∃ (w w' : Section34CompactVertexIndex K K') (p' : E3), w.1 = {u} ∧ w'.1 = {p'} ∧
      p' ∈ e.1 ∧ p' ≠ u ∧ w.1 ⊆ e.1 ∧ w'.1 ⊆ e.1 := by
  classical
  obtain ⟨p', hp', hsub⟩ := exists_subset_pair_of_card_le_two e.2.2.1.le hu
  have hp'u : p' ≠ u := by
    intro h
    rw [h] at hsub
    have hcard : e.1.card ≤ ({u} : Finset E3).card := by
      refine Finset.card_le_card fun z hz => ?_
      have hz' := hsub (Finset.mem_coe.mpr hz)
      simp only [mem_insert_iff, mem_singleton_iff, or_self] at hz'
      exact Finset.mem_singleton.mpr hz'
    rw [e.2.2.1, Finset.card_singleton] at hcard
    omega
  have hvert : ∀ {q : E3}, q ∈ e.1 → ∃ w : Section34CompactVertexIndex K K', w.1 = {q} :=
    fun hq => exists_section34CompactVertexIndex_eq_singleton
      (K'.down_closed e.2.1 (Finset.singleton_subset_iff.mpr hq) (Finset.singleton_nonempty _))
      (e.2.2.2 (subset_convexHull ℝ _ hq))
  obtain ⟨w, hw⟩ := hvert hu
  obtain ⟨w', hw'⟩ := hvert hp'
  refine ⟨w, w', p', hw, hw', hp', hp'u, ?_, ?_⟩
  · rw [hw]
    exact Finset.singleton_subset_iff.mpr hu
  · rw [hw']
    exact Finset.singleton_subset_iff.mpr hp'

theorem Section34CompactCutFrame.clawBall_inter_clawBall
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    {t : Finset E3} (ht : t ∈ K.faces) {a b c d : E3} (htabcd : t = {a, b, c, d})
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {ea eb ec ed : Section34CompactEdgeIndex K K'}
    (hea : ∀ e : Section34CompactEdgeIndex K K', a ∈ e.1 →
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ a d → e = ea)
    (heb : ∀ e : Section34CompactEdgeIndex K K', b ∈ e.1 →
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ b c → e = eb)
    (hec : ∀ e : Section34CompactEdgeIndex K K', c ∈ e.1 →
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ c a → e = ec)
    (hed : ∀ e : Section34CompactEdgeIndex K K', d ∈ e.1 →
      convexHull ℝ (e.1 : Set E3) ⊆ segment ℝ d b → e = ed) :
    section34CompactClawBall (section34CompactVertexBallImage src f₁) a b c d ∩
        section34CompactClawBall (section34CompactVertexBallImage src f₁) d c a b ⊆
      section34CompactSplitDiskImage src f₁ ea ∪ section34CompactSplitDiskImage src f₁ eb ∪
        section34CompactSplitDiskImage src f₁ ec ∪ section34CompactSplitDiskImage src f₁ ed := by
  have ha : a ∈ t := by rw [htabcd]; simp
  have hb : b ∈ t := by rw [htabcd]; simp
  have hc : c ∈ t := by rw [htabcd]; simp
  have hd : d ∈ t := by rw [htabcd]; simp
  rintro z ⟨hz1, hz2⟩
  obtain ⟨w, ⟨p, hw, hp⟩, hzw⟩ := mem_iUnion₂.mp hz1
  obtain ⟨w', ⟨p', hw', hp'⟩, hzw'⟩ := mem_iUnion₂.mp hz2
  have hww : w ≠ w' := by
    intro h
    rw [h, hw'] at hw
    rw [Finset.singleton_injective hw] at hp'
    exact not_mem_claw_and_mem_claw ht ha hb hc hd hab hac had hbc hbd hcd hp hp'
  obtain ⟨e, hze⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ hww hzw hzw'
  have hpe : p ∈ e.1 := hcut.subset_of_mem_splitDiskImage hf₁ hze hzw
    (by rw [hw]; exact Finset.mem_singleton_self p)
  have hp'e : p' ∈ e.1 := hcut.subset_of_mem_splitDiskImage hf₁ hze hzw'
    (by rw [hw']; exact Finset.mem_singleton_self p')
  rcases hcut.mem_segment_of_mem_claw_of_mem_claw ht htabcd hab hac had hbc hbd hcd hpe hp'e hp
    hp' with h | h | h | h
  · rw [hea e h.1 h.2] at hze
    exact Or.inl (Or.inl (Or.inl hze))
  · rw [heb e h.1 h.2] at hze
    exact Or.inl (Or.inl (Or.inr hze))
  · rw [hec e h.1 h.2] at hze
    exact Or.inl (Or.inr hze)
  · rw [hed e h.1 h.2] at hze
    exact Or.inr hze

theorem vertexBallImage_subset_clawBall_union
    {t : Finset E3} (ht : t ∈ K.faces) {a b c d : E3} (htabcd : t = {a, b, c, d})
    {w : Section34CompactVertexIndex K K'} (hw : Section34Incident w.1 t) :
    section34CompactVertexBallImage src f₁ w ⊆
      section34CompactClawBall (section34CompactVertexBallImage src f₁) a b c d ∪
        section34CompactClawBall (section34CompactVertexBallImage src f₁) d c a b := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp w.2.2.1
  have hpw : p ∈ (w.1 : Set E3) := by
    rw [hp]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self p)
  obtain ⟨x, hx, y, hy, hpxy⟩ := exists_mem_segment_of_mem_convexHull_graphSkeleton ht (hw hpw)
    (w.2.2.2 (subset_convexHull ℝ _ hpw))
  intro z hz
  rcases mem_claw_or_mem_claw_of_mem_segment htabcd hx hy hpxy with h | h
  · exact Or.inl (mem_iUnion₂.mpr ⟨w, ⟨p, hp, h⟩, hz⟩)
  · exact Or.inr (mem_iUnion₂.mpr ⟨w, ⟨p, hp, h⟩, hz⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraHoles.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactFaceRuns.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem mem_convexHull_inter_of_mem_segment {s : Finset E3} (hs : s ∈ K.faces) {u v x : E3}
    (huv : ({u, v} : Finset E3) ∈ K.faces) (hx : x ∈ segment ℝ u v)
    (hxs : x ∈ convexHull ℝ (s : Set E3)) :
    x ∈ convexHull ℝ ((({u, v} : Finset E3) ∩ s : Finset E3) : Set E3) := by
  classical
  have h := K.inter_subset_convexHull huv hs
    ⟨by rw [Finset.coe_pair, convexHull_pair]; exact hx, hxs⟩
  rwa [← Finset.coe_inter] at h

theorem Section34CompactFaceDiskFamily.faceDisk_inter_splitDiskImage_subset
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (s : Section34CompactSimplexIndex K 3) (e : Section34CompactEdgeIndex K K') :
    tgtD s ∩ section34CompactSplitDiskImage src f₁ e ⊆
      tgtDBd s ∩ section34CompactSplitDiskImage srcBd f₁ e := by
  obtain ⟨-, -, hD3, hD4, -⟩ := hdisk
  rintro z ⟨hzD, hzE⟩
  obtain ⟨w, w', -, -, hE⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hzE' := hzE
  rw [hE] at hzE'
  have hzV : z ∈ ⋃ u, section34CompactVertexBallImage src f₁ u := mem_iUnion.mpr ⟨w, hzE'.1⟩
  have hzDb : z ∈ tgtDBd s := by
    rw [← hD3 s]
    exact ⟨hzD, hzV⟩
  refine ⟨hzDb, ?_⟩
  by_contra hzb
  exact (hD4 s hzDb).2 (hcut.splitDiskImage_sdiff_subset_interior hf₁ e ⟨hzE, hzb⟩)

theorem Section34CompactFaceDiskFamily.faceDisk_inter_splitDiskImage_eq
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (p : Section34CompactMarkIndex K K') :
    tgtD p.1.1 ∩ section34CompactSplitDiskImage src f₁ p.1.2 = tgtP p := by
  have hsub := hdisk.faceDisk_inter_splitDiskImage_subset hcut hf₁ p.1.1 p.1.2
  obtain ⟨hD1, -, -, -, -, -, -, -, -, hP10, -⟩ := hdisk
  apply Subset.antisymm
  · rw [← hP10 p]
    exact hsub
  · rw [← hP10 p]
    exact inter_subset_inter (hD1 p.1.1).boundary_subset
      (hcut.isPLCellOn_splitDiskImage hf₁ p.1.2).boundary_subset

theorem Section34CompactFaceDiskFamily.faceDisk_inter_splitDiskImage_eq_empty
    (hcut : Section34CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {s : Section34CompactSimplexIndex K 3} {e : Section34CompactEdgeIndex K K'}
    (hse : ¬ Section34Incident e.1 s.1) :
    tgtD s ∩ section34CompactSplitDiskImage src f₁ e = ∅ := by
  have hsub := hdisk.faceDisk_inter_splitDiskImage_subset hcut hf₁ s e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hP11, -⟩ := hdisk
  exact subset_eq_empty hsub (hP11 s e hse)

theorem Section34CompactFaceDiskFamily.faceDisk_inter_vertexBallImage_eq
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (a : Section34CompactArcIndex K K') :
    tgtD a.1.1 ∩ section34CompactVertexBallImage src f₁ a.1.2 = tgtA a := by
  obtain ⟨hD1, -, hD3, -, -, -, hA7, -⟩ := hdisk
  rw [← hA7 a]
  apply Subset.antisymm
  · rintro z ⟨hzD, hzV⟩
    refine ⟨?_, hzV⟩
    rw [← hD3 a.1.1]
    exact ⟨hzD, mem_iUnion.mpr ⟨a.1.2, hzV⟩⟩
  · exact inter_subset_inter_left _ (hD1 a.1.1).boundary_subset

theorem Section34CompactFaceDiskFamily.exists_mem_faceArc_notMem_splitDiskImage
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (a : Section34CompactArcIndex K K') :
    ∃ z ∈ tgtA a, ∀ e : Section34CompactEdgeIndex K K',
      z ∉ section34CompactSplitDiskImage src f₁ e := by
  obtain ⟨-, -, -, -, -, hA6, -, -, -, -, -, hA12⟩ := hdisk
  obtain ⟨γ, hγ, hγb⟩ := (hA6 a).exists_isPLHomeomorphOn_Icc
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨γ (1 / 2), hγ.bijOn.mapsTo hhalf, fun e hze => ?_⟩
  have hb : γ (1 / 2) ∈ tgtABd a := by
    rw [hA12 a]
    exact ⟨hγ.bijOn.mapsTo hhalf, mem_iUnion.mpr ⟨e, hze⟩⟩
  rw [hγb] at hb
  rcases hb with h | h
  · have := hγ.bijOn.injOn hhalf ⟨le_rfl, zero_le_one⟩ h
    norm_num at this
  · have := hγ.bijOn.injOn hhalf ⟨zero_le_one, le_rfl⟩ (mem_singleton_iff.mp h)
    norm_num at this

theorem Section34CompactFaceDiskFamily.exists_arcs_of_inter_eq_pair
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    (s : Section34CompactSimplexIndex K 3) {B₁ B₂ : Set E3} (hB₁ : IsClosed B₁)
    (hB₂ : IsClosed B₂) (hcover : tgtDBd s ⊆ B₁ ∪ B₂)
    (hsub : B₁ ∪ B₂ ⊆ ⋃ w, section34CompactVertexBallImage src f₁ w) {p q : E3} (hpq : p ≠ q)
    (hinter : tgtD s ∩ B₁ ∩ B₂ = {p, q}) (hne₁ : ((tgtD s ∩ B₁) \ {p, q}).Nonempty)
    (hne₂ : ((tgtD s ∩ B₂) \ {p, q}).Nonempty) :
    tgtDBd s = tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ ∧
      (∃ γ₁ : ℝ → E3, IsPLHomeomorphOn γ₁ (Icc 0 1) (tgtD s ∩ B₁) ∧ γ₁ 0 = p ∧ γ₁ 1 = q) ∧
      ∃ γ₂ : ℝ → E3, IsPLHomeomorphOn γ₂ (Icc 0 1) (tgtD s ∩ B₂) ∧ γ₂ 0 = p ∧ γ₂ 1 = q := by
  obtain ⟨hD1, -, hD3, -⟩ := hdisk
  have hDc : IsClosed (tgtD s) := (hD1 s).isPolyhedron.isClosed
  have hunion : tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ = tgtDBd s := by
    rw [← inter_union_distrib_left]
    apply Subset.antisymm
    · rw [← hD3 s]
      exact inter_subset_inter_right _ hsub
    · exact subset_inter (hD1 s).boundary_subset hcover
  have hS : IsPLSphere 1 (tgtDBd s) := (hD1 s).isPLSphere_one_of_two
  have hinter' : tgtD s ∩ B₁ ∩ (tgtD s ∩ B₂) = {p, q} := by
    rw [← hinter]
    ext z
    simp only [mem_inter_iff]
    tauto
  have hinter'' : tgtD s ∩ B₂ ∩ (tgtD s ∩ B₁) = {p, q} := by
    rw [inter_comm]
    exact hinter'
  refine ⟨hunion.symm, ?_, ?_⟩
  · exact hS.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair (hDc.inter hB₁)
      (hDc.inter hB₂) hunion hpq hinter' hne₁ hne₂
  · rw [union_comm] at hunion
    exact hS.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair (hDc.inter hB₂)
      (hDc.inter hB₁) hunion hpq hinter'' hne₂ hne₁

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactFaceRuns.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraCircle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : Section34CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}
  {fblBd tgtD tgtDBd : Section34CompactSimplexIndex K 3 → Set E3}
  {tgtA tgtABd : Section34CompactArcIndex K K' → Set E3}
  {tgtP : Section34CompactMarkIndex K K' → Set E3}

theorem Section34CompactFaceDiskFamily.exists_arcs_of_holes
    (hdisk : Section34CompactFaceDiskFamily K K' (section34CompactVertexBallImage src f₁)
      (section34CompactSplitDiskImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fblBd tgtD tgtDBd tgtA tgtABd tgtP)
    {B₁ B₂ : Set E3} (hB₁ : IsClosed B₁) (hB₂ : IsClosed B₂)
    (hsub : B₁ ∪ B₂ ⊆ ⋃ w, section34CompactVertexBallImage src f₁ w) {H : Fin 4 → Set E3}
    (hHE : ∀ k, ∃ e : Section34CompactEdgeIndex K K', H k = section34CompactSplitDiskImage src f₁ e)
    (h12 : B₁ ∩ B₂ = ⋃ k, H k) (s : Section34CompactSimplexIndex K 3)
    (hcov : ∀ w : Section34CompactVertexIndex K K', Section34Incident w.1 s.1 →
      section34CompactVertexBallImage src f₁ w ⊆ B₁ ∪ B₂)
    {i j : Fin 4} {p q : E3} (hHi : tgtD s ∩ H i = {p}) (hHj : tgtD s ∩ H j = {q})
    (hHij : Disjoint (H i) (H j)) (hHo : ∀ k, k ≠ i → k ≠ j → tgtD s ∩ H k = ∅)
    {w₁ w₂ : Section34CompactVertexIndex K K'} (hw₁ : Section34Incident w₁.1 s.1)
    (hw₂ : Section34Incident w₂.1 s.1) (hV₁ : section34CompactVertexBallImage src f₁ w₁ ⊆ B₁)
    (hV₂ : section34CompactVertexBallImage src f₁ w₂ ⊆ B₂) :
    p ≠ q ∧ tgtDBd s = tgtD s ∩ B₁ ∪ tgtD s ∩ B₂ ∧ tgtD s ∩ B₁ ∩ (tgtD s ∩ B₂) = {p, q} ∧
      (∃ γ₁ : ℝ → E3, IsPLHomeomorphOn γ₁ (Icc 0 1) (tgtD s ∩ B₁) ∧ γ₁ 0 = p ∧ γ₁ 1 = q) ∧
      ∃ γ₂ : ℝ → E3, IsPLHomeomorphOn γ₂ (Icc 0 1) (tgtD s ∩ B₂) ∧ γ₂ 0 = p ∧ γ₂ 1 = q := by
  have hpH : p ∈ H i := (hHi.symm.subset (mem_singleton p)).2
  have hqH : q ∈ H j := (hHj.symm.subset (mem_singleton q)).2
  have hpD : p ∈ tgtD s := (hHi.symm.subset (mem_singleton p)).1
  have hqD : q ∈ tgtD s := (hHj.symm.subset (mem_singleton q)).1
  have hpq : p ≠ q := fun h => Set.disjoint_left.mp hHij hpH (by rw [h]; exact hqH)
  have hinter : tgtD s ∩ B₁ ∩ B₂ = {p, q} := by
    apply Subset.antisymm
    · rintro z ⟨⟨hzD, hz1⟩, hz2⟩
      have hz12 : z ∈ B₁ ∩ B₂ := ⟨hz1, hz2⟩
      rw [h12] at hz12
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz12
      by_cases hki : k = i
      · subst hki
        exact Or.inl (hHi.subset ⟨hzD, hk⟩)
      · by_cases hkj : k = j
        · subst hkj
          exact Or.inr (hHj.subset ⟨hzD, hk⟩)
        · have h0 : z ∈ tgtD s ∩ H k := ⟨hzD, hk⟩
          rw [hHo k hki hkj] at h0
          exact h0.elim
    · have hHB : ∀ k, H k ⊆ B₁ ∩ B₂ := fun k => by
        rw [h12]
        exact subset_iUnion H k
      rintro z (rfl | rfl)
      · exact ⟨⟨hpD, (hHB i hpH).1⟩, (hHB i hpH).2⟩
      · exact ⟨⟨hqD, (hHB j hqH).1⟩, (hHB j hqH).2⟩
  have hcover : tgtDBd s ⊆ B₁ ∪ B₂ := by
    obtain ⟨-, -, hD3, -, -, -, -, hD8, -⟩ := hdisk
    intro z hz
    rw [← hD3 s] at hz
    obtain ⟨w, hzw⟩ := mem_iUnion.mp hz.2
    refine hcov w ?_ hzw
    by_contra hns
    have h0 : z ∈ tgtD s ∩ section34CompactVertexBallImage src f₁ w := ⟨hz.1, hzw⟩
    rw [hD8 s w hns] at h0
    exact h0
  have hne : ∀ {B : Set E3} {w : Section34CompactVertexIndex K K'},
      Section34Incident w.1 s.1 → section34CompactVertexBallImage src f₁ w ⊆ B →
      ((tgtD s ∩ B) \ {p, q}).Nonempty := by
    intro B w hw hVB
    obtain ⟨z, hzA, hzE⟩ := hdisk.exists_mem_faceArc_notMem_splitDiskImage ⟨(s, w), hw⟩
    have hzDV := (hdisk.faceDisk_inter_vertexBallImage_eq ⟨(s, w), hw⟩).symm.subset hzA
    refine ⟨z, ⟨hzDV.1, hVB hzDV.2⟩, ?_⟩
    rintro (rfl | rfl)
    · obtain ⟨e, he⟩ := hHE i
      exact hzE e (by rw [← he]; exact hpH)
    · obtain ⟨e, he⟩ := hHE j
      exact hzE e (by rw [← he]; exact hqH)
  obtain ⟨hDb, hγ₁, hγ₂⟩ := hdisk.exists_arcs_of_inter_eq_pair s hB₁ hB₂ hcover hsub hpq hinter
    (hne hw₁ hV₁) (hne hw₂ hV₂)
  refine ⟨hpq, hDb, ?_, hγ₁, hγ₂⟩
  rw [← hinter]
  ext z
  simp only [mem_inter_iff]
  tauto

theorem exists_split_of_four_runs {B₁ : Set E3} (hB₁ : IsPLBall 3 B₁) {H r : Fin 4 → Set E3}
    {rH : Fin 4 → (Fin 3 → ℝ) → E3} {ρ : Fin 4 → ℝ → E3}
    (hrH : ∀ k, IsPLHomeomorphOn (rH k) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H k))
    (hHB : ∀ k, H k ⊆ frontier B₁) (hHdisj : Pairwise fun k l => Disjoint (H k) (H l))
    (hρ : ∀ k, IsPLHomeomorphOn (ρ k) (Icc 0 1) (r k)) (hrB : ∀ k, r k ⊆ frontier B₁)
    (hrr : Pairwise fun k l => Disjoint (r k) (r l))
    (hout : ∀ k, r k ∩ H k = {ρ k 1}) (hin : ∀ k, r (k + 1) ∩ H k = {ρ (k + 1) 0})
    (hfar : ∀ k l, l ≠ k → l + 1 ≠ k → r k ∩ H l = ∅)
    (hbout : ∀ k, ρ k 1 ∈ rH k '' stdSimplexBoundary 2)
    (hbin : ∀ k, ρ (k + 1) 0 ∈ rH k '' stdSimplexBoundary 2) :
    ∃ (X Y : Set E3) (qX qY : (Fin 3 → ℝ) → E3) (β : Fin 4 → Set E3) (σ : Fin 4 → ℝ → E3),
      IsPLHomeomorphOn qX (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) X ∧
      IsPLHomeomorphOn qY (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Y ∧
      X ∪ Y ∪ (⋃ k, H k) = frontier B₁ ∧ X ∩ Y = ⋃ k, r k ∧
      (∀ k, IsPLHomeomorphOn (σ k) (Icc 0 1) (β k)) ∧
      (∀ k, β k ⊆ rH k '' stdSimplexBoundary 2) ∧
      (∀ k, (X ∩ H k = β k ∧ Y ∩ H k = closure (rH k '' stdSimplexBoundary 2 \ β k)) ∨
        (X ∩ H k = closure (rH k '' stdSimplexBoundary 2 \ β k) ∧ Y ∩ H k = β k)) ∧
      qX '' stdSimplexBoundary 2 = (⋃ k, r k) ∪ ⋃ k, (X ∩ H k) ∧
      qY '' stdSimplexBoundary 2 = (⋃ k, r k) ∪ ⋃ k, (Y ∩ H k) := by
  have hbH : ∀ k, rH k '' stdSimplexBoundary 2 ⊆ H k := fun k => by
    rw [← (hrH k).image_eq]
    exact image_mono fun x hx => hx.1
  have hne : ∀ k, ρ k 1 ≠ ρ (k + 1) 0 := by
    intro k h
    have h1 : ρ k 1 ∈ r k := (hρ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
    have h2 : ρ (k + 1) 0 ∈ r (k + 1) := (hρ (k + 1)).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
    have hk : k ≠ k + 1 := by
      fin_cases k <;> decide
    exact Set.disjoint_left.mp (hrr hk) h1 (h ▸ h2)
  have harc : ∀ k, ∃ (β : Set E3) (σ : ℝ → E3), IsPLHomeomorphOn σ (Icc 0 1) β ∧
      σ 0 = ρ k 1 ∧ σ 1 = ρ (k + 1) 0 ∧ β ⊆ rH k '' stdSimplexBoundary 2 := by
    intro k
    obtain ⟨A, B', γ, δ', h⟩ := exists_arc_decomposition_of_isPLSphere_one
      ((hrH k).isPLSphere_image_stdSimplexBoundary (n := 1)) (hbout k) (hbin k) (hne k)
    obtain ⟨hγ, -, hγ0, hγ1, -, -, hAB, -⟩ := h
    refine ⟨A, γ, hγ, hγ0, hγ1, ?_⟩
    rw [← hAB]
    exact subset_union_left
  choose β σ hσ hσ0 hσ1 hβb using harc
  have hβH : ∀ k, β k ⊆ H k := fun k => (hβb k).trans (hbH k)
  have hρ0 : ∀ k, ρ k 0 ∈ r k := fun k => (hρ k).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hρ1 : ∀ k, ρ k 1 ∈ r k := fun k => (hρ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hσ0m : ∀ k, σ k 0 ∈ β k := fun k => (hσ k).bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
  have hσ1m : ∀ k, σ k 1 ∈ β k := fun k => (hσ k).bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
  have hrβ : ∀ k, r k ∩ β k = {ρ k 1} := by
    intro k
    apply Subset.antisymm
    · rw [← hout k]
      exact inter_subset_inter_right _ (hβH k)
    · rintro z rfl
      exact ⟨hρ1 k, hσ0 k ▸ hσ0m k⟩
  have hβr : ∀ k, β k ∩ r (k + 1) = {σ k 1} := by
    intro k
    rw [hσ1 k]
    apply Subset.antisymm
    · rw [← hin k, inter_comm (β k)]
      exact inter_subset_inter_right _ (hβH k)
    · rintro z rfl
      exact ⟨hσ1 k ▸ hσ1m k, hρ0 (k + 1)⟩
  have hJ := isPLSphere_one_iUnion_union_iUnion_of_fin_four hρ hσ hσ0 hσ1 hrβ hβr
    (fun k l hkl => hrr hkl) (fun k l hkl => (hHdisj hkl).mono (hβH k) (hβH l))
    (fun k l h1 h2 => by
      rw [Set.disjoint_iff_inter_eq_empty]
      exact subset_eq_empty (inter_subset_inter_right _ (hβH l)) (hfar k l h1 h2))
  set J := (⋃ k, r k) ∪ ⋃ k, β k
  have hJS : J ⊆ frontier B₁ :=
    union_subset (iUnion_subset hrB) (iUnion_subset fun k => (hβH k).trans (hHB k))
  have hends : ∀ k, ({σ k 0, σ k 1} : Set E3) ⊆ ⋃ l, r l := by
    intro k z hz
    rcases hz with rfl | hz
    · exact mem_iUnion.mpr ⟨k, hσ0 k ▸ hρ1 k⟩
    · rw [mem_singleton_iff.mp hz, hσ1 k]
      exact mem_iUnion.mpr ⟨k + 1, hρ0 (k + 1)⟩
  have hrHl : ∀ k l, r k ∩ H l ⊆ {σ l 0, σ l 1} := by
    intro k l z hz
    by_cases hlk : l = k
    · subst hlk
      rw [hout l] at hz
      rw [mem_singleton_iff.mp hz, ← hσ0 l]
      exact mem_insert _ _
    · by_cases hlk' : l + 1 = k
      · subst hlk'
        rw [hin l] at hz
        rw [mem_singleton_iff.mp hz, ← hσ1 l]
        exact mem_insert_of_mem _ (mem_singleton _)
      · rw [hfar k l hlk hlk'] at hz
        exact hz.elim
  have hHJ : ∀ k, H k ∩ J = β k := by
    intro k
    apply Subset.antisymm
    · rintro z ⟨hzH, hz | hz⟩
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hz
        rcases hrHl l k ⟨hl, hzH⟩ with h | h
        · rw [h]
          exact hσ0m k
        · rw [mem_singleton_iff.mp h]
          exact hσ1m k
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hz
        by_cases hlk : l = k
        · rw [← hlk]
          exact hl
        · exact absurd hzH (Set.disjoint_left.mp (hHdisj hlk) (hβH l hl))
    · intro z hz
      exact ⟨hβH k hz, Or.inr (mem_iUnion.mpr ⟨k, hz⟩)⟩
  obtain ⟨X, Y, qX, qY, hqX, hqY, hXY, hXYi, hXH, hqXb, hqYb⟩ :=
    hB₁.isPLSphere_frontier.exists_split_of_circle_caps hJ hJS hrH hHB hHdisj hσ hβb hHJ
  have hJβ : J \ ⋃ k, (β k \ {σ k 0, σ k 1}) = ⋃ k, r k := by
    apply Subset.antisymm
    · rintro z ⟨hz | hz, hzn⟩
      · exact hz
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hz
        by_contra hzr
        exact hzn (mem_iUnion.mpr ⟨k, hk, fun h => hzr (hends k h)⟩)
    · intro z hz
      refine ⟨Or.inl hz, fun h => ?_⟩
      obtain ⟨l, hl, hln⟩ := mem_iUnion.mp h
      obtain ⟨k, hk⟩ := mem_iUnion.mp hz
      exact hln (hrHl k l ⟨hk, hβH l hl⟩)
  rw [hJβ] at hXYi hqXb hqYb
  exact ⟨X, Y, qX, qY, β, σ, hqX, hqY, hXY, hXYi, hσ, hβb, hXH, hqXb, hqYb⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CompactTetraCircle.lean ======
