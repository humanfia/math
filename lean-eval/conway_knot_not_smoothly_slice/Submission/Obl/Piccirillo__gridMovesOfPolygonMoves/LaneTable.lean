import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.LaneReadings

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams

namespace FlatLanes

variable {V : Type*} [Fintype V] (P : FlatLanes V)

noncomputable def ranks (b : Bool) (j : ℤ) : V ≃ Fin (Fintype.card V) :=
  (exists_refinement (Fintype.equivFin V) (fun v => axis b (P.point v j))).choose

theorem refines (b : Bool) (j : ℤ) {v w : V} (lt : axis b (P.point v j)<axis b (P.point w j)) :
    P.ranks b j v<P.ranks b j w :=
  (exists_refinement (Fintype.equivFin V) (fun v => axis b (P.point v j))).choose_spec v w lt

noncomputable def rankPoint (v : V) (j : ℤ) : ℝ × ℝ :=
  (((P.ranks true j v).val:ℝ),((P.ranks false j v).val:ℝ))

theorem rankAxis (b : Bool) (v : V) (j : ℤ) : axis b (P.rankPoint v j)=((P.ranks b j v).val:ℝ) := by cases b <;> rfl

theorem rank_lt (b : Bool) (j : ℤ) {v w : V} (lt : axis b (P.point v j)<axis b (P.point w j)) :
    axis b (P.rankPoint v j)<axis b (P.rankPoint w j) := by
  rw [P.rankAxis,P.rankAxis]
  exact_mod_cast P.refines b j lt

/-- Resolve ties in inactive edges while retaining every strict comparison
between the actual physical section points. -/
noncomputable def ranked : FlatLanes V where
  left := P.left
  mid := P.mid
  right := P.right
  lm := P.lm
  mr := P.mr
  lr := P.lr
  band := P.band
  point := P.rankPoint
  ordered b j band := ⟨P.rank_lt b j (P.ordered b j band).1,P.rank_lt b j (P.ordered b j band).2⟩
  outside b j band v a c d := (P.outside b j band v a c d).imp (P.rank_lt b j) (P.rank_lt b j)

theorem ranked_separated : P.ranked.Separated := by
  intro b j v w eq
  apply (P.ranks b j).injective
  apply Fin.ext
  change axis b (P.rankPoint v j)=axis b (P.rankPoint w j) at eq
  rw [P.rankAxis,P.rankAxis] at eq
  exact_mod_cast eq

/-- Actual section charts agree with the table except along the interior
of the horizontal edge. Its point may lie anywhere in the endpoint interval. -/
structure Represents {V : Type*} (P : FlatLanes V) (C : SectionChart V) : Prop where
  kept : ∀ p, p.1≠P.mid ∨ C.cycle.slice p∉P.band → C.point p=P.point p.1 (C.cycle.slice p)
  between : ∀ b p, p.1=P.mid → C.cycle.slice p∈P.band →
    axis b (C.point p)∈Icc (axis b (P.point P.left (C.cycle.slice p))) (axis b (P.point P.right (C.cycle.slice p)))

namespace Represents

variable {P} {C : SectionChart V} (m : P.Represents C)

omit [Fintype V] in
private theorem mid_before (b : Bool) {j : ℤ} (hj : j∈P.band) {x : ℝ}
    (within : x∈Icc (axis b (P.point P.left j)) (axis b (P.point P.right j))) (w : V) (ne : w≠P.mid) :
    (x<axis b (P.point w j) → axis b (P.point P.mid j)<axis b (P.point w j)) ∧
    (axis b (P.point w j)<x → axis b (P.point w j)<axis b (P.point P.mid j)) := by
  obtain ⟨l,r⟩ := P.ordered b j hj
  by_cases a : w=P.left
  · subst w
    exact ⟨fun bad => (within.1.not_gt bad).elim,fun _ => l⟩
  by_cases c : w=P.right
  · subst w
    exact ⟨fun _ => r,fun bad => (within.2.not_gt bad).elim⟩
  rcases P.outside b j hj w a ne c with below|above
  · exact ⟨fun bad => (bad.asymm (below.trans_le within.1)).elim,fun _ => below.trans l⟩
  · exact ⟨fun _ => r.trans above,fun bad => (bad.asymm (within.2.trans_lt above)).elim⟩

include m in
omit [Fintype V] in
theorem order (b : Bool) (p q : C.cycle.Node) (same : C.cycle.slice p=C.cycle.slice q)
    (lt : axis b (C.point p)<axis b (C.point q)) :
    axis b (P.point p.1 (C.cycle.slice p))<axis b (P.point q.1 (C.cycle.slice q)) := by
  by_cases band : C.cycle.slice p∈P.band
  · have qb : C.cycle.slice q∈P.band := same ▸ band
    rw [←same]
    by_cases pm : p.1=P.mid
    · by_cases qm : q.1=P.mid
      · exact (lt.ne (congrArg (fun z => axis b (C.point z)) (C.cycle.node_eq_of_edge_slice (pm.trans qm.symm) same))).elim
      have hq := m.kept q (.inl qm)
      rw [hq,←same] at lt
      rw [pm]
      exact (mid_before b band (m.between b p pm band) q.1 qm).1 lt
    · have hp := m.kept p (.inl pm)
      rw [hp] at lt
      by_cases qm : q.1=P.mid
      · rw [qm,same]
        rw [same] at lt
        exact (mid_before b qb (m.between b q qm qb) p.1 pm).2 lt
      · rw [m.kept q (.inl qm),←same] at lt
        exact lt
  · rwa [←m.kept p (.inr band),←m.kept q (.inr (same ▸ band))]

include m in
/-- Every reading of the separated physical points also reads the finite
table on which the corner contractions operate. -/
theorem ranked_reading (distinct : ∀ b p q, C.cycle.slice p=C.cycle.slice q →
    axis b (C.point p)=axis b (C.point q) → p=q) {b : Bool} {G : Grid} (g : C.reads b G) :
    (P.ranked.chart C.cycle).reads b G := by
  let A := P.ranked.chart C.cycle
  let word : ChartEquiv A.cycle.blank C.cycle.blank := ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  apply reads_of_word word _ g
  change ∀ (b : Bool) (p q : C.cycle.Node), C.cycle.slice p=C.cycle.slice q →
    axis b (P.rankPoint p.1 (C.cycle.slice p))<axis b (P.rankPoint q.1 (C.cycle.slice q)) →
    axis b (C.point p)<axis b (C.point q)
  intro t p q same before
  rcases lt_trichotomy (axis t (C.point p)) (axis t (C.point q)) with good|tie|bad
  · exact good
  · obtain rfl := distinct t p q same tie
    exact (lt_irrefl _ before).elim
  · have rev := m.order t q p same.symm bad
    rw [←same] at before rev
    exact (before.asymm (P.rank_lt t _ rev)).elim

end Represents
end FlatLanes

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
