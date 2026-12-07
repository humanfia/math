import Submission.Obl.Piccirillo__leeRankStabilization.States

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue)
noncomputable section
open scoped Classical

def Clear {d : Diagram} (j : Crossing d) (s : Resolution d) (p : Node d) : Prop :=
  ∀ u, incident j u → circleOf s p ≠ circleOf s u

def Agrees {d : Diagram} (j : Crossing d) (a z : Enhancement d) : Prop :=
  ∀ p, Clear j a.1 p → a.2 (circleOf a.1 p) = z.2 (circleOf z.1 p)

namespace Curl
variable (C : Curl)

theorem all_nodes {P : Node C.new → Prop} :
    (∀ p, P p) ↔ (∀ (p : CutNode C.d), P (C.node p.1 p.2.castSucc)) ∧
      (∀ i, P (C.node i (Fin.last _))) := by
  constructor
  · intro h; exact ⟨fun _ => h _, fun _ => h _⟩
  · rintro ⟨h,g⟩ ⟨j,k⟩
    obtain ⟨i,rfl⟩ := C.lev.surjective j
    induction k using Fin.lastCases with
    | last => exact g i
    | cast k => exact h (i,k)

theorem clear_old_eq (j : Crossing C.d) (s : Resolution C.d) (v : Bool) (p : Node C.new) :
    Clear (C.old j) (C.extRes s v) p ↔ ∀ r : CutNode C.d, cutIncident j r →
      C.chart s v (circleOf _ p) ≠ Sum.inl (cut s r) := by
  unfold Clear
  rw [C.all_nodes]
  simp only [inc_extra_far,IsEmpty.forall_iff,implies_true,and_true]
  apply forall_congr'
  intro r
  rw [C.inc_old]
  change (_ → _ ≠ C.placed s v _ _) ↔ _
  rw [← (C.chart s v).injective.ne_iff,C.chart_old]

theorem clear_old (j : Crossing C.d) (s : Resolution C.d) (v : Bool) (p : CutNode C.d) :
    Clear (C.old j) (C.extRes s v) (C.node p.1 p.2.castSucc) ↔ Away j s p := by
  rw [C.clear_old_eq]
  change (∀ r, _ → C.chart _ _ (C.placed s v _ _) ≠ _) ↔ _
  simp only [chart_old,ne_eq,Sum.inl.injEq]
  rfl

theorem clear_last (j : Crossing C.d) (s : Resolution C.d) (v : Bool) (i : Level C.d) :
    Clear (C.old j) (C.extRes s v) (C.node i (Fin.last _)) ↔ v = true ∨ Away j s C.markNode := by
  rw [C.clear_old_eq]
  change (∀ r, _ → C.chart _ _ (C.placed s v _ _) ≠ _) ↔ _
  cases v <;> simp [extraCode,mark,Away]

theorem agrees_old (j : Crossing C.d) (a z : State C.d) (l u : Option Bool) (h : l.isSome = u.isSome) :
    Agrees (C.old j) (C.ext a l) (C.ext z u) ↔ Outside j a z ∧ l = u := by
  unfold Agrees
  rw [C.all_nodes]
  change ((∀ p : CutNode C.d, Clear _ (C.extRes _ _) _ → (C.ext a l).2 (C.placed _ _ _ _) = (C.ext z u).2 (C.placed _ _ _ _)) ∧
    ∀ i, Clear _ (C.extRes _ _) _ → (C.ext a l).2 (C.placed _ _ _ _) = (C.ext z u).2 (C.placed _ _ _ _)) ↔ _
  simp only [clear_old,clear_last,ext_label,ext_label_last]
  cases l <;> cases u <;> try contradiction
  · change (Outside j a z ∧ ∀ i : Level C.d, (false = true ∨ Away j a.1 C.markNode) → _ = _) ↔ Outside j a z ∧ none = (none : Option Bool)
    simp only [Bool.false_eq_true,false_or,and_true,Option.getD_none]
    exact ⟨And.left,fun ho => ⟨ho,fun _ => ho C.markNode⟩⟩
  · simp [Outside]

theorem edge_old (j : Crossing C.d) (s t : Resolution C.d) (v w : Bool) :
    cubeEdge (C.old j) (C.extRes s v) (C.extRes t w) ↔ cubeEdge j s t ∧ v = w := by
  have htip : C.tip ≠ C.old j := by intro h; have := congrArg Fin.val h; change C.d.word.length = j.val at this; omega
  constructor
  · rintro ⟨ha,hz,ho⟩
    refine ⟨⟨(C.ext_old s v j).symm.trans ha,(C.ext_old t w j).symm.trans hz,fun k hk => ?_⟩,?_⟩
    · simpa only [ext_old] using ho (C.old k) (by intro h; exact hk (Fin.castSucc_injective _ (C.lev.injective h)))
    · exact (C.bit_inj v w).mp (by simpa only [ext_tip] using ho _ htip)
  · rintro ⟨⟨ha,hz,ho⟩,rfl⟩
    refine ⟨by simpa only [ext_old],by simpa only [ext_old],?_⟩
    intro k hk
    obtain ⟨i,rfl⟩ := C.lev.surjective k
    induction i using Fin.lastCases with
    | last => exact (C.ext_tip s v).trans (C.ext_tip t v).symm
    | cast i => exact (C.ext_old s v i).trans ((ho i (fun h => hk (congrArg C.old h))).trans (C.ext_old t v i).symm)

theorem old_block (a z : State C.d) (l u : Option Bool) (j : Crossing C.d) :
    (cubeEdge (C.old j) (C.ext a l).1 (C.ext z u).1 ∧ saddleLabels (C.old j) (C.ext a l) (C.ext z u)) ↔
      (cubeEdge j a.1 z.1 ∧ saddle j a z) ∧ l = u := by
  change (cubeEdge _ (C.extRes _ _) (C.extRes _ _) ∧ Agrees _ _ _ ∧
    parityTest (Nat.card (Circle (C.extRes _ _))) (Nat.card (Circle (C.extRes _ _))) (xCount _) (xCount _)) ↔ _
  rw [C.edge_old]
  by_cases hv : l.isSome = u.isSome
  · rw [C.agrees_old _ _ _ _ _ hv]
    by_cases hl : l = u
    · subst u
      simp only [card_ext,count_ext,and_true]
      delta saddle parityTest
      apply and_congr_right; intro _
      apply and_congr_right; intro _
      cases l.getD false <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.add_zero] <;> omega
    · simp [hl]
  · have hn : l ≠ u := fun hh => hv (congrArg Option.isSome hh)
    simp [hv,hn]

theorem tip_edge (s t : Resolution C.d) (v w : Bool) :
    cubeEdge C.tip (C.extRes s v) (C.extRes t w) ↔
      (C.lastBit v = false ∧ C.lastBit w = true) ∧ s = t := by
  change (_ = _ ∧ _ = _ ∧ _) ↔ _
  rw [C.ext_tip,C.ext_tip]
  constructor
  · rintro ⟨h,g,f⟩
    refine ⟨⟨h,g⟩,funext fun j => ?_⟩
    have hn : C.old j ≠ C.tip := by intro he; have := congrArg Fin.val he; change j.val = C.d.word.length at this; omega
    simpa only [ext_old] using f (C.old j) hn
  · rintro ⟨⟨h,g⟩,rfl⟩
    refine ⟨h,g,fun k hk => ?_⟩
    obtain ⟨i,rfl⟩ := C.lev.surjective k
    induction i using Fin.lastCases with
    | last => exact (hk rfl).elim
    | cast j => exact (C.ext_old s v j).trans (C.ext_old s w j).symm

theorem clear_tip_eq (s : Resolution C.d) (v : Bool) (p : Node C.new) :
    Clear C.tip (C.extRes s v) p ↔
      C.chart s v (circleOf _ p) ≠ Sum.inl (C.mark s) ∧ C.chart s v (circleOf _ p) ≠ C.extraCode s v := by
  unfold Clear
  rw [C.all_nodes]
  change ((∀ r : CutNode C.d, incident C.tip _ → _ ≠ C.placed s v _ _) ∧
    ∀ i, incident C.tip _ → _ ≠ C.placed s v _ _) ↔ _
  simp only [inc_tip,at_tip,at_tip_last,and_true,← (C.chart s v).injective.ne_iff,chart_old,chart_last]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨h C.markNode ⟨Or.inr rfl,rfl⟩,g 0 (Or.inr rfl)⟩
  · rintro ⟨h,g⟩
    refine ⟨?_,fun _ _ => g⟩
    rintro ⟨i,k⟩ ⟨hi,hk⟩
    change k = C.right at hk
    subst k
    rcases hi with hi | hi <;> change i = _ at hi <;> subst i
    · simpa only [mark,markNode,cut_seam] using h
    · exact h

theorem agrees_tip (s : Resolution C.d) (a z : CutCircle s → Bool) (l u : Option Bool) :
    Agrees C.tip (C.ext ⟨s,a⟩ l) (C.ext ⟨s,z⟩ u) ↔ ∀ c ≠ C.mark s, a c = z c := by
  unfold Agrees
  rw [C.all_nodes]
  change ((∀ p : CutNode C.d, Clear _ (C.extRes _ _) _ → (C.ext _ l).2 (C.placed _ _ _ _) = (C.ext _ u).2 (C.placed _ _ _ _)) ∧
    ∀ i, Clear _ (C.extRes _ _) _ → (C.ext _ l).2 (C.placed _ _ _ _) = (C.ext _ u).2 (C.placed _ _ _ _)) ↔ _
  simp only [clear_tip_eq,show ∀ (i : Level C.d) k, circleOf (C.extRes s l.isSome) (C.node i k) = C.placed s l.isSome i k from fun _ _ => rfl,
    chart_old,chart_last,C.ext_label ⟨s,a⟩ l,C.ext_label ⟨s,z⟩ u,not_true_eq_false,and_false,IsEmpty.forall_iff,implies_true,and_true,ne_eq,Sum.inl.injEq]
  constructor
  · intro h c hc
    obtain ⟨p,rfl⟩ := Quot.exists_rep c
    apply h p
    have hp : cut s p ≠ C.mark s := hc
    cases l <;> simp [extraCode,hp]
  · intro h p hp; exact h _ hp.1

end Curl
end
end Submission.Obl.Piccirillo__leeRankStabilization
