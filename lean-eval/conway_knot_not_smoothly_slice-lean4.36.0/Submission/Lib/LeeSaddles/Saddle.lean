import Submission.Lib.BraidLee

namespace Submission.Lib.LeeSaddles

open Submission.Lib.BraidLee

variable {b : KnotBraid}

abbrev AgreeOff (j : Crossing b) (s t : Resolution b) := ∀ k ≠ j, s k = t k

def Meets (j : Crossing b) (s : Resolution b) (c : Circle s) : Prop :=
  ∃ p : Node b, incident j p ∧ circleOf s p = c

/-- An edge altered at one crossing has both endpoints in the crossing. -/
theorem joined_or_incident {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t)
    {p q : Node b} (hpq : joined s p q) : joined t p q ∨ incident j p ∧ incident j q := by
  obtain ⟨k, hk⟩ := hpq
  by_cases he : k = j
  · subst k
    rcases hk with ⟨hp, hq, hs, hv⟩ | ⟨_, hp, hq, hl⟩
    · by_cases ha : atCrossing j p.2
      · exact Or.inr ⟨⟨Or.inl hp, ha⟩, ⟨Or.inr hq, hs ▸ ha⟩⟩
      · exact Or.inl ⟨j, Or.inl ⟨hp, hq, hs, Or.inr ha⟩⟩
    · right
      rcases hl with ⟨hp', hq'⟩ | ⟨hp', hq'⟩
      · exact ⟨⟨Or.inl hp', Or.inl hp⟩, ⟨Or.inl hq', Or.inr hq⟩⟩
      · exact ⟨⟨Or.inr hp', Or.inl hp⟩, ⟨Or.inr hq', Or.inr hq⟩⟩
  · exact Or.inl ⟨k, (h k he) ▸ hk⟩

/-- Collapse every circle meeting the crossing to a single marker.
The resulting labels are well-defined in either resolution. -/
private noncomputable def offLabel {j : Crossing b} {s t : Resolution b} (h : AgreeOff j t s) :
    Circle t → Option (Circle s) := by
  classical
  let f : Node b → Option (Circle s) := fun p =>
    if Meets j s (circleOf s p) then none else some (circleOf s p)
  refine Quot.lift f ?_
  intro p q hpq
  rcases joined_or_incident h hpq with heq | ⟨hp, hq⟩
  · have h' : circleOf s p = circleOf s q := Quot.sound heq
    simp only [f, h']
  · have hp' : Meets j s (circleOf s p) := ⟨p, hp, rfl⟩
    have hq' : Meets j s (circleOf s q) := ⟨q, hq, rfl⟩
    simp [f, hp', hq']

theorem circle_eq_of_off {j : Crossing b} {s t : Resolution b} (h : AgreeOff j t s)
    {p q : Node b} (hp : ¬ Meets j s (circleOf s p))
    (heq : circleOf t p = circleOf t q) : circleOf s p = circleOf s q := by
  classical
  have hx := congrArg (offLabel h) heq
  change (if Meets j s (circleOf s p) then none else some (circleOf s p)) =
    (if Meets j s (circleOf s q) then none else some (circleOf s q)) at hx
  by_cases hq : Meets j s (circleOf s q)
  · simp [hp, hq] at hx
  · simpa [hp, hq] using hx

theorem meets_iff {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t) (p : Node b) :
    Meets j s (circleOf s p) ↔ Meets j t (circleOf t p) := by
  suffices aux : ∀ {s t : Resolution b}, AgreeOff j s t → ¬ Meets j s (circleOf s p) →
      ¬ Meets j t (circleOf t p) by
    classical
    exact not_iff_not.mp ⟨aux h, aux (fun k hk => (h k hk).symm)⟩
  intro s t h hp ⟨q, hq, heq⟩
  exact hp ⟨q, hq, (circle_eq_of_off (fun k hk => (h k hk).symm) hp heq.symm).symm⟩

private noncomputable def offMap {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t)
    (c : {c : Circle s // ¬ Meets j s c}) : {c : Circle t // ¬ Meets j t c} :=
  ⟨circleOf t c.val.out, fun hc => c.property (c.val.out_eq ▸ (meets_iff h _).mpr hc)⟩

private theorem offMap_leftInverse {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t) :
    Function.LeftInverse (offMap (fun k hk => (h k hk).symm)) (offMap h) := by
  intro c
  apply Subtype.ext
  have hp : ¬ Meets j s (circleOf s c.val.out) :=
    fun hm => c.property (c.val.out_eq ▸ hm)
  exact (circle_eq_of_off (fun k hk => (h k hk).symm) hp
    (circleOf t c.val.out).out_eq.symm).symm.trans c.val.out_eq

/-- The circles away from the crossing correspond by the identity on their nodes. -/
noncomputable def offEquiv {j : Crossing b} {s t : Resolution b} (h : AgreeOff j s t) :
    {c : Circle s // ¬ Meets j s c} ≃ {c : Circle t // ¬ Meets j t c} where
  toFun := offMap h
  invFun := offMap (fun k hk => (h k hk).symm)
  left_inv := offMap_leftInverse h
  right_inv := offMap_leftInverse (fun k hk => (h k hk).symm)

def nextCrossing (j : Crossing b) : Crossing b :=
  ⟨nextLevel j, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

def leftStrand (j : Crossing b) : Fin b.strands :=
  ⟨b.word[j].natAbs - 1, (Nat.sub_le _ _).trans_lt (b.valid _ (List.getElem_mem _)).2⟩

def rightStrand (j : Crossing b) : Fin b.strands :=
  ⟨b.word[j].natAbs, (b.valid _ (List.getElem_mem _)).2⟩

theorem leftStrand_succ (j : Crossing b) : (leftStrand j).val + 1 = b.word[j].natAbs :=
  Nat.sub_add_cancel (b.valid _ (List.getElem_mem _)).1

theorem atCrossing_iff (j : Crossing b) (i : Fin b.strands) :
    atCrossing j i ↔ i = leftStrand j ∨ i = rightStrand j := by
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext (Nat.add_right_cancel (h.trans (leftStrand_succ j).symm)))
    · exact Or.inr (Fin.ext h)
  · rintro (rfl | rfl)
    · exact Or.inl (leftStrand_succ j)
    · exact Or.inr rfl

private theorem vertical_join {s : Resolution b} {j : Crossing b}
    (hv : s j = decide (b.word[j] < 0)) (k : Fin b.strands) :
    circleOf s (j, k) = circleOf s (nextCrossing j, k) :=
  Quot.sound ⟨j, Or.inl ⟨rfl, rfl, rfl, Or.inl hv⟩⟩

private theorem horizontal_join {s : Resolution b} {j : Crossing b}
    (hv : s j ≠ decide (b.word[j] < 0)) {k : Crossing b} (hk : k = j ∨ k = nextCrossing j) :
    circleOf s (k, leftStrand j) = circleOf s (k, rightStrand j) :=
  Quot.sound ⟨j, Or.inr ⟨hv, leftStrand_succ j, rfl,
    hk.elim (fun hj => Or.inl ⟨hj, hj⟩) (fun hn => Or.inr ⟨Fin.val_eq_of_eq hn, Fin.val_eq_of_eq hn⟩)⟩⟩

/-- The upper left and lower right corners together represent every incident circle
in either smoothing, including when the two levels coincide. -/
theorem meets_iff_corner (j : Crossing b) (s : Resolution b) (c : Circle s) :
    Meets j s c ↔
    c = circleOf s (j, leftStrand j) ∨ c = circleOf s (nextCrossing j, rightStrand j) := by
  constructor
  · rintro ⟨⟨k, i⟩, ⟨hk, hi⟩, rfl⟩
    change k = j ∨ k.val = (nextCrossing j).val at hk
    rcases hk.imp_right Fin.ext with hk | hk <;> subst k <;>
      rcases (atCrossing_iff j i).mp hi with rfl | rfl
    · exact Or.inl rfl
    · by_cases hv : s j = decide (b.word[j] < 0)
      · exact Or.inr (vertical_join hv _)
      · exact Or.inl (horizontal_join hv (Or.inl rfl)).symm
    · by_cases hv : s j = decide (b.word[j] < 0)
      · exact Or.inl (vertical_join hv _).symm
      · exact Or.inr (horizontal_join hv (Or.inr rfl))
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, ⟨Or.inl rfl, Or.inl (leftStrand_succ j)⟩, rfl⟩
    · exact ⟨_, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩

theorem card_meets_le_two (j : Crossing b) (s : Resolution b) :
    Nat.card {c : Circle s // Meets j s c} ≤ 2 := by
  let f : Bool → {c : Circle s // Meets j s c}
    | false => ⟨_, (meets_iff_corner j s _).mpr (Or.inl rfl)⟩
    | true => ⟨_, (meets_iff_corner j s _).mpr (Or.inr rfl)⟩
  have hf : Function.Surjective f := by
    rintro ⟨c, hc⟩
    rcases (meets_iff_corner j s c).mp hc with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  simpa using Nat.card_le_card_of_surjective f hf

private theorem card_partition {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {a // p a} + Nat.card {a // ¬ p a} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

private def exchangeSubtypes {α : Type*} (p q : α → Prop) :
    {a : {a // p a} // q a.val} ≃ {a : {a // q a} // p a.val} where
  toFun a := ⟨⟨a.val.val, a.property⟩, a.val.property⟩
  invFun a := ⟨⟨a.val.val, a.property⟩, a.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem xCount_partition (j : Crossing b) (a : Enhancement b) :
    Nat.card {c : {c // Meets j a.1 c} // a.2 c.val = true} +
    Nat.card {c : {c // ¬ Meets j a.1 c} // a.2 c.val = true} = xCount a := by
  rw [Nat.card_congr (exchangeSubtypes (Meets j a.1) (fun c => a.2 c = true)),
    Nat.card_congr (exchangeSubtypes (fun c => ¬ Meets j a.1 c) (fun c => a.2 c = true))]
  exact card_partition (fun c : {c // a.2 c = true} => Meets j a.1 c.val)

private theorem offEquiv_label {j : Crossing b} {a z : Enhancement b}
    (he : cubeEdge j a.1 z.1) (hs : saddleLabels j a z) (c : {c // ¬ Meets j a.1 c}) :
    a.2 c.val = z.2 (offEquiv he.2.2 c).val := by
  have h := hs.1 c.val.out (fun q hq heq => c.property ⟨q, hq, heq.symm.trans c.val.out_eq⟩)
  change a.2 c.val = z.2 (circleOf z.1 c.val.out)
  rwa [show circleOf a.1 c.val.out = c.val from c.val.out_eq] at h

/-- A cube edge changes the number of one-resolutions by exactly one. -/
theorem ones_edge {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t) :
    ones t = ones s + 1 := by
  classical
  have h : Finset.univ.filter (fun k => t k = true) =
      insert j (Finset.univ.filter (fun k => s k = true)) := by
    ext k
    by_cases hk : k = j
    · subst k
      simp [he.2.1]
    · simp [hk, he.2.2 k hk]
  delta ones
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [h, Finset.card_insert_of_notMem]
  simp [he.1]

/-- Every nonzero local term preserves quantum degree or increases it by four.
The possibilities include the Lee terms from X² = 1 and Δ(X) = X⊗X + 1⊗1. -/
theorem quantumDegree_saddle {j : Crossing b} {a z : Enhancement b}
    (he : cubeEdge j a.1 z.1) (hs : saddleLabels j a z) :
    quantumDegree z = quantumDegree a ∨ quantumDegree z = quantumDegree a + 4 := by
  let M := fun s : Resolution b => Nat.card {c // Meets j s c}
  let X := fun v : Enhancement b => Nat.card {c : {c // Meets j v.1 c} // v.2 c.val = true}
  have MX (v : Enhancement b) : X v ≤ M v.1 :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have bound (s : Resolution b) : M s ≤ 2 := card_meets_le_two j s
  have ca := card_partition (Meets j a.1)
  have cz := card_partition (Meets j z.1)
  have h_off := Nat.card_congr (offEquiv he.2.2)
  have h_label := Nat.card_congr ((offEquiv he.2.2).subtypeEquiv
    (p := fun c => a.2 c.val = true) (q := fun d => z.2 d.val = true)
    (fun c => by rw [offEquiv_label he hs c]))
  have xa := xCount_partition j a
  have xz := xCount_partition j z
  change M _ + _ = _ at ca cz
  change X _ + _ = _ at xa xz
  have := ones_edge he
  have := MX a
  have := MX z
  have := bound a.1
  have := bound z.1
  unfold quantumDegree
  rcases hs.2 with ⟨hm, hp⟩ | ⟨hm, hp⟩ <;> omega

theorem quantumDegree_of_coefficient_ne_zero {a z : Enhancement b} (h : coefficient a z ≠ 0) :
    quantumDegree z = quantumDegree a ∨ quantumDegree z = quantumDegree a + 4 := by
  classical
  by_contra! hn
  apply h
  delta coefficient
  apply Finset.sum_eq_zero
  intro j _
  split_ifs with he
  · exact (hn.2 ((quantumDegree_saddle he.1 he.2).resolve_left hn.1)).elim
  · rfl

end Submission.Lib.LeeSaddles
