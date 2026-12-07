import Submission.Lib.LeeSaddles.Saddle
import Submission.Lib.LeeSaddles.Surgery

namespace Submission.Lib.LeeSaddles

open Submission.Lib.BraidLee Equiv

variable {b : KnotBraid}

/-- Give the node graph a direction by running downward on the even numbered
columns and upward on the odd numbered columns (using zero-based columns). -/
def portSource (b : KnotBraid) : Perm (Node b) :=
  prodCongrLeft (fun k : Fin b.strands =>
    if k.val % 2 = 0 then Equiv.refl (Crossing b) else finRotate b.word.length)

def portTarget (b : KnotBraid) : Perm (Node b) :=
  prodCongrLeft (fun k : Fin b.strands =>
    if k.val % 2 = 0 then finRotate b.word.length else Equiv.refl (Crossing b))

def strandRoute (s : Resolution b) (j : Crossing b) : Perm (Fin b.strands) :=
  if s j = decide (b.word[j] < 0) then 1 else swap (leftStrand j) (rightStrand j)

def resolutionPerm (s : Resolution b) : Perm (Node b) :=
  (portTarget b) * (prodCongrRight (strandRoute s)) * (portSource b)⁻¹

theorem resolutionPerm_source (s : Resolution b) (j : Crossing b) (k : Fin b.strands) :
    resolutionPerm s (portSource b (j, k)) = portTarget b (j, strandRoute s j k) := by
  simp [resolutionPerm, Perm.mul_apply]

private theorem rotate_crossing (j : Crossing b) : finRotate _ j = nextCrossing j := by
  rw [finRotate_apply]
  apply Fin.ext
  change (_ + 1 % _) % _ = (_ + 1) % _
  exact Nat.add_mod_mod _ _ _

private theorem source_at (j : Crossing b) (k : Fin b.strands) :
    portSource b (j, k) = (if k.val % 2 = 0 then j else nextCrossing j, k) := by
  change ((if k.val % 2 = 0 then Equiv.refl _ else finRotate b.word.length) j, k) = _
  by_cases h : k.val % 2 = 0 <;> simp only [h, ite_true, ite_false, refl_apply, rotate_crossing]

private theorem target_at (j : Crossing b) (k : Fin b.strands) :
    portTarget b (j, k) = (if k.val % 2 = 0 then nextCrossing j else j, k) := by
  change ((if k.val % 2 = 0 then finRotate b.word.length else Equiv.refl _) j, k) = _
  by_cases h : k.val % 2 = 0 <;> simp only [h, ite_true, ite_false, refl_apply, rotate_crossing]

private theorem mod_two_strands (j : Crossing b) :
    (rightStrand j).val % 2 = 0 ↔ (leftStrand j).val % 2 ≠ 0 := by
  have h : (leftStrand j).val + 1 = (rightStrand j).val := leftStrand_succ j
  omega

private theorem vertical_ports {α : Type*} (f : Node b → α) (j : Crossing b) (k : Fin b.strands) :
    f (portSource b (j, k)) = f (portTarget b (j, k)) ↔
    f (j, k) = f (nextCrossing j, k) := by
  rw [source_at, target_at]
  split <;> simp [*, eq_comm]

private theorem horizontal_ports {α : Type*} (f : Node b → α) (j : Crossing b) :
    (f (portSource b (j, leftStrand j)) = f (portTarget b (j, rightStrand j)) ∧
     f (portSource b (j, rightStrand j)) = f (portTarget b (j, leftStrand j))) ↔
    (f (j, leftStrand j) = f (j, rightStrand j) ∧
     f (nextCrossing j, leftStrand j) = f (nextCrossing j, rightStrand j)) := by
  simp only [source_at, target_at, mod_two_strands]
  by_cases h : (leftStrand j).val % 2 = 0 <;> simp [h, eq_comm, and_comm]

private theorem route_straight {j : Crossing b} {i : Fin b.strands} {s : Resolution b}
    (h : s j = decide (b.word[j] < 0) ∨ ¬ atCrossing j i) : strandRoute s j i = i := by
  rcases h with hv | hi
  · simp [strandRoute, hv]
  · have hne := not_or.mp (hi.imp (atCrossing_iff j i).mpr)
    unfold strandRoute
    split
    · rfl
    · exact swap_apply_of_ne_of_ne hne.1 hne.2

/-- A function on nodes is constant on the defining edges of Circle if and only
if it is unchanged by following one arrow of the resolution permutation. -/
theorem invariant_iff {α : Type*} (s : Resolution b) (f : Node b → α) :
    (∀ p q, joined s p q → f p = f q) ↔ ∀ p, f p = f (resolutionPerm s p) := by
  constructor
  · intro h p
    obtain ⟨⟨j, i⟩, rfl⟩ := (portSource b).surjective p
    rw [resolutionPerm_source]
    by_cases hv : s j = decide (b.word[j] < 0) ∨ ¬ atCrossing j i
    · rw [route_straight hv, vertical_ports]
      exact h _ _ ⟨j, Or.inl ⟨rfl, rfl, rfl, hv⟩⟩
    · push Not at hv
      have hh := (horizontal_ports f j).mpr
        ⟨h _ _ ⟨j, Or.inr ⟨hv.1, leftStrand_succ j, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
         h _ _ ⟨j, Or.inr ⟨hv.1, leftStrand_succ j, rfl, Or.inr ⟨rfl, rfl⟩⟩⟩⟩
      have hnv : s j ≠ decide (b.word[j] < 0) := hv.1
      rcases (atCrossing_iff j i).mp hv.2 with rfl | rfl
      · simpa only [strandRoute, ite_eq_right hnv, swap_apply_left, swap_apply_right] using hh.1
      · simpa only [strandRoute, ite_eq_right hnv, swap_apply_left, swap_apply_right] using hh.2
  · intro h
    have hh (j : Crossing b) (k : Fin b.strands) := h (portSource b (j, k))
    simp only [resolutionPerm_source] at hh
    rintro ⟨i, u⟩ ⟨k, v⟩ ⟨j, hj⟩
    rcases hj with ⟨hij, hkj, huv, hv⟩ | ⟨hv, hu, hvr, hlevels⟩
    · change i = j at hij
      change u = v at huv
      obtain rfl := hij
      obtain rfl := huv
      have h' := hh i u
      rw [route_straight hv, vertical_ports] at h'
      exact (Fin.ext hkj : k = nextCrossing i) ▸ h'
    · change s j ≠ decide (b.word[j] < 0) at hv
      have hp := (horizontal_ports f j).mp
        ⟨by simpa only [strandRoute, ite_eq_right hv, swap_apply_left, swap_apply_right] using hh j (leftStrand j),
         by simpa only [strandRoute, ite_eq_right hv, swap_apply_left, swap_apply_right] using hh j (rightStrand j)⟩
      have hl : u = leftStrand j := Fin.ext (Nat.add_right_cancel (hu.trans (leftStrand_succ j).symm))
      have hr : v = rightStrand j := Fin.ext hvr
      subst u v
      rcases hlevels with ⟨hi, hk⟩ | ⟨hi, hk⟩
      · rw [show i = j from hi, show k = j from hk]
        exact hp.1
      · exact (show i = nextCrossing j from Fin.ext hi) ▸
          (show k = nextCrossing j from Fin.ext hk) ▸ hp.2

theorem circleOf_eq_iff_sameCycle (s : Resolution b) (p q : Node b) :
    circleOf s p = circleOf s q ↔ (resolutionPerm s).SameCycle p q := by
  let f := resolutionPerm s
  constructor
  · let c := Quotient.mk (Perm.SameCycle.setoid f)
    have hc : ∀ x y, joined s x y → c x = c y :=
      (invariant_iff s c).mpr (fun x => Quotient.sound (Perm.SameCycle.rfl.apply_right))
    intro he
    exact Quotient.exact (congrArg (Quot.lift c hc) he)
  · intro hpq
    obtain ⟨n, rfl⟩ := hpq.exists_nat_pow_eq
    clear hpq
    have h := (invariant_iff s (circleOf s)).mp (fun _ _ => Quot.sound)
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (h _)

def sourceLeft (j : Crossing b) := portSource b (j, leftStrand j)
def sourceRight (j : Crossing b) := portSource b (j, rightStrand j)

private theorem left_ne_right (j : Crossing b) : leftStrand j ≠ rightStrand j := by
  intro he
  have h := leftStrand_succ j
  have hh : (rightStrand j).val = b.word[j].natAbs := rfl
  rw [he, hh] at h
  omega

theorem resolutionPerm_edge {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t) :
    resolutionPerm t = resolutionPerm s * swap (sourceLeft j) (sourceRight j) := by
  have hj : strandRoute t j = strandRoute s j * swap (leftStrand j) (rightStrand j) := by
    unfold strandRoute
    rcases he with ⟨ha, hb, _⟩
    rw [ha, hb]
    cases decide (b.word[j] < 0) <;> simp
  have hroute : prodCongrRight (strandRoute t) =
      prodCongrRight (strandRoute s) * swap (j, leftStrand j) (j, rightStrand j) := by
    ext ⟨k, i⟩ : 1
    by_cases hk : k = j
    · subst k
      rw [Perm.mul_apply, swap_apply_def]
      simp only [Prod.mk.injEq, true_and]
      by_cases hl : i = leftStrand j
      · subst i
        simp [hj, Perm.mul_apply]
      · by_cases hr : i = rightStrand j
        · subst i
          simp [hj, Perm.mul_apply, hl]
        · simp [hj, Perm.mul_apply, hl, hr, swap_apply_of_ne_of_ne hl hr]
    · have h' : strandRoute t k = strandRoute s k := by
        unfold strandRoute
        rw [he.2.2 k hk]
      simp [Perm.mul_apply, swap_apply_def, hk, h']
  rw [resolutionPerm, hroute, resolutionPerm, sourceLeft, sourceRight, swap_apply_apply]
  group

theorem source_circle_eq_toggle {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t) :
    circleOf t (sourceLeft j) = circleOf t (sourceRight j) ↔
      circleOf s (sourceLeft j) ≠ circleOf s (sourceRight j) := by
  simp only [ne_eq, circleOf_eq_iff_sameCycle]
  rw [resolutionPerm_edge he,
    sameCycle_mul_swap]
  have hn := left_ne_right j
  simp [sourceLeft, sourceRight, hn]

theorem meets_iff_source (j : Crossing b) (s : Resolution b) (c : Circle s) :
    Meets j s c ↔ c = circleOf s (sourceLeft j) ∨ c = circleOf s (sourceRight j) := by
  rw [meets_iff_corner, sourceLeft, sourceRight]
  simp only [source_at, mod_two_strands]
  by_cases h : (leftStrand j).val % 2 = 0
  · simp [h]
  simp [h]
  have hf (p q : Node b) (h : joined s p q) : circleOf s p = circleOf s q := Quot.sound h
  by_cases hv : s j = decide (b.word[j] < 0)
  · suffices hl : circleOf s (j, leftStrand j) = circleOf s (nextCrossing j, leftStrand j) by
      have hr : circleOf s (j, rightStrand j) = circleOf s (nextCrossing j, rightStrand j) :=
        hf _ _ ⟨j, Or.inl ⟨rfl, rfl, rfl, Or.inl hv⟩⟩
      rw [hl, hr]
    exact hf _ _ ⟨j, Or.inl ⟨rfl, rfl, rfl, Or.inl hv⟩⟩
  · have hh (k) (hk : k = j ∨ k = nextCrossing j) :
        circleOf s (k, leftStrand j) = circleOf s (k, rightStrand j) :=
      hf _ _ ⟨j, Or.inr ⟨hv, leftStrand_succ j, rfl, hk.elim (fun h => Or.inl ⟨h, h⟩)
        (fun h => Or.inr ⟨congrArg Fin.val h, congrArg Fin.val h⟩)⟩⟩
    rw [hh j (Or.inl rfl), hh _ (Or.inr rfl), or_comm]

open scoped Classical in
theorem card_meets_eq (j : Crossing b) (s : Resolution b) :
    Nat.card {c // Meets j s c} =
      if circleOf s (sourceLeft j) = circleOf s (sourceRight j) then 1 else 2 := by
  classical
  let a := circleOf s (sourceLeft j)
  let d := circleOf s (sourceRight j)
  let u : Finset (Circle s) := {a, d}
  let e : {c // Meets j s c} ≃ (u : Type) :=
    Equiv.subtypeEquivRight fun c => by simpa [u, a, d] using meets_iff_source j s c
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  change ({a, d} : Finset _).card = if a = d then 1 else 2
  by_cases h : a = d <;> simp [h]

abbrev leftCircle (j : Crossing b) (s : Resolution b) := circleOf s (sourceLeft j)
abbrev rightCircle (j : Crossing b) (s : Resolution b) := circleOf s (sourceRight j)

theorem card_edge_of_source {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t) :
    (leftCircle j s = rightCircle j s → Nat.card (Circle t) = Nat.card (Circle s) + 1) ∧
    (leftCircle j s ≠ rightCircle j s → Nat.card (Circle s) = Nat.card (Circle t) + 1) := by
  classical
  have h (u : Resolution b) :
      Nat.card {c // Meets j u c} + Nat.card {c // ¬ Meets j u c} = Nat.card (Circle u) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  have hst := Nat.card_congr (offEquiv he.2.2)
  have hs := h s
  have ht := h t
  rw [card_meets_eq] at hs ht
  simp only [source_circle_eq_toggle he] at ht
  change (if leftCircle j s = rightCircle j s then _ else _) + _ = _ at hs
  change (if leftCircle j s ≠ rightCircle j s then _ else _) + _ = _ at ht
  by_cases hsame : leftCircle j s = rightCircle j s <;> simp [hsame] at hs ht ⊢ <;> omega

/-- Every edge is a merge or a split in the frozen resolution graph. -/
theorem card_circle_edge {j : Crossing b} {s t : Resolution b} (he : cubeEdge j s t) :
    Nat.card (Circle s) = Nat.card (Circle t) + 1 ∨
      Nat.card (Circle t) = Nat.card (Circle s) + 1 := by
  by_cases hm : leftCircle j s = rightCircle j s
  · exact Or.inr ((card_edge_of_source he).1 hm)
  · exact Or.inl ((card_edge_of_source he).2 hm)

end Submission.Lib.LeeSaddles
