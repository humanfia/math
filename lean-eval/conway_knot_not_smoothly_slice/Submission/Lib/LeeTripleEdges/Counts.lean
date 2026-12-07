import Submission.Lib.LeeTripleGrid
import Submission.Lib.LeeSaddles.LocalForm

namespace Submission.Lib.LeeTripleEdges

open Submission.Lib.LeeTripleGrid Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue countTrue_chart)
open scoped Classical
noncomputable section

variable (b : Strip) (s : Bool) {v : Grid.Mask} {t : b.ExtRes}

/-- Coordinates on the ground circles, indexed just by the matching and exterior bits. -/
def ground (x : Circle (b.bits s v t) → Bool) (c : b.Body t (Grid.shape s v)) : Bool :=
  x ((b.circleChart s v t).symm (.inl c))

def bubble (x : Circle (b.bits s v t) → Bool) : Bool :=
  x (circleOf _ (b.gridNode Grid.bubblePoint))

theorem ground_anchor (x : Circle (b.bits s v t) → Bool) (e : b.EPt) :
    ground b s x (b.anchor e) = x (circleOf _ (b.frameNode e)) := rfl

private theorem card_slot (v : Grid.Mask) :
    Nat.card {_x : Unit // v = 5} = if v = 5 then 1 else 0 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_cases h : v = 5 <;> simp [h]

theorem circle_count (v : Grid.Mask) (t : b.ExtRes) :
    Nat.card (Circle (b.bits s v t)) = Nat.card (b.Body t (Grid.shape s v)) +
      if v = 5 then 1 else 0 := by
  rw [Nat.card_congr (b.circleChart s v t),Nat.card_sum,card_slot]

theorem xcount (x : Circle (b.bits s v t) → Bool) :
    xCount ⟨b.bits s v t,x⟩ = countTrue (ground b s x) + if v = 5 then (bubble b s x).toNat else 0 := by
  rw [show xCount ⟨b.bits s v t,x⟩ = countTrue x from rfl,
    countTrue_chart (b.circleChart s v t).symm]
  congr 1
  rw [countTrue,Nat.card_eq_fintype_card,Fintype.card_subtype]
  by_cases h : v = 5
  · subst v
    have hh (c : {_x : Unit // (5 : Grid.Mask) = 5}) :
        x ((b.circleChart s 5 t).symm (.inr c)) = bubble b s x := rfl
    simp_rw [hh]
    cases hb : bubble b s x <;> simp
  · have : IsEmpty {_x : Unit // v = 5} := ⟨fun a => h a.property⟩
    simp [h]

/-- Count the selected crossings after separating the first three rows. -/
def rowEquiv : Fin 3 ⊕ b.Tail ≃ b.Row := Equiv.ofBijective
  (Sum.elim b.localRow b.tailRow) ⟨by
    rintro (r|r) (j|j) h <;> have hh := congrArg Fin.val h
    · exact congrArg Sum.inl (Fin.ext hh)
    · change r.val = j.val+3 at hh; have := r.isLt; omega
    · change r.val+3 = j.val at hh; have := j.isLt; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_right_cancel hh)),
    b.rows (fun r => ⟨.inl r,rfl⟩) (fun j => ⟨.inr j,rfl⟩)⟩

theorem count_rows (P : b.Row → Prop) :
    Nat.card {j // P j} = Nat.card {r : Fin 3 // P (b.localRow r)} +
      Nat.card {j : b.Tail // P (b.tailRow j)} := by
  rw [← Nat.card_sum]
  let e := rowEquiv b
  exact Nat.card_congr (((e.symm.subtypeEquiv (p := P) (q := fun x => P (e x))
    (fun _ => by simp [e.apply_symm_apply]))).trans Equiv.subtypeSum)

def localOnes (v : Grid.Mask) := Nat.card {r : Fin 3 // Grid.bit v r = true}

theorem ones_bits (v : Grid.Mask) (t : b.ExtRes) : ones (b.bits s v t) =
    localOnes v + countTrue t := by
  change Nat.card {j : b.Row // b.bits s v t j = true} = _
  simpa only [localOnes,countTrue,b.bits_local,b.bits_tail] using
    count_rows b (fun j => b.bits s v t j = true)

def localSign (v : Grid.Mask) (r : Fin 3) : ℚ :=
  (-1 : ℚ)^Nat.card {k : Fin 3 // k < r ∧ Grid.bit v k = true}

theorem sign_local (v : Grid.Mask) (t : b.ExtRes) (r : Fin 3) :
    (-1 : ℚ)^Nat.card {k : b.Row // k < b.localRow r ∧ b.bits s v t k = true} = localSign v r := by
  have hl (i l : Fin 3) : b.localRow i < b.localRow l ↔ i < l := Iff.rfl
  have ht (j : b.Tail) : ¬b.tailRow j < b.localRow r := by
    change ¬ j.val+3 < r.val
    have := r.isLt; omega
  rw [count_rows b]
  simp [hl,ht,b.bits_local,localSign]

theorem sign_tail (v : Grid.Mask) (t : b.ExtRes) (j : b.Tail) :
    (-1 : ℚ)^Nat.card {k : b.Row // k < b.tailRow j ∧ b.bits s v t k = true} =
      (-1 : ℚ)^(localOnes v + Nat.card {l : b.Tail // l < j ∧ t l = true}) := by
  have hl (r : Fin 3) : b.localRow r < b.tailRow j := by
    change r.val < j.val+3
    have := r.isLt; omega
  have ht (k : b.Tail) : b.tailRow k < b.tailRow j ↔ k < j := by
    change k.val+3 < j.val+3 ↔ k.val < j.val
    omega
  rw [count_rows b]
  simp [hl,ht,b.bits_local,b.bits_tail,localOnes]

end
end Submission.Lib.LeeTripleEdges
