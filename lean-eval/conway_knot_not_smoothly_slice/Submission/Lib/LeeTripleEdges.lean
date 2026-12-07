-- Adapted from: here:o044
import Submission.Lib.LeeTripleEdges.Coefficients

/-! The three signed unit entries on the bubble faces, in the coordinates
of the common exterior matching. -/

namespace Submission.Lib.LeeTripleEdges

open Submission.Lib.LeeTripleGrid Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue countTrue_reindex)
open scoped Classical
noncomputable section

def FrameEq (b : Strip) (s : Bool) {v u : Grid.Mask} {t t' : b.ExtRes}
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t') → Bool) : Prop :=
  ∀ e : b.EPt, x (circleOf _ (b.frameNode e)) = y (circleOf _ (b.frameNode e))

private theorem eq_of_except {A : Type} [Finite A] (p : A) (f g : A → Bool)
    (outside : ∀ a ≠ p, f a = g a) (parity : countTrue f % 2 = countTrue g % 2) : f = g := by
  let _ := Fintype.ofFinite A
  have cnt (l : A → Bool) : countTrue l =
      (l p).toNat + ∑ i ∈ Finset.univ.erase p, (l i).toNat := by
    rw [countTrue,Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    congr 1
    · cases l p <;> rfl
    apply Finset.sum_congr rfl
    intro i _
    cases l i <;> rfl
  have hi : ∑ i ∈ Finset.univ.erase p, (f i).toNat = ∑ i ∈ Finset.univ.erase p, (g i).toNat :=
    Finset.sum_congr rfl (fun i h => congrArg Bool.toNat (outside _ (Finset.ne_of_mem_erase h)))
  rw [cnt f,cnt g,hi] at parity
  funext a
  by_cases ha : a = p
  · subst a
    cases hf : f p <;> cases hg : g p <;> simp [hf,hg] at parity ⊢ <;> omega
  exact outside a ha

private def changeShape (b : Strip) (t : b.ExtRes) {u v : Grid.Shape} (h : u = v) :
    b.Body t u ≃ b.Body t v := Equiv.cast (congrArg (b.Body t) h)

private theorem change_anchor (b : Strip) (t : b.ExtRes) {u v : Grid.Shape} (h : u = v) (e : b.EPt) :
    changeShape b t h (b.anchor e) = b.anchor e := by subst v; rfl

private theorem unit_entry (b : Strip) (s : Bool) {v u : Grid.Mask} {t : b.ExtRes} (r : Fin 3)
    (edge : LocalEdge.Edge r v u) (shape : Grid.shape s v = Grid.shape s u)
    (single : ∃ a₀, ∀ a, LocalEdge.Marked s v r a ↔ a = a₀)
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t) → Bool)
    (unit : (v = 5 ∧ u ≠ 5 ∧ bubble b s x = false) ∨
      (v ≠ 5 ∧ u = 5 ∧ bubble b s y = true)) :
    coefficient ⟨b.bits s v t,x⟩ ⟨b.bits s u t,y⟩ = if FrameEq b s x y then localSign v r else 0 := by
  let E := changeShape b t shape
  let f := ground b s x
  let g := fun c => ground b s y (E c)
  have cards := Nat.card_congr E
  have labels := countTrue_reindex E (ground b s y)
  change countTrue g = countTrue (ground b s y) at labels
  have parity : labelParity b s x y ↔ countTrue f % 2 = countTrue g % 2 := by
    rw [labels]
    delta labelParity Parity numLabels numCircles
    change Nat.card (b.Body t (Grid.shape s v)) = Nat.card (b.Body t (Grid.shape s u)) at cards
    rw [cards]
    rcases unit with ⟨hv,hu,hb⟩ | ⟨hv,hu,hb⟩ <;>
      simp only [hv,hu,hb,ite_false,ite_true,Bool.toNat_false,Bool.toNat_true,add_zero]
    all_goals simp only [f,true_and]; constructor <;> intro hh <;> omega
  have reading (e : b.EPt) : g (b.anchor e) = y (circleOf _ (b.frameNode e)) := by
    simp only [g,E,change_anchor,ground_anchor]
  have eqread : FrameEq b s x y ↔ f = g := by
    constructor
    · intro H
      funext c
      induction c using Quot.ind with
      | _ e => exact (H e).trans (reading e).symm
    · intro H e
      exact (congrFun H (b.anchor e)).trans (reading e)
  obtain ⟨a₀,ha₀⟩ := single
  rw [coeff_local b s r edge x y]
  have cond : localOutside b s r x y ∧ labelParity b s x y ↔ FrameEq b s x y := by
    rw [eqread,parity]
    constructor
    · rintro ⟨hout,hpar⟩
      apply eq_of_except (b.anchor (b.portNode a₀)) _ _ _ hpar
      intro c
      induction c using Quot.ind with
      | _ e =>
        intro he
        exact (hout e (fun a ha => (ha₀ a).mp ha ▸ he)).trans (reading e).symm
    · rintro H
      exact ⟨fun e _ => (congrFun H (b.anchor e)).trans (reading e),by rw [H]⟩
  by_cases hf : FrameEq b s x y
  · simp [hf,cond.mpr hf]
  · simp [hf,cond.not.mpr hf]

private theorem marked45 : ∀ s : Bool, ∃ a₀, ∀ a, LocalEdge.Marked s 4 0 a ↔ a = a₀ := by
  unfold LocalEdge.Marked LocalEdge.Corner
  decide

private theorem marked15 : ∀ s : Bool, ∃ a₀, ∀ a, LocalEdge.Marked s 1 2 a ↔ a = a₀ := by
  unfold LocalEdge.Marked LocalEdge.Corner
  decide

private theorem marked57 : ∀ s : Bool, ∃ a₀, ∀ a, LocalEdge.Marked s 5 1 a ↔ a = a₀ := by
  unfold LocalEdge.Marked LocalEdge.Corner
  decide

private theorem sign45 : localSign 4 0 = 1 := by
  simp only [localSign,Nat.card_eq_fintype_card]; decide
private theorem sign15 : localSign 1 2 = -1 := by
  simp only [localSign,Nat.card_eq_fintype_card]; decide
private theorem sign57 : localSign 5 1 = -1 := by
  simp only [localSign,Nat.card_eq_fintype_card]; decide

theorem coefficient45 (b : Strip) (s : Bool) (t : b.ExtRes)
    (x : Circle (b.bits s 4 t) → Bool) (y : Circle (b.bits s 5 t) → Bool)
    (h : y (circleOf _ (b.gridNode Grid.bubblePoint)) = true) :
    coefficient ⟨b.bits s 4 t,x⟩ ⟨b.bits s 5 t,y⟩ = if FrameEq b s x y then 1 else 0 := by
  rw [unit_entry b s 0 (by unfold LocalEdge.Edge; decide) (by cases s <;> rfl)
    (marked45 s) x y (Or.inr ⟨by decide,rfl,h⟩), sign45]

theorem coefficient15 (b : Strip) (s : Bool) (t : b.ExtRes)
    (x : Circle (b.bits s 1 t) → Bool) (y : Circle (b.bits s 5 t) → Bool)
    (h : y (circleOf _ (b.gridNode Grid.bubblePoint)) = true) :
    coefficient ⟨b.bits s 1 t,x⟩ ⟨b.bits s 5 t,y⟩ = if FrameEq b s x y then -1 else 0 := by
  rw [unit_entry b s 2 (by unfold LocalEdge.Edge; decide) (by cases s <;> rfl)
    (marked15 s) x y (Or.inr ⟨by decide,rfl,h⟩), sign15]

theorem coefficient57 (b : Strip) (s : Bool) (t : b.ExtRes)
    (x : Circle (b.bits s 5 t) → Bool) (y : Circle (b.bits s 7 t) → Bool)
    (h : x (circleOf _ (b.gridNode Grid.bubblePoint)) = false) :
    coefficient ⟨b.bits s 5 t,x⟩ ⟨b.bits s 7 t,y⟩ = if FrameEq b s x y then -1 else 0 := by
  rw [unit_entry b s 1 (by unfold LocalEdge.Edge; decide) (by cases s <;> rfl)
    (marked57 s) x y (Or.inl ⟨rfl,by decide,h⟩), sign57]

end
end Submission.Lib.LeeTripleEdges
