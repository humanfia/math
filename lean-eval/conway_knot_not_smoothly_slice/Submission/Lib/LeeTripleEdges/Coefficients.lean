import Submission.Lib.LeeTripleEdges.Agreement
import Submission.Lib.LeeTripleEdges.Counts

/-! Boundary and exterior formulas for signed entries of the three-letter Lee cube. -/

namespace Submission.Lib.LeeTripleEdges

open Submission.Lib.LeeMovieRank Submission.Lib.LeeTripleGrid
open Submission.Lib.LeeSaddles (countTrue)
open scoped Classical

noncomputable section

/-- Multiplication preserves label parity and comultiplication reverses it. -/
def Parity (circlesIn circlesOut labelsIn labelsOut : ℕ) : Prop :=
  (circlesIn = circlesOut + 1 ∧ labelsIn % 2 = labelsOut % 2) ∨
  (circlesOut = circlesIn + 1 ∧ labelsIn % 2 ≠ labelsOut % 2)

variable (b : Strip) (s : Bool)
variable {v u : Grid.Mask} {t t' : b.ExtRes}

def numCircles (b : Strip) (s : Bool) (v : Grid.Mask) (t : b.ExtRes) :=
  Nat.card (b.Body t (Grid.shape s v)) + if v = 5 then 1 else 0

def numLabels (x : Circle (b.bits s v t) → Bool) :=
  countTrue (ground b s x) + if v = 5 then (bubble b s x).toNat else 0

def labelParity (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t') → Bool) : Prop :=
  Parity (numCircles b s v t) (numCircles b s u t') (numLabels b s x) (numLabels b s y)

/-- All boundary and exterior values outside the circles touched by a local edge agree. -/
def localOutside (r : Fin 3) (x : Circle (b.bits s v t) → Bool)
    (y : Circle (b.bits s u t') → Bool) : Prop :=
  ∀ e : b.EPt, (∀ a, LocalEdge.Marked s v r a →
    b.anchor (t := t) (u := Grid.shape s v) e ≠ b.anchor (b.portNode a)) →
    ground b s x (b.anchor e) = ground b s y (b.anchor e)

theorem local_saddle (r : Fin 3) (h : LocalEdge.Edge r v u)
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t') → Bool) :
    saddleLabels (d := b.diagram s) (b.localRow r) ⟨b.bits s v t,x⟩ ⟨b.bits s u t',y⟩ ↔
      localOutside b s r x y ∧ labelParity b s x y := by
  unfold saddleLabels
  apply and_congr
  · apply (LocalEdge.local_agreement b s r x y h).trans
    unfold localOutside
    simp_rw [LocalEdge.clear_ports]
    rfl
  · exact (show _ ↔ _ by
      unfold labelParity Parity
      simp only [← xcount,← circle_count,numLabels,numCircles])

def tailOutside (j : b.Tail) (x : Circle (b.bits s v t) → Bool)
    (y : Circle (b.bits s v t') → Bool) : Prop :=
  (∀ e : b.EPt, (∀ q, ExteriorEdge.Corner b j q →
    b.anchor (t := t) (u := Grid.shape s v) e ≠ b.anchor q) →
    ground b s x (b.anchor e) = ground b s y (b.anchor e)) ∧ (v = 5 → bubble b s x = bubble b s y)

theorem tail_saddle (j : b.Tail) (x : Circle (b.bits s v t) → Bool)
    (y : Circle (b.bits s v t') → Bool) :
    saddleLabels (d := b.diagram s) (b.tailRow j) ⟨b.bits s v t,x⟩ ⟨b.bits s v t',y⟩ ↔
      tailOutside b s j x y ∧ labelParity b s x y := by
  unfold saddleLabels
  apply and_congr
  · exact ExteriorEdge.exterior_agreement b s v j x y
  · unfold labelParity Parity
    simp only [← xcount,← circle_count,numLabels,numCircles]

def TailEdge (j : b.Tail) (t t' : b.ExtRes) : Prop :=
  t j = false ∧ t' j = true ∧ ∀ k ≠ j, t k = t' k

theorem edge_local_iff (r : Fin 3) : cubeEdge (d := b.diagram s) (b.localRow r) (b.bits s v t) (b.bits s u t') ↔
    LocalEdge.Edge r v u ∧ t = t' := by
  have hn (i : b.Tail) : b.tailRow i ≠ b.localRow r := by
    intro hh
    have he := congrArg Fin.val hh
    change i.val+3 = r.val at he
    have := r.isLt; omega
  have hi {r r' : Fin 3} : b.localRow r = b.localRow r' ↔ r = r' :=
    ⟨fun h => Fin.ext (congrArg (Fin.val : b.Row → ℕ) h),fun h => congrArg b.localRow h⟩
  constructor
  · rintro ⟨hv,hu,ha⟩
    refine ⟨⟨(b.bits_local ..).symm.trans hv,(b.bits_local ..).symm.trans hu,fun k hk => ?_⟩,?_⟩
    · exact (b.bits_local ..).symm.trans ((ha (b.localRow k) (hi.not.mpr hk)).trans (b.bits_local ..))
    · funext j
      exact (b.bits_tail ..).symm.trans ((ha _ (hn j)).trans (b.bits_tail ..))
  · rintro ⟨⟨hv,hu,hk⟩,rfl⟩
    refine ⟨(b.bits_local ..).trans hv,(b.bits_local ..).trans hu,?_⟩
    exact b.rows (fun k hn => (b.bits_local ..).trans ((hk k (hi.not.mp hn)).trans (b.bits_local ..).symm))
      (fun _ _ => (b.bits_tail ..).trans (b.bits_tail ..).symm)

theorem edge_tail_iff (j : b.Tail) : cubeEdge (d := b.diagram s) (b.tailRow j) (b.bits s v t) (b.bits s u t') ↔
    v = u ∧ TailEdge b j t t' := by
  have hn (r : Fin 3) : b.localRow r ≠ b.tailRow j := by
    intro hh
    have he := congrArg Fin.val hh
    change r.val = j.val+3 at he
    have := r.isLt; omega
  have hi {i i' : b.Tail} : b.tailRow i = b.tailRow i' ↔ i = i' :=
    ⟨fun h => Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)),fun h => congrArg b.tailRow h⟩
  constructor
  · rintro ⟨hv,hu,ha⟩
    refine ⟨?_,(b.bits_tail ..).symm.trans hv,(b.bits_tail ..).symm.trans hu,fun k hk => ?_⟩
    · rw [← Strip.mask_bit v,← Strip.mask_bit u]
      apply congrArg Strip.maskOf
      funext r
      exact (b.bits_local ..).symm.trans ((ha _ (hn r)).trans (b.bits_local ..))
    · exact (b.bits_tail ..).symm.trans ((ha (b.tailRow k) (hi.not.mpr hk)).trans (b.bits_tail ..))
  · rintro ⟨rfl,⟨hv,hu,hk⟩⟩
    refine ⟨(b.bits_tail ..).trans hv,(b.bits_tail ..).trans hu,?_⟩
    exact b.rows (fun _ _ => (b.bits_local ..).trans (b.bits_local ..).symm)
      (fun k hn => (b.bits_tail ..).trans ((hk k (hi.not.mp hn)).trans (b.bits_tail ..).symm))

private theorem coeff_at {d : Lib.RibbonPresentation.Diagram} {a z : Enhancement d} {j : Crossing d}
    (he : cubeEdge j a.1 z.1) : coefficient a z = if saddleLabels j a z then
      (-1 : ℚ)^Nat.card {k : Crossing d // k < j ∧ a.1 k = true} else 0 := by
  delta coefficient
  rw [Finset.sum_eq_single j]
  · simp [he]
  · intro k _ hk
    have hn : ¬ cubeEdge k a.1 z.1 := fun h => by simpa [h.1,h.2.1] using he.2.2 k hk
    simp [hn]
  · simp

theorem coeff_local (r : Fin 3) (h : LocalEdge.Edge r v u)
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t) → Bool) :
    coefficient ⟨b.bits s v t,x⟩ ⟨b.bits s u t,y⟩ =
      if localOutside b s r x y ∧ labelParity b s x y then localSign v r else 0 := by
  rw [coeff_at ((edge_local_iff b s r).mpr ⟨h,rfl⟩),local_saddle b s r h x y]
  rw [← sign_local b s v t r]
  split_ifs <;> rfl

theorem coeff_tail (j : b.Tail) (h : TailEdge b j t t')
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s v t') → Bool) :
    coefficient ⟨b.bits s v t,x⟩ ⟨b.bits s v t',y⟩ =
      if tailOutside b s j x y ∧ labelParity b s x y then
        (-1 : ℚ)^(localOnes v + Nat.card {l : b.Tail // l < j ∧ t l = true}) else 0 := by
  rw [coeff_at ((edge_tail_iff b s j).mpr ⟨rfl,h⟩),tail_saddle b s j x y]
  rw [← sign_tail b s v t j]
  split_ifs <;> rfl

theorem coeff_zero (hl : ¬(∃ r, LocalEdge.Edge r v u ∧ t = t'))
    (ht : ¬(∃ j, v = u ∧ TailEdge b j t t'))
    (x : Circle (b.bits s v t) → Bool) (y : Circle (b.bits s u t') → Bool) :
    coefficient ⟨b.bits s v t,x⟩ ⟨b.bits s u t',y⟩ = 0 := by
  delta coefficient
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  intro h
  have hn : ∀ j : b.Row, ¬cubeEdge (d := b.diagram s) j (b.bits s v t) (b.bits s u t') :=
    b.rows (fun r he => hl ⟨r,(edge_local_iff b s r).mp he⟩)
      (fun k he => ht ⟨k,(edge_tail_iff b s k).mp he⟩)
  exact hn j h.1

end
end Submission.Lib.LeeTripleEdges
