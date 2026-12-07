-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/SewnEntry.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Layout
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open PortColors
open Submission.Obl.Piccirillo__leeBoundariesAreCycles

/-- Read a circle color at the least numbered port of its mask. -/
def circleColors {n : ℕ} (c : Fin n → Bool) (cs : List ℕ) (j : Fin cs.length) : Bool :=
  let k := representative (cs.get j)
  if hk : k < n then c ⟨k,hk⟩ else false

def Aligned (n : ℕ) (S : Surface) (cs : List ℕ) (bits : Piece → ℕ) : Prop :=
  ∀ i : Fin cs.length, let r := representative (cs.get i)
    r < n ∧ index S.pieces Piece.ports r = slotIndex S bits i

def Layout.Sewn {n : ℕ} (T : Layout) (es : List (Fin n × Fin n)) : Prop :=
  T.Valid ∧ Specification es T.shape.pieces Piece.ports ∧
  Aligned n T.shape T.left Piece.leftDots ∧ Aligned n T.shape T.right Piece.rightDots ∧
  Aligned n T.shape T.input Piece.inputs ∧ Aligned n T.shape T.output Piece.outputs

def Layout.sewnCheck {n : ℕ} (T : Layout) (es : List (Fin n × Fin n)) :=
  T.check && PortColors.check es T.shape.pieces Piece.ports &&
    decide (∀ i : Fin T.left.length, let r := representative (T.left.get i)
      r < n ∧ index T.shape.pieces Piece.ports r = slotIndex T.shape Piece.leftDots i) &&
    decide (∀ i : Fin T.right.length, let r := representative (T.right.get i)
      r < n ∧ index T.shape.pieces Piece.ports r = slotIndex T.shape Piece.rightDots i) &&
    decide (∀ i : Fin T.input.length, let r := representative (T.input.get i)
      r < n ∧ index T.shape.pieces Piece.ports r = slotIndex T.shape Piece.inputs i) &&
    decide (∀ i : Fin T.output.length, let r := representative (T.output.get i)
      r < n ∧ index T.shape.pieces Piece.ports r = slotIndex T.shape Piece.outputs i)

theorem Layout.sewn_of_check {n : ℕ} (T : Layout) (es : List (Fin n × Fin n))
    (h : T.sewnCheck es = true) : T.Sewn es := by
  simp only [sewnCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨ht,hg⟩,hl⟩,hr⟩,hi⟩,ho⟩
  exact ⟨T.valid_of_check ht,specification_of_check hg,hl,hr,hi,ho⟩

private theorem circleColors_eq {n : ℕ} {es : List (Fin n × Fin n)} {S : Surface}
    {cs : List ℕ} {bits : Piece → ℕ} (H : Specification es S.pieces Piece.ports)
    (h : SlotSpec S bits cs.length) (a : Aligned n S cs bits) (c : Boundary es) :
    circleColors c.val cs = H.chart c ∘ h.owner := by
  funext i
  obtain ⟨hr,hi⟩ := a i
  let k : Fin n := ⟨representative (cs.get i),hr⟩
  have he : H.owner k = h.owner i := Fin.ext hi
  simp only [circleColors, dite_eq_left hr, Function.comp_apply]
  exact (H.chart_owner c k).symm.trans (congrArg (H.chart c) he)

open scoped Classical in
@[instance_reducible] noncomputable def boundaryFintype {n : ℕ} (es : List (Fin n × Fin n)) : Fintype (Boundary es) :=
  @Subtype.fintype _ _ _ inferInstance

attribute [local instance] boundaryFintype

/-- Multiply the disk characters at a common port coloring and take the
two Fourier coefficients on the incoming and outgoing closure circles. -/
noncomputable def Layout.colorEntry {n : ℕ} (T : Layout) (es : List (Fin n × Fin n)) (l r x y : ℕ) : ℂ :=
  ∑ c : Boundary es,
    diskCharacter (circleColors c.val T.left) (fun i => l.testBit i) (diskExponent T.left) *
    diskCharacter (circleColors c.val T.right) (fun i => r.testBit i) (diskExponent T.right) *
    dualTensorCoeff (circleColors c.val T.input) (fun i => x.testBit i) *
    tensorCoeff (circleColors c.val T.output) (fun i => y.testBit i)

theorem Layout.entry_eq_port_sum {n : ℕ} (T : Layout) (es : List (Fin n × Fin n))
    (h : T.Sewn es) (l r x y : ℕ) : (T.shape.entry l r x y : ℂ) = T.colorEntry es l r x y := by
  obtain ⟨ht,H,a,b,i,o⟩ := h
  rw [T.fourier ht, colorEntry]
  refine (H.chart.sum_comp _).symm.trans ?_
  apply Finset.sum_congr rfl
  intro c _
  rw [circleColors_eq H ht.1 a, circleColors_eq H ht.2.1 b,
    circleColors_eq H ht.2.2.1 i, circleColors_eq H ht.2.2.2.1 o]
  rfl

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
