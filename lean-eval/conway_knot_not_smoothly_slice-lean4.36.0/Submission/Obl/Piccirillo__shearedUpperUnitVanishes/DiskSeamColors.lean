-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSeamColors.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching

variable {G : Layout} {T : Move} {D : Type*}

/-- A color assignment on the two input boundaries with all shared wires
identified and the prescribed colors on the surviving boundary. -/
def Extends (G : Layout) (φ : Fin G.after → D) (f : Fin (Size G) → D) : Prop :=
  (∀ i j : Fin (Size G), wireAt G i.val = j.val → f i = f j) ∧
  ∀ (k : Fin G.after) (i : Fin (Size G)), outputAt G k.val = i.val → f i = φ k

abbrev Extension (G : Layout) (φ : Fin G.after → D) := {f // Extends G φ f}

def Consistent (G : Layout) (T : Move) (f : Fin (Size G) → D) : Prop :=
  ∀ i j : Fin (Size G), pair G T i.val = j.val → f i = f j

abbrev SeamFiber (G : Layout) (T : Move) (φ : Fin G.after → D) :=
  {z : Extension G φ // Consistent G T z.val}

abbrev PieceFiber (G : Layout) (T : Move) (φ : Fin G.after → D) :=
  {f : Pieces G T → D // ∀ (k : Fin G.after) (i : Fin (Size G)),
    outputAt G k.val = i.val → f (Quot.mk _ i) = φ k}

def descend (φ : Fin G.after → D) : SeamFiber G T φ ≃ PieceFiber G T φ where
  toFun u := ⟨Quot.lift u.val.val (fun a b h => h.elim (u.property a b) (u.val.property.1 a b)),
    u.val.property.2⟩
  invFun z := ⟨⟨fun i => z.val (Quot.mk _ i),fun i j h => congrArg z.val (Quot.sound (Or.inr h)),
    z.property⟩,fun i j h => congrArg z.val (Quot.sound (Or.inl h))⟩
  left_inv u := rfl
  right_inv z := by
    apply Subtype.ext
    funext x
    induction x using Quot.ind with | _ i => rfl

abbrev Fits {n w : ℕ} (M : IsMatching n w) (φ : Fin n → D) := ∀ k, φ (M.mate k) = φ k

private theorem owner_color {n w : ℕ} {M : IsMatching n w} {φ : Fin n → D} (fit : Fits M φ)
    (k : Fin n) : φ (M.owner k).val = φ k := by
  unfold IsMatching.owner
  split
  · rfl
  · exact fit k

variable (F : ForestOK G T) (O : OutputOK G T)

private def outputPiece (k : Fin G.after) : Pieces G T := Quot.mk _ ⟨outputAt G k.val,O.out_lt k⟩

private theorem from_owner (k : Fin G.after) :
    (matchingPieces F O).symm (.inr (O.newMatch.owner k)) = outputPiece O k :=
  (matchingPieces F O).symm_apply_eq.mpr (matching_output F O k).symm

private theorem output_color {φ : Fin G.after → D} (z : PieceFiber G T φ) (k : Fin G.after) :
    z.val (outputPiece O k) = φ k := z.property k _ rfl

include F in
private theorem fit_output {φ : Fin G.after → D} (z : PieceFiber G T φ) : Fits O.newMatch φ := by
  intro k
  rw [← output_color O z (O.newMatch.mate k),← output_color O z k]
  apply congrArg z.val
  apply (matchingPieces F O).injective
  exact (matching_output F O _).trans
    ((congrArg Sum.inr (O.newMatch.owner_mate k)).trans (matching_output F O k).symm)

def loopColors (φ : Fin G.after → D) : PieceFiber G T φ ≃
    {_u : Fin (ClosedCount T) → D // Fits O.newMatch φ} where
  toFun z := ⟨fun i => z.val ((matchingPieces F O).symm (.inl i)),fit_output F O z⟩
  invFun u := ⟨fun p => Sum.elim u.val (fun a : OpenArc O.newMatch => φ a.val) (matchingPieces F O p),by
    intro k i h
    have hi : i = ⟨outputAt G k.val,O.out_lt k⟩ := Fin.ext h.symm
    subst i
    dsimp only
    rw [matching_output F O k]
    exact owner_color u.property k⟩
  left_inv z := by
    apply Subtype.ext
    funext p
    obtain ⟨b,rfl⟩ := (matchingPieces F O).symm.surjective p
    cases b with
    | inl i => simp
    | inr a =>
      simp only [Equiv.apply_symm_apply,Sum.elim_inr]
      have h := from_owner F O a.val
      rw [O.newMatch.owner_self] at h
      exact ((congrArg z.val h).trans (output_color O z a.val)).symm
  right_inv u := by
    apply Subtype.ext
    funext i
    simp

/-- Color extensions across this attachment are precisely one color per new
internal circle when the exposed boundary assignment fits the new matching. -/
def colors (φ : Fin G.after → D) :
    SeamFiber G T φ ≃ {_u : Fin (ClosedCount T) → D // Fits O.newMatch φ} :=
  (descend φ).trans (loopColors F O φ)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors
