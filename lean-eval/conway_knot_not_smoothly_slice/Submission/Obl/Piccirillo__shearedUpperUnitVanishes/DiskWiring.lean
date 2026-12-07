-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskWiring.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSeamColors

def old (G : Layout) (i : Fin G.before) : Fin (Size G) :=
  ⟨i.val,Nat.lt_add_right 4 i.isLt⟩

def corner (G : Layout) (k : Fin 4) : Fin (Size G) :=
  ⟨G.before + k.val,Nat.add_lt_add_left k.isLt _⟩

private theorem corner_lt : ∀ (v : Bool) (k : Fin 4), k.val ^^^ (if v then 3 else 2) < 4 := by
  decide +kernel

def quadMate (v : Bool) (k : Fin 4) : Fin 4 := ⟨k.val ^^^ (if v then 3 else 2),corner_lt v k⟩

theorem quad_involution : ∀ v k, quadMate v (quadMate v k) = k := by decide +kernel

variable {G : Layout} {T : Move} {D : Type*}

private theorem pair_old (M : IsMatching G.before T.source) (k : Fin G.before) :
    pair G T (old G k).val = (old G (M.mate k)).val := ite_eq_left k.isLt

private theorem pair_corner (k : Fin 4) :
    pair G T (corner G k).val = (corner G (quadMate T.vertical k)).val := by
  simp [pair,corner,quadMate]

def leftRead {φ : Fin G.after → D} (θ : Extension G φ) (i : Fin G.before) : D := θ.val (old G i)
def rightRead {φ : Fin G.after → D} (θ : Extension G φ) (k : Fin 4) : D := θ.val (corner G k)

def Respects {A : Type*} (p : A → A) (x : A → D) : Prop := ∀ i, x (p i) = x i

theorem consistent_iff (M : IsMatching G.before T.source) {φ : Fin G.after → D} (θ : Extension G φ) :
    Consistent G T θ.val ↔ Respects M.mate (leftRead θ) ∧
      Respects (quadMate T.vertical) (rightRead θ) := by
  constructor
  · intro h
    exact ⟨fun i => (h _ _ (pair_old M i)).symm,fun k => (h _ _ (pair_corner k)).symm⟩
  · rintro ⟨hm,hn⟩ i j h
    by_cases hi : i.val < G.before
    · let k : Fin G.before := ⟨i.val,hi⟩
      have a : i = old G k := rfl
      have b : j = old G (M.mate k) := Fin.ext (h.symm.trans (a ▸ pair_old M k))
      rw [a,b]
      exact (hm k).symm
    · let k : Fin 4 := ⟨i.val-G.before,by have := i.isLt; change _ < G.before+4 at this; omega⟩
      have a : i = corner G k := Fin.ext (by change i.val = G.before + (i.val-G.before); omega)
      have b : j = corner G (quadMate T.vertical k) := Fin.ext (h.symm.trans (a ▸ pair_corner k))
      rw [a,b]
      exact (hn k).symm

/-- A concrete seam chart for the previous matching and either of the two
four-port crossing matchings. All port numbers are those of the computation. -/
def chart (F : ForestOK G T) (O : OutputOK G T) (φ : Fin G.after → D) :
    {θ : Extension G φ // Respects O.oldMatch.mate (leftRead θ) ∧
      Respects (quadMate T.vertical) (rightRead θ)} ≃
    {_c : Fin (ClosedCount T) → D // Respects O.newMatch.mate φ} :=
  (Equiv.subtypeEquivRight fun θ => (consistent_iff O.oldMatch θ).symm).trans (colors F O φ)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring
