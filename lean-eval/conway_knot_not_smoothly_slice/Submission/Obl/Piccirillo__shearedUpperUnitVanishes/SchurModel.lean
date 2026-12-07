-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurModel.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurView
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurPivotData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Recorded
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskColorProducts

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
open ColorBundle DiskReplay.DiskValue
open scoped Classical
noncomputable section

abbrev Stage.character (S : Stage) (φ : Fin S.boundarySize → Bool) (a b d : ℕ) : ℂ :=
  value φ (readBank S.patterns a) (readBank S.patterns b) d

private theorem slot_eq (S : Stage) (f : ProductTable) (i : ℕ) :
    S.lookup.slotCheck f i = DiskReplay.Products.slotCheck S.productData f i := rfl

private theorem value_law (S : Stage) (i : ℕ) (φ : Fin S.boundarySize → Bool) :
    (S.lookup.queryAt i).ValueLaw (S.lookup.resultAt i) (S.character φ) ↔
    DiskReplay.Products.ValueLaw S.productData
      (DiskReplay.Products.decode (DiskReplay.entry S.productData.slots i)) φ := Iff.rfl

private theorem compatible {n w : ℕ} (h : PackedDiskMatching.IsMatching n w) (φ : Fin n → Bool) :
    fits w φ = true ↔ Fits (SemanticDisk.packedMate w) φ := by
  simp only [fits,decide_eq_true_eq,ReplaySemanticDisk.partner_eq h,SemanticDisk.packedMate_eq h,Fits]

set_option maxHeartbeats 1800000 in
/-- A checked multiplication for occupied slots suffices for the entire
sequence. Every formal composite on a missing color still acts by zero. -/
def modelFromSlots (S : Stage) (C : S.Certified) (N : S.Names) (f : ProductTable)
    (ok : ∀ i < 2^S.lookup.bits, S.lookup.slotCheck f i = true)
    (colors : ∀ i < 2^S.productData.bits, DiskReplay.Products.colorSlot S.productData i = true) :
    Model S S.boundarySize := by
  have law (φ : Fin S.boundarySize → Bool) (i : ℕ) (hi : i < 2^S.lookup.bits)
      (hu : readBank S.lookup.slots i ≠ 0) :
      (S.lookup.queryAt i).ValueLaw (S.lookup.resultAt i) (S.character φ) :=
    (value_law S i φ).2 (DiskReplay.Products.colorSlot_sound S.productData i (colors i hi) hu φ)
  refine ⟨S.lookup.complete f,fun φ => S.lookup.interpret f (S.character φ) ok (law φ),
    S.lookup.complete_slots f ok,?_,?_,?_⟩
  · intro φ a b d hd
    exact PartialProduct.extend_atom _ a b d hd
  · intro φ j hj hf
    change PartialProduct.extend (S.character φ) (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1
    rw [show S.matching (S.pivot j).upper = S.matching (S.pivot j).lower from
      (C.pivot_roles j hj).2.2.1.symm]
    have p := N.atPivot j hj
    exact (PartialProduct.extend_atom _ _ _ _ (by decide : 0 < 128)).trans
      (ReplaySemanticDisk.identity_from_faces p.2 φ ((compatible p.1 φ).2 hf))
  · intro φ j hj hf b d
    change PartialProduct.extend (S.character φ) (S.matching (S.pivot j).lower) b d = 0
    apply PartialProduct.extend_zero_source
    intro c k
    have h := (N.atPivot j hj).1
    have neg : fits (S.rawMatching (S.pivot j).lower) φ = false :=
      Bool.eq_false_iff.mpr (fun ht => hf ((compatible h φ).1 ht))
    change value φ (S.rawMatching (S.pivot j).lower) _ _ = 0
    simp [value,monomial,neg,Weight.value_zero]

def physicalModel (S : Stage) (C : S.Certified) (N : S.Names)
    (products : ∀ i < 2^S.productData.bits,
      DiskReplay.Products.slotCheck S.productData (DiskReplay.Products.mult S.productData) i = true)
    (colors : ∀ i < 2^S.productData.bits, DiskReplay.Products.colorSlot S.productData i = true) :
    Model S S.boundarySize :=
  modelFromSlots S C N (DiskReplay.Products.mult S.productData) (fun i hi =>
    (slot_eq S _ i).trans (products i hi)) colors

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
