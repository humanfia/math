-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ExtensionRead.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SeamRow
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionPorts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CrossingWeights
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageRead

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionRead

open ColorBundle DiskReplay DiskReplay.DiskValue ExtensionBasis
open scoped Classical
noncomputable section

def reader (t : DiskReplay.Table) {n : ℕ} (O : ColorBundle (Fin n)) : Marked (vertexBundle t n) O where
  D φ z a := SeamRow.terms (t.incoming z.val.val.val) a.val.val.val (t.vertex a.val.val.val).matching
    (t.vertex z.val.val.val).matching φ
  U φ _ a := SeamRow.terms t.mark a.val.val.val (t.vertex a.val.val.val).matching t.oriented φ

theorem stage_reader {r : Bool} {j : Fin 32} (H : CompanionScan.Valid r) (t : DiskReplay.Table)
    (o : t.oriented = OrientedDiskScan.word r j) :
    CompanionScan.stageRead r j H t = reader t (CompanionScan.rawTarget r j H) := by
  apply congrArg₂ Marked.mk
  · funext φ z a
    exact CompanionScan.stage_D r j H t φ z a
  · funext φ z a
    refine (CompanionScan.stage_U r j H t φ z a).trans ?_
    change SeamRow.terms t.mark _ _ (OrientedDiskScan.word r j) φ = SeamRow.terms t.mark _ _ t.oriented φ
    rw [o]
    rfl

theorem selected {n m : ℕ} (h : n = m) (φ : Color n) (xs : List Term) (j a b : ℕ) :
    Expansion.selected j (value (SeamMatrix.castColor h φ) a b) xs = SeamRow.terms xs j a b φ := by
  subst m
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    change (k.coeff : ℂ)*(if k.src = j then value φ a b k.dots else 0) + _ =
      (if k.src = j then (k.coeff : ℂ)*value φ a b k.dots else 0) + _
    refine congrArg₂ (· + ·) ?_ ih
    by_cases hk : k.src = j <;> simp [hk]

theorem fits_cast {n m w : ℕ} (h : n = m) (φ : Color n) (hf : fits w φ = true) :
    fits w (SeamMatrix.castColor h φ) = true := by subst m; exact hf

theorem leaf_id (c : Crossing) (ψ : Color 4) (z a : (leaf c.negative).Fiber ψ) :
    ident (leaf c.negative) ψ z a = if z.val.1 = a.val.1 then
      value ψ (c.resolve z.val.1) (c.resolve z.val.1) 0 else 0 := by
  rw [CrossingWeights.identity]
  by_cases h : z.val.1 = a.val.1
  · simp only [ite_eq_left h]
    rw [h]
    rfl
  · simp only [ite_eq_right h]

theorem leaf_edge (c : Crossing) (ψ : Color 4) (z a : (leaf c.negative).Fiber ψ) (up : z.val.1 = true) :
    (RawWord.crossing c.negative).marked.D ψ z a = if false = a.val.1 then
      value ψ (c.resolve false) (c.resolve z.val.1) 0 else 0 := by
  rw [CrossingWeights.differential]
  by_cases h : a.val.1 = false
  · erw [ite_eq_left ⟨h,up⟩,ite_eq_left h.symm,h]
    rfl
  · erw [ite_eq_right (fun h' => h h'.1),ite_eq_right (Ne.symm h)]

theorem leaf_mark (c : Crossing) (ψ : Color 4) (z : ((RawWord.crossing c.negative).shape.orientation c.negative).Fiber ψ)
    (a : (leaf c.negative).Fiber ψ) :
    (RawWord.crossing c.negative).marked.U ψ z a = if c.negative = a.val.1 then
      value ψ (c.resolve c.negative) (c.resolve c.negative) 0 else 0 := by
  rw [CrossingWeights.marked]
  by_cases h : a.val.1 = c.negative
  · erw [ite_eq_left h,ite_eq_left h.symm,h]
    rfl
  · erw [ite_eq_right h,ite_eq_right (Ne.symm h)]

variable {r : Bool} {i : Fin 31} {S : Stage} {H : (DiskMatchingData.stage r i).Valid}
variable (V : S.Attachment) (K : ExtensionPorts.Geometry r i H S)

abbrev chart (r : Bool) (i : Fin 31) (H : (DiskMatchingData.stage r i).Valid) := StageSeamCharts.charts r i H
abbrev old (S : Stage) (r : Bool) (i : Fin 31) := vertexBundle S.before (DiskMatchingData.layout r i).before
abbrev expanded (S : Stage) (r : Bool) (i : Fin 31) := vertexBundle S.expanded (DiskMatchingData.layout r i).after
abbrev ren := renumber V.extension (chart r i H) (ExtensionPorts.laws V K)

variable {φ : Color (DiskMatchingData.layout r i).after}

def pair (x : (expanded S r i).Fiber φ) : (chart r i H).Pair (old S r i) (leaf S.crossing.negative) φ :=
  ⟨((ren V K).index x.val).1,((ren V K).fiber φ x).property⟩

theorem fiber (x : (expanded S r i).Fiber φ) :
    (ren V K).fiber φ x = ((chart r i H).groupJoined (old S r i) (leaf S.crossing.negative) φ).symm
      ⟨pair V K x,labels _ (S.chart.fromId x.val.val.val).label⟩ := rfl

include V in
theorem fits_at (x : (expanded S r i).Fiber φ) :
    fits (S.expanded.vertex x.val.val.val).matching (SeamMatrix.castColor K.widths.outer.symm φ) = true := by
  apply fits_cast
  let z := children V.extension x.val
  have M := (K.live z.1.1 z.1.2).after
  have e := Expansion.Attachment.matching S V x.val.val.isLt
  apply ExtensionPorts.fits_packed _ x.property
  change PackedDiskMatching.IsMatching _ (S.expanded.vertex x.val.val.val).matching
  erw [e]
  exact M

def sign (t : DiskReplay.Table) (j : ℕ) : ℤ := if (t.vertex j).hom % 2 = 0 then 1 else -1

include K in
theorem parity_row (ψ : Color (DiskMatchingData.layout r i).before) (z a : (old S r i).Fiber ψ) :
    parity (old S r i) ψ z a =
      SeamRow.terms [⟨z.val.val.val,0,sign S.before z.val.val.val⟩] a.val.val.val
        (S.before.vertex a.val.val.val).matching (S.before.vertex z.val.val.val).matching ψ := by
  by_cases e : z = a
  · subst z
    have h := ExtensionPorts.old_identity K a.val ψ a.property
    rw [parity,Matrix.diagonal_apply_eq]
    change paritySign (S.before.vertex a.val.val.val).hom = _
    by_cases ev : (S.before.vertex a.val.val.val).hom % 2 = 0 <;>
      simp [SeamRow.terms,h,paritySign,sign,ev]
  · have ne : z.val.val.val ≠ a.val.val.val := fun h => e (Subtype.ext (Subtype.ext (Fin.ext h)))
    simp [SeamRow.terms,parity,Matrix.diagonal_apply_ne _ e,ne]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionRead
