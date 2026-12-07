-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurView.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.AlignedSites
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurRecordData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageRead
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SchurSites

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
open ColorBundle SemanticDisk
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

def siteIndex (t : DiskReplay.Table) (q : ℤ) : Site (ReplaySemanticDisk.table t q) ≃ (view t).Site :=
  Equiv.subtypeEquivRight (fun i => by
    change (DiskReplay.entry t.vertices i.val != 0) = true ↔ DiskReplay.entry t.vertices i.val ≠ 0
    exact bne_iff_ne)

theorem fields {S : Stage} {f : Bool} {t : DiskReplay.Table}
    (g : S.ViewChecked f (view t)) (q : ℤ) (a : Site (ReplaySemanticDisk.table t q)) :
    (t.vertex a.val.val).matching = S.rawMatching a.val.val ∧
    (t.vertex a.val.val).hom = S.hom a.val.val ∧ (t.vertex a.val.val).quantum = S.quantum a.val.val := by
  let u := siteIndex t q a
  have e := g.live_word u
  have ne : DiskReplay.entry t.vertices a.val.val ≠ 0 := u.property
  change DiskReplay.entry t.vertices a.val.val = S.rawVertexWord a.val.val at e
  rw [e] at ne
  simp only [DiskReplay.Table.vertex,DiskReplay.readVertex,e,ite_eq_right ne,Nat.shiftRight_eq_div_pow]
  have h := S.rawVertex_fields a.val.val
  simpa only [Nat.shiftRight_eq_div_pow] using h

def numbering {S : Stage} {f : Bool} {t : DiskReplay.Table}
    (g : S.ViewChecked f (view t)) (C : S.Certified) (q : ℤ) :
    Renumber (generators (ReplaySemanticDisk.table t q)) (S.family t.boundary.length (S.endIndex f)) where
  index := (siteIndex t q).trans (g.siteEquiv C)
  mate a := congrArg (fun w => packedMate (n := t.boundary.length) w) (fields g q a).1.symm
  hom a := (fields g q a).2.1.symm
  grade a := (fields g q a).2.2.symm

def inverseNumbering {B : Type} {K X : ColorBundle B} (s : Renumber K X) : Renumber X K where
  index := s.index.symm
  mate x := by simpa only [Equiv.apply_symm_apply] using (s.mate (s.index.symm x)).symm
  hom x := by simpa only [Equiv.apply_symm_apply] using (s.hom (s.index.symm x)).symm
  grade x := by simpa only [Equiv.apply_symm_apply] using (s.grade (s.index.symm x)).symm

/-- The complex character on physical dot masks, extended multiplicatively to
the composite words used by the elimination proof. -/
structure Model (S : Stage) (n : ℕ) where
  product : ProductTable
  eval : (Fin n → Bool) → Interpretation product ℂ
  slots : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck product k = true
  atom : ∀ φ a b d, d < 128 → (eval φ).value a b d =
    DiskReplay.DiskValue.value φ (readBank S.patterns a) (readBank S.patterns b) d
  unit : ∀ φ j, j < S.count →
    Fits (packedMate (S.rawMatching (S.pivot j).lower)) φ →
    (eval φ).value (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1
  absent : ∀ φ j, j < S.count →
    ¬Fits (packedMate (S.rawMatching (S.pivot j).lower)) φ →
    ∀ b d, (eval φ).value (S.matching (S.pivot j).lower) b d = 0

variable {S : Stage} {n : ℕ} (M : Model S n)

def Model.input (t : DiskReplay.Table) : Stage.Input n :=
  fun φ => S.rowEntry (M.eval φ) (view t).incoming

theorem Model.pivots {t : DiskReplay.Table} (g : S.ViewChecked false (view t))
    (C : S.Certified) : S.PivotLaw (M.input t) where
  pivot j hj φ hv := g.pivot C (M.eval φ) M.slots j hj (M.unit φ j hj hv)
  absent j hj φ hv z := S.rowEntry_zero_col _ _ _ (fun b d => M.absent φ j hj hv (S.matching b) d) z

theorem row_dots (t : DiskReplay.Table) (φ : Fin t.boundary.length → Bool) (a b : ℕ)
    (ts : List DiskReplay.Term) :
    evalDots (fun d => DiskReplay.DiskValue.value φ (t.vertex a).matching b d)
      (valuesAt a (ts.map fromTerm)) = DiskReplay.DiskValue.row t φ a b ts := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.src = a <;>
      simp [valuesAt,fromTerm,evalDots,DiskReplay.DiskValue.row,hx] at ih ⊢ <;> exact ih

theorem Model.row {t : DiskReplay.Table} (M : Model S t.boundary.length)
    (a z : ℕ) (b : ℕ) (ts : List DiskReplay.Term) (φ : Fin t.boundary.length → Bool)
    (src : (t.vertex a).matching = S.rawMatching a) (dst : b = S.rawMatching z)
    (rows : (view t).incoming z = ts.map fromTerm)
    (bound : ∀ p ∈ (view t).incoming z, p.dots < 128) :
    M.input t φ z a = DiskReplay.DiskValue.row t φ a b ts := by
  change evalDots _ (valuesAt a ((view t).incoming z)) = _
  rw [evalDots_values_congr _ _ (M.atom φ (S.matching a) (S.matching z)) _ _ bound,rows]
  change evalDots (fun d => DiskReplay.DiskValue.value φ (S.rawMatching a) (S.rawMatching z) d) _ = _
  rw [← src,← dst]
  exact row_dots t φ a b ts

theorem Model.differential {f : Bool} {t : DiskReplay.Table} (M : Model S t.boundary.length)
    (g : S.ViewChecked f (view t)) (q : ℤ) (φ : Fin t.boundary.length → Bool)
    (z a : (generators (ReplaySemanticDisk.table t q)).Fiber φ) :
    M.input t φ z.val.val.val a.val.val.val = (ReplaySemanticDisk.read t q).D φ z a := by
  rw [ReplaySemanticDisk.differential]
  have ne : z.val.val.val ≠ (view t).size := z.val.val.isLt.ne
  exact M.row _ _ _ _ _ (fields g q a.val).1 (fields g q z.val).1
    (by rw [RowView.incoming,ite_eq_right ne,view_rows])
    (by rw [RowView.incoming,ite_eq_right ne]; exact incomingWord_bounded _)

theorem Model.marked {f : Bool} {t : DiskReplay.Table} (M : Model S t.boundary.length)
    (g : S.ViewChecked f (view t)) (q : ℤ) (φ : Fin t.boundary.length → Bool)
    (o : (orientation (ReplaySemanticDisk.table t q)).Fiber φ)
    (a : (generators (ReplaySemanticDisk.table t q)).Fiber φ) (bound : MarkBound t) :
    M.input t φ S.size a.val.val.val = (ReplaySemanticDisk.read t q).U φ o a := by
  rw [ReplaySemanticDisk.marked]
  exact M.row _ _ _ _ _ (fields g q a.val).1 g.oriented
    (by rw [RowView.incoming,ite_eq_left g.size.symm]; rfl)
    (by rw [RowView.incoming,ite_eq_left g.size.symm]; exact bound)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
