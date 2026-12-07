-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/RowView.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Incidence

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/RowView.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- A finite comparison ties the matching, the two shifts, the live set and
every projected incoming entry to the numerical stage. -/
def Stage.viewAt (S : Stage) (final : Bool) (t : RowView) (i : ℕ) : Bool :=
  (if i < S.size then decide (t.vertexWord i = S.expectedVertex final i ∧ S.rawVertexWord i ≠ 0) else true) &&
    S.incidenceAt final t.incoming i

def Stage.viewBlock (S : Stage) (final : Bool) (t : RowView) (start len : ℕ) : Bool :=
  (List.range len).all fun k => if start+k ≤ S.size then S.viewAt final t (start+k) else true

structure Stage.ViewChecked (S : Stage) (final : Bool) (t : RowView) : Prop where
  size : t.size = S.size
  width : t.width = S.boundarySize
  oriented : t.orientation = S.rawMatching S.size
  vertices : ∀ i < S.size, t.vertexWord i = S.expectedVertex final i
  present : ∀ i < S.size, S.rawVertexWord i ≠ 0
  rows : ∀ i ≤ S.size, S.incidenceAt final t.incoming i = true

theorem Stage.viewCheckedOfBlocks (S : Stage) (final : Bool) (t : RowView)
    (size : t.size = S.size) (bound : t.width = S.boundarySize)
    (ori : t.orientation = S.rawMatching S.size)
    (width count : ℕ) (positive : 0 < width) (enough : S.size < count*width)
    (pages : ∀ j : Fin count, S.viewBlock final t (width*j.val) width = true) :
    S.ViewChecked final t := by
  have get (i : ℕ) (hi : i ≤ S.size) : S.viewAt final t i = true := by
    let j : Fin count := ⟨i/width,(Nat.div_lt_iff_lt_mul positive).2 (lt_of_le_of_lt hi enough)⟩
    have h := List.all_eq_true.mp (pages j) (i%width) (List.mem_range.mpr (Nat.mod_lt _ positive))
    have e : width*j.val+i%width = i := Nat.div_add_mod _ _
    simpa only [e,hi,ite_true] using h
  have vertex (i : ℕ) (hi : i < S.size) :
      t.vertexWord i = S.expectedVertex final i ∧ S.rawVertexWord i ≠ 0 := by
    have h := (Bool.and_eq_true_iff.mp (get i hi.le)).1
    simpa only [hi,ite_true,decide_eq_true_eq] using h
  exact ⟨size,bound,ori,fun i hi => (vertex i hi).1,fun i hi => (vertex i hi).2,
    fun i hi => (Bool.and_eq_true_iff.mp (get i hi)).2⟩

theorem Stage.ViewChecked.pivot {S : Stage} {t : RowView} (h : S.ViewChecked false t)
    (C : S.Certified) {T : ProductTable} {F : Type*} [CommRing F] (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true) (j : ℕ) (hj : j < S.count)
    (one : A.value (S.matching (S.pivot j).upper) (S.matching (S.pivot j).upper) 0 = 1) :
    S.eliminate (S.rowEntry A t.incoming) j (S.pivot j).upper (S.pivot j).lower =
      ((S.pivot j).sign : F) :=
  C.actual_pivot A look _ (S.agrees_of_incidence A _ h.rows) j hj one

theorem Stage.ViewChecked.reduced {S : Stage} {t u : RowView}
    (h : S.ViewChecked false t) (g : S.ViewChecked true u)
    (C : S.Certified) {T : ProductTable} {F : Type*} [CommRing F] (A : Interpretation T F)
    (look : ∀ k < 2^S.lookup.bits, S.lookup.slotCheck T k = true)
    (z : ℕ) (hz : z ≤ S.size) (rz : S.role z = 0)
    (i : ℕ) (hi : i < S.size) (ri : S.role i = 0) :
    S.eliminate (S.rowEntry A t.incoming) S.count z i = S.rowEntry A u.incoming z i :=
  C.incoming_survivor A look _ _ h.rows g.rows z hz rz i hi ri

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
