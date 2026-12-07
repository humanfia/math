-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/TypedEntries.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.TraceChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.Degrees
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PlainAssembly

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk ColorBundle ColorBundle.Charts
open scoped Classical
noncomputable section

attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

/-- Give both disks the frontier on which the closing is performed. -/
abbrev atWidth (n : ℕ) (T : SemanticDisk.Table) : SemanticDisk.Table := {T with width := n}

abbrev gens (n : ℕ) (T : SemanticDisk.Table) := generators (atWidth n T)
abbrev oriented (n : ℕ) (T : SemanticDisk.Table) := orientation (atWidth n T)

def siteID {T : SemanticDisk.Table} (x : Site T) : ℕ := x.val.val

theorem siteID_injective (T : SemanticDisk.Table) : Function.Injective (siteID (T := T)) :=
  fun _ _ h => Subtype.ext (Fin.ext h)

def named (L R : SemanticDisk.Table) (p : Site L × Site R) (label : ℕ) : BasisState :=
  ⟨siteID p.1,siteID p.2,label⟩

def jointPair {n : ℕ} {E : Type} (X Y : ColorBundle (Fin n)) (φ : E → Bool) (p : X.Gen × Y.Gen) :
    Pair (finalCharts n E) X Y φ := ⟨p,fun _ => rfl⟩

def diskPoint {n : ℕ} {E : Type} (L R : SemanticDisk.Table) (φ : E → Bool)
    (p : Site L × Site R) (k : ℕ) :=
  joinedPoint (gens n L) (gens n R) (jointPair _ _ φ p) k

def unitPoint {n : ℕ} {E : Type} (L R : SemanticDisk.Table) (φ : E → Bool) :=
  joinedPoint (oriented n L) (oriented n R) (jointPair _ _ φ ((),())) 0

/-- The two disk marks land in their sewn orientation object. Reading its
all-unit coordinate implements the final scalar evaluation. -/
def closedDisks (n : ℕ) (E : Type) (L R : SemanticDisk.Table) :=
  (finalCharts n E).assembly.paste (SemanticDisk.read (atWidth n L)) (SemanticDisk.read (atWidth n R))
    (ident ((finalCharts n E).joined (oriented n L) (oriented n R)))

private theorem id_entry (n : ℕ) (T : SemanticDisk.Table) (φ : Fin n → Bool)
    (j i : (gens n T).Fiber φ) :
    ident (gens n T) φ j i = if siteID i.val = siteID j.val then 1 else 0 := by
  by_cases h : i = j
  · subst i
    simp [ident]
  · have e : siteID i.val ≠ siteID j.val := fun v => h (Subtype.ext ((siteID_injective T) v))
    simp [ident,(Ne.symm h),e]

private theorem parity_entry (n : ℕ) (T : SemanticDisk.Table) (φ : Fin n → Bool)
    (j i : (gens n T).Fiber φ) :
    parity (gens n T) φ j i =
      if siteID i.val = siteID j.val then (signAt T.data (siteID j.val) : ℂ) else 0 := by
  by_cases h : i = j
  · subst i
    simp only [parity,Matrix.diagonal_apply_eq,ite_true,signAt,paritySign]
    change (if (T.data.vertex (siteID j.val)).hom % 2 = 0 then (1 : ℂ) else -1) =
      Int.cast (if (T.data.vertex (siteID j.val)).hom % 2 = 0 then 1 else -1)
    split <;> norm_num
  · have e : siteID i.val ≠ siteID j.val := fun v => h (Subtype.ext ((siteID_injective T) v))
    simp [parity,Matrix.diagonal_apply_ne _ (Ne.symm h),e]

private def diffValue (n : ℕ) (T : SemanticDisk.Table) (φ : Fin n → Bool) (j i : Site T) : ℂ :=
  diskRead n T.data (siteID i) (T.data.vertex (siteID j)).matching (T.data.incoming (siteID j)) φ

private def markValue (n : ℕ) (T : SemanticDisk.Table) (φ : Fin n → Bool) (_ : Unit) (i : Site T) : ℂ :=
  diskRead n T.data (siteID i) T.data.oriented T.data.mark φ

private def idValue (T : SemanticDisk.Table) (j i : Site T) : ℂ := if siteID i = siteID j then 1 else 0

private def parityValue (T : SemanticDisk.Table) (j i : Site T) : ℂ :=
  if siteID i = siteID j then (signAt T.data (siteID j) : ℂ) else 0

theorem closedD_entry {n : ℕ} {E : Type} (L R : SemanticDisk.Table) (φ : E → Bool)
    (p r : Site L × Site R) (y x : ℕ)
    (src : Recorded n (L.data.vertex (siteID r.1)).matching (R.data.vertex (siteID r.2)).matching)
    (dst : Recorded n (L.data.vertex (siteID p.1)).matching (R.data.vertex (siteID p.2)).matching) :
    (closedDisks n E L R).D φ (diskPoint L R φ p y) (diskPoint L R φ r x) =
      valueD n L.data R.data (named L R p y) (named L R r x) := by
  let m := sourceShape L.data R.data (named L R r x)
    (L.data.vertex (siteID p.1)).matching (R.data.vertex (siteID p.2)).matching
  let s := jointPair (gens n L) (gens n R) φ r
  let t := jointPair (gens n L) (gens n R) φ p
  have l := m.glue_trace (SemanticDisk.read (atWidth n L)).D (ident (gens n R))
    (diffValue n L) (fun _ => idValue R) (fun _ _ _ => rfl) (id_entry n R) t s
    rfl rfl rfl rfl src dst y x
  have h := m.glue_trace (parity (gens n L)) (SemanticDisk.read (atWidth n R)).D
    (fun _ => parityValue L) (diffValue n R) (parity_entry n L) (fun _ _ _ => rfl) t s
    rfl rfl rfl rfl src dst y x
  exact congrArg₂ (· + ·) l h

theorem closedU_entry {n : ℕ} {E : Type} (L R : SemanticDisk.Table) (φ : E → Bool)
    (r : Site L × Site R) (x : ℕ)
    (src : Recorded n (L.data.vertex (siteID r.1)).matching (R.data.vertex (siteID r.2)).matching)
    (dst : Recorded n L.data.oriented R.data.oriented) :
    (closedDisks n E L R).U φ (unitPoint L R φ) (diskPoint L R φ r x) =
      valueU n L.data R.data (named L R r x) := by
  let m := sourceShape L.data R.data (named L R r x) L.data.oriented R.data.oriented
  let s := jointPair (gens n L) (gens n R) φ r
  let t := jointPair (oriented n L) (oriented n R) φ ((),())
  have eq := m.glue_trace (SemanticDisk.read (atWidth n L)).U (SemanticDisk.read (atWidth n R)).U
    (markValue n L) (markValue n R) (fun _ _ _ => rfl) (fun _ _ _ => rfl) t s
    rfl rfl rfl rfl src dst 0 x
  let f := (finalCharts n E).assembly.tensor (SemanticDisk.read (atWidth n L)).U
    (SemanticDisk.read (atWidth n R)).U
  exact (congrFun (congrFun (congrFun (ident_comp f) φ) (unitPoint L R φ)) (diskPoint L R φ r x)).trans eq

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
