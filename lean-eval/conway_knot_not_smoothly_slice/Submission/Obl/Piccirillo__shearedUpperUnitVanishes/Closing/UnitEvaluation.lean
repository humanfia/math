-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/UnitEvaluation.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.ReplayTables

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open SemanticDisk ColorBundle ColorBundle.Charts
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite Wiring.finiteLift

abbrev leftMark := ReplaySemanticDisk.read DiskReplay.left31Reduced (-7)
abbrev rightMark := ReplaySemanticDisk.read DiskReplay.right31Reduced 3

abbrev joinedOrientation (E : Type) := (finalCharts 12 E).joined (oriented 12 leftStage) (oriented 12 rightStage)

/-- Re-express the selected row of a closed marked map as a realization of
the joined orientation object. This preserves its entire rational problem. -/
def readUnitRealization {E : Type} {O : ColorBundle E} {φ : E → Bool} {o : O.Fiber φ}
    {u : (joinedOrientation E).Hom O}
    (X : Realization ((finalCharts 12 E).assembly.paste leftMark rightMark u) φ o)
    (hu : ∀ a, comp u ((finalCharts 12 E).assembly.tensor leftMark.U rightMark.U) φ o a =
      (finalCharts 12 E).assembly.tensor leftMark.U rightMark.U φ (unitPoint leftStage rightStage φ) a) :
    Realization (replayClosed E) φ (unitPoint leftStage rightStage φ) where
  problem := X.problem
  grade := X.grade
  differential := X.differential
  evaluation := by
    ext ⟨⟩ a
    have hx := congrFun (congrFun X.evaluation ()) a
    let f := (finalCharts 12 E).assembly.tensor leftMark.U rightMark.U
    have idf := congrFun (congrFun (congrFun (ident_comp f) φ) (unitPoint leftStage rightStage φ)) a
    exact (hx.trans (hu a)).trans idf.symm

/-- Transport the two oriented disk targets to their stored singleton
bundles, together with the all-unit coordinate read by the seam output. -/
theorem readReindexedRealization {E : Type} {T U : ColorBundle (Fin 12)} {O : ColorBundle E}
    {φ : E → Bool} {o : O.Fiber φ}
    (ht : T = oriented 12 leftStage) (hu : U = oriented 12 rightStage)
    {A : Marked (gens 12 leftStage) T} {B : Marked (gens 12 rightStage) U}
    (ha : A ≍ leftMark) (hb : B ≍ rightMark)
    {u : ((finalCharts 12 E).joined T U).Hom O}
    (p : ((finalCharts 12 E).joined T U).Fiber φ) (hp : p ≍ unitPoint (n := 12) leftStage rightStage φ)
    (X : Realization ((finalCharts 12 E).assembly.paste A B u) φ o)
    (row : ∀ a, comp u ((finalCharts 12 E).assembly.tensor A.U B.U) φ o a =
      (finalCharts 12 E).assembly.tensor A.U B.U φ p a) :
    ∃ Y : Realization (replayClosed E) φ (unitPoint leftStage rightStage φ), Y.problem = X.problem := by
  subst T U
  cases eq_of_heq ha
  cases eq_of_heq hb
  cases eq_of_heq hp
  exact ⟨readUnitRealization X row,rfl⟩

/-- A singleton oriented output makes the choice of its compatible fiber
index unique. This identifies each retargeted stage mark with its disk row. -/
theorem marked_heq_of_rows {V : Type} {G O T : ColorBundle V} (e : O = T)
    (A : Marked G O) (B : Marked G T) (hd : A.D = B.D)
    (f : ∀ φ, O.Fiber φ → T.Fiber φ) (h : ∀ φ x y, A.U φ x y = B.U φ (f φ x) y)
    (unique : ∀ φ, Subsingleton (T.Fiber φ)) : A ≍ B := by
  subst O
  apply heq_of_eq
  have uu : A.U = B.U := by
    funext φ x y
    exact (h φ x y).trans (congrArg (fun j => B.U φ j y) ((unique φ).elim _ _))
  cases A
  cases B
  congr

theorem orientation_quantum {E : Type} (φ : E → Bool)
    (r : Recorded 12 leftDisk.data.oriented rightDisk.data.oriented) :
    (joinedOrientation E).q (unitPoint leftStage rightStage φ).val = 1 := by
  let k := (finalChart (PortColors.partner (n := 12) leftDisk.data.oriented)
    (PortColors.partner rightDisk.data.oriented)).count
  have hk : k = 5 := r.count.trans mark_circle_count
  change (-7 : ℤ) + 3 + ((k : ℤ) - 2 * (Nat.card {i : Fin k // (0 : ℕ).testBit i.val = true} : ℤ)) = 1
  have : IsEmpty {i : Fin k // (0 : ℕ).testBit i.val = true} :=
    ⟨fun j => by simpa using j.property⟩
  rw [Nat.card_of_isEmpty,hk]
  norm_num

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
