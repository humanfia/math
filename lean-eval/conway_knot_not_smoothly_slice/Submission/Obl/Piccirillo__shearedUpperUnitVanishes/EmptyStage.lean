-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/EmptyStage.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageRead

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open ColorBundle CompanionFrontiers SemanticDisk DiskReplay
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteInside ColorBundle.finiteGen ColorBundle.fiberFinite

variable (r : Bool) (H : Valid r)

private abbrev A := (stages r H).raw 0
private abbrev K := generators (tableOf r 0 emptyDisk)
private def zeroSite : (K r).Gen := ⟨⟨0,Nat.zero_lt_one⟩,by
  cases r <;> decide +kernel⟩

private theorem zero_id (a : (K r).Gen) : a.val.val = 0 := by
  have h : a.val.val < 1 := a.val.isLt
  omega

private theorem empty_raw (a : (A r H).shape.bundle.Gen) :
    a = (A r H).shape.unitGen (A r H).oriented := by
  obtain ⟨⟨⟩,f⟩ := a
  exact congrArg (Sigma.mk ()) (Subsingleton.elim (α := Empty → Bool) f _)

private def numbering : Renumber (K r) (A r H).shape.bundle where
  index := {
    toFun := fun _ => (A r H).shape.unitGen (A r H).oriented
    invFun := fun _ => zeroSite r H
    left_inv := fun a => Subtype.ext (Fin.ext (zero_id r a).symm)
    right_inv := fun a => (empty_raw r H a).symm }
  mate _ := funext fun k => ((stages r H).zero.false k).elim
  hom a := by
    change 0 = (emptyDisk.vertex a.val.val).hom
    rw [zero_id]
    rfl
  grade a := by
    change (A r H).shape.bundle.q ((A r H).shape.unitGen (A r H).oriented) =
      (emptyDisk.vertex a.val.val).quantum
    rw [unit_quantum,zero_id]
    rfl

private theorem empty_value (φ : Fin 0 → Bool) (a b d : ℕ) : DiskValue.value φ a b d = 1 := by
  have fits (m : ℕ) : DiskValue.fits m φ = true := by
    apply decide_eq_true
    exact fun i => i.elim0
  rw [DiskValue.value,DiskValue.monomial,fits,fits]
  exact DiskValue.Weight.value_unit

private theorem initial_value (φ : Fin (frontier r 0).length → Bool) (a b d : ℕ) :
    DiskValue.value φ a b d = 1 := by
  cases r <;> exact empty_value φ a b d

/-- The original empty disk is the recorded one-generator marked complex. -/
theorem empty_stage :
    Reduces (A r H).marked (stageRead r 0 H emptyDisk) := by
  refine .single ((numbering r H).edit _ _ ?_ ?_)
  · intro φ z a
    refine (stage_D r 0 H emptyDisk φ z a).trans ?_
    change DiskValue.row (placed r 0 emptyDisk) φ a.val.val.val _ (emptyDisk.incoming z.val.val.val) = 0
    rw [zero_id r z.val]
    rfl
  · intro φ o a
    refine (stage_U r 0 H emptyDisk φ o a).trans ?_
    change DiskValue.row (placed r 0 emptyDisk) φ a.val.val.val _ [⟨0,0,1⟩] =
      ((if (A r H).shape.unitGen (A r H).oriented = (A r H).shape.unitGen (A r H).oriented then 1 else 0 : ℚ) : ℂ)
    rw [zero_id r a.val]
    simp [DiskValue.row]
    exact initial_value r φ _ _ _

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
