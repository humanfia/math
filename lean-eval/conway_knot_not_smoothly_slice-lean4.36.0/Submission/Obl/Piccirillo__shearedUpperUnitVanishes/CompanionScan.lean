-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/CompanionScan.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanDegrees
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSeamCharts
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.EffectiveSlots
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionWord
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ClosedBraid

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
open ColorBundle
open Submission.Lib.BraidLee
open CompanionFrontiers CompanionDegrees
open scoped Classical
noncomputable section
attribute [local instance] Pattern.finiteInside

abbrev Valid (r : Bool) := ∀ i, (DiskMatchingData.stage r i).Valid

def stages (r : Bool) (H : Valid r) : Scan 31 where
  Port i := Fin (frontier r i).length
  zero := by rw [starting_frontier]; exact ⟨Fin.elim0⟩
  negative i := negative (cell r i)
  wire i := LedgerSeamChart.wiring (DiskMatchingData.layout r i)
  charts i := StageSeamCharts.charts r i (H i)
  effective i := LedgerSeamChart.effective _ (DiskLayoutGeometry.output_bounded r i)

def bits (s : Resolution braid) (r : Bool) (i : Fin 32) (k : Fin i.val) : Bool :=
  s (cell r (Scan.position i k))

def state (s : Resolution braid) (r : Bool) (H : Valid r) (i : Fin 32) :=
  (stages r H).states i (bits s r i)

theorem state_next (s : Resolution braid) (r : Bool) (H : Valid r) (i : Fin 31) :
    state s r H i.succ = (state s r H i.castSucc,s (cell r i)) := rfl

theorem state_oriented (r : Bool) (H : Valid r) (i : Fin 32) :
    state negative r H i = ((stages r H).raw i).oriented := (stages r H).oriented i

theorem hom_end (s : Resolution braid) (r : Bool) (H : Valid r) :
    ((stages r H).raw 31).shape.hom (state s r H 31) = diskHom s r :=
  (stages r H).hom_states 31 (bits s r 31)

theorem shift_end (s : Resolution braid) (r : Bool) (H : Valid r) :
    ((stages r H).raw 31).shape.shift (state s r H 31) = diskQuantum s r :=
  (stages r H).shift_states 31 (bits s r 31)

variable {E : Type} {G : Wiring (Fin 12) (Fin 12) E} (F : Charts G) (eff : EffectiveWiring G)
  (HL : Valid false) (HR : Valid true)

def closed : RawWord E := RawWord.sew F eff ((stages false HL).raw 31) ((stages true HR).raw 31)

def resolution : (closed F eff HL HR).shape.State ≃ Resolution braid :=
  (((stages false HL).states 31).symm.prodCongr ((stages true HR).states 31).symm).trans
    resolutionSplit.symm

theorem resolution_state (s : Resolution braid) :
    (resolution F eff HL HR).symm s = (state s false HL 31,state s true HR 31) := rfl

theorem resolution_oriented : resolution F eff HL HR (closed F eff HL HR).oriented = negative := by
  apply (resolution F eff HL HR).eq_symm_apply.mp
  rw [resolution_state,state_oriented,state_oriented]
  rfl

theorem shift_closed (p : (closed F eff HL HR).shape.State) :
    (closed F eff HL HR).shape.shift p =
      diskQuantum (resolution F eff HL HR p) false + diskQuantum (resolution F eff HL HR p) true := by
  obtain ⟨s,rfl⟩ := (resolution F eff HL HR).symm.surjective p
  rw [Equiv.apply_symm_apply,resolution_state]
  exact congrArg₂ (· + ·) (shift_end s false HL) (shift_end s true HR)

def chart (circles : ∀ p, (closed F eff HL HR).shape.Inside p ≃ Circle (resolution F eff HL HR p)) :
    CircleChart (closed F eff HL HR).shape braid := ⟨resolution F eff HL HR,circles⟩

variable [IsEmpty E] (φ : E → Bool)
  (circles : ∀ p, (closed F eff HL HR).shape.Inside p ≃ Circle (resolution F eff HL HR p))

theorem quantum (z : (closed F eff HL HR).shape.bundle.Fiber φ) :
    quantumDegree ((chart F eff HL HR circles).closedIndex φ z) =
      (closed F eff HL HR).shape.bundle.q z.val := by
  let R := resolution F eff HL HR
  rcases z with ⟨⟨p,x⟩,hz⟩
  rw [quantum_split]
  change diskQuantum (R p) false + diskQuantum (R p) true +
    CompanionDegrees.labelDegree (x ∘ (circles p).symm) =
    (closed F eff HL HR).shape.shift p + Pattern.labelDegree x
  rw [shift_closed,CompanionDegrees.labelDegree_map,Pattern.labelDegree_count]
  simp only [CompanionDegrees.labelDegree,marks,Nat.card_eq_fintype_card,R]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionScan
