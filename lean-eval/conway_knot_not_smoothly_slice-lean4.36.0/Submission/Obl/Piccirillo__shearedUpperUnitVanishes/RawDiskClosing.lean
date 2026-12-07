-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/RawDiskClosing.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.GluedBoundary
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing

open Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionCut
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionAttachment
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskLayoutGeometry
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskChart Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionDegrees

def endPosition (r : Bool) : Fin 12 ≃ Fin (frontier r 31).length :=
  finCongr (by rw [ending_frontier,List.length_ofFn])

theorem end_arc : ∀ r k, frontArc r 31 (endPosition r k) = seam k := by decide +kernel

variable {s : Resolution braid} {w v : ℕ} {r : Bool}

def seamOwner (C : Chart s r 31 w) (k : Fin 12) : OpenArc C.matching :=
  C.matching.owner (endPosition r k)

def endOf (C : Chart s r 31 w) (x : OpenArc C.matching) : Fin 12 := (endPosition r).symm x.val

theorem owner_endOf (C : Chart s r 31 w) (x : OpenArc C.matching) : seamOwner C (endOf C x) = x := by
  change C.matching.owner (endPosition r ((endPosition r).symm x.val)) = _
  rw [Equiv.apply_symm_apply,C.matching.owner_self]

variable (L : Chart s false 31 w) (R : Chart s true 31 v)

theorem seam_left (k : Fin 12) : L.parts (leftSeam s k) = .inr (seamOwner L k) := by
  have e : leftSeam s k = boundaryCircle false 31 s (endPosition false k) :=
    congrArg (Quot.mk _) (Subtype.ext (end_arc false k).symm)
  rw [e]
  exact L.boundary _

theorem seam_right (k : Fin 12) : R.parts (rightSeam s k) = .inr (seamOwner R k) := by
  have e : rightSeam s k = boundaryCircle true 31 s (endPosition true k) :=
    congrArg (Quot.mk _) (Subtype.ext (end_arc true k).symm)
  rw [e]
  exact R.boundary _

abbrev Overlay := Boundary (seamOwner L) (seamOwner R)
abbrev Blocks := Fin L.closed ⊕ Fin R.closed ⊕ Overlay L R

private def overlayEquiv : Glued (seamOwner L) (seamOwner R) ≃ Overlay L R :=
  byBoundary _ _ (endOf L) (endOf R) (owner_endOf L) (owner_endOf R)

/-- Coordinates in the two ordered lists of internal circles and the
alternating components of the twelve-port closing. -/
noncomputable def assemble : Glued (leftSeam s) (rightSeam s) ≃ Blocks L R :=
  (splitUnused L.parts (seamOwner L) (seam_left L)).trans ((Equiv.refl _).sumCongr
    ((splitRight (seamOwner L) (rightSeam s) R.parts (seamOwner R) (seam_right R)).trans
      ((Equiv.refl _).sumCongr (overlayEquiv L R))))

theorem assemble_port (k : Fin 12) :
    assemble L R (leftComponent (leftSeam s) (rightSeam s) (leftSeam s k)) =
      .inr (.inr (Quot.mk _ k)) := by
  change Sum.map id _ (splitUnused L.parts (seamOwner L) (seam_left L)
    (leftComponent (leftSeam s) (rightSeam s) (leftSeam s k))) = _
  rw [ResolutionGluing.split_left,seam_left,Sum.map_inr,Sum.map_inr]
  exact congrArg (fun z : Overlay L R => Sum.inr (Sum.inr z))
    (byBoundary_left _ _ (endOf L) (endOf R) (owner_endOf L) (owner_endOf R) k)

noncomputable def layout : Circle s ≃ Blocks L R := (closeCircles s).trans (assemble L R)

noncomputable def seamCircle (s : Resolution braid) (k : Fin 12) : Circle s :=
  (closeCircles s).symm (leftComponent (leftSeam s) (rightSeam s) (leftSeam s k))

theorem layout_port (k : Fin 12) : layout L R (seamCircle s k) = .inr (.inr (Quot.mk _ k)) := by
  simp only [layout,seamCircle,Equiv.trans_apply,Equiv.apply_symm_apply,assemble_port]

abbrev Labels (E : Type) := (Fin L.closed → E) × (Fin R.closed → E) × (Overlay L R → E)

/-- Independent monomial labels, or independent idempotent colors, on the
three groups of circles give exactly the frozen enhancement labels. -/
noncomputable def labels (E : Type) : (Circle s → E) ≃ Labels L R E :=
  ((layout L R).arrowCongr (Equiv.refl E)).trans ((Equiv.sumArrowEquivProdArrow ..).trans
    ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow ..)))

theorem quantum (u : Circle s → Bool) :
    quantumDegree (⟨s,u⟩ : Enhancement braid) =
      diskQuantum s false + diskQuantum s true + labelDegree (labels L R Bool u).1 +
      labelDegree (labels L R Bool u).2.1 + labelDegree (labels L R Bool u).2.2 := by
  let f : Blocks L R → Bool := u ∘ (layout L R).symm
  have g : labelDegree u = labelDegree f := (labelDegree_map (layout L R).symm u).symm
  have h := labelDegree_sum f
  have t := labelDegree_sum (f ∘ Sum.inr)
  rw [quantum_split]
  change diskQuantum s false + diskQuantum s true + labelDegree u = _
  rw [g,h,t]
  change _ = diskQuantum s false + diskQuantum s true + labelDegree (f ∘ Sum.inl) +
    labelDegree ((f ∘ Sum.inr) ∘ Sum.inl) + labelDegree ((f ∘ Sum.inr) ∘ Sum.inr)
  ring

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawDiskClosing
