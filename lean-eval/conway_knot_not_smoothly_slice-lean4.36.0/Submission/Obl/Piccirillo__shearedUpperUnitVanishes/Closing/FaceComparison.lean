-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/FaceComparison.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskValue
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open DiskReplay
open PortColors
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
noncomputable section

def faceCheck (n a b : ℕ) :=
  let faces := circles n [a,b]
  components n (pairs n a ++ pairs n b) == faces.map (fun m => (representative m,m)) &&
    faces.all fun m => (List.range n).countP m.testBit == pop m

private theorem weight_product {n : ℕ} (φ : Fin n → Bool) (d : ℕ) (fs : List ((ℕ × ℕ) × ℕ)) :
    (fs.foldr (fun f v => (DiskValue.face φ d f).mul v) DiskValue.Weight.unit).value =
      (fs.map fun f => (DiskValue.face φ d f).value).prod := by
  induction fs with
  | nil => simp [DiskValue.Weight.value_unit]
  | cons f fs ih => simp [DiskValue.Weight.value_mul,ih]

private theorem weight_component {n : ℕ} (φ : Fin n → Bool) (m d i : ℕ)
    (h : (List.range n).countP m.testBit = pop m) :
    (DiskValue.face φ d ((representative m,m),i)).value = SemanticDisk.component φ m (d.testBit i) := by
  let c := DiskValue.atPort φ (representative m)
  change (if c then (⟨if d.testBit i then -1 else 1,0,(List.range n).countP m.testBit/2-1⟩ : DiskValue.Weight)
    else ⟨1,(List.range n).countP m.testBit/2-1,0⟩).value =
    (2*scale c)^(pop m/2-1) * (if d.testBit i && c then -1 else 1)
  rw [h]
  cases c <;> cases d.testBit i <;> simp [DiskValue.Weight.value]

theorem replay_partner {n m : ℕ} (h : ∀ i : Fin n, mate m i < n) :
    DiskValue.partner (n := n) m = PortColors.partner m := by
  funext i
  simp only [DiskValue.partner]
  change (if H : mate m i < n then ⟨mate m i,H⟩ else i) = _
  rw [dite_eq_left (h i)]
  exact Fin.ext (Nat.mod_eq_of_lt (h i)).symm

/-- The weighted reader used in the Schur tape and the product of individual
dotted characters agree on every compatible port coloring. -/
theorem replay_value {n a b : ℕ} (h : faceCheck n a b = true) (d : ℕ) (φ : Fin n → Bool)
    (ha : ∀ i : Fin n, mate a i < n) (hb : ∀ i : Fin n, mate b i < n)
    (fa : ColorBundle.Fits (PortColors.partner a) φ) (fb : ColorBundle.Fits (PortColors.partner b) φ) :
    DiskValue.value φ a b d = SemanticDisk.dotCharacter n a b d φ := by
  have fit (m : ℕ) (hm : ∀ i : Fin n, mate m i < n) (f : ColorBundle.Fits (PortColors.partner m) φ) :
      DiskValue.fits m φ = true := by simpa only [DiskValue.fits,decide_eq_true_eq,replay_partner hm] using f
  simp only [faceCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  simp only [DiskValue.value,DiskValue.monomial,fit a ha fa,fit b hb fb,Bool.true_and,ite_true,
    h.1,weight_product,SemanticDisk.dotCharacter,SemanticDisk.evaluate]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_zipIdx,zero_add]
    apply weight_component
    exact h.2 _ (List.getElem_mem ..)

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
