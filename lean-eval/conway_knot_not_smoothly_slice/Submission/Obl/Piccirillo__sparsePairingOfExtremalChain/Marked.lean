import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Enhanced
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.SmoothingRows
import Submission.Lib.RibbonBoundary.Closure

namespace Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

open Submission.Lib BraidLee SparseLeePairing RibbonPresentation
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing (dot flipLabel quantumDegree_dot
  coefficient_dot totalRows totalRows_dot rowEigen)

variable {b : KnotBraid}

abbrev diagram (b : KnotBraid) : Diagram := ⟨b.strands, b.word⟩

theorem word_pos (b : KnotBraid) : 0 < b.word.length := List.length_pos_iff.mpr b.nonempty

def mark (b : KnotBraid) : Node b := (⟨0,word_pos b⟩, ⟨0,RibbonBoundary.strands_pos b⟩)

noncomputable abbrev toggled (a : Enhancement b) : Enhancement b :=
  dot (d := diagram b) (mark b) a

noncomputable def toggleEntries (v : Entries b) : Entries b := v.map fun x => (toggled x.1, x.2)

private theorem labels_toggle (a : Enhancement b) :
    labels (toggled a) =
      (labels a).modify ((shape a.1).component.getD 0 0) (!·) := by
  have ha : address (mark b) = 0 := by simp [address, mark]
  have hc := component_node a.1 (mark b)
  rw [ha] at hc
  rw [hc]
  apply List.ext_getElem
  · simp [labels]
    rfl
  · intro i hi hj
    have hi' : i < (reps a.1).length := by simpa [labels] using hj
    let c := circleOf a.1 (mark b)
    let index := circleIndex a.1
    have he : index.symm ⟨i,hi'⟩ = c ↔ (index c).val = i := by
      rw [Equiv.symm_apply_eq]
      exact ⟨fun h => (congrArg Fin.val h).symm, fun h => Fin.ext h.symm⟩
    rw [List.getElem_modify]
    simp only [labels, List.getElem_ofFn]
    change flipLabel c a.2 (index.symm ⟨i,hi'⟩) =
      if (index c).val = i then !a.2 (index.symm ⟨i,hi'⟩) else a.2 (index.symm ⟨i,hi'⟩)
    simp only [flipLabel, he]

theorem markedX_encode (v : Entries b) :
    LeeExtremal.markedX b (encode v) = encode (toggleEntries v) := by
  have ht := layouts_covers b (encode v)
  unfold LeeExtremal.markedX
  simp only [encode, toggleEntries, List.map_map]
  apply List.map_congr_left
  intro x hx
  have hm : (key x.1, x.2) ∈ encode v := List.mem_map.mpr ⟨x,hx,rfl⟩
  dsimp only [Function.comp_apply]
  erw [ht _ hm _ List.mem_cons_self]
  change (((key x.1).1, (labels x.1).modify ((layout b (Nat.ofBits x.1.1)).component.getD 0 0) _),
    x.2) = ((_, labels (toggled x.1)), x.2)
  rw [layout_eq_shape, labels_toggle]
  rfl

theorem closed_toggle {v : Entries b} {d : Bool} (h : Closed v d) :
    Closed (toggleEntries v) d := by
  intro z
  have he (a : Enhancement b) : edge d z (toggled a) = edge d (toggled z) a := by
    cases d
    · exact coefficient_dot (d := diagram b) (mark b) a z
    · exact (coefficient_dot (d := diagram b) (mark b) z a).symm
  simpa only [evaluate, toggleEntries, List.map_map, Function.comp_def, he] using h (toggled z)

theorem supported_toggle {v : Entries b} {d : Bool} (hs : Supported v d d)
    (bound : ∀ x ∈ v, 3 ≤ if d then -quantumDegree x.1 else quantumDegree x.1) :
    Supported (toggleEntries v) d d := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  refine ⟨(hs y hy).1, ?_⟩
  have hq : quantumDegree (toggled y.1) = quantumDegree y.1 - 2 ∨
      quantumDegree (toggled y.1) = quantumDegree y.1 + 2 :=
    quantumDegree_dot (d := diagram b) (mark b) y.1
  have hb := bound y hy
  change supportTest d d (quantumDegree (toggled y.1))
  cases d <;> simp [supportTest] at hb ⊢ <;> omega

noncomputable def orientationRow (b : KnotBraid) (o : Bool) (a : Enhancement b) : ℚ :=
  totalRows (diagram b) (word_pos b) o a

theorem evaluate_marked (v : Entries b) (o : Bool) :
    evaluate (toggleEntries v) (orientationRow b o) =
      (if o then -1 else 1) * evaluate v (orientationRow b o) := by
  have h (a : Enhancement b) : orientationRow b o (toggled a) =
      (if o then -1 else 1) * orientationRow b o a := by
    cases o <;> exact totalRows_dot (d := diagram b) (word_pos b) _ a (mark b)
  rw [evaluate, evaluate, ← List.sum_map_mul_left]
  simp only [toggleEntries, List.map_map, Function.comp_def, h, mul_left_comm]

end Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
