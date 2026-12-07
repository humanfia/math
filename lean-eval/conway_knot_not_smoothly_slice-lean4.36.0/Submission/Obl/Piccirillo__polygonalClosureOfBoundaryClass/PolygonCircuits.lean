import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.CircuitIndex
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonPieces
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ClockedStrands

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open LeanEval.KnotTheory BraidClosure Set Function
open Lib Lib.BraidCircuits Lib.BraidBands Lib.ClosedBraidTrace Lib.DiskMeridians Lib.RibbonPresentation
open Piccirillo__orientedPolygonsOfValidBraid
open scoped unitInterval

noncomputable section

private theorem circuit_on_pages {d : Diagram} (hd : d.Valid) (hw : d.word ≠ [])
    {K : Conf d.strands} {p : Path K K} {c : ℝ} (hp : HasPolygonPages d.word c p)
    {F : R3 → R3} (hF : BoxAlignment d.word.length c F) (i : Fin d.strands) (j : ℤ) :
    OnPolygonPage p (fun u => F (plCurve (componentPolygon d i).vertices (j+u))) := by
  obtain ⟨e,he,eval⟩ := spatialPath_edge (componentPolygon d i) d.word.length (circuitEdges d hd i)
    (front (i.val+1) 0) (circuitEdges_follow d hd i) (circuitEdges_vertices d hd hw i) j
  have h : (fun u : I => F (plCurve (componentPolygon d i).vertices (j+u))) =
      fun u : I => F (e.point d.word.length u) := funext fun u => congrArg F (eval u u.2)
  rw [h]
  obtain ⟨b,hb⟩ := circuit_slot hd i he
  have hv := circuitEdges_valid d hd i e he
  cases e with
  | slab k g q l =>
    change q = b.val+1 at hb
    subst q
    obtain ⟨hk,hl⟩ := hv
    obtain ⟨hidx,rfl⟩ := List.getElem?_eq_some_iff.mp hk
    exact onPage_slab hp hF ⟨k,hidx⟩ b l hl
  | bottom q =>
    change q = b.val+1 at hb
    subst q
    exact onPage_returns hw hp hF b _ (by simp)
  | back q =>
    change q = b.val+1 at hb
    subst q
    exact onPage_returns hw hp hF b _ (by simp)
  | top q =>
    change q = b.val+1 at hb
    subst q
    exact onPage_returns hw hp hF b _ (by simp)

/-- At the starting angle all slots lie on the standard row of the front face. -/
private theorem polygon_start_page {d : Diagram} (hw : d.word ≠ [])
    {K : Conf d.strands} {p : Path K K} {c : ℝ} (hp : HasPolygonPages d.word c p)
    {F : R3 → R3} (hF : BoxAlignment d.word.length c F) :
    ClosedBraidTrace.page p 0 = range (fun i : Fin d.strands => F (front (i.val+1) 0)) := by
  let j : Fin d.word.length := ⟨0,List.length_pos_iff.mpr hw⟩
  have hj : ((j.val:ℝ)+(0:I))/d.word.length = 0 := by simp [j]
  have h := hp.1 j 0 0 (by rw [hj]; exact cornerClock_zero.symm)
  rw [hj] at h
  change ClosedBraidTrace.point 0 '' ((p 0).val : Set ℂ) = _
  rw [h,← range_comp]
  apply congrArg range
  funext i
  have start : slab d.word[j] 0 (i.val+1) = standardPoint i := by
    simp only [slab]
    split_ifs <;> norm_num [standardPoint] <;> norm_cast
  change point 0 (sideFiber c 0 (slab d.word[j] 0 (i.val+1))) = _
  rw [start]
  have hh := hF.rear (i.val+1:ℕ) 0 0 (.inr (.inl rfl))
  change tubePoint (phase 0) (diamondFiber c 0 (standardPoint i).re (standardPoint i).im) =
    F (mkR3 (i.val+1:ℕ) 0 (-(0:ℕ):ℝ))
  simp only [Nat.cast_zero,neg_zero,Nat.cast_add,Nat.cast_one] at hh ⊢
  rw [hh]
  simpa [standardPoint,cornerClock_zero] using (diamond_front c 0 ((i.val:ℝ)+1) 0).symm

/-- For a nonempty word the oriented vertex circuits are exactly the primitive
strands of the sampled disk pages. One box isotopy serves every component. -/
theorem nonempty_oriented_circuits {n : ℕ} (w : List ℤ) (hn : 0 < n)
    (hw : WordValid n w) (hne : w ≠ []) {c : ℝ} (hc : 0 < c) {K : Conf n} {p : Path K K}
    (hd : InDisk p) (hp : HasPolygonPages w c p) :
    RibbonBoundary.LinkIsotopic (ClosedBraidTrace.component p) (OrientedBraidClosure.component ⟨n,w⟩) := by
  let d : Diagram := ⟨n,w⟩
  have hv : d.Valid := ⟨hn,hw⟩
  have hm : (0:ℝ) < w.length := Nat.cast_pos.mpr (List.length_pos_iff.mpr hne)
  obtain ⟨H,h₁,h₂⟩ := box_isotopy hm hc
  let F : R3 ≃ₜ R3 := {
    toFun := H.H 1, invFun := H.Hinv 1
    left_inv := H.inv_left 1, right_inv := H.inv_right 1
    continuous_toFun := H.continuous.uncurry_left 1
    continuous_invFun := H.continuous_inv.uncurry_left 1 }
  have hF : BoxAlignment w.length c F := ⟨h₁,h₂⟩
  have row := polygon_start_page (d := d) hne hp hF
  have start (i : Fin n) : OrientedBraidClosure.component d i 0 = front (i.val+1) 0 := by
    simpa only [OrientedBraidClosure.component,componentPolygon,zero_mul] using componentPolygon_start hv hne i
  apply link_of_starting_page (OrientedBraidClosure.component d) H
  · intro i
    have hmem : F (plCurve (componentPolygon d i).vertices 0) ∈ ClosedBraidTrace.page p 0 := by
      rw [componentPolygon_start hv hne,row]
      exact mem_range_self i
    obtain ⟨s,hs,hs'⟩ := polygon_strand hd F (componentPolygon d i) (componentPolygon_simple d hv i)
      hmem (circuit_on_pages hv hne hp hF i)
    refine ⟨s,?_,hs'⟩
    change s.track 0 = F (OrientedBraidClosure.component d i 0)
    simpa only [OrientedBraidClosure.component,componentPolygon,zero_mul] using hs
  · intro x hx
    obtain ⟨i,rfl⟩ := row ▸ hx
    exact ⟨i,congrArg F (start i)⟩

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
