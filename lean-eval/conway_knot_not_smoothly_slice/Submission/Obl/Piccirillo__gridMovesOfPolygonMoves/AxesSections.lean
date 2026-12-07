import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.AxesReading

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set AffineMap
open Submission.Lib.RectangularDiagrams Submission.Lib.GridMoveCalculus

noncomputable section

variable (G : Grid) (N : ℕ+)

abbrev mesh := (ruler G).mesh N
abbrev base (v : Label G) := (ruler G).cycle.start v

theorem base_next (v : Label G) : (mesh G N).next (base G v) = base G (next G v) :=
  perm_start_of_width_one _ _ (coarse_width G v)

private theorem base_ordinal (v : Label G) : (ruler G).ordinal (base G v) = (ruler G).number v := by
  simp [base,HeightRuler.ordinal,SlicedCycle.start]

private theorem base_level (v : Label G) :
    (mesh G N).level (base G v) = (ruler G).number v*N.val := by
  change (ruler G).ordinal (base G v)*N.val = _
  rw [base_ordinal]

/-- Subdivision node after j directed steps from an original vertex, with
the final step represented as the start of the following edge. -/
def along (v : Label G) (j : ℕ) : (mesh G N).Node :=
  if h : j < N.val then ⟨base G v,j,by rwa [(ruler G).mesh_width]⟩
  else (mesh G N).start (base G (next G v))

theorem along_zero (v : Label G) : along G N v 0 = (mesh G N).start (base G v) := by
  simp [along,SlicedCycle.start]

theorem along_last (v : Label G) : along G N v N.val = (mesh G N).start (base G (next G v)) := by
  simp [along]

theorem along_next (v : Label G) {j : ℕ} (hj : j<N.val) :
    (mesh G N).perm (along G N v j) = along G N v (j+1) := by
  rw [along,dite_eq_left hj]
  change (mesh G N).advance ⟨base G v,⟨j,_⟩⟩ = _
  by_cases h : j+1 < N.val
  · rw [(mesh G N).advance_inside (by simpa only [(ruler G).mesh_width] using h),along,dite_eq_left h]
  · rw [(mesh G N).advance_end (by simpa only [(ruler G).mesh_width] using h),base_next,along,dite_eq_right h]

theorem along_point (t : unitInterval) (v : Label G) {j : ℕ} (hj : j≤N.val) :
    (ruler G).meshPoint N t (along G N v j) = screen ((model G).edge t v ((j:ℝ)/N.val)) := by
  rcases hj.lt_or_eq with lt|rfl
  · rw [along,dite_eq_left lt]
    change screen (lineMap ((ruler G).sample t (base G v))
      ((ruler G).sample t ((mesh G N).next (base G v))) ((j:ℝ)/N.val)) = _
    rw [base_next,(ruler G).sample_start,(ruler G).sample_start]
    rfl
  · rw [along_last]
    change screen (lineMap ((ruler G).sample t (base G (next G v))) _ ((0:ℝ)/N.val)) = _
    rw [zero_div,lineMap_apply_zero,(ruler G).sample_start,div_self (by exact_mod_cast N.2.ne'),
      CycleMovie.edge,lineMap_apply_one]
    rfl

private theorem along_level (v : Label G) {j : ℕ} (hj : j≤N.val) :
    (mesh G N).slice (along G N v j) = match v with
      | .inl _ => (j:ℤ)
      | .inr _ => (N.val:ℤ)-j := by
  rcases hj.lt_or_eq with lt|rfl
  · rw [along,dite_eq_left lt]
    change (if (mesh G N).level (base G v) < (mesh G N).level ((mesh G N).next (base G v)) then
      ((mesh G N).level (base G v):ℤ)+j else ((mesh G N).level (base G v):ℤ)-j) = _
    rw [base_next,base_level,base_level]
    cases v <;> simp [next,ruler]
  · rw [along_last,SlicedCycle.start_slice,base_level]
    cases v <;> simp [next,ruler]

/-- A strand is labelled by its row and the color of its original mark. -/
abbrev Strand := G.Slot × Bool

def strandColumn (m : Strand G) : G.Slot := if m.2 then G.xRow.symm m.1 else G.oRow.symm m.1

def strandSource (m : Strand G) : Label G := if m.2 then .inr (strandColumn G m) else .inl m.1

theorem strandSource_injective : Function.Injective (strandSource G) := by
  rintro ⟨r,b⟩ ⟨q,s⟩
  cases b <;> cases s <;> simp [strandSource,strandColumn]

def sectionNode (j : ℕ) (m : Strand G) : (mesh G N).Node :=
  along G N (strandSource G m) (if m.2 then N.val-j else j)

theorem section_zero (m : Strand G) :
    sectionNode G N 0 m = (mesh G N).start (base G (.inl m.1)) := by
  rcases m with ⟨r,b⟩
  cases b <;> simp [sectionNode,strandSource,strandColumn,along_zero,along_last,next]

theorem section_last (m : Strand G) :
    sectionNode G N N.val m = (mesh G N).start (base G (.inr (strandColumn G m))) := by
  rcases m with ⟨r,b⟩
  cases b <;> simp [sectionNode,strandSource,strandColumn,along_zero,along_last,next]

theorem section_level {j : ℕ} (hj : j≤N.val) (m : Strand G) :
    (mesh G N).slice (sectionNode G N j m) = j := by
  rcases m with ⟨r,b⟩
  cases b
  · exact along_level G N (.inl r) hj
  · change (mesh G N).slice (along G N (.inr (G.xRow.symm r)) (N.val-j)) = _
    rw [along_level G N _ (Nat.sub_le _ _)]
    simp [Int.ofNat_sub hj]

theorem section_source {j : ℕ} (lo : 0<j) (hi : j<N.val) (m : Strand G) :
    (sectionNode G N j m).1.1 = strandSource G m := by
  unfold sectionNode
  have hj : (if m.2 then N.val-j else j) < N.val := by split <;> omega
  rw [along,dite_eq_left hj]
  rfl

theorem section_forward {j : ℕ} (hj : j<N.val) (r : G.Slot) :
    (mesh G N).perm (sectionNode G N j (r,false)) = sectionNode G N (j+1) (r,false) :=
  along_next G N _ hj

theorem section_backward {j : ℕ} (hj : j<N.val) (r : G.Slot) :
    (mesh G N).perm (sectionNode G N (j+1) (r,true)) = sectionNode G N j (r,true) := by
  change (mesh G N).perm (along G N _ (N.val-(j+1))) = along G N _ (N.val-j)
  rw [along_next G N _ (by omega)]
  congr 1
  omega

theorem cover_sections (p : (mesh G N).Node) :
    ∃ j ≤ N.val, ∃ m : Strand G, sectionNode G N j m = p := by
  rcases p with ⟨e,i⟩
  have hi : i.val < N.val := i.isLt.trans_eq ((ruler G).mesh_width _ _)
  have base_eq : base G e.1 = e := start_eq_of_width_one _ e (coarse_width G _)
  rcases e with ⟨v,h⟩
  change base G v = _ at base_eq
  cases v with
  | inl r =>
    refine ⟨i.val,hi.le,(r,false),?_⟩
    change along G N (.inl r) i.val = _
    rw [along,dite_eq_left hi]
    cases base_eq
    rfl
  | inr c =>
    refine ⟨N.val-i.val,Nat.sub_le _ _,(G.xRow c,true),?_⟩
    change along G N (.inr (G.xRow.symm (G.xRow c))) (N.val-(N.val-i.val)) = _
    rw [G.xRow.symm_apply_apply,show N.val-(N.val-i.val)=i.val by omega,along,dite_eq_left hi]
    cases base_eq
    rfl

/-- The transverse coordinates of a section of a straight two-line mark scale
the column and row by the positive fractions of height left on either side. -/
theorem section_point (t : unitInterval) {j : ℕ} (hj : j≤N.val) (m : Strand G) :
    (ruler G).meshPoint N t (sectionNode G N j m) =
      (((j:ℝ)/N.val)*(strandColumn G m).val,(1-(j:ℝ)/N.val)*m.1.val) := by
  have hn : (N.val:ℝ) ≠ 0 := by exact_mod_cast N.2.ne'
  rcases m with ⟨r,b⟩
  cases b
  · change (ruler G).meshPoint N t (along G N (.inl r) j) = _
    rw [along_point G N t _ hj]
    change screen (lineMap (corner G (.inl r)) (corner G (.inr (G.oRow.symm r))) _) = _
    rw [coordinates]
    simp [screen,mkR3,strandColumn]
  · change (ruler G).meshPoint N t (along G N (.inr (G.xRow.symm r)) (N.val-j)) = _
    rw [along_point G N t _ (Nat.sub_le _ _)]
    change screen (lineMap (corner G (.inr (G.xRow.symm r))) (corner G (.inl (G.xRow (G.xRow.symm r)))) _) = _
    rw [coordinates_rev,G.xRow.apply_symm_apply]
    simp [screen,mkR3,strandColumn,Nat.cast_sub hj]
    constructor <;> left <;> field_simp [hn] <;> ring

end

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
