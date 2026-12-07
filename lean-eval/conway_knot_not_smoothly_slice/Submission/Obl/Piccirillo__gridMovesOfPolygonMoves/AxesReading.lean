import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SweepGrids

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set AffineMap
open Submission.Lib.RectangularDiagrams Submission.Lib.GridMoveCalculus

theorem start_eq_of_width_one {V : Type*} (D : SlicedCycle V)
    (p : D.Node) (h : D.width p.1 = 1) : D.start p.1 = p := by
  rcases p with ⟨v,i⟩
  apply congrArg (Sigma.mk v)
  apply Fin.ext
  change 0 = i.val
  have hi := i.isLt
  change D.width v = 1 at h
  omega

theorem perm_start_of_width_one {V : Type*} (D : SlicedCycle V)
    (v : V) (h : D.width v = 1) : D.perm (D.start v) = D.start (D.next v) :=
  D.advance_end (by change ¬ 0+1 < D.width v; simp [h])

variable (G : Grid)

theorem coarse_width (v : Label G) : (ruler G).cycle.width v = 1 := by
  cases v <;> rfl

private noncomputable abbrev unitMesh := (ruler G).mesh 1

private noncomputable def pin (v : Label G) : (unitMesh G).Node :=
  (unitMesh G).start ((ruler G).cycle.start v)

private theorem pin_eq (p : (unitMesh G).Node) : pin G p.1.1 = p := by
  unfold pin
  rw [start_eq_of_width_one _ p.1 (coarse_width G _)]
  exact start_eq_of_width_one _ p ((ruler G).mesh_width 1 _)

private theorem perm_pin (v : Label G) : (unitMesh G).perm (pin G v) = pin G (next G v) := by
  unfold pin
  rw [perm_start_of_width_one _ _ ((ruler G).mesh_width 1 _)]
  exact congrArg (unitMesh G).start
    (perm_start_of_width_one (ruler G).cycle v (coarse_width G v))

private theorem pin_slice (v : Label G) : (unitMesh G).slice (pin G v) = (ruler G).number v := by
  rw [pin,SlicedCycle.start_slice]
  change (((ruler G).ordinal ((ruler G).cycle.start v) * 1 : ℕ) : ℤ) = _
  simp [HeightRuler.ordinal,SlicedCycle.start]

private noncomputable def column (c : G.Slot) : (unitMesh G).Columns :=
  ⟨pin G (.inr c),by rw [pin_slice]; rfl⟩

private noncomputable def row (r : G.Slot) : (unitMesh G).Rows :=
  ⟨pin G (.inl r),by rw [pin_slice]; rfl⟩

private theorem column_bijective : Function.Bijective (column G) := by
  refine ⟨fun _ _ e => Sum.inr.inj (congrArg (fun p : (unitMesh G).Columns => p.val.1.1) e),?_⟩
  intro p
  have rep := pin_eq G p.val
  cases e : p.val.1.1 with
  | inl r =>
    rw [e] at rep
    have parity := p.property
    rw [← rep,pin_slice] at parity
    norm_num [ruler] at parity
  | inr c =>
    rw [e] at rep
    exact ⟨c,Subtype.ext rep⟩

private theorem row_bijective : Function.Bijective (row G) := by
  refine ⟨fun _ _ e => Sum.inl.inj (congrArg (fun p : (unitMesh G).Rows => p.val.1.1) e),?_⟩
  intro p
  have rep := pin_eq G p.val
  cases e : p.val.1.1 with
  | inr c =>
    rw [e] at rep
    have parity := p.property
    rw [← rep,pin_slice] at parity
    norm_num [ruler] at parity
  | inl r =>
    rw [e] at rep
    exact ⟨r,Subtype.ext rep⟩

private theorem column_incidence (c : G.Slot) (b : Bool) :
    (unitMesh G).incidence.markRow b (column G c) =
      row G (if b then G.xRow c else G.oRow c) := by
  apply Subtype.ext
  cases b
  · change (unitMesh G).perm.symm (pin G (.inr c)) = pin G (.inl (G.oRow c))
    apply (unitMesh G).perm.symm_apply_eq.mpr
    rw [perm_pin]
    change pin G (.inr c) = pin G (.inr (G.oRow.symm (G.oRow c)))
    rw [G.oRow.symm_apply_apply]
  · exact perm_pin G (.inr c)

private theorem pin_point (t : unitInterval) (v : Label G) :
    (ruler G).meshPoint 1 t (pin G v) = screen (corner G v) := by
  change screen ((ruler G).subedge t ((ruler G).cycle.start v) ((0:ℝ)/1)) = _
  rw [HeightRuler.subedge,zero_div,lineMap_apply_zero,(ruler G).sample_start]
  rfl

private theorem column_score (t : unitInterval) (c : G.Slot) :
    ((ruler G).sampling 1).col.score true t (column G c) = sliceScore 1 c.val := by
  change sliceScore ((unitMesh G).slice (pin G (.inr c))) (((ruler G).meshPoint 1 t (pin G (.inr c))).1) = _
  rw [pin_slice,pin_point]
  simp [ruler,screen,corner,mkR3]

private theorem row_score (t : unitInterval) (r : G.Slot) :
    ((ruler G).sampling 1).row.score false t (row G r) = sliceScore 0 r.val := by
  change sliceScore ((unitMesh G).slice (pin G (.inl r))) (((ruler G).meshPoint 1 t (pin G (.inl r))).2) = _
  rw [pin_slice,pin_point]
  rfl

private theorem rank_value {n m : ℕ} (e : Fin n ≃ Fin m) (h : StrictMono e) (i : Fin n) :
    (e i).val = i.val := by
  have size : n = m := by simpa using Fintype.card_congr e
  subst m
  let f : Fin n ≃o Fin n := h.orderIsoOfSurjective e e.surjective
  exact congrArg (fun g : Fin n ≃o Fin n => (g i).val) (Subsingleton.elim f (OrderIso.refl _))

/-- A unit subdivision of the two-line presentation recovers the original
grid, including both mark permutations and the chosen row and column origins. -/
theorem unit_mesh_eq (t : unitInterval) : (ruler G).grid 1 t true = G := by
  obtain ⟨n,c,r,hc,hr,shape⟩ := (ruler G).grid_ranks 1 t true
  let C := (Equiv.ofBijective _ (column_bijective G)).trans c
  let R := (Equiv.ofBijective _ (row_bijective G)).trans r
  have cols : StrictMono C := by
    intro i j lt
    apply hc
    change ((ruler G).sampling 1).col.score true t (column G i) <
      ((ruler G).sampling 1).col.score true t (column G j)
    rw [column_score,column_score,sliceScore_lt_iff]
    simpa using (show (i.val:ℝ) < j.val by exact_mod_cast lt)
  have rows : StrictMono R := by
    intro i j lt
    apply hr
    change ((ruler G).sampling 1).row.score false t (row G i) <
      ((ruler G).sampling 1).row.score false t (row G j)
    rw [row_score,row_score,sliceScore_lt_iff]
    simpa using (show (i.val:ℝ) < j.val by exact_mod_cast lt)
  rw [shape]
  apply eq_of_marks
  · change n = G.size
    simpa using (Fintype.card_congr C).symm
  intro b
  rw [Incidence.marks_grid]
  have at_col (i : G.Slot) :
      ((c (column G i)).val, (r ((unitMesh G).incidence.markRow b (column G i))).val) =
        (i.val, (if b then G.xRow i else G.oRow i).val) := by
    rw [column_incidence]
    exact Prod.ext (rank_value C cols _) (rank_value R rows _)
  ext p
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := (column_bijective G).surjective j
    exact ⟨i,(at_col i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨column G i,at_col i⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.GridAxes
