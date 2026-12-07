import Submission.Obl.Piccirillo__openBackwardGridRows.OpeningEdges
import Submission.Obl.Piccirillo__openBackwardGridRows.LabelledEdges

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open Set LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.RectangularDiagrams Submission.Lib.BraidCircuits
open Submission.Lib.OrientedPolygonMoves

noncomputable section

variable (G : Grid)

def openingPolygon (s : ℝ) (c : G.Slot) : PLKnot where
  vertices := (openingEdges G c).map fun e => openingPoint G s e 0
  three_le := by
    have hc : c ∈ orbitStrands G.next c := mem_orbitStrands_iff.mpr (.refl _ _)
    have hne := List.ne_nil_of_mem hc
    cases he : orbitStrands G.next c with
    | nil => exact (hne he).elim
    | cons a l => simp [openingEdges,he,openingBlock,openingParts]

theorem openingPolygon_length (s : ℝ) (c : G.Slot) :
    (openingPolygon G s c).vertices.length = (openingEdges G c).length := by
  simp [openingPolygon]

theorem openingPolygon_on_edge {s : ℝ} (c : G.Slot) {t : ℝ}
    (ht : t ∈ Ico 0 ((openingPolygon G s c).vertices.length : ℝ)) :
    ∃ i : Fin (openingEdges G c).length, ∃ u ∈ Ico (0:ℝ) 1,
      t = i.val+u ∧ plCurve (openingPolygon G s c).vertices t = openingPoint G s (openingEdges G c)[i.val] u :=
  labelled_on_edge _ _ _ rfl (openingEdges_follow G s c) (openingPoint_lineMap G s) ht

theorem openingPolygon_simple {s : ℝ} (hs : s ∈ Icc 0 1) (c : G.Slot) :
    (openingPolygon G s c).IsSimple := by
  intro t r ht hr h
  obtain ⟨i,u,hu,hti,hi⟩ := openingPolygon_on_edge G c ht
  obtain ⟨j,v,hv,hrj,hj⟩ := openingPolygon_on_edge G c hr
  obtain ⟨he,huv⟩ := openingPoint_injective G hs hu hv (hi.symm.trans (h.trans hj))
  rw [hti,hrj,(openingEdges_nodup G c).getElem_inj_iff.mp he,huv]

theorem openingPolygon_disjoint {s : ℝ} (hs : s ∈ Icc 0 1) {c d : G.Slot}
    (h : ¬G.next.SameCycle c d) : Disjoint (openingPolygon G s c).image (openingPolygon G s d).image := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,ht,rfl⟩ ⟨r,hr,e⟩
  obtain ⟨i,u,hu,_,hi⟩ := openingPolygon_on_edge G c ht
  obtain ⟨j,v,hv,_,hj⟩ := openingPolygon_on_edge G d hr
  have he := (openingPoint_injective G hs hu hv (hi.symm.trans (e.symm.trans hj))).1
  have hci := (mem_openingEdges G).mp (List.getElem_mem i.isLt)
  have hdj := (mem_openingEdges G).mp (List.getElem_mem j.isLt)
  exact h (hci.trans (he ▸ hdj.symm))

theorem openingPoint_continuous (e : OpeningEdge G) :
    Continuous fun s : unitInterval => openingPoint G s.val e 0 := by
  obtain ⟨c,j|k⟩ := e
  · simp only [openingPoint,rowPoint,rowSample,mix,zero_mul,add_zero]
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    change Continuous fun s : unitInterval => if i.val = 0 then _ else if i.val = 1 then _ else _
    split
    · exact continuous_const
    split
    · unfold openingHeight
      split
      · fin_cases j <;> norm_num [bendHeight] <;> fun_prop
      · exact continuous_const
    · unfold openingTime
      split <;> dsimp [mix] <;> fun_prop
  · exact continuous_const

abbrev OrbitRep := {c : G.Slot // ∀ j ∈ orbitStrands G.next c, c ≤ j}

theorem rep_of_column (c : G.Slot) : ∃ r : OrbitRep G, G.next.SameCycle r.val c := by
  let S := (orbitStrands G.next c).toFinset
  have hc : c ∈ S := List.mem_toFinset.mpr (mem_orbitStrands_iff.mpr (.refl _ _))
  let r := S.min' ⟨c,hc⟩
  have hr : G.next.SameCycle c r :=
    mem_orbitStrands_iff.mp (List.mem_toFinset.mp (S.min'_mem _))
  refine ⟨⟨r,?_⟩,hr.symm⟩
  intro j hj
  exact S.min'_le j (List.mem_toFinset.mpr (mem_orbitStrands_iff.mpr (hr.trans (mem_orbitStrands_iff.mp hj))))

theorem rep_eq_of_sameCycle {c d : OrbitRep G} (h : G.next.SameCycle c.val d.val) : c = d := by
  apply Subtype.ext
  exact le_antisymm (c.2 _ (mem_orbitStrands_iff.mpr h)) (d.2 _ (mem_orbitStrands_iff.mpr h.symm))

def openingBlockImage (s : ℝ) (c : G.Slot) : Set R3 :=
  ⋃ k : OpeningPart, segment ℝ (openingPoint G s (c,k) 0) (openingPoint G s (c,k) 1)

theorem opening_family_image (s : ℝ) :
    (⋃ r : OrbitRep G, (openingPolygon G s r.val).image) = ⋃ c, openingBlockImage G s c := by
  have himg (c : G.Slot) := labelled_image (openingPolygon G s c) _ _ rfl (openingEdges_follow G s c)
  ext z
  simp only [himg,openingBlockImage,mem_iUnion,exists_prop]
  constructor
  · rintro ⟨_,⟨c,k⟩,_,hz⟩
    exact ⟨c,k,hz⟩
  · rintro ⟨c,k,hz⟩
    obtain ⟨r,hr⟩ := rep_of_column G c
    exact ⟨r,(c,k),(mem_openingEdges G).mpr hr,hz⟩

def groundBlockImage (c : G.Slot) : Set R3 :=
  ⋃ k : Part, segment ℝ (gridPoint G (c,k) 0) (gridPoint G (c,k) 1)

theorem spatial_family_image :
    (⋃ P ∈ G.link, P.image) = ⋃ c, groundBlockImage G c := by
  have himg (c : G.Slot) := labelled_image (spatialPolygon G c) _ _
    (gridEdges_vertices G c).symm (gridEdges_follow G c)
  ext z
  simp only [mem_iUnion, exists_prop, groundBlockImage]
  constructor
  · rintro ⟨P,⟨c,_,hP⟩,hz⟩
    have he : P = spatialPolygon G c := by cases P; cases hP; rfl
    rw [he,himg] at hz
    simp only [mem_iUnion,exists_prop] at hz
    obtain ⟨⟨d,k⟩,_,hd⟩ := hz
    exact ⟨d,k,hd⟩
  · rintro ⟨c,k,hz⟩
    obtain ⟨r,hr⟩ := rep_of_column G c
    refine ⟨spatialPolygon G r,⟨r,r.property,rfl⟩,?_⟩
    rw [himg]
    simp only [mem_iUnion,exists_prop]
    refine ⟨(c,k),List.mem_flatMap.mpr ⟨c,mem_orbitStrands_iff.mpr hr,?_⟩,hz⟩
    cases k <;> simp [block]

end

end Submission.Obl.Piccirillo__openBackwardGridRows
