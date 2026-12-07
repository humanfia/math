import Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid.EdgePaths
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.RealFrames

namespace Submission.Obl.Piccirillo__openBackwardGridRows

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__orientedPolygonsOfValidBraid (Follows)
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (clock_edge coord image_eq_realLocus realSeg realLocus)

noncomputable section

variable {E : Type*} (P : PLKnot) (es : List E) (p : E → ℝ → R3)
  (hP : P.vertices = es.map (fun e => p e 0)) {x : R3}
  (hfollows : Follows (fun e => p e 0) (fun e => p e 1) x es x)

include hP hfollows

private theorem labelled_coords [NeZero es.length] (i : Fin es.length) :
    coord P i = p es[i.val] 0 ∧ coord P (i+1) = p es[i.val] 1 := by
  have hlen : P.vertices.length = es.length := by rw [hP, List.length_map]
  have hlarge : 1 < es.length := by have := P.three_le; omega
  have hrot : P.vertices.rotate 1 = es.map (fun e => p e 1) := by
    have he := hfollows
    change _ :: es.map _ = es.map _ ++ [_] at he
    rw [hP]
    generalize es = ls at he ⊢
    cases ls with
    | nil => rfl
    | cons e ls =>
      have ⟨hstart,hend⟩ := List.cons.inj he
      rw [hstart] at hend
      simpa using hend.symm
  have hie : i.val < es.length := i.isLt
  have hs : coord P (i : Fin es.length) = p es[i.val] 0 := by
    simp [coord, hP, List.getD_eq_getElem?_getD]
  have hf : coord P ((i : Fin es.length)+1) = p es[i.val] 1 := by
    have h := congrArg (fun l : List R3 => l[i.val]?) hrot
    have hi : i.val < P.vertices.length := hlen.symm ▸ hie
    have hn : 0 < P.vertices.length := by omega
    have hmod := Nat.mod_lt (i.val + 1) hn
    simp only [List.getElem?_rotate hi, List.getElem?_map, List.getElem?_eq_getElem hie,
      Option.map_some, List.getElem?_eq_getElem hmod, Option.some.injEq] at h
    change P.vertices.getD ((i.val + 1 % es.length) % es.length) 0 = _
    rw [Nat.mod_eq_of_lt hlarge, congrArg ((i.val + 1) % ·) hlen.symm, List.getD_eq_getElem _ _ hmod]
    exact h
  exact ⟨hs,hf⟩

variable (linear : ∀ e u, AffineMap.lineMap (p e 0) (p e 1) u = p e u)

include linear

theorem labelled_curve_edge (i : Fin es.length) {u : ℝ} (hu : u ∈ Icc 0 1) :
    plCurve P.vertices (i.val + u) = p es[i.val] u := by
  have hlen : P.vertices.length = es.length := by rw [hP, List.length_map]
  let : NeZero es.length := ⟨by have := P.three_le; omega⟩
  obtain ⟨hs,hf⟩ := labelled_coords P es p hP hfollows i
  rw [←linear, ←hs, ←hf]
  exact clock_edge hlen i hu

theorem labelled_on_edge {t : ℝ} (ht : t ∈ Ico 0 (P.vertices.length : ℝ)) :
    ∃ i : Fin es.length, ∃ u ∈ Ico (0:ℝ) 1, t = i.val + u ∧ plCurve P.vertices t = p es[i.val] u := by
  have hlen : es.length = P.vertices.length := by rw [hP, List.length_map]
  let i : Fin es.length := ⟨⌊t⌋₊, hlen ▸ (Nat.floor_lt ht.1).mpr ht.2⟩
  have hfrac : t-i.val ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht.1), by dsimp [i]; linarith [Nat.lt_floor_add_one t]⟩
  refine ⟨i, _, hfrac, by simp, ?_⟩
  simpa using labelled_curve_edge P es p hP hfollows linear i (Ico_subset_Icc_self hfrac)

omit linear in
theorem labelled_image : P.image = ⋃ e ∈ es, segment ℝ (p e 0) (p e 1) := by
  have hlen : P.vertices.length = es.length := by rw [hP, List.length_map]
  let : NeZero es.length := ⟨by have := P.three_le; omega⟩
  rw [image_eq_realLocus hlen]
  ext z
  simp only [realLocus, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨h₀,h₁⟩ := labelled_coords P es p hP hfollows i
    exact ⟨_,List.getElem_mem i.isLt, by simpa only [realSeg,h₀,h₁] using hi⟩
  · rintro ⟨e,he,hz⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp he
    let i : Fin es.length := ⟨k,hk⟩
    obtain ⟨h₀,h₁⟩ := labelled_coords P es p hP hfollows i
    exact ⟨i, by simpa only [realSeg,h₀,h₁] using hz⟩

end

end Submission.Obl.Piccirillo__openBackwardGridRows
