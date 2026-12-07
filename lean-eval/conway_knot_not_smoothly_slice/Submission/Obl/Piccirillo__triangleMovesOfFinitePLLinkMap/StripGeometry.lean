import Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap.Subdivision
import Submission.Obl.Piccirillo__displacePolygonByTriangleMoves.Sweep

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__displacePolygonByTriangleMoves
open Submission.Lib.OrientedPolygonMoves Submission.Lib.PolygonMotion
open Submission.Lib.PolygonPresentations Submission.Lib.PolygonalMoves
open scoped Pointwise

noncomputable section

def Over (v x z : R3) := ∃ t : unitInterval, z = x + t.val • v

def strip (A : Set R3) (v : R3) : Set R3 := {z | ∃ x ∈ A, Over v x z}

abbrev StripInjective (A : Set R3) (v : R3) :=
  Injective (fun p : A × unitInterval => p.1.val + p.2.val • v)

theorem base_unique {A : Set R3} {v x y z : R3} (h : StripInjective A v) (hx : x ∈ A) (hy : y ∈ A)
    (ex : Over v x z) (ey : Over v y z) : x = y := by
  obtain ⟨s,hs⟩ := ex
  obtain ⟨r,hr⟩ := ey
  exact congrArg (fun p : A × unitInterval => p.1.val)
    (h (a₁ := (⟨x,hx⟩,s)) (a₂ := (⟨y,hy⟩,r)) (hs.symm.trans hr))

private theorem Over.interpolate {v x y a b : R3} (ha : Over v x a) (hb : Over v y b)
    {t : ℝ} (ht : t ∈ Icc 0 1) : Over v (lineMap x y t) (lineMap a b t) := by
  obtain ⟨s,rfl⟩ := ha
  obtain ⟨r,rfl⟩ := hb
  refine ⟨⟨lineMap s.val r.val t,(convex_Icc (0:ℝ) 1).lineMap_mem s.2 r.2 ht⟩,?_⟩
  simp only [lineMap_apply_module,smul_eq_mul]
  module

private theorem independent_fibers {A : Set R3} {v x y a b c : R3} (hi : StripInjective A v)
    (hs : side x y ⊆ A) (hxy : x ≠ y) (ha : Over v x a) (hb : Over v y b) (hc : Over v y c)
    (hbc : b ≠ c) : Independent a b c := by
  have hx : x ∈ A := hs (left_mem_segment ..)
  have hy : y ∈ A := hs (right_mem_segment ..)
  have hab : a ≠ b := fun e => hxy (base_unique hi hx hy (e ▸ ha) hb)
  have endpoint {b' z : R3} (hd : Over v y b') (hz : Over v y z) (hin : z ∈ side a b') : z = b' := by
    rw [side,segment_eq_image_lineMap] at hin
    obtain ⟨t,ht,rfl⟩ := hin
    have e := base_unique hi (hs (lineMap_mem_segment ℝ x y ht)) hy (ha.interpolate hd ht) hz
    rw [show t = 1 from lineMap_injective (k := ℝ) hxy (e.trans (lineMap_apply_one x y).symm),
      lineMap_apply_one]
  rcases independent_or_collinear (c := c) hab with hind | col
  · exact hind
  · exfalso
    rcases col.wbtw_or_wbtw_or_wbtw with mid | mid | mid
    · exact hbc (endpoint hc hb mid.mem_segment)
    · exact hbc (endpoint hb hc mid.symm.mem_segment).symm
    · obtain ⟨t,ht,e⟩ := (segment_eq_image_lineMap (𝕜 := ℝ) c b ▸ mid.mem_segment :
          a ∈ lineMap c b '' Icc (0:ℝ) 1)
      have hya := hc.interpolate hb ht
      rw [lineMap_same_apply,e] at hya
      exact hxy (base_unique hi hx hy ha hya)

private theorem first_segment (P : PLKnot) :
    side (vertex P 0) (vertex P 1) ⊆ P.image := by
  rw [side,segment_eq_image_lineMap,image_eq_range_curve]
  rintro _ ⟨t,ht,rfl⟩
  refine ⟨t,?_⟩
  rw [pl_edge P 0 t (by simpa using ht)]
  simp [lineMap_apply,edgeVelocity,add_comm]

private theorem first_distinct {P : PLKnot} (hp : P.IsSimple) : vertex P 0 ≠ vertex P 1 := by
  intro eq
  have hn : (1:ℝ) < P.vertices.length := by exact_mod_cast (show 1 < _ by have := P.three_le; omega)
  have := hp 0 1 ⟨le_rfl,by linarith⟩ ⟨zero_le_one,hn⟩ (by simpa [pl_floor] using eq)
  norm_num at this

theorem first_pair {P : PLKnot} {a b : R3} {l : List R3} (h : P.vertices = a::b::l) :
    vertex P 0 = a ∧ vertex P 1 = b := by
  simp [vertex,h,List.getD_eq_getElem?_getD,show (1:ℤ) % (↑l.length+1+1) = 1 from Int.emod_eq_of_lt (by decide) (by omega)]

private theorem in_tile {P : PLKnot} {v x z : R3} (hx : x ∈ side (vertex P 0) (vertex P 1))
    (hz : Over v x z) : z ∈ firstTile P v := by
  obtain ⟨t,rfl⟩ := hz
  exact add_mem_add hx (by simpa [lineMap_apply_module] using lineMap_mem_segment ℝ (0:R3) v t.2)

private theorem tile_subset (P : PLKnot) (v : R3) : firstTile P v ⊆ strip P.image v := by
  rintro _ ⟨x,hx,w,hw,rfl⟩
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t,ht,rfl⟩ := hw
  exact ⟨x,first_segment _ hx,⟨t,ht⟩,by simp [lineMap_apply_module]⟩

theorem lifted_subset {P U : PLKnot} {v : R3} (h : Lifted P U v) : U.image ⊆ strip P.image v := by
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨_,⟨t,h.length_eq ▸ ht,rfl⟩,h.eval t⟩

private theorem patch_of_clear {S : Set PLKnot} {P : PLKnot} {a b c : R3} {l : List R3}
    (hv : P.vertices = a::b::l) (hS : IsLink S) (hp : P.IsSimple) (hPclear : Clear S P.image)
    (hd : Clear S (disk a b c))
    (hempty : ∀ s ∈ Ioo 1 (P.vertices.length:ℝ), plCurve P.vertices s ∉ disk a b c) :
    Patch S a b c l := by
  have hn : P.vertices.length = (b::l).length + 1 := by rw [hv]; rfl
  let Q := cyclic P 1
  have hq : Q.vertices = (b::l) ++ [a] := by change P.vertices.rotate 1 = _; simp [hv,List.rotate_cons_succ]
  have qn : Q.vertices.length = P.vertices.length := List.length_rotate ..
  have inc {t : ℝ} (ht : t ∈ Icc 0 ((b::l).length:ℝ)) : t ∈ Ico 0 (Q.vertices.length:ℝ) := by
    rw [qn,hn,Nat.cast_add_one]
    exact ⟨ht.1,by linarith [ht.2]⟩
  have eq {t : ℝ} (ht : t ∈ Icc 0 ((b::l).length:ℝ)) :
      plCurve Q.vertices t = walk (b::l) a t := by
    rw [← walk_eq_plCurve Q (inc ht),hq,walk_append_left _ _ _ ht,List.headD_cons]
  have htimg : trace (b::l) a ⊆ P.image := by
    rw [image_eq_range_curve]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨t+1,(curve_cyclic P 1 t).symm.trans (eq ht)⟩
  refine ⟨fun e => by have := P.three_le; simp [hn,e] at this,hS,?_,?_,hd,hPclear.subset htimg⟩
  · exact fun s hs t ht he => cyclic_simple hp 1 s t (inc hs) (inc ht)
      ((eq hs).trans (he.trans (eq ht).symm))
  · rintro _ ⟨t,ht,rfl⟩ hmem
    rcases ht.1.eq_or_lt with e | ht0
    · exact Or.inr (by rw [← e,walk_zero]; rfl)
    rcases ht.2.lt_or_eq with ht1 | rfl
    · have hr : t+1 ∈ Ioo 1 (P.vertices.length:ℝ) := by rw [hn,Nat.cast_add_one]; exact ⟨by linarith,by linarith⟩
      exact (hempty _ hr (by rwa [← eq ht,show plCurve Q.vertices t = plCurve P.vertices (t+1) from
        curve_cyclic P 1 t] at hmem)).elim
    · exact Or.inl (walk_end ..)

/-- Expand at either endpoint of the first lifted edge, using a second
height on its fiber. The swept triangle stays in the embedded strip. -/
theorem expand_height {f : R3 ≃ₜ R3} (F : Realization f) (hf : FinitePL f)
    {P U : PLKnot} {v : R3} (hp : P.IsSimple) (hi : StripInjective P.image v) (hu : Lifted P U v)
    {S : Set PLKnot} (hS : IsLink S) (hclear : Clear S (strip P.image v))
    {a b c : R3} {l : List R3} (he : U.vertices = a::b::l)
    (hnew : (Over v (vertex P 0) c ∧ a ≠ c) ∨ (Over v (vertex P 1) c ∧ b ≠ c)) :
    F.classes S (a::b::l) = F.classes S (a::c::b::l) := by
  obtain ⟨e₀,e₁⟩ := first_pair he
  have ha : Over v (vertex P 0) a := e₀ ▸ hu.vertex_eq 0
  have hb : Over v (vertex P 1) b := e₁ ▸ hu.vertex_eq 1
  have haa := in_tile (left_mem_segment ..) ha
  have hbb := in_tile (right_mem_segment ..) hb
  have pair : Independent a b c ∧ c ∈ firstTile P v := by
    rcases hnew with ⟨hc,hne⟩ | ⟨hc,hne⟩
    · have hs : side (vertex P 1) (vertex P 0) ⊆ P.image := by
        rw [side,segment_symm]; exact first_segment P
      exact ⟨(independent_fibers hi hs (first_distinct hp).symm hb ha hc hne).swap,
        in_tile (left_mem_segment ..) hc⟩
    · exact ⟨independent_fibers hi (first_segment P) (first_distinct hp) ha hb hc hne,
        in_tile (right_mem_segment ..) hc⟩
  apply sweep_triangle F hf pair.1 S l
  apply patch_of_clear he hS (hu.simple hp hi) (hclear.subset (lifted_subset hu))
  · exact hclear.subset ((disk_le ((convex_segment ..).add (convex_segment ..)) haa hbb pair.2).trans
      (tile_subset P v))
  · exact fun _ hs => hu.clear_triangle hp hi haa hbb pair.2 hs

end
end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
