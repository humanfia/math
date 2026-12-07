import Submission.Lib.KirbyPants.Chains
import Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open Set Function LeanEval.KnotTheory Submission.Lib.KirbyPants Submission.Lib.PolygonMotion
open scoped unitInterval

noncomputable section

variable (Q : PLKnot)

theorem length_pos : 0 < Q.vertices.length := by have := Q.three_le; omega

def nextVertex (i : Fin Q.vertices.length) : Fin Q.vertices.length :=
  ⟨(i.val + 1) % Q.vertices.length, Nat.mod_lt _ (length_pos Q)⟩

def polygonEdge (i : Fin Q.vertices.length) : R3 × R3 :=
  (Q.vertices[i.val], Q.vertices[(nextVertex Q i).val])

private theorem vertex_get (k : ℕ) :
    vertex Q k = Q.vertices[k % Q.vertices.length]'(Nat.mod_lt _ (length_pos Q)) := by
  simp only [vertex, ← Int.natCast_mod, Int.toNat_natCast, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (length_pos Q)), Option.getD_some]

theorem pl_on_side (i : Fin Q.vertices.length) (s : I) :
    plCurve Q.vertices (i.val + s) = Path.segment (polygonEdge Q i).1 (polygonEdge Q i).2 s := by
  have h : (i.val : ℝ) + s ∈ Icc ((i.val : ℤ) : ℝ) (((i.val : ℤ) : ℝ) + 1) := by
    push_cast
    exact ⟨le_add_of_nonneg_right s.2.1, add_le_add_right s.2.2 _⟩
  rw [Path.segment_apply, AffineMap.lineMap_apply_module', pl_edge Q _ _ h]
  simp only [edgeVelocity, ← Nat.cast_succ (R := ℤ), vertex_get, Int.cast_natCast,
    add_sub_cancel_left, Nat.mod_eq_of_lt i.isLt, polygonEdge, nextVertex]
  module

private theorem vertex_time (i : Fin Q.vertices.length) :
    plCurve Q.vertices (i.val : ℝ) = Q.vertices[i.val] := by
  simpa [polygonEdge] using (pl_on_side Q i 0).trans (Path.segment _ _).source

theorem polygon_edges :
    Q.vertices.zip (Q.vertices.rotate 1) = List.ofFn (polygonEdge Q) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hh : i < Q.vertices.length := by simpa using hi
    simp [List.getElem_zip, List.getElem_rotate, polygonEdge, nextVertex]

theorem polygon_chain_sum :
    polygonChain Q.vertices =
      ∑ i : Fin Q.vertices.length, signedEdge (polygonEdge Q i).1 (polygonEdge Q i).2 := by
  simp [polygonChain, polygon_edges, Function.comp_def, List.sum_ofFn]

private theorem vertex_injective (hQ : Q.IsSimple) :
    Injective (fun i : Fin Q.vertices.length => Q.vertices[i.val]) := by
  intro i j he
  have hm (k : Fin Q.vertices.length) : (k.val : ℝ) ∈ Ico 0 (Q.vertices.length : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast k.isLt⟩
  have h := hQ _ _ (hm i) (hm j) (by simpa only [vertex_time] using he)
  exact Fin.ext (by exact_mod_cast h)

private theorem next_next_ne (i : Fin Q.vertices.length) :
    nextVertex Q (nextVertex Q i) ≠ i := by
  intro he
  have h := congrArg Fin.val he
  change (((i.val + 1) % Q.vertices.length + 1) % Q.vertices.length) = i.val at h
  rw [Nat.mod_add_mod] at h
  have hi := i.isLt
  have hn := Q.three_le
  by_cases hlt : i.val + 1 + 1 < Q.vertices.length
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- In the oriented polygon each side has coefficient one. In particular its
reverse cannot cancel it, even at the closing vertex. -/
theorem polygon_coefficient (hQ : Q.IsSimple) (i : Fin Q.vertices.length) :
    polygonChain Q.vertices (polygonEdge Q i) = 1 := by
  classical
  have inj := vertex_injective Q hQ
  have hn (j : Fin Q.vertices.length) :
      ((polygonEdge Q j).2, (polygonEdge Q j).1) ≠ polygonEdge Q i := by
    intro h
    have h₁ : nextVertex Q j = i := inj (congrArg Prod.fst h)
    have h₂ : j = nextVertex Q i := inj (congrArg Prod.snd h)
    exact next_next_ne Q i (h₂ ▸ h₁)
  rw [polygon_chain_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp [signedEdge, hn]
  · intro j _ hji
    have hne : polygonEdge Q j ≠ polygonEdge Q i := fun h => hji (inj (congrArg Prod.fst h))
    simp [signedEdge, hn, hne]
  · simp

theorem polygon_side_avoids (B : Set R3) (hQ : Q.IsSimple)
    (hb : BoundsInComplement Q.vertices B) (i : Fin Q.vertices.length) :
    segment ℝ (polygonEdge Q i).1 (polygonEdge Q i).2 ⊆ Bᶜ := by
  classical
  obtain ⟨ts, he, hd⟩ := hb
  by_contra hn
  have n (t : Fin 3 → R3) (ht : t ∈ ts) (j k : Fin 3) : (t j, t k) ≠ polygonEdge Q i := by
    intro e
    apply hn
    rw [← e]
    exact ((convex_convexHull ℝ _).segment_subset
      (subset_convexHull ℝ (range t) (mem_range_self j))
      (subset_convexHull ℝ (range t) (mem_range_self k))).trans (disjoint_left.mp (hd t ht))
  have hz : (ts.map faceBoundary).sum (polygonEdge Q i) = 0 := by
    change Finsupp.applyAddHom (M := ℤ) _ _ = 0
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    change faceBoundary t (polygonEdge Q i) = 0
    simp [faceBoundary, signedEdge, n t ht]
  rw [he, polygon_coefficient Q hQ] at hz
  norm_num at hz

theorem polygon_avoids (B : Set R3) (hQ : Q.IsSimple) (hb : BoundsInComplement Q.vertices B) :
    Q.image ⊆ Bᶜ := by
  rintro _ ⟨t, ht, rfl⟩
  let i : Fin Q.vertices.length := ⟨⌊t⌋₊, (Nat.floor_lt ht.1).mpr ht.2⟩
  let s : I := ⟨t - i.val, sub_nonneg.mpr (Nat.floor_le ht.1),
    by dsimp [i]; linarith [Nat.lt_floor_add_one t]⟩
  have he : (i.val : ℝ) + s = t := by dsimp [s]; ring
  rw [← he, pl_on_side]
  exact polygon_side_avoids Q B hQ hb i (Path.range_segment (polygonEdge Q i).1 (polygonEdge Q i).2 ▸ mem_range_self s)

end
end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
