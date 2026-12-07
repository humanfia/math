import Submission.SimplexEdgeSplit

open LeanEval.ConvexGeometry
open MeasureTheory
open scoped Classical RealInnerProductSpace

namespace Submission

noncomputable def vertexSwapAffineMap {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) : E n →ᵃ[ℝ] E n :=
  AffineMap.id ℝ _ +
    (LinearMap.id.smulRight (s.points j - s.points i)).toAffineMap.comp
      ((simplexAffineBasis s).coord i - (simplexAffineBasis s).coord j)

@[simp] theorem vertexSwapAffineMap_apply {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (x : E n) :
    vertexSwapAffineMap s i j x = x +
      ((simplexAffineBasis s).coord i x - (simplexAffineBasis s).coord j x) •
        (s.points j - s.points i) := rfl

@[simp] theorem vertexSwapAffineMap_point_left {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    vertexSwapAffineMap s i j (s.points i) = s.points j := by
  rw [vertexSwapAffineMap_apply, ← simplexAffineBasis_apply s i,
    ← simplexAffineBasis_apply s j, (simplexAffineBasis s).coord_apply_eq,
    (simplexAffineBasis s).coord_apply_ne (Ne.symm hij)]
  module

@[simp] theorem vertexSwapAffineMap_point_right {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    vertexSwapAffineMap s i j (s.points j) = s.points i := by
  simp [vertexSwapAffineMap_apply, ← simplexAffineBasis_apply, hij]

@[simp] theorem vertexSwapAffineMap_point_other {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j k : Fin (n + 1))
    (hki : k ≠ i) (hkj : k ≠ j) :
    vertexSwapAffineMap s i j (s.points k) = s.points k := by
  rw [vertexSwapAffineMap_apply, ← simplexAffineBasis_apply s k,
    (simplexAffineBasis s).coord_apply_ne (Ne.symm hki),
    (simplexAffineBasis s).coord_apply_ne (Ne.symm hkj)]
  simp

@[simp] theorem vertexSwapAffineMap_midpoint {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    vertexSwapAffineMap s i j (midpoint ℝ (s.points i) (s.points j)) =
      midpoint ℝ (s.points i) (s.points j) := by
  calc
    _ = vertexSwapAffineMap s i j
        (AffineMap.lineMap (s.points i) (s.points j) (1 / 2 : ℝ)) := by
          rw [lineMap_one_half]
    _ = AffineMap.lineMap (vertexSwapAffineMap s i j (s.points i))
        (vertexSwapAffineMap s i j (s.points j)) (1 / 2 : ℝ) := by
          rw [AffineMap.apply_lineMap]
    _ = midpoint ℝ (s.points j) (s.points i) := by
          rw [vertexSwapAffineMap_point_left s i j hij,
            vertexSwapAffineMap_point_right s i j hij, lineMap_one_half]
    _ = _ := midpoint_comm (R := ℝ) (s.points j) (s.points i)

theorem vertexSwapAffineMap_involutive {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (vertexSwapAffineMap s i j).comp (vertexSwapAffineMap s i j) =
      AffineMap.id ℝ _ := by
  apply AffineMap.ext_on (simplexAffineBasis s).tot
  rintro _ ⟨k, rfl⟩
  simp only [AffineMap.comp_apply, AffineMap.id_apply]
  change vertexSwapAffineMap s i j (vertexSwapAffineMap s i j (s.points k)) =
    s.points k
  by_cases hki : k = i
  · subst k
    rw [vertexSwapAffineMap_point_left s i j hij,
      vertexSwapAffineMap_point_right s i j hij]
  · by_cases hkj : k = j
    · subst k
      rw [vertexSwapAffineMap_point_right s i j hij,
        vertexSwapAffineMap_point_left s i j hij]
    · rw [vertexSwapAffineMap_point_other s i j k hki hkj,
        vertexSwapAffineMap_point_other s i j k hki hkj]

theorem vertexSwapAffineMap_injective {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    Function.Injective (vertexSwapAffineMap s i j) := by
  intro x y hxy
  have hx := congrFun
    (congrArg DFunLike.coe (vertexSwapAffineMap_involutive s i j hij)) x
  have hy := congrFun
    (congrArg DFunLike.coe (vertexSwapAffineMap_involutive s i j hij)) y
  simp only [AffineMap.coe_comp, Function.comp_apply, AffineMap.coe_id, id_eq] at hx hy
  rw [← hx, ← hy, hxy]

theorem edgeSplitLeft_map_vertexSwap {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    (edgeSplitLeftSimplex s i j).map (vertexSwapAffineMap s i j)
        (vertexSwapAffineMap_injective s i j hij) =
      (edgeSplitRightSimplex s i j).reindex (Equiv.swap i j) := by
  apply Affine.Simplex.ext
  intro k
  rw [Affine.Simplex.map_points]
  change vertexSwapAffineMap s i j ((edgeSplitLeftSimplex s i j).points k) =
    (edgeSplitRightSimplex s i j).points ((Equiv.swap i j).symm k)
  have hswap : (Equiv.swap i j).symm k = Equiv.swap i j k := by simp
  rw [hswap]
  by_cases hki : k = i
  · subst k
    rw [edgeSplitLeftSimplex_points_of_ne s i j i hij,
      vertexSwapAffineMap_point_left s i j hij, Equiv.swap_apply_left,
      edgeSplitRightSimplex_points_of_ne s i j j (Ne.symm hij)]
  · by_cases hkj : k = j
    · subst k
      rw [edgeSplitLeftSimplex_points_split,
        vertexSwapAffineMap_midpoint s i j hij, Equiv.swap_apply_right,
        edgeSplitRightSimplex_points_split]
    · rw [edgeSplitLeftSimplex_points_of_ne s i j k hkj,
        vertexSwapAffineMap_point_other s i j k hki hkj,
        Equiv.swap_apply_of_ne_of_ne hki hkj,
        edgeSplitRightSimplex_points_of_ne s i j k hki]

theorem volume_image_affineMap_of_involutive {n : ℕ} (a : E n →ᵃ[ℝ] E n)
    (ha : a.comp a = AffineMap.id ℝ _) (S : Set (E n)) :
    volume (a '' S) = volume S := by
  have hlinear : a.linear ∘ₗ a.linear = LinearMap.id := by
    have h := congrArg AffineMap.linear ha
    simpa only [AffineMap.comp_linear, AffineMap.id_linear] using h
  have hdetmul : LinearMap.det a.linear * LinearMap.det a.linear = 1 := by
    rw [← LinearMap.det_comp, hlinear, LinearMap.det_id]
  have hdet : |LinearMap.det a.linear| = 1 := by
    rw [← abs_one]
    exact (abs_eq_iff_mul_self_eq).2 (by simpa using hdetmul)
  have himage : a '' S = (fun x => x + a 0) '' (a.linear '' S) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨a.linear y, ⟨y, hy, rfl⟩, ?_⟩
      exact (congrFun a.decomp y).symm
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      exact congrFun a.decomp y
  rw [himage, Set.image_add_right, measure_preimage_add_right,
    volume.addHaar_image_linearMap, hdet]
  simp

theorem edgeSplit_child_volume_eq {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Helpers.convexBodyVolume (edgeSplitLeftBody s i j) =
      Helpers.convexBodyVolume (edgeSplitRightBody s i j) := by
  let hinj := vertexSwapAffineMap_injective s i j hij
  have hclosed : (edgeSplitRightSimplex s i j).closedInterior =
      vertexSwapAffineMap s i j '' (edgeSplitLeftSimplex s i j).closedInterior := by
    calc
      _ = ((edgeSplitRightSimplex s i j).reindex (Equiv.swap i j)).closedInterior :=
        ((edgeSplitRightSimplex s i j).closedInterior_reindex (Equiv.swap i j)).symm
      _ = ((edgeSplitLeftSimplex s i j).map
          (vertexSwapAffineMap s i j) hinj).closedInterior := by
        rw [edgeSplitLeft_map_vertexSwap s i j hij]
      _ = _ := (edgeSplitLeftSimplex s i j).closedInterior_map hinj
  change volume.real (edgeSplitLeftSimplex s i j).closedInterior =
    volume.real (edgeSplitRightSimplex s i j).closedInterior
  unfold Measure.real
  rw [hclosed, volume_image_affineMap_of_involutive _
    (vertexSwapAffineMap_involutive s i j hij)]

theorem edgeSplit_left_child_volume {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Helpers.convexBodyVolume (edgeSplitLeftBody s i j) =
      (1 / 2 : ℝ) * Helpers.convexBodyVolume (simplexBody s) := by
  have hadd := Helpers.convexBodyVolume_additive
    (simplexBody s) (edgeSplitInterfaceBody s i j)
    (edgeSplitLeftBody s i j) (edgeSplitRightBody s i j)
    (edgeSplit_body_union s i j hij) (edgeSplit_body_inter s i j)
  have hinterface := convexBodyVolume_eq_zero_of_affineSpan_ne_top
    (edgeSplitInterfaceBody s i j)
    (edgeSplitInterface_affineSpan_ne_top s i j hij)
  have heq := edgeSplit_child_volume_eq s i j hij
  linarith

theorem edgeSplit_right_child_volume {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Helpers.convexBodyVolume (edgeSplitRightBody s i j) =
      (1 / 2 : ℝ) * Helpers.convexBodyVolume (simplexBody s) := by
  rw [← edgeSplit_child_volume_eq s i j hij]
  exact edgeSplit_left_child_volume s i j hij

theorem edgeSplitLeftBody_subset {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    (edgeSplitLeftBody s i j : Set (E n)) ⊆ (simplexBody s : Set (E n)) := by
  rw [edgeSplit_body_union s i j hij]
  exact Set.subset_union_left

theorem edgeSplitRightBody_subset {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    (edgeSplitRightBody s i j : Set (E n)) ⊆ (simplexBody s : Set (E n)) := by
  rw [edgeSplit_body_union s i j hij]
  exact Set.subset_union_right

theorem edgeSplitLeftBody_diam_le {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Metric.diam (edgeSplitLeftBody s i j : Set (E n)) ≤
      Metric.diam (simplexBody s : Set (E n)) :=
  Metric.diam_mono (edgeSplitLeftBody_subset s i j hij) (simplexBody s).isBounded

theorem edgeSplitRightBody_diam_le {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) :
    Metric.diam (edgeSplitRightBody s i j : Set (E n)) ≤
      Metric.diam (simplexBody s : Set (E n)) :=
  Metric.diam_mono (edgeSplitRightBody_subset s i j hij) (simplexBody s).isBounded

theorem edgeSplitLeft_selectedEdge_dist {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    dist ((edgeSplitLeftSimplex s i j).points i)
        ((edgeSplitLeftSimplex s i j).points j) =
      (1 / 2 : ℝ) * dist (s.points i) (s.points j) := by
  rw [edgeSplitLeftSimplex_points_of_ne s i j i hij,
    edgeSplitLeftSimplex_points_split, dist_left_midpoint]
  norm_num

theorem edgeSplitRight_selectedEdge_dist {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j) :
    dist ((edgeSplitRightSimplex s i j).points i)
        ((edgeSplitRightSimplex s i j).points j) =
      (1 / 2 : ℝ) * dist (s.points i) (s.points j) := by
  rw [edgeSplitRightSimplex_points_split,
    edgeSplitRightSimplex_points_of_ne s i j j (Ne.symm hij), dist_midpoint_right]
  norm_num

inductive SimplexRefinement {n : ℕ} : Affine.Simplex ℝ (E n) n → Type
  | leaf (s : Affine.Simplex ℝ (E n) n) : SimplexRefinement s
  | split (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
      (left : SimplexRefinement (edgeSplitLeftSimplex s i j))
      (right : SimplexRefinement (edgeSplitRightSimplex s i j)) :
      SimplexRefinement s

noncomputable def SimplexRefinement.leaves {n : ℕ} {s : Affine.Simplex ℝ (E n) n}
    (r : SimplexRefinement s) : List (Affine.Simplex ℝ (E n) n) :=
  match r with
  | .leaf s => [s]
  | .split _ _ _ _ left right => left.leaves ++ right.leaves

@[simp] theorem SimplexRefinement.leaves_leaf {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) :
    (SimplexRefinement.leaf s).leaves = [s] := rfl

@[simp] theorem SimplexRefinement.leaves_split {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (left : SimplexRefinement (edgeSplitLeftSimplex s i j))
    (right : SimplexRefinement (edgeSplitRightSimplex s i j)) :
    (SimplexRefinement.split s i j hij left right).leaves =
      left.leaves ++ right.leaves := rfl

theorem SimplexRefinement.simpleValuation_eq_sum {n : ℕ} (f : valuations n)
    (hsimple : IsSimpleValuation (f : ConvexBody (E n) → ℝ))
    {s : Affine.Simplex ℝ (E n) n} (r : SimplexRefinement s) :
    (f : ConvexBody (E n) → ℝ) (simplexBody s) =
      (r.leaves.map fun t => (f : ConvexBody (E n) → ℝ) (simplexBody t)).sum := by
  induction r with
  | leaf => simp
  | split s i j hij left right ihleft ihright =>
      rw [simpleValuation_edgeSplit f hsimple s i j hij]
      change (f : ConvexBody (E n) → ℝ) (simplexBody (edgeSplitLeftSimplex s i j)) +
        (f : ConvexBody (E n) → ℝ) (simplexBody (edgeSplitRightSimplex s i j)) = _
      rw [ihleft, ihright]
      simp

theorem SimplexRefinement.volume_eq_sum {n : ℕ}
    {s : Affine.Simplex ℝ (E n) n} (r : SimplexRefinement s) :
    Helpers.convexBodyVolume (simplexBody s) =
      (r.leaves.map fun t => Helpers.convexBodyVolume (simplexBody t)).sum := by
  induction r with
  | leaf => simp
  | split s i j hij left right ihleft ihright =>
      have hleft := edgeSplit_left_child_volume s i j hij
      have hright := edgeSplit_right_child_volume s i j hij
      change Helpers.convexBodyVolume (simplexBody (edgeSplitLeftSimplex s i j)) = _ at hleft
      change Helpers.convexBodyVolume (simplexBody (edgeSplitRightSimplex s i j)) = _ at hright
      calc
        Helpers.convexBodyVolume (simplexBody s) =
            Helpers.convexBodyVolume (simplexBody (edgeSplitLeftSimplex s i j)) +
              Helpers.convexBodyVolume (simplexBody (edgeSplitRightSimplex s i j)) := by
          rw [hleft, hright]
          ring
        _ = _ := by rw [ihleft, ihright]; simp

theorem SimplexRefinement.leaf_subset {n : ℕ}
    {s t : Affine.Simplex ℝ (E n) n} (r : SimplexRefinement s)
    (ht : t ∈ r.leaves) :
    (simplexBody t : Set (E n)) ⊆ (simplexBody s : Set (E n)) := by
  induction r with
  | leaf s =>
      simp at ht
      subst t
      exact Set.Subset.rfl
  | split s i j hij left right ihleft ihright =>
      simp only [leaves_split, List.mem_append] at ht
      rcases ht with ht | ht
      · exact (ihleft ht).trans (edgeSplitLeftBody_subset s i j hij)
      · exact (ihright ht).trans (edgeSplitRightBody_subset s i j hij)

theorem SimplexRefinement.leaf_diam_le {n : ℕ}
    {s t : Affine.Simplex ℝ (E n) n} (r : SimplexRefinement s)
    (ht : t ∈ r.leaves) :
    Metric.diam (simplexBody t : Set (E n)) ≤
      Metric.diam (simplexBody s : Set (E n)) :=
  Metric.diam_mono (r.leaf_subset ht) (simplexBody s).isBounded

noncomputable def uniformEdgeRefinement {n : ℕ} (s : Affine.Simplex ℝ (E n) n)
    (i j : Fin (n + 1)) (hij : i ≠ j) : ℕ → SimplexRefinement s
  | 0 => .leaf s
  | depth + 1 => .split s i j hij
      (uniformEdgeRefinement (edgeSplitLeftSimplex s i j) i j hij depth)
      (uniformEdgeRefinement (edgeSplitRightSimplex s i j) i j hij depth)

@[simp] theorem uniformEdgeRefinement_leaves_length {n : ℕ}
    (s : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (depth : ℕ) :
    (uniformEdgeRefinement s i j hij depth).leaves.length = 2 ^ depth := by
  induction depth generalizing s with
  | zero => simp [uniformEdgeRefinement]
  | succ depth ih =>
      simp [uniformEdgeRefinement, ih, pow_succ]
      omega

theorem mem_uniformEdgeRefinement_leaves_volume {n : ℕ}
    (s t : Affine.Simplex ℝ (E n) n) (i j : Fin (n + 1)) (hij : i ≠ j)
    (depth : ℕ) (ht : t ∈ (uniformEdgeRefinement s i j hij depth).leaves) :
    Helpers.convexBodyVolume (simplexBody t) =
      (1 / 2 : ℝ) ^ depth * Helpers.convexBodyVolume (simplexBody s) := by
  induction depth generalizing s with
  | zero =>
      simp [uniformEdgeRefinement] at ht
      subst t
      simp
  | succ depth ih =>
      simp only [uniformEdgeRefinement, SimplexRefinement.leaves_split,
        List.mem_append] at ht
      rcases ht with ht | ht
      · have hleft := edgeSplit_left_child_volume s i j hij
        change Helpers.convexBodyVolume (simplexBody (edgeSplitLeftSimplex s i j)) = _ at hleft
        rw [ih (edgeSplitLeftSimplex s i j) ht, hleft, pow_succ]
        ring
      · have hright := edgeSplit_right_child_volume s i j hij
        change Helpers.convexBodyVolume (simplexBody (edgeSplitRightSimplex s i j)) = _ at hright
        rw [ih (edgeSplitRightSimplex s i j) ht, hright, pow_succ]
        ring

end Submission
