import Submission.KlainPolytopeFacetCoverage

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

structure InnerHyperplane (n : ℕ) where
  normal : E n
  level : ℝ

noncomputable def InnerHyperplane.affineSubspace {n : ℕ}
    (hyperplane : InnerHyperplane n) : AffineSubspace ℝ (E n) :=
  AffineSubspace.mk'
    ((hyperplane.level / ⟪hyperplane.normal, hyperplane.normal⟫) • hyperplane.normal)
    (LinearMap.ker (innerSL ℝ hyperplane.normal).toLinearMap)

theorem InnerHyperplane.mem_affineSubspace_iff {n : ℕ}
    (hyperplane : InnerHyperplane n) (hnormal : hyperplane.normal ≠ 0)
    (point : E n) :
    point ∈ hyperplane.affineSubspace ↔
      ⟪hyperplane.normal, point⟫ = hyperplane.level := by
  rw [InnerHyperplane.affineSubspace, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change ⟪hyperplane.normal,
    point - (hyperplane.level / ⟪hyperplane.normal, hyperplane.normal⟫) •
      hyperplane.normal⟫ = 0 ↔ _
  rw [inner_sub_right, inner_smul_right]
  have hinner : ⟪hyperplane.normal, hyperplane.normal⟫ ≠ 0 :=
    inner_self_ne_zero.mpr hnormal
  constructor <;> intro h
  · field_simp [hinner] at h ⊢
    linarith
  · rw [h]
    field_simp [hinner]
    ring

theorem InnerHyperplane.affineSubspace_ne_top {n : ℕ}
    (hyperplane : InnerHyperplane n) (hnormal : hyperplane.normal ≠ 0) :
    hyperplane.affineSubspace ≠ ⊤ := by
  let point :=
    (hyperplane.level / ⟪hyperplane.normal, hyperplane.normal⟫) • hyperplane.normal
  have hpoint_mem : point ∈ hyperplane.affineSubspace := by
    rw [hyperplane.mem_affineSubspace_iff hnormal]
    dsimp only [point]
    rw [inner_smul_right]
    have hinner : ⟪hyperplane.normal, hyperplane.normal⟫ ≠ 0 :=
      inner_self_ne_zero.mpr hnormal
    field_simp [hinner]
  have houtside : point + hyperplane.normal ∉ hyperplane.affineSubspace := by
    rw [hyperplane.mem_affineSubspace_iff hnormal, inner_add_right]
    have hpoint := (hyperplane.mem_affineSubspace_iff hnormal point).mp hpoint_mem
    intro heq
    apply (inner_self_ne_zero (𝕜 := ℝ)).mpr hnormal
    linarith
  intro htop
  apply houtside
  rw [htop]
  exact AffineSubspace.mem_top ℝ _ _

def InnerHyperplane.Separates {n : ℕ} (hyperplane : InnerHyperplane n)
    (root : ConvexBody (E n)) : Prop :=
  (∃ lowerPoint ∈ root, ⟪hyperplane.normal, lowerPoint⟫ < hyperplane.level) ∧
    ∃ upperPoint ∈ root, hyperplane.level < ⟪hyperplane.normal, upperPoint⟫

noncomputable def InnerHyperplane.cutData {n : ℕ}
    (hyperplane : InnerHyperplane n) (root : ConvexBody (E n))
    (hseparates : hyperplane.Separates root) :
    InnerSlabCutData root hyperplane.normal hyperplane.level := by
  let lowerPoint := Classical.choose hseparates.1
  have hlower_spec := Classical.choose_spec hseparates.1
  have hlower_mem : lowerPoint ∈ root := hlower_spec.1
  have hlower : ⟪hyperplane.normal, lowerPoint⟫ < hyperplane.level := hlower_spec.2
  let upperPoint := Classical.choose hseparates.2
  have hupper_spec := Classical.choose_spec hseparates.2
  have hupper_mem : upperPoint ∈ root := hupper_spec.1
  have hupper : hyperplane.level < ⟪hyperplane.normal, upperPoint⟫ := hupper_spec.2
  have hinterface_exists := exists_mem_inner_eq_of_lt root hyperplane.normal
    lowerPoint upperPoint hlower_mem hupper_mem hyperplane.level hlower hupper
  let interfacePoint := Classical.choose hinterface_exists
  have hinterface_spec := Classical.choose_spec hinterface_exists
  have hinterface_mem : interfacePoint ∈ root := hinterface_spec.1
  have hinterface : ⟪hyperplane.normal, interfacePoint⟫ = hyperplane.level :=
    hinterface_spec.2
  exact
    { lowerPoint := lowerPoint
      lower_mem := hlower_mem
      lower_le := hlower.le
      upperPoint := upperPoint
      upper_mem := hupper_mem
      upper_ge := hupper.le
      interfacePoint := interfacePoint
      interface_mem := hinterface_mem
      interface_eq := hinterface
      nonconstant := lt_trans hlower hupper }

theorem InnerSlabCutData.interface_affineSpan_ne_top {n : ℕ}
    {root : ConvexBody (E n)} {normal : E n} {level : ℝ}
    (cut : InnerSlabCutData root normal level) :
    affineSpan ℝ (cut.interface : Set (E n)) ≠ ⊤ := by
  have hsubset : (cut.interface : Set (E n)) ⊆
      innerAffineHyperplane normal cut.interfacePoint := by
    intro point hpoint
    change point ∈ innerAffineHyperplane normal cut.interfacePoint
    rw [mem_innerAffineHyperplane_iff, cut.interface_eq]
    exact hpoint.2
  have hle : affineSpan ℝ (cut.interface : Set (E n)) ≤
      innerAffineHyperplane normal cut.interfacePoint := affineSpan_le.mpr hsubset
  intro htop
  apply innerAffineHyperplane_ne_top cut.horizontal_ne_zero cut.interfacePoint
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def innerHyperplaneArrangementTree {n : ℕ} :
    (root : ConvexBody (E n)) → List (InnerHyperplane n) → ConvexCutTree root
  | root, [] => .leaf root
  | root, hyperplane :: hyperplanes =>
      if hseparates : hyperplane.Separates root then
        let cut := hyperplane.cutData root hseparates
        .split root cut.interface cut.lower cut.upper cut.root_union
          cut.interface_inter cut.interface_affineSpan_ne_top
          (innerHyperplaneArrangementTree cut.lower hyperplanes)
          (innerHyperplaneArrangementTree cut.upper hyperplanes)
      else
        innerHyperplaneArrangementTree root hyperplanes
termination_by _ hyperplanes => hyperplanes.length

@[simp] theorem innerHyperplaneArrangementTree_nil {n : ℕ}
    (root : ConvexBody (E n)) :
    innerHyperplaneArrangementTree root [] = .leaf root := by
  rw [innerHyperplaneArrangementTree]

theorem innerHyperplaneArrangementTree_cons_of_separates {n : ℕ}
    (root : ConvexBody (E n)) (hyperplane : InnerHyperplane n)
    (hyperplanes : List (InnerHyperplane n))
    (hseparates : hyperplane.Separates root) :
    innerHyperplaneArrangementTree root (hyperplane :: hyperplanes) =
      let cut := hyperplane.cutData root hseparates
      .split root cut.interface cut.lower cut.upper cut.root_union cut.interface_inter
        cut.interface_affineSpan_ne_top
        (innerHyperplaneArrangementTree cut.lower hyperplanes)
        (innerHyperplaneArrangementTree cut.upper hyperplanes) := by
  rw [innerHyperplaneArrangementTree]
  simp only [dif_pos hseparates]

theorem innerHyperplaneArrangementTree_cons_of_not_separates {n : ℕ}
    (root : ConvexBody (E n)) (hyperplane : InnerHyperplane n)
    (hyperplanes : List (InnerHyperplane n))
    (hseparates : ¬ hyperplane.Separates root) :
    innerHyperplaneArrangementTree root (hyperplane :: hyperplanes) =
      innerHyperplaneArrangementTree root hyperplanes := by
  rw [innerHyperplaneArrangementTree]
  simp only [dif_neg hseparates]

theorem InnerHyperplane.not_separates_of_subset {n : ℕ}
    (hyperplane : InnerHyperplane n) {larger smaller : ConvexBody (E n)}
    (hnot : ¬ hyperplane.Separates larger)
    (hsubset : (smaller : Set (E n)) ⊆ larger) :
    ¬ hyperplane.Separates smaller := by
  rintro ⟨⟨lowerPoint, hlower_mem, hlower⟩,
    ⟨upperPoint, hupper_mem, hupper⟩⟩
  exact hnot ⟨⟨lowerPoint, hsubset hlower_mem, hlower⟩,
    ⟨upperPoint, hsubset hupper_mem, hupper⟩⟩

theorem InnerSlabCutData.lower_not_separates {n : ℕ}
    {root : ConvexBody (E n)} {normal : E n} {level : ℝ}
    (cut : InnerSlabCutData root normal level) :
    ¬ (⟨normal, level⟩ : InnerHyperplane n).Separates cut.lower := by
  rintro ⟨_, ⟨upperPoint, hupper_mem, hupper⟩⟩
  exact (not_lt_of_ge hupper_mem.2) hupper

theorem InnerSlabCutData.upper_not_separates {n : ℕ}
    {root : ConvexBody (E n)} {normal : E n} {level : ℝ}
    (cut : InnerSlabCutData root normal level) :
    ¬ (⟨normal, level⟩ : InnerHyperplane n).Separates cut.upper := by
  rintro ⟨⟨lowerPoint, hlower_mem, hlower⟩, _⟩
  exact (not_lt_of_ge hlower_mem.2) hlower

theorem innerHyperplaneArrangementTree_leaf_not_separates {n : ℕ}
    (root leaf : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (hleaf : leaf ∈ (innerHyperplaneArrangementTree root hyperplanes).leaves) :
    ∀ hyperplane ∈ hyperplanes, ¬ hyperplane.Separates leaf := by
  induction hyperplanes generalizing root with
  | nil => simp
  | cons hyperplane hyperplanes ih =>
      intro target htarget
      by_cases hseparates : hyperplane.Separates root
      · rw [innerHyperplaneArrangementTree_cons_of_separates
          root hyperplane hyperplanes hseparates,
          ConvexCutTree.leaves_split, List.mem_append] at hleaf
        let cut := hyperplane.cutData root hseparates
        rcases hleaf with hleaf | hleaf
        · rcases List.mem_cons.mp htarget with rfl | htarget
          · exact InnerHyperplane.not_separates_of_subset target
              cut.lower_not_separates
              ((innerHyperplaneArrangementTree cut.lower hyperplanes).leaf_subset hleaf)
          · exact ih cut.lower hleaf target htarget
        · rcases List.mem_cons.mp htarget with rfl | htarget
          · exact InnerHyperplane.not_separates_of_subset target
              cut.upper_not_separates
              ((innerHyperplaneArrangementTree cut.upper hyperplanes).leaf_subset hleaf)
          · exact ih cut.upper hleaf target htarget
      · rw [innerHyperplaneArrangementTree_cons_of_not_separates
          root hyperplane hyperplanes hseparates] at hleaf
        rcases List.mem_cons.mp htarget with rfl | htarget
        · exact InnerHyperplane.not_separates_of_subset target hseparates
            ((innerHyperplaneArrangementTree root hyperplanes).leaf_subset hleaf)
        · exact ih root hleaf target htarget

theorem InnerSlabCutData.lower_affineSpan_eq_top_of_strict {n : ℕ}
    {root : ConvexBody (E n)} {normal : E n} {level : ℝ}
    (cut : InnerSlabCutData root normal level)
    (hroot : affineSpan ℝ (root : Set (E n)) = ⊤)
    (lowerPoint : E n) (hlower_mem : lowerPoint ∈ root)
    (hlower : ⟪normal, lowerPoint⟫ < level) :
    affineSpan ℝ (cut.lower : Set (E n)) = ⊤ := by
  have hroot_subset : (root : Set (E n)) ⊆ affineSpan ℝ (cut.lower : Set (E n)) := by
    intro point hpoint
    by_cases hpoint_le : ⟪normal, point⟫ ≤ level
    · exact subset_affineSpan ℝ _ ⟨hpoint, hpoint_le⟩
    · have hpoint_gt : level < ⟪normal, point⟫ := lt_of_not_ge hpoint_le
      let denominator := ⟪normal, point⟫ - ⟪normal, lowerPoint⟫
      let parameter :=
        (level - ⟪normal, lowerPoint⟫) / (2 * denominator)
      have hdenominator : 0 < denominator := by
        dsimp only [denominator]
        linarith
      have hparameter_pos : 0 < parameter := by
        dsimp only [parameter]
        positivity
      have hparameter_lt_one : parameter < 1 := by
        dsimp only [parameter]
        apply (div_lt_one (by positivity : 0 < 2 * denominator)).mpr
        dsimp only [denominator]
        linarith
      let innerPoint := AffineMap.lineMap lowerPoint point parameter
      have hinnerPoint_root : innerPoint ∈ root :=
        root.convex.lineMap_mem hlower_mem hpoint
          ⟨hparameter_pos.le, hparameter_lt_one.le⟩
      have hinnerPoint_le : ⟪normal, innerPoint⟫ ≤ level := by
        dsimp only [innerPoint]
        rw [AffineMap.lineMap_apply_module', inner_add_right, inner_smul_right,
          inner_sub_right]
        have hparameter_mul :
            parameter * denominator =
              (level - ⟪normal, lowerPoint⟫) / 2 := by
          dsimp only [parameter]
          field_simp [hdenominator.ne']
        dsimp only [denominator] at hparameter_mul
        linarith
      have hlower_span : lowerPoint ∈ affineSpan ℝ (cut.lower : Set (E n)) :=
        subset_affineSpan ℝ _ ⟨hlower_mem, hlower.le⟩
      have hinner_span : innerPoint ∈ affineSpan ℝ (cut.lower : Set (E n)) :=
        subset_affineSpan ℝ _ ⟨hinnerPoint_root, hinnerPoint_le⟩
      have hrecover := AffineMap.lineMap_mem parameter⁻¹ hlower_span hinner_span
      have hrecover_eq : AffineMap.lineMap lowerPoint innerPoint parameter⁻¹ = point := by
        dsimp only [innerPoint]
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
        rw [add_sub_cancel_right, inv_smul_smul₀ hparameter_pos.ne', sub_add_cancel]
      rw [hrecover_eq] at hrecover
      exact hrecover
  have hle : affineSpan ℝ (root : Set (E n)) ≤
      affineSpan ℝ (cut.lower : Set (E n)) := affineSpan_le.mpr hroot_subset
  apply top_unique
  rw [← hroot]
  exact hle

theorem InnerSlabCutData.upper_affineSpan_eq_top_of_strict {n : ℕ}
    {root : ConvexBody (E n)} {normal : E n} {level : ℝ}
    (cut : InnerSlabCutData root normal level)
    (hroot : affineSpan ℝ (root : Set (E n)) = ⊤)
    (upperPoint : E n) (hupper_mem : upperPoint ∈ root)
    (hupper : level < ⟪normal, upperPoint⟫) :
    affineSpan ℝ (cut.upper : Set (E n)) = ⊤ := by
  have hroot_subset : (root : Set (E n)) ⊆ affineSpan ℝ (cut.upper : Set (E n)) := by
    intro point hpoint
    by_cases hpoint_ge : level ≤ ⟪normal, point⟫
    · exact subset_affineSpan ℝ _ ⟨hpoint, hpoint_ge⟩
    · have hpoint_lt : ⟪normal, point⟫ < level := lt_of_not_ge hpoint_ge
      let denominator := ⟪normal, upperPoint⟫ - ⟪normal, point⟫
      let parameter :=
        (⟪normal, upperPoint⟫ - level) / (2 * denominator)
      have hdenominator : 0 < denominator := by
        dsimp only [denominator]
        linarith
      have hparameter_pos : 0 < parameter := by
        dsimp only [parameter]
        positivity
      have hparameter_lt_one : parameter < 1 := by
        dsimp only [parameter]
        apply (div_lt_one (by positivity : 0 < 2 * denominator)).mpr
        dsimp only [denominator]
        linarith
      let innerPoint := AffineMap.lineMap upperPoint point parameter
      have hinnerPoint_root : innerPoint ∈ root :=
        root.convex.lineMap_mem hupper_mem hpoint
          ⟨hparameter_pos.le, hparameter_lt_one.le⟩
      have hinnerPoint_ge : level ≤ ⟪normal, innerPoint⟫ := by
        dsimp only [innerPoint]
        rw [AffineMap.lineMap_apply_module', inner_add_right, inner_smul_right,
          inner_sub_right]
        have hparameter_mul :
            parameter * denominator =
              (⟪normal, upperPoint⟫ - level) / 2 := by
          dsimp only [parameter]
          field_simp [hdenominator.ne']
        dsimp only [denominator] at hparameter_mul
        linarith
      have hupper_span : upperPoint ∈ affineSpan ℝ (cut.upper : Set (E n)) :=
        subset_affineSpan ℝ _ ⟨hupper_mem, hupper.le⟩
      have hinner_span : innerPoint ∈ affineSpan ℝ (cut.upper : Set (E n)) :=
        subset_affineSpan ℝ _ ⟨hinnerPoint_root, hinnerPoint_ge⟩
      have hrecover := AffineMap.lineMap_mem parameter⁻¹ hupper_span hinner_span
      have hrecover_eq : AffineMap.lineMap upperPoint innerPoint parameter⁻¹ = point := by
        dsimp only [innerPoint]
        rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
        rw [add_sub_cancel_right, inv_smul_smul₀ hparameter_pos.ne', sub_add_cancel]
      rw [hrecover_eq] at hrecover
      exact hrecover
  have hle : affineSpan ℝ (root : Set (E n)) ≤
      affineSpan ℝ (cut.upper : Set (E n)) := affineSpan_le.mpr hroot_subset
  apply top_unique
  rw [← hroot]
  exact hle

theorem innerHyperplaneArrangementTree_leaf_affineSpan_eq_top {n : ℕ}
    (root leaf : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (hroot : affineSpan ℝ (root : Set (E n)) = ⊤)
    (hleaf : leaf ∈ (innerHyperplaneArrangementTree root hyperplanes).leaves) :
    affineSpan ℝ (leaf : Set (E n)) = ⊤ := by
  induction hyperplanes generalizing root with
  | nil =>
      rw [innerHyperplaneArrangementTree_nil, ConvexCutTree.leaves_leaf,
        List.mem_singleton] at hleaf
      subst leaf
      exact hroot
  | cons hyperplane hyperplanes ih =>
      by_cases hseparates : hyperplane.Separates root
      · rw [innerHyperplaneArrangementTree_cons_of_separates
          root hyperplane hyperplanes hseparates,
          ConvexCutTree.leaves_split, List.mem_append] at hleaf
        let cut := hyperplane.cutData root hseparates
        rcases hseparates with ⟨⟨lowerPoint, hlower_mem, hlower⟩,
          ⟨upperPoint, hupper_mem, hupper⟩⟩
        rcases hleaf with hleaf | hleaf
        · exact ih cut.lower
            (cut.lower_affineSpan_eq_top_of_strict hroot lowerPoint hlower_mem hlower)
            hleaf
        · exact ih cut.upper
            (cut.upper_affineSpan_eq_top_of_strict hroot upperPoint hupper_mem hupper)
            hleaf
      · rw [innerHyperplaneArrangementTree_cons_of_not_separates
          root hyperplane hyperplanes hseparates] at hleaf
        exact ih root hroot hleaf

inductive HyperplaneSide
  | lower
  | upper
  deriving DecidableEq

structure LabeledArrangementLeaf (n : ℕ) where
  signs : List HyperplaneSide
  body : ConvexBody (E n)

noncomputable def InnerHyperplane.skippedSide {n : ℕ}
    (hyperplane : InnerHyperplane n) (root : ConvexBody (E n)) : HyperplaneSide :=
  if ∀ point ∈ root, ⟪hyperplane.normal, point⟫ ≤ hyperplane.level then
    .lower
  else
    .upper

noncomputable def labeledHyperplaneArrangementLeaves {n : ℕ} :
    (root : ConvexBody (E n)) → List (InnerHyperplane n) →
      List (LabeledArrangementLeaf n)
  | root, [] => [{ signs := [], body := root }]
  | root, hyperplane :: hyperplanes =>
      if hseparates : hyperplane.Separates root then
        let cut := hyperplane.cutData root hseparates
        ((labeledHyperplaneArrangementLeaves cut.lower hyperplanes).map fun leaf =>
            ({ signs := .lower :: leaf.signs, body := leaf.body } :
              LabeledArrangementLeaf n)) ++
          ((labeledHyperplaneArrangementLeaves cut.upper hyperplanes).map fun leaf =>
            ({ signs := .upper :: leaf.signs, body := leaf.body } :
              LabeledArrangementLeaf n))
      else
        (labeledHyperplaneArrangementLeaves root hyperplanes).map fun leaf =>
          ({ signs := hyperplane.skippedSide root :: leaf.signs, body := leaf.body } :
            LabeledArrangementLeaf n)
termination_by _ hyperplanes => hyperplanes.length

@[simp] theorem labeledHyperplaneArrangementLeaves_signs_length {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (leaf : LabeledArrangementLeaf n)
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes) :
    leaf.signs.length = hyperplanes.length := by
  induction hyperplanes generalizing root leaf with
  | nil =>
      simp [labeledHyperplaneArrangementLeaves.eq_def] at hleaf
      subst leaf
      rfl
  | cons hyperplane hyperplanes ih =>
      rw [labeledHyperplaneArrangementLeaves.eq_def] at hleaf
      by_cases hseparates : hyperplane.Separates root
      · simp only [dif_pos hseparates, List.mem_append, List.mem_map] at hleaf
        rcases hleaf with ⟨source, hsource, hleaf_eq⟩ |
          ⟨source, hsource, hleaf_eq⟩
        · have hlength := ih _ source hsource
          subst leaf
          simp [hlength]
        · have hlength := ih _ source hsource
          subst leaf
          simp [hlength]
      · simp only [dif_neg hseparates, List.mem_map] at hleaf
        obtain ⟨source, hsource, hleaf_eq⟩ := hleaf
        have hlength := ih _ source hsource
        subst leaf
        simp [hlength]

theorem labeledHyperplaneArrangementLeaves_bodies {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n)) :
    (labeledHyperplaneArrangementLeaves root hyperplanes).map
        LabeledArrangementLeaf.body =
      (innerHyperplaneArrangementTree root hyperplanes).leaves := by
  induction hyperplanes generalizing root with
  | nil => simp [labeledHyperplaneArrangementLeaves.eq_def]
  | cons hyperplane hyperplanes ih =>
      rw [labeledHyperplaneArrangementLeaves.eq_def, innerHyperplaneArrangementTree]
      by_cases hseparates : hyperplane.Separates root
      · simp only [dif_pos hseparates, List.map_append, List.map_map,
          ConvexCutTree.leaves_split]
        change
          (labeledHyperplaneArrangementLeaves
              (hyperplane.cutData root hseparates).lower hyperplanes).map
              LabeledArrangementLeaf.body ++
            (labeledHyperplaneArrangementLeaves
              (hyperplane.cutData root hseparates).upper hyperplanes).map
              LabeledArrangementLeaf.body = _
        rw [ih, ih]
      · simp only [dif_neg hseparates, List.map_map]
        change (labeledHyperplaneArrangementLeaves root hyperplanes).map
          LabeledArrangementLeaf.body = _
        exact ih root

def HyperplaneSide.Satisfies {n : ℕ} (side : HyperplaneSide)
    (hyperplane : InnerHyperplane n) (point : E n) : Prop :=
  match side with
  | .lower => ⟪hyperplane.normal, point⟫ ≤ hyperplane.level
  | .upper => hyperplane.level ≤ ⟪hyperplane.normal, point⟫

def hyperplaneSignRegion {n : ℕ} :
    List (InnerHyperplane n) → List HyperplaneSide → Set (E n)
  | [], [] => Set.univ
  | hyperplane :: hyperplanes, side :: signs =>
      hyperplaneSignRegion hyperplanes signs ∩
        { point | side.Satisfies hyperplane point }
  | _, _ => ∅

def hyperplaneSignCell {n : ℕ} (root : ConvexBody (E n))
    (hyperplanes : List (InnerHyperplane n)) (signs : List HyperplaneSide) :
    Set (E n) :=
  (root : Set (E n)) ∩ hyperplaneSignRegion hyperplanes signs

theorem InnerHyperplane.skippedSide_satisfies {n : ℕ}
    (hyperplane : InnerHyperplane n) (root : ConvexBody (E n))
    (hnot : ¬ hyperplane.Separates root) :
    ∀ point ∈ root, (hyperplane.skippedSide root).Satisfies hyperplane point := by
  unfold InnerHyperplane.skippedSide
  by_cases hlower : ∀ point ∈ root,
      ⟪hyperplane.normal, point⟫ ≤ hyperplane.level
  · rw [if_pos hlower]
    exact hlower
  · rw [if_neg hlower]
    push Not at hlower
    obtain ⟨upperPoint, hupper_mem, hupper⟩ := hlower
    intro point hpoint
    apply le_of_not_gt
    intro hlowerPoint
    exact hnot ⟨⟨point, hpoint, hlowerPoint⟩,
      ⟨upperPoint, hupper_mem, hupper⟩⟩

theorem labeledHyperplaneArrangementLeaves_body_eq_signCell {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (leaf : LabeledArrangementLeaf n)
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes) :
    (leaf.body : Set (E n)) =
      hyperplaneSignCell root hyperplanes leaf.signs := by
  induction hyperplanes generalizing root leaf with
  | nil =>
      simp [labeledHyperplaneArrangementLeaves.eq_def] at hleaf
      subst leaf
      simp [hyperplaneSignCell, hyperplaneSignRegion]
  | cons hyperplane hyperplanes ih =>
      rw [labeledHyperplaneArrangementLeaves.eq_def] at hleaf
      by_cases hseparates : hyperplane.Separates root
      · simp only [dif_pos hseparates, List.mem_append, List.mem_map] at hleaf
        rcases hleaf with ⟨source, hsource, hleaf_eq⟩ |
          ⟨source, hsource, hleaf_eq⟩
        · have hsource_cell := ih _ source hsource
          subst leaf
          rw [hsource_cell]
          ext point
          simp only [hyperplaneSignCell, hyperplaneSignRegion, Set.mem_inter_iff,
            Set.mem_setOf_eq]
          change ((point ∈ root ∧
              ⟪hyperplane.normal, point⟫ ≤ hyperplane.level) ∧ _) ↔ _
          tauto
        · have hsource_cell := ih _ source hsource
          subst leaf
          rw [hsource_cell]
          ext point
          simp only [hyperplaneSignCell, hyperplaneSignRegion, Set.mem_inter_iff,
            Set.mem_setOf_eq]
          change ((point ∈ root ∧
              hyperplane.level ≤ ⟪hyperplane.normal, point⟫) ∧ _) ↔ _
          tauto
      · simp only [dif_neg hseparates, List.mem_map] at hleaf
        obtain ⟨source, hsource, hleaf_eq⟩ := hleaf
        have hsource_cell := ih root source hsource
        have hside := hyperplane.skippedSide_satisfies root hseparates
        subst leaf
        rw [hsource_cell]
        ext point
        simp only [hyperplaneSignCell, hyperplaneSignRegion, Set.mem_inter_iff,
          Set.mem_setOf_eq]
        constructor
        · rintro ⟨hpoint, hregion⟩
          exact ⟨hpoint, hregion, hside point hpoint⟩
        · rintro ⟨hpoint, hregion, _⟩
          exact ⟨hpoint, hregion⟩

theorem labeledHyperplaneArrangementLeaves_signs_nodup {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n)) :
    ((labeledHyperplaneArrangementLeaves root hyperplanes).map
      LabeledArrangementLeaf.signs).Nodup := by
  induction hyperplanes generalizing root with
  | nil => simp [labeledHyperplaneArrangementLeaves.eq_def]
  | cons hyperplane hyperplanes ih =>
      rw [labeledHyperplaneArrangementLeaves.eq_def]
      by_cases hseparates : hyperplane.Separates root
      · simp only [dif_pos hseparates, List.map_append, List.map_map,
          List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · change (List.map (fun leaf : LabeledArrangementLeaf n =>
              HyperplaneSide.lower :: leaf.signs)
            (labeledHyperplaneArrangementLeaves
              (hyperplane.cutData root hseparates).lower hyperplanes)).Nodup
          convert (ih (hyperplane.cutData root hseparates).lower).map
            (f := fun signs => HyperplaneSide.lower :: signs)
            (fun _ _ h => List.cons.inj h |>.2) using 1
          rw [List.map_map]
          apply List.map_congr_left
          intro leaf _
          rfl
        · change (List.map (fun leaf : LabeledArrangementLeaf n =>
              HyperplaneSide.upper :: leaf.signs)
            (labeledHyperplaneArrangementLeaves
              (hyperplane.cutData root hseparates).upper hyperplanes)).Nodup
          convert (ih (hyperplane.cutData root hseparates).upper).map
            (f := fun signs => HyperplaneSide.upper :: signs)
            (fun _ _ h => List.cons.inj h |>.2) using 1
          rw [List.map_map]
          apply List.map_congr_left
          intro leaf _
          rfl
        · intro lowerSigns hlower upperSigns hupper heq
          rcases List.mem_map.mp hlower with ⟨lowerLeaf, _, rfl⟩
          rcases List.mem_map.mp hupper with ⟨upperLeaf, _, rfl⟩
          simp at heq
      · simp only [dif_neg hseparates, List.map_map]
        change (List.map (fun leaf : LabeledArrangementLeaf n =>
            hyperplane.skippedSide root :: leaf.signs)
          (labeledHyperplaneArrangementLeaves root hyperplanes)).Nodup
        convert (ih root).map
          (f := fun signs => hyperplane.skippedSide root :: signs)
          (fun _ _ h => List.cons.inj h |>.2) using 1
        rw [List.map_map]
        apply List.map_congr_left
        intro leaf _
        rfl

theorem labeledHyperplaneArrangementLeaves_nodup {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n)) :
    (labeledHyperplaneArrangementLeaves root hyperplanes).Nodup :=
  List.Nodup.of_map LabeledArrangementLeaf.signs
    (labeledHyperplaneArrangementLeaves_signs_nodup root hyperplanes)

theorem hyperplaneSigns_eq_of_fullDimensional_subset {n : ℕ}
    (body : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (firstSigns secondSigns : List HyperplaneSide)
    (hbody : affineSpan ℝ (body : Set (E n)) = ⊤)
    (hnormals : ∀ hyperplane ∈ hyperplanes, hyperplane.normal ≠ 0)
    (hfirst_length : firstSigns.length = hyperplanes.length)
    (hsecond_length : secondSigns.length = hyperplanes.length)
    (hfirst : (body : Set (E n)) ⊆
      hyperplaneSignRegion hyperplanes firstSigns)
    (hsecond : (body : Set (E n)) ⊆
      hyperplaneSignRegion hyperplanes secondSigns) :
    firstSigns = secondSigns := by
  induction hyperplanes generalizing firstSigns secondSigns with
  | nil =>
      have hfirst_nil : firstSigns = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hfirst_length)
      have hsecond_nil : secondSigns = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hsecond_length)
      rw [hfirst_nil, hsecond_nil]
  | cons hyperplane hyperplanes ih =>
      cases firstSigns with
      | nil => simp at hfirst_length
      | cons firstSide firstSigns =>
          cases secondSigns with
          | nil => simp at hsecond_length
          | cons secondSide secondSigns =>
              have hfirst_length' : firstSigns.length = hyperplanes.length := by
                simpa using hfirst_length
              have hsecond_length' : secondSigns.length = hyperplanes.length := by
                simpa using hsecond_length
              have hnormal := hnormals hyperplane (by simp)
              have hfirst_tail : (body : Set (E n)) ⊆
                  hyperplaneSignRegion hyperplanes firstSigns := by
                intro point hpoint
                exact (hfirst hpoint).1
              have hsecond_tail : (body : Set (E n)) ⊆
                  hyperplaneSignRegion hyperplanes secondSigns := by
                intro point hpoint
                exact (hsecond hpoint).1
              have htail := ih firstSigns secondSigns
                (fun target htarget => hnormals target (by simp [htarget]))
                hfirst_length' hsecond_length' hfirst_tail hsecond_tail
              have hside : firstSide = secondSide := by
                cases firstSide <;> cases secondSide
                · rfl
                · exfalso
                  apply hyperplane.affineSubspace_ne_top hnormal
                  apply top_unique
                  rw [← hbody]
                  apply affineSpan_le.mpr
                  intro point hpoint
                  exact (hyperplane.mem_affineSubspace_iff hnormal point).mpr
                    (le_antisymm (hfirst hpoint).2 (hsecond hpoint).2)
                · exfalso
                  apply hyperplane.affineSubspace_ne_top hnormal
                  apply top_unique
                  rw [← hbody]
                  apply affineSpan_le.mpr
                  intro point hpoint
                  exact (hyperplane.mem_affineSubspace_iff hnormal point).mpr
                    (le_antisymm (hsecond hpoint).2 (hfirst hpoint).2)
                · rfl
              rw [hside, htail]

theorem labeledHyperplaneArrangementLeaves_signs_eq_of_body_eq {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (hnormals : ∀ hyperplane ∈ hyperplanes, hyperplane.normal ≠ 0)
    (firstLeaf secondLeaf : LabeledArrangementLeaf n)
    (hfirst : firstLeaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes)
    (hsecond : secondLeaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes)
    (hspan : affineSpan ℝ (firstLeaf.body : Set (E n)) = ⊤)
    (hbodies : firstLeaf.body = secondLeaf.body) :
    firstLeaf.signs = secondLeaf.signs := by
  apply hyperplaneSigns_eq_of_fullDimensional_subset firstLeaf.body hyperplanes
    firstLeaf.signs secondLeaf.signs hspan hnormals
    (labeledHyperplaneArrangementLeaves_signs_length root hyperplanes firstLeaf hfirst)
    (labeledHyperplaneArrangementLeaves_signs_length root hyperplanes secondLeaf hsecond)
  · intro point hpoint
    have hcell := labeledHyperplaneArrangementLeaves_body_eq_signCell
      root hyperplanes firstLeaf hfirst
    exact (Set.ext_iff.mp hcell point |>.mp hpoint).2
  · intro point hpoint
    have hcell := labeledHyperplaneArrangementLeaves_body_eq_signCell
      root hyperplanes secondLeaf hsecond
    have hpoint' : point ∈ secondLeaf.body := by
      rw [← hbodies]
      exact hpoint
    exact (Set.ext_iff.mp hcell point |>.mp hpoint').2

theorem labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (hroot : affineSpan ℝ (root : Set (E n)) = ⊤)
    (leaf : LabeledArrangementLeaf n)
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes) :
    affineSpan ℝ (leaf.body : Set (E n)) = ⊤ := by
  apply innerHyperplaneArrangementTree_leaf_affineSpan_eq_top root leaf.body
    hyperplanes hroot
  rw [← labeledHyperplaneArrangementLeaves_bodies]
  exact List.mem_map.mpr ⟨leaf, hleaf, rfl⟩

theorem labeledHyperplaneArrangementLeaves_bodies_nodup {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (hroot : affineSpan ℝ (root : Set (E n)) = ⊤)
    (hnormals : ∀ hyperplane ∈ hyperplanes, hyperplane.normal ≠ 0) :
    ((labeledHyperplaneArrangementLeaves root hyperplanes).map
      LabeledArrangementLeaf.body).Nodup := by
  apply (labeledHyperplaneArrangementLeaves_nodup root hyperplanes).map_on
  intro firstLeaf hfirst secondLeaf hsecond hbodies
  have hsigns := labeledHyperplaneArrangementLeaves_signs_eq_of_body_eq
    root hyperplanes hnormals firstLeaf secondLeaf hfirst hsecond
    (labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top
      root hyperplanes hroot firstLeaf hfirst) hbodies
  rcases firstLeaf with ⟨firstSigns, firstBody⟩
  rcases secondLeaf with ⟨secondSigns, secondBody⟩
  simp only at hsigns hbodies
  subst secondSigns
  subst secondBody
  rfl

theorem inner_ne_level_of_mem_interior_of_not_separates {n : ℕ}
    (hyperplane : InnerHyperplane n) (body : ConvexBody (E n))
    (hnormal : hyperplane.normal ≠ 0)
    (hnot : ¬ hyperplane.Separates body) {point : E n}
    (hpoint : point ∈ interior (body : Set (E n))) :
    ⟪hyperplane.normal, point⟫ ≠ hyperplane.level := by
  intro hinner
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp hpoint)
  have hnorm : 0 < ‖hyperplane.normal‖ := norm_pos_iff.mpr hnormal
  let δ := ε / (2 * ‖hyperplane.normal‖)
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδnorm : ‖δ • hyperplane.normal‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    have heq : δ * ‖hyperplane.normal‖ = ε / 2 := by
      dsimp only [δ]
      field_simp [hnorm.ne']
    rw [heq]
    linarith
  have hlower_mem : point - δ • hyperplane.normal ∈ body := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [sub_sub_cancel_left, norm_neg] using hδnorm
  have hupper_mem : point + δ • hyperplane.normal ∈ body := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [add_sub_cancel_left] using hδnorm
  have hinner_self : 0 < ⟪hyperplane.normal, hyperplane.normal⟫ :=
    real_inner_self_pos.mpr hnormal
  apply hnot
  constructor
  · refine ⟨point - δ • hyperplane.normal, hlower_mem, ?_⟩
    rw [inner_sub_right, inner_smul_right, hinner]
    nlinarith [mul_pos hδ hinner_self]
  · refine ⟨point + δ • hyperplane.normal, hupper_mem, ?_⟩
    rw [inner_add_right, inner_smul_right, hinner]
    nlinarith [mul_pos hδ hinner_self]

theorem hyperplaneSigns_eq_of_common_strict_point {n : ℕ}
    (hyperplanes : List (InnerHyperplane n))
    (firstSigns secondSigns : List HyperplaneSide) (point : E n)
    (hfirst_length : firstSigns.length = hyperplanes.length)
    (hsecond_length : secondSigns.length = hyperplanes.length)
    (hfirst : point ∈ hyperplaneSignRegion hyperplanes firstSigns)
    (hsecond : point ∈ hyperplaneSignRegion hyperplanes secondSigns)
    (hstrict : ∀ hyperplane ∈ hyperplanes,
      ⟪hyperplane.normal, point⟫ ≠ hyperplane.level) :
    firstSigns = secondSigns := by
  induction hyperplanes generalizing firstSigns secondSigns with
  | nil =>
      have hfirst_nil : firstSigns = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hfirst_length)
      have hsecond_nil : secondSigns = [] :=
        List.eq_nil_of_length_eq_zero (by simpa using hsecond_length)
      rw [hfirst_nil, hsecond_nil]
  | cons hyperplane hyperplanes ih =>
      cases firstSigns with
      | nil => simp at hfirst_length
      | cons firstSide firstSigns =>
          cases secondSigns with
          | nil => simp at hsecond_length
          | cons secondSide secondSigns =>
              have hfirst_length' : firstSigns.length = hyperplanes.length := by
                simpa using hfirst_length
              have hsecond_length' : secondSigns.length = hyperplanes.length := by
                simpa using hsecond_length
              have htail := ih firstSigns secondSigns hfirst_length'
                hsecond_length' hfirst.1 hsecond.1
                (fun target htarget => hstrict target (by simp [htarget]))
              have hside : firstSide = secondSide := by
                cases firstSide <;> cases secondSide
                · rfl
                · exfalso
                  exact hstrict hyperplane (by simp)
                    (le_antisymm hfirst.2 hsecond.2)
                · exfalso
                  exact hstrict hyperplane (by simp)
                    (le_antisymm hsecond.2 hfirst.2)
                · rfl
              rw [hside, htail]

theorem exists_labeledHyperplaneArrangementLeaf_mem {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    {point : E n} (hpoint : point ∈ root) :
    ∃ leaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes,
      point ∈ leaf.body := by
  induction hyperplanes generalizing root with
  | nil =>
      exact ⟨{ signs := [], body := root }, by
        simp [labeledHyperplaneArrangementLeaves.eq_def], hpoint⟩
  | cons hyperplane hyperplanes ih =>
      rw [labeledHyperplaneArrangementLeaves.eq_def]
      by_cases hseparates : hyperplane.Separates root
      · let cut := hyperplane.cutData root hseparates
        rcases le_total ⟪hyperplane.normal, point⟫ hyperplane.level with
          hlower | hupper
        · obtain ⟨leaf, hleaf, hpoint_leaf⟩ := ih cut.lower ⟨hpoint, hlower⟩
          refine ⟨{ signs := .lower :: leaf.signs, body := leaf.body }, ?_,
            hpoint_leaf⟩
          simp only [dif_pos hseparates, List.mem_append, List.mem_map]
          exact Or.inl ⟨leaf, hleaf, rfl⟩
        · obtain ⟨leaf, hleaf, hpoint_leaf⟩ := ih cut.upper ⟨hpoint, hupper⟩
          refine ⟨{ signs := .upper :: leaf.signs, body := leaf.body }, ?_,
            hpoint_leaf⟩
          simp only [dif_pos hseparates, List.mem_append, List.mem_map]
          exact Or.inr ⟨leaf, hleaf, rfl⟩
      · obtain ⟨leaf, hleaf, hpoint_leaf⟩ := ih root hpoint
        let restrictedLeaf : LabeledArrangementLeaf n :=
          { signs := hyperplane.skippedSide root :: leaf.signs
            body := leaf.body }
        refine ⟨restrictedLeaf, ?_, hpoint_leaf⟩
        simp only [dif_neg hseparates, List.mem_map]
        exact ⟨leaf, hleaf, rfl⟩

theorem exists_labeledHyperplaneArrangementLeaf_restrict {n : ℕ}
    (larger smaller : ConvexBody (E n))
    (hyperplanes : List (InnerHyperplane n))
    (hnormals : ∀ hyperplane ∈ hyperplanes, hyperplane.normal ≠ 0)
    (hsmaller : (smaller : Set (E n)) ⊆ larger)
    (leaf : LabeledArrangementLeaf n)
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves larger hyperplanes)
    (hspan : affineSpan ℝ (leaf.body : Set (E n)) = ⊤)
    (hleaf_smaller : (leaf.body : Set (E n)) ⊆ smaller) :
    ∃ restrictedLeaf ∈ labeledHyperplaneArrangementLeaves smaller hyperplanes,
      restrictedLeaf.signs = leaf.signs ∧ restrictedLeaf.body = leaf.body := by
  have hinterior : (interior (leaf.body : Set (E n))).Nonempty :=
    leaf.body.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  obtain ⟨point, hpoint_interior⟩ := hinterior
  have hpoint_leaf : point ∈ leaf.body := interior_subset hpoint_interior
  obtain ⟨restrictedLeaf, hrestricted, hpoint_restricted⟩ :=
    exists_labeledHyperplaneArrangementLeaf_mem smaller hyperplanes
      (hleaf_smaller hpoint_leaf)
  have hleaf_tree : leaf.body ∈
      (innerHyperplaneArrangementTree larger hyperplanes).leaves := by
    rw [← labeledHyperplaneArrangementLeaves_bodies]
    exact List.mem_map.mpr ⟨leaf, hleaf, rfl⟩
  have hstrict : ∀ hyperplane ∈ hyperplanes,
      ⟪hyperplane.normal, point⟫ ≠ hyperplane.level := by
    intro hyperplane hhyperplane
    exact inner_ne_level_of_mem_interior_of_not_separates hyperplane leaf.body
      (hnormals hyperplane hhyperplane)
      (innerHyperplaneArrangementTree_leaf_not_separates larger leaf.body
        hyperplanes hleaf_tree hyperplane hhyperplane)
      hpoint_interior
  have hleaf_cell := labeledHyperplaneArrangementLeaves_body_eq_signCell
    larger hyperplanes leaf hleaf
  have hrestricted_cell := labeledHyperplaneArrangementLeaves_body_eq_signCell
    smaller hyperplanes restrictedLeaf hrestricted
  have hpoint_leaf_region : point ∈
      hyperplaneSignRegion hyperplanes leaf.signs :=
    (Set.ext_iff.mp hleaf_cell point |>.mp hpoint_leaf).2
  have hpoint_restricted_region : point ∈
      hyperplaneSignRegion hyperplanes restrictedLeaf.signs :=
    (Set.ext_iff.mp hrestricted_cell point |>.mp hpoint_restricted).2
  have hsigns : restrictedLeaf.signs = leaf.signs :=
    hyperplaneSigns_eq_of_common_strict_point hyperplanes
      restrictedLeaf.signs leaf.signs point
      (labeledHyperplaneArrangementLeaves_signs_length smaller hyperplanes
        restrictedLeaf hrestricted)
      (labeledHyperplaneArrangementLeaves_signs_length larger hyperplanes leaf hleaf)
      hpoint_restricted_region hpoint_leaf_region hstrict
  refine ⟨restrictedLeaf, hrestricted, hsigns, ?_⟩
  apply ConvexBody.ext
  rw [hrestricted_cell, hleaf_cell, hsigns]
  ext target
  simp only [hyperplaneSignCell, Set.mem_inter_iff]
  constructor
  · rintro ⟨htarget_smaller, htarget_region⟩
    exact ⟨hsmaller htarget_smaller, htarget_region⟩
  · rintro htarget
    have htarget_leaf : target ∈ leaf.body :=
      (Set.ext_iff.mp hleaf_cell target).mpr htarget
    exact ⟨hleaf_smaller htarget_leaf, htarget.2⟩

noncomputable def segmentSweepVertices {n : ℕ} (vertices : Finset (E n))
    (segment : E n) : Finset (E n) :=
  vertices ∪ vertices.image fun vertex => vertex + segment

theorem segmentSweepVertices_nonempty {n : ℕ} {vertices : Finset (E n)}
    (hvertices : vertices.Nonempty) (segment : E n) :
    (segmentSweepVertices vertices segment).Nonempty :=
  hvertices.mono (Finset.subset_union_left)

theorem coe_segmentSweepVertices {n : ℕ} (vertices : Finset (E n))
    (segment : E n) :
    (segmentSweepVertices vertices segment : Set (E n)) =
      (vertices : Set (E n)) ∪ (fun vertex => vertex + segment) '' vertices := by
  simp [segmentSweepVertices]

theorem add_pair_eq_union_translate {n : ℕ} (vertices : Finset (E n))
    (segment : E n) :
    (vertices : Set (E n)) + ({0, segment} : Set (E n)) =
      (vertices : Set (E n)) ∪ (fun vertex => vertex + segment) '' vertices := by
  ext point
  constructor
  · rintro ⟨vertex, hvertex, endpoint, hendpoint, rfl⟩
    rcases hendpoint with (rfl | hendpoint)
    · left
      simpa using hvertex
    · right
      rw [Set.mem_singleton_iff] at hendpoint
      subst endpoint
      exact ⟨vertex, hvertex, rfl⟩
  · rintro (hpoint | hpoint)
    · exact ⟨point, hpoint, 0, Set.mem_insert 0 {segment}, by simp⟩
    · obtain ⟨vertex, hvertex, rfl⟩ := hpoint
      exact ⟨vertex, hvertex, segment, Set.mem_insert_of_mem 0 (Set.mem_singleton segment), rfl⟩

theorem segmentSweep_polytopeBody_eq {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) (segment : E n) :
    segmentSweep (polytopeBody vertices hvertices) segment =
      polytopeBody (segmentSweepVertices vertices segment)
        (segmentSweepVertices_nonempty hvertices segment) := by
  apply ConvexBody.ext
  rw [coe_segmentSweep, coe_polytopeBody, coe_segmentBody_eq_segment,
    ← convexHull_pair, ← convexHull_add, coe_polytopeBody,
    coe_segmentSweepVertices, ← add_pair_eq_union_translate]

theorem exists_inner_strictSeparatingNormal {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty) {point : E n}
    (hpoint : point ∉ polytopeBody vertices hvertices) :
    ∃ normal : E n, ∀ vertex ∈ vertices, ⟪normal, vertex⟫ < ⟪normal, point⟫ := by
  obtain ⟨functional, level, hbody, hpoint'⟩ :=
    geometric_hahn_banach_closed_point
      (polytopeBody vertices hvertices).convex
      (polytopeBody vertices hvertices).isCompact.isClosed hpoint
  let normal := (InnerProductSpace.toDual ℝ (E n)).symm functional
  refine ⟨normal, fun vertex hvertex => ?_⟩
  have hvertex_body : vertex ∈ polytopeBody vertices hvertices :=
    vertex_mem_polytopeBody hvertices hvertex
  have hstrict := (hbody vertex hvertex_body).trans hpoint'
  simpa only [normal, InnerProductSpace.toDual_symm_apply] using hstrict

theorem affineSpan_vertices_eq_top_of_polytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (polytopeBody vertices hvertices : Set (E n)) = ⊤) :
    affineSpan ℝ (vertices : Set (E n)) = ⊤ := by
  rw [coe_polytopeBody, affineSpan_convexHull] at hfull
  exact hfull

theorem exists_vertex_inner_sub_ne_zero_of_affineSpan_eq_top {n : ℕ}
    (vertices : Finset (E n))
    (hfull : affineSpan ℝ (vertices : Set (E n)) = ⊤)
    {normal : E n} (hnormal : normal ≠ 0) (origin : E n) :
    ∃ vertex ∈ vertices, ⟪normal, vertex - origin⟫ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  have hsubset : (vertices : Set (E n)) ⊆ innerAffineHyperplane normal origin := by
    intro vertex hvertex
    change vertex ∈ innerAffineHyperplane normal origin
    rw [mem_innerAffineHyperplane_iff, ← sub_eq_zero, ← inner_sub_right]
    exact hnone vertex hvertex
  have hle : affineSpan ℝ (vertices : Set (E n)) ≤
      innerAffineHyperplane normal origin := affineSpan_le.mpr hsubset
  apply innerAffineHyperplane_ne_top hnormal origin
  apply top_unique
  rw [← hfull]
  exact hle

theorem exists_positive_orthogonal_perturbation {n : ℕ}
    (vertices : Finset (E (n + 1)))
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (direction : Submodule ℝ (E (n + 1)))
    (hdirection : Module.finrank ℝ direction < n)
    (point origin : E (n + 1)) :
    ∃ perturbation : E (n + 1),
      perturbation ≠ 0 ∧ perturbation ∈ directionᗮ ∧
        ⟪perturbation, point - origin⟫ = 0 ∧
          ∃ vertex ∈ vertices, 0 < ⟪perturbation, vertex - origin⟫ := by
  let pointDirection : Submodule ℝ (E (n + 1)) := ℝ ∙ (point - origin)
  let combined := direction ⊔ pointDirection
  have hpointDirection : Module.finrank ℝ pointDirection ≤ 1 := by
    by_cases hpoint : point - origin = 0
    · change Module.finrank ℝ (ℝ ∙ (point - origin)) ≤ 1
      rw [hpoint]
      rw [show ℝ ∙ (0 : E (n + 1)) = ⊥ by
        exact Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
      omega
    · rw [show pointDirection = ℝ ∙ (point - origin) by rfl,
        finrank_span_singleton hpoint]
  have hcombined_rank : Module.finrank ℝ combined ≤ n := by
    have hdimension := direction.finrank_sup_add_finrank_inf_eq pointDirection
    dsimp only [combined]
    omega
  have hcombined_ne_top : combined ≠ ⊤ := by
    intro htop
    have hfullrank : Module.finrank ℝ combined = n + 1 := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have horthogonal_ne_bot : combinedᗮ ≠ ⊥ := by
    intro hbot
    apply hcombined_ne_top
    exact Submodule.orthogonal_eq_bot_iff.mp hbot
  obtain ⟨rawPerturbation, hraw_mem, hraw_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot horthogonal_ne_bot
  have hraw_direction : rawPerturbation ∈ directionᗮ := by
    rw [Submodule.mem_orthogonal'] at hraw_mem ⊢
    intro vector hvector
    exact hraw_mem vector (Submodule.mem_sup_left hvector)
  have hraw_point : ⟪rawPerturbation, point - origin⟫ = 0 := by
    rw [Submodule.mem_orthogonal'] at hraw_mem
    exact hraw_mem (point - origin)
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  obtain ⟨vertex, hvertex, hvertex_ne⟩ :=
    exists_vertex_inner_sub_ne_zero_of_affineSpan_eq_top vertices hfull hraw_ne origin
  rcases lt_or_gt_of_ne hvertex_ne with hnegative | hpositive
  · refine ⟨-rawPerturbation, neg_ne_zero.mpr hraw_ne,
      Submodule.neg_mem _ hraw_direction, ?_, vertex, hvertex, ?_⟩
    · rw [inner_neg_left, hraw_point, neg_zero]
    · rw [inner_neg_left]
      exact neg_pos.mpr hnegative
  · exact ⟨rawPerturbation, hraw_ne, hraw_direction, hraw_point,
      vertex, hvertex, hpositive⟩

theorem exists_strictly_larger_separating_support {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (point normal : E (n + 1))
    (hseparates : ∀ vertex ∈ vertices,
      ⟪normal, vertex⟫ < ⟪normal, point⟫)
    (hrank : Module.finrank ℝ
      (polytopeFacetSupportDirection vertices hvertices normal) < n) :
    ∃ newNormal : E (n + 1),
      (∀ vertex ∈ vertices, ⟪newNormal, vertex⟫ < ⟪newNormal, point⟫) ∧
        polytopeSupportVertices vertices hvertices normal ⊂
          polytopeSupportVertices vertices hvertices newNormal := by
  let supportVertices := polytopeSupportVertices vertices hvertices normal
  let origin := (polytopeSupportVertices_nonempty vertices hvertices normal).choose
  have horigin_support : origin ∈ supportVertices :=
    (polytopeSupportVertices_nonempty vertices hvertices normal).choose_spec
  have horigin_vertex : origin ∈ vertices :=
    (mem_polytopeSupportVertices_iff vertices hvertices normal origin).mp
      horigin_support |>.1
  have horigin_normal : ⟪normal, origin⟫ =
      polytopeSupportValue vertices hvertices normal :=
    (mem_polytopeSupportVertices_iff vertices hvertices normal origin).mp
      horigin_support |>.2
  obtain ⟨perturbation, hperturbation_ne, hperturbation_direction,
    hperturbation_point, positiveVertex, hpositiveVertex_mem,
    hpositiveVertex_inner⟩ :=
      exists_positive_orthogonal_perturbation vertices hfull
        (polytopeFacetSupportDirection vertices hvertices normal) hrank point origin
  have hperturbation_support : ∀ vertex ∈ supportVertices,
      ⟪perturbation, vertex - origin⟫ = 0 := by
    intro vertex hvertex
    rw [Submodule.mem_orthogonal'] at hperturbation_direction
    apply hperturbation_direction
    rw [polytopeFacetSupportDirection, vectorSpan_def]
    apply Submodule.subset_span
    exact Set.mem_vsub.mpr ⟨vertex, hvertex, origin, horigin_support, rfl⟩
  let positiveVertices := vertices.filter fun vertex =>
    0 < ⟪perturbation, vertex - origin⟫
  have hpositiveVertices : positiveVertices.Nonempty := by
    exact Finset.filter_nonempty_iff.mpr
      ⟨positiveVertex, hpositiveVertex_mem, hpositiveVertex_inner⟩
  let joiningScale (vertex : E (n + 1)) : ℝ :=
    (polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫) /
      ⟪perturbation, vertex - origin⟫
  obtain ⟨joiningVertex, hjoiningVertex_mem, hjoiningScale_min⟩ :=
    Finset.exists_min_image positiveVertices joiningScale hpositiveVertices
  have hjoiningVertex_vertex : joiningVertex ∈ vertices :=
    (Finset.mem_filter.mp hjoiningVertex_mem).1
  have hjoiningVertex_positive :
      0 < ⟪perturbation, joiningVertex - origin⟫ :=
    (Finset.mem_filter.mp hjoiningVertex_mem).2
  have hjoiningVertex_not_support : joiningVertex ∉ supportVertices := by
    intro hjoining_support
    have hzero := hperturbation_support joiningVertex hjoining_support
    linarith
  have hjoiningVertex_gap :
      0 < polytopeSupportValue vertices hvertices normal -
        ⟪normal, joiningVertex⟫ := by
    have hle := inner_le_polytopeSupportValue_of_mem hvertices normal
      hjoiningVertex_vertex
    have hne : ⟪normal, joiningVertex⟫ ≠
        polytopeSupportValue vertices hvertices normal := by
      intro heq
      apply hjoiningVertex_not_support
      exact (mem_polytopeSupportVertices_iff vertices hvertices normal
        joiningVertex).mpr ⟨hjoiningVertex_vertex, heq⟩
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  let scale := joiningScale joiningVertex
  have hscale_pos : 0 < scale := by
    exact div_pos hjoiningVertex_gap hjoiningVertex_positive
  let newNormal := normal + scale • perturbation
  have hvertex_le_origin : ∀ vertex ∈ vertices,
      ⟪newNormal, vertex⟫ ≤ ⟪newNormal, origin⟫ := by
    intro vertex hvertex
    have hgap_nonnegative : 0 ≤
        polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫ := by
      linarith [inner_le_polytopeSupportValue_of_mem hvertices normal hvertex]
    by_cases hpositive : 0 < ⟪perturbation, vertex - origin⟫
    · have hvertex_positive : vertex ∈ positiveVertices :=
        Finset.mem_filter.mpr ⟨hvertex, hpositive⟩
      have hscale_le : scale ≤ joiningScale vertex := by
        exact hjoiningScale_min vertex hvertex_positive
      have hscaled_le :
          scale * ⟪perturbation, vertex - origin⟫ ≤
            polytopeSupportValue vertices hvertices normal - ⟪normal, vertex⟫ := by
        exact (le_div_iff₀ hpositive).mp hscale_le
      rw [inner_sub_right] at hscaled_le
      simp only [newNormal, inner_add_left, real_inner_smul_left]
      rw [horigin_normal]
      linarith
    · have hnonpositive : ⟪perturbation, vertex - origin⟫ ≤ 0 := le_of_not_gt hpositive
      have hscaled_nonpositive :
          scale * ⟪perturbation, vertex - origin⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hscale_pos.le hnonpositive
      rw [inner_sub_right] at hscaled_nonpositive
      simp only [newNormal, inner_add_left, real_inner_smul_left]
      rw [horigin_normal]
      linarith
  have hjoining_eq_origin :
      ⟪newNormal, joiningVertex⟫ = ⟪newNormal, origin⟫ := by
    have hscale_mul :
        scale * ⟪perturbation, joiningVertex - origin⟫ =
          polytopeSupportValue vertices hvertices normal -
            ⟪normal, joiningVertex⟫ := by
      dsimp only [scale, joiningScale]
      exact div_mul_cancel₀ _ hjoiningVertex_positive.ne'
    rw [inner_sub_right] at hscale_mul
    simp only [newNormal, inner_add_left, real_inner_smul_left]
    rw [horigin_normal]
    linarith
  have hnew_separates : ∀ vertex ∈ vertices,
      ⟪newNormal, vertex⟫ < ⟪newNormal, point⟫ := by
    intro vertex hvertex
    have hpoint_gap : ⟪newNormal, origin⟫ < ⟪newNormal, point⟫ := by
      have hold_gap := hseparates origin horigin_vertex
      rw [inner_sub_right] at hperturbation_point
      simp only [newNormal, inner_add_left, real_inner_smul_left]
      nlinarith
    exact (hvertex_le_origin vertex hvertex).trans_lt hpoint_gap
  refine ⟨newNormal, hnew_separates, Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
  · intro vertex hvertex
    have hvertex_vertex :=
      (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp hvertex |>.1
    have hvertex_perturbation := hperturbation_support vertex hvertex
    apply (mem_polytopeSupportVertices_iff_forall_inner_le vertices hvertices
      newNormal vertex).mpr
    refine ⟨hvertex_vertex, fun other hother => ?_⟩
    have hvertex_eq_origin : ⟪newNormal, vertex⟫ = ⟪newNormal, origin⟫ := by
      have hvertex_normal :=
        (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp
          hvertex |>.2
      rw [inner_sub_right] at hvertex_perturbation
      simp only [newNormal, inner_add_left, real_inner_smul_left]
      rw [hvertex_normal, horigin_normal]
      nlinarith
    rw [hvertex_eq_origin]
    exact hvertex_le_origin other hother
  · intro hequal
    apply hjoiningVertex_not_support
    change joiningVertex ∈ polytopeSupportVertices vertices hvertices normal
    rw [hequal]
    apply (mem_polytopeSupportVertices_iff_forall_inner_le vertices hvertices
      newNormal joiningVertex).mpr
    exact ⟨hjoiningVertex_vertex, fun other hother => by
      rw [hjoining_eq_origin]
      exact hvertex_le_origin other hother⟩

noncomputable def polytopeSeparatingSupportKeys {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (point : E (n + 1)) : Finset (Finset (E (n + 1))) :=
  vertices.powerset.filter fun key =>
    ∃ normal : E (n + 1),
      (∀ vertex ∈ vertices, ⟪normal, vertex⟫ < ⟪normal, point⟫) ∧
        polytopeSupportVertices vertices hvertices normal = key

@[simp] theorem mem_polytopeSeparatingSupportKeys_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (point : E (n + 1)) (key : Finset (E (n + 1))) :
    key ∈ polytopeSeparatingSupportKeys vertices hvertices point ↔
      key ⊆ vertices ∧ ∃ normal : E (n + 1),
        (∀ vertex ∈ vertices, ⟪normal, vertex⟫ < ⟪normal, point⟫) ∧
          polytopeSupportVertices vertices hvertices normal = key := by
  simp [polytopeSeparatingSupportKeys]

theorem polytopeSeparatingSupportKeys_nonempty {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    {point : E (n + 1)} (hpoint : point ∉ polytopeBody vertices hvertices) :
    (polytopeSeparatingSupportKeys vertices hvertices point).Nonempty := by
  obtain ⟨normal, hnormal⟩ :=
    exists_inner_strictSeparatingNormal vertices hvertices hpoint
  refine ⟨polytopeSupportVertices vertices hvertices normal, ?_⟩
  apply (mem_polytopeSeparatingSupportKeys_iff vertices hvertices point _).mpr
  refine ⟨?_, normal, hnormal, rfl⟩
  intro vertex hvertex
  exact (mem_polytopeSupportVertices_iff vertices hvertices normal vertex).mp hvertex |>.1

theorem exists_facetNormal_strictlySeparating_point {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    {point : E (n + 1)} (hpoint : point ∉ polytopeBody vertices hvertices) :
    ∃ normal : E (n + 1), IsPolytopeFacetNormal vertices hvertices normal ∧
      ∀ vertex ∈ vertices, ⟪normal, vertex⟫ < ⟪normal, point⟫ := by
  let keys := polytopeSeparatingSupportKeys vertices hvertices point
  have hkeys : keys.Nonempty :=
    polytopeSeparatingSupportKeys_nonempty vertices hvertices hpoint
  obtain ⟨maximalKey, hmaximalKey, hmaximal⟩ :=
    Finset.exists_max_image keys Finset.card hkeys
  obtain ⟨_, normal, hnormal_separates, hnormal_support⟩ :=
    (mem_polytopeSeparatingSupportKeys_iff vertices hvertices point maximalKey).mp
      hmaximalKey
  have hnormal_ne : normal ≠ 0 := by
    obtain ⟨vertex, hvertex⟩ := hvertices
    intro hzero
    subst normal
    simpa using hnormal_separates vertex hvertex
  let direction := polytopeFacetSupportDirection vertices hvertices normal
  have hdirection_ne_top : direction ≠ ⊤ := by
    intro htop
    have hnormal_mem_direction : normal ∈ direction := by
      rw [htop]
      exact Submodule.mem_top
    have hnormal_mem_orthogonal : normal ∈ directionᗮ :=
      polytopeFacetNormal_mem_supportDirection_orthogonal vertices hvertices normal
    rw [Submodule.mem_orthogonal'] at hnormal_mem_orthogonal
    have hinner := hnormal_mem_orthogonal normal hnormal_mem_direction
    exact hnormal_ne (inner_self_eq_zero.mp hinner)
  have hdirection_rank_le : Module.finrank ℝ direction ≤ n := by
    have hstrict : direction < ⊤ := lt_top_iff_ne_top.mpr hdirection_ne_top
    have hrank := Submodule.finrank_lt_finrank_of_lt hstrict
    rw [finrank_top, finrank_euclideanSpace_fin] at hrank
    omega
  have hdirection_rank : Module.finrank ℝ direction = n := by
    apply le_antisymm hdirection_rank_le
    by_contra hrank_not_ge
    have hrank_lt : Module.finrank ℝ direction < n := by omega
    obtain ⟨newNormal, hnew_separates, hsupport_strict⟩ :=
      exists_strictly_larger_separating_support vertices hvertices hfull point normal
        hnormal_separates hrank_lt
    have hnew_key : polytopeSupportVertices vertices hvertices newNormal ∈ keys := by
      apply (mem_polytopeSeparatingSupportKeys_iff vertices hvertices point _).mpr
      refine ⟨?_, newNormal, hnew_separates, rfl⟩
      intro vertex hvertex
      exact (mem_polytopeSupportVertices_iff vertices hvertices newNormal vertex).mp
        hvertex |>.1
    have hcard_lt : maximalKey.card <
        (polytopeSupportVertices vertices hvertices newNormal).card := by
      rw [← hnormal_support]
      exact Finset.card_lt_card hsupport_strict
    have hcard_le := hmaximal _ hnew_key
    exact (not_lt_of_ge hcard_le) hcard_lt
  exact ⟨normal, ⟨hnormal_ne, hdirection_rank⟩, hnormal_separates⟩

theorem mem_polytopeBody_iff_forall_facetNormals {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (point : E (n + 1)) :
    point ∈ polytopeBody vertices hvertices ↔
      ∀ normal ∈ polytopeFacetNormals vertices hvertices,
        ⟪normal, point⟫ ≤ polytopeSupportValue vertices hvertices normal := by
  constructor
  · intro hpoint normal _
    exact inner_le_polytopeSupportValue_of_mem_polytopeBody
      vertices hvertices normal hpoint
  · intro hfacets
    by_contra hpoint
    obtain ⟨normal, hnormal_facet, hnormal_separates⟩ :=
      exists_facetNormal_strictlySeparating_point vertices hvertices hfull hpoint
    obtain ⟨storedNormal, hstored, scale, hscale, hscale_normal, _⟩ :=
      exists_facetNormal_pos_smul_eq_of_isPolytopeFacetNormal
        vertices hvertices normal hnormal_facet
    let supportVertex :=
      (polytopeSupportVertices_nonempty vertices hvertices storedNormal).choose
    have hsupportVertex :=
      (polytopeSupportVertices_nonempty vertices hvertices storedNormal).choose_spec
    have hsupportVertex_mem : supportVertex ∈ vertices :=
      (mem_polytopeSupportVertices_iff vertices hvertices storedNormal
        supportVertex).mp hsupportVertex |>.1
    have hsupportVertex_eq : ⟪storedNormal, supportVertex⟫ =
        polytopeSupportValue vertices hvertices storedNormal :=
      (mem_polytopeSupportVertices_iff vertices hvertices storedNormal
        supportVertex).mp hsupportVertex |>.2
    have hstrict := hnormal_separates supportVertex hsupportVertex_mem
    rw [← hscale_normal] at hstrict
    simp only [real_inner_smul_left] at hstrict
    have hstored_strict : polytopeSupportValue vertices hvertices storedNormal <
        ⟪storedNormal, point⟫ := by
      rw [← hsupportVertex_eq]
      nlinarith
    exact (not_lt_of_ge (hfacets storedNormal hstored)) hstored_strict

theorem mem_segmentSweep_polytopeBody_iff_base_or_visibleFacet {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment point : E (n + 1)) :
    point ∈ segmentSweep (polytopeBody vertices hvertices) segment ↔
      point ∈ polytopeBody vertices hvertices ∨
        ∃ normal ∈ polytopeVisibleFacetNormals vertices hvertices segment,
          point ∈ segmentSweep
            (polytopeExposedFace vertices hvertices normal) segment := by
  constructor
  · intro hpoint
    by_cases hpoint_base : point ∈ polytopeBody vertices hvertices
    · exact Or.inl hpoint_base
    · right
      obtain ⟨basePoint, hbasePoint, parameter, hparameter, hpoint_eq⟩ :=
        (mem_segmentSweep_iff (polytopeBody vertices hvertices) segment point).mp hpoint
      have hnot_facets : ¬ ∀ normal ∈ polytopeFacetNormals vertices hvertices,
          ⟪normal, point⟫ ≤ polytopeSupportValue vertices hvertices normal := by
        intro hfacets
        exact hpoint_base
          ((mem_polytopeBody_iff_forall_facetNormals vertices hvertices hfull point).mpr
            hfacets)
      push Not at hnot_facets
      obtain ⟨violatingNormal, hviolating_facet, hviolating⟩ := hnot_facets
      have hbasePoint_le : ⟪violatingNormal, basePoint⟫ ≤
          polytopeSupportValue vertices hvertices violatingNormal :=
        inner_le_polytopeSupportValue_of_mem_polytopeBody
          vertices hvertices violatingNormal hbasePoint
      have hviolating_product :
          0 < parameter * ⟪violatingNormal, segment⟫ := by
        rw [hpoint_eq, inner_add_right, inner_smul_right] at hviolating
        linarith
      have hviolating_visible : 0 < ⟪violatingNormal, segment⟫ :=
        pos_of_mul_pos_right hviolating_product hparameter.1
      have hvisible_nonempty :
          (polytopeVisibleFacetNormals vertices hvertices segment).Nonempty := by
        exact ⟨violatingNormal,
          (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
            violatingNormal).mpr ⟨hviolating_facet, hviolating_visible⟩⟩
      let exitTime (normal : E (n + 1)) : ℝ :=
        (polytopeSupportValue vertices hvertices normal -
          ⟪normal, basePoint⟫) / ⟪normal, segment⟫
      obtain ⟨firstNormal, hfirst_visible, hfirst_minimal⟩ :=
        Finset.exists_min_image
          (polytopeVisibleFacetNormals vertices hvertices segment) exitTime
          hvisible_nonempty
      have hfirst_facet : firstNormal ∈ polytopeFacetNormals vertices hvertices :=
        (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
          firstNormal).mp hfirst_visible |>.1
      have hfirst_positive : 0 < ⟪firstNormal, segment⟫ :=
        (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
          firstNormal).mp hfirst_visible |>.2
      have hfirst_gap_nonnegative : 0 ≤
          polytopeSupportValue vertices hvertices firstNormal -
            ⟪firstNormal, basePoint⟫ := by
        linarith [inner_le_polytopeSupportValue_of_mem_polytopeBody
          vertices hvertices firstNormal hbasePoint]
      let firstTime := exitTime firstNormal
      have hfirstTime_nonnegative : 0 ≤ firstTime :=
        div_nonneg hfirst_gap_nonnegative hfirst_positive.le
      have hviolating_exit_lt : exitTime violatingNormal < parameter := by
        have hviolation := hviolating
        rw [hpoint_eq, inner_add_right, inner_smul_right] at hviolation
        apply (div_lt_iff₀ hviolating_visible).mpr
        linarith
      have hfirstTime_lt : firstTime < parameter :=
        (hfirst_minimal violatingNormal
          ((mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
            violatingNormal).mpr ⟨hviolating_facet, hviolating_visible⟩)).trans_lt
          hviolating_exit_lt
      let facePoint := basePoint + firstTime • segment
      have hfacePoint_facets : ∀ normal ∈ polytopeFacetNormals vertices hvertices,
          ⟪normal, facePoint⟫ ≤
            polytopeSupportValue vertices hvertices normal := by
        intro normal hnormal
        have hnormal_gap_nonnegative : 0 ≤
            polytopeSupportValue vertices hvertices normal -
              ⟪normal, basePoint⟫ := by
          linarith [inner_le_polytopeSupportValue_of_mem_polytopeBody
            vertices hvertices normal hbasePoint]
        by_cases hnormal_positive : 0 < ⟪normal, segment⟫
        · have hnormal_visible : normal ∈
              polytopeVisibleFacetNormals vertices hvertices segment :=
            (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mpr
              ⟨hnormal, hnormal_positive⟩
          have htime_le := hfirst_minimal normal hnormal_visible
          have hscaled_le : firstTime * ⟪normal, segment⟫ ≤
              polytopeSupportValue vertices hvertices normal -
                ⟪normal, basePoint⟫ :=
            (le_div_iff₀ hnormal_positive).mp htime_le
          dsimp only [facePoint]
          rw [inner_add_right, inner_smul_right]
          linarith
        · have hnormal_nonpositive : ⟪normal, segment⟫ ≤ 0 :=
            le_of_not_gt hnormal_positive
          have hscaled_nonpositive : firstTime * ⟪normal, segment⟫ ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hfirstTime_nonnegative
              hnormal_nonpositive
          dsimp only [facePoint]
          rw [inner_add_right, inner_smul_right]
          linarith
      have hfacePoint_base : facePoint ∈ polytopeBody vertices hvertices :=
        (mem_polytopeBody_iff_forall_facetNormals vertices hvertices hfull
          facePoint).mpr hfacePoint_facets
      have hfirstTime_mul : firstTime * ⟪firstNormal, segment⟫ =
          polytopeSupportValue vertices hvertices firstNormal -
            ⟪firstNormal, basePoint⟫ := by
        dsimp only [firstTime, exitTime]
        exact div_mul_cancel₀ _ hfirst_positive.ne'
      have hfacePoint_inner : ⟪firstNormal, facePoint⟫ =
          polytopeSupportValue vertices hvertices firstNormal := by
        dsimp only [facePoint]
        rw [inner_add_right, inner_smul_right]
        linarith
      have hfacePoint_face : facePoint ∈
          polytopeExposedFace vertices hvertices firstNormal :=
        mem_polytopeExposedFace_of_mem_polytopeBody_of_inner_eq
          vertices hvertices firstNormal hfacePoint_base hfacePoint_inner
      refine ⟨firstNormal, hfirst_visible, ?_⟩
      apply (mem_segmentSweep_iff
        (polytopeExposedFace vertices hvertices firstNormal) segment point).mpr
      refine ⟨facePoint, hfacePoint_face, parameter - firstTime, ?_, ?_⟩
      · exact ⟨sub_nonneg.mpr hfirstTime_lt.le,
          (sub_le_self parameter hfirstTime_nonnegative).trans hparameter.2⟩
      · rw [hpoint_eq]
        dsimp only [facePoint]
        module
  · rintro (hpoint | ⟨normal, hnormal, hpoint⟩)
    · apply (mem_segmentSweep_iff (polytopeBody vertices hvertices) segment point).mpr
      exact ⟨point, hpoint, 0, by simp, by simp⟩
    · obtain ⟨facePoint, hfacePoint, parameter, hparameter, rfl⟩ :=
        (mem_segmentSweep_iff
          (polytopeExposedFace vertices hvertices normal) segment point).mp hpoint
      apply (mem_segmentSweep_iff (polytopeBody vertices hvertices) segment _).mpr
      exact ⟨facePoint,
        polytopeExposedFace_subset_polytopeBody vertices hvertices normal hfacePoint,
        parameter, hparameter, rfl⟩

theorem mem_polytopeCanonicalVisibleFacetFringe_iff {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (body : ConvexBody (E (n + 1))) :
    body ∈ polytopeCanonicalVisibleFacetFringe vertices hvertices segment ↔
      ∃ key ∈ polytopeVisibleFacetKeys vertices hvertices segment,
        body = segmentSweep
          (polytopeExposedFace vertices hvertices
            (polytopeVisibleFacetNormalForKey vertices hvertices segment key)) segment := by
  simp [polytopeCanonicalVisibleFacetFringe, eq_comm]

theorem mem_segmentSweep_polytopeBody_iff_base_or_canonicalVisibleFacet {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment point : E (n + 1)) :
    point ∈ segmentSweep (polytopeBody vertices hvertices) segment ↔
      point ∈ polytopeBody vertices hvertices ∨
        ∃ body ∈ polytopeCanonicalVisibleFacetFringe vertices hvertices segment,
          point ∈ body := by
  rw [mem_segmentSweep_polytopeBody_iff_base_or_visibleFacet
    vertices hvertices hfull segment point]
  constructor
  · rintro (hbase | ⟨normal, hnormal, hpoint⟩)
    · exact Or.inl hbase
    · right
      let key := polytopeSupportVertices vertices hvertices normal
      let canonicalNormal :=
        polytopeVisibleFacetNormalForKey vertices hvertices segment key
      let body := segmentSweep
        (polytopeExposedFace vertices hvertices canonicalNormal) segment
      have hkey : key ∈ polytopeVisibleFacetKeys vertices hvertices segment :=
        (mem_polytopeVisibleFacetKeys_iff vertices hvertices segment key).mpr
          ⟨normal, hnormal, rfl⟩
      have hbody : body ∈
          polytopeCanonicalVisibleFacetFringe vertices hvertices segment :=
        (mem_polytopeCanonicalVisibleFacetFringe_iff vertices hvertices segment body).mpr
          ⟨key, hkey, rfl⟩
      refine ⟨body, hbody, ?_⟩
      rw [show body = segmentSweep
        (polytopeExposedFace vertices hvertices normal) segment by
        exact (segmentSweep_polytopeExposedFace_eq_visibleFacetNormalForKey
          vertices hvertices segment normal hnormal).symm]
      exact hpoint
  · rintro (hbase | ⟨body, hbody, hpoint⟩)
    · exact Or.inl hbase
    · right
      obtain ⟨key, hkey, rfl⟩ :=
        (mem_polytopeCanonicalVisibleFacetFringe_iff vertices hvertices segment body).mp
          hbody
      let normal := polytopeVisibleFacetNormalForKey vertices hvertices segment key
      exact ⟨normal,
        polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hkey, hpoint⟩

theorem inner_le_supportValue_of_mem_polytopeBody {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (normal : E n) {point : E n} (hpoint : point ∈ polytopeBody vertices hvertices) :
    ⟪normal, point⟫ ≤ polytopeSupportValue vertices hvertices normal :=
  inner_le_polytopeSupportValue_of_mem_polytopeBody
    vertices hvertices normal hpoint

theorem supportValue_le_inner_of_mem_visibleFacetPrism {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (segment normal : E n) (hvisible : 0 < ⟪normal, segment⟫)
    {point : E n}
    (hpoint : point ∈
      segmentSweep (polytopeExposedFace vertices hvertices normal) segment) :
    polytopeSupportValue vertices hvertices normal ≤ ⟪normal, point⟫ := by
  obtain ⟨facePoint, hfacePoint, parameter, hparameter, rfl⟩ :=
    (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices normal) segment point).mp hpoint
  have hface := polytopeExposedFace_inner_eq
    vertices hvertices normal hfacePoint
  rw [inner_add_right, inner_smul_right, hface]
  exact le_add_of_nonneg_right (mul_nonneg hparameter.1 hvisible.le)

theorem visibleFacetPrism_affineSpan_eq_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1))
    (hnormal : normal ∈ polytopeVisibleFacetNormals vertices hvertices segment) :
    affineSpan ℝ
      (segmentSweep (polytopeExposedFace vertices hvertices normal) segment :
        Set (E (n + 1))) = ⊤ := by
  let direction := polytopeFacetSupportDirection vertices hvertices normal
  let prism := segmentSweep (polytopeExposedFace vertices hvertices normal) segment
  have hfacet : IsPolytopeFacetNormal vertices hvertices normal :=
    (mem_polytopeFacetNormals_iff vertices hvertices normal).mp
      ((mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp
        hnormal |>.1) |>.2
  have hvisible : 0 < ⟪normal, segment⟫ :=
    (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp
      hnormal |>.2
  have hdirection_le : direction ≤ vectorSpan ℝ (prism : Set (E (n + 1))) := by
    dsimp only [direction]
    rw [polytopeFacetSupportDirection]
    apply vectorSpan_mono ℝ
    intro vertex hvertex
    apply (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices normal) segment vertex).mpr
    refine ⟨vertex, ?_, 0, by simp, by simp⟩
    exact vertex_mem_polytopeBody
      (polytopeSupportVertices_nonempty vertices hvertices normal) hvertex
  let origin := (polytopeSupportVertices_nonempty vertices hvertices normal).choose
  have horigin_support :=
    (polytopeSupportVertices_nonempty vertices hvertices normal).choose_spec
  have horigin_face : origin ∈ polytopeExposedFace vertices hvertices normal :=
    vertex_mem_polytopeBody
      (polytopeSupportVertices_nonempty vertices hvertices normal) horigin_support
  have horigin_prism : origin ∈ prism := by
    apply (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices normal) segment origin).mpr
    exact ⟨origin, horigin_face, 0, by simp, by simp⟩
  have htranslated_prism : origin + segment ∈ prism := by
    apply (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices normal) segment (origin + segment)).mpr
    exact ⟨origin, horigin_face, 1, by simp, by simp⟩
  have hsegment_span : segment ∈ vectorSpan ℝ (prism : Set (E (n + 1))) := by
    rw [vectorSpan_def]
    apply Submodule.subset_span
    exact Set.mem_vsub.mpr
      ⟨origin + segment, htranslated_prism, origin, horigin_prism, by simp⟩
  have hsegment_not_direction : segment ∉ direction := by
    intro hsegment
    have horthogonal :=
      polytopeFacetNormal_mem_supportDirection_orthogonal vertices hvertices normal
    rw [Submodule.mem_orthogonal'] at horthogonal
    have hzero := horthogonal segment hsegment
    linarith
  have hdirection_lt : direction < vectorSpan ℝ (prism : Set (E (n + 1))) := by
    exact lt_of_le_of_ne hdirection_le fun heq =>
      hsegment_not_direction (heq ▸ hsegment_span)
  have hfinrank_gt : n < Module.finrank ℝ
      (vectorSpan ℝ (prism : Set (E (n + 1)))) := by
    have hstrict := Submodule.finrank_lt_finrank_of_lt hdirection_lt
    rw [show Module.finrank ℝ direction = n by exact hfacet.2] at hstrict
    exact hstrict
  have hfinrank_eq : Module.finrank ℝ
      (vectorSpan ℝ (prism : Set (E (n + 1)))) = n + 1 := by
    have hle := Submodule.finrank_mono
      (show vectorSpan ℝ (prism : Set (E (n + 1))) ≤ ⊤ from le_top)
    rw [finrank_top, finrank_euclideanSpace_fin] at hle
    omega
  have hdirection_top : vectorSpan ℝ (prism : Set (E (n + 1))) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [hfinrank_eq, finrank_euclideanSpace_fin])
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty
    ((affineSpan_nonempty ℝ).mpr prism.nonempty)).mp
  rw [direction_affineSpan]
  exact hdirection_top

noncomputable def visibleFacetPairSeparatorNormal {n : ℕ}
    (segment firstNormal secondNormal : E n) : E n :=
  ⟪secondNormal, segment⟫ • firstNormal -
    ⟪firstNormal, segment⟫ • secondNormal

noncomputable def visibleFacetPairSeparatorLevel {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (segment firstNormal secondNormal : E n) : ℝ :=
  ⟪secondNormal, segment⟫ *
      polytopeSupportValue vertices hvertices firstNormal -
    ⟪firstNormal, segment⟫ *
      polytopeSupportValue vertices hvertices secondNormal

theorem inner_visibleFacetPairSeparatorNormal_segment {n : ℕ}
    (segment firstNormal secondNormal : E n) :
    ⟪visibleFacetPairSeparatorNormal segment firstNormal secondNormal, segment⟫ = 0 := by
  simp only [visibleFacetPairSeparatorNormal, inner_sub_left, real_inner_smul_left]
  ring

theorem visibleFacetPairSeparatorNormal_ne_zero {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (segment firstNormal secondNormal : E n)
    (hfirst_visible : 0 < ⟪firstNormal, segment⟫)
    (hsecond_visible : 0 < ⟪secondNormal, segment⟫)
    (hkeys : polytopeSupportVertices vertices hvertices firstNormal ≠
      polytopeSupportVertices vertices hvertices secondNormal) :
    visibleFacetPairSeparatorNormal segment firstNormal secondNormal ≠ 0 := by
  intro hzero
  have hscaled : ⟪secondNormal, segment⟫ • firstNormal =
      ⟪firstNormal, segment⟫ • secondNormal := sub_eq_zero.mp hzero
  have hnormal_eq : firstNormal =
      (⟪firstNormal, segment⟫ / ⟪secondNormal, segment⟫) • secondNormal := by
    have hscaled' := congrArg
      (fun vector : E n => ⟪secondNormal, segment⟫⁻¹ • vector) hscaled
    simpa [smul_smul, hsecond_visible.ne', div_eq_mul_inv, mul_comm] using hscaled'
  apply hkeys
  rw [hnormal_eq]
  exact polytopeSupportVertices_pos_smul vertices hvertices secondNormal
    (div_pos hfirst_visible hsecond_visible)

theorem visibleFacetPairSeparator_le_of_mem_firstPrism {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (segment firstNormal secondNormal : E n)
    (hfirst_visible : 0 < ⟪firstNormal, segment⟫)
    (_hsecond_visible : 0 < ⟪secondNormal, segment⟫)
    {point : E n}
    (hpoint : point ∈
      segmentSweep (polytopeExposedFace vertices hvertices firstNormal) segment) :
    visibleFacetPairSeparatorLevel vertices hvertices segment firstNormal secondNormal ≤
      ⟪visibleFacetPairSeparatorNormal segment firstNormal secondNormal, point⟫ := by
  obtain ⟨facePoint, hfacePoint, parameter, hparameter, rfl⟩ :=
    (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices firstNormal) segment point).mp hpoint
  have hfirst_eq := polytopeExposedFace_inner_eq
    vertices hvertices firstNormal hfacePoint
  have hsecond_le := inner_le_polytopeSupportValue_of_mem_polytopeBody
    vertices hvertices secondNormal
      (polytopeExposedFace_subset_polytopeBody
        vertices hvertices firstNormal hfacePoint)
  rw [inner_add_right, inner_smul_right,
    inner_visibleFacetPairSeparatorNormal_segment, mul_zero, add_zero]
  simp only [visibleFacetPairSeparatorNormal, visibleFacetPairSeparatorLevel,
    inner_sub_left, real_inner_smul_left]
  rw [hfirst_eq]
  nlinarith

theorem visibleFacetPairSeparator_ge_of_mem_secondPrism {n : ℕ}
    (vertices : Finset (E n)) (hvertices : vertices.Nonempty)
    (segment firstNormal secondNormal : E n)
    (_hfirst_visible : 0 < ⟪firstNormal, segment⟫)
    (hsecond_visible : 0 < ⟪secondNormal, segment⟫)
    {point : E n}
    (hpoint : point ∈
      segmentSweep (polytopeExposedFace vertices hvertices secondNormal) segment) :
    ⟪visibleFacetPairSeparatorNormal segment firstNormal secondNormal, point⟫ ≤
      visibleFacetPairSeparatorLevel vertices hvertices segment firstNormal secondNormal := by
  obtain ⟨facePoint, hfacePoint, parameter, hparameter, rfl⟩ :=
    (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices secondNormal) segment point).mp hpoint
  have hsecond_eq := polytopeExposedFace_inner_eq
    vertices hvertices secondNormal hfacePoint
  have hfirst_le := inner_le_polytopeSupportValue_of_mem_polytopeBody
    vertices hvertices firstNormal
      (polytopeExposedFace_subset_polytopeBody
        vertices hvertices secondNormal hfacePoint)
  rw [inner_add_right, inner_smul_right,
    inner_visibleFacetPairSeparatorNormal_segment, mul_zero, add_zero]
  simp only [visibleFacetPairSeparatorNormal, visibleFacetPairSeparatorLevel,
    inner_sub_left, real_inner_smul_left]
  rw [hsecond_eq]
  nlinarith

theorem base_inter_visibleFacetPrism_affineSpan_ne_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1))
    (hnormal : normal ∈ polytopeVisibleFacetNormals vertices hvertices segment) :
    affineSpan ℝ
      ((polytopeBody vertices hvertices : Set (E (n + 1))) ∩
        (segmentSweep (polytopeExposedFace vertices hvertices normal) segment :
          Set (E (n + 1)))) ≠ ⊤ := by
  let separator : InnerHyperplane (n + 1) :=
    ⟨normal, polytopeSupportValue vertices hvertices normal⟩
  have hnormal_ne := polytopeVisibleFacetNormals_ne_zero hnormal
  have hvisible :=
    (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp
      hnormal |>.2
  have hsubset :
      (polytopeBody vertices hvertices : Set (E (n + 1))) ∩
          (segmentSweep (polytopeExposedFace vertices hvertices normal) segment :
            Set (E (n + 1))) ⊆ separator.affineSubspace := by
    rintro point ⟨hbase, hprism⟩
    apply (separator.mem_affineSubspace_iff hnormal_ne point).mpr
    apply le_antisymm
    · exact inner_le_supportValue_of_mem_polytopeBody
        vertices hvertices normal hbase
    · exact supportValue_le_inner_of_mem_visibleFacetPrism
        vertices hvertices segment normal hvisible hprism
  have hle := affineSpan_le.mpr hsubset
  intro htop
  apply separator.affineSubspace_ne_top hnormal_ne
  apply top_unique
  rw [← htop]
  exact hle

theorem polytopeBody_inter_visibleFacetPrism_eq_exposedFace {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment normal : E (n + 1))
    (hnormal : normal ∈ polytopeVisibleFacetNormals vertices hvertices segment) :
    (polytopeBody vertices hvertices : Set (E (n + 1))) ∩
        (segmentSweep (polytopeExposedFace vertices hvertices normal) segment :
          Set (E (n + 1))) =
      (polytopeExposedFace vertices hvertices normal : Set (E (n + 1))) := by
  ext point
  constructor
  · rintro ⟨hbase, hprism⟩
    obtain ⟨facePoint, hfacePoint, parameter, hparameter, hpoint⟩ :=
      (mem_segmentSweep_iff
        (polytopeExposedFace vertices hvertices normal) segment point).mp hprism
    have hvisible :=
      (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp
        hnormal |>.2
    have hbase_le := inner_le_polytopeSupportValue_of_mem_polytopeBody
      vertices hvertices normal hbase
    have hface_eq := polytopeExposedFace_inner_eq
      vertices hvertices normal hfacePoint
    have hparameter_zero : parameter = 0 := by
      rw [hpoint, inner_add_right, inner_smul_right, hface_eq] at hbase_le
      have hmul_le : parameter * ⟪normal, segment⟫ ≤ 0 := by linarith
      have hmul_nonnegative : 0 ≤ parameter * ⟪normal, segment⟫ :=
        mul_nonneg hparameter.1 hvisible.le
      rcases mul_eq_zero.mp (le_antisymm hmul_le hmul_nonnegative) with hzero | hzero
      · exact hzero
      · exact (hvisible.ne' hzero).elim
    rw [hpoint, hparameter_zero, zero_smul, add_zero]
    exact hfacePoint
  · intro hface
    refine ⟨polytopeExposedFace_subset_polytopeBody
      vertices hvertices normal hface, ?_⟩
    apply (mem_segmentSweep_iff
      (polytopeExposedFace vertices hvertices normal) segment point).mpr
    exact ⟨point, hface, 0, by simp, by simp⟩

theorem distinct_visibleFacetPrisms_affineSpan_ne_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment firstNormal secondNormal : E (n + 1))
    (hfirst : firstNormal ∈ polytopeVisibleFacetNormals vertices hvertices segment)
    (hsecond : secondNormal ∈ polytopeVisibleFacetNormals vertices hvertices segment)
    (hkeys : polytopeSupportVertices vertices hvertices firstNormal ≠
      polytopeSupportVertices vertices hvertices secondNormal) :
    affineSpan ℝ
      ((segmentSweep (polytopeExposedFace vertices hvertices firstNormal) segment :
          Set (E (n + 1))) ∩
        (segmentSweep (polytopeExposedFace vertices hvertices secondNormal) segment :
          Set (E (n + 1)))) ≠ ⊤ := by
  have hfirst_visible :=
    (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment firstNormal).mp
      hfirst |>.2
  have hsecond_visible :=
    (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment secondNormal).mp
      hsecond |>.2
  let separator : InnerHyperplane (n + 1) :=
    ⟨visibleFacetPairSeparatorNormal segment firstNormal secondNormal,
      visibleFacetPairSeparatorLevel vertices hvertices segment firstNormal secondNormal⟩
  have hseparator_ne : separator.normal ≠ 0 :=
    visibleFacetPairSeparatorNormal_ne_zero vertices hvertices segment
      firstNormal secondNormal hfirst_visible hsecond_visible hkeys
  have hsubset :
      (segmentSweep (polytopeExposedFace vertices hvertices firstNormal) segment :
          Set (E (n + 1))) ∩
        (segmentSweep (polytopeExposedFace vertices hvertices secondNormal) segment :
          Set (E (n + 1))) ⊆ separator.affineSubspace := by
    rintro point ⟨hfirstPoint, hsecondPoint⟩
    apply (separator.mem_affineSubspace_iff hseparator_ne point).mpr
    apply le_antisymm
    · exact visibleFacetPairSeparator_ge_of_mem_secondPrism
        vertices hvertices segment firstNormal secondNormal hfirst_visible
          hsecond_visible hsecondPoint
    · exact visibleFacetPairSeparator_le_of_mem_firstPrism
        vertices hvertices segment firstNormal secondNormal hfirst_visible
          hsecond_visible hfirstPoint
  have hle := affineSpan_le.mpr hsubset
  intro htop
  apply separator.affineSubspace_ne_top hseparator_ne
  apply top_unique
  rw [← htop]
  exact hle

theorem distinct_visibleFacetPrisms_interior_disjoint {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment firstNormal secondNormal : E (n + 1))
    (hfirst : firstNormal ∈ polytopeVisibleFacetNormals vertices hvertices segment)
    (hsecond : secondNormal ∈ polytopeVisibleFacetNormals vertices hvertices segment)
    (hkeys : polytopeSupportVertices vertices hvertices firstNormal ≠
      polytopeSupportVertices vertices hvertices secondNormal) :
    Disjoint
      (interior (segmentSweep
        (polytopeExposedFace vertices hvertices firstNormal) segment :
          Set (E (n + 1))))
      (interior (segmentSweep
        (polytopeExposedFace vertices hvertices secondNormal) segment :
          Set (E (n + 1)))) := by
  rw [Set.disjoint_left]
  intro point hfirstInterior hsecondInterior
  let firstPrism := segmentSweep
    (polytopeExposedFace vertices hvertices firstNormal) segment
  let secondPrism := segmentSweep
    (polytopeExposedFace vertices hvertices secondNormal) segment
  have hpointInterior : point ∈ interior
      ((firstPrism : Set (E (n + 1))) ∩ (secondPrism : Set (E (n + 1)))) := by
    rw [interior_inter]
    exact ⟨hfirstInterior, hsecondInterior⟩
  have hinterior_nonempty : (interior
      ((firstPrism : Set (E (n + 1))) ∩
        (secondPrism : Set (E (n + 1))))).Nonempty :=
    ⟨point, hpointInterior⟩
  have hspan_top : affineSpan ℝ
      ((firstPrism : Set (E (n + 1))) ∩
        (secondPrism : Set (E (n + 1)))) = ⊤ :=
    ((firstPrism.convex.inter secondPrism.convex).interior_nonempty_iff_affineSpan_eq_top).mp
      hinterior_nonempty
  exact (distinct_visibleFacetPrisms_affineSpan_ne_top vertices hvertices segment
    firstNormal secondNormal hfirst hsecond hkeys) hspan_top

theorem distinct_canonicalVisibleFacetPrisms_affineSpan_ne_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1))
    {firstKey secondKey : Finset (E (n + 1))}
    (hfirstKey : firstKey ∈ polytopeVisibleFacetKeys vertices hvertices segment)
    (hsecondKey : secondKey ∈ polytopeVisibleFacetKeys vertices hvertices segment)
    (hkeys : firstKey ≠ secondKey) :
    let firstNormal :=
      polytopeVisibleFacetNormalForKey vertices hvertices segment firstKey
    let secondNormal :=
      polytopeVisibleFacetNormalForKey vertices hvertices segment secondKey
    affineSpan ℝ
      ((segmentSweep (polytopeExposedFace vertices hvertices firstNormal) segment :
          Set (E (n + 1))) ∩
        (segmentSweep (polytopeExposedFace vertices hvertices secondNormal) segment :
          Set (E (n + 1)))) ≠ ⊤ := by
  dsimp only
  apply distinct_visibleFacetPrisms_affineSpan_ne_top vertices hvertices segment
  · exact polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hfirstKey
  · exact polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hsecondKey
  · rw [polytopeSupportVertices_visibleFacetNormalForKey vertices hvertices segment hfirstKey,
      polytopeSupportVertices_visibleFacetNormalForKey vertices hvertices segment hsecondKey]
    exact hkeys

noncomputable def canonicalVisibleFacetBaseSeparator {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (key : Finset (E (n + 1))) :
    InnerHyperplane (n + 1) :=
  let normal := polytopeVisibleFacetNormalForKey vertices hvertices segment key
  ⟨normal, polytopeSupportValue vertices hvertices normal⟩

noncomputable def canonicalVisibleFacetPairSeparator {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (firstKey secondKey : Finset (E (n + 1))) :
    InnerHyperplane (n + 1) :=
  let firstNormal :=
    polytopeVisibleFacetNormalForKey vertices hvertices segment firstKey
  let secondNormal :=
    polytopeVisibleFacetNormalForKey vertices hvertices segment secondKey
  ⟨visibleFacetPairSeparatorNormal segment firstNormal secondNormal,
    visibleFacetPairSeparatorLevel vertices hvertices segment firstNormal secondNormal⟩

noncomputable def polytopeSweepArrangement {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (InnerHyperplane (n + 1)) :=
  let keys := polytopeVisibleFacetKeys vertices hvertices segment
  keys.toList.map (canonicalVisibleFacetBaseSeparator vertices hvertices segment) ++
    keys.toList.flatMap fun firstKey =>
      (keys.erase firstKey).toList.map fun secondKey =>
        canonicalVisibleFacetPairSeparator vertices hvertices segment
          firstKey secondKey

theorem polytopeSweepArrangement_normal_ne_zero {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (hyperplane : InnerHyperplane (n + 1))
    (hhyperplane : hyperplane ∈
      polytopeSweepArrangement vertices hvertices segment) :
    hyperplane.normal ≠ 0 := by
  let keys := polytopeVisibleFacetKeys vertices hvertices segment
  rw [polytopeSweepArrangement] at hhyperplane
  rcases List.mem_append.mp hhyperplane with hbase | hpair
  · rcases List.mem_map.mp hbase with ⟨key, hkey_list, rfl⟩
    have hkey : key ∈ keys := by simpa [keys] using hkey_list
    exact polytopeVisibleFacetNormals_ne_zero
      (polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hkey)
  · rcases List.mem_flatMap.mp hpair with ⟨firstKey, hfirst_list, hpair⟩
    rcases List.mem_map.mp hpair with ⟨secondKey, hsecond_erase, rfl⟩
    have hfirst : firstKey ∈ keys := by simpa [keys] using hfirst_list
    have hsecond_erase' : secondKey ∈ keys.erase firstKey := by
      simpa [keys] using hsecond_erase
    have hsecond : secondKey ∈ keys := (Finset.mem_erase.mp hsecond_erase').2
    have hkeys : firstKey ≠ secondKey := by
      exact fun heq => (Finset.mem_erase.mp hsecond_erase').1 heq.symm
    let firstNormal :=
      polytopeVisibleFacetNormalForKey vertices hvertices segment firstKey
    let secondNormal :=
      polytopeVisibleFacetNormalForKey vertices hvertices segment secondKey
    have hfirst_mem : firstNormal ∈
        polytopeVisibleFacetNormals vertices hvertices segment :=
      polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hfirst
    have hsecond_mem : secondNormal ∈
        polytopeVisibleFacetNormals vertices hvertices segment :=
      polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hsecond
    apply visibleFacetPairSeparatorNormal_ne_zero vertices hvertices segment
      firstNormal secondNormal
    · exact (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
        firstNormal).mp hfirst_mem |>.2
    · exact (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
        secondNormal).mp hsecond_mem |>.2
    · rw [polytopeSupportVertices_visibleFacetNormalForKey
          vertices hvertices segment hfirst,
        polytopeSupportVertices_visibleFacetNormalForKey
          vertices hvertices segment hsecond]
      exact hkeys

theorem convexBody_subset_of_interior_subset {n : ℕ}
    (source target : ConvexBody (E n))
    (hsource : affineSpan ℝ (source : Set (E n)) = ⊤)
    (hinterior : interior (source : Set (E n)) ⊆ target) :
    (source : Set (E n)) ⊆ target := by
  have hinterior_nonempty : (interior (source : Set (E n))).Nonempty :=
    source.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hsource
  have hclosure : closure (interior (source : Set (E n))) = source := by
    rw [source.convex.closure_interior_eq_closure_of_nonempty_interior
      hinterior_nonempty, source.isClosed.closure_eq]
  rw [← hclosure]
  exact target.isClosed.closure_subset_iff.mpr hinterior

theorem labeledPolytopeSweepArrangementLeaf_has_owner {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) (leaf : LabeledArrangementLeaf (n + 1))
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves
      (segmentSweep (polytopeBody vertices hvertices) segment)
      (polytopeSweepArrangement vertices hvertices segment)) :
    (leaf.body : Set (E (n + 1))) ⊆ polytopeBody vertices hvertices ∨
      ∃ body ∈ polytopeCanonicalVisibleFacetFringe vertices hvertices segment,
        (leaf.body : Set (E (n + 1))) ⊆ body := by
  let swept := segmentSweep (polytopeBody vertices hvertices) segment
  let arrangement := polytopeSweepArrangement vertices hvertices segment
  have hbase_span : affineSpan ℝ
      (polytopeBody vertices hvertices : Set (E (n + 1))) = ⊤ := by
    rw [coe_polytopeBody, affineSpan_convexHull]
    exact hfull
  have hswept_span : affineSpan ℝ (swept : Set (E (n + 1))) = ⊤ := by
    apply top_unique
    rw [← hbase_span]
    apply affineSpan_mono ℝ
    intro point hpoint
    apply (mem_segmentSweep_iff
      (polytopeBody vertices hvertices) segment point).mpr
    exact ⟨point, hpoint, 0, by simp, by simp⟩
  have hleaf_span : affineSpan ℝ (leaf.body : Set (E (n + 1))) = ⊤ :=
    labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top swept arrangement
      hswept_span leaf hleaf
  have hleaf_tree : leaf.body ∈
      (innerHyperplaneArrangementTree swept arrangement).leaves := by
    rw [← labeledHyperplaneArrangementLeaves_bodies]
    exact List.mem_map.mpr ⟨leaf, hleaf, rfl⟩
  have hleaf_subset : (leaf.body : Set (E (n + 1))) ⊆ swept :=
    (innerHyperplaneArrangementTree swept arrangement).leaf_subset hleaf_tree
  have hnot : ∀ hyperplane ∈ arrangement,
      ¬ hyperplane.Separates leaf.body :=
    innerHyperplaneArrangementTree_leaf_not_separates swept leaf.body arrangement
      hleaf_tree
  have hstrict : ∀ {point}, point ∈ interior (leaf.body : Set (E (n + 1))) →
      ∀ hyperplane ∈ arrangement,
        ⟪hyperplane.normal, point⟫ ≠ hyperplane.level := by
    intro point hpoint hyperplane hhyperplane
    exact inner_ne_level_of_mem_interior_of_not_separates hyperplane leaf.body
      (polytopeSweepArrangement_normal_ne_zero vertices hvertices segment
        hyperplane hhyperplane)
      (hnot hyperplane hhyperplane) hpoint
  have hinterior : (interior (leaf.body : Set (E (n + 1)))).Nonempty :=
    leaf.body.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hleaf_span
  obtain ⟨point, hpoint_interior⟩ := hinterior
  have hpoint_leaf : point ∈ leaf.body := interior_subset hpoint_interior
  have hpoint_cover :=
    (mem_segmentSweep_polytopeBody_iff_base_or_canonicalVisibleFacet
      vertices hvertices hfull segment point).mp (hleaf_subset hpoint_leaf)
  rcases hpoint_cover with hpoint_base | ⟨owner, howner, hpoint_owner⟩
  · left
    apply convexBody_subset_of_interior_subset leaf.body
      (polytopeBody vertices hvertices) hleaf_span
    intro target htarget_interior
    have htarget_leaf : target ∈ leaf.body := interior_subset htarget_interior
    have htarget_cover :=
      (mem_segmentSweep_polytopeBody_iff_base_or_canonicalVisibleFacet
        vertices hvertices hfull segment target).mp (hleaf_subset htarget_leaf)
    rcases htarget_cover with htarget_base | ⟨body, hbody, htarget_body⟩
    · exact htarget_base
    · obtain ⟨key, hkey, rfl⟩ :=
        (mem_polytopeCanonicalVisibleFacetFringe_iff
          vertices hvertices segment body).mp hbody
      let normal :=
        polytopeVisibleFacetNormalForKey vertices hvertices segment key
      let separator :=
        canonicalVisibleFacetBaseSeparator vertices hvertices segment key
      have hseparator : separator ∈ arrangement := by
        apply List.mem_append.mpr
        left
        exact List.mem_map.mpr ⟨key, by simpa [arrangement] using hkey, rfl⟩
      have hpoint_le : ⟪normal, point⟫ ≤
          polytopeSupportValue vertices hvertices normal :=
        inner_le_supportValue_of_mem_polytopeBody vertices hvertices normal hpoint_base
      have htarget_ge : polytopeSupportValue vertices hvertices normal ≤
          ⟪normal, target⟫ :=
        supportValue_le_inner_of_mem_visibleFacetPrism vertices hvertices segment
          normal
          ((mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp
            (polytopeVisibleFacetNormalForKey_mem
              vertices hvertices segment hkey) |>.2)
          htarget_body
      have hpoint_lt : ⟪normal, point⟫ <
          polytopeSupportValue vertices hvertices normal :=
        lt_of_le_of_ne hpoint_le (hstrict hpoint_interior separator hseparator)
      have htarget_gt : polytopeSupportValue vertices hvertices normal <
          ⟪normal, target⟫ :=
        lt_of_le_of_ne htarget_ge
          (hstrict htarget_interior separator hseparator).symm
      exact (hnot separator hseparator
        ⟨⟨point, hpoint_leaf, hpoint_lt⟩,
          ⟨target, htarget_leaf, htarget_gt⟩⟩).elim
  · right
    obtain ⟨ownerKey, hownerKey, howner_eq⟩ :=
      (mem_polytopeCanonicalVisibleFacetFringe_iff
        vertices hvertices segment owner).mp howner
    refine ⟨owner, howner, ?_⟩
    apply convexBody_subset_of_interior_subset leaf.body owner hleaf_span
    intro target htarget_interior
    have htarget_leaf : target ∈ leaf.body := interior_subset htarget_interior
    have htarget_cover :=
      (mem_segmentSweep_polytopeBody_iff_base_or_canonicalVisibleFacet
        vertices hvertices hfull segment target).mp (hleaf_subset htarget_leaf)
    rcases htarget_cover with htarget_base | ⟨body, hbody, htarget_body⟩
    · let normal :=
        polytopeVisibleFacetNormalForKey vertices hvertices segment ownerKey
      let separator :=
        canonicalVisibleFacetBaseSeparator vertices hvertices segment ownerKey
      have hseparator : separator ∈ arrangement := by
        apply List.mem_append.mpr
        left
        exact List.mem_map.mpr
          ⟨ownerKey, by simpa [arrangement] using hownerKey, rfl⟩
      have htarget_le : ⟪normal, target⟫ ≤
          polytopeSupportValue vertices hvertices normal :=
        inner_le_supportValue_of_mem_polytopeBody vertices hvertices normal htarget_base
      have hpoint_ge : polytopeSupportValue vertices hvertices normal ≤
          ⟪normal, point⟫ := by
        rw [howner_eq] at hpoint_owner
        exact supportValue_le_inner_of_mem_visibleFacetPrism vertices hvertices
          segment normal
          ((mem_polytopeVisibleFacetNormals_iff vertices hvertices segment normal).mp
            (polytopeVisibleFacetNormalForKey_mem
              vertices hvertices segment hownerKey) |>.2)
          hpoint_owner
      have htarget_lt : ⟪normal, target⟫ <
          polytopeSupportValue vertices hvertices normal :=
        lt_of_le_of_ne htarget_le
          (hstrict htarget_interior separator hseparator)
      have hpoint_gt : polytopeSupportValue vertices hvertices normal <
          ⟪normal, point⟫ :=
        lt_of_le_of_ne hpoint_ge (hstrict hpoint_interior separator hseparator).symm
      exact (hnot separator hseparator
        ⟨⟨target, htarget_leaf, htarget_lt⟩,
          ⟨point, hpoint_leaf, hpoint_gt⟩⟩).elim
    · obtain ⟨targetKey, htargetKey, hbody_eq⟩ :=
        (mem_polytopeCanonicalVisibleFacetFringe_iff
          vertices hvertices segment body).mp hbody
      by_cases hkeys : ownerKey = targetKey
      · rw [hbody_eq] at htarget_body
        rw [howner_eq, hkeys]
        exact htarget_body
      · let ownerNormal :=
          polytopeVisibleFacetNormalForKey vertices hvertices segment ownerKey
        let targetNormal :=
          polytopeVisibleFacetNormalForKey vertices hvertices segment targetKey
        let separator := canonicalVisibleFacetPairSeparator vertices hvertices segment
          ownerKey targetKey
        have hseparator : separator ∈ arrangement := by
          apply List.mem_append.mpr
          right
          apply List.mem_flatMap.mpr
          refine ⟨ownerKey, by simpa [arrangement] using hownerKey, ?_⟩
          apply List.mem_map.mpr
          refine ⟨targetKey, ?_, rfl⟩
          simp only [Finset.mem_toList, Finset.mem_erase]
          exact ⟨Ne.symm hkeys, htargetKey⟩
        have howner_visible : 0 < ⟪ownerNormal, segment⟫ :=
          (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
            ownerNormal).mp
              (polytopeVisibleFacetNormalForKey_mem vertices hvertices segment
                hownerKey) |>.2
        have htarget_visible : 0 < ⟪targetNormal, segment⟫ :=
          (mem_polytopeVisibleFacetNormals_iff vertices hvertices segment
            targetNormal).mp
              (polytopeVisibleFacetNormalForKey_mem vertices hvertices segment
                htargetKey) |>.2
        have hpoint_ge : visibleFacetPairSeparatorLevel vertices hvertices segment
            ownerNormal targetNormal ≤
            ⟪visibleFacetPairSeparatorNormal segment ownerNormal targetNormal,
              point⟫ := by
          rw [howner_eq] at hpoint_owner
          exact visibleFacetPairSeparator_le_of_mem_firstPrism vertices hvertices
            segment ownerNormal targetNormal howner_visible htarget_visible hpoint_owner
        have htarget_le :
            ⟪visibleFacetPairSeparatorNormal segment ownerNormal targetNormal,
              target⟫ ≤
              visibleFacetPairSeparatorLevel vertices hvertices segment
                ownerNormal targetNormal := by
          rw [hbody_eq] at htarget_body
          exact visibleFacetPairSeparator_ge_of_mem_secondPrism vertices hvertices
            segment ownerNormal targetNormal howner_visible htarget_visible htarget_body
        have hpoint_gt := lt_of_le_of_ne hpoint_ge
          (hstrict hpoint_interior separator hseparator).symm
        have htarget_lt := lt_of_le_of_ne htarget_le
          (hstrict htarget_interior separator hseparator)
        exact (hnot separator hseparator
          ⟨⟨target, htarget_leaf, htarget_lt⟩,
            ⟨point, hpoint_leaf, hpoint_gt⟩⟩).elim

inductive PolytopeSweepOwner (n : ℕ)
  | base
  | fringe (key : Finset (E (n + 1)))

noncomputable instance {n : ℕ} : DecidableEq (PolytopeSweepOwner n) :=
  Classical.decEq _

noncomputable def polytopeSweepOwners {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (PolytopeSweepOwner n) :=
  .base :: (polytopeVisibleFacetKeys vertices hvertices segment).toList.map
    PolytopeSweepOwner.fringe

noncomputable def polytopeSweepOwnerBody {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : PolytopeSweepOwner n → ConvexBody (E (n + 1))
  | .base => polytopeBody vertices hvertices
  | .fringe key => segmentSweep
      (polytopeExposedFace vertices hvertices
        (polytopeVisibleFacetNormalForKey vertices hvertices segment key)) segment

theorem polytopeSweepOwners_nodup {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    (polytopeSweepOwners vertices hvertices segment).Nodup := by
  rw [polytopeSweepOwners, List.nodup_cons]
  constructor
  · simp
  · exact (polytopeVisibleFacetKeys vertices hvertices segment).nodup_toList.map
      (fun _ _ h => PolytopeSweepOwner.fringe.inj h)

theorem polytopeSweepOwnerBody_affineSpan_eq_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) (owner : PolytopeSweepOwner n)
    (howner : owner ∈ polytopeSweepOwners vertices hvertices segment) :
    affineSpan ℝ
      (polytopeSweepOwnerBody vertices hvertices segment owner : Set (E (n + 1))) =
        ⊤ := by
  cases owner with
  | base =>
      rw [polytopeSweepOwnerBody, coe_polytopeBody, affineSpan_convexHull]
      exact hfull
  | fringe key =>
      have hkey : key ∈ polytopeVisibleFacetKeys vertices hvertices segment := by
        simpa [polytopeSweepOwners] using howner
      exact visibleFacetPrism_affineSpan_eq_top vertices hvertices segment
        (polytopeVisibleFacetNormalForKey vertices hvertices segment key)
        (polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hkey)

theorem polytopeSweepOwnerBody_subset_swept {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) (owner : PolytopeSweepOwner n)
    (howner : owner ∈ polytopeSweepOwners vertices hvertices segment) :
    (polytopeSweepOwnerBody vertices hvertices segment owner : Set (E (n + 1))) ⊆
      segmentSweep (polytopeBody vertices hvertices) segment := by
  intro point hpoint
  apply (mem_segmentSweep_polytopeBody_iff_base_or_canonicalVisibleFacet
    vertices hvertices hfull segment point).mpr
  cases owner with
  | base => exact Or.inl hpoint
  | fringe key =>
      right
      refine ⟨polytopeSweepOwnerBody vertices hvertices segment (.fringe key), ?_,
        hpoint⟩
      apply (mem_polytopeCanonicalVisibleFacetFringe_iff
        vertices hvertices segment _).mpr
      refine ⟨key, ?_, rfl⟩
      simpa [polytopeSweepOwners] using howner

theorem polytopeSweepOwner_eq_of_fullDimensional_subset {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (body : ConvexBody (E (n + 1)))
    (hbody : affineSpan ℝ (body : Set (E (n + 1))) = ⊤)
    (firstOwner secondOwner : PolytopeSweepOwner n)
    (hfirstOwner : firstOwner ∈ polytopeSweepOwners vertices hvertices segment)
    (hsecondOwner : secondOwner ∈ polytopeSweepOwners vertices hvertices segment)
    (hfirst : (body : Set (E (n + 1))) ⊆
      polytopeSweepOwnerBody vertices hvertices segment firstOwner)
    (hsecond : (body : Set (E (n + 1))) ⊆
      polytopeSweepOwnerBody vertices hvertices segment secondOwner) :
    firstOwner = secondOwner := by
  cases firstOwner with
  | base =>
      cases secondOwner with
      | base => rfl
      | fringe key =>
          have hkey : key ∈ polytopeVisibleFacetKeys vertices hvertices segment := by
            simpa [polytopeSweepOwners] using hsecondOwner
          exfalso
          apply base_inter_visibleFacetPrism_affineSpan_ne_top vertices hvertices
            segment
            (polytopeVisibleFacetNormalForKey vertices hvertices segment key)
            (polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hkey)
          apply top_unique
          rw [← hbody]
          apply affineSpan_mono ℝ
          intro point hpoint
          exact ⟨hfirst hpoint, hsecond hpoint⟩
  | fringe firstKey =>
      cases secondOwner with
      | base =>
          have hkey : firstKey ∈
              polytopeVisibleFacetKeys vertices hvertices segment := by
            simpa [polytopeSweepOwners] using hfirstOwner
          exfalso
          apply base_inter_visibleFacetPrism_affineSpan_ne_top vertices hvertices
            segment
            (polytopeVisibleFacetNormalForKey vertices hvertices segment firstKey)
            (polytopeVisibleFacetNormalForKey_mem vertices hvertices segment hkey)
          apply top_unique
          rw [← hbody]
          apply affineSpan_mono ℝ
          intro point hpoint
          exact ⟨hsecond hpoint, hfirst hpoint⟩
      | fringe secondKey =>
          by_cases hkeys : firstKey = secondKey
          · rw [hkeys]
          · have hfirstKey : firstKey ∈
                polytopeVisibleFacetKeys vertices hvertices segment := by
              simpa [polytopeSweepOwners] using hfirstOwner
            have hsecondKey : secondKey ∈
                polytopeVisibleFacetKeys vertices hvertices segment := by
              simpa [polytopeSweepOwners] using hsecondOwner
            exfalso
            apply distinct_canonicalVisibleFacetPrisms_affineSpan_ne_top
              vertices hvertices segment hfirstKey hsecondKey hkeys
            apply top_unique
            rw [← hbody]
            apply affineSpan_mono ℝ
            intro point hpoint
            exact ⟨hfirst hpoint, hsecond hpoint⟩

theorem exists_polytopeSweepOwner_of_labeledLeaf {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) (leaf : LabeledArrangementLeaf (n + 1))
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves
      (segmentSweep (polytopeBody vertices hvertices) segment)
      (polytopeSweepArrangement vertices hvertices segment)) :
    ∃ owner ∈ polytopeSweepOwners vertices hvertices segment,
      (leaf.body : Set (E (n + 1))) ⊆
        polytopeSweepOwnerBody vertices hvertices segment owner := by
  rcases labeledPolytopeSweepArrangementLeaf_has_owner vertices hvertices hfull
    segment leaf hleaf with hbase | ⟨body, hbody, hsubset⟩
  · exact ⟨.base, by simp [polytopeSweepOwners], hbase⟩
  · obtain ⟨key, hkey, hbody_eq⟩ :=
      (mem_polytopeCanonicalVisibleFacetFringe_iff
        vertices hvertices segment body).mp hbody
    refine ⟨.fringe key, ?_, ?_⟩
    · rw [polytopeSweepOwners]
      apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨key, Finset.mem_toList.mpr hkey, rfl⟩
    · simpa [polytopeSweepOwnerBody, hbody_eq] using hsubset

noncomputable def polytopeSweepOwnerLabeledLeaves {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (owner : PolytopeSweepOwner n) :
    List (LabeledArrangementLeaf (n + 1)) :=
  labeledHyperplaneArrangementLeaves
    (polytopeSweepOwnerBody vertices hvertices segment owner)
    (polytopeSweepArrangement vertices hvertices segment)

noncomputable def polytopeSweepOwnerLeafBodies {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) (owner : PolytopeSweepOwner n) :
    List (ConvexBody (E (n + 1))) :=
  (polytopeSweepOwnerLabeledLeaves vertices hvertices segment owner).map
    LabeledArrangementLeaf.body

noncomputable def polytopeSweepFlattenedOwnerLeafBodies {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (ConvexBody (E (n + 1))) :=
  (polytopeSweepOwners vertices hvertices segment).flatMap
    (polytopeSweepOwnerLeafBodies vertices hvertices segment)

theorem labeledHyperplaneArrangementLeaf_body_subset {n : ℕ}
    (root : ConvexBody (E n)) (hyperplanes : List (InnerHyperplane n))
    (leaf : LabeledArrangementLeaf n)
    (hleaf : leaf ∈ labeledHyperplaneArrangementLeaves root hyperplanes) :
    (leaf.body : Set (E n)) ⊆ root := by
  intro point hpoint
  have hcell := labeledHyperplaneArrangementLeaves_body_eq_signCell
    root hyperplanes leaf hleaf
  exact (Set.ext_iff.mp hcell point |>.mp hpoint).1

theorem polytopeSweepFlattenedOwnerLeafBodies_nodup {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    (polytopeSweepFlattenedOwnerLeafBodies
      vertices hvertices segment).Nodup := by
  rw [polytopeSweepFlattenedOwnerLeafBodies, List.nodup_flatMap]
  constructor
  · intro owner howner
    exact labeledHyperplaneArrangementLeaves_bodies_nodup
      (polytopeSweepOwnerBody vertices hvertices segment owner)
      (polytopeSweepArrangement vertices hvertices segment)
      (polytopeSweepOwnerBody_affineSpan_eq_top vertices hvertices hfull
        segment owner howner)
      (fun hyperplane hhyperplane =>
        polytopeSweepArrangement_normal_ne_zero vertices hvertices segment
          hyperplane hhyperplane)
  · apply (List.Pairwise.and_mem.mp
      (polytopeSweepOwners_nodup vertices hvertices segment)).imp
    intro firstOwner secondOwner howners
    rcases howners with ⟨hfirstOwner, hsecondOwner, howners⟩
    apply List.disjoint_left.mpr
    intro body hfirstBody hsecondBody
    rcases List.mem_map.mp hfirstBody with ⟨firstLeaf, hfirstLeaf, rfl⟩
    rcases List.mem_map.mp hsecondBody with
      ⟨secondLeaf, hsecondLeaf, hsecondBody⟩
    apply howners
    apply polytopeSweepOwner_eq_of_fullDimensional_subset vertices hvertices
      segment firstLeaf.body
      (labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top
        (polytopeSweepOwnerBody vertices hvertices segment firstOwner)
        (polytopeSweepArrangement vertices hvertices segment)
        (polytopeSweepOwnerBody_affineSpan_eq_top vertices hvertices hfull
          segment firstOwner hfirstOwner)
        firstLeaf hfirstLeaf)
      firstOwner secondOwner hfirstOwner hsecondOwner
    · exact labeledHyperplaneArrangementLeaf_body_subset
        (polytopeSweepOwnerBody vertices hvertices segment firstOwner)
        (polytopeSweepArrangement vertices hvertices segment)
        firstLeaf hfirstLeaf
    · intro point hpoint
      apply labeledHyperplaneArrangementLeaf_body_subset
        (polytopeSweepOwnerBody vertices hvertices segment secondOwner)
        (polytopeSweepArrangement vertices hvertices segment)
        secondLeaf hsecondLeaf
      rw [hsecondBody]
      exact hpoint

noncomputable def polytopeSweepSweptLabeledLeaves {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (LabeledArrangementLeaf (n + 1)) :=
  labeledHyperplaneArrangementLeaves
    (segmentSweep (polytopeBody vertices hvertices) segment)
    (polytopeSweepArrangement vertices hvertices segment)

noncomputable def polytopeSweepSweptLeafBodies {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (ConvexBody (E (n + 1))) :=
  (polytopeSweepSweptLabeledLeaves vertices hvertices segment).map
    LabeledArrangementLeaf.body

theorem polytopeBody_affineSpan_eq_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤) :
    affineSpan ℝ (polytopeBody vertices hvertices : Set (E (n + 1))) = ⊤ := by
  rw [coe_polytopeBody, affineSpan_convexHull]
  exact hfull

theorem segmentSweep_polytopeBody_affineSpan_eq_top {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    affineSpan ℝ
      (segmentSweep (polytopeBody vertices hvertices) segment : Set (E (n + 1))) =
        ⊤ := by
  apply top_unique
  rw [← polytopeBody_affineSpan_eq_top vertices hvertices hfull]
  apply affineSpan_mono ℝ
  intro point hpoint
  apply (mem_segmentSweep_iff
    (polytopeBody vertices hvertices) segment point).mpr
  exact ⟨point, hpoint, 0, by simp, by simp⟩

theorem polytopeSweepSweptLeafBodies_nodup {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    (polytopeSweepSweptLeafBodies vertices hvertices segment).Nodup :=
  labeledHyperplaneArrangementLeaves_bodies_nodup
    (segmentSweep (polytopeBody vertices hvertices) segment)
    (polytopeSweepArrangement vertices hvertices segment)
    (segmentSweep_polytopeBody_affineSpan_eq_top vertices hvertices hfull segment)
    (fun hyperplane hhyperplane =>
      polytopeSweepArrangement_normal_ne_zero vertices hvertices segment
        hyperplane hhyperplane)

theorem polytopeSweepSweptLeafBodies_subset_flattened {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    polytopeSweepSweptLeafBodies vertices hvertices segment ⊆
      polytopeSweepFlattenedOwnerLeafBodies vertices hvertices segment := by
  intro body hbody
  rcases List.mem_map.mp hbody with ⟨leaf, hleaf, hleaf_body⟩
  rw [← hleaf_body]
  obtain ⟨owner, howner, hleaf_owner⟩ :=
    exists_polytopeSweepOwner_of_labeledLeaf vertices hvertices hfull segment
      leaf hleaf
  obtain ⟨restrictedLeaf, hrestricted, _, hrestricted_body⟩ :=
    exists_labeledHyperplaneArrangementLeaf_restrict
      (segmentSweep (polytopeBody vertices hvertices) segment)
      (polytopeSweepOwnerBody vertices hvertices segment owner)
      (polytopeSweepArrangement vertices hvertices segment)
      (fun hyperplane hhyperplane =>
        polytopeSweepArrangement_normal_ne_zero vertices hvertices segment
          hyperplane hhyperplane)
      (polytopeSweepOwnerBody_subset_swept vertices hvertices hfull segment
        owner howner)
      leaf hleaf
      (labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top
        (segmentSweep (polytopeBody vertices hvertices) segment)
        (polytopeSweepArrangement vertices hvertices segment)
        (segmentSweep_polytopeBody_affineSpan_eq_top
          vertices hvertices hfull segment) leaf hleaf)
      hleaf_owner
  apply List.mem_flatMap.mpr
  refine ⟨owner, howner, ?_⟩
  apply List.mem_map.mpr
  exact ⟨restrictedLeaf, hrestricted, hrestricted_body⟩

theorem polytopeSweepFlattenedOwnerLeafBodies_subset_swept {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    polytopeSweepFlattenedOwnerLeafBodies vertices hvertices segment ⊆
      polytopeSweepSweptLeafBodies vertices hvertices segment := by
  intro body hbody
  rcases List.mem_flatMap.mp hbody with ⟨owner, howner, hbody⟩
  rcases List.mem_map.mp hbody with ⟨ownerLeaf, hownerLeaf, hownerLeaf_body⟩
  rw [← hownerLeaf_body]
  have hownerLeaf_span :=
    labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top
      (polytopeSweepOwnerBody vertices hvertices segment owner)
      (polytopeSweepArrangement vertices hvertices segment)
      (polytopeSweepOwnerBody_affineSpan_eq_top vertices hvertices hfull
        segment owner howner) ownerLeaf hownerLeaf
  have hinterior : (interior (ownerLeaf.body : Set (E (n + 1)))).Nonempty :=
    ownerLeaf.body.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
      hownerLeaf_span
  obtain ⟨point, hpoint_interior⟩ := hinterior
  have hpoint_ownerLeaf : point ∈ ownerLeaf.body := interior_subset hpoint_interior
  have hownerLeaf_subset := labeledHyperplaneArrangementLeaf_body_subset
    (polytopeSweepOwnerBody vertices hvertices segment owner)
    (polytopeSweepArrangement vertices hvertices segment) ownerLeaf hownerLeaf
  have hpoint_swept : point ∈
      segmentSweep (polytopeBody vertices hvertices) segment :=
    polytopeSweepOwnerBody_subset_swept vertices hvertices hfull segment
      owner howner (hownerLeaf_subset hpoint_ownerLeaf)
  obtain ⟨sweptLeaf, hsweptLeaf, hpoint_sweptLeaf⟩ :=
    exists_labeledHyperplaneArrangementLeaf_mem
      (segmentSweep (polytopeBody vertices hvertices) segment)
      (polytopeSweepArrangement vertices hvertices segment) hpoint_swept
  have hownerLeaf_tree : ownerLeaf.body ∈
      (innerHyperplaneArrangementTree
        (polytopeSweepOwnerBody vertices hvertices segment owner)
        (polytopeSweepArrangement vertices hvertices segment)).leaves := by
    rw [← labeledHyperplaneArrangementLeaves_bodies]
    exact List.mem_map.mpr ⟨ownerLeaf, hownerLeaf, rfl⟩
  have hstrict : ∀ hyperplane ∈
      polytopeSweepArrangement vertices hvertices segment,
      ⟪hyperplane.normal, point⟫ ≠ hyperplane.level := by
    intro hyperplane hhyperplane
    exact inner_ne_level_of_mem_interior_of_not_separates hyperplane
      ownerLeaf.body
      (polytopeSweepArrangement_normal_ne_zero vertices hvertices segment
        hyperplane hhyperplane)
      (innerHyperplaneArrangementTree_leaf_not_separates
        (polytopeSweepOwnerBody vertices hvertices segment owner) ownerLeaf.body
        (polytopeSweepArrangement vertices hvertices segment)
        hownerLeaf_tree hyperplane hhyperplane)
      hpoint_interior
  have hownerLeaf_cell := labeledHyperplaneArrangementLeaves_body_eq_signCell
    (polytopeSweepOwnerBody vertices hvertices segment owner)
    (polytopeSweepArrangement vertices hvertices segment) ownerLeaf hownerLeaf
  have hsweptLeaf_cell := labeledHyperplaneArrangementLeaves_body_eq_signCell
    (segmentSweep (polytopeBody vertices hvertices) segment)
    (polytopeSweepArrangement vertices hvertices segment) sweptLeaf hsweptLeaf
  have howner_region : point ∈ hyperplaneSignRegion
      (polytopeSweepArrangement vertices hvertices segment) ownerLeaf.signs :=
    (Set.ext_iff.mp hownerLeaf_cell point |>.mp hpoint_ownerLeaf).2
  have hswept_region : point ∈ hyperplaneSignRegion
      (polytopeSweepArrangement vertices hvertices segment) sweptLeaf.signs :=
    (Set.ext_iff.mp hsweptLeaf_cell point |>.mp hpoint_sweptLeaf).2
  have hsigns : ownerLeaf.signs = sweptLeaf.signs :=
    hyperplaneSigns_eq_of_common_strict_point
      (polytopeSweepArrangement vertices hvertices segment)
      ownerLeaf.signs sweptLeaf.signs point
      (labeledHyperplaneArrangementLeaves_signs_length
        (polytopeSweepOwnerBody vertices hvertices segment owner)
        (polytopeSweepArrangement vertices hvertices segment) ownerLeaf hownerLeaf)
      (labeledHyperplaneArrangementLeaves_signs_length
        (segmentSweep (polytopeBody vertices hvertices) segment)
        (polytopeSweepArrangement vertices hvertices segment) sweptLeaf hsweptLeaf)
      howner_region hswept_region hstrict
  have hownerLeaf_subset_sweptLeaf :
      (ownerLeaf.body : Set (E (n + 1))) ⊆ sweptLeaf.body := by
    intro target htarget
    apply (Set.ext_iff.mp hsweptLeaf_cell target).mpr
    refine ⟨polytopeSweepOwnerBody_subset_swept vertices hvertices hfull segment
      owner howner (hownerLeaf_subset htarget), ?_⟩
    rw [← hsigns]
    exact (Set.ext_iff.mp hownerLeaf_cell target |>.mp htarget).2
  obtain ⟨sweptOwner, hsweptOwner, hsweptLeaf_owner⟩ :=
    exists_polytopeSweepOwner_of_labeledLeaf vertices hvertices hfull segment
      sweptLeaf hsweptLeaf
  have howners : owner = sweptOwner :=
    polytopeSweepOwner_eq_of_fullDimensional_subset vertices hvertices segment
      ownerLeaf.body hownerLeaf_span owner sweptOwner howner hsweptOwner
      hownerLeaf_subset
      (fun target htarget => hsweptLeaf_owner
        (hownerLeaf_subset_sweptLeaf htarget))
  have hsweptLeaf_owner' : (sweptLeaf.body : Set (E (n + 1))) ⊆
      polytopeSweepOwnerBody vertices hvertices segment owner := by
    rw [howners]
    exact hsweptLeaf_owner
  obtain ⟨restrictedLeaf, hrestrictedLeaf, hrestricted_signs,
      hrestricted_body⟩ :=
    exists_labeledHyperplaneArrangementLeaf_restrict
      (segmentSweep (polytopeBody vertices hvertices) segment)
      (polytopeSweepOwnerBody vertices hvertices segment owner)
      (polytopeSweepArrangement vertices hvertices segment)
      (fun hyperplane hhyperplane =>
        polytopeSweepArrangement_normal_ne_zero vertices hvertices segment
          hyperplane hhyperplane)
      (polytopeSweepOwnerBody_subset_swept vertices hvertices hfull segment
        owner howner)
      sweptLeaf hsweptLeaf
      (labeledHyperplaneArrangementLeaves_body_affineSpan_eq_top
        (segmentSweep (polytopeBody vertices hvertices) segment)
        (polytopeSweepArrangement vertices hvertices segment)
        (segmentSweep_polytopeBody_affineSpan_eq_top vertices hvertices hfull segment)
        sweptLeaf hsweptLeaf)
      hsweptLeaf_owner'
  have howner_restricted : ownerLeaf.body = restrictedLeaf.body := by
    apply ConvexBody.ext
    rw [labeledHyperplaneArrangementLeaves_body_eq_signCell
        (polytopeSweepOwnerBody vertices hvertices segment owner)
        (polytopeSweepArrangement vertices hvertices segment) ownerLeaf hownerLeaf,
      labeledHyperplaneArrangementLeaves_body_eq_signCell
        (polytopeSweepOwnerBody vertices hvertices segment owner)
        (polytopeSweepArrangement vertices hvertices segment) restrictedLeaf
        hrestrictedLeaf,
      hsigns, ← hrestricted_signs]
  apply List.mem_map.mpr
  refine ⟨sweptLeaf, hsweptLeaf, ?_⟩
  rw [← hrestricted_body, ← howner_restricted]

theorem polytopeSweepLeafBodies_perm {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    (polytopeSweepSweptLeafBodies vertices hvertices segment).Perm
      (polytopeSweepFlattenedOwnerLeafBodies vertices hvertices segment) :=
  ((polytopeSweepSweptLeafBodies_nodup vertices hvertices hfull segment).subperm
      (polytopeSweepSweptLeafBodies_subset_flattened
        vertices hvertices hfull segment)).antisymm
    ((polytopeSweepFlattenedOwnerLeafBodies_nodup
      vertices hvertices hfull segment).subperm
      (polytopeSweepFlattenedOwnerLeafBodies_subset_swept
        vertices hvertices hfull segment))

noncomputable def polytopeSweepArrangementSweptTree {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    ConvexCutTree (segmentSweep (polytopeBody vertices hvertices) segment) :=
  innerHyperplaneArrangementTree
    (segmentSweep (polytopeBody vertices hvertices) segment)
    (polytopeSweepArrangement vertices hvertices segment)

noncomputable def polytopeSweepArrangementBaseTree {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : ConvexCutTree (polytopeBody vertices hvertices) :=
  innerHyperplaneArrangementTree (polytopeBody vertices hvertices)
    (polytopeSweepArrangement vertices hvertices segment)

noncomputable def canonicalVisibleFacetRefinementOfMem {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1))
    (body : ConvexBody (E (n + 1)))
    (hbody : body ∈ polytopeCanonicalVisibleFacetFringe vertices hvertices segment) :
    FramedFacetPrismRefinement n :=
  { body := body
    tree := innerHyperplaneArrangementTree body
      (polytopeSweepArrangement vertices hvertices segment)
    framed := polytopeCanonicalVisibleFacetFringe_framed
      vertices hvertices segment body hbody }

noncomputable def polytopeSweepArrangementFringe {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) : List (FramedFacetPrismRefinement n) :=
  (polytopeCanonicalVisibleFacetFringe vertices hvertices segment).attach.map fun body =>
    canonicalVisibleFacetRefinementOfMem vertices hvertices segment body.1 body.2

@[simp] theorem polytopeSweepArrangementFringe_bodies {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    (polytopeSweepArrangementFringe vertices hvertices segment).map
        FramedFacetPrismRefinement.body =
      polytopeCanonicalVisibleFacetFringe vertices hvertices segment := by
  simp only [polytopeSweepArrangementFringe, List.map_map]
  change List.map (fun body : { body // body ∈
      polytopeCanonicalVisibleFacetFringe vertices hvertices segment } => body.1)
      (polytopeCanonicalVisibleFacetFringe vertices hvertices segment).attach = _
  simpa only [id_eq, List.map_id] using (List.attach_map_val
    (l := polytopeCanonicalVisibleFacetFringe vertices hvertices segment)
    (f := id))

theorem List.flatMap_attach_val {α β : Type*} (items : List α)
    (f : α → List β) :
    items.attach.flatMap (fun item => f item.1) = items.flatMap f := by
  have hmap : items.attach.map (fun item => item.1) = items := by
    simpa only [id_eq, List.map_id] using
      (List.attach_map_val (l := items) (f := id))
  calc
    items.attach.flatMap (fun item => f item.1) =
        (items.attach.map fun item => item.1).flatMap f :=
      (List.flatMap_map (fun item => item.1) f items.attach).symm
    _ = items.flatMap f := by rw [hmap]

theorem framedFacetPrismRefinementLeaves_polytopeSweepArrangementFringe {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    framedFacetPrismRefinementLeaves
        (polytopeSweepArrangementFringe vertices hvertices segment) =
      (polytopeCanonicalVisibleFacetFringe vertices hvertices segment).flatMap
        fun body => (innerHyperplaneArrangementTree body
          (polytopeSweepArrangement vertices hvertices segment)).leaves := by
  rw [framedFacetPrismRefinementLeaves, polytopeSweepArrangementFringe,
    List.flatMap_map]
  change
    (polytopeCanonicalVisibleFacetFringe vertices hvertices segment).attach.flatMap
        (fun body => (innerHyperplaneArrangementTree body.1
          (polytopeSweepArrangement vertices hvertices segment)).leaves) = _
  convert List.flatMap_attach_val
    (polytopeCanonicalVisibleFacetFringe vertices hvertices segment)
    (fun body => (innerHyperplaneArrangementTree body
      (polytopeSweepArrangement vertices hvertices segment)).leaves) using 1

theorem polytopeSweepFlattenedOwnerLeafBodies_eq {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    polytopeSweepFlattenedOwnerLeafBodies vertices hvertices segment =
      (polytopeSweepArrangementBaseTree vertices hvertices segment).leaves ++
        framedFacetPrismRefinementLeaves
          (polytopeSweepArrangementFringe vertices hvertices segment) := by
  rw [framedFacetPrismRefinementLeaves_polytopeSweepArrangementFringe]
  unfold polytopeSweepFlattenedOwnerLeafBodies polytopeSweepOwners
  rw [List.flatMap_cons, List.flatMap_map]
  change
    (labeledHyperplaneArrangementLeaves (polytopeBody vertices hvertices)
        (polytopeSweepArrangement vertices hvertices segment)).map
          LabeledArrangementLeaf.body ++
      (polytopeVisibleFacetKeys vertices hvertices segment).toList.flatMap
        (fun key =>
          (labeledHyperplaneArrangementLeaves
            (segmentSweep
              (polytopeExposedFace vertices hvertices
                (polytopeVisibleFacetNormalForKey vertices hvertices segment key))
              segment)
            (polytopeSweepArrangement vertices hvertices segment)).map
              LabeledArrangementLeaf.body) = _
  rw [labeledHyperplaneArrangementLeaves_bodies]
  apply congrArg₂ (fun first second => first ++ second) rfl
  rw [polytopeCanonicalVisibleFacetFringe, List.flatMap_map]
  apply List.flatMap_congr
  intro key _
  exact labeledHyperplaneArrangementLeaves_bodies _ _

theorem polytopeSweepSweptLeafBodies_eq {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (segment : E (n + 1)) :
    polytopeSweepSweptLeafBodies vertices hvertices segment =
      (polytopeSweepArrangementSweptTree vertices hvertices segment).leaves :=
  labeledHyperplaneArrangementLeaves_bodies _ _

theorem polytopeSweepArrangement_leaves_perm {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    (polytopeSweepArrangementSweptTree vertices hvertices segment).leaves.Perm
      ((polytopeSweepArrangementBaseTree vertices hvertices segment).leaves ++
        framedFacetPrismRefinementLeaves
          (polytopeSweepArrangementFringe vertices hvertices segment)) := by
  rw [← polytopeSweepSweptLeafBodies_eq,
    ← polytopeSweepFlattenedOwnerLeafBodies_eq]
  exact polytopeSweepLeafBodies_perm vertices hvertices hfull segment

noncomputable def fullDimensionalPolytopeSegmentSweepCertificate {n : ℕ}
    (vertices : Finset (E (n + 1))) (hvertices : vertices.Nonempty)
    (hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤)
    (segment : E (n + 1)) :
    SegmentSweepCertificate (polytopeBody vertices hvertices)
      (segmentSweep (polytopeBody vertices hvertices) segment) :=
  { sweptTree := polytopeSweepArrangementSweptTree vertices hvertices segment
    baseTree := polytopeSweepArrangementBaseTree vertices hvertices segment
    fringe := polytopeSweepArrangementFringe vertices hvertices segment
    leaves_perm := polytopeSweepArrangement_leaves_perm
      vertices hvertices hfull segment }

theorem subset_segmentSweep {n : ℕ} (base : ConvexBody (E n)) (segment : E n) :
    (base : Set (E n)) ⊆ segmentSweep base segment := by
  intro point hpoint
  apply (mem_segmentSweep_iff base segment point).mpr
  exact ⟨point, hpoint, 0, by simp, by simp⟩

theorem segmentSweep_union_base {n : ℕ} (base : ConvexBody (E n)) (segment : E n) :
    (segmentSweep base segment : Set (E n)) =
      (segmentSweep base segment : Set (E n)) ∪ (base : Set (E n)) :=
  (Set.union_eq_left.mpr (subset_segmentSweep base segment)).symm

theorem segmentSweep_inter_base {n : ℕ} (base : ConvexBody (E n)) (segment : E n) :
    (base : Set (E n)) =
      (segmentSweep base segment : Set (E n)) ∩ (base : Set (E n)) :=
  (Set.inter_eq_right.mpr (subset_segmentSweep base segment)).symm

noncomputable def properBaseSegmentSweepCertificate {n : ℕ}
    (base : ConvexBody (E (n + 1)))
    (hbase : affineSpan ℝ (base : Set (E (n + 1))) ≠ ⊤)
    (segment : E (n + 1)) :
    SegmentSweepCertificate base (segmentSweep base segment) := by
  have hframed :=
    exists_facetPrism_eq_segmentSweep_of_affineSpan_ne_top base hbase segment
  let ambientFrame := Classical.choose hframed
  have hframed' := Classical.choose_spec hframed
  let root := Classical.choose hframed'
  have hframed'' := Classical.choose_spec hframed'
  let translation := Classical.choose hframed''
  have hsweep := Classical.choose_spec hframed''
  let swept := segmentSweep base segment
  let sweptTree : ConvexCutTree swept :=
    .split swept base swept base (segmentSweep_union_base base segment)
      (segmentSweep_inter_base base segment) hbase (.leaf swept) (.leaf base)
  let fringeCell : FramedFacetPrismRefinement n :=
    { body := swept
      tree := .leaf swept
      framed := ⟨LinearIsometryEquiv.refl ℝ (E n), ambientFrame, root,
        segment, translation, hsweep⟩ }
  exact
    { sweptTree := sweptTree
      baseTree := .leaf base
      fringe := [fringeCell]
      leaves_perm := by
        change [swept, base].Perm ([base] ++ [swept])
        simp only [List.singleton_append]
        exact (List.Perm.swap swept base []).symm }

noncomputable def polytopeSegmentSweepCertificate {n : ℕ}
    (base : ConvexBody (E (n + 1))) (hbase : IsPolytopeBody base)
    (segment : E (n + 1)) :
    SegmentSweepCertificate base (segmentSweep base segment) := by
  let vertices := Classical.choose hbase
  have hvertices_exists := Classical.choose_spec hbase
  let hvertices := Classical.choose hvertices_exists
  have hbase_eq := Classical.choose_spec hvertices_exists
  rw [hbase_eq]
  by_cases hfull : affineSpan ℝ (vertices : Set (E (n + 1))) = ⊤
  · exact fullDimensionalPolytopeSegmentSweepCertificate
      vertices hvertices hfull segment
  · exact properBaseSegmentSweepCertificate (polytopeBody vertices hvertices)
      (fun hbody => hfull
        (affineSpan_vertices_eq_top_of_polytopeBody vertices hvertices hbody))
      segment

theorem simpleValuation_polytope_segmentSweep_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (base : ConvexBody (E (n + 1))) (hbase : IsPolytopeBody base)
    (segment : E (n + 1)) :
    (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep base segment) =
      (f : ConvexBody (E (n + 1)) → ℝ) base :=
  simpleValuation_segmentSweep_eq_of_certificate hlower f hsimple hcube base segment
    (polytopeSegmentSweepCertificate base hbase segment)

theorem simpleValuation_segmentSweep_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (segment : E (n + 1)) :
    ∀ body : ConvexBody (E (n + 1)),
      (f : ConvexBody (E (n + 1)) → ℝ) (segmentSweep body segment) =
        (f : ConvexBody (E (n + 1)) → ℝ) body :=
  simpleValuation_segmentSweep_eq_of_polytope_certificates hlower f hsimple hcube
    segment (fun body hbody => polytopeSegmentSweepCertificate body hbody segment)

theorem normalizeSimpleValuation_segmentSweep_eq {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (segment : E (n + 1)) :
    ∀ body : ConvexBody (E (n + 1)),
      (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
          (segmentSweep body segment) =
        (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) body :=
  normalizeSimpleValuation_segmentSweep_eq_of_polytope_certificates
    hlower f hsimple segment
      (fun body hbody => polytopeSegmentSweepCertificate body hbody segment)

end Submission
