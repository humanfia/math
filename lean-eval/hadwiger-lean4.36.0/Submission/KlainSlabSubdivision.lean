import Submission.KlainPrisms

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

structure InnerSlabCutData {n : ℕ} (root : ConvexBody (E n))
    (horizontal : E n) (level : ℝ) where
  lowerPoint : E n
  lower_mem : lowerPoint ∈ root
  lower_le : ⟪horizontal, lowerPoint⟫ ≤ level
  upperPoint : E n
  upper_mem : upperPoint ∈ root
  upper_ge : level ≤ ⟪horizontal, upperPoint⟫
  interfacePoint : E n
  interface_mem : interfacePoint ∈ root
  interface_eq : ⟪horizontal, interfacePoint⟫ = level
  nonconstant : ⟪horizontal, lowerPoint⟫ < ⟪horizontal, upperPoint⟫

namespace InnerSlabCutData

noncomputable def coordinate {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (_cut : InnerSlabCutData root horizontal level) : E n →ₗ[ℝ] ℝ :=
  (innerSL ℝ horizontal).toLinearMap

@[simp] theorem coordinate_apply {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) (x : E n) :
    cut.coordinate x = ⟪horizontal, x⟫ := rfl

noncomputable def lower {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) : ConvexBody (E n) where
  carrier := (root : Set (E n)) ∩ cut.coordinate ⁻¹' Set.Iic level
  convex' := root.convex.inter ((convex_Iic level).linear_preimage cut.coordinate)
  isCompact' := root.isCompact.inter_right
    (isClosed_Iic.preimage cut.coordinate.continuous_of_finiteDimensional)
  nonempty' := ⟨cut.lowerPoint, cut.lower_mem, cut.lower_le⟩

noncomputable def upper {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) : ConvexBody (E n) where
  carrier := (root : Set (E n)) ∩ cut.coordinate ⁻¹' Set.Ici level
  convex' := root.convex.inter ((convex_Ici level).linear_preimage cut.coordinate)
  isCompact' := root.isCompact.inter_right
    (isClosed_Ici.preimage cut.coordinate.continuous_of_finiteDimensional)
  nonempty' := ⟨cut.upperPoint, cut.upper_mem, cut.upper_ge⟩

noncomputable def interface {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) : ConvexBody (E n) where
  carrier := (root : Set (E n)) ∩ cut.coordinate ⁻¹' ({level} : Set ℝ)
  convex' := root.convex.inter ((convex_singleton level).linear_preimage cut.coordinate)
  isCompact' := root.isCompact.inter_right
    (isClosed_singleton.preimage cut.coordinate.continuous_of_finiteDimensional)
  nonempty' := ⟨cut.interfacePoint, cut.interface_mem, cut.interface_eq⟩

theorem root_union {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) :
    (root : Set (E n)) = (cut.lower : Set (E n)) ∪ (cut.upper : Set (E n)) := by
  ext x
  change x ∈ root ↔
    (x ∈ root ∧ cut.coordinate x ≤ level) ∨
      (x ∈ root ∧ level ≤ cut.coordinate x)
  constructor
  · intro hx
    rcases le_total (cut.coordinate x) level with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (h | h) <;> exact h.1

theorem interface_inter {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) :
    (cut.interface : Set (E n)) =
      (cut.lower : Set (E n)) ∩ (cut.upper : Set (E n)) := by
  ext x
  change (x ∈ root ∧ cut.coordinate x = level) ↔
    (x ∈ root ∧ cut.coordinate x ≤ level) ∧
      (x ∈ root ∧ level ≤ cut.coordinate x)
  constructor
  · rintro ⟨hx, hcoord⟩
    exact ⟨⟨hx, hcoord.le⟩, ⟨hx, hcoord.ge⟩⟩
  · rintro ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩
    exact ⟨hx, le_antisymm hle hge⟩

theorem horizontal_ne_zero {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level : ℝ}
    (cut : InnerSlabCutData root horizontal level) : horizontal ≠ 0 := by
  intro hzero
  subst horizontal
  simpa using cut.nonconstant

end InnerSlabCutData

theorem slantedPrismLinearMap_injective {n : ℕ} (horizontal : E n)
    {height : ℝ} (height_ne : height ≠ 0) :
    Function.Injective (slantedPrismLinearMap n horizontal height) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ heq
  have hlast := congrArg (fun z : E (n + 1) => z (Fin.last n)) heq
  simp [slantedPrismLinearMap_apply] at hlast
  have hst : s = t := hlast.resolve_right height_ne
  subst t
  apply Prod.ext
  · apply PiLp.ext
    intro i
    have hcoord := congrArg (fun z : E (n + 1) => z i.castSucc) heq
    simpa [slantedPrismLinearMap_apply] using hcoord
  · rfl

noncomputable def slantedBaseCoordinate {n : ℕ} (horizontal : E n)
    (height : ℝ) : E (n + 1) →ₗ[ℝ] ℝ where
  toFun z := ⟪horizontal, hyperplaneProjectionLinearMap n z⟫ -
    (⟪horizontal, horizontal⟫ / height) * z (Fin.last n)
  map_add' x y := by
    simp only [map_add, inner_add_right, PiLp.add_apply]
    ring
  map_smul' c x := by
    simp only [map_smul, inner_smul_right, PiLp.smul_apply, RingHom.id_apply]
    ring

@[simp] theorem slantedBaseCoordinate_hyperplaneEmbedding {n : ℕ}
    (horizontal x : E n) (height : ℝ) :
    slantedBaseCoordinate horizontal height (hyperplaneEmbedding n x) =
      ⟪horizontal, x⟫ := by
  simp [slantedBaseCoordinate]

@[simp] theorem hyperplaneProjection_slantVector {n : ℕ}
    (horizontal : E n) (height : ℝ) :
    hyperplaneProjectionLinearMap n (slantVector horizontal height) = horizontal := by
  apply PiLp.ext
  intro i
  simp [hyperplaneProjectionLinearMap]

theorem slantedBaseCoordinate_slantedPrismLinearMap {n : ℕ}
    (horizontal x : E n) {height : ℝ} (height_ne : height ≠ 0) (t : ℝ) :
    slantedBaseCoordinate horizontal height
        (slantedPrismLinearMap n horizontal height (x, t)) =
      ⟪horizontal, x⟫ := by
  rw [slantedPrismLinearMap_apply]
  change ⟪horizontal, hyperplaneProjectionLinearMap n
      (hyperplaneEmbedding n x + t • slantVector horizontal height)⟫ -
    (⟪horizontal, horizontal⟫ / height) *
      (hyperplaneEmbedding n x + t • slantVector horizontal height) (Fin.last n) = _
  rw [map_add, map_smul, hyperplaneProjection_embedding,
    hyperplaneProjection_slantVector, inner_add_right, inner_smul_right]
  simp only [PiLp.add_apply, PiLp.smul_apply, hyperplaneEmbedding_apply_last,
    slantVector_apply_last, zero_add, smul_eq_mul]
  field_simp [height_ne]
  ring

namespace InnerSlabCutData

noncomputable def liftedHyperplane {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level height : ℝ}
    (cut : InnerSlabCutData root horizontal level) :
    AffineSubspace ℝ (E (n + 1)) :=
  AffineSubspace.mk'
    (slantedPrismLinearMap n horizontal height (cut.interfacePoint, 0))
    (LinearMap.ker (slantedBaseCoordinate horizontal height))

theorem mem_liftedHyperplane_iff {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level height : ℝ} (height_ne : height ≠ 0)
    (cut : InnerSlabCutData root horizontal level) (z : E (n + 1)) :
    z ∈ cut.liftedHyperplane (height := height) ↔
      slantedBaseCoordinate horizontal height z = level := by
  rw [liftedHyperplane, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change slantedBaseCoordinate horizontal height
      (z - slantedPrismLinearMap n horizontal height (cut.interfacePoint, 0)) = 0 ↔ _
  rw [map_sub, slantedBaseCoordinate_slantedPrismLinearMap horizontal
    cut.interfacePoint height_ne 0, cut.interface_eq]
  exact sub_eq_zero

theorem liftedHyperplane_ne_top {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level height : ℝ} (height_ne : height ≠ 0)
    (cut : InnerSlabCutData root horizontal level) :
    cut.liftedHyperplane (height := height) ≠ ⊤ := by
  let origin := slantedPrismLinearMap n horizontal height (cut.interfacePoint, 0)
  let z := origin + hyperplaneEmbedding n horizontal
  have hinner : 0 < ⟪horizontal, horizontal⟫ :=
    real_inner_self_pos.mpr cut.horizontal_ne_zero
  intro htop
  have hzmem : z ∈ cut.liftedHyperplane (height := height) := by
    rw [htop]
    exact AffineSubspace.mem_top ℝ _ _
  have hzcoord := (cut.mem_liftedHyperplane_iff height_ne z).mp hzmem
  dsimp only [z, origin] at hzcoord
  rw [map_add, slantedBaseCoordinate_slantedPrismLinearMap horizontal
    cut.interfacePoint height_ne 0,
    slantedBaseCoordinate_hyperplaneEmbedding, cut.interface_eq] at hzcoord
  linarith

theorem liftedInterface_affineSpan_ne_top {n : ℕ}
    {root : ConvexBody (E n)} {horizontal : E n} {level height : ℝ}
    (height_ne : height ≠ 0) (cut : InnerSlabCutData root horizontal level) :
    affineSpan ℝ
      (slantedPrism cut.interface horizontal height : Set (E (n + 1))) ≠ ⊤ := by
  have hsubset :
      (slantedPrism cut.interface horizontal height : Set (E (n + 1))) ⊆
        cut.liftedHyperplane (height := height) := by
    rintro z ⟨⟨x, t⟩, ⟨hx, _⟩, rfl⟩
    apply (cut.mem_liftedHyperplane_iff height_ne _).2
    rw [slantedBaseCoordinate_slantedPrismLinearMap horizontal x height_ne t]
    exact hx.2
  have hle : affineSpan ℝ
      (slantedPrism cut.interface horizontal height : Set (E (n + 1))) ≤
        cut.liftedHyperplane (height := height) := affineSpan_le.mpr hsubset
  intro htop
  apply cut.liftedHyperplane_ne_top height_ne
  apply top_unique
  rw [← htop]
  exact hle

theorem lifted_union {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level height : ℝ}
    (cut : InnerSlabCutData root horizontal level) :
    (slantedPrism root horizontal height : Set (E (n + 1))) =
      (slantedPrism cut.lower horizontal height : Set (E (n + 1))) ∪
        (slantedPrism cut.upper horizontal height : Set (E (n + 1))) := by
  rw [coe_slantedPrism, coe_slantedPrism, coe_slantedPrism, ← Set.image_union]
  congr 1
  ext p
  simp only [Set.mem_union, Set.mem_prod, cut.root_union, Set.mem_union]
  aesop

theorem lifted_inter {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level height : ℝ} (height_ne : height ≠ 0)
    (cut : InnerSlabCutData root horizontal level) :
    (slantedPrism cut.interface horizontal height : Set (E (n + 1))) =
      (slantedPrism cut.lower horizontal height : Set (E (n + 1))) ∩
        (slantedPrism cut.upper horizontal height : Set (E (n + 1))) := by
  rw [coe_slantedPrism, coe_slantedPrism, coe_slantedPrism]
  rw [← Set.image_inter (slantedPrismLinearMap_injective horizontal height_ne)]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_prod, cut.interface_inter, Set.mem_inter_iff]
  aesop

noncomputable def liftTree {n : ℕ} {root : ConvexBody (E n)}
    {horizontal : E n} {level height : ℝ} (height_pos : 0 < height)
    (cut : InnerSlabCutData root horizontal level)
    (lowerTree : ConvexCutTree (slantedPrism cut.lower horizontal height))
    (upperTree : ConvexCutTree (slantedPrism cut.upper horizontal height)) :
    ConvexCutTree (slantedPrism root horizontal height) :=
  .split (slantedPrism root horizontal height)
    (slantedPrism cut.interface horizontal height)
    (slantedPrism cut.lower horizontal height)
    (slantedPrism cut.upper horizontal height)
    cut.lifted_union (cut.lifted_inter height_pos.ne')
    (cut.liftedInterface_affineSpan_ne_top height_pos.ne') lowerTree upperTree

end InnerSlabCutData

noncomputable def prismWidth {n : ℕ} (horizontal : E n) (height : ℝ) : ℝ :=
  ⟪slantVector horizontal height, slantVector horizontal height⟫

theorem prismWidth_pos {n : ℕ} (horizontal : E n) {height : ℝ}
    (height_pos : 0 < height) : 0 < prismWidth horizontal height :=
  inner_slantVector_self_pos horizontal height_pos.ne'

structure PrismSlabBoundData {n : ℕ} (root : ConvexBody (E n))
    (horizontal : E n) (height : ℝ) (steps : ℕ) where
  minPoint : E n
  min_mem : minPoint ∈ root
  min_le : ∀ x ∈ root, ⟪horizontal, minPoint⟫ ≤ ⟪horizontal, x⟫
  upper_le : ∀ x ∈ root,
    ⟪horizontal, x⟫ ≤ ⟪horizontal, minPoint⟫ +
      ((steps + 1 : ℕ) : ℝ) * prismWidth horizontal height

noncomputable def skinnyPrismDataOfBounds {n : ℕ}
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (height_pos : 0 < height) (minPoint : E n)
    (min_le : ∀ x ∈ root, ⟪horizontal, minPoint⟫ ≤ ⟪horizontal, x⟫)
    (upper_le : ∀ x ∈ root,
      ⟪horizontal, x⟫ ≤ ⟪horizontal, minPoint⟫ + prismWidth horizontal height) :
    SkinnyPrismCutData n where
  base := root
  horizontal := horizontal
  height := height
  height_pos := height_pos
  level := ⟪horizontal, minPoint⟫ + prismWidth horizontal height
  lower_bound := upper_le
  upper_bound := by
    intro x hx
    change ⟪horizontal, minPoint⟫ + prismWidth horizontal height ≤
      ⟪horizontal, x⟫ + prismWidth horizontal height
    linarith [min_le x hx]

noncomputable def skinnyLeafSubdivision {n : ℕ}
    (data : SkinnyPrismCutData n) :
    SkinnyPrismSubdivision
      (slantedPrism data.base data.horizontal data.height) where
  tree := .leaf _
  leaf_skinny := by
    intro leaf hleaf
    simp only [ConvexCutTree.leaves, List.mem_singleton] at hleaf
    subst leaf
    exact ⟨data, rfl⟩

noncomputable def PrismSlabBoundData.skinnyDataOf_zero {n : ℕ}
    {root : ConvexBody (E n)} {horizontal : E n} {height : ℝ}
    (height_pos : 0 < height) (bound : PrismSlabBoundData root horizontal height 0) :
    SkinnyPrismCutData n :=
  skinnyPrismDataOfBounds root horizontal height height_pos bound.minPoint bound.min_le (by
      intro x hx
      simpa using bound.upper_le x hx)

theorem exists_mem_inner_eq_of_lt {n : ℕ} (root : ConvexBody (E n))
    (horizontal p q : E n) (hp : p ∈ root) (hq : q ∈ root) (level : ℝ)
    (hpl : ⟪horizontal, p⟫ < level) (hlq : level < ⟪horizontal, q⟫) :
    ∃ r ∈ root, ⟪horizontal, r⟫ = level := by
  let denominator := ⟪horizontal, q⟫ - ⟪horizontal, p⟫
  let t := (level - ⟪horizontal, p⟫) / denominator
  have hdenominator : 0 < denominator := by
    dsimp only [denominator]
    linarith
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hpl.le) hdenominator.le
    · rw [div_le_one hdenominator]
      dsimp only [denominator]
      linarith
  let r := AffineMap.lineMap p q t
  refine ⟨r, root.convex.lineMap_mem hp hq ht, ?_⟩
  have hmul : t * denominator = level - ⟪horizontal, p⟫ := by
    dsimp only [t]
    exact div_mul_cancel₀ _ hdenominator.ne'
  dsimp only [r]
  rw [AffineMap.lineMap_apply_module', inner_add_right, inner_smul_right,
    inner_sub_right]
  dsimp only [denominator] at hmul
  linarith

noncomputable def skinnyPrismSubdivisionOfBound {n : ℕ} (steps : ℕ)
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (height_pos : 0 < height)
    (bound : PrismSlabBoundData root horizontal height steps) :
    SkinnyPrismSubdivision (slantedPrism root horizontal height) := by
  induction steps generalizing root with
  | zero =>
      exact skinnyLeafSubdivision (bound.skinnyDataOf_zero height_pos)
  | succ steps ih =>
      let width := prismWidth horizontal height
      let level := ⟪horizontal, bound.minPoint⟫ + width
      by_cases hall : ∀ x ∈ root, ⟪horizontal, x⟫ ≤ level
      · let data := skinnyPrismDataOfBounds root horizontal height height_pos
          bound.minPoint bound.min_le hall
        exact skinnyLeafSubdivision data
      · have hexists : ∃ upperPoint ∈ root,
            level < ⟪horizontal, upperPoint⟫ := by
          apply Classical.byContradiction
          intro hnone
          apply hall
          intro x hx
          apply le_of_not_gt
          intro hgt
          exact hnone ⟨x, hx, hgt⟩
        let upperPoint := Classical.choose hexists
        have upper_spec := Classical.choose_spec hexists
        have upper_mem : upperPoint ∈ root := upper_spec.1
        have upper_gt : level < ⟪horizontal, upperPoint⟫ := upper_spec.2
        have hwidth : 0 < width := by
          exact prismWidth_pos horizontal height_pos
        have hmin_lt : ⟪horizontal, bound.minPoint⟫ < level := by
          dsimp only [level]
          linarith
        have hinterface := exists_mem_inner_eq_of_lt root horizontal bound.minPoint
          upperPoint bound.min_mem upper_mem level hmin_lt upper_gt
        let interfacePoint := Classical.choose hinterface
        have interface_spec := Classical.choose_spec hinterface
        have interface_mem : interfacePoint ∈ root := interface_spec.1
        have interface_eq : ⟪horizontal, interfacePoint⟫ = level := interface_spec.2
        let cut : InnerSlabCutData root horizontal level :=
          { lowerPoint := bound.minPoint
            lower_mem := bound.min_mem
            lower_le := le_of_lt hmin_lt
            upperPoint := upperPoint
            upper_mem := upper_mem
            upper_ge := le_of_lt upper_gt
            interfacePoint := interfacePoint
            interface_mem := interface_mem
            interface_eq := interface_eq
            nonconstant := lt_trans hmin_lt upper_gt }
        have lower_min_le : ∀ x ∈ cut.lower,
            ⟪horizontal, bound.minPoint⟫ ≤ ⟪horizontal, x⟫ := by
          intro x hx
          exact bound.min_le x hx.1
        have lower_upper_le : ∀ x ∈ cut.lower,
            ⟪horizontal, x⟫ ≤
              ⟪horizontal, bound.minPoint⟫ + prismWidth horizontal height := by
          intro x hx
          exact hx.2
        let lowerData := skinnyPrismDataOfBounds cut.lower horizontal height height_pos
          bound.minPoint lower_min_le lower_upper_le
        let lowerSubdivision := skinnyLeafSubdivision lowerData
        have upper_min_mem : interfacePoint ∈ cut.upper := by
          exact ⟨interface_mem, ge_of_eq interface_eq⟩
        have upper_min_le : ∀ x ∈ cut.upper,
            ⟪horizontal, interfacePoint⟫ ≤ ⟪horizontal, x⟫ := by
          intro x hx
          rw [interface_eq]
          exact hx.2
        have upper_upper_le : ∀ x ∈ cut.upper,
            ⟪horizontal, x⟫ ≤ ⟪horizontal, interfacePoint⟫ +
              ((steps + 1 : ℕ) : ℝ) * prismWidth horizontal height := by
          intro x hx
          have hbound := bound.upper_le x hx.1
          rw [interface_eq]
          convert hbound using 1
          push_cast
          ring
        let upperBound : PrismSlabBoundData cut.upper horizontal height steps :=
          { minPoint := interfacePoint
            min_mem := upper_min_mem
            min_le := upper_min_le
            upper_le := upper_upper_le }
        let upperSubdivision := ih cut.upper upperBound
        let tree := cut.liftTree height_pos lowerSubdivision.tree upperSubdivision.tree
        exact
          { tree := tree
            leaf_skinny := by
              intro leaf hleaf
              change leaf ∈ lowerSubdivision.tree.leaves ++
                  upperSubdivision.tree.leaves at hleaf
              rw [List.mem_append] at hleaf
              rcases hleaf with hleaf | hleaf
              · exact lowerSubdivision.leaf_skinny leaf hleaf
              · exact upperSubdivision.leaf_skinny leaf hleaf }

noncomputable def skinnyPrismSubdivision {n : ℕ}
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (height_pos : 0 < height) :
    SkinnyPrismSubdivision (slantedPrism root horizontal height) := by
  have hminExists :=
    root.isCompact.exists_isMinOn root.nonempty
      (innerSL ℝ horizontal).continuous.continuousOn
  let minPoint := Classical.choose hminExists
  have minSpec := Classical.choose_spec hminExists
  have min_mem : minPoint ∈ root := minSpec.1
  have min_isMin : IsMinOn (innerSL ℝ horizontal) root minPoint := minSpec.2
  have hmaxExists :=
    root.isCompact.exists_isMaxOn root.nonempty
      (innerSL ℝ horizontal).continuous.continuousOn
  let maxPoint := Classical.choose hmaxExists
  have maxSpec := Classical.choose_spec hmaxExists
  have max_isMax : IsMaxOn (innerSL ℝ horizontal) root maxPoint := maxSpec.2
  have hwidth : 0 < prismWidth horizontal height :=
    prismWidth_pos horizontal height_pos
  have hstepsExists := exists_nat_ge
    ((⟪horizontal, maxPoint⟫ - ⟪horizontal, minPoint⟫) /
      prismWidth horizontal height)
  let steps := Classical.choose hstepsExists
  have hsteps := Classical.choose_spec hstepsExists
  have hspan : ⟪horizontal, maxPoint⟫ - ⟪horizontal, minPoint⟫ ≤
      (steps : ℝ) * prismWidth horizontal height :=
    (div_le_iff₀ hwidth).mp hsteps
  let bound : PrismSlabBoundData root horizontal height steps :=
    { minPoint := minPoint
      min_mem := min_mem
      min_le := by
        intro x hx
        exact min_isMin hx
      upper_le := by
        intro x hx
        have hxmax := max_isMax hx
        change ⟪horizontal, x⟫ ≤ ⟪horizontal, maxPoint⟫ at hxmax
        push_cast
        nlinarith }
  exact skinnyPrismSubdivisionOfBound steps root horizontal height height_pos bound

theorem simpleValuation_slantedPrism_eq_zero_of_lower_classification {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0)
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (height_pos : 0 < height) :
    (f : ConvexBody (E (n + 1)) → ℝ)
      (slantedPrism root horizontal height) = 0 :=
  SkinnyPrismSubdivision.simpleValuation_eq_zero_of_lower_classification
    (skinnyPrismSubdivision root horizontal height height_pos)
    hlower f hsimple hcube

theorem normalizeSimpleValuation_slantedPrism_eq_zero {n : ℕ}
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (root : ConvexBody (E n)) (horizontal : E n) (height : ℝ)
    (height_pos : 0 < height) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ)
      (slantedPrism root horizontal height) = 0 :=
  simpleValuation_slantedPrism_eq_zero_of_lower_classification hlower
    (normalizeSimpleValuation f) (normalizeSimpleValuation_isSimple f hsimple)
    (normalizeSimpleValuation_cube f) root horizontal height height_pos

end Submission
