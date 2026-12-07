import Submission.KlainClassification

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable def slantVector {n : ℕ} (a : E n) (h : ℝ) : E (n + 1) :=
  hyperplaneEmbedding n a + EuclideanSpace.single (Fin.last n) h

@[simp] theorem slantVector_apply_castSucc {n : ℕ} (a : E n) (h : ℝ) (i : Fin n) :
    slantVector a h i.castSucc = a i := by
  simp [slantVector]

@[simp] theorem slantVector_apply_last {n : ℕ} (a : E n) (h : ℝ) :
    slantVector a h (Fin.last n) = h := by
  simp [slantVector]

theorem inner_slantVector_hyperplaneEmbedding {n : ℕ} (a x : E n) (h : ℝ) :
    ⟪slantVector a h, hyperplaneEmbedding n x⟫ = ⟪a, x⟫ := by
  rw [slantVector, inner_add_left]
  simp [PiLp.inner_apply]

theorem inner_slantVector_self {n : ℕ} (a : E n) (h : ℝ) :
    ⟪slantVector a h, slantVector a h⟫ = ⟪a, a⟫ + h ^ 2 := by
  rw [slantVector, inner_add_left, inner_add_right]
  simp [PiLp.inner_apply, pow_two]

theorem slantVector_ne_zero {n : ℕ} (a : E n) {h : ℝ} (hh : h ≠ 0) :
    slantVector a h ≠ 0 := by
  intro hd
  have := congrArg (fun x : E (n + 1) => x (Fin.last n)) hd
  apply hh
  simpa only [slantVector_apply_last, PiLp.zero_apply] using this

theorem inner_slantVector_self_pos {n : ℕ} (a : E n) {h : ℝ} (hh : h ≠ 0) :
    0 < ⟪slantVector a h, slantVector a h⟫ :=
  real_inner_self_pos.mpr (slantVector_ne_zero a hh)

noncomputable def slantedPrismLinearMap (n : ℕ) (a : E n) (h : ℝ) :
    (E n × ℝ) →ₗ[ℝ] E (n + 1) where
  toFun p := hyperplaneEmbedding n p.1 + p.2 • slantVector a h
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply]
    module

@[simp] theorem slantedPrismLinearMap_apply {n : ℕ} (a x : E n) (h t : ℝ) :
    slantedPrismLinearMap n a h (x, t) =
      hyperplaneEmbedding n x + t • slantVector a h := rfl

theorem inner_slantedPrismLinearMap {n : ℕ} (a x : E n) (h t : ℝ) :
    ⟪slantVector a h, slantedPrismLinearMap n a h (x, t)⟫ =
      ⟪a, x⟫ + t * ⟪slantVector a h, slantVector a h⟫ := by
  rw [slantedPrismLinearMap_apply, inner_add_right, inner_smul_right,
    inner_slantVector_hyperplaneEmbedding]

noncomputable def slantedPrism {n : ℕ} (K : ConvexBody (E n))
    (a : E n) (h : ℝ) : ConvexBody (E (n + 1)) where
  carrier := slantedPrismLinearMap n a h '' ((K : Set (E n)) ×ˢ Set.Icc 0 1)
  convex' := (K.convex.prod (convex_Icc (0 : ℝ) 1)).linear_image
    (slantedPrismLinearMap n a h)
  isCompact' := (K.isCompact.prod isCompact_Icc).image
    (slantedPrismLinearMap n a h).continuous_of_finiteDimensional
  nonempty' := by
    obtain ⟨x, hx⟩ := K.nonempty
    exact ⟨slantedPrismLinearMap n a h (x, 0), ⟨(x, 0), ⟨hx, by simp⟩, rfl⟩⟩

@[simp] theorem coe_slantedPrism {n : ℕ} (K : ConvexBody (E n))
    (a : E n) (h : ℝ) :
    (slantedPrism K a h : Set (E (n + 1))) =
      slantedPrismLinearMap n a h '' ((K : Set (E n)) ×ˢ Set.Icc 0 1) := rfl

structure SkinnyPrismCutData (n : ℕ) where
  base : ConvexBody (E n)
  horizontal : E n
  height : ℝ
  height_pos : 0 < height
  level : ℝ
  lower_bound : ∀ x ∈ base, ⟪horizontal, x⟫ ≤ level
  upper_bound : ∀ x ∈ base,
    level ≤ ⟪horizontal, x⟫ +
      ⟪slantVector horizontal height, slantVector horizontal height⟫

namespace SkinnyPrismCutData

noncomputable def direction {n : ℕ} (data : SkinnyPrismCutData n) : E (n + 1) :=
  slantVector data.horizontal data.height

noncomputable def lengthSq {n : ℕ} (data : SkinnyPrismCutData n) : ℝ :=
  ⟪data.direction, data.direction⟫

theorem direction_ne_zero {n : ℕ} (data : SkinnyPrismCutData n) :
    data.direction ≠ 0 :=
  slantVector_ne_zero data.horizontal data.height_pos.ne'

theorem lengthSq_pos {n : ℕ} (data : SkinnyPrismCutData n) :
    0 < data.lengthSq := real_inner_self_pos.mpr data.direction_ne_zero

noncomputable def coordinate {n : ℕ} (data : SkinnyPrismCutData n) :
    E (n + 1) →ₗ[ℝ] ℝ :=
  (innerSL ℝ data.direction).toLinearMap

@[simp] theorem coordinate_apply {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E (n + 1)) :
    data.coordinate x = ⟪data.direction, x⟫ := rfl

noncomputable def lower {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E (n + 1)) where
  carrier := (slantedPrism data.base data.horizontal data.height : Set (E (n + 1))) ∩
    data.coordinate ⁻¹' Set.Iic data.level
  convex' := (slantedPrism data.base data.horizontal data.height).convex.inter
    ((convex_Iic data.level).linear_preimage data.coordinate)
  isCompact' := (slantedPrism data.base data.horizontal data.height).isCompact.inter_right
    (isClosed_Iic.preimage data.coordinate.continuous_of_finiteDimensional)
  nonempty' := by
    obtain ⟨x, hx⟩ := data.base.nonempty
    refine ⟨slantedPrismLinearMap n data.horizontal data.height (x, 0), ?_, ?_⟩
    · exact ⟨(x, 0), ⟨hx, by simp⟩, rfl⟩
    · change ⟪data.direction,
        slantedPrismLinearMap n data.horizontal data.height (x, 0)⟫ ≤ data.level
      rw [direction, inner_slantedPrismLinearMap]
      simpa using data.lower_bound x hx

noncomputable def upper {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E (n + 1)) where
  carrier := (slantedPrism data.base data.horizontal data.height : Set (E (n + 1))) ∩
    data.coordinate ⁻¹' Set.Ici data.level
  convex' := (slantedPrism data.base data.horizontal data.height).convex.inter
    ((convex_Ici data.level).linear_preimage data.coordinate)
  isCompact' := (slantedPrism data.base data.horizontal data.height).isCompact.inter_right
    (isClosed_Ici.preimage data.coordinate.continuous_of_finiteDimensional)
  nonempty' := by
    obtain ⟨x, hx⟩ := data.base.nonempty
    refine ⟨slantedPrismLinearMap n data.horizontal data.height (x, 1), ?_, ?_⟩
    · exact ⟨(x, 1), ⟨hx, by simp⟩, rfl⟩
    · change data.level ≤ ⟪data.direction,
        slantedPrismLinearMap n data.horizontal data.height (x, 1)⟫
      rw [direction, inner_slantedPrismLinearMap]
      simpa using data.upper_bound x hx

noncomputable def interfaceParameter {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E n) : ℝ :=
  (data.level - ⟪data.horizontal, x⟫) / data.lengthSq

theorem interfaceParameter_nonneg {n : ℕ} (data : SkinnyPrismCutData n)
    {x : E n} (hx : x ∈ data.base) :
    0 ≤ data.interfaceParameter x := by
  exact div_nonneg (sub_nonneg.mpr (data.lower_bound x hx)) data.lengthSq_pos.le

theorem interfaceParameter_le_one {n : ℕ} (data : SkinnyPrismCutData n)
    {x : E n} (hx : x ∈ data.base) :
    data.interfaceParameter x ≤ 1 := by
  rw [interfaceParameter, div_le_one data.lengthSq_pos]
  have := data.upper_bound x hx
  change data.level ≤ ⟪data.horizontal, x⟫ + data.lengthSq at this
  linarith

theorem coordinate_interfacePoint {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E n) :
    data.coordinate (slantedPrismLinearMap n data.horizontal data.height
      (x, data.interfaceParameter x)) = data.level := by
  rw [coordinate_apply, direction, inner_slantedPrismLinearMap]
  change ⟪data.horizontal, x⟫ +
    data.interfaceParameter x * data.lengthSq = data.level
  rw [interfaceParameter, div_mul_cancel₀]
  · ring
  · exact data.lengthSq_pos.ne'

noncomputable def interface {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E (n + 1)) where
  carrier := (slantedPrism data.base data.horizontal data.height : Set (E (n + 1))) ∩
    data.coordinate ⁻¹' ({data.level} : Set ℝ)
  convex' := (slantedPrism data.base data.horizontal data.height).convex.inter
    ((convex_singleton data.level).linear_preimage data.coordinate)
  isCompact' := (slantedPrism data.base data.horizontal data.height).isCompact.inter_right
    (isClosed_singleton.preimage data.coordinate.continuous_of_finiteDimensional)
  nonempty' := by
    obtain ⟨x, hx⟩ := data.base.nonempty
    refine ⟨slantedPrismLinearMap n data.horizontal data.height
      (x, data.interfaceParameter x), ?_, ?_⟩
    · exact ⟨(x, data.interfaceParameter x),
        ⟨hx, ⟨data.interfaceParameter_nonneg hx, data.interfaceParameter_le_one hx⟩⟩, rfl⟩
    · exact data.coordinate_interfacePoint x

theorem union_eq {n : ℕ} (data : SkinnyPrismCutData n) :
    (slantedPrism data.base data.horizontal data.height : Set (E (n + 1))) =
      (data.lower : Set (E (n + 1))) ∪ (data.upper : Set (E (n + 1))) := by
  ext x
  change x ∈ slantedPrism data.base data.horizontal data.height ↔
    (x ∈ slantedPrism data.base data.horizontal data.height ∧ data.coordinate x ≤ data.level) ∨
      (x ∈ slantedPrism data.base data.horizontal data.height ∧ data.level ≤ data.coordinate x)
  constructor
  · intro hx
    rcases le_total (data.coordinate x) data.level with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  · rintro (h | h) <;> exact h.1

theorem inter_eq {n : ℕ} (data : SkinnyPrismCutData n) :
    (data.interface : Set (E (n + 1))) =
      (data.lower : Set (E (n + 1))) ∩ (data.upper : Set (E (n + 1))) := by
  ext x
  rw [Set.mem_inter_iff]
  change (x ∈ slantedPrism data.base data.horizontal data.height ∧
      data.coordinate x = data.level) ↔
    (x ∈ slantedPrism data.base data.horizontal data.height ∧
      data.coordinate x ≤ data.level) ∧
    (x ∈ slantedPrism data.base data.horizontal data.height ∧
      data.level ≤ data.coordinate x)
  constructor
  · rintro ⟨hx, hxc⟩
    exact ⟨⟨hx, hxc.le⟩, ⟨hx, hxc.ge⟩⟩
  · rintro ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩
    exact ⟨hx, le_antisymm hle hge⟩

noncomputable def cutHyperplane {n : ℕ} (data : SkinnyPrismCutData n) :
    AffineSubspace ℝ (E (n + 1)) :=
  AffineSubspace.mk'
    ((data.level / data.lengthSq) • data.direction)
    (LinearMap.ker data.coordinate)

@[simp] theorem mem_cutHyperplane_iff {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E (n + 1)) :
    x ∈ data.cutHyperplane ↔ data.coordinate x = data.level := by
  rw [cutHyperplane, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change ⟪data.direction,
      x - (data.level / data.lengthSq) • data.direction⟫ = 0 ↔ _
  rw [inner_sub_right, inner_smul_right]
  change data.coordinate x -
    (data.level / data.lengthSq) * data.lengthSq = 0 ↔ _
  rw [div_mul_cancel₀ _ data.lengthSq_pos.ne']
  exact sub_eq_zero

theorem cutHyperplane_ne_top {n : ℕ} (data : SkinnyPrismCutData n) :
    data.cutHyperplane ≠ ⊤ := by
  let x : E (n + 1) :=
    ((data.level / data.lengthSq) + 1) • data.direction
  have hx : data.coordinate x ≠ data.level := by
    change ⟪data.direction,
      ((data.level / data.lengthSq) + 1) • data.direction⟫ ≠ data.level
    rw [inner_smul_right]
    change (((data.level / data.lengthSq) + 1) * data.lengthSq) ≠ data.level
    rw [add_mul, div_mul_cancel₀ _ data.lengthSq_pos.ne', one_mul]
    linarith [data.lengthSq_pos]
  intro htop
  apply hx
  apply (data.mem_cutHyperplane_iff x).mp
  rw [htop]
  exact AffineSubspace.mem_top ℝ _ _

theorem interface_affineSpan_ne_top {n : ℕ} (data : SkinnyPrismCutData n) :
    affineSpan ℝ (data.interface : Set (E (n + 1))) ≠ ⊤ := by
  have hsubset : (data.interface : Set (E (n + 1))) ⊆ data.cutHyperplane := by
    intro x hx
    apply (data.mem_cutHyperplane_iff x).2
    change x ∈ slantedPrism data.base data.horizontal data.height ∧
      data.coordinate x = data.level at hx
    exact hx.2
  have hle : affineSpan ℝ (data.interface : Set (E (n + 1))) ≤ data.cutHyperplane :=
    affineSpan_le.mpr hsubset
  intro htop
  apply data.cutHyperplane_ne_top
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def sourceTree {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexCutTree (slantedPrism data.base data.horizontal data.height) :=
  .split (slantedPrism data.base data.horizontal data.height)
    data.interface data.lower data.upper data.union_eq data.inter_eq
    data.interface_affineSpan_ne_top (.leaf data.lower) (.leaf data.upper)

noncomputable def rearrangedLinearMap {n : ℕ} (data : SkinnyPrismCutData n) :
    (E n × ℝ) →ₗ[ℝ] E (n + 1) where
  toFun p := hyperplaneEmbedding n p.1 +
    (p.2 - ⟪data.horizontal, p.1⟫ / data.lengthSq) • data.direction
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, inner_add_right]
    module
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
      inner_smul_right]
    module

noncomputable def rearrangedAffineMap {n : ℕ} (data : SkinnyPrismCutData n) :
    (E n × ℝ) →ᵃ[ℝ] E (n + 1) :=
  AffineMap.mk
    (fun p => data.rearrangedLinearMap p +
      (data.level / data.lengthSq) • data.direction)
    data.rearrangedLinearMap
    (by
      intro p v
      simp only [vadd_eq_add, map_add]
      abel)

@[simp] theorem rearrangedAffineMap_apply {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E n) (s : ℝ) :
    data.rearrangedAffineMap (x, s) = hyperplaneEmbedding n x +
      (data.interfaceParameter x + s) • data.direction := by
  change hyperplaneEmbedding n x +
      (s - ⟪data.horizontal, x⟫ / data.lengthSq) • data.direction +
      (data.level / data.lengthSq) • data.direction = _
  rw [interfaceParameter]
  module

theorem rearranged_eq_slantedPrismParameter {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E n) (s : ℝ) :
    data.rearrangedAffineMap (x, s) =
      slantedPrismLinearMap n data.horizontal data.height
        (x, data.interfaceParameter x + s) := by
  rw [rearrangedAffineMap_apply]
  rfl

theorem coordinate_rearranged {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E n) (s : ℝ) :
    data.coordinate (data.rearrangedAffineMap (x, s)) =
      data.level + s * data.lengthSq := by
  rw [rearranged_eq_slantedPrismParameter, coordinate_apply, direction,
    inner_slantedPrismLinearMap]
  change ⟪data.horizontal, x⟫ +
      (data.interfaceParameter x + s) * data.lengthSq = _
  rw [add_mul, interfaceParameter, div_mul_cancel₀ _ data.lengthSq_pos.ne']
  ring

noncomputable def rearranged {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E (n + 1)) where
  carrier := data.rearrangedAffineMap '' ((data.base : Set (E n)) ×ˢ Set.Icc 0 1)
  convex' := data.base.convex.prod (convex_Icc (0 : ℝ) 1) |>.affine_image
    data.rearrangedAffineMap
  isCompact' := (data.base.isCompact.prod isCompact_Icc).image
    data.rearrangedAffineMap.continuous_of_finiteDimensional
  nonempty' := by
    obtain ⟨x, hx⟩ := data.base.nonempty
    exact ⟨data.rearrangedAffineMap (x, 0), ⟨(x, 0), ⟨hx, by simp⟩, rfl⟩⟩

theorem slantedPrism_add_direction {n : ℕ} (data : SkinnyPrismCutData n)
    (x : E n) (t : ℝ) :
    slantedPrismLinearMap n data.horizontal data.height (x, t) + data.direction =
      slantedPrismLinearMap n data.horizontal data.height (x, t + 1) := by
  rw [slantedPrismLinearMap_apply, slantedPrismLinearMap_apply]
  change hyperplaneEmbedding n x + t • data.direction + data.direction =
    hyperplaneEmbedding n x + (t + 1) • data.direction
  module

@[simp] theorem slantedPrismLinearMap_apply_last {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E n) (t : ℝ) :
    slantedPrismLinearMap n data.horizontal data.height (x, t) (Fin.last n) =
      t * data.height := by
  simp [slantedPrismLinearMap_apply]

noncomputable def translatedLower {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E (n + 1)) :=
  translateBody data.lower data.direction

theorem rearranged_union {n : ℕ} (data : SkinnyPrismCutData n) :
    (data.rearranged : Set (E (n + 1))) =
      (data.upper : Set (E (n + 1))) ∪ (data.translatedLower : Set (E (n + 1))) := by
  ext y
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hxK, hsI⟩, rfl⟩
    by_cases ht : data.interfaceParameter x + s ≤ 1
    · left
      constructor
      · refine ⟨(x, data.interfaceParameter x + s), ⟨hxK, ?_⟩, ?_⟩
        · exact ⟨add_nonneg (data.interfaceParameter_nonneg hxK) hsI.1, ht⟩
        · exact (data.rearranged_eq_slantedPrismParameter x s).symm
      · change data.level ≤ data.coordinate (data.rearrangedAffineMap (x, s))
        rw [data.coordinate_rearranged x s]
        exact le_add_of_nonneg_right (mul_nonneg hsI.1 data.lengthSq_pos.le)
    · right
      rw [translatedLower, coe_translateBody]
      let t := data.interfaceParameter x + s - 1
      refine ⟨slantedPrismLinearMap n data.horizontal data.height (x, t), ?_, ?_⟩
      · constructor
        · refine ⟨(x, t), ⟨hxK, ?_⟩, rfl⟩
          constructor
          · dsimp only [t]
            linarith [lt_of_not_ge ht]
          · dsimp only [t]
            linarith [data.interfaceParameter_le_one hxK, hsI.2]
        · change data.coordinate
            (slantedPrismLinearMap n data.horizontal data.height (x, t)) ≤ data.level
          rw [coordinate_apply, direction, inner_slantedPrismLinearMap]
          change ⟪data.horizontal, x⟫ + t * data.lengthSq ≤ data.level
          dsimp only [t]
          have hparam := data.coordinate_interfacePoint x
          rw [coordinate_apply, direction, inner_slantedPrismLinearMap] at hparam
          change ⟪data.horizontal, x⟫ +
            data.interfaceParameter x * data.lengthSq = data.level at hparam
          nlinarith [hsI.2, data.lengthSq_pos]
      · change slantedPrismLinearMap n data.horizontal data.height (x, t) +
          data.direction = data.rearrangedAffineMap (x, s)
        rw [data.slantedPrism_add_direction x t]
        dsimp only [t]
        rw [data.rearranged_eq_slantedPrismParameter x s]
        congr 2
        ring
  · rintro (hy | hy)
    · rcases hy with ⟨⟨⟨x, t⟩, ⟨hxK, htI⟩, rfl⟩, htcoord⟩
      let s := t - data.interfaceParameter x
      refine ⟨(x, s), ⟨hxK, ?_⟩, ?_⟩
      · constructor
        · have hparam := data.coordinate_interfacePoint x
          change data.level ≤ data.coordinate
            (slantedPrismLinearMap n data.horizontal data.height (x, t)) at htcoord
          rw [coordinate_apply, direction, inner_slantedPrismLinearMap] at htcoord hparam
          change data.level ≤ ⟪data.horizontal, x⟫ + t * data.lengthSq at htcoord
          change ⟪data.horizontal, x⟫ +
            data.interfaceParameter x * data.lengthSq = data.level at hparam
          dsimp only [s]
          nlinarith [data.lengthSq_pos]
        · dsimp only [s]
          linarith [htI.2, data.interfaceParameter_nonneg hxK]
      · rw [data.rearranged_eq_slantedPrismParameter x s]
        dsimp only [s]
        congr 2
        ring
    · rw [translatedLower, coe_translateBody] at hy
      rcases hy with ⟨_, ⟨⟨⟨x, t⟩, ⟨hxK, htI⟩, rfl⟩, htcoord⟩, rfl⟩
      let s := t + 1 - data.interfaceParameter x
      refine ⟨(x, s), ⟨hxK, ?_⟩, ?_⟩
      · constructor
        · dsimp only [s]
          linarith [htI.1, data.interfaceParameter_le_one hxK]
        · have hparam := data.coordinate_interfacePoint x
          change data.coordinate
            (slantedPrismLinearMap n data.horizontal data.height (x, t)) ≤ data.level at htcoord
          rw [coordinate_apply, direction, inner_slantedPrismLinearMap] at htcoord hparam
          change ⟪data.horizontal, x⟫ + t * data.lengthSq ≤ data.level at htcoord
          change ⟪data.horizontal, x⟫ +
            data.interfaceParameter x * data.lengthSq = data.level at hparam
          dsimp only [s]
          nlinarith [data.lengthSq_pos]
      · change data.rearrangedAffineMap (x, s) =
          slantedPrismLinearMap n data.horizontal data.height (x, t) + data.direction
        rw [data.rearranged_eq_slantedPrismParameter x s,
          data.slantedPrism_add_direction x t]
        dsimp only [s]
        congr 2
        ring

noncomputable def topFace {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E (n + 1)) :=
  translateBody (hyperplaneBody data.base) data.direction

theorem rearranged_inter {n : ℕ} (data : SkinnyPrismCutData n) :
    (data.topFace : Set (E (n + 1))) =
      (data.translatedLower : Set (E (n + 1))) ∩ (data.upper : Set (E (n + 1))) := by
  ext y
  rw [Set.mem_inter_iff]
  constructor
  · rw [topFace, coe_translateBody]
    rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
    constructor
    · rw [translatedLower, coe_translateBody]
      refine ⟨slantedPrismLinearMap n data.horizontal data.height (x, 0), ?_, ?_⟩
      · constructor
        · exact ⟨(x, 0), ⟨hxK, by simp⟩, rfl⟩
        · change data.coordinate
            (slantedPrismLinearMap n data.horizontal data.height (x, 0)) ≤ data.level
          rw [coordinate_apply, direction, inner_slantedPrismLinearMap]
          simpa using data.lower_bound x hxK
      · simp [slantedPrismLinearMap_apply]
    · constructor
      · refine ⟨(x, 1), ⟨hxK, by simp⟩, ?_⟩
        simp [slantedPrismLinearMap_apply, direction]
      · change data.level ≤ data.coordinate
          (hyperplaneEmbedding n x + data.direction)
        rw [show hyperplaneEmbedding n x + data.direction =
            slantedPrismLinearMap n data.horizontal data.height (x, 1) by
          simp [slantedPrismLinearMap_apply, direction],
          coordinate_apply, direction, inner_slantedPrismLinearMap]
        simpa using data.upper_bound x hxK
  · rintro ⟨hlower, hupper⟩
    rw [translatedLower, coe_translateBody] at hlower
    rcases hlower with
      ⟨_, ⟨⟨⟨xLower, tLower⟩, ⟨hxLower, htLower⟩, rfl⟩, _⟩, hlowerEq⟩
    rcases hupper with
      ⟨⟨⟨xUpper, tUpper⟩, ⟨hxUpper, htUpper⟩, rfl⟩, _⟩
    have hlast := congrArg (fun z : E (n + 1) => z (Fin.last n)) hlowerEq
    simp only [PiLp.add_apply, data.slantedPrismLinearMap_apply_last,
      slantVector_apply_last, direction] at hlast
    have htUpperOne : tUpper = 1 := by
      nlinarith [htUpper.2, htLower.1, data.height_pos]
    subst tUpper
    rw [topFace, coe_translateBody]
    exact ⟨hyperplaneEmbedding n xUpper, ⟨xUpper, hxUpper, rfl⟩, by
      simp [slantedPrismLinearMap_apply, direction]⟩

theorem topFace_affineSpan_ne_top {n : ℕ} (data : SkinnyPrismCutData n) :
    affineSpan ℝ (data.topFace : Set (E (n + 1))) ≠ ⊤ := by
  have hsubset : (data.topFace : Set (E (n + 1))) ⊆
      boxCoordinateHyperplane (Fin.last n) data.height.toNNReal := by
    intro y hy
    rw [topFace, coe_translateBody] at hy
    rcases hy with ⟨_, ⟨x, _, rfl⟩, rfl⟩
    apply (mem_boxCoordinateHyperplane_iff (Fin.last n) data.height.toNNReal _).2
    simp [direction, Real.toNNReal_of_nonneg data.height_pos.le]
  have hle : affineSpan ℝ (data.topFace : Set (E (n + 1))) ≤
      boxCoordinateHyperplane (Fin.last n) data.height.toNNReal := affineSpan_le.mpr hsubset
  intro htop
  apply boxCoordinateHyperplane_ne_top (Fin.last n) data.height.toNNReal
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def targetTree {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexCutTree data.rearranged :=
  .split data.rearranged data.topFace data.translatedLower data.upper
    (by rw [data.rearranged_union, Set.union_comm]) data.rearranged_inter
    data.topFace_affineSpan_ne_top (.leaf data.translatedLower) (.leaf data.upper)

noncomputable def equidecomposition {n : ℕ} (data : SkinnyPrismCutData n) :
    TranslationEquidecomposition data.sourceTree data.targetTree where
  pairs := [(data.lower, data.translatedLower), (data.upper, data.upper)]
  source_perm := by simp [sourceTree]
  target_perm := by simp [targetTree]
  translated := by
    intro pair hpair
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl | rfl
    · exact ⟨data.direction, rfl⟩
    · refine ⟨0, ?_⟩
      ext x
      simp

theorem valuation_slantedPrism_eq_rearranged {n : ℕ}
    (data : SkinnyPrismCutData n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ)) :
    (f : ConvexBody (E (n + 1)) → ℝ)
        (slantedPrism data.base data.horizontal data.height) =
      (f : ConvexBody (E (n + 1)) → ℝ) data.rearranged :=
  data.equidecomposition.valuation_eq f hsimple

theorem rawNormalIsometry_direction_apply_castSucc {n : ℕ}
    (data : SkinnyPrismCutData n) (i : Fin n) :
    hyperplaneIsometryOfNormal n data.direction_ne_zero data.direction i.castSucc = 0 := by
  letI : Fact (Module.finrank ℝ (E (n + 1)) = n + 1) := ⟨by simp⟩
  let source : Submodule ℝ (E (n + 1)) := (ℝ ∙ data.direction)ᗮ
  let coordinates : source ≃ₗᵢ[ℝ] E n :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n data.direction_ne_zero).repr
  let sx : source := coordinates.symm (EuclideanSpace.single i 1)
  have hmap : hyperplaneIsometryOfNormal n data.direction_ne_zero
      (sx : E (n + 1)) = hyperplaneEmbedding n (EuclideanSpace.single i 1) := by
    change (((hyperplaneEmbedding n).comp coordinates.toLinearIsometry).extend
      (sx : E (n + 1))) = _
    rw [LinearIsometry.extend_apply]
    change hyperplaneEmbedding n (coordinates sx) = _
    rw [coordinates.apply_symm_apply]
  have hinner := (hyperplaneIsometryOfNormal n data.direction_ne_zero).inner_map_map
    data.direction (sx : E (n + 1))
  rw [hmap] at hinner
  have hsxorth : ⟪data.direction, (sx : E (n + 1))⟫ = 0 := by
    have hs := sx.property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hs
    simpa [real_inner_comm] using hs
  rw [hsxorth] at hinner
  have hcoord :
      ⟪hyperplaneIsometryOfNormal n data.direction_ne_zero data.direction,
        hyperplaneEmbedding n (EuclideanSpace.single i 1)⟫ =
      hyperplaneIsometryOfNormal n data.direction_ne_zero data.direction i.castSucc := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [hyperplaneEmbedding, hyperplaneEmbeddingLinearMap]
  rw [hcoord] at hinner
  exact hinner

noncomputable def rawNormalScalar {n : ℕ} (data : SkinnyPrismCutData n) : ℝ :=
  hyperplaneIsometryOfNormal n data.direction_ne_zero data.direction (Fin.last n)

theorem rawNormalIsometry_direction {n : ℕ} (data : SkinnyPrismCutData n) :
    hyperplaneIsometryOfNormal n data.direction_ne_zero data.direction =
      EuclideanSpace.single (Fin.last n) data.rawNormalScalar := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [rawNormalScalar]
  · rw [data.rawNormalIsometry_direction_apply_castSucc]
    simp

theorem rawNormalScalar_ne_zero {n : ℕ} (data : SkinnyPrismCutData n) :
    data.rawNormalScalar ≠ 0 := by
  intro hzero
  have hmapzero :
      hyperplaneIsometryOfNormal n data.direction_ne_zero data.direction = 0 := by
    rw [data.rawNormalIsometry_direction, hzero]
    simp
  exact data.direction_ne_zero
    ((hyperplaneIsometryOfNormal n data.direction_ne_zero).injective (by
      simpa using hmapzero))

noncomputable def normalIsometry {n : ℕ} (data : SkinnyPrismCutData n) :
    E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) :=
  if 0 ≤ data.rawNormalScalar then
    hyperplaneIsometryOfNormal n data.direction_ne_zero
  else
    (hyperplaneIsometryOfNormal n data.direction_ne_zero).trans (LinearIsometryEquiv.neg ℝ)

noncomputable def normalHeight {n : ℕ} (data : SkinnyPrismCutData n) : ℝ≥0 :=
  ⟨|data.rawNormalScalar|, abs_nonneg _⟩

theorem normalHeight_pos {n : ℕ} (data : SkinnyPrismCutData n) :
    0 < data.normalHeight := by
  change 0 < |data.rawNormalScalar|
  exact abs_pos.mpr data.rawNormalScalar_ne_zero

theorem normalIsometry_direction {n : ℕ} (data : SkinnyPrismCutData n) :
    data.normalIsometry data.direction =
      EuclideanSpace.single (Fin.last n) (data.normalHeight : ℝ) := by
  change data.normalIsometry data.direction =
    EuclideanSpace.single (Fin.last n) |data.rawNormalScalar|
  by_cases hsign : 0 ≤ data.rawNormalScalar
  · rw [normalIsometry, if_pos hsign, data.rawNormalIsometry_direction]
    simp [abs_of_nonneg hsign]
  · rw [normalIsometry, if_neg hsign, LinearIsometryEquiv.trans_apply,
      data.rawNormalIsometry_direction]
    rw [abs_of_neg (lt_of_not_ge hsign)]
    ext j
    by_cases hj : j = Fin.last n <;> simp [hj]

theorem normalIsometry_apply_last_of_orthogonal {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E (n + 1))
    (hx : x ∈ (ℝ ∙ data.direction)ᗮ) :
    data.normalIsometry x (Fin.last n) = 0 := by
  by_cases hsign : 0 ≤ data.rawNormalScalar
  · rw [normalIsometry, if_pos hsign]
    exact hyperplaneIsometryOfNormal_apply_last n data.direction_ne_zero x hx
  · rw [normalIsometry, if_neg hsign, LinearIsometryEquiv.trans_apply]
    simp [hyperplaneIsometryOfNormal_apply_last n data.direction_ne_zero x hx]

noncomputable def originShift {n : ℕ} (data : SkinnyPrismCutData n) : E (n + 1) :=
  (data.level / data.lengthSq) • data.direction

noncomputable def orthogonalBaseLinearMap {n : ℕ} (data : SkinnyPrismCutData n) :
    E n →ₗ[ℝ] E (n + 1) where
  toFun x := hyperplaneEmbedding n x -
    (⟪data.horizontal, x⟫ / data.lengthSq) • data.direction
  map_add' x y := by
    simp only [map_add, inner_add_right]
    module
  map_smul' c x := by
    simp only [map_smul, inner_smul_right, RingHom.id_apply]
    module

@[simp] theorem orthogonalBaseLinearMap_apply {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E n) :
    data.orthogonalBaseLinearMap x = hyperplaneEmbedding n x -
      (⟪data.horizontal, x⟫ / data.lengthSq) • data.direction := rfl

theorem rearrangedAffineMap_sub_originShift {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E n) (s : ℝ) :
    data.rearrangedAffineMap (x, s) - data.originShift =
      data.orthogonalBaseLinearMap x + s • data.direction := by
  rw [data.rearrangedAffineMap_apply, orthogonalBaseLinearMap_apply,
    originShift, interfaceParameter]
  module

theorem orthogonalBaseLinearMap_mem_orthogonal {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E n) :
    data.orthogonalBaseLinearMap x ∈ (ℝ ∙ data.direction)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
  rw [real_inner_comm]
  rw [orthogonalBaseLinearMap_apply, inner_sub_right, inner_smul_right,
    direction, inner_slantVector_hyperplaneEmbedding]
  change ⟪data.horizontal, x⟫ -
    (⟪data.horizontal, x⟫ / data.lengthSq) * data.lengthSq = 0
  rw [div_mul_cancel₀ _ data.lengthSq_pos.ne']
  ring

noncomputable def normalBaseMap {n : ℕ} (data : SkinnyPrismCutData n) :
    E n →ₗ[ℝ] E n :=
  (hyperplaneProjectionLinearMap n).comp
    (data.normalIsometry.toLinearMap.comp data.orthogonalBaseLinearMap)

noncomputable def rightBase {n : ℕ} (data : SkinnyPrismCutData n) :
    ConvexBody (E n) where
  carrier := data.normalBaseMap '' (data.base : Set (E n))
  convex' := data.base.convex.linear_image data.normalBaseMap
  isCompact' := data.base.isCompact.image
    data.normalBaseMap.continuous_of_finiteDimensional
  nonempty' := data.base.nonempty.image _

@[simp] theorem coe_rightBase {n : ℕ} (data : SkinnyPrismCutData n) :
    (data.rightBase : Set (E n)) = data.normalBaseMap '' (data.base : Set (E n)) := rfl

theorem normalIsometry_orthogonalBase_last {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E n) :
    data.normalIsometry (data.orthogonalBaseLinearMap x) (Fin.last n) = 0 :=
  data.normalIsometry_apply_last_of_orthogonal _
    (data.orthogonalBaseLinearMap_mem_orthogonal x)

theorem normalIsometry_rearranged_sub_originShift {n : ℕ}
    (data : SkinnyPrismCutData n) (x : E n) (s : ℝ) :
    data.normalIsometry (data.rearrangedAffineMap (x, s) - data.originShift) =
      cylinderLinearMap n (data.normalBaseMap x, s * (data.normalHeight : ℝ)) := by
  rw [data.rearrangedAffineMap_sub_originShift, map_add, map_smul,
    data.normalIsometry_direction]
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [PiLp.add_apply, cylinderLinearMap_apply_last,
      data.normalIsometry_orthogonalBase_last]
    simp
  · rw [PiLp.add_apply, cylinderLinearMap_apply_castSucc]
    rw [PiLp.smul_apply]
    have hsingle :
        (EuclideanSpace.single (Fin.last n) (data.normalHeight : ℝ) : E (n + 1))
          i.castSucc = 0 := by simp
    rw [hsingle, smul_zero, add_zero]
    rfl

theorem normalRearranged_eq_verticalCylinder {n : ℕ}
    (data : SkinnyPrismCutData n) :
    linearIsometryBody data.normalIsometry
        (translateBody data.rearranged (-data.originShift)) =
      verticalCylinder data.rightBase data.normalHeight := by
  have hheight : 0 < (data.normalHeight : ℝ) := by
    exact data.normalHeight_pos
  ext y
  rw [coe_linearIsometryBody, coe_translateBody, coe_verticalCylinder]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩, rfl⟩
    refine ⟨(data.normalBaseMap x, s * (data.normalHeight : ℝ)), ?_, ?_⟩
    · constructor
      · exact ⟨x, hx, rfl⟩
      · constructor
        · exact mul_nonneg hs.1 hheight.le
        · nlinarith [hs.2]
    · simpa only [sub_eq_add_neg] using
        (data.normalIsometry_rearranged_sub_originShift x s).symm
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    rcases hu with ⟨x, hx, rfl⟩
    let s := t / (data.normalHeight : ℝ)
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg ht.1 hheight.le
      · exact (div_le_one hheight).2 ht.2
    refine ⟨data.rearrangedAffineMap (x, s) + (-data.originShift), ?_, ?_⟩
    · exact ⟨data.rearrangedAffineMap (x, s),
        ⟨⟨(x, s), ⟨hx, hs⟩, rfl⟩, rfl⟩⟩
    · rw [show data.rearrangedAffineMap (x, s) + (-data.originShift) =
          data.rearrangedAffineMap (x, s) - data.originShift by abel,
        data.normalIsometry_rearranged_sub_originShift]
      dsimp only [s]
      rw [div_mul_cancel₀ _ hheight.ne']

theorem simpleValuation_rearranged_eq_zero_of_lower_classification {n : ℕ}
    (data : SkinnyPrismCutData n) (hlower : NormalizedSimpleClassification n)
    (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0) :
    (f : ConvexBody (E (n + 1)) → ℝ) data.rearranged = 0 := by
  let shifted := translateBody data.rearranged (-data.originShift)
  let transformed := linearIsometryBody data.normalIsometry shifted
  calc
    (f : ConvexBody (E (n + 1)) → ℝ) data.rearranged =
        (f : ConvexBody (E (n + 1)) → ℝ) shifted := by
      symm
      exact valuation_translateBody f data.rearranged (-data.originShift)
    _ = (f : ConvexBody (E (n + 1)) → ℝ) transformed := by
      symm
      exact valuation_linearIsometryBody f data.normalIsometry shifted
    _ = (f : ConvexBody (E (n + 1)) → ℝ)
        (verticalCylinder data.rightBase data.normalHeight) := by
      apply congrArg (f : ConvexBody (E (n + 1)) → ℝ)
      exact data.normalRearranged_eq_verticalCylinder
    _ = 0 := simpleValuation_verticalCylinder_eq_zero_of_lower_classification
      f hsimple hcube hlower data.rightBase data.normalHeight

theorem simpleValuation_slantedPrism_eq_zero_of_skinny {n : ℕ}
    (data : SkinnyPrismCutData n) (hlower : NormalizedSimpleClassification n)
    (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0) :
    (f : ConvexBody (E (n + 1)) → ℝ)
      (slantedPrism data.base data.horizontal data.height) = 0 := by
  rw [data.valuation_slantedPrism_eq_rearranged f hsimple]
  exact data.simpleValuation_rearranged_eq_zero_of_lower_classification
    hlower f hsimple hcube

end SkinnyPrismCutData

structure SkinnyPrismSubdivision {n : ℕ} (root : ConvexBody (E (n + 1))) where
  tree : ConvexCutTree root
  leaf_skinny : ∀ leaf ∈ tree.leaves,
    ∃ data : SkinnyPrismCutData n,
      leaf = slantedPrism data.base data.horizontal data.height

theorem SkinnyPrismSubdivision.simpleValuation_eq_zero_of_lower_classification
    {n : ℕ} {root : ConvexBody (E (n + 1))}
    (subdivision : SkinnyPrismSubdivision root)
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ)
      (coordinateUnitCube (n + 1)) = 0) :
    (f : ConvexBody (E (n + 1)) → ℝ) root = 0 := by
  rw [subdivision.tree.simpleValuation_eq_sum f hsimple]
  have hvalues : subdivision.tree.leaves.map
      (f : ConvexBody (E (n + 1)) → ℝ) =
      subdivision.tree.leaves.map (fun _ => (0 : ℝ)) := by
    apply List.map_congr_left
    intro leaf hleaf
    obtain ⟨data, rfl⟩ := subdivision.leaf_skinny leaf hleaf
    exact data.simpleValuation_slantedPrism_eq_zero_of_skinny
      hlower f hsimple hcube
  rw [hvalues]
  simp

theorem SkinnyPrismSubdivision.normalizeSimpleValuation_eq_zero
    {n : ℕ} {root : ConvexBody (E (n + 1))}
    (subdivision : SkinnyPrismSubdivision root)
    (hlower : NormalizedSimpleClassification n) (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ)) :
    (normalizeSimpleValuation f : ConvexBody (E (n + 1)) → ℝ) root = 0 :=
  subdivision.simpleValuation_eq_zero_of_lower_classification hlower
    (normalizeSimpleValuation f) (normalizeSimpleValuation_isSimple f hsimple)
    (normalizeSimpleValuation_cube f)

end Submission
