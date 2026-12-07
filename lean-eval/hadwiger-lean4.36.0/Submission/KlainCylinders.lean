import Submission.KlainBoxes

open LeanEval.ConvexGeometry
open scoped Classical NNReal Pointwise RealInnerProductSpace

namespace Submission

noncomputable def cylinderLinearMap (n : ℕ) : (E n × ℝ) →ₗ[ℝ] E (n + 1) where
  toFun p := hyperplaneEmbedding n p.1 + EuclideanSpace.single (Fin.last n) p.2
  map_add' p q := by
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  map_smul' c p := by
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

@[simp] theorem cylinderLinearMap_apply_castSucc (n : ℕ) (p : E n × ℝ) (i : Fin n) :
    cylinderLinearMap n p i.castSucc = p.1 i := by
  simp [cylinderLinearMap]

@[simp] theorem cylinderLinearMap_apply_last (n : ℕ) (p : E n × ℝ) :
    cylinderLinearMap n p (Fin.last n) = p.2 := by
  simp [cylinderLinearMap]

noncomputable def verticalCylinder {n : ℕ} (K : ConvexBody (E n)) (h : ℝ≥0) :
    ConvexBody (E (n + 1)) where
  carrier := cylinderLinearMap n '' ((K : Set (E n)) ×ˢ Set.Icc 0 (h : ℝ))
  convex' := (K.convex.prod (convex_Icc (0 : ℝ) (h : ℝ))).linear_image
    (cylinderLinearMap n)
  isCompact' := (K.isCompact.prod isCompact_Icc).image
    (cylinderLinearMap n).continuous_of_finiteDimensional
  nonempty' := by
    obtain ⟨x, hx⟩ := K.nonempty
    exact ⟨cylinderLinearMap n (x, 0), ⟨(x, 0), ⟨hx, ⟨le_rfl, h.2⟩⟩, rfl⟩⟩

@[simp] theorem coe_verticalCylinder {n : ℕ} (K : ConvexBody (E n)) (h : ℝ≥0) :
    (verticalCylinder K h : Set (E (n + 1))) =
      cylinderLinearMap n '' ((K : Set (E n)) ×ˢ Set.Icc 0 (h : ℝ)) := rfl

theorem cylinder_decomposition (n : ℕ) (x : E (n + 1)) :
    cylinderLinearMap n (hyperplaneProjectionLinearMap n x, x (Fin.last n)) = x := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp
  · simp [hyperplaneProjectionLinearMap]

@[simp] theorem mem_verticalCylinder_iff {n : ℕ} (K : ConvexBody (E n)) (h : ℝ≥0)
    (x : E (n + 1)) :
    x ∈ verticalCylinder K h ↔
      hyperplaneProjectionLinearMap n x ∈ K ∧
        0 ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ (h : ℝ) := by
  constructor
  · rintro ⟨p, ⟨hpK, hpI⟩, rfl⟩
    constructor
    · simpa [hyperplaneProjectionLinearMap] using hpK
    · simpa using hpI
  · rintro ⟨hxK, hxI⟩
    exact ⟨(hyperplaneProjectionLinearMap n x, x (Fin.last n)), ⟨hxK, hxI⟩,
      cylinder_decomposition n x⟩

theorem verticalCylinder_union_inter {n : ℕ} (A B C D : ConvexBody (E n))
    (h : ℝ≥0)
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n))) :
    (verticalCylinder A h : Set (E (n + 1))) =
        (verticalCylinder C h : Set (E (n + 1))) ∪
          (verticalCylinder D h : Set (E (n + 1))) ∧
      (verticalCylinder B h : Set (E (n + 1))) =
        (verticalCylinder C h : Set (E (n + 1))) ∩
          (verticalCylinder D h : Set (E (n + 1))) := by
  constructor <;> ext x
  · change x ∈ verticalCylinder A h ↔
      x ∈ verticalCylinder C h ∨ x ∈ verticalCylinder D h
    rw [mem_verticalCylinder_iff, mem_verticalCylinder_iff, mem_verticalCylinder_iff]
    rw [show hyperplaneProjectionLinearMap n x ∈ A ↔
        hyperplaneProjectionLinearMap n x ∈ (A : Set (E n)) by rfl, hU, Set.mem_union]
    aesop
  · change x ∈ verticalCylinder B h ↔
      x ∈ verticalCylinder C h ∧ x ∈ verticalCylinder D h
    rw [mem_verticalCylinder_iff, mem_verticalCylinder_iff, mem_verticalCylinder_iff]
    rw [show hyperplaneProjectionLinearMap n x ∈ B ↔
        hyperplaneProjectionLinearMap n x ∈ (B : Set (E n)) by rfl, hI, Set.mem_inter_iff]
    aesop

theorem dist_cylinderLinearMap_same_height (n : ℕ) (x y : E n) (t : ℝ) :
    dist (cylinderLinearMap n (x, t)) (cylinderLinearMap n (y, t)) = dist x y := by
  change dist (hyperplaneEmbedding n x + EuclideanSpace.single (Fin.last n) t)
    (hyperplaneEmbedding n y + EuclideanSpace.single (Fin.last n) t) = dist x y
  rw [dist_add_right, (hyperplaneEmbedding n).dist_map]

theorem dist_verticalCylinder_le {n : ℕ} (K L : ConvexBody (E n)) (h : ℝ≥0) :
    dist (verticalCylinder K h) (verticalCylinder L h) ≤ dist K L := by
  apply le_of_forall_gt
  intro δ hδ
  obtain ⟨c, hc, hcδ⟩ := exists_between hδ
  apply (Metric.hausdorffDist_le_of_mem_dist (dist_nonneg.trans hc.le) ?_ ?_).trans_lt hcδ
  · intro x hx
    rcases hx with ⟨p, ⟨hpK, hpI⟩, rfl⟩
    rcases p with ⟨p, t⟩
    obtain ⟨y, hyL, hpy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hpK hc
      ConvexBody.hausdorffEDist_ne_top
    refine ⟨cylinderLinearMap n (y, t), ⟨(y, t), ⟨hyL, hpI⟩, rfl⟩, ?_⟩
    simpa only [dist_cylinderLinearMap_same_height] using hpy.le
  · intro x hx
    rcases hx with ⟨p, ⟨hpL, hpI⟩, rfl⟩
    rcases p with ⟨p, t⟩
    obtain ⟨y, hyK, hpy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hpL hc
      ConvexBody.hausdorffEDist_ne_top
    refine ⟨cylinderLinearMap n (y, t), ⟨(y, t), ⟨hyK, hpI⟩, rfl⟩, ?_⟩
    simpa only [dist_cylinderLinearMap_same_height, dist_comm] using hpy.le

theorem continuous_verticalCylinder {n : ℕ} (h : ℝ≥0) :
    Continuous (fun K : ConvexBody (E n) => verticalCylinder K h) := by
  rw [Metric.continuous_iff]
  intro K ε hε
  exact ⟨ε, hε, fun L hLK => (dist_verticalCylinder_le L K h).trans_lt hLK⟩

noncomputable def blockIsometryLinearMap (n : ℕ) (e : E n ≃ₗᵢ[ℝ] E n) :
    E (n + 1) →ₗ[ℝ] E (n + 1) :=
  (cylinderLinearMap n).comp
    (((e : E n →ₗ[ℝ] E n).comp (hyperplaneProjectionLinearMap n)).prod
      (EuclideanSpace.projₗ (Fin.last n)))

@[simp] theorem blockIsometryLinearMap_apply_castSucc (n : ℕ)
    (e : E n ≃ₗᵢ[ℝ] E n) (x : E (n + 1)) (i : Fin n) :
    blockIsometryLinearMap n e x i.castSucc =
      e (hyperplaneProjectionLinearMap n x) i := by
  simp [blockIsometryLinearMap]

@[simp] theorem blockIsometryLinearMap_apply_last (n : ℕ)
    (e : E n ≃ₗᵢ[ℝ] E n) (x : E (n + 1)) :
    blockIsometryLinearMap n e x (Fin.last n) = x (Fin.last n) := by
  simp [blockIsometryLinearMap]

noncomputable def blockIsometry (n : ℕ) (e : E n ≃ₗᵢ[ℝ] E n) :
    E (n + 1) →ₗᵢ[ℝ] E (n + 1) :=
  LinearIsometry.mk (blockIsometryLinearMap n e) (fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [blockIsometryLinearMap_apply_castSucc, blockIsometryLinearMap_apply_last]
    have he := e.norm_map (hyperplaneProjectionLinearMap n x)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at he
    have hsums : (∑ i : Fin n, ‖e (hyperplaneProjectionLinearMap n x) i‖ ^ 2) =
        ∑ i : Fin n, ‖x i.castSucc‖ ^ 2 := by
      have hleft : 0 ≤ ∑ i : Fin n,
          ‖e (hyperplaneProjectionLinearMap n x) i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hright : 0 ≤ ∑ i : Fin n, ‖x i.castSucc‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [show (∑ i : Fin n, ‖hyperplaneProjectionLinearMap n x i‖ ^ 2) =
          ∑ i : Fin n, ‖x i.castSucc‖ ^ 2 by rfl] at he
      have hsquare := congrArg (fun z : ℝ => z ^ 2) he
      rw [Real.sq_sqrt hleft, Real.sq_sqrt hright] at hsquare
      exact hsquare
    rw [hsums])

noncomputable def blockIsometryEquiv (n : ℕ) (e : E n ≃ₗᵢ[ℝ] E n) :
    E (n + 1) ≃ₗᵢ[ℝ] E (n + 1) :=
  LinearIsometryEquiv.ofSurjective (blockIsometry n e) (by
    intro y
    refine ⟨cylinderLinearMap n
      (e.symm (hyperplaneProjectionLinearMap n y), y (Fin.last n)), ?_⟩
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [blockIsometry, blockIsometryLinearMap]
    · simp [blockIsometry, blockIsometryLinearMap, hyperplaneProjectionLinearMap])

@[simp] theorem blockIsometryEquiv_cylinderLinearMap (n : ℕ)
    (e : E n ≃ₗᵢ[ℝ] E n) (x : E n) (t : ℝ) :
    blockIsometryEquiv n e (cylinderLinearMap n (x, t)) =
      cylinderLinearMap n (e x, t) := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [blockIsometryEquiv, blockIsometry, blockIsometryLinearMap]
  · simp [blockIsometryEquiv, blockIsometry, blockIsometryLinearMap,
      hyperplaneProjectionLinearMap]

theorem verticalCylinder_linearIsometry {n : ℕ} (e : E n ≃ₗᵢ[ℝ] E n)
    (K : ConvexBody (E n)) (h : ℝ≥0) :
    (verticalCylinder (linearIsometryBody e K) h : Set (E (n + 1))) =
      blockIsometryEquiv n e '' (verticalCylinder K h : Set (E (n + 1))) := by
  ext y
  constructor
  · rintro ⟨⟨p, r⟩, ⟨⟨x, hxK, hxp⟩, hrI⟩, rfl⟩
    dsimp at hxp
    subst p
    refine ⟨cylinderLinearMap n (x, r), ⟨(x, r), ⟨hxK, hrI⟩, rfl⟩, ?_⟩
    exact blockIsometryEquiv_cylinderLinearMap n e x r
  · rintro ⟨_, ⟨⟨p, r⟩, ⟨hpK, hrI⟩, rfl⟩, rfl⟩
    exact ⟨(e p, r), ⟨⟨p, hpK, rfl⟩, hrI⟩,
      (blockIsometryEquiv_cylinderLinearMap n e p r).symm⟩

theorem cylinderLinearMap_add_base (n : ℕ) (x t : E n) (r : ℝ) :
    cylinderLinearMap n (x + t, r) =
      cylinderLinearMap n (x, r) + hyperplaneEmbedding n t := by
  apply PiLp.ext
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

theorem verticalCylinder_translate {n : ℕ} (K : ConvexBody (E n)) (t : E n)
    (h : ℝ≥0) :
    (verticalCylinder (translateBody K t) h : Set (E (n + 1))) =
      (translateBody (verticalCylinder K h) (hyperplaneEmbedding n t) :
        Set (E (n + 1))) := by
  ext y
  constructor
  · rintro ⟨⟨p, r⟩, ⟨hpK, hrI⟩, rfl⟩
    rw [coe_translateBody]
    rcases hpK with ⟨x, hxK, rfl⟩
    exact ⟨cylinderLinearMap n (x, r), ⟨(x, r), ⟨hxK, hrI⟩, rfl⟩,
      (cylinderLinearMap_add_base n x t r).symm⟩
  · rw [coe_translateBody]
    rintro ⟨_, ⟨⟨p, r⟩, ⟨hpK, hrI⟩, rfl⟩, rfl⟩
    exact ⟨(p + t, r), ⟨⟨p, hpK, rfl⟩, hrI⟩,
      cylinderLinearMap_add_base n p t r⟩

noncomputable def cylinderAffineSubspace {n : ℕ} (S : AffineSubspace ℝ (E n)) :
    AffineSubspace ℝ (E (n + 1)) :=
  S.comap (hyperplaneProjectionLinearMap n).toAffineMap

theorem cylinderAffineSubspace_ne_top {n : ℕ} (S : AffineSubspace ℝ (E n))
    (hS : S ≠ ⊤) :
    cylinderAffineSubspace S ≠ ⊤ := by
  intro htop
  apply hS
  apply top_unique
  intro x _
  have hx : hyperplaneEmbedding n x ∈ cylinderAffineSubspace S := by
    rw [htop]
    exact AffineSubspace.mem_top ℝ _ _
  rw [cylinderAffineSubspace, AffineSubspace.mem_comap] at hx
  simpa using hx

theorem verticalCylinder_affineSpan_ne_top {n : ℕ} (K : ConvexBody (E n)) (h : ℝ≥0)
    (hK : affineSpan ℝ (K : Set (E n)) ≠ ⊤) :
    affineSpan ℝ (verticalCylinder K h : Set (E (n + 1))) ≠ ⊤ := by
  have hsubset : (verticalCylinder K h : Set (E (n + 1))) ⊆
      cylinderAffineSubspace (affineSpan ℝ (K : Set (E n))) := by
    intro x hx
    change hyperplaneProjectionLinearMap n x ∈ affineSpan ℝ (K : Set (E n))
    exact subset_affineSpan ℝ (K : Set (E n)) ((mem_verticalCylinder_iff K h x).mp hx).1
  have hle : affineSpan ℝ (verticalCylinder K h : Set (E (n + 1))) ≤
      cylinderAffineSubspace (affineSpan ℝ (K : Set (E n))) := affineSpan_le.mpr hsubset
  intro htop
  apply cylinderAffineSubspace_ne_top (affineSpan ℝ (K : Set (E n))) hK
  apply top_unique
  rw [← htop]
  exact hle

noncomputable def cylinderValuation {n : ℕ} (f : valuations (n + 1)) : valuations n := by
  refine ⟨fun K => (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K 1), ?_⟩
  rcases f.2 with ⟨hfcontinuous, hfadditive, hflinear, hftranslation⟩
  refine ⟨hfcontinuous.comp (continuous_verticalCylinder 1), ?_, ?_, ?_⟩
  · intro A B C D hU hI
    rcases verticalCylinder_union_inter A B C D 1 hU hI with ⟨hUcyl, hIcyl⟩
    exact hfadditive (verticalCylinder A 1) (verticalCylinder B 1)
      (verticalCylinder C 1) (verticalCylinder D 1) hUcyl hIcyl
  · intro A B e hB
    have hBeq : B = linearIsometryBody e A := by
      apply ConvexBody.ext
      exact hB
    subst B
    exact hflinear (verticalCylinder A 1) (verticalCylinder (linearIsometryBody e A) 1)
      (blockIsometryEquiv n e) (verticalCylinder_linearIsometry e A 1)
  · intro A B t hB
    have hBeq : B = translateBody A t := by
      apply ConvexBody.ext
      exact hB
    subst B
    exact hftranslation (verticalCylinder A 1) (verticalCylinder (translateBody A t) 1)
      (hyperplaneEmbedding n t) (verticalCylinder_translate A t 1)

@[simp] theorem cylinderValuation_apply {n : ℕ} (f : valuations (n + 1))
    (K : ConvexBody (E n)) :
    (cylinderValuation f : ConvexBody (E n) → ℝ) K =
      (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K 1) := rfl

theorem cylinderValuation_isSimple {n : ℕ} (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ)) :
    IsSimpleValuation (cylinderValuation f : ConvexBody (E n) → ℝ) := by
  intro K hK
  exact hsimple (verticalCylinder K 1) (verticalCylinder_affineSpan_ne_top K 1 hK)

theorem verticalCylinder_coordinateBox {n : ℕ} :
    verticalCylinder (coordinateBox (fun _ : Fin n => 1)) 1 =
      coordinateBox (fun _ : Fin (n + 1) => 1) := by
  apply ConvexBody.ext
  ext x
  change x ∈ verticalCylinder (coordinateBox (fun _ : Fin n => 1)) 1 ↔
    x ∈ coordinateBox (fun _ : Fin (n + 1) => 1)
  rw [mem_verticalCylinder_iff, mem_coordinateBox, mem_coordinateBox]
  constructor
  · rintro ⟨hbase, hlast⟩ j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using hlast
    · simpa [hyperplaneProjectionLinearMap] using hbase i
  · intro hx
    constructor
    · intro i
      simpa [hyperplaneProjectionLinearMap] using hx i.castSucc
    · simpa using hx (Fin.last n)

theorem verticalCylinder_coordinateUnitCube (n : ℕ) :
    verticalCylinder (coordinateUnitCube n) 1 = coordinateUnitCube (n + 1) := by
  rw [coordinateUnitCube_eq_coordinateBox, coordinateUnitCube_eq_coordinateBox,
    verticalCylinder_coordinateBox]

theorem cylinderValuation_cube {n : ℕ} (f : valuations (n + 1))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ) (coordinateUnitCube (n + 1)) = 0) :
    (cylinderValuation f : ConvexBody (E n) → ℝ) (coordinateUnitCube n) = 0 := by
  rw [cylinderValuation_apply, verticalCylinder_coordinateUnitCube, hcube]

@[simp] theorem mem_hyperplaneBody_iff {n : ℕ} (K : ConvexBody (E n))
    (x : E (n + 1)) :
    x ∈ hyperplaneBody K ↔
      hyperplaneProjectionLinearMap n x ∈ K ∧ x (Fin.last n) = 0 := by
  constructor
  · rintro ⟨y, hyK, rfl⟩
    constructor
    · rw [hyperplaneProjection_embedding]
      exact hyK
    · simp
  · rintro ⟨hxK, hxlast⟩
    exact ⟨hyperplaneProjectionLinearMap n x, hxK,
      hyperplaneEmbedding_projection_of_last_eq_zero n x hxlast⟩

noncomputable def lastShift (n : ℕ) (r : ℝ≥0) : E (n + 1) :=
  EuclideanSpace.single (Fin.last n) (r : ℝ)

@[simp] theorem lastShift_apply_last (n : ℕ) (r : ℝ≥0) :
    lastShift n r (Fin.last n) = (r : ℝ) := by
  simp [lastShift]

@[simp] theorem lastShift_apply_castSucc (n : ℕ) (r : ℝ≥0) (i : Fin n) :
    lastShift n r i.castSucc = 0 := by
  simp [lastShift]

noncomputable def cylinderSplitRight {n : ℕ} (K : ConvexBody (E n))
    (p q : ℝ≥0) : ConvexBody (E (n + 1)) :=
  translateBody (verticalCylinder K q) (lastShift n p)

noncomputable def cylinderSplitInterface {n : ℕ} (K : ConvexBody (E n))
    (p : ℝ≥0) : ConvexBody (E (n + 1)) :=
  translateBody (hyperplaneBody K) (lastShift n p)

@[simp] theorem mem_cylinderSplitRight_iff {n : ℕ} (K : ConvexBody (E n))
    (p q : ℝ≥0) (x : E (n + 1)) :
    x ∈ cylinderSplitRight K p q ↔
      hyperplaneProjectionLinearMap n x ∈ K ∧
        (p : ℝ) ≤ x (Fin.last n) ∧ x (Fin.last n) ≤ (p + q : ℝ≥0) := by
  rw [cylinderSplitRight, mem_translateBody_iff, mem_verticalCylinder_iff]
  simp only [NNReal.coe_add]
  constructor
  · rintro ⟨hxK, hxI⟩
    constructor
    · simpa [hyperplaneProjectionLinearMap] using hxK
    · simp only [PiLp.sub_apply, lastShift_apply_last] at hxI
      constructor <;> linarith [hxI.1, hxI.2]
  · rintro ⟨hxK, hxI⟩
    constructor
    · simpa [hyperplaneProjectionLinearMap] using hxK
    · simp only [PiLp.sub_apply, lastShift_apply_last]
      constructor <;> linarith [hxI.1, hxI.2]

@[simp] theorem mem_cylinderSplitInterface_iff {n : ℕ} (K : ConvexBody (E n))
    (p : ℝ≥0) (x : E (n + 1)) :
    x ∈ cylinderSplitInterface K p ↔
      hyperplaneProjectionLinearMap n x ∈ K ∧ x (Fin.last n) = (p : ℝ) := by
  rw [cylinderSplitInterface, mem_translateBody_iff, mem_hyperplaneBody_iff]
  constructor
  · rintro ⟨hxK, hxlast⟩
    constructor
    · simpa [hyperplaneProjectionLinearMap] using hxK
    · simpa only [PiLp.sub_apply, lastShift_apply_last, sub_eq_zero] using hxlast
  · rintro ⟨hxK, hxlast⟩
    constructor
    · simpa [hyperplaneProjectionLinearMap] using hxK
    · simpa only [PiLp.sub_apply, lastShift_apply_last, sub_eq_zero] using hxlast

theorem cylinderSplit_union {n : ℕ} (K : ConvexBody (E n)) (p q : ℝ≥0) :
    (verticalCylinder K (p + q) : Set (E (n + 1))) =
      (verticalCylinder K p : Set (E (n + 1))) ∪
        (cylinderSplitRight K p q : Set (E (n + 1))) := by
  ext x
  change x ∈ verticalCylinder K (p + q) ↔
    x ∈ verticalCylinder K p ∨ x ∈ cylinderSplitRight K p q
  rw [mem_verticalCylinder_iff, mem_verticalCylinder_iff, mem_cylinderSplitRight_iff]
  constructor
  · rintro ⟨hxK, hx0, hxupper⟩
    by_cases hxp : x (Fin.last n) ≤ (p : ℝ)
    · exact Or.inl ⟨hxK, hx0, hxp⟩
    · exact Or.inr ⟨hxK, le_of_not_ge hxp, hxupper⟩
  · rintro (⟨hxK, hx0, hxp⟩ | ⟨hxK, hxp, hxupper⟩)
    · exact ⟨hxK, hx0, hxp.trans (mod_cast self_le_add_right p q)⟩
    · exact ⟨hxK, hxp.trans' p.2, hxupper⟩

theorem cylinderSplit_inter {n : ℕ} (K : ConvexBody (E n)) (p q : ℝ≥0) :
    (cylinderSplitInterface K p : Set (E (n + 1))) =
      (verticalCylinder K p : Set (E (n + 1))) ∩
        (cylinderSplitRight K p q : Set (E (n + 1))) := by
  ext x
  change x ∈ cylinderSplitInterface K p ↔
    x ∈ verticalCylinder K p ∧ x ∈ cylinderSplitRight K p q
  rw [mem_cylinderSplitInterface_iff, mem_verticalCylinder_iff,
    mem_cylinderSplitRight_iff]
  constructor
  · rintro ⟨hxK, hxlast⟩
    rw [hxlast]
    exact ⟨⟨hxK, p.2, le_rfl⟩, ⟨hxK, le_rfl, by norm_num⟩⟩
  · rintro ⟨⟨hxK, _, hxle⟩, ⟨_, hxge, _⟩⟩
    exact ⟨hxK, le_antisymm hxle hxge⟩

theorem cylinderSplitInterface_affineSpan_ne_top {n : ℕ} (K : ConvexBody (E n))
    (p : ℝ≥0) :
    affineSpan ℝ (cylinderSplitInterface K p : Set (E (n + 1))) ≠ ⊤ := by
  have hsubset : (cylinderSplitInterface K p : Set (E (n + 1))) ⊆
      boxCoordinateHyperplane (Fin.last n) p := by
    intro x hx
    apply (mem_boxCoordinateHyperplane_iff (Fin.last n) p x).2
    exact (mem_cylinderSplitInterface_iff K p x).mp hx |>.2
  have hle : affineSpan ℝ (cylinderSplitInterface K p : Set (E (n + 1))) ≤
      boxCoordinateHyperplane (Fin.last n) p := affineSpan_le.mpr hsubset
  intro htop
  apply boxCoordinateHyperplane_ne_top (Fin.last n) p
  apply top_unique
  rw [← htop]
  exact hle

theorem simpleValuation_verticalCylinder_add {n : ℕ} (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (K : ConvexBody (E n)) (p q : ℝ≥0) :
    (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K (p + q)) =
      (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K p) +
        (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K q) := by
  rcases f.2 with ⟨_, hfadditive, _, hftranslation⟩
  have hadd := hfadditive (verticalCylinder K (p + q)) (cylinderSplitInterface K p)
    (verticalCylinder K p) (cylinderSplitRight K p q)
    (cylinderSplit_union K p q) (cylinderSplit_inter K p q)
  have hinterface :
      (f : ConvexBody (E (n + 1)) → ℝ) (cylinderSplitInterface K p) = 0 :=
    hsimple _ (cylinderSplitInterface_affineSpan_ne_top K p)
  have hright :
      (f : ConvexBody (E (n + 1)) → ℝ) (cylinderSplitRight K p q) =
        (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K q) := by
    exact (hftranslation (verticalCylinder K q) (cylinderSplitRight K p q)
      (lastShift n p) rfl).symm
  linarith

theorem dist_cylinderLinearMap_same_base (n : ℕ) (x : E n) (r s : ℝ) :
    dist (cylinderLinearMap n (x, r)) (cylinderLinearMap n (x, s)) = dist r s := by
  change dist (hyperplaneEmbedding n x + EuclideanSpace.single (Fin.last n) r)
    (hyperplaneEmbedding n x + EuclideanSpace.single (Fin.last n) s) = dist r s
  rw [dist_add_left, PiLp.dist_single_same]

theorem dist_verticalCylinder_height_le {n : ℕ} (K : ConvexBody (E n)) (r s : ℝ≥0) :
    dist (verticalCylinder K r) (verticalCylinder K s) ≤ dist r s := by
  rw [NNReal.dist_eq]
  apply Metric.hausdorffDist_le_of_mem_dist (abs_nonneg _)
  · rintro _ ⟨⟨x, t⟩, ⟨hxK, htI⟩, rfl⟩
    change 0 ≤ t ∧ t ≤ (r : ℝ) at htI
    by_cases hrs : r ≤ s
    · exact ⟨cylinderLinearMap n (x, t),
        ⟨(x, t), ⟨hxK, ⟨htI.1, htI.2.trans (mod_cast hrs)⟩⟩, rfl⟩, by simp⟩
    · have hsr : s ≤ r := le_of_not_ge hrs
      let u : ℝ := min t (s : ℝ)
      refine ⟨cylinderLinearMap n (x, u), ⟨(x, u), ⟨hxK, ?_⟩, rfl⟩, ?_⟩
      · exact ⟨le_min htI.1 s.2, min_le_right _ _⟩
      · rw [dist_cylinderLinearMap_same_base, Real.dist_eq]
        dsimp only [u]
        by_cases hts : t ≤ (s : ℝ)
        · rw [min_eq_left hts, sub_self, abs_zero]
          exact abs_nonneg _
        · rw [min_eq_right (le_of_not_ge hts),
            abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hts)),
            abs_of_nonneg (sub_nonneg.mpr (mod_cast hsr : (s : ℝ) ≤ r))]
          linarith
  · rintro _ ⟨⟨x, t⟩, ⟨hxK, htI⟩, rfl⟩
    change 0 ≤ t ∧ t ≤ (s : ℝ) at htI
    by_cases hrs : r ≤ s
    · let u : ℝ := min t (r : ℝ)
      refine ⟨cylinderLinearMap n (x, u), ⟨(x, u), ⟨hxK, ?_⟩, rfl⟩, ?_⟩
      · exact ⟨le_min htI.1 r.2, min_le_right _ _⟩
      · rw [dist_cylinderLinearMap_same_base, Real.dist_eq]
        dsimp only [u]
        by_cases htr : t ≤ (r : ℝ)
        · rw [min_eq_left htr, sub_self, abs_zero]
          exact abs_nonneg _
        · rw [min_eq_right (le_of_not_ge htr),
            abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge htr)),
            abs_of_nonpos (sub_nonpos.mpr (mod_cast hrs : (r : ℝ) ≤ s))]
          linarith
    · have hsr : s ≤ r := le_of_not_ge hrs
      exact ⟨cylinderLinearMap n (x, t),
        ⟨(x, t), ⟨hxK, ⟨htI.1, htI.2.trans (mod_cast hsr)⟩⟩, rfl⟩, by simp⟩

theorem continuous_verticalCylinder_height {n : ℕ} (K : ConvexBody (E n)) :
    Continuous (verticalCylinder K) := by
  rw [Metric.continuous_iff]
  intro r ε hε
  exact ⟨ε, hε, fun s hsr => (dist_verticalCylinder_height_le K s r).trans_lt hsr⟩

noncomputable def cylinderHeightValueAddHom {n : ℕ} (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (K : ConvexBody (E n)) : ℝ≥0 →+ ℝ where
  toFun h := (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K h)
  map_zero' := by
    have h := simpleValuation_verticalCylinder_add f hsimple K 0 0
    simp only [zero_add] at h
    linarith
  map_add' := simpleValuation_verticalCylinder_add f hsimple K

theorem continuous_cylinderHeightValueAddHom {n : ℕ} (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (K : ConvexBody (E n)) :
    Continuous (cylinderHeightValueAddHom f hsimple K) :=
  f.2.1.comp (continuous_verticalCylinder_height K)

theorem simpleValuation_verticalCylinder_linear {n : ℕ} (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (K : ConvexBody (E n)) (h : ℝ≥0) :
    (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K h) =
      (h : ℝ) * (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K 1) := by
  exact continuous_nnrealAddHom_apply (cylinderHeightValueAddHom f hsimple K)
    (continuous_cylinderHeightValueAddHom f hsimple K) h

theorem simpleValuation_verticalCylinder_eq_zero_of_lower_classification {n : ℕ}
    (f : valuations (n + 1))
    (hsimple : IsSimpleValuation (f : ConvexBody (E (n + 1)) → ℝ))
    (hcube : (f : ConvexBody (E (n + 1)) → ℝ) (coordinateUnitCube (n + 1)) = 0)
    (hlower : ∀ g : valuations n,
      IsSimpleValuation (g : ConvexBody (E n) → ℝ) →
      (g : ConvexBody (E n) → ℝ) (coordinateUnitCube n) = 0 →
      ∀ K : ConvexBody (E n), (g : ConvexBody (E n) → ℝ) K = 0)
    (K : ConvexBody (E n)) (h : ℝ≥0) :
    (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K h) = 0 := by
  have hunit : (f : ConvexBody (E (n + 1)) → ℝ) (verticalCylinder K 1) = 0 :=
    hlower (cylinderValuation f) (cylinderValuation_isSimple f hsimple)
      (cylinderValuation_cube f hcube) K
  rw [simpleValuation_verticalCylinder_linear f hsimple K h, hunit, mul_zero]

end Submission
