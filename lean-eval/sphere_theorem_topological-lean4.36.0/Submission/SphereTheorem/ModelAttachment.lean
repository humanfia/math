import Submission.SphereTheorem.Comparison

open Set

namespace Submission.SphereTheorem.ModelAttachment

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem finrank_modelPolarAmbient
    [FiniteDimensional ℝ V] :
    Module.finrank ℝ (ModelPolarAmbient V) = 1 + Module.finrank ℝ V := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × V)).finrank_eq, Module.finrank_prod,
    Module.finrank_self]

noncomputable def residual (first second : V) : V :=
  second - inner ℝ first second • first

theorem residual_ne_zero
    {first second : V} (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first) :
    residual first second ≠ 0 := by
  intro hzero
  apply hncollinear
  exact ⟨inner ℝ first second, sub_eq_zero.mp hzero⟩

theorem inner_residual_eq_zero
    {first second : V} (hfirst : ‖first‖ = 1) :
    inner ℝ first (residual first second) = 0 := by
  simp only [residual, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hfirst, one_pow, mul_one, sub_self]

theorem orthonormal_pair_residual
    {first second : V} (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first) :
    Orthonormal ℝ ![first, NormedSpace.normalize (residual first second)] := by
  rw [show ![first, NormedSpace.normalize (residual first second)] =
    Matrix.vecCons first ![NormedSpace.normalize (residual first second)] by rfl]
  rw [orthonormal_vecCons_iff]
  refine ⟨hfirst, ?_, ?_⟩
  · intro index
    fin_cases index
    change inner ℝ first (NormedSpace.normalize (residual first second)) = 0
    simp only [NormedSpace.normalize, real_inner_smul_right,
      inner_residual_eq_zero hfirst, mul_zero]
  · rw [show ![NormedSpace.normalize (residual first second)] =
      Matrix.vecCons (NormedSpace.normalize (residual first second)) ![] by rfl]
    rw [orthonormal_vecCons_iff]
    exact ⟨NormedSpace.norm_normalize (residual_ne_zero hncollinear),
      ⟨fun index => Fin.elim0 index, Orthonormal.of_isEmpty _⟩⟩

theorem norm_residual_eq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {first second : V} {first' second' : W}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner : inner ℝ first second = inner ℝ first' second') :
    ‖residual first second‖ = ‖residual first' second'‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hsource :
      ‖residual first second‖ ^ 2 = 1 - inner ℝ first second ^ 2 := by
    rw [residual, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_comm second first, hfirst, hsecond, one_pow, mul_one, sq_abs]
    ring
  have htarget :
      ‖residual first' second'‖ ^ 2 = 1 - inner ℝ first' second' ^ 2 := by
    rw [residual, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_comm second' first', hfirst', hsecond', one_pow, mul_one, sq_abs]
    ring
  rw [hsource, htarget, hinner]

theorem exists_linearIsometryEquiv_frame
    [FiniteDimensional ℝ V]
    {n : Nat} {frame frame' : Fin n → V}
    (hframe : Orthonormal ℝ frame) (hframe' : Orthonormal ℝ frame') :
    ∃ isometry : V ≃ₗᵢ[ℝ] V,
      ∀ index, isometry (frame index) = frame' index := by
  classical
  let sourcePlane :=
    Submodule.span ℝ (↑(Finset.univ.image frame) : Set V)
  let targetPlane :=
    Submodule.span ℝ (↑(Finset.univ.image frame') : Set V)
  let sourceBasis :
      OrthonormalBasis (↥(Finset.univ : Finset (Fin n))) ℝ sourcePlane :=
    OrthonormalBasis.span hframe Finset.univ
  let targetBasis :
      OrthonormalBasis (↥(Finset.univ : Finset (Fin n))) ℝ targetPlane :=
    OrthonormalBasis.span hframe' Finset.univ
  let planeEquiv : sourcePlane ≃ₗᵢ[ℝ] targetPlane :=
    sourceBasis.equiv targetBasis (Equiv.refl _)
  let planeMap : sourcePlane →ₗᵢ[ℝ] V :=
    targetPlane.subtypeₗᵢ.comp planeEquiv.toLinearIsometry
  let extended : V →ₗᵢ[ℝ] V := planeMap.extend
  have hextended : ∀ index, extended (frame index) = frame' index := by
    intro index
    let basisIndex : ↥(Finset.univ : Finset (Fin n)) :=
      ⟨index, Finset.mem_univ _⟩
    have hsource :
        ((sourceBasis basisIndex : sourcePlane) : V) = frame index := by
      rw [show ((sourceBasis basisIndex : sourcePlane) : V) =
          frame (basisIndex : Fin n) by
        exact OrthonormalBasis.span_apply hframe Finset.univ basisIndex]
    have htarget :
        ((targetBasis basisIndex : targetPlane) : V) = frame' index := by
      rw [show ((targetBasis basisIndex : targetPlane) : V) =
          frame' (basisIndex : Fin n) by
        exact OrthonormalBasis.span_apply hframe' Finset.univ basisIndex]
    have hplane : planeMap (sourceBasis basisIndex) = frame' index := by
      change ((planeEquiv (sourceBasis basisIndex) : targetPlane) : V) =
        frame' index
      rw [OrthonormalBasis.equiv_apply_basis]
      exact htarget
    have happly := LinearIsometry.extend_apply planeMap (sourceBasis basisIndex)
    change extended ((sourceBasis basisIndex : sourcePlane) : V) =
      planeMap (sourceBasis basisIndex) at happly
    rwa [hsource, hplane] at happly
  have hsurjective : Function.Surjective extended :=
    LinearMap.surjective_of_injective extended.injective
  refine ⟨LinearIsometryEquiv.ofSurjective extended hsurjective, ?_⟩
  intro index
  simpa only [LinearIsometryEquiv.coe_ofSurjective] using hextended index

noncomputable def frameIndexSet (frameSize ambientSize : Nat) : Set (Fin ambientSize) :=
  {index | index.val < frameSize}

noncomputable def paddedFrame
    {W : Type*} [Zero W] {frameSize ambientSize : Nat}
    (frame : Fin frameSize → W) (index : Fin ambientSize) : W :=
  if hindex : index.val < frameSize then
    frame ⟨index.val, hindex⟩
  else
    0

noncomputable def frameSlot
    {frameSize ambientSize : Nat} (hsize : frameSize ≤ ambientSize)
    (index : Fin frameSize) : Fin ambientSize :=
  ⟨index.val, index.isLt.trans_le hsize⟩

theorem paddedFrame_restrict_orthonormal
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {frameSize ambientSize : Nat} {frame : Fin frameSize → W}
    (hframe : Orthonormal ℝ frame) :
    Orthonormal ℝ
      ((frameIndexSet frameSize ambientSize).restrict (paddedFrame frame)) := by
  rw [orthonormal_iff_ite] at hframe ⊢
  intro firstIndex secondIndex
  have hfirst : firstIndex.1.val < frameSize := firstIndex.2
  have hsecond : secondIndex.1.val < frameSize := secondIndex.2
  let firstFrameIndex : Fin frameSize := ⟨firstIndex.1.val, hfirst⟩
  let secondFrameIndex : Fin frameSize := ⟨secondIndex.1.val, hsecond⟩
  change inner ℝ (paddedFrame frame firstIndex.1)
      (paddedFrame frame secondIndex.1) = _
  simp only [paddedFrame, hfirst, hsecond, dif_pos]
  rw [hframe firstFrameIndex secondFrameIndex]
  have hequal : firstFrameIndex = secondFrameIndex ↔
      firstIndex = secondIndex := by
    constructor
    · intro hindex
      apply Subtype.ext
      apply Fin.ext
      simpa only [firstFrameIndex, secondFrameIndex] using
        congrArg Fin.val hindex
    · intro hindex
      subst secondIndex
      rfl
  by_cases hindex : firstFrameIndex = secondFrameIndex
  · rw [if_pos hindex, if_pos (hequal.mp hindex)]
  · rw [if_neg hindex, if_neg (mt hequal.mpr hindex)]

noncomputable def extendedFrameBasis
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {frameSize ambientSize : Nat} (_hsize : frameSize ≤ ambientSize)
    (hcard : Module.finrank ℝ W = ambientSize)
    (frame : Fin frameSize → W) (hframe : Orthonormal ℝ frame) :
    OrthonormalBasis (Fin ambientSize) ℝ W :=
  Classical.choose
    ((paddedFrame_restrict_orthonormal
      (ambientSize := ambientSize) hframe).exists_orthonormalBasis_extension_of_card_eq
        (ι := Fin ambientSize) (v := paddedFrame frame)
        (s := frameIndexSet frameSize ambientSize) (by simpa using hcard))

theorem extendedFrameBasis_apply
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {frameSize ambientSize : Nat} (hsize : frameSize ≤ ambientSize)
    (hcard : Module.finrank ℝ W = ambientSize)
    (frame : Fin frameSize → W) (hframe : Orthonormal ℝ frame)
    (index : Fin ambientSize)
    (hindex : index ∈ frameIndexSet frameSize ambientSize) :
    extendedFrameBasis hsize hcard frame hframe index =
      paddedFrame frame index := by
  unfold extendedFrameBasis
  exact Classical.choose_spec
    ((paddedFrame_restrict_orthonormal
      (ambientSize := ambientSize) hframe).exists_orthonormalBasis_extension_of_card_eq
        (ι := Fin ambientSize) (v := paddedFrame frame)
        (s := frameIndexSet frameSize ambientSize) (by simpa using hcard))
      index hindex

theorem extendedFrameBasis_slot
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W]
    {frameSize ambientSize : Nat} (hsize : frameSize ≤ ambientSize)
    (hcard : Module.finrank ℝ W = ambientSize)
    (frame : Fin frameSize → W) (hframe : Orthonormal ℝ frame)
    (index : Fin frameSize) :
    extendedFrameBasis hsize hcard frame hframe (frameSlot hsize index) =
      frame index := by
  rw [extendedFrameBasis_apply]
  · change (if hindex : index.val < frameSize then
        frame ⟨index.val, hindex⟩ else 0) = frame index
    rw [dif_pos index.isLt]
  · exact index.isLt

noncomputable def crossFrameIsometry
    {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {frameSize ambientSize : Nat} (hsize : frameSize ≤ ambientSize)
    (hcardV : Module.finrank ℝ V = ambientSize)
    (hcardW : Module.finrank ℝ W = ambientSize)
    (frame : Fin frameSize → V) (frame' : Fin frameSize → W)
    (hframe : Orthonormal ℝ frame) (hframe' : Orthonormal ℝ frame') :
    V ≃ₗᵢ[ℝ] W :=
  (extendedFrameBasis hsize hcardV frame hframe).equiv
    (extendedFrameBasis hsize hcardW frame' hframe') (Equiv.refl (Fin ambientSize))

theorem crossFrameIsometry_apply
    {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {frameSize ambientSize : Nat} (hsize : frameSize ≤ ambientSize)
    (hcardV : Module.finrank ℝ V = ambientSize)
    (hcardW : Module.finrank ℝ W = ambientSize)
    (frame : Fin frameSize → V) (frame' : Fin frameSize → W)
    (hframe : Orthonormal ℝ frame) (hframe' : Orthonormal ℝ frame')
    (index : Fin frameSize) :
    crossFrameIsometry hsize hcardV hcardW frame frame' hframe hframe'
        (frame index) = frame' index := by
  unfold crossFrameIsometry
  let slot := frameSlot hsize index
  calc
    _ = ((extendedFrameBasis hsize hcardV frame hframe).equiv
          (extendedFrameBasis hsize hcardW frame' hframe')
          (Equiv.refl (Fin ambientSize)))
          (extendedFrameBasis hsize hcardV frame hframe slot) := by
            congr 1
            exact
              (extendedFrameBasis_slot hsize hcardV frame hframe index).symm
    _ = extendedFrameBasis hsize hcardW frame' hframe' slot := by
      exact OrthonormalBasis.equiv_apply_basis _ _ _ _
    _ = frame' index :=
      extendedFrameBasis_slot hsize hcardW frame' hframe' index

theorem exists_linearIsometryEquiv_pair
    [FiniteDimensional ℝ V]
    {first second first' second' : V}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner : inner ℝ first second = inner ℝ first' second')
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hncollinear' : ¬ ∃ scalar : ℝ, second' = scalar • first') :
    ∃ isometry : V ≃ₗᵢ[ℝ] V,
      isometry first = first' ∧ isometry second = second' := by
  classical
  let normal := NormedSpace.normalize (residual first second)
  let normal' := NormedSpace.normalize (residual first' second')
  let frame : Fin 2 → V := ![first, normal]
  let frame' : Fin 2 → V := ![first', normal']
  have hframe : Orthonormal ℝ frame := by
    simpa only [frame, normal] using
      orthonormal_pair_residual hfirst hncollinear
  have hframe' : Orthonormal ℝ frame' := by
    simpa only [frame', normal'] using
      orthonormal_pair_residual hfirst' hncollinear'
  let sourcePlane :=
    Submodule.span ℝ (↑(Finset.univ.image frame) : Set V)
  let targetPlane :=
    Submodule.span ℝ (↑(Finset.univ.image frame') : Set V)
  let sourceBasis :
      OrthonormalBasis (↥(Finset.univ : Finset (Fin 2))) ℝ sourcePlane :=
    OrthonormalBasis.span hframe Finset.univ
  let targetBasis :
      OrthonormalBasis (↥(Finset.univ : Finset (Fin 2))) ℝ targetPlane :=
    OrthonormalBasis.span hframe' Finset.univ
  let planeEquiv : sourcePlane ≃ₗᵢ[ℝ] targetPlane :=
    sourceBasis.equiv targetBasis (Equiv.refl _)
  let planeMap : sourcePlane →ₗᵢ[ℝ] V :=
    targetPlane.subtypeₗᵢ.comp planeEquiv.toLinearIsometry
  let extended : V →ₗᵢ[ℝ] V := planeMap.extend
  let firstIndex : ↥(Finset.univ : Finset (Fin 2)) :=
    ⟨0, Finset.mem_univ _⟩
  let secondIndex : ↥(Finset.univ : Finset (Fin 2)) :=
    ⟨1, Finset.mem_univ _⟩
  have hextendedFirst : extended first = first' := by
    have hsource : ((sourceBasis firstIndex : sourcePlane) : V) = first := by
      rw [show ((sourceBasis firstIndex : sourcePlane) : V) =
          frame (firstIndex : Fin 2) by
        exact OrthonormalBasis.span_apply hframe Finset.univ firstIndex]
      rfl
    have htarget : ((targetBasis firstIndex : targetPlane) : V) = first' := by
      rw [show ((targetBasis firstIndex : targetPlane) : V) =
          frame' (firstIndex : Fin 2) by
        exact OrthonormalBasis.span_apply hframe' Finset.univ firstIndex]
      rfl
    have hplane : planeMap (sourceBasis firstIndex) = first' := by
      change ((planeEquiv (sourceBasis firstIndex) : targetPlane) : V) = first'
      rw [OrthonormalBasis.equiv_apply_basis]
      exact htarget
    have happly := LinearIsometry.extend_apply planeMap (sourceBasis firstIndex)
    change extended ((sourceBasis firstIndex : sourcePlane) : V) =
      planeMap (sourceBasis firstIndex) at happly
    rwa [hsource, hplane] at happly
  have hextendedNormal : extended normal = normal' := by
    have hsource : ((sourceBasis secondIndex : sourcePlane) : V) = normal := by
      rw [show ((sourceBasis secondIndex : sourcePlane) : V) =
          frame (secondIndex : Fin 2) by
        exact OrthonormalBasis.span_apply hframe Finset.univ secondIndex]
      rfl
    have htarget : ((targetBasis secondIndex : targetPlane) : V) = normal' := by
      rw [show ((targetBasis secondIndex : targetPlane) : V) =
          frame' (secondIndex : Fin 2) by
        exact OrthonormalBasis.span_apply hframe' Finset.univ secondIndex]
      rfl
    have hplane : planeMap (sourceBasis secondIndex) = normal' := by
      change ((planeEquiv (sourceBasis secondIndex) : targetPlane) : V) = normal'
      rw [OrthonormalBasis.equiv_apply_basis]
      exact htarget
    have happly := LinearIsometry.extend_apply planeMap (sourceBasis secondIndex)
    change extended ((sourceBasis secondIndex : sourcePlane) : V) =
      planeMap (sourceBasis secondIndex) at happly
    rwa [hsource, hplane] at happly
  have hnormResidual :
      ‖residual first second‖ = ‖residual first' second'‖ :=
    norm_residual_eq hfirst hsecond hfirst' hsecond' hinner
  have hsecondDecomposition :
      second = inner ℝ first second • first +
        ‖residual first second‖ • normal := by
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hsecondDecomposition' :
      inner ℝ first' second' • first' +
          ‖residual first' second'‖ • normal' = second' := by
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hextendedSecond : extended second = second' := by
    rw [hsecondDecomposition, map_add, map_smul, map_smul, hextendedFirst,
      hextendedNormal, hnormResidual, hinner, hsecondDecomposition']
  have hsurjective : Function.Surjective extended :=
    LinearMap.surjective_of_injective extended.injective
  refine ⟨LinearIsometryEquiv.ofSurjective extended hsurjective, ?_, ?_⟩
  · simpa only [LinearIsometryEquiv.coe_ofSurjective] using hextendedFirst
  · simpa only [LinearIsometryEquiv.coe_ofSurjective] using hextendedSecond

theorem exists_crossLinearIsometryEquiv_pair
    {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {ambientSize : Nat} (hsize : 2 ≤ ambientSize)
    (hcardV : Module.finrank ℝ V = ambientSize)
    (hcardW : Module.finrank ℝ W = ambientSize)
    {first second : V} {first' second' : W}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner : inner ℝ first second = inner ℝ first' second')
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hncollinear' : ¬ ∃ scalar : ℝ, second' = scalar • first') :
    ∃ isometry : V ≃ₗᵢ[ℝ] W,
      isometry first = first' ∧ isometry second = second' := by
  let normal := NormedSpace.normalize (residual first second)
  let normal' := NormedSpace.normalize (residual first' second')
  let frame : Fin 2 → V := ![first, normal]
  let frame' : Fin 2 → W := ![first', normal']
  have hframe : Orthonormal ℝ frame := by
    simpa only [frame, normal] using
      orthonormal_pair_residual hfirst hncollinear
  have hframe' : Orthonormal ℝ frame' := by
    simpa only [frame', normal'] using
      orthonormal_pair_residual hfirst' hncollinear'
  let isometry := crossFrameIsometry hsize hcardV hcardW
    frame frame' hframe hframe'
  have hmapFirst : isometry first = first' := by
    simpa only [frame, frame', Matrix.cons_val_zero] using
      crossFrameIsometry_apply hsize hcardV hcardW
        frame frame' hframe hframe' (0 : Fin 2)
  have hmapNormal : isometry normal = normal' := by
    simpa only [frame, frame', Matrix.cons_val_one, Matrix.cons_val_zero] using
      crossFrameIsometry_apply hsize hcardV hcardW
        frame frame' hframe hframe' (1 : Fin 2)
  have hnormResidual :
      ‖residual first second‖ = ‖residual first' second'‖ :=
    norm_residual_eq hfirst hsecond hfirst' hsecond' hinner
  have hsecondExpansion :
      second = inner ℝ first second • first +
        ‖residual first second‖ • normal := by
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hsecondExpansion' :
      inner ℝ first' second' • first' +
          ‖residual first' second'‖ • normal' = second' := by
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  refine ⟨isometry, hmapFirst, ?_⟩
  rw [hsecondExpansion, map_add, map_smul, map_smul, hmapFirst,
    hmapNormal, hnormResidual, hinner, hsecondExpansion']

noncomputable def edgeDirection (first second : V) : V :=
  NormedSpace.normalize (residual first second)

noncomputable def normalResidual (first second third : V) : V :=
  third - inner ℝ first third • first -
    inner ℝ (edgeDirection first second) third • edgeDirection first second

noncomputable def sideNormal (first second third : V) : V :=
  NormedSpace.normalize (normalResidual first second third)

theorem residual_map
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (isometry : V ≃ₗᵢ[ℝ] W) (first second : V) :
    residual (isometry first) (isometry second) =
      isometry (residual first second) := by
  simp only [residual, LinearIsometryEquiv.inner_map_map,
    map_sub, map_smul]

theorem edgeDirection_map
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (isometry : V ≃ₗᵢ[ℝ] W) (first second : V) :
    edgeDirection (isometry first) (isometry second) =
      isometry (edgeDirection first second) := by
  simp only [edgeDirection, NormedSpace.normalize, residual_map,
    LinearIsometryEquiv.norm_map, map_smul]

theorem edgeDirection_norm
    {first second : V} (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first) :
    ‖edgeDirection first second‖ = 1 := by
  exact NormedSpace.norm_normalize (residual_ne_zero hncollinear)

theorem sqrt_mul_radius_eq_angle_of_modelSphereDistance_eq
    {curvature radius : ℝ} {first second : ModelPolarAmbient V}
    (hcurvature : 0 < curvature)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hdistance : modelSphereDistance curvature first second = radius) :
    Real.sqrt curvature * radius =
      InnerProductGeometry.angle first second := by
  rw [← hdistance,
    modelSphereDistance_eq_angle curvature hfirst hsecond,
    mul_div_cancel₀ _ (Real.sqrt_pos.2 hcurvature).ne']

theorem inner_eq_cos_sqrt_mul_radius_of_modelSphereDistance_eq
    {curvature radius : ℝ} {first second : ModelPolarAmbient V}
    (hcurvature : 0 < curvature)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hdistance : modelSphereDistance curvature first second = radius) :
    inner ℝ first second = Real.cos (Real.sqrt curvature * radius) := by
  rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hfirst hsecond,
    sqrt_mul_radius_eq_angle_of_modelSphereDistance_eq
      hcurvature hfirst hsecond hdistance]

theorem norm_residual_eq_sin_sqrt_mul_radius
    {curvature radius : ℝ} {first second : ModelPolarAmbient V}
    (hcurvature : 0 < curvature)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hdistance : modelSphereDistance curvature first second = radius) :
    ‖residual first second‖ =
      Real.sin (Real.sqrt curvature * radius) := by
  have hangle := sqrt_mul_radius_eq_angle_of_modelSphereDistance_eq
    hcurvature hfirst hsecond hdistance
  have hsinNonnegative :
      0 ≤ Real.sin (Real.sqrt curvature * radius) := by
    rw [hangle]
    exact Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg first second)
      (InnerProductGeometry.angle_le_pi first second)
  have hinner := inner_eq_cos_sqrt_mul_radius_of_modelSphereDistance_eq
    hcurvature hfirst hsecond hdistance
  have hresidualSq :
      ‖residual first second‖ ^ 2 =
        1 - inner ℝ first second ^ 2 := by
    rw [residual, norm_sub_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      real_inner_comm second first, hfirst, hsecond, one_pow, mul_one, sq_abs]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) hsinNonnegative).mp
  rw [hresidualSq, hinner]
  nlinarith [Real.sin_sq_add_cos_sq (Real.sqrt curvature * radius)]

theorem inner_eq_modelPolar_inner_edgeDirections
    {curvature firstRadius lastRadius : ℝ}
    {origin first last : ModelPolarAmbient V}
    (hcurvature : 0 < curvature)
    (horigin : ‖origin‖ = 1) (hfirst : ‖first‖ = 1)
    (hlast : ‖last‖ = 1)
    (hfirstRadius :
      modelSphereDistance curvature origin first = firstRadius)
    (hlastRadius :
      modelSphereDistance curvature origin last = lastRadius) :
    inner ℝ first last =
      inner ℝ
        (modelPolarPoint curvature firstRadius
          (edgeDirection origin first))
        (modelPolarPoint curvature lastRadius
          (edgeDirection origin last)) := by
  have hfirstExpansion :
      first = inner ℝ origin first • origin +
        ‖residual origin first‖ • edgeDirection origin first := by
    change first = inner ℝ origin first • origin +
      ‖residual origin first‖ •
        NormedSpace.normalize (residual origin first)
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hlastExpansion :
      last = inner ℝ origin last • origin +
        ‖residual origin last‖ • edgeDirection origin last := by
    change last = inner ℝ origin last • origin +
      ‖residual origin last‖ •
        NormedSpace.normalize (residual origin last)
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hfirstInner :=
    inner_eq_cos_sqrt_mul_radius_of_modelSphereDistance_eq
      hcurvature horigin hfirst hfirstRadius
  have hlastInner :=
    inner_eq_cos_sqrt_mul_radius_of_modelSphereDistance_eq
      hcurvature horigin hlast hlastRadius
  have hfirstResidual :=
    norm_residual_eq_sin_sqrt_mul_radius
      hcurvature horigin hfirst hfirstRadius
  have hlastResidual :=
    norm_residual_eq_sin_sqrt_mul_radius
      hcurvature horigin hlast hlastRadius
  have horiginFirstDirection :
      inner ℝ origin (edgeDirection origin first) = 0 := by
    simp only [edgeDirection, NormedSpace.normalize, real_inner_smul_right,
      inner_residual_eq_zero horigin, mul_zero]
  have horiginLastDirection :
      inner ℝ origin (edgeDirection origin last) = 0 := by
    simp only [edgeDirection, NormedSpace.normalize, real_inner_smul_right,
      inner_residual_eq_zero horigin, mul_zero]
  have hfirstDirectionOrigin :
      inner ℝ (edgeDirection origin first) origin = 0 := by
    rw [real_inner_comm, horiginFirstDirection]
  calc
    inner ℝ first last =
        inner ℝ
          (inner ℝ origin first • origin +
            ‖residual origin first‖ • edgeDirection origin first)
          (inner ℝ origin last • origin +
            ‖residual origin last‖ • edgeDirection origin last) :=
      congrArg₂ (inner ℝ) hfirstExpansion hlastExpansion
    _ = Real.cos (Real.sqrt curvature * firstRadius) *
          Real.cos (Real.sqrt curvature * lastRadius) +
        Real.sin (Real.sqrt curvature * firstRadius) *
          Real.sin (Real.sqrt curvature * lastRadius) *
            inner ℝ (edgeDirection origin first)
              (edgeDirection origin last) := by
      simp only [inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, horigin,
        horiginLastDirection, hfirstDirectionOrigin,
        hfirstInner, hlastInner, hfirstResidual, hlastResidual,
        one_pow, mul_one, mul_zero, add_zero, zero_add]
      ring
    _ = inner ℝ
        (modelPolarPoint curvature firstRadius
          (edgeDirection origin first))
        (modelPolarPoint curvature lastRadius
          (edgeDirection origin last)) := by
      rw [modelPolarPoint_inner]

theorem modelHingeDistance_edgeDirections_eq_modelSphereDistance
    {curvature firstRadius lastRadius : ℝ}
    {origin first last : ModelPolarAmbient V}
    (hcurvature : 0 < curvature)
    (horigin : ‖origin‖ = 1) (hfirst : ‖first‖ = 1)
    (hlast : ‖last‖ = 1)
    (hfirstRadius :
      modelSphereDistance curvature origin first = firstRadius)
    (hlastRadius :
      modelSphereDistance curvature origin last = lastRadius) :
    modelHingeDistance curvature firstRadius lastRadius
        (edgeDirection origin first) (edgeDirection origin last) =
      modelSphereDistance curvature first last := by
  rw [modelHingeDistance_eq_modelSphereDistance]
  unfold modelSphereDistance
  rw [(inner_eq_modelPolar_inner_edgeDirections
    hcurvature horigin hfirst hlast hfirstRadius hlastRadius).symm]

theorem inner_first_edgeDirection_eq_zero
    {first second : V} (hfirst : ‖first‖ = 1) :
    inner ℝ first (edgeDirection first second) = 0 := by
  simp only [edgeDirection, NormedSpace.normalize, real_inner_smul_right,
    inner_residual_eq_zero hfirst, mul_zero]

theorem inner_first_normalResidual_eq_zero
    {first second third : V} (hfirst : ‖first‖ = 1) :
    inner ℝ first (normalResidual first second third) = 0 := by
  simp only [normalResidual, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hfirst, one_pow, mul_one,
    inner_first_edgeDirection_eq_zero hfirst, mul_zero, sub_self]

theorem inner_edgeDirection_normalResidual_eq_zero
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first) :
    inner ℝ (edgeDirection first second)
      (normalResidual first second third) = 0 := by
  have hreverse :
      inner ℝ (edgeDirection first second) first = 0 := by
    rw [real_inner_comm, inner_first_edgeDirection_eq_zero hfirst]
  simp only [normalResidual, inner_sub_right, real_inner_smul_right,
    hreverse, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
    edgeDirection_norm hncollinear, one_pow, mul_one, sub_self]

theorem sideNormal_norm
    {first second third : V}
    (hnormal : normalResidual first second third ≠ 0) :
    ‖sideNormal first second third‖ = 1 := by
  exact NormedSpace.norm_normalize hnormal

theorem normalResidual_ne_zero_of_sideNormal_eq_unit
    {first second third normal : V}
    (hside : sideNormal first second third = normal)
    (hnormal : ‖normal‖ = 1) :
    normalResidual first second third ≠ 0 := by
  intro hzero
  have hsideZero : sideNormal first second third = 0 := by
    simp only [sideNormal, hzero, NormedSpace.normalize_zero_eq_zero]
  have hnormalZero : normal = 0 := hside.symm.trans hsideZero
  rw [hnormalZero, norm_zero] at hnormal
  norm_num at hnormal

theorem inner_first_sideNormal_eq_zero
    {first second third : V} (hfirst : ‖first‖ = 1) :
    inner ℝ first (sideNormal first second third) = 0 := by
  simp only [sideNormal, NormedSpace.normalize, real_inner_smul_right,
    inner_first_normalResidual_eq_zero hfirst, mul_zero]

theorem inner_edgeDirection_sideNormal_eq_zero
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first) :
    inner ℝ (edgeDirection first second)
      (sideNormal first second third) = 0 := by
  simp only [sideNormal, NormedSpace.normalize, real_inner_smul_right,
    inner_edgeDirection_normalResidual_eq_zero hfirst hncollinear, mul_zero]

theorem inner_second_sideNormal_eq_zero
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first) :
    inner ℝ second (sideNormal first second third) = 0 := by
  have hdecomposition :
      second = inner ℝ first second • first +
        ‖residual first second‖ • edgeDirection first second := by
    change second = inner ℝ first second • first +
      ‖residual first second‖ •
        NormedSpace.normalize (residual first second)
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  calc
    inner ℝ second (sideNormal first second third) =
        inner ℝ
          (inner ℝ first second • first +
            ‖residual first second‖ • edgeDirection first second)
          (sideNormal first second third) := congrArg
            (fun value => inner ℝ value (sideNormal first second third))
            hdecomposition
    _ = 0 := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_first_sideNormal_eq_zero hfirst,
        inner_edgeDirection_sideNormal_eq_zero hfirst hncollinear]
      simp

theorem inner_normalResidual_sideNormal_eq_norm
    {first second third : V}
    (hnormal : normalResidual first second third ≠ 0) :
    inner ℝ (normalResidual first second third)
      (sideNormal first second third) =
        ‖normalResidual first second third‖ := by
  rw [sideNormal, NormedSpace.normalize, real_inner_smul_right,
    real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnormal), one_mul]

theorem inner_third_sideNormal_eq_norm
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hnormal : normalResidual first second third ≠ 0) :
    inner ℝ third (sideNormal first second third) =
        ‖normalResidual first second third‖ := by
  have hdecomposition :
      third = inner ℝ first third • first +
        inner ℝ (edgeDirection first second) third •
          edgeDirection first second +
        normalResidual first second third := by
    simp only [normalResidual]
    abel
  calc
    inner ℝ third (sideNormal first second third) =
        inner ℝ
          (inner ℝ first third • first +
            inner ℝ (edgeDirection first second) third •
              edgeDirection first second +
            normalResidual first second third)
          (sideNormal first second third) := congrArg
            (fun value => inner ℝ value (sideNormal first second third))
            hdecomposition
    _ = ‖normalResidual first second third‖ := by
      rw [inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, inner_first_sideNormal_eq_zero hfirst,
        inner_edgeDirection_sideNormal_eq_zero hfirst hncollinear,
        inner_normalResidual_sideNormal_eq_norm hnormal]
      simp

theorem linearIndependent_triple_of_normalResidual_ne_zero
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hnormal : normalResidual first second third ≠ 0) :
    LinearIndependent ℝ ![first, second, third] := by
  have hfirstNe : first ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hfirst
    norm_num at hfirst
  have hpair : LinearIndependent ℝ ![first, second] := by
    rw [LinearIndependent.pair_iff' hfirstNe]
    intro scalar heq
    exact hncollinear ⟨scalar, heq.symm⟩
  have hthirdOutside :
      third ∉ Submodule.span ℝ (Set.range ![first, second]) := by
    intro hmem
    obtain ⟨coefficients, hcoefficients⟩ :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
    rw [Fin.sum_univ_two] at hcoefficients
    have hinner := congrArg
      (fun value => inner ℝ value (sideNormal first second third))
      hcoefficients
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hinner
    change
      coefficients 0 * inner ℝ first (sideNormal first second third) +
          coefficients 1 * inner ℝ second (sideNormal first second third) =
        inner ℝ third (sideNormal first second third) at hinner
    rw [inner_first_sideNormal_eq_zero hfirst,
      inner_second_sideNormal_eq_zero hfirst hncollinear,
      inner_third_sideNormal_eq_norm hfirst hncollinear hnormal] at hinner
    simp only [mul_zero, add_zero] at hinner
    exact (norm_ne_zero_iff.mpr hnormal) hinner.symm
  rw [show ![first, second, third] =
      Fin.snoc ![first, second] third by
        funext index
        fin_cases index <;> rfl]
  exact hpair.finSnoc hthirdOutside

theorem normalResidual_ne_zero_of_linearIndependent_triple
    {first second third : V}
    (hindependent : LinearIndependent ℝ ![first, second, third]) :
    normalResidual first second third ≠ 0 := by
  have hsnoc : LinearIndependent ℝ (Fin.snoc ![first, second] third) := by
    rw [show Fin.snoc ![first, second] third =
        ![first, second, third] by
          funext index
          fin_cases index <;> rfl]
    exact hindependent
  have hthirdOutside :=
    (linearIndependent_finSnoc.mp hsnoc).2
  intro hzero
  apply hthirdOutside
  let edgeSpan := Submodule.span ℝ (Set.range ![first, second])
  have hfirstMem : first ∈ edgeSpan := by
    exact Submodule.subset_span (Set.mem_range_self (0 : Fin 2))
  have hsecondMem : second ∈ edgeSpan := by
    exact Submodule.subset_span (Set.mem_range_self (1 : Fin 2))
  have hresidualMem : residual first second ∈ edgeSpan := by
    exact edgeSpan.sub_mem hsecondMem (edgeSpan.smul_mem _ hfirstMem)
  have hedgeMem : edgeDirection first second ∈ edgeSpan := by
    change ‖residual first second‖⁻¹ • residual first second ∈ edgeSpan
    exact edgeSpan.smul_mem _ hresidualMem
  have hthirdEq :
      third =
        inner ℝ first third • first +
          inner ℝ (edgeDirection first second) third •
            edgeDirection first second := by
    apply sub_eq_zero.mp
    calc
      third -
          (inner ℝ first third • first +
            inner ℝ (edgeDirection first second) third •
              edgeDirection first second) =
          normalResidual first second third := by
            simp only [normalResidual]
            abel
      _ = 0 := hzero
  rw [hthirdEq]
  exact edgeSpan.add_mem
    (edgeSpan.smul_mem _ hfirstMem) (edgeSpan.smul_mem _ hedgeMem)

theorem noncollinear_of_linearIndependent_pair
    {first second : V}
    (hindependent : LinearIndependent ℝ ![first, second]) :
    ¬ ∃ scalar : ℝ, second = scalar • first := by
  have hfirstNe : first ≠ 0 :=
    LinearIndependent.ne_zero 0 hindependent
  rw [LinearIndependent.pair_iff' hfirstNe] at hindependent
  rintro ⟨scalar, hscalar⟩
  exact hindependent scalar hscalar.symm

theorem noncollinear_first_second_of_linearIndependent_triple
    {first second third : V}
    (hindependent : LinearIndependent ℝ ![first, second, third]) :
    ¬ ∃ scalar : ℝ, second = scalar • first := by
  have hpair : LinearIndependent ℝ ![first, second] := by
    have hrestricted :=
      hindependent.comp Fin.castSucc (Fin.castSucc_injective 2)
    convert hrestricted using 1
    funext index
    fin_cases index <;> rfl
  exact noncollinear_of_linearIndependent_pair hpair

theorem LinearIndependent.triple_swap_second_third
    {first second third : V}
    (hindependent : LinearIndependent ℝ ![first, second, third]) :
    LinearIndependent ℝ ![first, third, second] := by
  let permutation : Fin 3 ≃ Fin 3 := {
    toFun := ![0, 2, 1]
    invFun := ![0, 2, 1]
    left_inv := by
      intro index
      fin_cases index <;> rfl
    right_inv := by
      intro index
      fin_cases index <;> rfl
  }
  have hpermuted := hindependent.comp permutation permutation.injective
  convert hpermuted using 1
  funext index
  fin_cases index <;> rfl

theorem LinearIndependent.triple_reverse
    {first second third : V}
    (hindependent : LinearIndependent ℝ ![first, second, third]) :
    LinearIndependent ℝ ![third, second, first] := by
  let permutation : Fin 3 ≃ Fin 3 := {
    toFun := ![2, 1, 0]
    invFun := ![2, 1, 0]
    left_inv := by
      intro index
      fin_cases index <;> rfl
    right_inv := by
      intro index
      fin_cases index <;> rfl
  }
  have hpermuted := hindependent.comp permutation permutation.injective
  convert hpermuted using 1
  funext index
  fin_cases index <;> rfl

theorem linearIndependent_modelPolarPoint_triple
    {curvature firstRadius lastRadius : ℝ}
    {first last : V}
    (hfirstSin :
      Real.sin (Real.sqrt curvature * firstRadius) ≠ 0)
    (hlastSin :
      Real.sin (Real.sqrt curvature * lastRadius) ≠ 0)
    (hdirections : LinearIndependent ℝ ![first, last]) :
    LinearIndependent ℝ
      ![modelPolarPoint curvature 0 first,
        modelPolarPoint curvature firstRadius first,
        modelPolarPoint curvature lastRadius last] := by
  rw [Fintype.linearIndependent_iff]
  intro coefficients hsum
  rw [Fin.sum_univ_three] at hsum
  change
    coefficients 0 • modelPolarPoint curvature 0 first +
          coefficients 1 • modelPolarPoint curvature firstRadius first +
        coefficients 2 • modelPolarPoint curvature lastRadius last =
      0 at hsum
  have hsnd := congrArg WithLp.snd hsum
  simp only [WithLp.add_snd, WithLp.smul_snd, modelPolarPoint_snd,
    mul_zero, Real.sin_zero, smul_zero, zero_smul,
    zero_add, WithLp.zero_snd, smul_smul] at hsnd
  have hdirectionCoefficients :=
    LinearIndependent.pair_iff.mp hdirections
      (coefficients 1 * Real.sin (Real.sqrt curvature * firstRadius))
      (coefficients 2 * Real.sin (Real.sqrt curvature * lastRadius))
      hsnd
  have hfirstCoefficient : coefficients 1 = 0 :=
    (mul_eq_zero.mp hdirectionCoefficients.1).resolve_right hfirstSin
  have hlastCoefficient : coefficients 2 = 0 :=
    (mul_eq_zero.mp hdirectionCoefficients.2).resolve_right hlastSin
  simp only [hfirstCoefficient, hlastCoefficient, zero_smul, add_zero] at hsum
  have hfst := congrArg WithLp.fst hsum
  simp only [WithLp.smul_fst, modelPolarPoint_fst,
    mul_zero, Real.cos_zero, smul_eq_mul, WithLp.zero_fst, mul_one] at hfst
  intro index
  fin_cases index
  · exact hfst
  · exact hfirstCoefficient
  · exact hlastCoefficient

theorem modelPolarPoint_triple_certificates
    {curvature firstRadius lastRadius : ℝ}
    {first last : V}
    (hcurvature : 0 < curvature)
    (hfirstRadius : 0 < firstRadius)
    (hlastRadius : 0 < lastRadius)
    (hfirstBound : firstRadius < Real.pi / 2 / Real.sqrt curvature)
    (hlastBound : lastRadius < Real.pi / 2 / Real.sqrt curvature)
    (hdirections : LinearIndependent ℝ ![first, last]) :
    (¬ ∃ scalar : ℝ,
        modelPolarPoint curvature firstRadius first =
          scalar • modelPolarPoint curvature 0 first) ∧
      normalResidual
        (modelPolarPoint curvature 0 first)
        (modelPolarPoint curvature firstRadius first)
        (modelPolarPoint curvature lastRadius last) ≠ 0 := by
  have hindependent := linearIndependent_modelPolarPoint_triple
    (modelPolarPoint_sin_pos hcurvature hfirstRadius hfirstBound).ne'
    (modelPolarPoint_sin_pos hcurvature hlastRadius hlastBound).ne'
    hdirections
  exact
    ⟨noncollinear_first_second_of_linearIndependent_triple hindependent,
      normalResidual_ne_zero_of_linearIndependent_triple hindependent⟩

theorem noncollinear_of_modelSphereDistance_pos_lt
    {curvature : ℝ}
    {first second : ModelPolarAmbient V}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hpositive : 0 < modelSphereDistance curvature first second)
    (hdiameter :
      modelSphereDistance curvature first second <
        Real.pi / Real.sqrt curvature) :
    ¬ ∃ scalar : ℝ, second = scalar • first := by
  have hne : first ≠ second := by
    intro hequal
    have hzero :
        modelSphereDistance curvature first second = 0 := by
      rw [← hequal]
      simp only [modelSphereDistance, real_inner_self_eq_norm_sq,
        hfirst, one_pow, Real.arccos_one, zero_div]
    linarith
  have hneNeg : first ≠ -second := by
    intro hequal
    have hsecondEq : second = -first := by
      have hneg := congrArg Neg.neg hequal
      simpa only [neg_neg] using hneg.symm
    have hdiameterEq :
        modelSphereDistance curvature first second =
          Real.pi / Real.sqrt curvature := by
      rw [hsecondEq]
      simp only [modelSphereDistance, inner_neg_right,
        real_inner_self_eq_norm_sq, hfirst, one_pow,
        Real.arccos_neg_one]
    linarith
  exact noncollinear_of_linearIndependent_pair
    (linearIndependent_unit_pair_of_ne_of_ne_neg
      hfirst hsecond hne hneNeg)

theorem orthonormal_edgeFrame
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hnormal : normalResidual first second third ≠ 0) :
    Orthonormal ℝ
      ![first, edgeDirection first second, sideNormal first second third] := by
  rw [show ![first, edgeDirection first second, sideNormal first second third] =
    Matrix.vecCons first
      ![edgeDirection first second, sideNormal first second third] by rfl]
  rw [orthonormal_vecCons_iff]
  refine ⟨hfirst, ?_, ?_⟩
  · intro index
    fin_cases index
    · exact inner_first_edgeDirection_eq_zero hfirst
    · exact inner_first_sideNormal_eq_zero hfirst
  · rw [show ![edgeDirection first second, sideNormal first second third] =
      Matrix.vecCons (edgeDirection first second)
        ![sideNormal first second third] by rfl]
    rw [orthonormal_vecCons_iff]
    refine ⟨edgeDirection_norm hncollinear, ?_, ?_⟩
    · intro index
      fin_cases index
      exact inner_edgeDirection_sideNormal_eq_zero hfirst hncollinear
    · rw [show ![sideNormal first second third] =
        Matrix.vecCons (sideNormal first second third) ![] by rfl]
      rw [orthonormal_vecCons_iff]
      exact ⟨sideNormal_norm hnormal,
        ⟨fun index => Fin.elim0 index, Orthonormal.of_isEmpty _⟩⟩

theorem orthonormal_edgeFrame_neg_side
    {first second third : V}
    (hfirst : ‖first‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hnormal : normalResidual first second third ≠ 0) :
    Orthonormal ℝ
      ![first, edgeDirection first second, -sideNormal first second third] := by
  rw [show ![first, edgeDirection first second, -sideNormal first second third] =
    Matrix.vecCons first
      ![edgeDirection first second, -sideNormal first second third] by rfl]
  rw [orthonormal_vecCons_iff]
  refine ⟨hfirst, ?_, ?_⟩
  · intro index
    fin_cases index
    · exact inner_first_edgeDirection_eq_zero hfirst
    · change inner ℝ first (-sideNormal first second third) = 0
      rw [inner_neg_right, inner_first_sideNormal_eq_zero hfirst, neg_zero]
  · rw [show ![edgeDirection first second, -sideNormal first second third] =
      Matrix.vecCons (edgeDirection first second)
        ![-sideNormal first second third] by rfl]
    rw [orthonormal_vecCons_iff]
    refine ⟨edgeDirection_norm hncollinear, ?_, ?_⟩
    · intro index
      fin_cases index
      change inner ℝ (edgeDirection first second)
        (-sideNormal first second third) = 0
      rw [inner_neg_right,
        inner_edgeDirection_sideNormal_eq_zero hfirst hncollinear, neg_zero]
    · rw [show ![-sideNormal first second third] =
        Matrix.vecCons (-sideNormal first second third) ![] by rfl]
      rw [orthonormal_vecCons_iff]
      exact ⟨by rw [norm_neg, sideNormal_norm hnormal],
        ⟨fun index => Fin.elim0 index, Orthonormal.of_isEmpty _⟩⟩

structure OrientedModelEdge (first second : V) where
  first_unit : ‖first‖ = 1
  second_unit : ‖second‖ = 1
  noncollinear : ¬ ∃ scalar : ℝ, second = scalar • first
  normal : V
  normal_unit : ‖normal‖ = 1
  normal_first : inner ℝ first normal = 0
  normal_edge : inner ℝ (edgeDirection first second) normal = 0

theorem inner_edgeDirection_normal_eq_zero_of_endpoints
    {first second normal : V}
    (hfirst : inner ℝ first normal = 0)
    (hsecond : inner ℝ second normal = 0) :
    inner ℝ (edgeDirection first second) normal = 0 := by
  simp only [edgeDirection, NormedSpace.normalize, real_inner_smul_left,
    residual, inner_sub_left, real_inner_smul_left, hfirst, hsecond,
    mul_zero, sub_zero]

noncomputable def OrientedModelEdge.ofNormal
    {first second normal : V}
    (hfirstUnit : ‖first‖ = 1)
    (hsecondUnit : ‖second‖ = 1)
    (hnoncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hnormalUnit : ‖normal‖ = 1)
    (hfirstNormal : inner ℝ first normal = 0)
    (hsecondNormal : inner ℝ second normal = 0) :
    OrientedModelEdge first second where
  first_unit := hfirstUnit
  second_unit := hsecondUnit
  noncollinear := hnoncollinear
  normal := normal
  normal_unit := hnormalUnit
  normal_first := hfirstNormal
  normal_edge :=
    inner_edgeDirection_normal_eq_zero_of_endpoints
      hfirstNormal hsecondNormal

theorem OrientedModelEdge.orthonormal_frame
    {first second : V} (edge : OrientedModelEdge first second) :
    Orthonormal ℝ ![first, edgeDirection first second, edge.normal] := by
  rw [show ![first, edgeDirection first second, edge.normal] =
    Matrix.vecCons first ![edgeDirection first second, edge.normal] by rfl]
  rw [orthonormal_vecCons_iff]
  refine ⟨edge.first_unit, ?_, ?_⟩
  · intro index
    fin_cases index
    · exact inner_first_edgeDirection_eq_zero edge.first_unit
    · exact edge.normal_first
  · rw [show ![edgeDirection first second, edge.normal] =
      Matrix.vecCons (edgeDirection first second) ![edge.normal] by rfl]
    rw [orthonormal_vecCons_iff]
    refine ⟨edgeDirection_norm edge.noncollinear, ?_, ?_⟩
    · intro index
      fin_cases index
      exact edge.normal_edge
    · rw [show ![edge.normal] =
        Matrix.vecCons edge.normal ![] by rfl]
      rw [orthonormal_vecCons_iff]
      exact ⟨edge.normal_unit,
        ⟨fun index => Fin.elim0 index, Orthonormal.of_isEmpty _⟩⟩

theorem OrientedModelEdge.normal_second
    {first second : V} (edge : OrientedModelEdge first second) :
    inner ℝ second edge.normal = 0 := by
  have hdecomposition :
      second = inner ℝ first second • first +
        ‖residual first second‖ • edgeDirection first second := by
    change second = inner ℝ first second • first +
      ‖residual first second‖ •
        NormedSpace.normalize (residual first second)
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  calc
    inner ℝ second edge.normal =
        inner ℝ
          (inner ℝ first second • first +
            ‖residual first second‖ • edgeDirection first second)
          edge.normal := congrArg
            (fun value => inner ℝ value edge.normal) hdecomposition
    _ = 0 := by
      rw [inner_add_left, real_inner_smul_left,
        real_inner_smul_left, edge.normal_first, edge.normal_edge]
      simp

theorem OrientedModelEdge.normal_reverse_edge
    {first second : V} (edge : OrientedModelEdge first second) :
    inner ℝ (edgeDirection second first) edge.normal = 0 := by
  simp only [edgeDirection, NormedSpace.normalize, real_inner_smul_left,
    residual, inner_sub_left, edge.normal_first, edge.normal_second,
    real_inner_smul_left, mul_zero, sub_zero]

theorem OrientedModelEdge.reverse_noncollinear
    {first second : V} (edge : OrientedModelEdge first second) :
    ¬ ∃ scalar : ℝ, first = scalar • second := by
  have hfirstNe : first ≠ 0 := by
    intro hzero
    have hunit := edge.first_unit
    rw [hzero, norm_zero] at hunit
    norm_num at hunit
  have hindependent : LinearIndependent ℝ ![first, second] := by
    rw [LinearIndependent.pair_iff' hfirstNe]
    intro scalar hscalar
    exact edge.noncollinear ⟨scalar, hscalar.symm⟩
  exact noncollinear_of_linearIndependent_pair
    (LinearIndependent.pair_symm_iff.mp hindependent)

noncomputable def OrientedModelEdge.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {first second : V}
    (isometry : V ≃ₗᵢ[ℝ] W)
    (edge : OrientedModelEdge first second) :
    OrientedModelEdge (isometry first) (isometry second) where
  first_unit := by
    rw [LinearIsometryEquiv.norm_map, edge.first_unit]
  second_unit := by
    rw [LinearIsometryEquiv.norm_map, edge.second_unit]
  noncollinear := by
    rintro ⟨scalar, hscalar⟩
    apply edge.noncollinear
    refine ⟨scalar, isometry.injective ?_⟩
    simpa only [map_smul] using hscalar
  normal := isometry edge.normal
  normal_unit := by
    rw [LinearIsometryEquiv.norm_map, edge.normal_unit]
  normal_first := by
    rw [LinearIsometryEquiv.inner_map_map, edge.normal_first]
  normal_edge := by
    rw [edgeDirection_map, LinearIsometryEquiv.inner_map_map, edge.normal_edge]

structure DevelopedBoundaryEdge
    (curvature length : ℝ) (first second : ModelPolarAmbient V)
    extends OrientedModelEdge first second where
  length_exact : modelSphereDistance curvature first second = length

noncomputable def DevelopedBoundaryEdge.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature length : ℝ}
    {first second : ModelPolarAmbient V}
    (isometry : ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W)
    (edge : DevelopedBoundaryEdge (V := V)
      curvature length first second) :
    DevelopedBoundaryEdge (V := W)
      curvature length (isometry first) (isometry second) where
  toOrientedModelEdge := edge.toOrientedModelEdge.transport isometry
  length_exact := by
    calc
      modelSphereDistance curvature (isometry first) (isometry second) =
          modelSphereDistance curvature first second := by
            unfold modelSphereDistance
            rw [LinearIsometryEquiv.inner_map_map]
      _ = length := edge.length_exact

noncomputable def DevelopedBoundaryEdge.reverse
    {curvature length : ℝ} {first second : ModelPolarAmbient V}
    (edge : DevelopedBoundaryEdge (V := V) curvature length first second)
    (hreverseNormal : inner ℝ (edgeDirection second first) edge.normal = 0)
    (hreverseNoncollinear : ¬ ∃ scalar : ℝ, first = scalar • second) :
    DevelopedBoundaryEdge (V := V) curvature length second first where
  first_unit := edge.second_unit
  second_unit := edge.first_unit
  noncollinear := hreverseNoncollinear
  normal := edge.normal
  normal_unit := edge.normal_unit
  normal_first := by
    rw [real_inner_comm]
    have hedgeSecond :
        inner ℝ second edge.normal = 0 := by
      have hdecomposition :
          second = inner ℝ first second • first +
            ‖residual first second‖ • edgeDirection first second := by
        change second = inner ℝ first second • first +
          ‖residual first second‖ •
            NormedSpace.normalize (residual first second)
        rw [NormedSpace.norm_smul_normalize]
        simp only [residual]
        abel
      calc
        inner ℝ second edge.normal =
            inner ℝ
              (inner ℝ first second • first +
                ‖residual first second‖ • edgeDirection first second)
              edge.normal := congrArg
                (fun value => inner ℝ value edge.normal) hdecomposition
        _ = 0 := by
          rw [inner_add_left, real_inner_smul_left,
            real_inner_smul_left, edge.normal_first, edge.normal_edge]
          simp
    rw [real_inner_comm] at hedgeSecond
    exact hedgeSecond
  normal_edge := hreverseNormal
  length_exact := by
    simpa only [modelSphereDistance, real_inner_comm] using edge.length_exact

noncomputable def DevelopedBoundaryEdge.reverseAuto
    {curvature length : ℝ} {first second : ModelPolarAmbient V}
    (edge : DevelopedBoundaryEdge (V := V)
      curvature length first second) :
    DevelopedBoundaryEdge (V := V) curvature length second first :=
  edge.reverse edge.normal_reverse_edge edge.reverse_noncollinear

structure DevelopedBoundarySplit
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    (shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second) where
  point : ModelPolarAmbient V
  firstEdge : DevelopedBoundaryEdge (V := V)
    curvature firstLength first point
  secondEdge : DevelopedBoundaryEdge (V := V)
    curvature secondLength point second
  attached_side :
    sideNormal first second point = shared.normal
  first_outward :
    firstEdge.normal = -sideNormal first point second
  second_outward :
    secondEdge.normal = -sideNormal point second first

structure DevelopedBoundaryReplacement
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    (shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second) where
  point : ModelPolarAmbient V
  firstEdge : DevelopedBoundaryEdge (V := V)
    curvature firstLength first point
  secondEdge : DevelopedBoundaryEdge (V := V)
    curvature secondLength point second

noncomputable def DevelopedBoundarySplit.toReplacement
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    {shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second}
    (split : DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) shared) :
    DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) shared where
  point := split.point
  firstEdge := split.firstEdge
  secondEdge := split.secondEdge

inductive DevelopedBoundarySegment
    (curvature length : ℝ)
    (first second : ModelPolarAmbient V) : Type _
  | regular
      (edge : DevelopedBoundaryEdge (V := V)
        curvature length first second) :
      DevelopedBoundarySegment curvature length first second
  | collapsed
      (first_unit : ‖first‖ = 1)
      (points_eq : first = second)
      (length_zero : length = 0) :
      DevelopedBoundarySegment curvature length first second

theorem DevelopedBoundaryEdge.length_ne_zero
    {curvature length : ℝ} {first second : ModelPolarAmbient V}
    (edge : DevelopedBoundaryEdge (V := V)
      curvature length first second)
    (hcurvature : 0 < curvature) :
    length ≠ 0 := by
  intro hlength
  have hdistance : modelSphereDistance curvature first second = 0 :=
    edge.length_exact.trans hlength
  rw [modelSphereDistance_eq_angle curvature
    edge.first_unit edge.second_unit] at hdistance
  have hsqrt : Real.sqrt curvature ≠ 0 :=
    (Real.sqrt_pos.2 hcurvature).ne'
  have hangle : InnerProductGeometry.angle first second = 0 :=
    (div_eq_zero_iff.mp hdistance).resolve_right hsqrt
  obtain ⟨_, scalar, _, hscalar⟩ :=
    InnerProductGeometry.angle_eq_zero_iff.mp hangle
  exact edge.noncollinear ⟨scalar, hscalar⟩

theorem DevelopedBoundarySegment.points_eq_of_length_eq_zero
    {curvature length : ℝ} {first second : ModelPolarAmbient V}
    (segment : DevelopedBoundarySegment (V := V)
      curvature length first second)
    (hcurvature : 0 < curvature) (hlength : length = 0) :
    first = second := by
  cases segment with
  | regular edge =>
      exact False.elim (edge.length_ne_zero hcurvature hlength)
  | collapsed _ pointsEq _ =>
      exact pointsEq

noncomputable def DevelopedBoundarySegment.edgeOfLengthNeZero
    {curvature length : ℝ} {first second : ModelPolarAmbient V}
    (segment : DevelopedBoundarySegment (V := V)
      curvature length first second)
    (hlength : length ≠ 0) :
    DevelopedBoundaryEdge (V := V)
      curvature length first second := by
  cases segment with
  | regular edge =>
      exact edge
  | collapsed _ _ lengthZero =>
      exact False.elim (hlength lengthZero)

noncomputable def DevelopedBoundarySegment.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature length : ℝ}
    {first second : ModelPolarAmbient V}
    (isometry : ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W)
    (segment : DevelopedBoundarySegment (V := V)
      curvature length first second) :
    DevelopedBoundarySegment (V := W)
      curvature length (isometry first) (isometry second) := by
  cases segment with
  | regular edge =>
      exact .regular (edge.transport isometry)
  | collapsed firstUnit pointsEq lengthZero =>
      exact .collapsed
        (by rw [LinearIsometryEquiv.norm_map, firstUnit])
        (congrArg isometry pointsEq)
        lengthZero

inductive DevelopedBoundaryPath
    (curvature : ℝ) :
    List ℝ → ModelPolarAmbient V → ModelPolarAmbient V → Type _
  | nil (point : ModelPolarAmbient V) :
      DevelopedBoundaryPath curvature [] point point
  | cons {length : ℝ} {first middle last : ModelPolarAmbient V}
      {lengths : List ℝ}
      (segment : DevelopedBoundarySegment (V := V)
        curvature length first middle)
      (tail : DevelopedBoundaryPath curvature lengths middle last) :
      DevelopedBoundaryPath curvature (length :: lengths) first last

theorem DevelopedBoundaryPath.eq_of_nil
    {curvature : ℝ} {first last : ModelPolarAmbient V}
    (path : DevelopedBoundaryPath (V := V)
      curvature [] first last) :
    first = last := by
  cases path
  rfl

noncomputable def DevelopedBoundaryPath.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature : ℝ} {lengths : List ℝ}
    {first last : ModelPolarAmbient V}
    (isometry : ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W)
    (path : DevelopedBoundaryPath (V := V)
      curvature lengths first last) :
    DevelopedBoundaryPath (V := W)
      curvature lengths (isometry first) (isometry last) := by
  induction path with
  | nil point =>
      exact .nil (isometry point)
  | cons segment tail inductionHypothesis =>
      exact .cons (segment.transport isometry) inductionHypothesis

noncomputable def DevelopedBoundaryPath.append
    {curvature : ℝ}
    {first middle last : ModelPolarAmbient V}
    {firstLengths secondLengths : List ℝ}
    (front : DevelopedBoundaryPath (V := V)
      curvature firstLengths first middle)
    (back : DevelopedBoundaryPath (V := V)
      curvature secondLengths middle last) :
    DevelopedBoundaryPath (V := V)
      curvature (firstLengths ++ secondLengths) first last := by
  induction front with
  | nil =>
      simpa using back
  | cons segment tail inductionHypothesis =>
      exact .cons segment (inductionHypothesis back)

structure DevelopedBoundaryPathSplit
    (curvature : ℝ) (firstLengths secondLengths : List ℝ)
    (first last : ModelPolarAmbient V) where
  middle : ModelPolarAmbient V
  front : DevelopedBoundaryPath (V := V)
    curvature firstLengths first middle
  back : DevelopedBoundaryPath (V := V)
    curvature secondLengths middle last

theorem DevelopedBoundaryPath.exists_split
    {curvature : ℝ} {firstLengths secondLengths : List ℝ}
    {first last : ModelPolarAmbient V}
    (path : DevelopedBoundaryPath (V := V)
      curvature (firstLengths ++ secondLengths) first last) :
    Nonempty (DevelopedBoundaryPathSplit (V := V)
      curvature firstLengths secondLengths first last) := by
  induction firstLengths generalizing first with
  | nil =>
      exact ⟨{
        middle := first
        front := .nil first
        back := path }⟩
  | cons length lengths inductionHypothesis =>
      cases path with
      | cons segment tail =>
          obtain ⟨split⟩ := inductionHypothesis tail
          exact ⟨{
            middle := split.middle
            front := .cons segment split.front
            back := split.back }⟩

structure DevelopedBoundaryThreePart
    (curvature : ℝ)
    (firstLengths middleLengths lastLengths : List ℝ)
    (first last : ModelPolarAmbient V) where
  firstMiddle : ModelPolarAmbient V
  secondMiddle : ModelPolarAmbient V
  firstPath : DevelopedBoundaryPath (V := V)
    curvature firstLengths first firstMiddle
  middlePath : DevelopedBoundaryPath (V := V)
    curvature middleLengths firstMiddle secondMiddle
  lastPath : DevelopedBoundaryPath (V := V)
    curvature lastLengths secondMiddle last

structure DevelopedClosingHinge
    (curvature firstRadius lastRadius actualOpposite angleBudget : ℝ)
    (origin first last : ModelPolarAmbient V) where
  curvature_positive : 0 < curvature
  origin_unit : ‖origin‖ = 1
  first_unit : ‖first‖ = 1
  last_unit : ‖last‖ = 1
  first_noncollinear : ¬ ∃ scalar : ℝ, first = scalar • origin
  last_noncollinear : ¬ ∃ scalar : ℝ, last = scalar • origin
  first_radius_exact :
    modelSphereDistance curvature origin first = firstRadius
  last_radius_exact :
    modelSphereDistance curvature origin last = lastRadius
  opposite_dominated :
    actualOpposite ≤ modelSphereDistance curvature first last
  angle_le :
    InnerProductGeometry.angle
        (edgeDirection origin first) (edgeDirection origin last) ≤
      angleBudget

noncomputable def DevelopedClosingHinge.IsStrict
    {curvature firstRadius lastRadius actualOpposite angleBudget : ℝ}
    {origin first last : ModelPolarAmbient V}
    (_hinge : DevelopedClosingHinge (V := V)
      curvature firstRadius lastRadius actualOpposite angleBudget
      origin first last) : Prop :=
  actualOpposite < modelSphereDistance curvature first last ∨
    InnerProductGeometry.angle
        (edgeDirection origin first) (edgeDirection origin last) <
      angleBudget

theorem DevelopedClosingHinge.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature firstRadius lastRadius actualOpposite angleBudget : ℝ}
    {origin first last : ModelPolarAmbient V}
    (hinge : DevelopedClosingHinge (V := V)
      curvature firstRadius lastRadius actualOpposite angleBudget
      origin first last)
    (isometry : ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W) :
    DevelopedClosingHinge (V := W)
      curvature firstRadius lastRadius actualOpposite angleBudget
      (isometry origin) (isometry first) (isometry last) := by
  refine {
  curvature_positive := hinge.curvature_positive
  origin_unit := ?_
  first_unit := ?_
  last_unit := ?_
  first_noncollinear := ?_
  last_noncollinear := ?_
  first_radius_exact := ?_
  last_radius_exact := ?_
  opposite_dominated := ?_
  angle_le := ?_ }
  ·
    rw [LinearIsometryEquiv.norm_map, hinge.origin_unit]
  ·
    rw [LinearIsometryEquiv.norm_map, hinge.first_unit]
  ·
    rw [LinearIsometryEquiv.norm_map, hinge.last_unit]
  ·
    rintro ⟨scalar, hscalar⟩
    apply hinge.first_noncollinear
    refine ⟨scalar, isometry.injective ?_⟩
    simpa only [map_smul] using hscalar
  ·
    rintro ⟨scalar, hscalar⟩
    apply hinge.last_noncollinear
    refine ⟨scalar, isometry.injective ?_⟩
    simpa only [map_smul] using hscalar
  ·
    calc
      modelSphereDistance curvature (isometry origin) (isometry first) =
          modelSphereDistance curvature origin first := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]
      _ = firstRadius := hinge.first_radius_exact
  ·
    calc
      modelSphereDistance curvature (isometry origin) (isometry last) =
          modelSphereDistance curvature origin last := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]
      _ = lastRadius := hinge.last_radius_exact
  ·
    calc
      actualOpposite ≤ modelSphereDistance curvature first last :=
        hinge.opposite_dominated
      _ = modelSphereDistance curvature (isometry first) (isometry last) := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]
  ·
    rw [edgeDirection_map, edgeDirection_map]
    change InnerProductGeometry.angle
      (isometry.toLinearIsometry (edgeDirection origin first))
      (isometry.toLinearIsometry (edgeDirection origin last)) ≤ angleBudget
    rw [isometry.toLinearIsometry.angle_map]
    exact hinge.angle_le

theorem DevelopedClosingHinge.IsStrict.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature firstRadius lastRadius actualOpposite angleBudget : ℝ}
    {origin first last : ModelPolarAmbient V}
    (hinge : DevelopedClosingHinge (V := V)
      curvature firstRadius lastRadius actualOpposite angleBudget
      origin first last)
    (hstrict : hinge.IsStrict)
    (isometry : ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W) :
    (hinge.transport isometry).IsStrict := by
  rcases hstrict with hchord | hangle
  · left
    calc
      actualOpposite < modelSphereDistance curvature first last := hchord
      _ = modelSphereDistance curvature (isometry first) (isometry last) := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]
  · right
    rw [edgeDirection_map, edgeDirection_map]
    change InnerProductGeometry.angle
      (isometry.toLinearIsometry (edgeDirection origin first))
      (isometry.toLinearIsometry (edgeDirection origin last)) < angleBudget
    rw [isometry.toLinearIsometry.angle_map]
    exact hangle

structure DevelopedBoundaryTail
    (curvature inwardLength : ℝ)
    (doneLengths eastLengths : List ℝ)
    (first : ModelPolarAmbient V) where
  point : ModelPolarAmbient V
  doneEnd : ModelPolarAmbient V
  last : ModelPolarAmbient V
  inward : DevelopedBoundaryEdge (V := V)
    curvature inwardLength first point
  done : DevelopedBoundaryPath (V := V)
    curvature doneLengths point doneEnd
  east : DevelopedBoundaryPath (V := V)
    curvature eastLengths doneEnd last

noncomputable def DevelopedBoundaryTail.prependCollapsedDone
    {curvature inwardLength collapsedLength : ℝ}
    {doneLengths eastLengths : List ℝ}
    {first : ModelPolarAmbient V}
    (tail : DevelopedBoundaryTail (V := V)
      curvature inwardLength doneLengths eastLengths first)
    (hlength : collapsedLength = 0) :
    DevelopedBoundaryTail (V := V)
      curvature inwardLength (collapsedLength :: doneLengths)
      eastLengths first where
  point := tail.point
  doneEnd := tail.doneEnd
  last := tail.last
  inward := tail.inward
  done := .cons
    (.collapsed tail.inward.second_unit rfl hlength)
    tail.done
  east := tail.east

structure DevelopedBoundaryBlockZipper
    (curvature lowerSharedLength oldInwardLength : ℝ)
    (westLengths leftLengths doneLengths eastLengths : List ℝ)
    (start westEnd lowerFirst lowerSecond inwardLast doneEnd last :
      ModelPolarAmbient V) where
  west : DevelopedBoundaryPath (V := V)
    curvature westLengths start westEnd
  left : DevelopedBoundaryPath (V := V)
    curvature leftLengths westEnd lowerFirst
  lowerFocus : DevelopedBoundarySegment (V := V)
    curvature lowerSharedLength lowerFirst lowerSecond
  inward : DevelopedBoundarySegment (V := V)
    curvature oldInwardLength lowerSecond inwardLast
  done : DevelopedBoundaryPath (V := V)
    curvature doneLengths inwardLast doneEnd
  east : DevelopedBoundaryPath (V := V)
    curvature eastLengths doneEnd last

noncomputable def DevelopedBoundaryDiagonalCollapsedTail
    {curvature lowerSharedLength oldInwardLength : ℝ}
    {lowerFirst lowerSecond inwardLast doneEnd last :
      ModelPolarAmbient V}
    {doneLengths eastLengths : List ℝ}
    (lowerShared : DevelopedBoundaryEdge (V := V)
      curvature lowerSharedLength lowerFirst lowerSecond)
    (inward : DevelopedBoundaryEdge (V := V)
      curvature oldInwardLength lowerSecond inwardLast)
    (done : DevelopedBoundaryPath (V := V)
      curvature doneLengths inwardLast doneEnd)
    (east : DevelopedBoundaryPath (V := V)
      curvature eastLengths doneEnd last) :
    DevelopedBoundaryTail (V := V)
      curvature lowerSharedLength (oldInwardLength :: doneLengths)
      eastLengths lowerFirst where
  point := lowerSecond
  doneEnd := doneEnd
  last := last
  inward := lowerShared
  done := .cons (.regular inward) done
  east := east

noncomputable def DevelopedBoundaryReplacement.toTail
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second doneEnd last : ModelPolarAmbient V}
    {doneLengths eastLengths : List ℝ}
    {shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second}
    (replacement : DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) shared)
    (done : DevelopedBoundaryPath (V := V)
      curvature doneLengths second doneEnd)
    (east : DevelopedBoundaryPath (V := V)
      curvature eastLengths doneEnd last) :
    DevelopedBoundaryTail (V := V)
      curvature firstLength (secondLength :: doneLengths)
      eastLengths first where
  point := replacement.point
  doneEnd := doneEnd
  last := last
  inward := replacement.firstEdge
  done := .cons (.regular replacement.secondEdge) done
  east := east

noncomputable def DevelopedBoundaryBlockZipper.close
    {curvature lowerSharedLength oldInwardLength : ℝ}
    {westLengths leftLengths doneLengths eastLengths : List ℝ}
    {start westEnd lowerFirst lowerSecond inwardLast doneEnd last :
      ModelPolarAmbient V}
    (zipper : DevelopedBoundaryBlockZipper (V := V)
      curvature lowerSharedLength oldInwardLength
      westLengths leftLengths doneLengths eastLengths
      start westEnd lowerFirst lowerSecond inwardLast doneEnd last) :
    DevelopedBoundaryPath (V := V) curvature
      (westLengths ++ (leftLengths ++ lowerSharedLength ::
        oldInwardLength :: (doneLengths ++ eastLengths)))
      start last :=
  zipper.west.append
    (zipper.left.append
      (.cons zipper.lowerFocus
        (.cons zipper.inward (zipper.done.append zipper.east))))

inductive DevelopedBoundaryChain
    (curvature : ℝ) :
    List ℝ → ModelPolarAmbient V → ModelPolarAmbient V → Type _
  | nil (point : ModelPolarAmbient V) :
      DevelopedBoundaryChain curvature [] point point
  | cons {length : ℝ} {first middle last : ModelPolarAmbient V}
      {lengths : List ℝ}
      (edge : DevelopedBoundaryEdge (V := V)
        curvature length first middle)
      (tail : DevelopedBoundaryChain curvature lengths middle last) :
      DevelopedBoundaryChain curvature (length :: lengths) first last

noncomputable def DevelopedBoundaryChain.transport
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature : ℝ} {lengths : List ℝ}
    {first last : ModelPolarAmbient V}
    (isometry : ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W)
    (chain : DevelopedBoundaryChain (V := V)
      curvature lengths first last) :
    DevelopedBoundaryChain (V := W)
      curvature lengths (isometry first) (isometry last) := by
  induction chain with
  | nil point =>
      exact .nil (isometry point)
  | cons edge tail inductionHypothesis =>
      exact .cons (edge.transport isometry) inductionHypothesis

noncomputable def DevelopedBoundaryChain.append
    {curvature : ℝ}
    {first middle last : ModelPolarAmbient V}
    {firstLengths secondLengths : List ℝ}
    (front : DevelopedBoundaryChain (V := V)
      curvature firstLengths first middle)
    (back : DevelopedBoundaryChain (V := V)
      curvature secondLengths middle last) :
    DevelopedBoundaryChain (V := V)
      curvature (firstLengths ++ secondLengths) first last := by
  induction front with
  | nil =>
      simpa using back
  | cons edge tail inductionHypothesis =>
      exact .cons edge (inductionHypothesis back)

noncomputable def DevelopedBoundarySplit.toChain
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    {shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second}
    (split : DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) shared) :
    DevelopedBoundaryChain (V := V)
      curvature [firstLength, secondLength] first second :=
  .cons split.firstEdge (.cons split.secondEdge (.nil second))

noncomputable def DevelopedBoundaryReplacement.toChain
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    {shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second}
    (replacement : DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) shared) :
    DevelopedBoundaryChain (V := V)
      curvature [firstLength, secondLength] first second :=
  .cons replacement.firstEdge
    (.cons replacement.secondEdge (.nil second))

noncomputable def DevelopedBoundarySplit.replaceHead
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second last : ModelPolarAmbient V}
    {lengths : List ℝ}
    {shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second}
    (split : DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) shared)
    (tail : DevelopedBoundaryChain (V := V)
      curvature lengths second last) :
    DevelopedBoundaryChain (V := V)
      curvature (firstLength :: secondLength :: lengths) first last :=
  .cons split.firstEdge (.cons split.secondEdge tail)

noncomputable def DevelopedBoundaryReplacement.replaceHead
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second last : ModelPolarAmbient V}
    {lengths : List ℝ}
    {shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second}
    (replacement : DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) shared)
    (tail : DevelopedBoundaryChain (V := V)
      curvature lengths second last) :
    DevelopedBoundaryChain (V := V)
      curvature (firstLength :: secondLength :: lengths) first last :=
  .cons replacement.firstEdge (.cons replacement.secondEdge tail)

structure DevelopedBoundaryZipper
    (curvature : ℝ)
    (frontLengths : List ℝ) (focusLength : ℝ) (backLengths : List ℝ)
    (start first second last : ModelPolarAmbient V) where
  front : DevelopedBoundaryChain (V := V)
    curvature frontLengths start first
  focus : DevelopedBoundaryEdge (V := V)
    curvature focusLength first second
  back : DevelopedBoundaryChain (V := V)
    curvature backLengths second last

noncomputable def DevelopedBoundaryZipper.close
    {curvature focusLength : ℝ}
    {frontLengths backLengths : List ℝ}
    {start first second last : ModelPolarAmbient V}
    (zipper : DevelopedBoundaryZipper (V := V)
      curvature frontLengths focusLength backLengths
      start first second last) :
    DevelopedBoundaryChain (V := V)
      curvature (frontLengths ++ focusLength :: backLengths) start last :=
  zipper.front.append (.cons zipper.focus zipper.back)

noncomputable def DevelopedBoundaryZipper.replaceFocus
    {curvature focusLength firstLength secondLength : ℝ}
    {frontLengths backLengths : List ℝ}
    {start first second last : ModelPolarAmbient V}
    {focus : DevelopedBoundaryEdge (V := V)
      curvature focusLength first second}
    (zipper : DevelopedBoundaryZipper (V := V)
      curvature frontLengths focusLength backLengths
      start first second last)
    (hfocus : zipper.focus = focus)
    (split : DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) focus) :
    DevelopedBoundaryChain (V := V)
      curvature
        (frontLengths ++ firstLength :: secondLength :: backLengths)
        start last := by
  subst focus
  exact zipper.front.append (split.replaceHead zipper.back)

noncomputable def DevelopedBoundaryZipper.replaceFocusWith
    {curvature focusLength firstLength secondLength : ℝ}
    {frontLengths backLengths : List ℝ}
    {start first second last : ModelPolarAmbient V}
    {focus : DevelopedBoundaryEdge (V := V)
      curvature focusLength first second}
    (zipper : DevelopedBoundaryZipper (V := V)
      curvature frontLengths focusLength backLengths
      start first second last)
    (hfocus : zipper.focus = focus)
    (replacement : DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) focus) :
    DevelopedBoundaryChain (V := V)
      curvature
        (frontLengths ++ firstLength :: secondLength :: backLengths)
        start last := by
  subst focus
  exact zipper.front.append (replacement.replaceHead zipper.back)

noncomputable def OrientedModelEdge.ofTriangleSide
    {first second third : V}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hside : normalResidual first second third ≠ 0) :
    OrientedModelEdge first second where
  first_unit := hfirst
  second_unit := hsecond
  noncollinear := hncollinear
  normal := sideNormal first second third
  normal_unit := sideNormal_norm hside
  normal_first := inner_first_sideNormal_eq_zero hfirst
  normal_edge :=
    inner_edgeDirection_sideNormal_eq_zero hfirst hncollinear

noncomputable def OrientedModelEdge.ofTriangleOppositeSide
    {first second third : V}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hncollinear : ¬ ∃ scalar : ℝ, second = scalar • first)
    (hside : normalResidual first second third ≠ 0) :
    OrientedModelEdge first second where
  first_unit := hfirst
  second_unit := hsecond
  noncollinear := hncollinear
  normal := -sideNormal first second third
  normal_unit := by rw [norm_neg, sideNormal_norm hside]
  normal_first := by
    rw [inner_neg_right, inner_first_sideNormal_eq_zero hfirst, neg_zero]
  normal_edge := by
    rw [inner_neg_right,
      inner_edgeDirection_sideNormal_eq_zero hfirst hncollinear, neg_zero]

theorem OrientedModelEdge.normalResidual_normal
    {first second : V} (edge : OrientedModelEdge first second) :
    normalResidual first second edge.normal = edge.normal := by
  simp only [normalResidual, edge.normal_first, edge.normal_edge,
    zero_smul, sub_zero]

theorem OrientedModelEdge.normalResidual_neg_normal
    {first second : V} (edge : OrientedModelEdge first second) :
    normalResidual first second (-edge.normal) = -edge.normal := by
  simp only [normalResidual, inner_neg_right, edge.normal_first,
    edge.normal_edge, neg_zero, zero_smul, sub_zero]

theorem OrientedModelEdge.sideNormal_normal
    {first second : V} (edge : OrientedModelEdge first second) :
    sideNormal first second edge.normal = edge.normal := by
  unfold sideNormal
  rw [edge.normalResidual_normal,
    NormedSpace.normalize_eq_self_of_norm_eq_one edge.normal_unit]

theorem OrientedModelEdge.sideNormal_neg_normal
    {first second : V} (edge : OrientedModelEdge first second) :
    sideNormal first second (-edge.normal) = -edge.normal := by
  unfold sideNormal
  rw [edge.normalResidual_neg_normal, NormedSpace.normalize_neg,
    NormedSpace.normalize_eq_self_of_norm_eq_one edge.normal_unit]

theorem inner_eq_of_modelSphereDistance_eq
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {first second : ModelPolarAmbient V}
    {first' second' : ModelPolarAmbient W}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hdistance : modelSphereDistance curvature first second =
      modelSphereDistance curvature first' second') :
    inner ℝ first second = inner ℝ first' second' := by
  rw [modelSphereDistance_eq_angle curvature hfirst hsecond,
    modelSphereDistance_eq_angle curvature hfirst' hsecond'] at hdistance
  have hsqrt : Real.sqrt curvature ≠ 0 := (Real.sqrt_pos.2 hcurvature).ne'
  have hangle : InnerProductGeometry.angle first second =
      InnerProductGeometry.angle first' second' := by
    calc
      InnerProductGeometry.angle first second =
          (InnerProductGeometry.angle first second / Real.sqrt curvature) *
            Real.sqrt curvature := (div_mul_cancel₀ _ hsqrt).symm
      _ = (InnerProductGeometry.angle first' second' / Real.sqrt curvature) *
            Real.sqrt curvature := by rw [hdistance]
      _ = InnerProductGeometry.angle first' second' :=
        div_mul_cancel₀ _ hsqrt
  rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hfirst hsecond,
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hfirst' hsecond',
    hangle]

theorem exists_orientedDevelopedBoundaryEdgeIsometry
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hsourceCard :
      Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (htargetCard :
      Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature length : ℝ} (hcurvature : 0 < curvature)
    {sourceFirst sourceSecond : ModelPolarAmbient V}
    {targetFirst targetSecond : ModelPolarAmbient W}
    (source : DevelopedBoundaryEdge (V := V)
      curvature length sourceFirst sourceSecond)
    (target : DevelopedBoundaryEdge (V := W)
      curvature length targetFirst targetSecond) :
    ∃ isometry :
        ModelPolarAmbient V ≃ₗᵢ[ℝ] ModelPolarAmbient W,
      isometry sourceFirst = targetFirst ∧
      isometry sourceSecond = targetSecond ∧
      isometry source.normal = target.normal := by
  let sourceFrame : Fin 3 → ModelPolarAmbient V :=
    ![sourceFirst, edgeDirection sourceFirst sourceSecond, source.normal]
  let targetFrame : Fin 3 → ModelPolarAmbient W :=
    ![targetFirst, edgeDirection targetFirst targetSecond, target.normal]
  have hsourceFrame : Orthonormal ℝ sourceFrame := by
    simpa only [sourceFrame] using source.toOrientedModelEdge.orthonormal_frame
  have htargetFrame : Orthonormal ℝ targetFrame := by
    simpa only [targetFrame] using target.toOrientedModelEdge.orthonormal_frame
  let isometry := crossFrameIsometry hsize hsourceCard htargetCard
    sourceFrame targetFrame hsourceFrame htargetFrame
  have hmapFirst : isometry sourceFirst = targetFirst := by
    have hmap := crossFrameIsometry_apply hsize hsourceCard htargetCard
      sourceFrame targetFrame hsourceFrame htargetFrame (0 : Fin 3)
    exact hmap
  have hmapDirection :
      isometry (edgeDirection sourceFirst sourceSecond) =
        edgeDirection targetFirst targetSecond := by
    have hmap := crossFrameIsometry_apply hsize hsourceCard htargetCard
      sourceFrame targetFrame hsourceFrame htargetFrame (1 : Fin 3)
    exact hmap
  have hmapNormal : isometry source.normal = target.normal := by
    have hmap := crossFrameIsometry_apply hsize hsourceCard htargetCard
      sourceFrame targetFrame hsourceFrame htargetFrame (2 : Fin 3)
    exact hmap
  have hinner :
      inner ℝ sourceFirst sourceSecond =
        inner ℝ targetFirst targetSecond :=
    inner_eq_of_modelSphereDistance_eq hcurvature
      source.first_unit source.second_unit
      target.first_unit target.second_unit
      (source.length_exact.trans target.length_exact.symm)
  have hnormResidual :
      ‖residual sourceFirst sourceSecond‖ =
        ‖residual targetFirst targetSecond‖ :=
    norm_residual_eq source.first_unit source.second_unit
      target.first_unit target.second_unit hinner
  have hsourceExpansion :
      sourceSecond =
        inner ℝ sourceFirst sourceSecond • sourceFirst +
          ‖residual sourceFirst sourceSecond‖ •
            edgeDirection sourceFirst sourceSecond := by
    change sourceSecond =
      inner ℝ sourceFirst sourceSecond • sourceFirst +
        ‖residual sourceFirst sourceSecond‖ •
          NormedSpace.normalize (residual sourceFirst sourceSecond)
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have htargetExpansion :
      inner ℝ targetFirst targetSecond • targetFirst +
          ‖residual targetFirst targetSecond‖ •
            edgeDirection targetFirst targetSecond =
        targetSecond := by
    change
      inner ℝ targetFirst targetSecond • targetFirst +
          ‖residual targetFirst targetSecond‖ •
            NormedSpace.normalize (residual targetFirst targetSecond) =
        targetSecond
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hmapSecond : isometry sourceSecond = targetSecond := by
    rw [hsourceExpansion, map_add, map_smul, map_smul,
      hmapFirst, hmapDirection, hinner, hnormResidual, htargetExpansion]
  exact ⟨isometry, hmapFirst, hmapSecond, hmapNormal⟩

structure OrientedModelSphericalAttachment
    {Vlocal Vplaced : Type*}
    [NormedAddCommGroup Vlocal] [InnerProductSpace ℝ Vlocal]
    [NormedAddCommGroup Vplaced] [InnerProductSpace ℝ Vplaced]
    (curvature : ℝ)
    (placedFirst placedSecond placedThird
      : ModelPolarAmbient Vplaced)
    (localFirst localSecond localThird : ModelPolarAmbient Vlocal) where
  point : ModelPolarAmbient Vplaced
  point_unit : ‖point‖ = 1
  first_distance : modelSphereDistance curvature placedFirst point =
    modelSphereDistance curvature localFirst localThird
  second_distance : modelSphereDistance curvature placedSecond point =
    modelSphereDistance curvature localSecond localThird
  opposite_side : sideNormal placedFirst placedSecond point =
    -sideNormal placedFirst placedSecond placedThird

structure ExactModelSphericalTriangle
    (curvature firstSecond firstThird secondThird : ℝ) where
  first : ModelPolarAmbient V
  second : ModelPolarAmbient V
  third : ModelPolarAmbient V
  first_unit : ‖first‖ = 1
  second_unit : ‖second‖ = 1
  third_unit : ‖third‖ = 1
  firstSecond_exact :
    modelSphereDistance curvature first second = firstSecond
  firstThird_exact :
    modelSphereDistance curvature first third = firstThird
  secondThird_exact :
    modelSphereDistance curvature second third = secondThird

theorem ExactModelSphericalTriangle.firstSecond_noncollinear
    {curvature firstSecond firstThird secondThird : ℝ}
    (triangle : ExactModelSphericalTriangle (V := V)
      curvature firstSecond firstThird secondThird)
    (hpositive : 0 < firstSecond)
    (hdiameter : firstSecond < Real.pi / Real.sqrt curvature) :
    ¬ ∃ scalar : ℝ, triangle.second = scalar • triangle.first := by
  apply noncollinear_of_modelSphereDistance_pos_lt
    triangle.first_unit triangle.second_unit
  · rw [triangle.firstSecond_exact]
    exact hpositive
  · rw [triangle.firstSecond_exact]
    exact hdiameter

noncomputable def ExactModelSphericalTriangle.reverse
    {curvature firstSecond firstThird secondThird : ℝ}
    (triangle : ExactModelSphericalTriangle (V := V) curvature
      firstSecond firstThird secondThird) :
    ExactModelSphericalTriangle (V := V) curvature
      firstSecond secondThird firstThird where
  first := triangle.second
  second := triangle.first
  third := triangle.third
  first_unit := triangle.second_unit
  second_unit := triangle.first_unit
  third_unit := triangle.third_unit
  firstSecond_exact := by
    simpa only [modelSphereDistance, real_inner_comm] using
      triangle.firstSecond_exact
  firstThird_exact := triangle.secondThird_exact
  secondThird_exact := triangle.firstThird_exact

noncomputable def ExactModelSphericalTriangle.rotate
    {curvature firstSecond firstThird secondThird : ℝ}
    (triangle : ExactModelSphericalTriangle (V := V) curvature
      firstSecond firstThird secondThird) :
    ExactModelSphericalTriangle (V := V) curvature
      secondThird firstSecond firstThird where
  first := triangle.second
  second := triangle.third
  third := triangle.first
  first_unit := triangle.second_unit
  second_unit := triangle.third_unit
  third_unit := triangle.first_unit
  firstSecond_exact := triangle.secondThird_exact
  firstThird_exact := by
    simpa only [modelSphereDistance, real_inner_comm] using
      triangle.firstSecond_exact
  secondThird_exact := by
    simpa only [modelSphereDistance, real_inner_comm] using
      triangle.firstThird_exact

theorem exists_orientedModelSphericalAttachment
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {localFirst localSecond localThird : ModelPolarAmbient V}
    {placedFirst placedSecond placedThird : ModelPolarAmbient W}
    (hlocalFirst : ‖localFirst‖ = 1)
    (hlocalSecond : ‖localSecond‖ = 1)
    (hlocalThird : ‖localThird‖ = 1)
    (hplacedFirst : ‖placedFirst‖ = 1)
    (hplacedSecond : ‖placedSecond‖ = 1)
    (hshared : modelSphereDistance curvature localFirst localSecond =
      modelSphereDistance curvature placedFirst placedSecond)
    (hlocalEdge :
      ¬ ∃ scalar : ℝ, localSecond = scalar • localFirst)
    (hplacedEdge :
      ¬ ∃ scalar : ℝ, placedSecond = scalar • placedFirst)
    (hlocalSide : normalResidual localFirst localSecond localThird ≠ 0)
    (hplacedSide :
      normalResidual placedFirst placedSecond placedThird ≠ 0) :
    Nonempty (OrientedModelSphericalAttachment (Vlocal := V) (Vplaced := W)
      curvature
      placedFirst placedSecond placedThird
      localFirst localSecond localThird) := by
  have hinner := inner_eq_of_modelSphereDistance_eq hcurvature
    hlocalFirst hlocalSecond hplacedFirst hplacedSecond hshared
  let sourceFrame : Fin 3 → ModelPolarAmbient V :=
    ![localFirst, edgeDirection localFirst localSecond,
      sideNormal localFirst localSecond localThird]
  let targetFrame : Fin 3 → ModelPolarAmbient W :=
    ![placedFirst, edgeDirection placedFirst placedSecond,
      -sideNormal placedFirst placedSecond placedThird]
  have hsourceFrame : Orthonormal ℝ sourceFrame := by
    simpa only [sourceFrame] using
      orthonormal_edgeFrame hlocalFirst hlocalEdge hlocalSide
  have htargetFrame : Orthonormal ℝ targetFrame := by
    simpa only [targetFrame] using
      orthonormal_edgeFrame_neg_side hplacedFirst hplacedEdge hplacedSide
  let isometry := crossFrameIsometry hsize hlocalCard hplacedCard
    sourceFrame targetFrame hsourceFrame htargetFrame
  have hmapFirst : isometry localFirst = placedFirst := by
    simpa only [sourceFrame, targetFrame, Matrix.cons_val_zero] using
      crossFrameIsometry_apply hsize hlocalCard hplacedCard
        sourceFrame targetFrame hsourceFrame htargetFrame (0 : Fin 3)
  have hmapEdge :
      isometry (edgeDirection localFirst localSecond) =
        edgeDirection placedFirst placedSecond := by
    simpa only [sourceFrame, targetFrame, Matrix.cons_val_one,
      Matrix.cons_val_zero] using
        crossFrameIsometry_apply hsize hlocalCard hplacedCard
          sourceFrame targetFrame hsourceFrame htargetFrame (1 : Fin 3)
  have hmapSide :
      isometry (sideNormal localFirst localSecond localThird) =
        -sideNormal placedFirst placedSecond placedThird := by
    have hmap := crossFrameIsometry_apply hsize hlocalCard hplacedCard
      sourceFrame targetFrame hsourceFrame htargetFrame (2 : Fin 3)
    change isometry (sideNormal localFirst localSecond localThird) =
      -sideNormal placedFirst placedSecond placedThird at hmap
    exact hmap
  have hresidualNorm :
      ‖residual localFirst localSecond‖ =
        ‖residual placedFirst placedSecond‖ :=
    norm_residual_eq hlocalFirst hlocalSecond hplacedFirst hplacedSecond hinner
  have hlocalSecondExpansion :
      localSecond = inner ℝ localFirst localSecond • localFirst +
        ‖residual localFirst localSecond‖ •
          edgeDirection localFirst localSecond := by
    change localSecond = inner ℝ localFirst localSecond • localFirst +
      ‖residual localFirst localSecond‖ •
        NormedSpace.normalize (residual localFirst localSecond)
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hplacedSecondExpansion :
      inner ℝ placedFirst placedSecond • placedFirst +
          ‖residual placedFirst placedSecond‖ •
            edgeDirection placedFirst placedSecond = placedSecond := by
    change inner ℝ placedFirst placedSecond • placedFirst +
      ‖residual placedFirst placedSecond‖ •
        NormedSpace.normalize (residual placedFirst placedSecond) = placedSecond
    rw [NormedSpace.norm_smul_normalize]
    simp only [residual]
    abel
  have hmapSecond : isometry localSecond = placedSecond := by
    rw [hlocalSecondExpansion, map_add, map_smul, map_smul, hmapFirst,
      hmapEdge, hinner, hresidualNorm, hplacedSecondExpansion]
  let attached := isometry localThird
  have hfirstCoefficient :
      inner ℝ placedFirst attached = inner ℝ localFirst localThird := by
    dsimp only [attached]
    rw [← hmapFirst, LinearIsometryEquiv.inner_map_map]
  have hedgeCoefficient :
      inner ℝ (edgeDirection placedFirst placedSecond) attached =
        inner ℝ (edgeDirection localFirst localSecond) localThird := by
    dsimp only [attached]
    rw [← hmapEdge, LinearIsometryEquiv.inner_map_map]
  have hmapNormalResidual :
      isometry (normalResidual localFirst localSecond localThird) =
        normalResidual placedFirst placedSecond attached := by
    simp only [normalResidual, map_sub, map_smul]
    rw [hmapFirst, hmapEdge, ← hfirstCoefficient, ← hedgeCoefficient]
  have hnormalExpansion :
      normalResidual placedFirst placedSecond attached =
        ‖normalResidual localFirst localSecond localThird‖ •
          (-sideNormal placedFirst placedSecond placedThird) := by
    calc
      normalResidual placedFirst placedSecond attached =
          isometry (normalResidual localFirst localSecond localThird) :=
        hmapNormalResidual.symm
      _ = isometry
          (‖normalResidual localFirst localSecond localThird‖ •
            sideNormal localFirst localSecond localThird) := by
              change isometry
                (normalResidual localFirst localSecond localThird) =
                isometry
                  (‖normalResidual localFirst localSecond localThird‖ •
                    NormedSpace.normalize
                      (normalResidual localFirst localSecond localThird))
              rw [NormedSpace.norm_smul_normalize]
      _ = ‖normalResidual localFirst localSecond localThird‖ •
          isometry (sideNormal localFirst localSecond localThird) := by
            rw [map_smul]
      _ = ‖normalResidual localFirst localSecond localThird‖ •
          (-sideNormal placedFirst placedSecond placedThird) := by
            rw [hmapSide]
  have hnormalPositive :
      0 < ‖normalResidual localFirst localSecond localThird‖ :=
    norm_pos_iff.mpr hlocalSide
  have hopposite :
      sideNormal placedFirst placedSecond attached =
        -sideNormal placedFirst placedSecond placedThird := by
    unfold sideNormal
    rw [hnormalExpansion,
      NormedSpace.normalize_smul_of_pos hnormalPositive,
      NormedSpace.normalize_neg,
      NormedSpace.normalize_eq_self_of_norm_eq_one
        (sideNormal_norm hplacedSide)]
    rfl
  exact ⟨{
    point := attached
    point_unit := by
      dsimp only [attached]
      rw [LinearIsometryEquiv.norm_map, hlocalThird]
    first_distance := by
      calc
        modelSphereDistance curvature placedFirst attached =
            modelSphereDistance curvature
              (isometry localFirst) (isometry localThird) := by
                rw [hmapFirst]
        _ = modelSphereDistance curvature localFirst localThird := by
          unfold modelSphereDistance
          rw [LinearIsometryEquiv.inner_map_map]
    second_distance := by
      calc
        modelSphereDistance curvature placedSecond attached =
            modelSphereDistance curvature
              (isometry localSecond) (isometry localThird) := by
                rw [hmapSecond]
        _ = modelSphereDistance curvature localSecond localThird := by
          unfold modelSphereDistance
          rw [LinearIsometryEquiv.inner_map_map]
    opposite_side := hopposite }⟩

structure OrientedEdgeAttachment
    {Vlocal Vplaced : Type*}
    [NormedAddCommGroup Vlocal] [InnerProductSpace ℝ Vlocal]
    [NormedAddCommGroup Vplaced] [InnerProductSpace ℝ Vplaced]
    (curvature : ℝ)
    {placedFirst placedSecond : ModelPolarAmbient Vplaced}
    (edge : OrientedModelEdge placedFirst placedSecond)
    (localFirst localSecond localThird : ModelPolarAmbient Vlocal) where
  point : ModelPolarAmbient Vplaced
  point_unit : ‖point‖ = 1
  first_distance : modelSphereDistance curvature placedFirst point =
    modelSphereDistance curvature localFirst localThird
  second_distance : modelSphereDistance curvature placedSecond point =
    modelSphereDistance curvature localSecond localThird
  side_normal : sideNormal placedFirst placedSecond point = edge.normal

noncomputable def OrientedEdgeAttachment.toDevelopedBoundarySplitOfCertificates
    {Vlocal : Type*}
    [NormedAddCommGroup Vlocal] [InnerProductSpace ℝ Vlocal]
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    (shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second)
    (triangle : ExactModelSphericalTriangle (V := Vlocal)
      curvature sharedLength firstLength secondLength)
    (attachment : OrientedEdgeAttachment curvature
      shared.toOrientedModelEdge triangle.first triangle.second triangle.third)
    (hfirstNoncollinear :
      ¬ ∃ scalar : ℝ, attachment.point = scalar • first)
    (hsecondNoncollinear :
      ¬ ∃ scalar : ℝ, second = scalar • attachment.point)
    (hfirstSide :
      normalResidual first attachment.point second ≠ 0)
    (hsecondSide :
      normalResidual attachment.point second first ≠ 0) :
    DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) shared where
  point := attachment.point
  firstEdge := {
    toOrientedModelEdge :=
      OrientedModelEdge.ofTriangleOppositeSide
        shared.first_unit attachment.point_unit
        hfirstNoncollinear hfirstSide
    length_exact := attachment.first_distance.trans triangle.firstThird_exact
  }
  secondEdge := {
    toOrientedModelEdge :=
      OrientedModelEdge.ofTriangleOppositeSide
        attachment.point_unit shared.second_unit
        hsecondNoncollinear hsecondSide
    length_exact := by
      calc
        modelSphereDistance curvature attachment.point second =
            modelSphereDistance curvature second attachment.point := by
              simp only [modelSphereDistance, real_inner_comm]
        _ = modelSphereDistance curvature triangle.second triangle.third :=
          attachment.second_distance
        _ = secondLength := triangle.secondThird_exact
  }
  attached_side := attachment.side_normal
  first_outward := rfl
  second_outward := rfl

noncomputable def OrientedEdgeAttachment.toDevelopedBoundarySplit
    {Vlocal : Type*}
    [NormedAddCommGroup Vlocal] [InnerProductSpace ℝ Vlocal]
    {curvature sharedLength firstLength secondLength : ℝ}
    {first second : ModelPolarAmbient V}
    (shared : DevelopedBoundaryEdge (V := V)
      curvature sharedLength first second)
    (triangle : ExactModelSphericalTriangle (V := Vlocal)
      curvature sharedLength firstLength secondLength)
    (attachment : OrientedEdgeAttachment curvature
      shared.toOrientedModelEdge triangle.first triangle.second triangle.third) :
    DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) shared := by
  have hplacedNormal :
      normalResidual first second attachment.point ≠ 0 :=
    normalResidual_ne_zero_of_sideNormal_eq_unit
      attachment.side_normal shared.normal_unit
  have hplacedIndependent :
      LinearIndependent ℝ ![first, second, attachment.point] :=
    linearIndependent_triple_of_normalResidual_ne_zero
      shared.first_unit shared.noncollinear hplacedNormal
  have hfirstIndependent :
      LinearIndependent ℝ ![first, attachment.point, second] :=
    LinearIndependent.triple_swap_second_third hplacedIndependent
  have hsecondIndependent :
      LinearIndependent ℝ ![attachment.point, second, first] :=
    LinearIndependent.triple_reverse hplacedIndependent
  exact attachment.toDevelopedBoundarySplitOfCertificates shared triangle
    (noncollinear_first_second_of_linearIndependent_triple hfirstIndependent)
    (noncollinear_first_second_of_linearIndependent_triple hsecondIndependent)
    (normalResidual_ne_zero_of_linearIndependent_triple hfirstIndependent)
    (normalResidual_ne_zero_of_linearIndependent_triple hsecondIndependent)

theorem exists_orientedEdgeAttachment
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {localFirst localSecond localThird : ModelPolarAmbient V}
    {placedFirst placedSecond : ModelPolarAmbient W}
    (edge : OrientedModelEdge placedFirst placedSecond)
    (hlocalFirst : ‖localFirst‖ = 1)
    (hlocalSecond : ‖localSecond‖ = 1)
    (hlocalThird : ‖localThird‖ = 1)
    (hshared : modelSphereDistance curvature localFirst localSecond =
      modelSphereDistance curvature placedFirst placedSecond)
    (hlocalEdge :
      ¬ ∃ scalar : ℝ, localSecond = scalar • localFirst)
    (hlocalSide : normalResidual localFirst localSecond localThird ≠ 0) :
    Nonempty (OrientedEdgeAttachment curvature edge
      localFirst localSecond localThird) := by
  have hnormalNe : edge.normal ≠ 0 := by
    intro hzero
    have hnorm := edge.normal_unit
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hnegativeSide :
      normalResidual placedFirst placedSecond (-edge.normal) ≠ 0 := by
    rw [edge.normalResidual_neg_normal]
    exact neg_ne_zero.mpr hnormalNe
  obtain ⟨attachment⟩ := exists_orientedModelSphericalAttachment
    hsize hlocalCard hplacedCard hcurvature
    hlocalFirst hlocalSecond hlocalThird
    edge.first_unit edge.second_unit hshared
    hlocalEdge edge.noncollinear hlocalSide hnegativeSide
  exact ⟨{
    point := attachment.point
    point_unit := attachment.point_unit
    first_distance := attachment.first_distance
    second_distance := attachment.second_distance
    side_normal := by
      rw [attachment.opposite_side, edge.sideNormal_neg_normal, neg_neg] }⟩

theorem exists_developedBoundarySplit
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature sharedLength firstLength secondLength : ℝ}
    (hcurvature : 0 < curvature)
    {placedFirst placedSecond : ModelPolarAmbient W}
    (shared : DevelopedBoundaryEdge (V := W)
      curvature sharedLength placedFirst placedSecond)
    (triangle : ExactModelSphericalTriangle (V := V)
      curvature sharedLength firstLength secondLength)
    (hlocalEdge :
      ¬ ∃ scalar : ℝ, triangle.second = scalar • triangle.first)
    (hlocalSide :
      normalResidual triangle.first triangle.second triangle.third ≠ 0) :
    Nonempty (DevelopedBoundarySplit
      (firstLength := firstLength) (secondLength := secondLength) shared) := by
  have hshared :
      modelSphereDistance curvature triangle.first triangle.second =
        modelSphereDistance curvature placedFirst placedSecond :=
    triangle.firstSecond_exact.trans shared.length_exact.symm
  obtain ⟨attachment⟩ := exists_orientedEdgeAttachment
    hsize hlocalCard hplacedCard hcurvature shared.toOrientedModelEdge
    triangle.first_unit triangle.second_unit triangle.third_unit
    hshared hlocalEdge hlocalSide
  exact ⟨attachment.toDevelopedBoundarySplit shared triangle⟩

theorem exists_developedBoundaryBlockTail
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hcard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    {curvature lowerSharedLength newInwardLength diagonalLength
      oldInwardLength doneStepLength : ℝ}
    (hcurvature : 0 < curvature)
    {lowerFirst lowerSecond inwardLast doneEnd last :
      ModelPolarAmbient V}
    {doneLengths eastLengths : List ℝ}
    {lowerShared : DevelopedBoundaryEdge (V := V)
      curvature lowerSharedLength lowerFirst lowerSecond}
    (lower : DevelopedBoundaryReplacement
      (firstLength := newInwardLength) (secondLength := diagonalLength)
      lowerShared)
    (upper : DevelopedBoundaryReplacement
      (firstLength := doneStepLength) (secondLength := oldInwardLength)
      lower.secondEdge)
    (inward : DevelopedBoundaryEdge (V := V)
      curvature oldInwardLength lowerSecond inwardLast)
    (done : DevelopedBoundaryPath (V := V)
      curvature doneLengths inwardLast doneEnd)
    (east : DevelopedBoundaryPath (V := V)
      curvature eastLengths doneEnd last) :
    Nonempty (DevelopedBoundaryTail (V := V)
      curvature newInwardLength (doneStepLength :: doneLengths)
      eastLengths lowerFirst) := by
  let target := upper.secondEdge.reverseAuto
  obtain ⟨isometry, _hmapLowerSecond, hmapInwardLast, _hmapNormal⟩ :=
    exists_orientedDevelopedBoundaryEdgeIsometry
      hsize hcard hcard hcurvature inward target
  let transportedDone := done.transport isometry
  have transportedDone' : DevelopedBoundaryPath (V := V)
      curvature doneLengths upper.point (isometry doneEnd) := by
    rw [← hmapInwardLast]
    exact transportedDone
  let transportedEast := east.transport isometry
  let newDone : DevelopedBoundaryPath (V := V)
      curvature (doneStepLength :: doneLengths)
      lower.point (isometry doneEnd) :=
    .cons (.regular upper.firstEdge) transportedDone'
  exact ⟨{
    point := lower.point
    doneEnd := isometry doneEnd
    last := isometry last
    inward := lower.firstEdge
    done := newDone
    east := transportedEast }⟩

theorem exists_developedBoundaryLowerSpikeTail
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hcard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    {curvature lowerSharedLength newInwardLength diagonalLength : ℝ}
    (hcurvature : 0 < curvature)
    {lowerFirst lowerSecond inwardLast doneEnd last :
      ModelPolarAmbient V}
    {doneLengths eastLengths : List ℝ}
    {lowerShared : DevelopedBoundaryEdge (V := V)
      curvature lowerSharedLength lowerFirst lowerSecond}
    (lower : DevelopedBoundaryReplacement
      (firstLength := newInwardLength) (secondLength := diagonalLength)
      lowerShared)
    (inward : DevelopedBoundaryEdge (V := V)
      curvature diagonalLength lowerSecond inwardLast)
    (done : DevelopedBoundaryPath (V := V)
      curvature doneLengths inwardLast doneEnd)
    (east : DevelopedBoundaryPath (V := V)
      curvature eastLengths doneEnd last) :
    Nonempty (DevelopedBoundaryTail (V := V)
      curvature newInwardLength doneLengths eastLengths lowerFirst) := by
  let target := lower.secondEdge.reverseAuto
  obtain ⟨isometry, _hmapLowerSecond, hmapInwardLast, _hmapNormal⟩ :=
    exists_orientedDevelopedBoundaryEdgeIsometry
      hsize hcard hcard hcurvature inward target
  let transportedDone := done.transport isometry
  have transportedDone' : DevelopedBoundaryPath (V := V)
      curvature doneLengths lower.point (isometry doneEnd) := by
    rw [← hmapInwardLast]
    exact transportedDone
  exact ⟨{
    point := lower.point
    doneEnd := isometry doneEnd
    last := isometry last
    inward := lower.firstEdge
    done := transportedDone'
    east := east.transport isometry }⟩

structure FlatOrientedEdgeAttachment
    {Vlocal Vplaced : Type*}
    [NormedAddCommGroup Vlocal] [InnerProductSpace ℝ Vlocal]
    [NormedAddCommGroup Vplaced] [InnerProductSpace ℝ Vplaced]
    (curvature : ℝ)
    {placedFirst placedSecond : ModelPolarAmbient Vplaced}
    (edge : OrientedModelEdge placedFirst placedSecond)
    (localFirst localSecond localThird : ModelPolarAmbient Vlocal) where
  point : ModelPolarAmbient Vplaced
  point_unit : ‖point‖ = 1
  first_distance : modelSphereDistance curvature placedFirst point =
    modelSphereDistance curvature localFirst localThird
  second_distance : modelSphereDistance curvature placedSecond point =
    modelSphereDistance curvature localSecond localThird
  normal_point : inner ℝ point edge.normal = 0

theorem exists_modelSphericalAttachment
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 2 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {localFirst localSecond localThird : ModelPolarAmbient V}
    {placedFirst placedSecond : ModelPolarAmbient W}
    (hlocalFirst : ‖localFirst‖ = 1)
    (hlocalSecond : ‖localSecond‖ = 1)
    (hlocalThird : ‖localThird‖ = 1)
    (hplacedFirst : ‖placedFirst‖ = 1)
    (hplacedSecond : ‖placedSecond‖ = 1)
    (hshared : modelSphereDistance curvature localFirst localSecond =
      modelSphereDistance curvature placedFirst placedSecond)
    (hlocalNoncollinear :
      ¬ ∃ scalar : ℝ, localSecond = scalar • localFirst)
    (hplacedNoncollinear :
      ¬ ∃ scalar : ℝ, placedSecond = scalar • placedFirst) :
    ∃ attached : ModelPolarAmbient W,
      ‖attached‖ = 1 ∧
      modelSphereDistance curvature placedFirst attached =
        modelSphereDistance curvature localFirst localThird ∧
      modelSphereDistance curvature placedSecond attached =
        modelSphereDistance curvature localSecond localThird := by
  have hinner := inner_eq_of_modelSphereDistance_eq hcurvature
    hlocalFirst hlocalSecond hplacedFirst hplacedSecond hshared
  obtain ⟨isometry, hmapFirst, hmapSecond⟩ :=
    exists_crossLinearIsometryEquiv_pair hsize hlocalCard hplacedCard
      hlocalFirst hlocalSecond hplacedFirst hplacedSecond hinner
      hlocalNoncollinear hplacedNoncollinear
  let attached := isometry localThird
  refine ⟨attached, ?_, ?_, ?_⟩
  · dsimp only [attached]
    rw [LinearIsometryEquiv.norm_map, hlocalThird]
  · calc
      modelSphereDistance curvature placedFirst attached =
          modelSphereDistance curvature
            (isometry localFirst) (isometry localThird) := by
              rw [hmapFirst]
      _ = modelSphereDistance curvature localFirst localThird := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]
  · calc
      modelSphereDistance curvature placedSecond attached =
          modelSphereDistance curvature
            (isometry localSecond) (isometry localThird) := by
              rw [hmapSecond]
      _ = modelSphereDistance curvature localSecond localThird := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]

theorem exists_flatOrientedEdgeAttachment
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 2 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {localFirst localSecond localThird : ModelPolarAmbient V}
    {placedFirst placedSecond : ModelPolarAmbient W}
    (edge : OrientedModelEdge placedFirst placedSecond)
    (hlocalFirst : ‖localFirst‖ = 1)
    (hlocalSecond : ‖localSecond‖ = 1)
    (hlocalThird : ‖localThird‖ = 1)
    (hshared : modelSphereDistance curvature localFirst localSecond =
      modelSphereDistance curvature placedFirst placedSecond)
    (hlocalNoncollinear :
      ¬ ∃ scalar : ℝ, localSecond = scalar • localFirst)
    (hlocalFlat :
      normalResidual localFirst localSecond localThird = 0) :
    Nonempty (FlatOrientedEdgeAttachment curvature edge
      localFirst localSecond localThird) := by
  have hinner := inner_eq_of_modelSphereDistance_eq hcurvature
    hlocalFirst hlocalSecond edge.first_unit edge.second_unit hshared
  obtain ⟨isometry, hmapFirst, hmapSecond⟩ :=
    exists_crossLinearIsometryEquiv_pair hsize hlocalCard hplacedCard
      hlocalFirst hlocalSecond edge.first_unit edge.second_unit hinner
      hlocalNoncollinear edge.noncollinear
  have hmapDirection :
      isometry (edgeDirection localFirst localSecond) =
        edgeDirection placedFirst placedSecond := by
    calc
      isometry (edgeDirection localFirst localSecond) =
          edgeDirection (isometry localFirst) (isometry localSecond) :=
        (edgeDirection_map isometry localFirst localSecond).symm
      _ = edgeDirection placedFirst placedSecond := by
        rw [hmapFirst, hmapSecond]
  have hlocalExpansion :
      localThird =
        inner ℝ localFirst localThird • localFirst +
          inner ℝ (edgeDirection localFirst localSecond) localThird •
            edgeDirection localFirst localSecond := by
    apply sub_eq_zero.mp
    calc
      localThird -
          (inner ℝ localFirst localThird • localFirst +
            inner ℝ (edgeDirection localFirst localSecond) localThird •
              edgeDirection localFirst localSecond) =
          normalResidual localFirst localSecond localThird := by
            simp only [normalResidual]
            abel
      _ = 0 := hlocalFlat
  let attached := isometry localThird
  refine ⟨{
    point := attached
    point_unit := by
      dsimp only [attached]
      rw [LinearIsometryEquiv.norm_map, hlocalThird]
    first_distance := by
      calc
        modelSphereDistance curvature placedFirst attached =
            modelSphereDistance curvature
              (isometry localFirst) (isometry localThird) := by
                rw [hmapFirst]
        _ = modelSphereDistance curvature localFirst localThird := by
          unfold modelSphereDistance
          rw [LinearIsometryEquiv.inner_map_map]
    second_distance := by
      calc
        modelSphereDistance curvature placedSecond attached =
            modelSphereDistance curvature
              (isometry localSecond) (isometry localThird) := by
                rw [hmapSecond]
        _ = modelSphereDistance curvature localSecond localThird := by
          unfold modelSphereDistance
          rw [LinearIsometryEquiv.inner_map_map]
    normal_point := by
      dsimp only [attached]
      rw [hlocalExpansion, map_add, map_smul, map_smul,
        hmapFirst, hmapDirection, inner_add_left,
        real_inner_smul_left, real_inner_smul_left,
        edge.normal_first, edge.normal_edge]
      simp }⟩

theorem exists_flatDevelopedBoundaryReplacement
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 2 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature sharedLength firstLength secondLength : ℝ}
    (hcurvature : 0 < curvature)
    {placedFirst placedSecond : ModelPolarAmbient W}
    (shared : DevelopedBoundaryEdge (V := W)
      curvature sharedLength placedFirst placedSecond)
    (triangle : ExactModelSphericalTriangle (V := V)
      curvature sharedLength firstLength secondLength)
    (hlocalEdge :
      ¬ ∃ scalar : ℝ, triangle.second = scalar • triangle.first)
    (hlocalFlat :
      normalResidual triangle.first triangle.second triangle.third = 0)
    (hfirstPositive : 0 < firstLength)
    (hfirstDiameter : firstLength < Real.pi / Real.sqrt curvature)
    (hsecondPositive : 0 < secondLength)
    (hsecondDiameter : secondLength < Real.pi / Real.sqrt curvature) :
    Nonempty (DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) shared) := by
  have hshared :
      modelSphereDistance curvature triangle.first triangle.second =
        modelSphereDistance curvature placedFirst placedSecond :=
    triangle.firstSecond_exact.trans shared.length_exact.symm
  obtain ⟨attachment⟩ := exists_flatOrientedEdgeAttachment
    hsize hlocalCard hplacedCard hcurvature shared.toOrientedModelEdge
    triangle.first_unit triangle.second_unit triangle.third_unit
    hshared hlocalEdge hlocalFlat
  have hfirstNoncollinear :
      ¬ ∃ scalar : ℝ, attachment.point = scalar • placedFirst := by
    apply noncollinear_of_modelSphereDistance_pos_lt
      shared.first_unit attachment.point_unit
    · rw [attachment.first_distance, triangle.firstThird_exact]
      exact hfirstPositive
    · rw [attachment.first_distance, triangle.firstThird_exact]
      exact hfirstDiameter
  have hsecondDistance :
      modelSphereDistance curvature attachment.point placedSecond =
        secondLength := by
    calc
      modelSphereDistance curvature attachment.point placedSecond =
          modelSphereDistance curvature placedSecond attachment.point := by
            simp only [modelSphereDistance, real_inner_comm]
      _ = modelSphereDistance curvature triangle.second triangle.third :=
        attachment.second_distance
      _ = secondLength := triangle.secondThird_exact
  have hsecondNoncollinear :
      ¬ ∃ scalar : ℝ, placedSecond = scalar • attachment.point := by
    apply noncollinear_of_modelSphereDistance_pos_lt
      attachment.point_unit shared.second_unit
    · rw [hsecondDistance]
      exact hsecondPositive
    · rw [hsecondDistance]
      exact hsecondDiameter
  exact ⟨{
    point := attachment.point
    firstEdge := {
      toOrientedModelEdge := OrientedModelEdge.ofNormal
        shared.first_unit attachment.point_unit hfirstNoncollinear
        shared.normal_unit shared.normal_first attachment.normal_point
      length_exact :=
        attachment.first_distance.trans triangle.firstThird_exact }
    secondEdge := {
      toOrientedModelEdge := OrientedModelEdge.ofNormal
        attachment.point_unit shared.second_unit hsecondNoncollinear
        shared.normal_unit attachment.normal_point shared.normal_second
      length_exact := hsecondDistance } }⟩

theorem exists_developedBoundaryReplacement
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    [FiniteDimensional ℝ (ModelPolarAmbient W)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hlocalCard : Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    (hplacedCard : Module.finrank ℝ (ModelPolarAmbient W) = ambientSize)
    {curvature sharedLength firstLength secondLength : ℝ}
    (hcurvature : 0 < curvature)
    {placedFirst placedSecond : ModelPolarAmbient W}
    (shared : DevelopedBoundaryEdge (V := W)
      curvature sharedLength placedFirst placedSecond)
    (triangle : ExactModelSphericalTriangle (V := V)
      curvature sharedLength firstLength secondLength)
    (hlocalEdge :
      ¬ ∃ scalar : ℝ, triangle.second = scalar • triangle.first)
    (hfirstPositive : 0 < firstLength)
    (hfirstDiameter : firstLength < Real.pi / Real.sqrt curvature)
    (hsecondPositive : 0 < secondLength)
    (hsecondDiameter : secondLength < Real.pi / Real.sqrt curvature) :
    Nonempty (DevelopedBoundaryReplacement
      (firstLength := firstLength) (secondLength := secondLength) shared) := by
  by_cases hlocalFlat :
      normalResidual triangle.first triangle.second triangle.third = 0
  · exact exists_flatDevelopedBoundaryReplacement
      (by omega) hlocalCard hplacedCard hcurvature shared triangle
      hlocalEdge hlocalFlat hfirstPositive hfirstDiameter
      hsecondPositive hsecondDiameter
  · obtain ⟨split⟩ := exists_developedBoundarySplit
      hsize hlocalCard hplacedCard hcurvature shared triangle
      hlocalEdge hlocalFlat
    exact ⟨split.toReplacement⟩

theorem exists_developedBoundaryBlockTail_of_triangles
    {Vlower Vupper : Type*}
    [NormedAddCommGroup Vlower] [InnerProductSpace ℝ Vlower]
    [NormedAddCommGroup Vupper] [InnerProductSpace ℝ Vupper]
    [FiniteDimensional ℝ (ModelPolarAmbient Vlower)]
    [FiniteDimensional ℝ (ModelPolarAmbient Vupper)]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    {ambientSize : Nat} (hsize : 3 ≤ ambientSize)
    (hlowerCard :
      Module.finrank ℝ (ModelPolarAmbient Vlower) = ambientSize)
    (hupperCard :
      Module.finrank ℝ (ModelPolarAmbient Vupper) = ambientSize)
    (hplacedCard :
      Module.finrank ℝ (ModelPolarAmbient V) = ambientSize)
    {curvature lowerSharedLength newInwardLength diagonalLength
      oldInwardLength doneStepLength : ℝ}
    (hcurvature : 0 < curvature)
    {lowerFirst lowerSecond inwardLast doneEnd last :
      ModelPolarAmbient V}
    {doneLengths eastLengths : List ℝ}
    (lowerTriangle : ExactModelSphericalTriangle (V := Vlower)
      curvature lowerSharedLength newInwardLength diagonalLength)
    (hlowerEdge :
      ¬ ∃ scalar : ℝ,
        lowerTriangle.second = scalar • lowerTriangle.first)
    (hnewInwardPositive : 0 < newInwardLength)
    (hnewInwardDiameter :
      newInwardLength < Real.pi / Real.sqrt curvature)
    (hdiagonalPositive : 0 < diagonalLength)
    (hdiagonalDiameter :
      diagonalLength < Real.pi / Real.sqrt curvature)
    (upperTriangle : ExactModelSphericalTriangle (V := Vupper)
      curvature diagonalLength doneStepLength oldInwardLength)
    (hupperEdge :
      ¬ ∃ scalar : ℝ,
        upperTriangle.second = scalar • upperTriangle.first)
    (hdoneStepPositive : 0 < doneStepLength)
    (hdoneStepDiameter :
      doneStepLength < Real.pi / Real.sqrt curvature)
    (holdInwardPositive : 0 < oldInwardLength)
    (holdInwardDiameter :
      oldInwardLength < Real.pi / Real.sqrt curvature)
    (lowerShared : DevelopedBoundaryEdge (V := V)
      curvature lowerSharedLength lowerFirst lowerSecond)
    (inward : DevelopedBoundaryEdge (V := V)
      curvature oldInwardLength lowerSecond inwardLast)
    (done : DevelopedBoundaryPath (V := V)
      curvature doneLengths inwardLast doneEnd)
    (east : DevelopedBoundaryPath (V := V)
      curvature eastLengths doneEnd last) :
    Nonempty (DevelopedBoundaryTail (V := V)
      curvature newInwardLength (doneStepLength :: doneLengths)
      eastLengths lowerFirst) := by
  obtain ⟨lower⟩ := exists_developedBoundaryReplacement
    hsize hlowerCard hplacedCard hcurvature lowerShared lowerTriangle
    hlowerEdge hnewInwardPositive hnewInwardDiameter
    hdiagonalPositive hdiagonalDiameter
  obtain ⟨upper⟩ := exists_developedBoundaryReplacement
    hsize hupperCard hplacedCard hcurvature lower.secondEdge upperTriangle
    hupperEdge hdoneStepPositive hdoneStepDiameter
    holdInwardPositive holdInwardDiameter
  exact exists_developedBoundaryBlockTail
    hsize hplacedCard hcurvature lower upper inward done east

end Submission.SphereTheorem.ModelAttachment
