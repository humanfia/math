import Submission.SphereTheorem.Topology
import Submission.SphereTheorem.ModelAttachment
import Submission.SphereTheorem.Globalization

open LeanEval.Geometry.SphereTheorem
open scoped Manifold ContDiff Bundle Topology
open Bundle ContDiff Set VectorField CovariantDerivative Metric

namespace Submission.SphereTheorem

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M]
  [I.Boundaryless]
  [Bundle.RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M]

/-
noncomputable def pairIndexSet (n : Nat) : Set (Fin n) := {index | index.val < 2}

noncomputable def pairFamily
    {V : Type*} [Zero V] (n : Nat) (first second : V) (index : Fin n) : V :=
  if index.val = 0 then first else if index.val = 1 then second else 0

theorem pairFamily_orthonormal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : Nat} (_hn : 2 ≤ n)
    {first second : V} (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0) :
    Orthonormal ℝ ((pairIndexSet n).restrict (pairFamily n first second)) := by
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℝ (pairFamily n first second i.1)
      (pairFamily n first second j.1) = _
  have hiBound : i.1.val < 2 := i.2
  have hjBound : j.1.val < 2 := j.2
  have hiCases : i.1.val = 0 ∨ i.1.val = 1 := by omega
  have hjCases : j.1.val = 0 ∨ j.1.val = 1 := by omega
  have hfirstSelf : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  have hsecondSelf : inner ℝ second second = 1 := by
    rw [real_inner_self_eq_norm_sq, hsecond]
    norm_num
  have hreverse : inner ℝ second first = 0 := by
    rw [real_inner_comm, hinner]
  rcases hiCases with hi | hi <;> rcases hjCases with hj | hj
  · have hij : i = j := by
      apply Subtype.ext
      apply Fin.ext
      omega
    subst j
    rw [if_pos rfl]
    simp only [pairFamily, hi, ↓reduceIte]
    exact hfirstSelf
  · have hij : i ≠ j := by
      intro hequal
      have := congrArg (fun value : Subtype (pairIndexSet n) => value.1.val) hequal
      omega
    rw [if_neg hij]
    simp only [pairFamily, hi, hj, ↓reduceIte]
    exact hinner
  · have hij : i ≠ j := by
      intro hequal
      have := congrArg (fun value : Subtype (pairIndexSet n) => value.1.val) hequal
      omega
    rw [if_neg hij]
    simp only [pairFamily, hi, hj, ↓reduceIte]
    exact hreverse
  · have hij : i = j := by
      apply Subtype.ext
      apply Fin.ext
      omega
    subst j
    rw [if_pos rfl]
    simp only [pairFamily, hi, ↓reduceIte]
    exact hsecondSelf

noncomputable def pairBasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] (hcard : Module.finrank ℝ V = n)
    (first second : V) (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0) : OrthonormalBasis (Fin n) ℝ V :=
  Classical.choose
    ((pairFamily_orthonormal hn hfirst hsecond hinner).exists_orthonormalBasis_extension_of_card_eq
      (ι := Fin n) (v := pairFamily n first second) (s := pairIndexSet n)
      (by simpa using hcard))

theorem pairBasis_apply
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] (hcard : Module.finrank ℝ V = n)
    (first second : V) (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0) (index : Fin n)
    (hindex : index ∈ pairIndexSet n) :
    pairBasis hn hcard first second hfirst hsecond hinner index =
      pairFamily n first second index := by
  unfold pairBasis
  exact Classical.choose_spec
    ((pairFamily_orthonormal hn hfirst hsecond hinner).exists_orthonormalBasis_extension_of_card_eq
      (ι := Fin n) (v := pairFamily n first second) (s := pairIndexSet n)
      (by simpa using hcard)) index hindex

theorem pairBasis_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] (hcard : Module.finrank ℝ V = n)
    (first second : V) (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0) :
    pairBasis hn hcard first second hfirst hsecond hinner
        ⟨0, by omega⟩ = first := by
  rw [pairBasis_apply]
  · simp [pairFamily]
  · simp [pairIndexSet]

theorem pairBasis_one
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] (hcard : Module.finrank ℝ V = n)
    (first second : V) (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0) :
    pairBasis hn hcard first second hfirst hsecond hinner
        ⟨1, by omega⟩ = second := by
  rw [pairBasis_apply]
  · simp [pairFamily]
  · simp [pairIndexSet]

noncomputable def pairOrthonormalIsometry
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hcardV : Module.finrank ℝ V = n) (hcardW : Module.finrank ℝ W = n)
    (first second : V) (first' second' : W)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner' : inner ℝ first' second' = 0) : V ≃ₗᵢ[ℝ] W :=
  (pairBasis hn hcardV first second hfirst hsecond hinner).equiv
    (pairBasis hn hcardW first' second' hfirst' hsecond' hinner')
    (Equiv.refl (Fin n))

theorem pairOrthonormalIsometry_apply_first
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hcardV : Module.finrank ℝ V = n) (hcardW : Module.finrank ℝ W = n)
    (first second : V) (first' second' : W)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner' : inner ℝ first' second' = 0) :
    pairOrthonormalIsometry hn hcardV hcardW first second first' second'
      hfirst hsecond hinner hfirst' hsecond' hinner' first = first' := by
  unfold pairOrthonormalIsometry
  let index : Fin n := ⟨0, by omega⟩
  calc
    _ = ((pairBasis hn hcardV first second hfirst hsecond hinner).equiv
          (pairBasis hn hcardW first' second' hfirst' hsecond' hinner')
          (Equiv.refl (Fin n)))
          (pairBasis hn hcardV first second hfirst hsecond hinner index) := by
            congr 1
            exact
              (pairBasis_zero hn hcardV first second hfirst hsecond hinner).symm
    _ = pairBasis hn hcardW first' second' hfirst' hsecond' hinner' index := by
      exact OrthonormalBasis.equiv_apply_basis _ _ _ _
    _ = first' :=
      pairBasis_zero hn hcardW first' second' hfirst' hsecond' hinner'

theorem pairOrthonormalIsometry_apply_second
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {n : Nat} (hn : 2 ≤ n)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hcardV : Module.finrank ℝ V = n) (hcardW : Module.finrank ℝ W = n)
    (first second : V) (first' second' : W)
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hinner : inner ℝ first second = 0)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner' : inner ℝ first' second' = 0) :
    pairOrthonormalIsometry hn hcardV hcardW first second first' second'
      hfirst hsecond hinner hfirst' hsecond' hinner' second = second' := by
  unfold pairOrthonormalIsometry
  let index : Fin n := ⟨1, by omega⟩
  calc
    _ = ((pairBasis hn hcardV first second hfirst hsecond hinner).equiv
          (pairBasis hn hcardW first' second' hfirst' hsecond' hinner')
          (Equiv.refl (Fin n)))
          (pairBasis hn hcardV first second hfirst hsecond hinner index) := by
            congr 1
            exact
              (pairBasis_one hn hcardV first second hfirst hsecond hinner).symm
    _ = pairBasis hn hcardW first' second' hfirst' hsecond' hinner' index := by
      exact OrthonormalBasis.equiv_apply_basis _ _ _ _
    _ = second' :=
      pairBasis_one hn hcardW first' second' hfirst' hsecond' hinner'

theorem exists_pairIsometry_of_inner_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    (hdim : 2 ≤ Module.finrank ℝ V)
    {first second first' second' : V}
    (hfirst : ‖first‖ = 1) (hsecond : ‖second‖ = 1)
    (hfirst' : ‖first'‖ = 1) (hsecond' : ‖second'‖ = 1)
    (hinner : inner ℝ first second = inner ℝ first' second')
    (hresidual : second - inner ℝ first second • first ≠ 0)
    (hresidual' : second' - inner ℝ first' second' • first' ≠ 0) :
    ∃ isometry : V ≃ₗᵢ[ℝ] V,
      isometry first = first' ∧ isometry second = second' := by
  let coefficient := inner ℝ first second
  let residual := second - coefficient • first
  let residual' := second' - coefficient • first'
  let normal := NormedSpace.normalize residual
  let normal' := NormedSpace.normalize residual'
  have hresidualNe : residual ≠ 0 := by
    simpa only [residual, coefficient] using hresidual
  have hresidualNe' : residual' ≠ 0 := by
    dsimp only [residual', coefficient]
    rwa [hinner]
  have hnormal : ‖normal‖ = 1 := NormedSpace.norm_normalize hresidualNe
  have hnormal' : ‖normal'‖ = 1 := NormedSpace.norm_normalize hresidualNe'
  have hfirstSelf : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  have hfirstSelf' : inner ℝ first' first' = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst']
    norm_num
  have hfirstResidual : inner ℝ first residual = 0 := by
    dsimp only [residual]
    rw [inner_sub_right, real_inner_smul_right, hfirstSelf]
    dsimp only [coefficient]
    ring
  have hfirstResidual' : inner ℝ first' residual' = 0 := by
    dsimp only [residual']
    rw [inner_sub_right, real_inner_smul_right, hfirstSelf']
    dsimp only [coefficient]
    rw [hinner]
    ring
  have horthogonal : inner ℝ first normal = 0 := by
    dsimp only [normal, NormedSpace.normalize]
    rw [real_inner_smul_right, hfirstResidual, mul_zero]
  have horthogonal' : inner ℝ first' normal' = 0 := by
    dsimp only [normal', NormedSpace.normalize]
    rw [real_inner_smul_right, hfirstResidual', mul_zero]
  have hresidualSq : ‖residual‖ ^ 2 = 1 - coefficient ^ 2 := by
    dsimp only [residual]
    rw [norm_sub_sq_real, hsecond, norm_smul, hfirst, mul_one,
      real_inner_smul_right, real_inner_comm first second]
    dsimp only [coefficient]
    rw [Real.norm_eq_abs, sq_abs]
    ring
  have hresidualSq' : ‖residual'‖ ^ 2 = 1 - coefficient ^ 2 := by
    dsimp only [residual']
    rw [norm_sub_sq_real, hsecond', norm_smul, hfirst', mul_one,
      real_inner_smul_right, real_inner_comm first' second']
    dsimp only [coefficient]
    rw [← hinner, Real.norm_eq_abs, sq_abs]
    ring
  have hresidualNorm : ‖residual‖ = ‖residual'‖ := by
    nlinarith [norm_nonneg residual, norm_nonneg residual']
  let isometry := pairOrthonormalIsometry hdim rfl rfl
    first normal first' normal'
    hfirst hnormal horthogonal hfirst' hnormal' horthogonal'
  have hmapFirst : isometry first = first' :=
    pairOrthonormalIsometry_apply_first hdim rfl rfl
      first normal first' normal'
      hfirst hnormal horthogonal hfirst' hnormal' horthogonal'
  have hmapNormal : isometry normal = normal' :=
    pairOrthonormalIsometry_apply_second hdim rfl rfl
      first normal first' normal'
      hfirst hnormal horthogonal hfirst' hnormal' horthogonal'
  have hsecondExpansion :
      second = coefficient • first + ‖residual‖ • normal := by
    rw [NormedSpace.norm_smul_normalize]
    dsimp only [residual, normal]
    abel
  have hsecondExpansion' :
      second' = coefficient • first' + ‖residual'‖ • normal' := by
    rw [NormedSpace.norm_smul_normalize]
    dsimp only [residual', normal']
    abel
  refine ⟨isometry, hmapFirst, ?_⟩
  calc
    isometry second =
        isometry (coefficient • first + ‖residual‖ • normal) := by
      rw [← hsecondExpansion]
    _ = coefficient • isometry first + ‖residual‖ • isometry normal := by
      rw [map_add, map_smul, map_smul]
    _ = coefficient • first' + ‖residual'‖ • normal' := by
      rw [hmapFirst, hmapNormal, hresidualNorm]
    _ = second' := hsecondExpansion'.symm

theorem inner_eq_of_modelSphereDistance_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {first second first' second' : ModelPolarAmbient V}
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

theorem exists_modelSphericalAttachment
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ (ModelPolarAmbient V)]
    (hdim : 2 ≤ Module.finrank ℝ (ModelPolarAmbient V))
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {localFirst localSecond localThird placedFirst placedSecond :
      ModelPolarAmbient V}
    (hlocalFirst : ‖localFirst‖ = 1)
    (hlocalSecond : ‖localSecond‖ = 1)
    (hlocalThird : ‖localThird‖ = 1)
    (hplacedFirst : ‖placedFirst‖ = 1)
    (hplacedSecond : ‖placedSecond‖ = 1)
    (hshared : modelSphereDistance curvature localFirst localSecond =
      modelSphereDistance curvature placedFirst placedSecond)
    (hlocalResidual :
      localSecond - inner ℝ localFirst localSecond • localFirst ≠ 0)
    (hplacedResidual :
      placedSecond - inner ℝ placedFirst placedSecond • placedFirst ≠ 0) :
    ∃ attached : ModelPolarAmbient V,
      ‖attached‖ = 1 ∧
      modelSphereDistance curvature placedFirst attached =
        modelSphereDistance curvature localFirst localThird ∧
      modelSphereDistance curvature placedSecond attached =
        modelSphereDistance curvature localSecond localThird := by
  have hinner := inner_eq_of_modelSphereDistance_eq hcurvature
    hlocalFirst hlocalSecond hplacedFirst hplacedSecond hshared
  obtain ⟨isometry, hmapFirst, hmapSecond⟩ :=
    exists_pairIsometry_of_inner_eq hdim
      hlocalFirst hlocalSecond hplacedFirst hplacedSecond hinner
      hlocalResidual hplacedResidual
  let attached := isometry localThird
  refine ⟨attached, ?_, ?_, ?_⟩
  · dsimp only [attached]
    rw [LinearIsometryEquiv.norm_map, hlocalThird]
  · calc
      modelSphereDistance curvature placedFirst attached =
          modelSphereDistance curvature
            (isometry localFirst) (isometry localThird) := by
              rw [hmapFirst]
              rfl
      _ = modelSphereDistance curvature localFirst localThird := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]
  · calc
      modelSphereDistance curvature placedSecond attached =
          modelSphereDistance curvature
            (isometry localSecond) (isometry localThird) := by
              rw [hmapSecond]
              rfl
      _ = modelSphereDistance curvature localSecond localThird := by
        unfold modelSphereDistance
        rw [LinearIsometryEquiv.inner_map_map]

-/
noncomputable def MinimizingGeodesicIndexStable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) : Prop :=
  ∀ (p : M) (velocity : TangentSpace I p) (last : ℝ),
    ‖velocity‖ = 1 → RadialMinimizesTo (I := I) (M := M) p velocity last →
    ∀ field : FieldAlong (I := I)
        (geodesic (I := I) (M := M) p velocity),
      field 0 = 0 → field last = 0 →
      ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
        (fun current =>
          (⟨geodesic (I := I) (M := M) p velocity current,
            field current⟩ : TangentBundle I M)) →
      0 ≤ indexForm (I := I) (M := M) cov htor
        (geodesic (I := I) (M := M) p velocity) 0 last field field

omit [Nonempty M] in
theorem minimizingGeodesicIndexStable
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov) :
    MinimizingGeodesicIndexStable (I := I) (M := M) cov htor := by
  intro p velocity last hvelocity hminimizes field hfieldFirst hfieldLast hstate
  rcases hminimizes.1.eq_or_lt with hlastZero | hlastPositive
  · subst last
    simp only [indexForm, intervalIntegral.integral_same, le_refl]
  · obtain ⟨domination⟩ := nonempty_fieldGeodesicVariationDomination_of_contMDiff
      (I := I) (M := M) cov htor hmet
        (geodesic (I := I) (M := M) p velocity) field 0 last hstate
    have hsecond := fieldGeodesicVariationEnergy_hasSecondDerivAt
      (I := I) (M := M) cov htor
        (geodesic (I := I) (M := M) p velocity) field 0 last domination
    have hlocalMin := fieldGeodesicVariationEnergy_isLocalMin_of_endpointDistance
      (I := I) (M := M) cov htor hmet p velocity hvelocity
        (hminimizes.2 last ⟨hlastPositive.le, le_rfl⟩) field
        hfieldFirst hfieldLast hstate hlastPositive
    exact hsecond.nonnegative_of_localMin hlocalMin
      (domination.eventually_energy_differentiableAt
        (I := I) (M := M) cov htor
          (geodesic (I := I) (M := M) p velocity) field 0 last)

omit [Nonempty M] in
theorem dist_le_modelDiameter_of_minimizingIndexStable
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (hstable : MinimizingGeodesicIndexStable (I := I) (M := M) cov htor)
    (p q : M) :
    dist p q ≤ Real.pi / Real.sqrt curvature := by
  by_cases hpq : p = q
  · subst q
    rw [dist_self]
    positivity
  obtain ⟨velocity, hvelocityUnit, hendpoint, hdistances⟩ :=
    exists_unitSpeed_minimizing_geodesic (I := I) p q hpq
  let last := dist p q
  let curve := geodesic (I := I) (M := M) p velocity
  have hlastPos : 0 < last := dist_pos.mpr hpq
  have hcurve : Continuous curve :=
    geodesic_continuous (I := I) (M := M) p velocity
  have hposition : ∀ time, ContDiffAt ℝ 2
      (curveCoordinate (I := I) (curve time) curve) time :=
    geodesic_curveCoordinate_contDiffAt_two (I := I) (M := M) p velocity
  have hvelocityParallel : IsParallelAlong (I := I) (M := M) curve
      (curveVelocity (I := I) curve) :=
    geodesic_curveVelocity_isParallelAlong (I := I) (M := M) p velocity
  have hminimizes : RadialMinimizesTo (I := I) (M := M) p velocity last := by
    apply radialMinimizesTo_of_endpointDistance
      (I := I) (M := M) p velocity hvelocityUnit hlastPos.le
    change dist p (geodesic (I := I) (M := M) p velocity (dist p q)) = dist p q
    rw [hendpoint]
  obtain ⟨parallel, hparallel, hparallelUnit, hparallelNormal⟩ :=
    exists_unitNormalParallelField_geodesic
      (I := I) (M := M) hdim p velocity hvelocityUnit
  let field := bonnetSineField (I := I) 0 last curve parallel
  have hintegrable : IndexFormIntegrable (I := I) (M := M) cov htor curve
      0 last field field := by
    apply bonnetSineField_indexFormIntegrable
      (I := I) (M := M) cov htor hmet curve parallel hlastPos hcurve
        (fun time _ => hposition time)
    · intro time _
      exact (hvelocityParallel time (Set.mem_univ time)).2.1
    · exact hparallel
  have hstate : ContMDiff 𝓘(ℝ, ℝ) I.tangent 2
      (fun current => (⟨curve current, field current⟩ : TangentBundle I M)) := by
    exact bonnetSineFieldTangentState_contMDiff_two
      (I := I) (M := M) curve parallel hlastPos
        (geodesic_contMDiff_two (I := I) (M := M) p velocity)
        hcurve hposition hparallel
  have hnonnegative : 0 ≤ indexForm (I := I) (M := M) cov htor curve
      0 last field field := by
    apply hstable p velocity last hvelocityUnit hminimizes field
    · exact bonnetSineField_source (I := I) 0 last curve parallel
    · exact bonnetSineField_last (I := I) hlastPos curve parallel
    · exact hstate
  by_contra hdiameter
  have hdiameterStrict : Real.pi / Real.sqrt curvature < last :=
    lt_of_not_ge hdiameter
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hpi : Real.pi < last * Real.sqrt curvature :=
    (div_lt_iff₀ hsqrt).mp hdiameterStrict
  have hfrequency : Real.pi / last < Real.sqrt curvature := by
    apply (div_lt_iff₀ hlastPos).2
    nlinarith
  have hmodelCurvature : bonnetSineCurvature 0 last < curvature := by
    unfold bonnetSineCurvature
    have hsquare : (Real.pi / last) ^ 2 < (Real.sqrt curvature) ^ 2 :=
      (sq_lt_sq₀ (div_nonneg Real.pi_pos.le hlastPos.le) hsqrt.le).2 hfrequency
    rw [Real.sq_sqrt hcurvature.le] at hsquare
    simpa only [sub_zero] using hsquare
  have hnegative : indexForm (I := I) (M := M) cov htor curve 0 last
      field field < 0 := by
    apply bonnetSineField_indexForm_neg
      (I := I) (M := M) cov htor curve parallel hlastPos hmodelCurvature hcurve
        hparallel
    · intro time _
      rw [show ‖curveVelocity (I := I) curve time‖ = ‖velocity‖ by
        exact geodesic_curveVelocity_norm_eq_initial
          (I := I) (M := M) p velocity time, hvelocityUnit]
    · intro time _
      exact hparallelNormal time
    · intro time _
      exact hparallelUnit time
    · exact hsectional
    · exact hintegrable
  exact (not_lt_of_ge hnonnegative) hnegative

omit [Nonempty M] in
theorem dist_le_modelDiameter
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (hsectional : ∀ frame : OrthonormalTwoFrame (I := I) (M := M),
      curvature ≤ sectionalCurvature (I := I) cov htor frame)
    (p q : M) :
    dist p q ≤ Real.pi / Real.sqrt curvature := by
  exact dist_le_modelDiameter_of_minimizingIndexStable
    (I := I) (M := M) hdim cov htor hmet hcurvature hsectional
      (minimizingGeodesicIndexStable (I := I) (M := M) cov htor hmet) p q

theorem dist_le_pinchingModelDiameter
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) (p q : M) :
    dist p q ≤ Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
  apply dist_le_modelDiameter (I := I) (M := M) hdim cov htor hmet
  · exact (one_lt_pinchingConstant (I := I) hdim cov htor hpinch).trans' zero_lt_one
  · exact pinchingConstant_le_sectionalCurvature (I := I) hdim cov htor

theorem exists_uniform_radial_minimizing_time
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov) :
    ∃ radius : ℝ, 0 < radius ∧
      ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
        radius ≤ cutTime (I := I) (M := M) p velocity := by
  let truncatedCut : TangentBundle I M → ℝ := fun state =>
    min (cutTimeState (I := I) (M := M) state) (Real.pi / 2)
  have hnonempty : (unitTangentStateSet (I := I) (M := M)).Nonempty :=
    unitTangentStateSet_nonempty (I := I) (M := M) (by omega)
  have hlower : LowerSemicontinuousOn truncatedCut
      (unitTangentStateSet (I := I) (M := M)) := by
    simpa only [truncatedCut] using
      lowerSemicontinuousOn_min_cutTimeState_pi_div_two
        (I := I) (M := M) cov htor hmet hpinch
  obtain ⟨state, hstate, hminimal⟩ := hlower.exists_isMinOn hnonempty
    (unitTangentStateSet_isCompact (I := I) (M := M))
  let radius := truncatedCut state
  have hradius : 0 < radius := by
    dsimp only [radius, truncatedCut]
    exact lt_min
      (cutTime_pos (I := I) (M := M) state.1 state.2 hstate)
      (half_pos Real.pi_pos)
  refine ⟨radius, hradius, ?_⟩
  intro p velocity hvelocity
  let other : TangentBundle I M := ⟨p, velocity⟩
  have hother : other ∈ unitTangentStateSet (I := I) (M := M) := hvelocity
  have hbound := hminimal hother
  change radius ≤ min (cutTime (I := I) (M := M) p velocity) (Real.pi / 2) at hbound
  exact hbound.trans (min_le_left _ _)

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_coherentMinimizingGeodesicEdge_of_forward
    (first second : M) (forward : TangentSpace I first)
    (hnorm : ‖forward‖ = dist first second)
    (hendpoint : expMap (I := I) (M := M) first forward = second)
    (hminimizing : IsMetricSegment first second
      (geodesic (I := I) (M := M) first forward)) :
    ∃ edge : CoherentMinimizingGeodesicEdge (I := I) first second,
      edge.forward = forward ∧
        ∃ terminalBase :
          (globalGeodesicOrbit (I := I) (M := M)
            (⟨first, forward⟩ : TangentBundle I M) 1).1 = second,
          edge.backward = terminalBase ▸
            (-(globalGeodesicOrbit (I := I) (M := M)
              (⟨first, forward⟩ : TangentBundle I M) 1).2) := by
  let initial : TangentBundle I M := ⟨first, forward⟩
  let terminal : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M) initial 1
  have hterminalBase : terminal.1 = second := by
    simpa only [terminal, initial, expMap, geodesic] using hendpoint
  let backward : TangentSpace I second := hterminalBase ▸ (-terminal.2)
  have hreverseInitial : (⟨second, backward⟩ : TangentBundle I M) =
      Submission.GeodesicFlow.fiberScale I (-1) terminal := by
    apply Bundle.TotalSpace.ext
    · exact hterminalBase.symm
    · simpa only [backward, Submission.GeodesicFlow.fiberScale,
        neg_one_smul] using eqRec_heq hterminalBase (-terminal.2)
  have hterminalNorm : ‖terminal.2‖ = ‖forward‖ := by
    have hnormConservation := tangentNorm_conservation (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial)
      ((globalGeodesicOrbit_isMIntegralCurve (I := I) (M := M) initial).isMIntegralCurveOn
        (Ioo (-1) 2))
      1 (by constructor <;> norm_num) 0 (by constructor <;> norm_num)
    rw [globalGeodesicOrbit_initial] at hnormConservation
    simpa only [terminal, initial] using hnormConservation
  have hbackwardNorm : ‖backward‖ = dist second first := by
    dsimp only [backward]
    cases hterminalBase
    rw [norm_neg, hterminalNorm, hnorm, dist_comm]
  have hreverseGeodesic (time : ℝ) :
      geodesic (I := I) (M := M) second backward time =
        geodesic (I := I) (M := M) first forward (1 - time) := by
    change (globalGeodesicOrbit (I := I) (M := M)
        (⟨second, backward⟩ : TangentBundle I M) time).1 =
      (globalGeodesicOrbit (I := I) (M := M) initial (1 - time)).1
    rw [hreverseInitial]
    calc
      (globalGeodesicOrbit (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I (-1) terminal) time).1 =
          (Submission.GeodesicFlow.fiberScale I (-1)
            (globalGeodesicOrbit (I := I) (M := M) terminal
              (time * (-1)))).1 := by
            simpa only [Submission.GeodesicFlow.fiberScale] using
              congrArg Bundle.TotalSpace.proj
                (globalGeodesicOrbit_scale (I := I) (M := M) terminal (-1) time)
      _ = (Submission.GeodesicFlow.fiberScale I (-1)
            (globalGeodesicOrbit (I := I) (M := M) terminal (-time))).1 := by
            congr 3
            ring
      _ = (globalGeodesicOrbit (I := I) (M := M) terminal (-time)).1 := rfl
      _ = (globalGeodesicOrbit (I := I) (M := M) initial (-time + 1)).1 := by
            exact congrArg Bundle.TotalSpace.proj
              (globalGeodesicOrbit_add (I := I) (M := M) initial 1 (-time))
      _ = (globalGeodesicOrbit (I := I) (M := M) initial (1 - time)).1 := by
            congr 2
            ring
  have hbackwardEndpoint : expMap (I := I) (M := M) second backward = first := by
    rw [expMap, hreverseGeodesic 1]
    norm_num only [sub_self]
    change (globalGeodesicOrbit (I := I) (M := M)
      (⟨first, forward⟩ : TangentBundle I M) 0).1 = first
    rw [globalGeodesicOrbit_initial]
  refine ⟨{
    forward := forward
    backward := backward
    forward_norm := hnorm
    backward_norm := hbackwardNorm
    forward_endpoint := hendpoint
    backward_endpoint := hbackwardEndpoint
    reverse_geodesic := hreverseGeodesic
    forward_minimizing := hminimizing }, rfl, hterminalBase, ?_⟩
  rfl

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_coherentMinimizingGeodesicEdge_of_short_orbit
    (radius : ℝ)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (initial : TangentBundle I M) (duration : ℝ)
    (hduration : 0 < duration) (hspeed : 0 < ‖initial.2‖)
    (hlength : duration * ‖initial.2‖ < radius) :
    ∃ edge : CoherentMinimizingGeodesicEdge (I := I) initial.1
        (globalGeodesicOrbit (I := I) (M := M) initial duration).1,
      edge.forward = duration • initial.2 ∧
        edge.backward = -(duration •
          (globalGeodesicOrbit (I := I) (M := M) initial duration).2) := by
  rcases initial with ⟨p, velocity⟩
  let speed := ‖velocity‖
  let unit : TangentSpace I p := speed⁻¹ • velocity
  let length := duration * speed
  let forward : TangentSpace I p := duration • velocity
  have hunit : ‖unit‖ = 1 := by
    dsimp only [unit, speed]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspeed)]
    exact inv_mul_cancel₀ hspeed.ne'
  have hlengthPos : 0 < length := mul_pos hduration hspeed
  have hlengthCut : length < cutTime (I := I) (M := M) p unit :=
    hlength.trans_le (hcut p unit hunit)
  have hminimizes : RadialMinimizesTo (I := I) (M := M) p unit length :=
    radialMinimizesTo_of_lt_cutTime (I := I) (M := M) p unit
      hlengthPos.le hlengthCut
  have hsegment := isMetricSegment_geodesic_subsegment_of_radialMinimizesTo
    (I := I) (M := M) p unit hunit hminimizes (first := 0) (second := length)
      (le_refl 0) hlengthPos (le_refl length)
  have hforward : forward = length • unit := by
    dsimp only [forward, length, unit, speed]
    rw [smul_smul]
    field_simp
  have hcurve : (fun parameter => geodesic (I := I) (M := M) p unit
      (0 + (length - 0) * parameter)) =
      geodesic (I := I) (M := M) p forward := by
    funext parameter
    rw [hforward]
    simpa only [zero_add, sub_zero, mul_comm] using
      (geodesic_scale (I := I) (M := M) p unit length parameter).symm
  have hend : geodesic (I := I) (M := M) p unit length =
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, velocity⟩ : TangentBundle I M) duration).1 := by
    rw [show unit = speed⁻¹ • velocity by rfl, geodesic_scale]
    change (globalGeodesicOrbit (I := I) (M := M)
      (⟨p, velocity⟩ : TangentBundle I M) (length * speed⁻¹)).1 = _
    congr 2
    dsimp only [length, speed]
    field_simp
  have hmetric : IsMetricSegment p
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, velocity⟩ : TangentBundle I M) duration).1
      (geodesic (I := I) (M := M) p forward) := by
    rw [hcurve] at hsegment
    rw [hend] at hsegment
    have hstart : geodesic (I := I) (M := M) p unit 0 = p := by
      change (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, unit⟩ : TangentBundle I M) 0).1 = p
      rw [globalGeodesicOrbit_initial]
    rw [hstart] at hsegment
    exact hsegment
  have hnorm : ‖forward‖ = dist p
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, velocity⟩ : TangentBundle I M) duration).1 := by
    rw [show ‖forward‖ = length by
      dsimp only [forward, length, speed]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hduration]]
    rw [← hend]
    exact (hminimizes.2 length ⟨hlengthPos.le, le_rfl⟩).symm
  have hendpoint : expMap (I := I) (M := M) p forward =
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, velocity⟩ : TangentBundle I M) duration).1 := by
    exact hmetric.end_eq
  let terminal : TangentBundle I M :=
    globalGeodesicOrbit (I := I) (M := M)
      (⟨p, velocity⟩ : TangentBundle I M) duration
  let backward : TangentSpace I terminal.1 := -(duration • terminal.2)
  have hterminalNorm : ‖terminal.2‖ = ‖velocity‖ :=
    globalGeodesicOrbit_snd_norm (I := I) (M := M)
      (⟨p, velocity⟩ : TangentBundle I M) duration
  have hbackwardNorm : ‖backward‖ = dist terminal.1 p := by
    rw [show ‖backward‖ = length by
      dsimp only [backward, length, speed]
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hduration,
        hterminalNorm]]
    rw [dist_comm]
    calc
      length = ‖forward‖ := by
        dsimp only [forward, length, speed]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hduration]
      _ = dist p terminal.1 := by simpa only [terminal] using hnorm
  have hreverseGeodesic (time : ℝ) :
      geodesic (I := I) (M := M) terminal.1 backward time =
        geodesic (I := I) (M := M) p forward (1 - time) := by
    change (globalGeodesicOrbit (I := I) (M := M)
        (⟨terminal.1, backward⟩ : TangentBundle I M) time).1 =
      (globalGeodesicOrbit (I := I) (M := M)
        (⟨p, forward⟩ : TangentBundle I M) (1 - time)).1
    calc
      (globalGeodesicOrbit (I := I) (M := M)
          (⟨terminal.1, backward⟩ : TangentBundle I M) time).1 =
          (globalGeodesicOrbit (I := I) (M := M) terminal
            (time * (-duration))).1 := by
            simpa only [backward, Submission.GeodesicFlow.fiberScale,
              neg_smul] using congrArg Bundle.TotalSpace.proj
                (globalGeodesicOrbit_scale (I := I) (M := M)
                  terminal (-duration) time)
      _ = (globalGeodesicOrbit (I := I) (M := M)
          (⟨p, velocity⟩ : TangentBundle I M)
            (time * (-duration) + duration)).1 := by
            exact congrArg Bundle.TotalSpace.proj
              (globalGeodesicOrbit_add (I := I) (M := M)
                (⟨p, velocity⟩ : TangentBundle I M) duration
                  (time * (-duration)))
      _ = (globalGeodesicOrbit (I := I) (M := M)
          (⟨p, velocity⟩ : TangentBundle I M)
            ((1 - time) * duration)).1 := by
            congr 2
            ring
      _ = (globalGeodesicOrbit (I := I) (M := M)
          (Submission.GeodesicFlow.fiberScale I duration
            (⟨p, velocity⟩ : TangentBundle I M)) (1 - time)).1 := by
            symm
            simpa only [Submission.GeodesicFlow.fiberScale] using
              congrArg Bundle.TotalSpace.proj
                (globalGeodesicOrbit_scale (I := I) (M := M)
                  (⟨p, velocity⟩ : TangentBundle I M) duration (1 - time))
      _ = (globalGeodesicOrbit (I := I) (M := M)
          (⟨p, forward⟩ : TangentBundle I M) (1 - time)).1 := by
            rfl
  have hbackwardEndpoint : expMap (I := I) (M := M) terminal.1 backward = p := by
    rw [expMap, hreverseGeodesic 1]
    norm_num only [sub_self]
    change (globalGeodesicOrbit (I := I) (M := M)
      (⟨p, forward⟩ : TangentBundle I M) 0).1 = p
    rw [globalGeodesicOrbit_initial]
  refine ⟨{
    forward := forward
    backward := backward
    forward_norm := hnorm
    backward_norm := hbackwardNorm
    forward_endpoint := hendpoint
    backward_endpoint := hbackwardEndpoint
    reverse_geodesic := hreverseGeodesic
    forward_minimizing := hmetric }, rfl, ?_⟩
  rfl

set_option maxHeartbeats 4000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_straightMinimizingGeodesicEdgePair_of_short_orbit
    (radius : ℝ)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (initial : TangentBundle I M) (duration : ℝ)
    (hduration : 0 < duration) (hspeed : 0 < ‖initial.2‖)
    (htotalLength : (2 * duration) * ‖initial.2‖ < radius) :
    let middle := globalGeodesicOrbit (I := I) (M := M) initial duration
    let last := globalGeodesicOrbit (I := I) (M := M) middle duration
    Nonempty (StraightMinimizingGeodesicEdgePair (I := I)
      initial.1 middle.1 last.1) := by
  dsimp only
  let middle := globalGeodesicOrbit (I := I) (M := M) initial duration
  let last := globalGeodesicOrbit (I := I) (M := M) middle duration
  have hsingleLength : duration * ‖initial.2‖ < radius := by
    have hdurationSpeed : 0 < duration * ‖initial.2‖ := mul_pos hduration hspeed
    nlinarith
  obtain ⟨firstMiddle, hfirstForward, hfirstBackward⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_short_orbit
      (I := I) radius hcut initial duration hduration hspeed hsingleLength
  have hmiddleNorm : ‖middle.2‖ = ‖initial.2‖ := by
    exact globalGeodesicOrbit_snd_norm (I := I) (M := M) initial duration
  have hmiddleSpeed : 0 < ‖middle.2‖ := hmiddleNorm.trans_gt hspeed
  have hmiddleLength : duration * ‖middle.2‖ < radius := by
    rw [hmiddleNorm]
    exact hsingleLength
  obtain ⟨middleLast, hlastForward, _⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_short_orbit
      (I := I) radius hcut middle duration hduration hmiddleSpeed hmiddleLength
  obtain ⟨whole, hwholeForward, _⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_short_orbit
      (I := I) radius hcut initial (2 * duration) (by positivity) hspeed htotalLength
  have hlastEq : last.1 =
      (globalGeodesicOrbit (I := I) (M := M) initial (2 * duration)).1 := by
    dsimp only [last, middle]
    rw [globalGeodesicOrbit_add]
    congr 2
    ring
  have hfirstDistance : dist initial.1 middle.1 = duration * ‖initial.2‖ := by
    rw [← firstMiddle.forward_norm, hfirstForward, norm_smul,
      Real.norm_eq_abs, abs_of_pos hduration]
  have hlastDistance : dist middle.1 last.1 = duration * ‖initial.2‖ := by
    rw [← middleLast.forward_norm, hlastForward, norm_smul,
      Real.norm_eq_abs, abs_of_pos hduration, hmiddleNorm]
  have hwholeDistance : dist initial.1 last.1 =
      (2 * duration) * ‖initial.2‖ := by
    rw [hlastEq, ← whole.forward_norm, hwholeForward, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * duration)]
  have hfirstNe : initial.1 ≠ middle.1 := by
    apply dist_pos.mp
    rw [hfirstDistance]
    exact mul_pos hduration hspeed
  have hlastNe : middle.1 ≠ last.1 := by
    apply dist_pos.mp
    rw [hlastDistance]
    exact mul_pos hduration hspeed
  have hunitNeg : firstMiddle.reverse.unitForward =
      -middleLast.unitForward := by
    unfold CoherentMinimizingGeodesicEdge.unitForward
    rw [dist_comm middle.1 initial.1, hfirstDistance, hlastDistance,
      show firstMiddle.reverse.forward = firstMiddle.backward by rfl,
      hfirstBackward, hlastForward]
    module
  have hstraight : InnerProductGeometry.angle firstMiddle.reverse.unitForward
      middleLast.unitForward = Real.pi := by
    rw [hunitNeg]
    have hunitNonzero : middleLast.unitForward ≠ 0 := by
      intro hzero
      have hnorm := middleLast.unitForward_norm hlastNe
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    exact InnerProductGeometry.angle_neg_self_of_nonzero
      hunitNonzero
  refine ⟨{
    firstMiddle := firstMiddle
    middleLast := middleLast
    first_ne_middle := hfirstNe
    middle_ne_last := hlastNe
    distance_add := ?_
    angle_eq_pi := hstraight }⟩
  rw [hwholeDistance, hfirstDistance, hlastDistance]
  ring

noncomputable abbrev UnitTangentDirection (vertex : M) :=
  Metric.sphere (0 : TangentSpace I vertex) 1

noncomputable def unitDirectionPath
    (hdim : 2 ≤ Module.finrank ℝ E) (vertex : M)
    (first last : UnitTangentDirection (I := I) vertex) : Path first last := by
  letI : FiniteDimensional ℝ (TangentSpace I vertex) := by
    change FiniteDimensional ℝ E
    infer_instance
  have hrank : (1 : Cardinal) < Module.rank ℝ (TangentSpace I vertex) := by
    rw [← Module.finrank_eq_rank]
    change (1 : Cardinal) < (Module.finrank ℝ E : Cardinal)
    exact_mod_cast (show 1 < Module.finrank ℝ E by omega)
  have hjoined : JoinedIn (Metric.sphere (0 : TangentSpace I vertex) 1)
      (first : TangentSpace I vertex) (last : TangentSpace I vertex) :=
    (isPathConnected_sphere hrank (0 : TangentSpace I vertex)
      (by norm_num : (0 : ℝ) ≤ 1)).joinedIn first first.2 last last.2
  exact ((joinedIn_iff_joined first.2 last.2).mp hjoined).somePath

structure ShortestUnitDirectionArc
    (vertex : M) (first last : UnitTangentDirection (I := I) vertex) where
  directions : Path first last
  angle_eq : ∀ source target : unitInterval, source ≤ target →
    InnerProductGeometry.angle
      ((directions source : UnitTangentDirection (I := I) vertex) :
        TangentSpace I vertex)
      ((directions target : UnitTangentDirection (I := I) vertex) :
        TangentSpace I vertex) =
      ((target : ℝ) - (source : ℝ)) *
        InnerProductGeometry.angle
          (first : TangentSpace I vertex) (last : TangentSpace I vertex)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_shortestUnitDirectionArc_of_ne_of_ne_neg
    (vertex : M) (first last : UnitTangentDirection (I := I) vertex)
    (hfirstLast : first ≠ last)
    (hfirstNegLast :
      (first : TangentSpace I vertex) ≠ -(last : TangentSpace I vertex)) :
    Nonempty (ShortestUnitDirectionArc (I := I) vertex first last) := by
  have hfirst : ‖(first : TangentSpace I vertex)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using first.2
  have hlast : ‖(last : TangentSpace I vertex)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using last.2
  let angle := InnerProductGeometry.angle
    (first : TangentSpace I vertex) (last : TangentSpace I vertex)
  have hanglePositive : 0 < angle := by
    apply lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) ?_
    intro hzero
    have hequal := InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq
      hzero.symm (hfirst.trans hlast.symm)
    exact hfirstLast (Subtype.ext hequal)
  have hanglePi : angle < Real.pi := by
    apply lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) ?_
    intro hpi
    have hpi' : InnerProductGeometry.angle
        (first : TangentSpace I vertex) (last : TangentSpace I vertex) =
        Real.pi := hpi
    obtain ⟨_, scalar, hscalar, hlastScalar⟩ :=
      InnerProductGeometry.angle_eq_pi_iff.mp hpi'
    have hscalarNorm : |scalar| = 1 := by
      rw [hlastScalar, norm_smul, hfirst, mul_one] at hlast
      simpa only [Real.norm_eq_abs] using hlast
    have hscalarEq : scalar = -1 := by
      rw [abs_of_neg hscalar] at hscalarNorm
      linarith
    apply hfirstNegLast
    rw [hlastScalar, hscalarEq, neg_one_smul, neg_neg]
  have hinner : inner ℝ (first : TangentSpace I vertex)
      (last : TangentSpace I vertex) = Real.cos angle := by
    exact InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hfirst hlast
  have hsin : Real.sin angle ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hanglePositive hanglePi).ne'
  let value : unitInterval → UnitTangentDirection (I := I) vertex :=
    fun parameter =>
      ⟨sphericalInterpolation (first : TangentSpace I vertex)
          (last : TangentSpace I vertex) angle ((parameter : ℝ) * angle), by
        simp only [Metric.mem_sphere, dist_zero_right]
        exact sphericalInterpolation_norm
          (first : TangentSpace I vertex) (last : TangentSpace I vertex)
          hanglePositive hanglePi hfirst hlast hinner _⟩
  have hcontinuous : Continuous value := by
    apply Continuous.subtype_mk
    exact (sphericalInterpolation_contDiff
      (first : TangentSpace I vertex) (last : TangentSpace I vertex)
      angle).continuous.comp (continuous_subtype_val.mul continuous_const)
  let directions : Path first last := {
    toFun := value
    continuous_toFun := hcontinuous
    source' := by
      apply Subtype.ext
      simp [value, hsin]
    target' := by
      apply Subtype.ext
      simp [value, hsin] }
  refine ⟨{
    directions := directions
    angle_eq := ?_ }⟩
  intro source target hsourceTarget
  have hsource : (0 : ℝ) ≤ source := source.2.1
  have htarget : (target : ℝ) ≤ 1 := target.2.2
  have hdeltaNonnegative :
      0 ≤ ((target : ℝ) - source) * angle :=
    mul_nonneg (sub_nonneg.mpr hsourceTarget) hanglePositive.le
  have hdeltaPi : ((target : ℝ) - source) * angle ≤ Real.pi := by
    have hdeltaOne : (target : ℝ) - source ≤ 1 := by linarith
    nlinarith [hanglePi.le]
  change InnerProductGeometry.angle
      (sphericalInterpolation (first : TangentSpace I vertex)
        (last : TangentSpace I vertex) angle ((source : ℝ) * angle))
      (sphericalInterpolation (first : TangentSpace I vertex)
        (last : TangentSpace I vertex) angle ((target : ℝ) * angle)) = _
  rw [← arccos_inner_eq_angle_of_norm_eq_one
      (sphericalInterpolation_norm
        (first : TangentSpace I vertex) (last : TangentSpace I vertex)
        hanglePositive hanglePi hfirst hlast hinner _)
      (sphericalInterpolation_norm
        (first : TangentSpace I vertex) (last : TangentSpace I vertex)
        hanglePositive hanglePi hfirst hlast hinner _),
    sphericalInterpolation_inner
      (first : TangentSpace I vertex) (last : TangentSpace I vertex)
      hanglePositive hanglePi hfirst hlast hinner]
  rw [show (target : ℝ) * angle - (source : ℝ) * angle =
    ((target : ℝ) - source) * angle by ring,
    Real.arccos_cos hdeltaNonnegative hdeltaPi]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem rotateOrthonormalDirection_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {first orthogonal : V}
    (hfirst : ‖first‖ = 1) (horthogonal : ‖orthogonal‖ = 1)
    (hinner : inner ℝ first orthogonal = 0)
    (firstAngle lastAngle : ℝ) :
    inner ℝ (rotateOrthonormalDirection first orthogonal firstAngle)
        (rotateOrthonormalDirection first orthogonal lastAngle) =
      Real.cos (lastAngle - firstAngle) := by
  have hreverse : inner ℝ orthogonal first = 0 := by
    rw [real_inner_comm, hinner]
  have hfirstSelf : inner ℝ first first = 1 := by
    rw [real_inner_self_eq_norm_sq, hfirst]
    norm_num
  have horthogonalSelf : inner ℝ orthogonal orthogonal = 1 := by
    rw [real_inner_self_eq_norm_sq, horthogonal]
    norm_num
  simp only [rotateOrthonormalDirection, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hfirstSelf,
    horthogonalSelf, hinner, hreverse]
  rw [Real.cos_sub]
  ring

set_option maxHeartbeats 3000000 in
omit [T2Space M] [CompactSpace M] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_shortestUnitDirectionArc_of_eq_neg
    (hdim : 2 ≤ Module.finrank ℝ E)
    (vertex : M) (first last : UnitTangentDirection (I := I) vertex)
    (hfirstNegLast :
      (first : TangentSpace I vertex) = -(last : TangentSpace I vertex)) :
    Nonempty (ShortestUnitDirectionArc (I := I) vertex first last) := by
  have hfirst : ‖(first : TangentSpace I vertex)‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using first.2
  have hfirstNonzero : (first : TangentSpace I vertex) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hfirst
    norm_num at hfirst
  have hlastEq :
      (last : TangentSpace I vertex) = -(first : TangentSpace I vertex) := by
    have hneg := congrArg Neg.neg hfirstNegLast
    simpa only [neg_neg] using hneg.symm
  obtain ⟨orthogonal, horthogonal, horthogonalFirst⟩ :=
    exists_unit_orthogonal (I := I) hdim vertex
      (first : TangentSpace I vertex) hfirst
  have hfirstOrthogonal :
      inner ℝ (first : TangentSpace I vertex) orthogonal = 0 := by
    rw [real_inner_comm, horthogonalFirst]
  let value : unitInterval → UnitTangentDirection (I := I) vertex :=
    fun parameter =>
      ⟨rotateOrthonormalDirection (first : TangentSpace I vertex) orthogonal
          ((parameter : ℝ) * Real.pi), by
        simp only [Metric.mem_sphere, dist_zero_right]
        exact rotateOrthonormalDirection_norm hfirst horthogonal
          hfirstOrthogonal _⟩
  have hcontinuous : Continuous value := by
    apply Continuous.subtype_mk
    exact (rotateOrthonormalDirection_continuous
      (first : TangentSpace I vertex) orthogonal).comp
        (continuous_subtype_val.mul continuous_const)
  let directions : Path first last := {
    toFun := value
    continuous_toFun := hcontinuous
    source' := by
      apply Subtype.ext
      simp [value]
    target' := by
      apply Subtype.ext
      simp [value, hlastEq] }
  have hglobalAngle : InnerProductGeometry.angle
      (first : TangentSpace I vertex) (last : TangentSpace I vertex) =
      Real.pi := by
    rw [hlastEq]
    exact InnerProductGeometry.angle_self_neg_of_nonzero hfirstNonzero
  refine ⟨{
    directions := directions
    angle_eq := ?_ }⟩
  intro source target hsourceTarget
  have hsource : (0 : ℝ) ≤ source := source.2.1
  have htarget : (target : ℝ) ≤ 1 := target.2.2
  have hdeltaNonnegative :
      0 ≤ ((target : ℝ) - source) * Real.pi :=
    mul_nonneg (sub_nonneg.mpr hsourceTarget) Real.pi_pos.le
  have hdeltaPi :
      ((target : ℝ) - source) * Real.pi ≤ Real.pi := by
    have hdeltaOne : (target : ℝ) - source ≤ 1 := by linarith
    nlinarith [Real.pi_pos]
  change InnerProductGeometry.angle
      (rotateOrthonormalDirection (first : TangentSpace I vertex) orthogonal
        ((source : ℝ) * Real.pi))
      (rotateOrthonormalDirection (first : TangentSpace I vertex) orthogonal
        ((target : ℝ) * Real.pi)) = _
  rw [← arccos_inner_eq_angle_of_norm_eq_one
      (rotateOrthonormalDirection_norm hfirst horthogonal
        hfirstOrthogonal _)
      (rotateOrthonormalDirection_norm hfirst horthogonal
        hfirstOrthogonal _),
    rotateOrthonormalDirection_inner hfirst horthogonal hfirstOrthogonal]
  rw [show (target : ℝ) * Real.pi - (source : ℝ) * Real.pi =
    ((target : ℝ) - source) * Real.pi by ring,
    Real.arccos_cos hdeltaNonnegative hdeltaPi, hglobalAngle]

set_option maxHeartbeats 3000000 in
omit [T2Space M] [CompactSpace M] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_shortestUnitDirectionArc
    (hdim : 2 ≤ Module.finrank ℝ E)
    (vertex : M) (first last : UnitTangentDirection (I := I) vertex) :
    Nonempty (ShortestUnitDirectionArc (I := I) vertex first last) := by
  by_cases hfirstLast : first = last
  · subst last
    refine ⟨{
      directions := Path.refl first
      angle_eq := ?_ }⟩
    intro source target _
    have hfirst : (first : TangentSpace I vertex) ≠ 0 := by
      intro hzero
      have hnorm : ‖(first : TangentSpace I vertex)‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using first.2
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
    change InnerProductGeometry.angle
      (first : TangentSpace I vertex) (first : TangentSpace I vertex) = _
    rw [InnerProductGeometry.angle_self hfirst]
    ring
  · by_cases hfirstNegLast :
        (first : TangentSpace I vertex) = -(last : TangentSpace I vertex)
    · exact exists_shortestUnitDirectionArc_of_eq_neg
        (I := I) hdim vertex first last hfirstNegLast
    · exact exists_shortestUnitDirectionArc_of_ne_of_ne_neg
        (I := I) vertex first last hfirstLast hfirstNegLast

noncomputable def unitDirectionPathValue
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (parameter : ℝ) : TangentSpace I vertex :=
  directions (Set.projIcc 0 1 (by norm_num) parameter)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem ShortestUnitDirectionArc.grid_angle_eq
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    (arc : ShortestUnitDirectionArc (I := I) vertex first last)
    (count column : ℕ) (hcount : 0 < count) (hcolumn : column < count) :
    InnerProductGeometry.angle
        (unitDirectionPathValue arc.directions ((column : ℝ) / count))
        (unitDirectionPathValue arc.directions
          (((column + 1 : ℕ) : ℝ) / count)) =
      (1 / (count : ℝ)) *
        InnerProductGeometry.angle
          (first : TangentSpace I vertex) (last : TangentSpace I vertex) := by
  have hcountReal : 0 < (count : ℝ) := by exact_mod_cast hcount
  have hsourceMem : (column : ℝ) / count ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one hcountReal).2 (by exact_mod_cast hcolumn.le)
  have htargetMem : ((column + 1 : ℕ) : ℝ) / count ∈ Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one hcountReal).2 (by exact_mod_cast hcolumn)
  let source : unitInterval :=
    ⟨(column : ℝ) / count, hsourceMem⟩
  let target : unitInterval :=
    ⟨((column + 1 : ℕ) : ℝ) / count, htargetMem⟩
  have hsourceTarget : source ≤ target := by
    dsimp only [source, target]
    exact (div_le_div_iff_of_pos_right hcountReal).2 (by norm_num)
  have hdifference :
      (target : ℝ) - source = 1 / (count : ℝ) := by
    dsimp only [source, target]
    push_cast
    field_simp
    ring
  have hangle := arc.angle_eq source target hsourceTarget
  rw [hdifference] at hangle
  simpa only [unitDirectionPathValue, source, target,
    Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hsourceMem,
    Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) htargetMem] using
      hangle

set_option maxHeartbeats 3000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem unitDirectionPathValue_norm
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (parameter : ℝ) :
    ‖unitDirectionPathValue directions parameter‖ = 1 := by
  have hmem := (directions (Set.projIcc 0 1 (by norm_num) parameter)).2
  simpa only [Metric.mem_sphere, dist_zero_right, unitDirectionPathValue] using hmem

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem unitDirectionPathValue_continuous
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Continuous (unitDirectionPathValue directions) := by
  exact continuous_subtype_val.comp
    (directions.continuous.comp continuous_projIcc)

noncomputable def unitDirectionRadialFan
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (point : ℝ × ℝ) : M :=
  expMap (I := I) (M := M) vertex
    (point.1 • unitDirectionPathValue directions point.2)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unitDirectionRadialFan_continuous
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Continuous (unitDirectionRadialFan (I := I) vertex directions) := by
  have htangent : Continuous (fun point : ℝ × ℝ =>
      point.1 • unitDirectionPathValue directions point.2) :=
    continuous_fst.smul
      ((unitDirectionPathValue_continuous directions).comp continuous_snd)
  exact (expMapFiber_contMDiff_two (I := I) (M := M) vertex).continuous.comp htangent

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem unitDirectionRadialFan_zero
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (angular : ℝ) :
    unitDirectionRadialFan (I := I) vertex directions (0, angular) = vertex := by
  rw [unitDirectionRadialFan, zero_smul, expMap_zero]

noncomputable def unitDirectionOrbitFan
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (point : ℝ × ℝ) : M :=
  (globalGeodesicOrbit (I := I) (M := M)
    (⟨vertex, unitDirectionPathValue directions point.2⟩ : TangentBundle I M)
    point.1).1

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unitDirectionOrbitFan_continuous
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Continuous (unitDirectionOrbitFan (I := I) vertex directions) := by
  let state : ℝ × ℝ → TangentBundle I M := fun point =>
    ⟨vertex, unitDirectionPathValue directions point.2⟩
  have hstate : Continuous state :=
    (FiberBundle.continuous_totalSpaceMk E (fun x : M => TangentSpace I x) vertex).comp
      ((unitDirectionPathValue_continuous directions).comp continuous_snd)
  have hflow : Continuous (fun point : ℝ × ℝ =>
      globalGeodesicFlow (I := I) (M := M) (state point, point.1)) :=
    globalGeodesicFlow_contMDiff_one.continuous.comp (hstate.prodMk continuous_fst)
  change Continuous (fun point : ℝ × ℝ =>
    (globalGeodesicOrbit (I := I) (M := M)
      (⟨vertex, unitDirectionPathValue directions point.2⟩ : TangentBundle I M)
      point.1).1)
  simpa only [globalGeodesicFlow, state, Function.comp_def] using
    (FiberBundle.continuous_proj E (fun x : M => TangentSpace I x)).comp hflow

noncomputable def scaledUnitDirectionOrbitFan
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (point : ℝ × ℝ) : M :=
  unitDirectionOrbitFan (I := I) vertex directions (scale * point.1, point.2)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitFan_continuous
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Continuous (scaledUnitDirectionOrbitFan (I := I) scale vertex directions) := by
  apply (unitDirectionOrbitFan_continuous
    (I := I) vertex directions).comp
  exact (continuous_const.mul continuous_fst).prodMk continuous_snd

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem scaledUnitDirectionOrbitFan_zero
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (angular : ℝ) :
    scaledUnitDirectionOrbitFan (I := I) scale vertex directions (0, angular) =
      vertex := by
  unfold scaledUnitDirectionOrbitFan unitDirectionOrbitFan
  simp only [mul_zero, globalGeodesicOrbit_initial]

noncomputable def scaledUnitDirectionOrbitGridState
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) : TangentBundle I M :=
  globalGeodesicOrbit (I := I) (M := M)
    (⟨vertex, unitDirectionPathValue directions ((column : ℝ) / count)⟩ :
      TangentBundle I M) (scale * ((row : ℝ) / count))

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem scaledUnitDirectionOrbitGridState_proj
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    (scaledUnitDirectionOrbitGridState (I := I) scale vertex directions
      count row column).1 =
      squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column := rfl

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitGridState_step
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    globalGeodesicOrbit (I := I) (M := M)
        (scaledUnitDirectionOrbitGridState (I := I) scale vertex directions
          count row column)
        (scale * (1 / (count : ℝ))) =
      scaledUnitDirectionOrbitGridState (I := I) scale vertex directions
        count (row + 1) column := by
  unfold scaledUnitDirectionOrbitGridState
  rw [globalGeodesicOrbit_add]
  congr 2
  push_cast
  ring

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitGridState_norm
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    ‖(scaledUnitDirectionOrbitGridState (I := I) scale vertex directions
      count row column).2‖ = 1 := by
  rw [scaledUnitDirectionOrbitGridState, globalGeodesicOrbit_snd_norm]
  exact unitDirectionPathValue_norm directions _

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitFan_first
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    scaledUnitDirectionOrbitFan (I := I) scale vertex directions (1, 0) =
      expMap (I := I) (M := M) vertex (scale • (first : TangentSpace I vertex)) := by
  unfold scaledUnitDirectionOrbitFan unitDirectionOrbitFan
  simp only [mul_one]
  change geodesic (I := I) (M := M) vertex
    (unitDirectionPathValue directions 0) scale = _
  rw [show unitDirectionPathValue directions 0 =
      (first : TangentSpace I vertex) by simp [unitDirectionPathValue],
    ← expMap_smul]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitFan_last
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    scaledUnitDirectionOrbitFan (I := I) scale vertex directions (1, 1) =
      expMap (I := I) (M := M) vertex (scale • (last : TangentSpace I vertex)) := by
  unfold scaledUnitDirectionOrbitFan unitDirectionOrbitFan
  simp only [mul_one]
  change geodesic (I := I) (M := M) vertex
    (unitDirectionPathValue directions 1) scale = _
  rw [show unitDirectionPathValue directions 1 =
      (last : TangentSpace I vertex) by simp [unitDirectionPathValue],
    ← expMap_smul]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitGridState_top_first
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count : ℕ) (hcount : 0 < count) :
    (scaledUnitDirectionOrbitGridState (I := I) scale vertex directions
      count count 0).1 =
      expMap (I := I) (M := M) vertex (scale • (first : TangentSpace I vertex)) := by
  rw [scaledUnitDirectionOrbitGridState_proj]
  unfold squareGridVertex
  rw [Nat.cast_zero, zero_div, div_self (by exact_mod_cast hcount.ne')]
  exact scaledUnitDirectionOrbitFan_first scale vertex directions

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem scaledUnitDirectionOrbitGridState_top_last
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count : ℕ) (hcount : 0 < count) :
    (scaledUnitDirectionOrbitGridState (I := I) scale vertex directions
      count count count).1 =
      expMap (I := I) (M := M) vertex (scale • (last : TangentSpace I vertex)) := by
  rw [scaledUnitDirectionOrbitGridState_proj]
  unfold squareGridVertex
  rw [div_self (by exact_mod_cast hcount.ne')]
  exact scaledUnitDirectionOrbitFan_last scale vertex directions

noncomputable def hingeRadiusPath
    (firstRadius lastRadius parameter : ℝ) : ℝ :=
  (1 - parameter) * firstRadius + parameter * lastRadius

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem hingeRadiusPath_continuous (firstRadius lastRadius : ℝ) :
    Continuous (hingeRadiusPath firstRadius lastRadius) := by
  exact (continuous_const.sub continuous_id).mul continuous_const |>.add
    (continuous_id.mul continuous_const)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
@[simp] theorem hingeRadiusPath_zero (firstRadius lastRadius : ℝ) :
    hingeRadiusPath firstRadius lastRadius 0 = firstRadius := by
  simp [hingeRadiusPath]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
@[simp] theorem hingeRadiusPath_one (firstRadius lastRadius : ℝ) :
    hingeRadiusPath firstRadius lastRadius 1 = lastRadius := by
  simp [hingeRadiusPath]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem hingeRadiusPath_pos
    {firstRadius lastRadius parameter : ℝ}
    (hfirst : 0 < firstRadius) (hlast : 0 < lastRadius)
    (hparameter : parameter ∈ Icc (0 : ℝ) 1) :
    0 < hingeRadiusPath firstRadius lastRadius parameter := by
  rcases le_total firstRadius lastRadius with hle | hle
  · have hlower : firstRadius ≤ hingeRadiusPath firstRadius lastRadius parameter := by
      rw [show hingeRadiusPath firstRadius lastRadius parameter =
          firstRadius + parameter * (lastRadius - firstRadius) by
        unfold hingeRadiusPath
        ring]
      exact le_add_of_nonneg_right
        (mul_nonneg hparameter.1 (sub_nonneg.mpr hle))
    exact hfirst.trans_le hlower
  · have hlower : lastRadius ≤ hingeRadiusPath firstRadius lastRadius parameter := by
      rw [show hingeRadiusPath firstRadius lastRadius parameter =
          lastRadius + (1 - parameter) * (firstRadius - lastRadius) by
        unfold hingeRadiusPath
        ring]
      exact le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr hparameter.2) (sub_nonneg.mpr hle))
    exact hlast.trans_le hlower

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem hingeRadiusPath_le_max
    {firstRadius lastRadius parameter : ℝ}
    (hparameter : parameter ∈ Icc (0 : ℝ) 1) :
    hingeRadiusPath firstRadius lastRadius parameter ≤ max firstRadius lastRadius := by
  rcases le_total firstRadius lastRadius with hle | hle
  · rw [max_eq_right hle]
    rw [show hingeRadiusPath firstRadius lastRadius parameter =
        lastRadius - (1 - parameter) * (lastRadius - firstRadius) by
      unfold hingeRadiusPath
      ring]
    exact sub_le_self _
      (mul_nonneg (sub_nonneg.mpr hparameter.2) (sub_nonneg.mpr hle))
  · rw [max_eq_left hle]
    rw [show hingeRadiusPath firstRadius lastRadius parameter =
        firstRadius - parameter * (firstRadius - lastRadius) by
      unfold hingeRadiusPath
      ring]
    exact sub_le_self _
      (mul_nonneg hparameter.1 (sub_nonneg.mpr hle))

noncomputable def unequalRadiusUnitDirectionOrbitFan
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (point : ℝ × ℝ) : M :=
  unitDirectionOrbitFan (I := I) vertex directions
    (point.1 * hingeRadiusPath firstRadius lastRadius point.2, point.2)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitFan_continuous
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Continuous (unequalRadiusUnitDirectionOrbitFan
      (I := I) firstRadius lastRadius vertex directions) := by
  apply (unitDirectionOrbitFan_continuous
    (I := I) vertex directions).comp
  exact (continuous_fst.mul
    ((hingeRadiusPath_continuous firstRadius lastRadius).comp continuous_snd)).prodMk
      continuous_snd

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem unequalRadiusUnitDirectionOrbitFan_zero
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (angular : ℝ) :
    unequalRadiusUnitDirectionOrbitFan (I := I)
      firstRadius lastRadius vertex directions (0, angular) = vertex := by
  unfold unequalRadiusUnitDirectionOrbitFan unitDirectionOrbitFan
  simp only [zero_mul, globalGeodesicOrbit_initial]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitFan_first
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    unequalRadiusUnitDirectionOrbitFan (I := I)
        firstRadius lastRadius vertex directions (1, 0) =
      expMap (I := I) (M := M) vertex
        (firstRadius • (first : TangentSpace I vertex)) := by
  unfold unequalRadiusUnitDirectionOrbitFan unitDirectionOrbitFan
  simp only [one_mul, hingeRadiusPath_zero]
  change geodesic (I := I) (M := M) vertex
    (unitDirectionPathValue directions 0) firstRadius = _
  rw [show unitDirectionPathValue directions 0 =
      (first : TangentSpace I vertex) by simp [unitDirectionPathValue],
    ← expMap_smul]

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitFan_last
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    unequalRadiusUnitDirectionOrbitFan (I := I)
        firstRadius lastRadius vertex directions (1, 1) =
      expMap (I := I) (M := M) vertex
        (lastRadius • (last : TangentSpace I vertex)) := by
  unfold unequalRadiusUnitDirectionOrbitFan unitDirectionOrbitFan
  simp only [one_mul, hingeRadiusPath_one]
  change geodesic (I := I) (M := M) vertex
    (unitDirectionPathValue directions 1) lastRadius = _
  rw [show unitDirectionPathValue directions 1 =
      (last : TangentSpace I vertex) by simp [unitDirectionPathValue],
    ← expMap_smul]

noncomputable def unequalRadiusUnitDirectionOrbitGridState
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) : TangentBundle I M :=
  globalGeodesicOrbit (I := I) (M := M)
    (⟨vertex, unitDirectionPathValue directions ((column : ℝ) / count)⟩ :
      TangentBundle I M)
    (((row : ℝ) / count) *
      hingeRadiusPath firstRadius lastRadius ((column : ℝ) / count))

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem unequalRadiusUnitDirectionOrbitGridState_proj
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    (unequalRadiusUnitDirectionOrbitGridState (I := I)
      firstRadius lastRadius vertex directions count row column).1 =
      squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        count row column := rfl

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitGridState_step
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    globalGeodesicOrbit (I := I) (M := M)
        (unequalRadiusUnitDirectionOrbitGridState (I := I)
          firstRadius lastRadius vertex directions count row column)
        (hingeRadiusPath firstRadius lastRadius ((column : ℝ) / count) *
          (1 / (count : ℝ))) =
      unequalRadiusUnitDirectionOrbitGridState (I := I)
        firstRadius lastRadius vertex directions count (row + 1) column := by
  unfold unequalRadiusUnitDirectionOrbitGridState
  rw [globalGeodesicOrbit_add]
  congr 2
  push_cast
  ring

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitGridState_norm
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    ‖(unequalRadiusUnitDirectionOrbitGridState (I := I)
      firstRadius lastRadius vertex directions count row column).2‖ = 1 := by
  rw [unequalRadiusUnitDirectionOrbitGridState, globalGeodesicOrbit_snd_norm]
  exact unitDirectionPathValue_norm directions _

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitGridState_top_first
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count : ℕ) (hcount : 0 < count) :
    (unequalRadiusUnitDirectionOrbitGridState (I := I)
      firstRadius lastRadius vertex directions count count 0).1 =
      expMap (I := I) (M := M) vertex
        (firstRadius • (first : TangentSpace I vertex)) := by
  rw [unequalRadiusUnitDirectionOrbitGridState_proj]
  unfold squareGridVertex
  rw [Nat.cast_zero, zero_div, div_self (by exact_mod_cast hcount.ne')]
  exact unequalRadiusUnitDirectionOrbitFan_first
    firstRadius lastRadius vertex directions

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusUnitDirectionOrbitGridState_top_last
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count : ℕ) (hcount : 0 < count) :
    (unequalRadiusUnitDirectionOrbitGridState (I := I)
      firstRadius lastRadius vertex directions count count count).1 =
      expMap (I := I) (M := M) vertex
        (lastRadius • (last : TangentSpace I vertex)) := by
  rw [unequalRadiusUnitDirectionOrbitGridState_proj]
  unfold squareGridVertex
  rw [div_self (by exact_mod_cast hcount.ne')]
  exact unequalRadiusUnitDirectionOrbitFan_last
    firstRadius lastRadius vertex directions

noncomputable def unitDirectionOrbitGridState
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) : TangentBundle I M :=
  globalGeodesicOrbit (I := I) (M := M)
    (⟨vertex, unitDirectionPathValue directions ((column : ℝ) / count)⟩ :
      TangentBundle I M) ((row : ℝ) / count)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem unitDirectionOrbitGridState_proj
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    (unitDirectionOrbitGridState (I := I) vertex directions count row column).1 =
      squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column := rfl

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unitDirectionOrbitGridState_step
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    globalGeodesicOrbit (I := I) (M := M)
        (unitDirectionOrbitGridState (I := I) vertex directions count row column)
        (1 / (count : ℝ)) =
      unitDirectionOrbitGridState (I := I) vertex directions count (row + 1) column := by
  unfold unitDirectionOrbitGridState
  rw [globalGeodesicOrbit_add]
  congr 2
  push_cast
  ring

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unitDirectionOrbitGridState_norm
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    ‖(unitDirectionOrbitGridState (I := I) vertex directions count row column).2‖ =
      1 := by
  rw [unitDirectionOrbitGridState, globalGeodesicOrbit_snd_norm]
  exact unitDirectionPathValue_norm directions _

set_option maxHeartbeats 2000000 in
theorem exists_uniformPuncturedSquareMesh_with_step_bound
    {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X]
    (fan : ℝ × ℝ → X) (hfan : Continuous fan)
    (bound stepBound : ℝ) (hbound : 0 < bound) (hstepBound : 0 < stepBound) :
    ∃ mesh : UniformPuncturedSquareMesh fan bound,
      1 / (mesh.count : ℝ) < stepBound := by
  obtain ⟨delta, hdelta, hcover⟩ :=
    exists_uniform_bounded_punctured_ball_cover (X := X) bound hbound
  let augmented : ℝ × ℝ → X × (ℝ × ℝ) := fun point => (fan point, point)
  have haugmented : Continuous augmented := hfan.prodMk continuous_id
  obtain ⟨count, hcount, hgrid⟩ := exists_uniform_square_grid_control
    augmented haugmented (lt_min hdelta hstepBound)
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcount
  have hinverse : 1 / (count : ℝ) < stepBound := by
    have hcontrol := (hgrid 0 0 hcount hcount).1
    dsimp only [augmented] at hcontrol
    rw [Prod.dist_eq, max_lt_iff] at hcontrol
    have hparameter := hcontrol.2
    rw [Prod.dist_eq, max_lt_iff] at hparameter
    have hradial := hparameter.1
    simp only [Nat.cast_zero, zero_div, Nat.cast_one, zero_add, Real.dist_eq,
      zero_sub, abs_neg, abs_of_pos (one_div_pos.mpr hcountReal)] at hradial
    exact hradial.trans_le (min_le_right delta stepBound)
  let base : ℕ → ℕ → X := fun row column =>
    fan ((row : ℝ) / count, (column : ℝ) / count)
  let center : ℕ → ℕ → X := fun row column =>
    Classical.choose (hcover (base row column))
  have hcenter : ∀ row column,
      Metric.ball (base row column) delta ⊆
        Metric.ball (center row column) bound \ {center row column} := by
    intro row column
    exact Classical.choose_spec (hcover (base row column))
  have hfanGrid : ∀ row column : ℕ, row < count → column < count →
      dist (fan ((row : ℝ) / count, (column : ℝ) / count))
          (fan (((row + 1 : ℕ) : ℝ) / count, (column : ℝ) / count)) < delta ∧
      dist (fan ((row : ℝ) / count, (column : ℝ) / count))
          (fan ((row : ℝ) / count, ((column + 1 : ℕ) : ℝ) / count)) < delta ∧
      dist (fan ((row : ℝ) / count, (column : ℝ) / count))
          (fan (((row + 1 : ℕ) : ℝ) / count,
            ((column + 1 : ℕ) : ℝ) / count)) < delta := by
    intro row column hrow hcolumn
    obtain ⟨hright, hup, hdiagonal⟩ := hgrid row column hrow hcolumn
    change dist (augmented _) (augmented _) < _ at hright
    change dist (augmented _) (augmented _) < _ at hup
    change dist (augmented _) (augmented _) < _ at hdiagonal
    rw [Prod.dist_eq, max_lt_iff] at hright hup hdiagonal
    exact ⟨hright.1.trans_le (min_le_left delta stepBound),
      hup.1.trans_le (min_le_left delta stepBound),
      hdiagonal.1.trans_le (min_le_left delta stepBound)⟩
  refine ⟨{
    count := count
    count_pos := hcount
    center := center
    lowerLeft := ?_
    lowerRight := ?_
    upperLeft := ?_
    upperRight := ?_ }, hinverse⟩
  · intro row column _ _
    apply hcenter row column
    rw [Metric.mem_ball, dist_self]
    exact hdelta
  · intro row column hrow hcolumn
    apply hcenter row column
    rw [Metric.mem_ball]
    simpa only [base, dist_comm] using (hfanGrid row column hrow hcolumn).1
  · intro row column hrow hcolumn
    apply hcenter row column
    rw [Metric.mem_ball]
    simpa only [base, dist_comm] using (hfanGrid row column hrow hcolumn).2.1
  · intro row column hrow hcolumn
    apply hcenter row column
    rw [Metric.mem_ball]
    simpa only [base, dist_comm] using (hfanGrid row column hrow hcolumn).2.2

structure StraightRadialGridCertificate
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) where
  pair : StraightMinimizingGeodesicEdgePair (I := I)
    (unitDirectionOrbitGridState (I := I)
      vertex directions count row column).1
    (globalGeodesicOrbit (I := I) (M := M)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column) (1 / (count : ℝ))).1
    (globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M)
        (unitDirectionOrbitGridState (I := I)
          vertex directions count row column) (1 / (count : ℝ)))
      (1 / (count : ℝ))).1
  whole : CoherentMinimizingGeodesicEdge (I := I)
    (unitDirectionOrbitGridState (I := I)
      vertex directions count row column).1
    (globalGeodesicOrbit (I := I) (M := M)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column) (2 * (1 / (count : ℝ)))).1
  whole_forward : whole.forward = (2 * (1 / (count : ℝ))) •
    (unitDirectionOrbitGridState (I := I)
      vertex directions count row column).2
  middle_grid : globalGeodesicOrbit (I := I) (M := M)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column) (1 / (count : ℝ)) =
    unitDirectionOrbitGridState (I := I)
      vertex directions count (row + 1) column
  last_grid : globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M)
        (unitDirectionOrbitGridState (I := I)
          vertex directions count row column) (1 / (count : ℝ)))
      (1 / (count : ℝ)) =
    unitDirectionOrbitGridState (I := I)
      vertex directions count (row + 2) column
  whole_grid : globalGeodesicOrbit (I := I) (M := M)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column) (2 * (1 / (count : ℝ))) =
    unitDirectionOrbitGridState (I := I)
      vertex directions count (row + 2) column
  first_distance : dist
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 1) column) = 1 / (count : ℝ)
  second_distance : dist
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 2) column) = 1 / (count : ℝ)
  whole_distance : dist
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 2) column) = 2 * (1 / (count : ℝ))

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def StraightRadialGridCertificate.toGridPair
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : StraightRadialGridCertificate (I := I)
      vertex directions count row column) :
    StraightMinimizingGeodesicEdgePair (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 2) column) := by
  have hmiddle := congrArg Bundle.TotalSpace.proj certificate.middle_grid
  have hlast := congrArg Bundle.TotalSpace.proj certificate.last_grid
  let transportedMiddle : StraightMinimizingGeodesicEdgePair (I := I)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column).1
      (unitDirectionOrbitGridState (I := I)
        vertex directions count (row + 1) column).1
      (globalGeodesicOrbit (I := I) (M := M)
        (globalGeodesicOrbit (I := I) (M := M)
          (unitDirectionOrbitGridState (I := I)
            vertex directions count row column) (1 / (count : ℝ)))
        (1 / (count : ℝ))).1 := hmiddle ▸ certificate.pair
  let transportedLast : StraightMinimizingGeodesicEdgePair (I := I)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column).1
      (unitDirectionOrbitGridState (I := I)
        vertex directions count (row + 1) column).1
      (unitDirectionOrbitGridState (I := I)
        vertex directions count (row + 2) column).1 := hlast ▸ transportedMiddle
  simpa only [unitDirectionOrbitGridState_proj] using transportedLast

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def StraightRadialGridCertificate.toGridWhole
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : StraightRadialGridCertificate (I := I)
      vertex directions count row column) :
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 2) column) := by
  have hlast := congrArg Bundle.TotalSpace.proj certificate.whole_grid
  let transported : CoherentMinimizingGeodesicEdge (I := I)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column).1
      (unitDirectionOrbitGridState (I := I)
        vertex directions count (row + 2) column).1 := hlast ▸ certificate.whole
  simpa only [unitDirectionOrbitGridState_proj] using transported

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def StraightRadialGridCertificate.radialDirection
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (_certificate : StraightRadialGridCertificate (I := I)
      vertex directions count row column) :
    TangentSpace I
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column) :=
  (unitDirectionOrbitGridState (I := I)
    vertex directions count row column).2

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem StraightRadialGridCertificate.radialDirection_norm
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : StraightRadialGridCertificate (I := I)
      vertex directions count row column) :
    ‖certificate.radialDirection‖ = 1 := by
  exact unitDirectionOrbitGridState_norm vertex directions count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem StraightRadialGridCertificate.radialDirection_first_endpoint
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : StraightRadialGridCertificate (I := I)
      vertex directions count row column) :
    expMap (I := I) (M := M)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column)
      ((dist
        (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
          count row column)
        (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
          count (row + 1) column)) • certificate.radialDirection) =
      squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 1) column := by
  rw [certificate.first_distance]
  change expMap (I := I) (M := M)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column).1
      ((1 / (count : ℝ)) •
        (unitDirectionOrbitGridState (I := I)
          vertex directions count row column).2) = _
  rw [expMap_smul]
  exact congrArg Bundle.TotalSpace.proj certificate.middle_grid

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem StraightRadialGridCertificate.radialDirection_whole_endpoint
    {vertex : M} {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : StraightRadialGridCertificate (I := I)
      vertex directions count row column) :
    expMap (I := I) (M := M)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count row column)
      ((dist
        (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
          count row column)
        (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
          count (row + 2) column)) • certificate.radialDirection) =
      squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        count (row + 2) column := by
  rw [certificate.whole_distance]
  change expMap (I := I) (M := M)
      (unitDirectionOrbitGridState (I := I)
        vertex directions count row column).1
      ((2 * (1 / (count : ℝ))) •
        (unitDirectionOrbitGridState (I := I)
          vertex directions count row column).2) = _
  rw [expMap_smul]
  exact congrArg Bundle.TotalSpace.proj certificate.whole_grid

set_option maxHeartbeats 4000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_straightRadialGridCertificate
    (radius : ℝ)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last)
    (count row column : ℕ) (hcount : 0 < count)
    (hdoubleLength : 2 * (1 / (count : ℝ)) < radius) :
    Nonempty (StraightRadialGridCertificate (I := I)
      vertex directions count row column) := by
  let initial := unitDirectionOrbitGridState (I := I)
    vertex directions count row column
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcount
  have hduration : 0 < 1 / (count : ℝ) := one_div_pos.mpr hcountReal
  have hspeed : 0 < ‖initial.2‖ := by
    rw [show ‖initial.2‖ = 1 by
      exact unitDirectionOrbitGridState_norm vertex directions count row column]
    norm_num
  have hlength : (2 * (1 / (count : ℝ))) * ‖initial.2‖ < radius := by
    rw [show ‖initial.2‖ = 1 by
      exact unitDirectionOrbitGridState_norm vertex directions count row column,
      mul_one]
    exact hdoubleLength
  let pair := Classical.choice
    (exists_straightMinimizingGeodesicEdgePair_of_short_orbit
      (I := I) radius hcut initial (1 / (count : ℝ)) hduration hspeed hlength)
  obtain ⟨whole, hwholeForward, _⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_short_orbit
      (I := I) radius hcut initial (2 * (1 / (count : ℝ)))
        (by positivity) hspeed hlength
  have hmiddle := unitDirectionOrbitGridState_step
    (I := I) vertex directions count row column
  change globalGeodesicOrbit (I := I) (M := M) initial (1 / (count : ℝ)) =
      unitDirectionOrbitGridState (I := I)
        vertex directions count (row + 1) column at hmiddle
  have hlast : globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial (1 / (count : ℝ)))
      (1 / (count : ℝ)) =
    unitDirectionOrbitGridState (I := I)
      vertex directions count (row + 2) column := by
    calc
      globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) initial (1 / (count : ℝ)))
          (1 / (count : ℝ)) =
        globalGeodesicOrbit (I := I) (M := M)
          (unitDirectionOrbitGridState (I := I)
            vertex directions count (row + 1) column) (1 / (count : ℝ)) :=
        congrArg (fun state => globalGeodesicOrbit (I := I) (M := M)
          state (1 / (count : ℝ))) hmiddle
      _ = unitDirectionOrbitGridState (I := I)
          vertex directions count ((row + 1) + 1) column :=
        unitDirectionOrbitGridState_step
          (I := I) vertex directions count (row + 1) column
      _ = unitDirectionOrbitGridState (I := I)
          vertex directions count (row + 2) column := by congr
  have hwholeGrid : globalGeodesicOrbit (I := I) (M := M) initial
      (2 * (1 / (count : ℝ))) =
    unitDirectionOrbitGridState (I := I)
      vertex directions count (row + 2) column := by
    calc
      globalGeodesicOrbit (I := I) (M := M) initial
          (2 * (1 / (count : ℝ))) =
        globalGeodesicOrbit (I := I) (M := M) initial
          ((1 / (count : ℝ)) + (1 / (count : ℝ))) := by congr 2; ring
      _ = globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) initial (1 / (count : ℝ)))
          (1 / (count : ℝ)) :=
        (globalGeodesicOrbit_add (I := I) (M := M) initial
          (1 / (count : ℝ)) (1 / (count : ℝ))).symm
      _ = unitDirectionOrbitGridState (I := I)
          vertex directions count (row + 2) column := hlast
  have hinitialNorm : ‖initial.2‖ = 1 :=
    unitDirectionOrbitGridState_norm vertex directions count row column
  have hwholeDistance : dist initial.1
      (globalGeodesicOrbit (I := I) (M := M) initial
        (2 * (1 / (count : ℝ)))).1 = 2 * (1 / (count : ℝ)) := by
    rw [← whole.forward_norm, hwholeForward, norm_smul, hinitialNorm, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * (1 / (count : ℝ)))]
  have hfirstUpper : dist initial.1
      (globalGeodesicOrbit (I := I) (M := M) initial
        (1 / (count : ℝ))).1 ≤ 1 / (count : ℝ) := by
    exact dist_geodesic_le_time (I := I) (M := M)
      initial.1 initial.2 hinitialNorm hduration.le
  let middle := globalGeodesicOrbit (I := I) (M := M)
    initial (1 / (count : ℝ))
  have hmiddleNorm : ‖middle.2‖ = 1 :=
    (globalGeodesicOrbit_snd_norm (I := I) (M := M)
      initial (1 / (count : ℝ))).trans hinitialNorm
  have hsecondUpper : dist middle.1
      (globalGeodesicOrbit (I := I) (M := M)
        middle (1 / (count : ℝ))).1 ≤ 1 / (count : ℝ) := by
    exact dist_geodesic_le_time (I := I) (M := M)
      middle.1 middle.2 hmiddleNorm hduration.le
  have hend : (globalGeodesicOrbit (I := I) (M := M)
      middle (1 / (count : ℝ))).1 =
    (globalGeodesicOrbit (I := I) (M := M)
      initial (2 * (1 / (count : ℝ)))).1 := by
    exact congrArg Bundle.TotalSpace.proj (hlast.trans hwholeGrid.symm)
  have hsum := pair.distance_add
  change dist initial.1
      (globalGeodesicOrbit (I := I) (M := M)
        middle (1 / (count : ℝ))).1 =
    dist initial.1 middle.1 +
      dist middle.1 (globalGeodesicOrbit (I := I) (M := M)
        middle (1 / (count : ℝ))).1 at hsum
  rw [hend, hwholeDistance] at hsum
  have hsecondUpperWhole := hsecondUpper
  rw [hend] at hsecondUpperWhole
  have hfirstDistance : dist initial.1 middle.1 = 1 / (count : ℝ) := by
    nlinarith [hfirstUpper, hsecondUpperWhole,
      (dist_nonneg : 0 ≤ dist initial.1 middle.1),
      (dist_nonneg : 0 ≤ dist middle.1
        (globalGeodesicOrbit (I := I) (M := M)
          initial (2 * (1 / (count : ℝ)))).1)]
  have hsecondDistance : dist middle.1
      (globalGeodesicOrbit (I := I) (M := M)
        middle (1 / (count : ℝ))).1 = 1 / (count : ℝ) := by
    rw [hend]
    nlinarith [hfirstUpper, hsecondUpperWhole,
      (dist_nonneg : 0 ≤ dist initial.1 middle.1),
      (dist_nonneg : 0 ≤ dist middle.1
        (globalGeodesicOrbit (I := I) (M := M)
          initial (2 * (1 / (count : ℝ)))).1)]
  have hfirstGrid := hfirstDistance
  have hsecondGrid := hsecondDistance
  have hwholeGridDistance := hwholeDistance
  dsimp only [middle] at hfirstGrid hsecondGrid
  rw [hmiddle] at hfirstGrid
  rw [hmiddle] at hsecondGrid
  rw [unitDirectionOrbitGridState_step
    (I := I) vertex directions count (row + 1) column] at hsecondGrid
  rw [hwholeGrid] at hwholeGridDistance
  exact ⟨{
    pair := pair
    whole := whole
    whole_forward := hwholeForward
    middle_grid := hmiddle
    last_grid := hlast
    whole_grid := hwholeGrid
    first_distance := by
      simpa only [initial, unitDirectionOrbitGridState_proj] using hfirstGrid
    second_distance := by
      simpa only [unitDirectionOrbitGridState_proj] using hsecondGrid
    whole_distance := by
      simpa only [initial, unitDirectionOrbitGridState_proj] using
        hwholeGridDistance }⟩

structure ScaledStraightRadialGridCertificate
    (scale : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) where
  pair : StraightMinimizingGeodesicEdgePair (I := I)
    (scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count row column).1
    (globalGeodesicOrbit (I := I) (M := M)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column)
      (scale * (1 / (count : ℝ)))).1
    (globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M)
        (scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count row column)
        (scale * (1 / (count : ℝ))))
      (scale * (1 / (count : ℝ)))).1
  whole : CoherentMinimizingGeodesicEdge (I := I)
    (scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count row column).1
    (globalGeodesicOrbit (I := I) (M := M)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column)
      (2 * (scale * (1 / (count : ℝ))))).1
  whole_forward : whole.forward = (2 * (scale * (1 / (count : ℝ)))) •
    (scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count row column).2
  middle_grid : globalGeodesicOrbit (I := I) (M := M)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column)
      (scale * (1 / (count : ℝ))) =
    scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count (row + 1) column
  last_grid : globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M)
        (scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count row column)
        (scale * (1 / (count : ℝ))))
      (scale * (1 / (count : ℝ))) =
    scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count (row + 2) column
  whole_grid : globalGeodesicOrbit (I := I) (M := M)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column)
      (2 * (scale * (1 / (count : ℝ)))) =
    scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count (row + 2) column
  first_distance : dist
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 1) column) = scale * (1 / (count : ℝ))
  second_distance : dist
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 1) column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 2) column) = scale * (1 / (count : ℝ))
  whole_distance : dist
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 2) column) = 2 * (scale * (1 / (count : ℝ)))

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] in
theorem exists_scaledStraightRadialGridCertificate
    (radius : ℝ)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (scale : ℝ) (hscale : 0 < scale)
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last)
    (count row column : ℕ) (hcount : 0 < count)
    (hdoubleLength : 2 * (scale * (1 / (count : ℝ))) < radius) :
    Nonempty (ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) := by
  let duration := scale * (1 / (count : ℝ))
  let initial := scaledUnitDirectionOrbitGridState (I := I)
    scale vertex directions count row column
  have hcountReal : (0 : ℝ) < count := by exact_mod_cast hcount
  have hduration : 0 < duration := by
    dsimp only [duration]
    exact mul_pos hscale (one_div_pos.mpr hcountReal)
  have hinitialNorm : ‖initial.2‖ = 1 :=
    scaledUnitDirectionOrbitGridState_norm
      scale vertex directions count row column
  have hspeed : 0 < ‖initial.2‖ := hinitialNorm.symm ▸ zero_lt_one
  have hlength : (2 * duration) * ‖initial.2‖ < radius := by
    rw [hinitialNorm, mul_one]
    exact hdoubleLength
  let pair := Classical.choice
    (exists_straightMinimizingGeodesicEdgePair_of_short_orbit
      (I := I) radius hcut initial duration hduration hspeed hlength)
  obtain ⟨whole, hwholeForward, _⟩ :=
    exists_coherentMinimizingGeodesicEdge_of_short_orbit
      (I := I) radius hcut initial (2 * duration)
        (by positivity) hspeed hlength
  have hmiddle := scaledUnitDirectionOrbitGridState_step
    (I := I) scale vertex directions count row column
  change globalGeodesicOrbit (I := I) (M := M) initial duration =
      scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count (row + 1) column at hmiddle
  have hlast : globalGeodesicOrbit (I := I) (M := M)
      (globalGeodesicOrbit (I := I) (M := M) initial duration) duration =
    scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count (row + 2) column := by
    calc
      globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) initial duration) duration =
        globalGeodesicOrbit (I := I) (M := M)
          (scaledUnitDirectionOrbitGridState (I := I)
            scale vertex directions count (row + 1) column) duration :=
        congrArg (fun state => globalGeodesicOrbit (I := I) (M := M)
          state duration) hmiddle
      _ = scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count ((row + 1) + 1) column :=
        scaledUnitDirectionOrbitGridState_step
          (I := I) scale vertex directions count (row + 1) column
      _ = scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count (row + 2) column := by congr
  have hwholeGrid : globalGeodesicOrbit (I := I) (M := M) initial
      (2 * duration) =
    scaledUnitDirectionOrbitGridState (I := I)
      scale vertex directions count (row + 2) column := by
    calc
      globalGeodesicOrbit (I := I) (M := M) initial (2 * duration) =
        globalGeodesicOrbit (I := I) (M := M) initial
          (duration + duration) := by congr 2; ring
      _ = globalGeodesicOrbit (I := I) (M := M)
          (globalGeodesicOrbit (I := I) (M := M) initial duration) duration :=
        (globalGeodesicOrbit_add (I := I) (M := M)
          initial duration duration).symm
      _ = scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count (row + 2) column := hlast
  have hwholeDistance : dist initial.1
      (globalGeodesicOrbit (I := I) (M := M) initial (2 * duration)).1 =
      2 * duration := by
    rw [← whole.forward_norm, hwholeForward, norm_smul, hinitialNorm, mul_one,
      Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * duration)]
  have hfirstUpper : dist initial.1
      (globalGeodesicOrbit (I := I) (M := M) initial duration).1 ≤ duration :=
    dist_geodesic_le_time (I := I) (M := M)
      initial.1 initial.2 hinitialNorm hduration.le
  let middle := globalGeodesicOrbit (I := I) (M := M) initial duration
  have hmiddleNorm : ‖middle.2‖ = 1 :=
    (globalGeodesicOrbit_snd_norm (I := I) (M := M)
      initial duration).trans hinitialNorm
  have hsecondUpper : dist middle.1
      (globalGeodesicOrbit (I := I) (M := M) middle duration).1 ≤ duration :=
    dist_geodesic_le_time (I := I) (M := M)
      middle.1 middle.2 hmiddleNorm hduration.le
  have hend : (globalGeodesicOrbit (I := I) (M := M) middle duration).1 =
      (globalGeodesicOrbit (I := I) (M := M) initial (2 * duration)).1 := by
    exact congrArg Bundle.TotalSpace.proj (hlast.trans hwholeGrid.symm)
  have hsum := pair.distance_add
  change dist initial.1
      (globalGeodesicOrbit (I := I) (M := M) middle duration).1 =
    dist initial.1 middle.1 +
      dist middle.1
        (globalGeodesicOrbit (I := I) (M := M) middle duration).1 at hsum
  rw [hend, hwholeDistance] at hsum
  have hsecondUpperWhole := hsecondUpper
  rw [hend] at hsecondUpperWhole
  have hfirstDistance : dist initial.1 middle.1 = duration := by
    nlinarith [hfirstUpper, hsecondUpperWhole,
      (dist_nonneg : 0 ≤ dist initial.1 middle.1),
      (dist_nonneg : 0 ≤ dist middle.1
        (globalGeodesicOrbit (I := I) (M := M) initial (2 * duration)).1)]
  have hsecondDistance : dist middle.1
      (globalGeodesicOrbit (I := I) (M := M) middle duration).1 = duration := by
    rw [hend]
    nlinarith [hfirstUpper, hsecondUpperWhole,
      (dist_nonneg : 0 ≤ dist initial.1 middle.1),
      (dist_nonneg : 0 ≤ dist middle.1
        (globalGeodesicOrbit (I := I) (M := M) initial (2 * duration)).1)]
  have hfirstGrid := hfirstDistance
  have hsecondGrid := hsecondDistance
  have hwholeGridDistance := hwholeDistance
  dsimp only [middle] at hfirstGrid hsecondGrid
  rw [hmiddle] at hfirstGrid hsecondGrid
  rw [scaledUnitDirectionOrbitGridState_step
    (I := I) scale vertex directions count (row + 1) column] at hsecondGrid
  rw [hwholeGrid] at hwholeGridDistance
  exact ⟨{
    pair := pair
    whole := whole
    whole_forward := hwholeForward
    middle_grid := hmiddle
    last_grid := hlast
    whole_grid := hwholeGrid
    first_distance := by
      simpa only [duration, initial,
        scaledUnitDirectionOrbitGridState_proj] using hfirstGrid
    second_distance := by
      simpa only [duration,
        scaledUnitDirectionOrbitGridState_proj] using hsecondGrid
    whole_distance := by
      simpa only [duration, initial,
        scaledUnitDirectionOrbitGridState_proj] using hwholeGridDistance }⟩

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledStraightRadialGridCertificate.toGridPair
    {scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) :
    StraightMinimizingGeodesicEdgePair (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 1) column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 2) column) := by
  have hmiddle := congrArg Bundle.TotalSpace.proj certificate.middle_grid
  have hlast := congrArg Bundle.TotalSpace.proj certificate.last_grid
  let transportedMiddle : StraightMinimizingGeodesicEdgePair (I := I)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column).1
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count (row + 1) column).1
      (globalGeodesicOrbit (I := I) (M := M)
        (globalGeodesicOrbit (I := I) (M := M)
          (scaledUnitDirectionOrbitGridState (I := I)
            scale vertex directions count row column)
          (scale * (1 / (count : ℝ))))
        (scale * (1 / (count : ℝ)))).1 := hmiddle ▸ certificate.pair
  let transportedLast : StraightMinimizingGeodesicEdgePair (I := I)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column).1
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count (row + 1) column).1
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count (row + 2) column).1 :=
    hlast ▸ transportedMiddle
  simpa only [scaledUnitDirectionOrbitGridState_proj] using transportedLast

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledStraightRadialGridCertificate.toGridWhole
    {scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) :
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 2) column) := by
  have hlast := congrArg Bundle.TotalSpace.proj certificate.whole_grid
  let transported : CoherentMinimizingGeodesicEdge (I := I)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column).1
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count (row + 2) column).1 :=
    hlast ▸ certificate.whole
  simpa only [scaledUnitDirectionOrbitGridState_proj] using transported

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledStraightRadialGridCertificate.radialDirection
    {scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (_certificate : ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) :
    TangentSpace I
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column) :=
  (scaledUnitDirectionOrbitGridState (I := I)
    scale vertex directions count row column).2

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem ScaledStraightRadialGridCertificate.radialDirection_norm
    {scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) :
    ‖certificate.radialDirection‖ = 1 :=
  scaledUnitDirectionOrbitGridState_norm
    scale vertex directions count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem ScaledStraightRadialGridCertificate.radialDirection_first_endpoint
    {scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) :
    expMap (I := I) (M := M)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column)
      ((dist
        (squareGridVertex
          (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
          count row column)
        (squareGridVertex
          (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
          count (row + 1) column)) • certificate.radialDirection) =
      squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 1) column := by
  rw [certificate.first_distance]
  change expMap (I := I) (M := M)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column).1
      ((scale * (1 / (count : ℝ))) •
        (scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count row column).2) = _
  rw [expMap_smul]
  exact congrArg Bundle.TotalSpace.proj certificate.middle_grid

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem ScaledStraightRadialGridCertificate.radialDirection_whole_endpoint
    {scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last} {count row column : ℕ}
    (certificate : ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions count row column) :
    expMap (I := I) (M := M)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count row column)
      ((dist
        (squareGridVertex
          (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
          count row column)
        (squareGridVertex
          (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
          count (row + 2) column)) • certificate.radialDirection) =
      squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        count (row + 2) column := by
  rw [certificate.whole_distance]
  change expMap (I := I) (M := M)
      (scaledUnitDirectionOrbitGridState (I := I)
        scale vertex directions count row column).1
      ((2 * (scale * (1 / (count : ℝ)))) •
        (scaledUnitDirectionOrbitGridState (I := I)
          scale vertex directions count row column).2) = _
  rw [expMap_smul]
  exact congrArg Bundle.TotalSpace.proj certificate.whole_grid

structure AlignedUnitDirectionOrbitFanMesh
    (radius bound : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) where
  shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
    (unitDirectionOrbitFan (I := I) vertex directions)
  inverse_count_lt_radius_half :
    1 / (shared.mesh.count : ℝ) < radius / 2
  inverse_count_lt_half : 1 / (shared.mesh.count : ℝ) < 1 / 2
  antiDiagonalEdge : ∀ row column,
    row < shared.mesh.count → column < shared.mesh.count →
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        shared.mesh.count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        shared.mesh.count row (column + 1))
  straight : ∀ row column,
    row + 1 < shared.mesh.count → column ≤ shared.mesh.count →
    StraightRadialGridCertificate (I := I)
      vertex directions shared.mesh.count row column

noncomputable def AlignedUnitDirectionOrbitFanMesh.gridPoint
    {radius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I)
      radius bound vertex directions) (row column : ℕ) : M :=
  squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
    aligned.shared.mesh.count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def AlignedUnitDirectionOrbitFanMesh.radialDiamondPair
    {radius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I)
      radius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    StraightMinimizingGeodesicEdgePair (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 2) column) :=
  (aligned.straight row column hrow hcolumn).toGridPair

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def AlignedUnitDirectionOrbitFanMesh.alphaTriangle
    {radius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I)
      radius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) (column + 1)) where
  firstSecond := (aligned.radialDiamondPair row column hrow hcolumn.le).firstMiddle.reverse
  secondThird := aligned.shared.diagonalEdge row column (by omega) hcolumn
  thirdFirst := (aligned.shared.columnStepEdge (row + 1) column hrow.le hcolumn).reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def AlignedUnitDirectionOrbitFanMesh.betaTriangle
    {radius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I)
      radius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 2) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) (column + 1)) where
  firstSecond := (aligned.radialDiamondPair row column hrow hcolumn.le).middleLast
  secondThird := aligned.antiDiagonalEdge (row + 1) column hrow hcolumn
  thirdFirst := (aligned.shared.columnStepEdge (row + 1) column hrow.le hcolumn).reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def AlignedUnitDirectionOrbitFanMesh.gammaTriangle
    {radius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I)
      radius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        aligned.shared.mesh.count (row + 1) (column + 1)) where
  firstSecond := (aligned.radialDiamondPair row column hrow hcolumn.le).firstMiddle
  secondThird := aligned.shared.columnStepEdge (row + 1) column hrow.le hcolumn
  thirdFirst := (aligned.shared.diagonalEdge row column (by omega) hcolumn).reverse

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] in
theorem exists_alignedUnitDirectionOrbitFanMesh
    [ConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (radius : ℝ) (hradius : 0 < radius)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (bound : ℝ) (hbound : 0 < bound)
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Nonempty (AlignedUnitDirectionOrbitFanMesh (I := I)
      radius bound vertex directions) := by
  letI : PerfectSpace M :=
    perfectSpace_of_connected_positive_manifold_finrank (I := I) (by omega)
  let stepBound := min (radius / 2) (1 / 2)
  have hstepBound : 0 < stepBound := by
    dsimp only [stepBound]
    exact lt_min (half_pos hradius) (by norm_num)
  obtain ⟨mesh, hinverse⟩ :=
    exists_uniformPuncturedSquareMesh_with_step_bound
      (unitDirectionOrbitFan (I := I) vertex directions)
      (unitDirectionOrbitFan_continuous (I := I) vertex directions)
      bound stepBound hbound hstepBound
  let rowStepEdge := fun row column (_ : row < mesh.count)
      (_ : column ≤ mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        mesh.count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        mesh.count (row + 1) column))
  let columnStepEdge := fun row column (_ : row ≤ mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        mesh.count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        mesh.count row (column + 1)))
  let diagonalEdge := fun row column (_ : row < mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        mesh.count row column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        mesh.count (row + 1) (column + 1)))
  let shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
      (unitDirectionOrbitFan (I := I) vertex directions) := {
    mesh := mesh
    rowStepEdge := rowStepEdge
    columnStepEdge := columnStepEdge
    diagonalEdge := diagonalEdge }
  have hinverseRadius : 1 / (shared.mesh.count : ℝ) < radius / 2 := by
    exact hinverse.trans_le (min_le_left (radius / 2) (1 / 2))
  have hinverseHalf : 1 / (shared.mesh.count : ℝ) < 1 / 2 := by
    exact hinverse.trans_le (min_le_right (radius / 2) (1 / 2))
  let antiDiagonalEdge := fun row column (_ : row < shared.mesh.count)
      (_ : column < shared.mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        shared.mesh.count (row + 1) column)
      (squareGridVertex (unitDirectionOrbitFan (I := I) vertex directions)
        shared.mesh.count row (column + 1)))
  let straight := fun row column (_ : row + 1 < shared.mesh.count)
      (_ : column ≤ shared.mesh.count) => Classical.choice
    (exists_straightRadialGridCertificate (I := I) radius hcut
      vertex directions shared.mesh.count row column shared.mesh.count_pos
      (by nlinarith : 2 * (1 / (shared.mesh.count : ℝ)) < radius))
  exact ⟨{
    shared := shared
    inverse_count_lt_radius_half := hinverseRadius
    inverse_count_lt_half := hinverseHalf
    antiDiagonalEdge := antiDiagonalEdge
    straight := straight }⟩

structure ScaledAlignedUnitDirectionOrbitFanMesh
    (radius scale bound : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) where
  shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
    (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
  scaled_inverse_count_lt_radius_half :
    scale * (1 / (shared.mesh.count : ℝ)) < radius / 2
  inverse_count_lt_half : 1 / (shared.mesh.count : ℝ) < 1 / 2
  antiDiagonalEdge : ∀ row column,
    row < shared.mesh.count → column < shared.mesh.count →
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        shared.mesh.count (row + 1) column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        shared.mesh.count row (column + 1))
  straight : ∀ row column,
    row + 1 < shared.mesh.count → column ≤ shared.mesh.count →
    ScaledStraightRadialGridCertificate (I := I)
      scale vertex directions shared.mesh.count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledAlignedUnitDirectionOrbitFanMesh.gridPoint
    {radius scale bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale bound vertex directions) (row column : ℕ) : M :=
  squareGridVertex
    (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
    aligned.shared.mesh.count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledAlignedUnitDirectionOrbitFanMesh.radialDiamondPair
    {radius scale bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    StraightMinimizingGeodesicEdgePair (I := I)
      (aligned.gridPoint row column)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint (row + 2) column) :=
  (aligned.straight row column hrow hcolumn).toGridPair

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledAlignedUnitDirectionOrbitFanMesh.alphaTriangle
    {radius scale bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint row column)
      (aligned.gridPoint (row + 1) (column + 1)) where
  firstSecond := (aligned.radialDiamondPair row column hrow hcolumn.le).firstMiddle.reverse
  secondThird := aligned.shared.diagonalEdge row column (by omega) hcolumn
  thirdFirst := (aligned.shared.columnStepEdge
    (row + 1) column hrow.le hcolumn).reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledAlignedUnitDirectionOrbitFanMesh.betaTriangle
    {radius scale bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint (row + 2) column)
      (aligned.gridPoint (row + 1) (column + 1)) where
  firstSecond := (aligned.radialDiamondPair row column hrow hcolumn.le).middleLast
  secondThird := aligned.antiDiagonalEdge (row + 1) column hrow hcolumn
  thirdFirst := (aligned.shared.columnStepEdge
    (row + 1) column hrow.le hcolumn).reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ScaledAlignedUnitDirectionOrbitFanMesh.gammaTriangle
    {radius scale bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (aligned.gridPoint row column)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint (row + 1) (column + 1)) where
  firstSecond := (aligned.radialDiamondPair row column hrow hcolumn.le).firstMiddle
  secondThird := aligned.shared.columnStepEdge
    (row + 1) column hrow.le hcolumn
  thirdFirst := (aligned.shared.diagonalEdge row column (by omega) hcolumn).reverse

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] in
theorem exists_scaledAlignedUnitDirectionOrbitFanMesh
    [ConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (radius : ℝ) (hradius : 0 < radius)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (scale : ℝ) (hscale : 0 < scale)
    (bound : ℝ) (hbound : 0 < bound)
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Nonempty (ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale bound vertex directions) := by
  letI : PerfectSpace M :=
    perfectSpace_of_connected_positive_manifold_finrank (I := I) (by omega)
  let stepBound := min (radius / (2 * scale)) (1 / 2)
  have hstepBound : 0 < stepBound := by
    dsimp only [stepBound]
    exact lt_min (div_pos hradius (by positivity)) (by norm_num)
  obtain ⟨mesh, hinverse⟩ :=
    exists_uniformPuncturedSquareMesh_with_step_bound
      (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
      (scaledUnitDirectionOrbitFan_continuous
        (I := I) scale vertex directions)
      bound stepBound hbound hstepBound
  let rowStepEdge := fun row column (_ : row < mesh.count)
      (_ : column ≤ mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        mesh.count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        mesh.count (row + 1) column))
  let columnStepEdge := fun row column (_ : row ≤ mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        mesh.count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        mesh.count row (column + 1)))
  let diagonalEdge := fun row column (_ : row < mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        mesh.count row column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        mesh.count (row + 1) (column + 1)))
  let shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
      (scaledUnitDirectionOrbitFan (I := I) scale vertex directions) := {
    mesh := mesh
    rowStepEdge := rowStepEdge
    columnStepEdge := columnStepEdge
    diagonalEdge := diagonalEdge }
  have hscaledInverse : scale * (1 / (shared.mesh.count : ℝ)) < radius / 2 := by
    have hratio := hinverse.trans_le
      (min_le_left (radius / (2 * scale)) (1 / 2))
    apply (lt_div_iff₀ (by positivity : 0 < (2 : ℝ))).2
    have hscaled := mul_lt_mul_of_pos_left hratio hscale
    calc
      scale * (1 / (shared.mesh.count : ℝ)) * 2 =
          scale * (2 * (1 / (shared.mesh.count : ℝ))) := by ring
      _ < scale * (2 * (radius / (2 * scale))) := by nlinarith
      _ = radius := by field_simp
  have hinverseHalf : 1 / (shared.mesh.count : ℝ) < 1 / 2 :=
    hinverse.trans_le (min_le_right (radius / (2 * scale)) (1 / 2))
  let antiDiagonalEdge := fun row column (_ : row < shared.mesh.count)
      (_ : column < shared.mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        shared.mesh.count (row + 1) column)
      (squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I) scale vertex directions)
        shared.mesh.count row (column + 1)))
  let straight := fun row column (_ : row + 1 < shared.mesh.count)
      (_ : column ≤ shared.mesh.count) => Classical.choice
    (exists_scaledStraightRadialGridCertificate
      (I := I) radius hcut scale hscale vertex directions
      shared.mesh.count row column shared.mesh.count_pos (by
        nlinarith [hscaledInverse]))
  exact ⟨{
    shared := shared
    scaled_inverse_count_lt_radius_half := hscaledInverse
    inverse_count_lt_half := hinverseHalf
    antiDiagonalEdge := antiDiagonalEdge
    straight := straight }⟩

structure ExactSphericalSideTriangle
    (curvature : ℝ) (first second third : M) where
  curvature_positive : 0 < curvature
  firstDirection : TangentSpace I first
  modelThirdDirection : TangentSpace I first
  first_unit : ‖firstDirection‖ = 1
  modelThird_unit : ‖modelThirdDirection‖ = 1
  first_endpoint : expMap (I := I) (M := M) first
    ((dist first second) • firstDirection) = second
  opposite_exact : modelHingeDistance curvature
    (dist first second) (dist first third) firstDirection modelThirdDirection =
      dist second third

structure IntrinsicSphericalComparisonTriangle
    (curvature : ℝ) (first second third : M)
    extends ExactSphericalSideTriangle (I := I) curvature first second third where
  thirdDirection : TangentSpace I first
  third_unit : ‖thirdDirection‖ = 1
  third_endpoint : expMap (I := I) (M := M) first
    ((dist first third) • thirdDirection) = third
  included_angle_le : InnerProductGeometry.angle
      toExactSphericalSideTriangle.firstDirection
      toExactSphericalSideTriangle.modelThirdDirection ≤
    InnerProductGeometry.angle
      toExactSphericalSideTriangle.firstDirection thirdDirection

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem IntrinsicSphericalComparisonTriangle.distance_le_modelHingeDistance
    {curvature : ℝ} {first second third : M}
    (comparison : IntrinsicSphericalComparisonTriangle (I := I)
      curvature first second third)
    (hfirstBound : dist first second ≤ Real.pi / Real.sqrt curvature)
    (hthirdBound : dist first third ≤ Real.pi / Real.sqrt curvature) :
    dist second third ≤ modelHingeDistance curvature
      (dist first second) (dist first third)
      comparison.firstDirection comparison.thirdDirection := by
  have hsqrt : 0 < Real.sqrt curvature :=
    Real.sqrt_pos.2 comparison.curvature_positive
  have hfirstAngleNonnegative :
      0 ≤ Real.sqrt curvature * dist first second :=
    mul_nonneg hsqrt.le dist_nonneg
  have hthirdAngleNonnegative :
      0 ≤ Real.sqrt curvature * dist first third :=
    mul_nonneg hsqrt.le dist_nonneg
  have hfirstAnglePi :
      Real.sqrt curvature * dist first second ≤ Real.pi := by
    simpa only [mul_comm] using (le_div_iff₀ hsqrt).mp hfirstBound
  have hthirdAnglePi :
      Real.sqrt curvature * dist first third ≤ Real.pi := by
    simpa only [mul_comm] using (le_div_iff₀ hsqrt).mp hthirdBound
  have hfirstSin : 0 ≤ Real.sin (Real.sqrt curvature * dist first second) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hfirstAngleNonnegative hfirstAnglePi
  have hthirdSin : 0 ≤ Real.sin (Real.sqrt curvature * dist first third) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hthirdAngleNonnegative hthirdAnglePi
  have htangentInner : inner ℝ comparison.firstDirection comparison.thirdDirection ≤
      inner ℝ comparison.firstDirection comparison.modelThirdDirection := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        comparison.first_unit comparison.third_unit,
      InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one
        comparison.first_unit comparison.modelThird_unit]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg
        comparison.firstDirection comparison.modelThirdDirection)
      (InnerProductGeometry.angle_le_pi
        comparison.firstDirection comparison.thirdDirection)
      comparison.included_angle_le
  have hpolarInner : inner ℝ
      (modelPolarPoint curvature (dist first second) comparison.firstDirection)
      (modelPolarPoint curvature (dist first third) comparison.thirdDirection) ≤
    inner ℝ
      (modelPolarPoint curvature (dist first second) comparison.firstDirection)
      (modelPolarPoint curvature (dist first third)
        comparison.modelThirdDirection) := by
    rw [modelPolarPoint_inner, modelPolarPoint_inner]
    nlinarith [mul_nonneg hfirstSin hthirdSin]
  have hmodelAngle : modelHingeAngle curvature
      (dist first second) (dist first third)
      comparison.firstDirection comparison.modelThirdDirection ≤
    modelHingeAngle curvature
      (dist first second) (dist first third)
      comparison.firstDirection comparison.thirdDirection := by
    unfold modelHingeAngle
    exact Real.arccos_le_arccos hpolarInner
  calc
    dist second third = modelHingeDistance curvature
        (dist first second) (dist first third)
        comparison.firstDirection comparison.modelThirdDirection :=
      comparison.opposite_exact.symm
    _ ≤ modelHingeDistance curvature
        (dist first second) (dist first third)
        comparison.firstDirection comparison.thirdDirection := by
      unfold modelHingeDistance
      exact div_le_div_of_nonneg_right hmodelAngle hsqrt.le

noncomputable def GlobalIntrinsicSphericalComparison (curvature : ℝ) : Prop :=
  ∀ (vertex firstPoint lastPoint : M)
    (first last : TangentSpace I vertex),
    ‖first‖ = 1 → ‖last‖ = 1 →
    expMap (I := I) (M := M) vertex
        ((dist vertex firstPoint) • first) = firstPoint →
    expMap (I := I) (M := M) vertex
        ((dist vertex lastPoint) • last) = lastPoint →
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        curvature vertex firstPoint lastPoint,
      comparison.firstDirection = first ∧ comparison.thirdDirection = last

theorem modelHingeDistance_complementaryRadii
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature : ℝ} (hcurvature : 0 < curvature)
    (firstRadius lastRadius : ℝ) (first last : V) :
    modelHingeDistance curvature
        (Real.pi / Real.sqrt curvature - firstRadius)
        (Real.pi / Real.sqrt curvature - lastRadius) (-first) (-last) =
      modelHingeDistance curvature firstRadius lastRadius first last := by
  have hsqrt : Real.sqrt curvature ≠ 0 := (Real.sqrt_pos.2 hcurvature).ne'
  have hfirstAngle : Real.sqrt curvature *
      (Real.pi / Real.sqrt curvature - firstRadius) =
      Real.pi - Real.sqrt curvature * firstRadius := by
    field_simp
  have hlastAngle : Real.sqrt curvature *
      (Real.pi / Real.sqrt curvature - lastRadius) =
      Real.pi - Real.sqrt curvature * lastRadius := by
    field_simp
  unfold modelHingeDistance modelHingeAngle
  rw [modelPolarPoint_inner, modelPolarPoint_inner,
    hfirstAngle, hlastAngle, Real.cos_pi_sub, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.sin_pi_sub]
  simp only [inner_neg_left, inner_neg_right, neg_neg]
  congr 2
  ring

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem globalWeakHingeComparison_of_globalIntrinsicSphericalComparison
    {curvature : ℝ}
    (hdiameter : ∀ first last : M,
      dist first last ≤ Real.pi / Real.sqrt curvature)
    (hcomparison : GlobalIntrinsicSphericalComparison (I := I) (M := M)
      curvature) :
    GlobalWeakHingeComparison (I := I) (M := M) curvature := by
  intro vertex firstPoint lastPoint first last hfirstUnit hlastUnit
    hfirstEndpoint hlastEndpoint
  obtain ⟨comparison, hfirst, hlast⟩ := hcomparison
    vertex firstPoint lastPoint first last hfirstUnit hlastUnit
      hfirstEndpoint hlastEndpoint
  have hdistance := comparison.distance_le_modelHingeDistance
    (hdiameter vertex firstPoint) (hdiameter vertex lastPoint)
  rw [hfirst, hlast] at hdistance
  exact hdistance

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ExactSphericalComparisonTriangle.toIntrinsic
    {curvature : ℝ} {first second third : M}
    {triangle : OrientedMinimizingMetricTriangle first second third}
    (comparison : ExactSphericalComparisonTriangle (I := I)
      curvature first second third triangle)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third) :
    IntrinsicSphericalComparisonTriangle (I := I)
      curvature first second third where
  curvature_positive := comparison.curvature_positive
  firstDirection := comparison.firstDirection
  modelThirdDirection := comparison.modelThirdDirection
  first_unit := comparison.first_unit
  modelThird_unit := comparison.modelThird_unit
  first_endpoint := comparison.first_endpoint
  opposite_exact := comparison.opposite_exact
  thirdDirection := comparison.thirdDirection
  third_unit := comparison.third_unit
  third_endpoint := comparison.third_endpoint
  included_angle_le := comparison.includedAngle_le hfirstSecond hfirstThird

set_option maxHeartbeats 2000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ExactSphericalSideTriangle.toIntrinsic_of_distance_le
    {curvature : ℝ} {first second third : M}
    (comparison : ExactSphericalSideTriangle (I := I)
      curvature first second third)
    (thirdDirection : TangentSpace I first)
    (hthirdUnit : ‖thirdDirection‖ = 1)
    (hthirdEndpoint : expMap (I := I) (M := M) first
      ((dist first third) • thirdDirection) = third)
    (hfirstPositive : 0 < dist first second)
    (hthirdPositive : 0 < dist first third)
    (hfirstBound : dist first second < Real.pi / Real.sqrt curvature)
    (hthirdBound : dist first third < Real.pi / Real.sqrt curvature)
    (hdistance : dist second third ≤
      modelHingeDistance curvature
        (dist first second) (dist first third)
        comparison.firstDirection thirdDirection) :
    IntrinsicSphericalComparisonTriangle (I := I)
      curvature first second third := by
  have hsqrt : 0 < Real.sqrt curvature :=
    Real.sqrt_pos.2 comparison.curvature_positive
  have hfirstAnglePositive :
      0 < Real.sqrt curvature * dist first second :=
    mul_pos hsqrt hfirstPositive
  have hthirdAnglePositive :
      0 < Real.sqrt curvature * dist first third :=
    mul_pos hsqrt hthirdPositive
  have hfirstAnglePi :
      Real.sqrt curvature * dist first second < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hfirstBound
  have hthirdAnglePi :
      Real.sqrt curvature * dist first third < Real.pi := by
    simpa only [mul_comm] using (lt_div_iff₀ hsqrt).mp hthirdBound
  have hfirstSin :
      0 < Real.sin (Real.sqrt curvature * dist first second) :=
    Real.sin_pos_of_pos_of_lt_pi hfirstAnglePositive hfirstAnglePi
  have hthirdSin :
      0 < Real.sin (Real.sqrt curvature * dist first third) :=
    Real.sin_pos_of_pos_of_lt_pi hthirdAnglePositive hthirdAnglePi
  have hmodelAngleLe :
      modelHingeAngle curvature
          (dist first second) (dist first third)
          comparison.firstDirection comparison.modelThirdDirection ≤
        modelHingeAngle curvature
          (dist first second) (dist first third)
          comparison.firstDirection thirdDirection := by
    have hdistance' :
        modelHingeDistance curvature
            (dist first second) (dist first third)
            comparison.firstDirection comparison.modelThirdDirection ≤
          modelHingeDistance curvature
            (dist first second) (dist first third)
            comparison.firstDirection thirdDirection := by
      rw [comparison.opposite_exact]
      exact hdistance
    unfold modelHingeDistance at hdistance'
    exact (div_le_div_iff_of_pos_right hsqrt).mp hdistance'
  have hmodelInner := modelPolarPoint_inner_mem_Icc curvature
    (dist first second) (dist first third)
    comparison.firstDirection comparison.modelThirdDirection
    comparison.first_unit comparison.modelThird_unit
  have hactualInner := modelPolarPoint_inner_mem_Icc curvature
    (dist first second) (dist first third)
    comparison.firstDirection thirdDirection
    comparison.first_unit hthirdUnit
  have hpolarInner :
      inner ℝ
          (modelPolarPoint curvature
            (dist first second) comparison.firstDirection)
          (modelPolarPoint curvature
            (dist first third) thirdDirection) ≤
        inner ℝ
          (modelPolarPoint curvature
            (dist first second) comparison.firstDirection)
          (modelPolarPoint curvature
            (dist first third) comparison.modelThirdDirection) := by
    have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
      (Real.arccos_nonneg
        (inner ℝ
          (modelPolarPoint curvature
            (dist first second) comparison.firstDirection)
          (modelPolarPoint curvature
            (dist first third) comparison.modelThirdDirection)))
      (Real.arccos_le_pi
        (inner ℝ
          (modelPolarPoint curvature
            (dist first second) comparison.firstDirection)
          (modelPolarPoint curvature
            (dist first third) thirdDirection)))
      hmodelAngleLe
    simpa only [modelHingeAngle,
      Real.cos_arccos hactualInner.1 hactualInner.2,
      Real.cos_arccos hmodelInner.1 hmodelInner.2] using hcos
  have htangentInner :
      inner ℝ comparison.firstDirection thirdDirection ≤
        inner ℝ comparison.firstDirection comparison.modelThirdDirection := by
    rw [modelPolarPoint_inner, modelPolarPoint_inner] at hpolarInner
    nlinarith [mul_pos hfirstSin hthirdSin]
  refine {
    toExactSphericalSideTriangle := comparison
    thirdDirection := thirdDirection
    third_unit := hthirdUnit
    third_endpoint := hthirdEndpoint
    included_angle_le := ?_ }
  rw [← arccos_inner_eq_angle_of_norm_eq_one
      comparison.first_unit comparison.modelThird_unit,
    ← arccos_inner_eq_angle_of_norm_eq_one
      comparison.first_unit hthirdUnit]
  exact Real.arccos_le_arccos htangentInner

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def IntrinsicSphericalComparisonTriangle.toSide
    {curvature : ℝ} {first second third : M}
    (comparison : IntrinsicSphericalComparisonTriangle (I := I)
      curvature first second third) :
    ExactSphericalSideTriangle (I := I) curvature first second third :=
  comparison.toExactSphericalSideTriangle

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_exactSphericalSideTriangle_of_direction
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {first second third : M}
    (firstDirection : TangentSpace I first)
    (hfirstUnit : ‖firstDirection‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) first
      ((dist first second) • firstDirection) = second)
    (hfirstBound : dist first second ≤ Real.pi / Real.sqrt curvature)
    (hthirdBound : dist first third ≤ Real.pi / Real.sqrt curvature)
    (hsumBound : dist first second + dist first third ≤
      Real.pi / Real.sqrt curvature) :
    ∃ comparison : ExactSphericalSideTriangle (I := I)
        curvature first second third,
      comparison.firstDirection = firstDirection := by
  obtain ⟨orthogonal, horthogonalUnit, horthogonal⟩ :=
    exists_unit_orthogonal (I := I) hdim first firstDirection hfirstUnit
  have horthogonal' : inner ℝ firstDirection orthogonal = 0 := by
    rw [real_inner_comm, horthogonal]
  have hlower : |dist first third - dist first second| ≤ dist second third := by
    simpa only [dist_comm] using abs_dist_sub_le third second first
  have hupper : dist second third ≤ dist first second + dist first third := by
    simpa only [dist_comm] using dist_triangle second first third
  obtain ⟨angle, _, hmodelUnit, hexact⟩ :=
    exists_modelHingeDirection_of_side_bounds firstDirection orthogonal
      hcurvature hfirstUnit horthogonalUnit horthogonal'
      dist_nonneg dist_nonneg hfirstBound hthirdBound hsumBound hlower hupper
  exact ⟨{
    curvature_positive := hcurvature
    firstDirection := firstDirection
    modelThirdDirection :=
      rotateOrthonormalDirection firstDirection orthogonal angle
    first_unit := hfirstUnit
    modelThird_unit := hmodelUnit
    first_endpoint := hfirstEndpoint
    opposite_exact := hexact }, rfl⟩

set_option maxHeartbeats 4000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_exactSphericalSideTriangle_of_direction_of_perimeter
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {first second third : M}
    (firstDirection : TangentSpace I first)
    (hfirstUnit : ‖firstDirection‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) first
      ((dist first second) • firstDirection) = second)
    (hfirstBound : dist first second ≤ Real.pi / Real.sqrt curvature)
    (hthirdBound : dist first third ≤ Real.pi / Real.sqrt curvature)
    (hperimeter : dist first second + dist first third + dist second third ≤
      2 * (Real.pi / Real.sqrt curvature)) :
    ∃ comparison : ExactSphericalSideTriangle (I := I)
        curvature first second third,
      comparison.firstDirection = firstDirection := by
  let diameter := Real.pi / Real.sqrt curvature
  by_cases hshort : dist first second + dist first third ≤ diameter
  · exact exists_exactSphericalSideTriangle_of_direction
      (I := I) hdim hcurvature firstDirection hfirstUnit hfirstEndpoint
        hfirstBound hthirdBound hshort
  obtain ⟨orthogonal, horthogonalUnit, horthogonal⟩ :=
    exists_unit_orthogonal (I := I) hdim first firstDirection hfirstUnit
  have hnegativeUnit : ‖-firstDirection‖ = 1 := by
    rw [norm_neg, hfirstUnit]
  have horthogonal' : inner ℝ firstDirection orthogonal = 0 := by
    rw [real_inner_comm]
    exact horthogonal
  have hnegativeOrthogonal : inner ℝ (-firstDirection) orthogonal = 0 := by
    rw [inner_neg_left, horthogonal', neg_zero]
  have hfirstComplementNonnegative : 0 ≤ diameter - dist first second := by
    exact sub_nonneg.mpr hfirstBound
  have hthirdComplementNonnegative : 0 ≤ diameter - dist first third := by
    exact sub_nonneg.mpr hthirdBound
  have hdiameterNonnegative : 0 ≤ diameter := by
    dsimp only [diameter]
    positivity
  have hfirstComplementBound : diameter - dist first second ≤ diameter := by
    linarith [dist_nonneg (x := first) (y := second)]
  have hthirdComplementBound : diameter - dist first third ≤ diameter := by
    linarith [dist_nonneg (x := first) (y := third)]
  have hcomplementSum :
      (diameter - dist first second) + (diameter - dist first third) ≤
        diameter := by
    have hlong : diameter < dist first second + dist first third :=
      lt_of_not_ge hshort
    linarith
  have hlower :
      |(diameter - dist first third) - (diameter - dist first second)| ≤
        dist second third := by
    have htriangle : |dist first third - dist first second| ≤ dist second third := by
      simpa only [dist_comm] using abs_dist_sub_le third second first
    rw [show (diameter - dist first third) - (diameter - dist first second) =
      -(dist first third - dist first second) by ring, abs_neg]
    exact htriangle
  have hupper : dist second third ≤
      (diameter - dist first second) + (diameter - dist first third) := by
    dsimp only [diameter] at hperimeter ⊢
    linarith
  obtain ⟨angle, _, hmodelUnit, hexact⟩ :=
    exists_modelHingeDirection_of_side_bounds (-firstDirection) orthogonal
      hcurvature hnegativeUnit horthogonalUnit hnegativeOrthogonal
      hfirstComplementNonnegative hthirdComplementNonnegative
      hfirstComplementBound hthirdComplementBound hcomplementSum hlower hupper
  let complementDirection :=
    rotateOrthonormalDirection (-firstDirection) orthogonal angle
  let modelThirdDirection := -complementDirection
  have hmodelThirdUnit : ‖modelThirdDirection‖ = 1 := by
    dsimp only [modelThirdDirection]
    rw [norm_neg]
    exact hmodelUnit
  have hexactOriginal : modelHingeDistance curvature
      (dist first second) (dist first third) firstDirection modelThirdDirection =
      dist second third := by
    calc
      modelHingeDistance curvature
          (dist first second) (dist first third) firstDirection modelThirdDirection =
        modelHingeDistance curvature
          (diameter - dist first second) (diameter - dist first third)
          (-firstDirection) (-modelThirdDirection) := by
            dsimp only [diameter]
            exact (modelHingeDistance_complementaryRadii hcurvature
              (dist first second) (dist first third)
              firstDirection modelThirdDirection).symm
      _ = modelHingeDistance curvature
          (diameter - dist first second) (diameter - dist first third)
          (-firstDirection) complementDirection := by
            simp only [modelThirdDirection, neg_neg]
      _ = dist second third := hexact
  exact ⟨{
    curvature_positive := hcurvature
    firstDirection := firstDirection
    modelThirdDirection := modelThirdDirection
    first_unit := hfirstUnit
    modelThird_unit := hmodelThirdUnit
    first_endpoint := hfirstEndpoint
    opposite_exact := hexactOriginal }, rfl⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_intrinsicSphericalComparisonTriangle_of_distance_le
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {first second third : M}
    (firstDirection thirdDirection : TangentSpace I first)
    (hfirstUnit : ‖firstDirection‖ = 1)
    (hthirdUnit : ‖thirdDirection‖ = 1)
    (hfirstEndpoint : expMap (I := I) (M := M) first
      ((dist first second) • firstDirection) = second)
    (hthirdEndpoint : expMap (I := I) (M := M) first
      ((dist first third) • thirdDirection) = third)
    (hfirstPositive : 0 < dist first second)
    (hthirdPositive : 0 < dist first third)
    (hfirstBound : dist first second < Real.pi / Real.sqrt curvature)
    (hthirdBound : dist first third < Real.pi / Real.sqrt curvature)
    (hperimeter : dist first second + dist first third + dist second third ≤
      2 * (Real.pi / Real.sqrt curvature))
    (hdistance : dist second third ≤
      modelHingeDistance curvature
        (dist first second) (dist first third)
        firstDirection thirdDirection) :
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        curvature first second third,
      comparison.firstDirection = firstDirection ∧
        comparison.thirdDirection = thirdDirection := by
  obtain ⟨side, hsideFirst⟩ :=
    exists_exactSphericalSideTriangle_of_direction_of_perimeter
      (I := I) hdim hcurvature firstDirection hfirstUnit hfirstEndpoint
      hfirstBound.le hthirdBound.le hperimeter
  have hdistance' : dist second third ≤
      modelHingeDistance curvature
        (dist first second) (dist first third)
        side.firstDirection thirdDirection := by
    simpa only [hsideFirst] using hdistance
  let comparison := side.toIntrinsic_of_distance_le
    thirdDirection hthirdUnit hthirdEndpoint
    hfirstPositive hthirdPositive
    hfirstBound hthirdBound hdistance'
  exact ⟨comparison, hsideFirst, rfl⟩

set_option maxHeartbeats 6000000 in
theorem exists_intrinsicSphericalComparisonTriangle_of_coherent
    [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {first second third : M}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hfirstBound : dist first second < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hthirdBound : dist first third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hperimeter : dist first second + dist second third + dist third first <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor) first second third,
      comparison.firstDirection = triangle.firstSecond.unitForward ∧
        comparison.thirdDirection = triangle.thirdFirst.reverse.unitForward := by
  obtain ⟨comparison, hfirstDirection, hthirdDirection⟩ :=
    exists_exactSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch triangle hfirstSecond hfirstThird
        hfirstBound hthirdBound hperimeter
  exact ⟨comparison.toIntrinsic hfirstSecond hfirstThird,
    hfirstDirection, hthirdDirection⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def intrinsicAlexandrovMerge
    {curvature : ℝ} {p q x y : M}
    (alpha : IntrinsicSphericalComparisonTriangle (I := I)
      curvature q p y)
    (beta : IntrinsicSphericalComparisonTriangle (I := I)
      curvature q x y)
    (gamma : IntrinsicSphericalComparisonTriangle (I := I)
      curvature p q y)
    (delta : ExactSphericalSideTriangle (I := I) curvature p x y)
    (straight : StraightMinimizingGeodesicEdgePair (I := I) p q x)
    (qY : CoherentMinimizingGeodesicEdge (I := I) q y)
    (deltaThirdDirection : TangentSpace I p)
    (hdeltaThirdUnit : ‖deltaThirdDirection‖ = 1)
    (hdeltaThirdEndpoint : expMap (I := I) (M := M) p
      ((dist p y) • deltaThirdDirection) = y)
    (hpY : p ≠ y) (hqY : q ≠ y)
    (halphaFirst : alpha.firstDirection =
      straight.firstMiddle.reverse.unitForward)
    (halphaThird : alpha.thirdDirection = qY.unitForward)
    (hbetaFirst : beta.firstDirection = straight.middleLast.unitForward)
    (hbetaThird : beta.thirdDirection = qY.unitForward)
    (hactualAngle : InnerProductGeometry.angle delta.firstDirection
        deltaThirdDirection =
      InnerProductGeometry.angle gamma.firstDirection gamma.thirdDirection)
    (hpxBound : dist p q + dist q x < Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature) :
    IntrinsicSphericalComparisonTriangle (I := I)
      curvature p x y where
  curvature_positive := delta.curvature_positive
  firstDirection := delta.firstDirection
  modelThirdDirection := delta.modelThirdDirection
  first_unit := delta.first_unit
  modelThird_unit := delta.modelThird_unit
  first_endpoint := delta.first_endpoint
  opposite_exact := delta.opposite_exact
  thirdDirection := deltaThirdDirection
  third_unit := hdeltaThirdUnit
  third_endpoint := hdeltaThirdEndpoint
  included_angle_le := by
    have hangleSum :
        InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
            InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
          Real.pi := by
      calc
        InnerProductGeometry.angle alpha.firstDirection alpha.modelThirdDirection +
              InnerProductGeometry.angle beta.firstDirection beta.modelThirdDirection ≤
            InnerProductGeometry.angle alpha.firstDirection alpha.thirdDirection +
              InnerProductGeometry.angle beta.firstDirection beta.thirdDirection :=
          add_le_add alpha.included_angle_le beta.included_angle_le
        _ = InnerProductGeometry.angle straight.firstMiddle.reverse.unitForward
              qY.unitForward +
            InnerProductGeometry.angle straight.middleLast.unitForward
              qY.unitForward := by
          rw [halphaFirst, halphaThird, hbetaFirst, hbetaThird]
        _ = Real.pi :=
          InnerProductGeometry.angle_add_angle_eq_pi_of_angle_eq_pi
            qY.unitForward straight.angle_eq_pi
    have hsnap : InnerProductGeometry.angle delta.firstDirection
        delta.modelThirdDirection ≤
      InnerProductGeometry.angle gamma.firstDirection
        gamma.modelThirdDirection := by
      apply modelHingeDistance_snap_angle_le alpha.curvature_positive
        (dist_pos.mpr straight.first_ne_middle)
        (dist_pos.mpr straight.middle_ne_last)
        (dist_pos.mpr hpY)
        (dist_pos.mpr hqY)
        hpxBound hpyBound hqyBound
        alpha.first_unit alpha.modelThird_unit beta.first_unit
          beta.modelThird_unit gamma.first_unit gamma.modelThird_unit
            delta.first_unit delta.modelThird_unit
      · simpa only [dist_comm q p] using alpha.opposite_exact
      · exact gamma.opposite_exact
      · exact beta.opposite_exact
      · rw [← straight.distance_add]
        exact delta.opposite_exact
      · exact hangleSum
    calc
      InnerProductGeometry.angle delta.firstDirection delta.modelThirdDirection ≤
          InnerProductGeometry.angle gamma.firstDirection
            gamma.modelThirdDirection := hsnap
      _ ≤ InnerProductGeometry.angle gamma.firstDirection gamma.thirdDirection :=
        gamma.included_angle_le
      _ = InnerProductGeometry.angle delta.firstDirection deltaThirdDirection :=
        hactualAngle.symm

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem exists_intrinsicSphericalComparisonTriangle_of_alexandrovSplit
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {p q x y : M}
    (straight : StraightMinimizingGeodesicEdgePair (I := I) p q x)
    (qY : CoherentMinimizingGeodesicEdge (I := I) q y)
    (bigFirst pYDirection : TangentSpace I p)
    (hbigFirstUnit : ‖bigFirst‖ = 1)
    (hpYUnit : ‖pYDirection‖ = 1)
    (hbigFirstEndpoint : expMap (I := I) (M := M) p
      ((dist p x) • bigFirst) = x)
    (hpYEndpoint : expMap (I := I) (M := M) p
      ((dist p y) • pYDirection) = y)
    (hbigFirst :
      bigFirst = straight.firstMiddle.unitForward)
    (hpY : p ≠ y) (hqY : q ≠ y)
    (hpxBound : dist p q + dist q x <
      Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature)
    (hperimeter : dist p x + dist p y + dist x y <
      2 * (Real.pi / Real.sqrt curvature))
    (halpha : dist p y ≤
      modelHingeDistance curvature
        (dist q p) (dist q y)
        straight.firstMiddle.reverse.unitForward qY.unitForward)
    (hbeta : dist x y ≤
      modelHingeDistance curvature
        (dist q x) (dist q y)
        straight.middleLast.unitForward qY.unitForward)
    (hgamma : dist q y ≤
      modelHingeDistance curvature
        (dist p q) (dist p y) bigFirst pYDirection) :
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        curvature p x y,
      comparison.firstDirection = bigFirst ∧
        comparison.thirdDirection = pYDirection := by
  have hpqBound : dist p q < Real.pi / Real.sqrt curvature := by
    linarith [dist_pos.mpr straight.middle_ne_last]
  have hqxBound : dist q x < Real.pi / Real.sqrt curvature := by
    linarith [dist_pos.mpr straight.first_ne_middle]
  have hpx : dist p x < Real.pi / Real.sqrt curvature := by
    rw [straight.distance_add]
    exact hpxBound
  have halphaPerimeter :
      dist q p + dist q y + dist p y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hqyTriangle : dist q y ≤ dist q x + dist x y :=
      dist_triangle q x y
    have hsub : dist q p + dist q y + dist p y ≤
        dist p x + dist p y + dist x y := by
      rw [dist_comm q p, straight.distance_add]
      linarith
    exact hsub.trans hperimeter.le
  have hbetaPerimeter :
      dist q x + dist q y + dist x y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hqyTriangle : dist q y ≤ dist q p + dist p y :=
      dist_triangle q p y
    rw [dist_comm q p] at hqyTriangle
    have hsub : dist q x + dist q y + dist x y ≤
        dist p x + dist p y + dist x y := by
      rw [straight.distance_add]
      linarith
    exact hsub.trans hperimeter.le
  have hgammaPerimeter :
      dist p q + dist p y + dist q y ≤
        2 * (Real.pi / Real.sqrt curvature) := by
    have hqyTriangle : dist q y ≤ dist q x + dist x y :=
      dist_triangle q x y
    have hsub : dist p q + dist p y + dist q y ≤
        dist p x + dist p y + dist x y := by
      rw [straight.distance_add]
      linarith
    exact hsub.trans hperimeter.le
  obtain ⟨alpha, halphaFirst, halphaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature
      straight.firstMiddle.reverse.unitForward qY.unitForward
      (straight.firstMiddle.reverse.unitForward_norm
        straight.first_ne_middle.symm)
      (qY.unitForward_norm hqY)
      (straight.firstMiddle.reverse.unitForward_endpoint
        straight.first_ne_middle.symm)
      (qY.unitForward_endpoint hqY)
      (dist_pos.mpr straight.first_ne_middle.symm)
      (dist_pos.mpr hqY)
      (by simpa only [dist_comm q p] using hpqBound)
      hqyBound halphaPerimeter halpha
  obtain ⟨beta, hbetaFirst, hbetaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature
      straight.middleLast.unitForward qY.unitForward
      (straight.middleLast.unitForward_norm straight.middle_ne_last)
      (qY.unitForward_norm hqY)
      (straight.middleLast.unitForward_endpoint straight.middle_ne_last)
      (qY.unitForward_endpoint hqY)
      (dist_pos.mpr straight.middle_ne_last)
      (dist_pos.mpr hqY)
      hqxBound hqyBound hbetaPerimeter hbeta
  have hpqEndpoint : expMap (I := I) (M := M) p
      ((dist p q) • bigFirst) = q := by
    rw [hbigFirst]
    exact straight.firstMiddle.unitForward_endpoint straight.first_ne_middle
  obtain ⟨gamma, hgammaFirst, hgammaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_distance_le
      (I := I) hdim hcurvature bigFirst pYDirection
      hbigFirstUnit hpYUnit hpqEndpoint hpYEndpoint
      (dist_pos.mpr straight.first_ne_middle)
      (dist_pos.mpr hpY)
      hpqBound hpyBound hgammaPerimeter hgamma
  obtain ⟨delta, hdeltaFirst⟩ :=
    exists_exactSphericalSideTriangle_of_direction_of_perimeter
      (I := I) hdim hcurvature bigFirst hbigFirstUnit hbigFirstEndpoint
      hpx.le hpyBound.le hperimeter.le
  let merged := intrinsicAlexandrovMerge (I := I)
    alpha beta gamma delta straight qY pYDirection hpYUnit hpYEndpoint
    hpY hqY halphaFirst halphaThird hbetaFirst hbetaThird
    (by
      rw [hdeltaFirst, hgammaFirst, hgammaThird])
    hpxBound hpyBound hqyBound
  exact ⟨merged, hdeltaFirst, rfl⟩

set_option maxHeartbeats 3000000 in
omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem alexandrovSplit_has_smaller_failure
    (hdim : 2 ≤ Module.finrank ℝ E)
    {curvature : ℝ} (hcurvature : 0 < curvature)
    {p q x y : M}
    (straight : StraightMinimizingGeodesicEdgePair (I := I) p q x)
    (qY : CoherentMinimizingGeodesicEdge (I := I) q y)
    (bigFirst pYDirection : TangentSpace I p)
    (hbigFirstUnit : ‖bigFirst‖ = 1)
    (hpYUnit : ‖pYDirection‖ = 1)
    (hbigFirstEndpoint : expMap (I := I) (M := M) p
      ((dist p x) • bigFirst) = x)
    (hpYEndpoint : expMap (I := I) (M := M) p
      ((dist p y) • pYDirection) = y)
    (hbigFirst :
      bigFirst = straight.firstMiddle.unitForward)
    (hpY : p ≠ y) (hqY : q ≠ y)
    (hpxBound : dist p q + dist q x <
      Real.pi / Real.sqrt curvature)
    (hpyBound : dist p y < Real.pi / Real.sqrt curvature)
    (hqyBound : dist q y < Real.pi / Real.sqrt curvature)
    (hperimeter : dist p x + dist p y + dist x y <
      2 * (Real.pi / Real.sqrt curvature))
    (hfailure :
      modelHingeDistance curvature
          (dist p x) (dist p y) bigFirst pYDirection <
        dist x y) :
    modelHingeDistance curvature
        (dist q p) (dist q y)
        straight.firstMiddle.reverse.unitForward qY.unitForward <
          dist p y ∨
      modelHingeDistance curvature
          (dist q x) (dist q y)
          straight.middleLast.unitForward qY.unitForward <
            dist x y ∨
        modelHingeDistance curvature
            (dist p q) (dist p y) bigFirst pYDirection <
              dist q y := by
  by_contra hsmaller
  push Not at hsmaller
  obtain ⟨comparison, hcomparisonFirst, hcomparisonThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_alexandrovSplit
      (I := I) hdim hcurvature straight qY bigFirst pYDirection
      hbigFirstUnit hpYUnit hbigFirstEndpoint hpYEndpoint hbigFirst hpY hqY
      hpxBound hpyBound hqyBound hperimeter
      hsmaller.1 hsmaller.2.1 hsmaller.2.2
  have hdistance := comparison.distance_le_modelHingeDistance
    (by
      rw [straight.distance_add]
      exact hpxBound.le)
    hpyBound.le
  rw [hcomparisonFirst, hcomparisonThird] at hdistance
  exact (not_lt_of_ge hdistance) hfailure

set_option maxHeartbeats 10000000 in
theorem AlignedUnitDirectionOrbitFanMesh.exists_intrinsicRadialDiamondMerge
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I) radius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    (hpY : aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hqY : aligned.gridPoint (row + 1) column ≠
      aligned.gridPoint (row + 1) (column + 1)) :
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        (aligned.gridPoint row column)
        (aligned.gridPoint (row + 2) column)
        (aligned.gridPoint (row + 1) (column + 1)),
      comparison.firstDirection =
          (aligned.straight row column hrow hcolumn.le).radialDirection ∧
        comparison.thirdDirection =
          (aligned.shared.diagonalEdge row column (by omega) hcolumn).unitForward := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let bound := comparisonMeshRadius curvature
  let p := aligned.gridPoint row column
  let q := aligned.gridPoint (row + 1) column
  let x := aligned.gridPoint (row + 2) column
  let y := aligned.gridPoint (row + 1) (column + 1)
  let certificate := aligned.straight row column hrow hcolumn.le
  let straight := aligned.radialDiamondPair row column hrow hcolumn.le
  let pY := aligned.shared.diagonalEdge row column (by omega) hcolumn
  let qY := aligned.shared.columnStepEdge (row + 1) column hrow.le hcolumn
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hpq : dist p q < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.lowerRight row column (by omega) hcolumn).1
  have hpy : dist p y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.upperRight row column (by omega) hcolumn).1
  have hqy : dist q y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.upperRight row column (by omega) hcolumn).1
  have hqx : dist q x < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft (row + 1) column hrow hcolumn).1
    exact (aligned.shared.mesh.lowerRight (row + 1) column hrow hcolumn).1
  have hxy : dist x y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight (row + 1) column hrow hcolumn).1
    exact (aligned.shared.mesh.upperLeft (row + 1) column hrow hcolumn).1
  have htwo := two_mul_comparisonMeshRadius_lt hcurvature
  have hsix := six_mul_comparisonMeshRadius_lt hcurvature
  have halphaPerimeter : dist q p + dist p y + dist y q <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm q p, dist_comm y q]
    nlinarith
  have hbetaPerimeter : dist q x + dist x y + dist y q <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm y q]
    nlinarith
  have hgammaPerimeter : dist p q + dist q y + dist y p <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm y p]
    nlinarith
  obtain ⟨alpha, halphaFirst, halphaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.alphaTriangle row column hrow hcolumn)
      straight.first_ne_middle.symm hqY
      (by
        change dist q p < Real.pi / 2 / Real.sqrt curvature
        simpa only [dist_comm q p] using hpq.trans htwo)
      (hqy.trans htwo) halphaPerimeter
  obtain ⟨beta, hbetaFirst, hbetaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.betaTriangle row column hrow hcolumn)
      straight.middle_ne_last hqY
      (hqx.trans htwo) (hqy.trans htwo) hbetaPerimeter
  obtain ⟨gammaExact, hgammaFirst, hgammaThird⟩ :=
    exists_exactSphericalComparisonTriangle_of_directions
      (I := I) hdim cov htor hmet hpinch
      (aligned.gammaTriangle row column hrow hcolumn).toMetricTriangle
      certificate.radialDirection pY.unitForward
      certificate.radialDirection_norm (pY.unitForward_norm hpY)
      certificate.radialDirection_first_endpoint
      (pY.unitForward_endpoint hpY)
      (hpq.trans htwo) (hpy.trans htwo) hgammaPerimeter
  let gamma := gammaExact.toIntrinsic straight.first_ne_middle hpY
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hboundPos : 0 < bound := by
    dsimp only [bound, comparisonMeshRadius]
    positivity
  have hsixDiameter : 6 * bound < Real.pi / Real.sqrt curvature := by
    calc
      6 * bound = (Real.pi / 2) / Real.sqrt curvature := by
        dsimp only [bound, comparisonMeshRadius]
        ring
      _ < Real.pi / Real.sqrt curvature :=
        (div_lt_div_iff_of_pos_right hsqrt).2 (by linarith [Real.pi_pos])
  have hpx : dist p x < 4 * bound := by
    have hpqStep := certificate.first_distance
    have hpxStep := certificate.whole_distance
    change dist p q = 1 / (aligned.shared.mesh.count : ℝ) at hpqStep
    change dist p x = 2 * (1 / (aligned.shared.mesh.count : ℝ)) at hpxStep
    rw [hpqStep] at hpq
    rw [hpxStep]
    nlinarith
  have hdeltaSum : dist p x + dist p y < 6 * bound := by nlinarith
  obtain ⟨delta, hdeltaFirst⟩ :=
    exists_exactSphericalSideTriangle_of_direction
      (I := I) hdim hcurvature certificate.radialDirection
      certificate.radialDirection_norm certificate.radialDirection_whole_endpoint
      (hpx.trans (by nlinarith [hsixDiameter])).le
      (hpy.trans (by nlinarith [hsixDiameter])).le
      (hdeltaSum.trans hsixDiameter).le
  have hpxBound : dist p q + dist q x < Real.pi / Real.sqrt curvature := by
    nlinarith [hpq, hqx, hsixDiameter]
  have hpyBound : dist p y < Real.pi / Real.sqrt curvature := by
    nlinarith [hpy, hsixDiameter]
  have hqyBound : dist q y < Real.pi / Real.sqrt curvature := by
    nlinarith [hqy, hsixDiameter]
  let merged := intrinsicAlexandrovMerge (I := I)
    alpha beta gamma delta straight qY pY.unitForward
      (pY.unitForward_norm hpY) (pY.unitForward_endpoint hpY) hpY hqY
      halphaFirst halphaThird hbetaFirst hbetaThird
      (by
        change InnerProductGeometry.angle delta.firstDirection pY.unitForward =
          InnerProductGeometry.angle gammaExact.firstDirection gammaExact.thirdDirection
        rw [hdeltaFirst, hgammaFirst, hgammaThird])
      hpxBound hpyBound hqyBound
  refine ⟨merged, ?_, ?_⟩
  · exact hdeltaFirst
  · rfl

set_option maxHeartbeats 10000000 in
theorem AlignedUnitDirectionOrbitFanMesh.intrinsicRadialDiamondMerge_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : AlignedUnitDirectionOrbitFanMesh (I := I) radius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint (row + 1) column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
          (pinchingConstant (I := I) hdim cov htor)
          (aligned.gridPoint row column)
          (aligned.gridPoint (row + 2) column)
          (aligned.gridPoint (row + 1) (column + 1)),
        comparison.firstDirection =
            (aligned.straight row column hrow hcolumn.le).radialDirection ∧
          comparison.thirdDirection =
            (aligned.shared.diagonalEdge row column (by omega) hcolumn).unitForward := by
  by_cases hpY : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inl hpY
  by_cases hqY : aligned.gridPoint (row + 1) column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inr (Or.inl hqY)
  exact Or.inr (Or.inr (aligned.exists_intrinsicRadialDiamondMerge
    hdim cov htor hmet hpinch row column hrow hcolumn hpY hqY))

set_option maxHeartbeats 10000000 in
theorem ScaledAlignedUnitDirectionOrbitFanMesh.exists_intrinsicRadialDiamondMerge
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    (hpY : aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hqY : aligned.gridPoint (row + 1) column ≠
      aligned.gridPoint (row + 1) (column + 1)) :
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        (aligned.gridPoint row column)
        (aligned.gridPoint (row + 2) column)
        (aligned.gridPoint (row + 1) (column + 1)),
      comparison.firstDirection =
          (aligned.straight row column hrow hcolumn.le).radialDirection ∧
        comparison.thirdDirection =
          (aligned.shared.diagonalEdge row column (by omega) hcolumn).unitForward := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let bound := comparisonMeshRadius curvature
  let p := aligned.gridPoint row column
  let q := aligned.gridPoint (row + 1) column
  let x := aligned.gridPoint (row + 2) column
  let y := aligned.gridPoint (row + 1) (column + 1)
  let certificate := aligned.straight row column hrow hcolumn.le
  let straight := aligned.radialDiamondPair row column hrow hcolumn.le
  let pY := aligned.shared.diagonalEdge row column (by omega) hcolumn
  let qY := aligned.shared.columnStepEdge (row + 1) column hrow.le hcolumn
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hpq : dist p q < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.lowerRight row column (by omega) hcolumn).1
  have hpy : dist p y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.upperRight row column (by omega) hcolumn).1
  have hqy : dist q y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.upperRight row column (by omega) hcolumn).1
  have hqx : dist q x < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft (row + 1) column hrow hcolumn).1
    exact (aligned.shared.mesh.lowerRight (row + 1) column hrow hcolumn).1
  have hxy : dist x y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight (row + 1) column hrow hcolumn).1
    exact (aligned.shared.mesh.upperLeft (row + 1) column hrow hcolumn).1
  have htwo := two_mul_comparisonMeshRadius_lt hcurvature
  have hsix := six_mul_comparisonMeshRadius_lt hcurvature
  have halphaPerimeter : dist q p + dist p y + dist y q <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm q p, dist_comm y q]
    nlinarith
  have hbetaPerimeter : dist q x + dist x y + dist y q <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm y q]
    nlinarith
  have hgammaPerimeter : dist p q + dist q y + dist y p <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm y p]
    nlinarith
  obtain ⟨alpha, halphaFirst, halphaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.alphaTriangle row column hrow hcolumn)
      straight.first_ne_middle.symm hqY
      (by
        change dist q p < Real.pi / 2 / Real.sqrt curvature
        simpa only [dist_comm q p] using hpq.trans htwo)
      (hqy.trans htwo) halphaPerimeter
  obtain ⟨beta, hbetaFirst, hbetaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.betaTriangle row column hrow hcolumn)
      straight.middle_ne_last hqY
      (hqx.trans htwo) (hqy.trans htwo) hbetaPerimeter
  obtain ⟨gammaExact, hgammaFirst, hgammaThird⟩ :=
    exists_exactSphericalComparisonTriangle_of_directions
      (I := I) hdim cov htor hmet hpinch
      (aligned.gammaTriangle row column hrow hcolumn).toMetricTriangle
      certificate.radialDirection pY.unitForward
      certificate.radialDirection_norm (pY.unitForward_norm hpY)
      certificate.radialDirection_first_endpoint
      (pY.unitForward_endpoint hpY)
      (hpq.trans htwo) (hpy.trans htwo) hgammaPerimeter
  let gamma := gammaExact.toIntrinsic straight.first_ne_middle hpY
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hboundPos : 0 < bound := by
    dsimp only [bound, comparisonMeshRadius]
    positivity
  have hsixDiameter : 6 * bound < Real.pi / Real.sqrt curvature := by
    calc
      6 * bound = (Real.pi / 2) / Real.sqrt curvature := by
        dsimp only [bound, comparisonMeshRadius]
        ring
      _ < Real.pi / Real.sqrt curvature :=
        (div_lt_div_iff_of_pos_right hsqrt).2 (by linarith [Real.pi_pos])
  have hpx : dist p x < 4 * bound := by
    have hpqStep := certificate.first_distance
    have hpxStep := certificate.whole_distance
    change dist p q = scale * (1 / (aligned.shared.mesh.count : ℝ)) at hpqStep
    change dist p x =
      2 * (scale * (1 / (aligned.shared.mesh.count : ℝ))) at hpxStep
    rw [hpqStep] at hpq
    rw [hpxStep]
    nlinarith
  have hdeltaSum : dist p x + dist p y < 6 * bound := by nlinarith
  obtain ⟨delta, hdeltaFirst⟩ :=
    exists_exactSphericalSideTriangle_of_direction
      (I := I) hdim hcurvature certificate.radialDirection
      certificate.radialDirection_norm certificate.radialDirection_whole_endpoint
      (hpx.trans (by nlinarith [hsixDiameter, hboundPos])).le
      (hpy.trans (by nlinarith [hsixDiameter, hboundPos])).le
      (hdeltaSum.trans hsixDiameter).le
  have hpxBound : dist p q + dist q x < Real.pi / Real.sqrt curvature := by
    nlinarith [hpq, hqx, hsixDiameter, hboundPos]
  have hpyBound : dist p y < Real.pi / Real.sqrt curvature := by
    nlinarith [hpy, hsixDiameter, hboundPos]
  have hqyBound : dist q y < Real.pi / Real.sqrt curvature := by
    nlinarith [hqy, hsixDiameter, hboundPos]
  let merged := intrinsicAlexandrovMerge (I := I)
    alpha beta gamma delta straight qY pY.unitForward
      (pY.unitForward_norm hpY) (pY.unitForward_endpoint hpY) hpY hqY
      halphaFirst halphaThird hbetaFirst hbetaThird
      (by
        change InnerProductGeometry.angle delta.firstDirection pY.unitForward =
          InnerProductGeometry.angle gammaExact.firstDirection gammaExact.thirdDirection
        rw [hdeltaFirst, hgammaFirst, hgammaThird]
        rfl)
      hpxBound hpyBound hqyBound
  refine ⟨merged, ?_, ?_⟩
  · exact hdeltaFirst
  · rfl

set_option maxHeartbeats 10000000 in
theorem ScaledAlignedUnitDirectionOrbitFanMesh.intrinsicRadialDiamondMerge_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius scale : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : ScaledAlignedUnitDirectionOrbitFanMesh (I := I)
      radius scale
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint (row + 1) column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
          (pinchingConstant (I := I) hdim cov htor)
          (aligned.gridPoint row column)
          (aligned.gridPoint (row + 2) column)
          (aligned.gridPoint (row + 1) (column + 1)),
        comparison.firstDirection =
            (aligned.straight row column hrow hcolumn.le).radialDirection ∧
          comparison.thirdDirection =
            (aligned.shared.diagonalEdge row column (by omega) hcolumn).unitForward := by
  by_cases hpY : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inl hpY
  by_cases hqY : aligned.gridPoint (row + 1) column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inr (Or.inl hqY)
  exact Or.inr (Or.inr (aligned.exists_intrinsicRadialDiamondMerge
    hdim cov htor hmet hpinch row column hrow hcolumn hpY hqY))

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem unequalRadiusGridPoint_eq_scaledGridPoint
    (firstRadius lastRadius : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) (count row column : ℕ) :
    squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        count row column =
      squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I)
          (hingeRadiusPath firstRadius lastRadius ((column : ℝ) / count))
          vertex directions)
        count row column := by
  change (unequalRadiusUnitDirectionOrbitGridState (I := I)
      firstRadius lastRadius vertex directions count row column).1 =
    (scaledUnitDirectionOrbitGridState (I := I)
      (hingeRadiusPath firstRadius lastRadius ((column : ℝ) / count))
      vertex directions count row column).1
  unfold unequalRadiusUnitDirectionOrbitGridState
    scaledUnitDirectionOrbitGridState
  congr 2
  ring

structure UnequalRadiusAlignedUnitDirectionOrbitFanMesh
    (radius firstRadius lastRadius bound : ℝ) (vertex : M)
    {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) where
  shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
    (unequalRadiusUnitDirectionOrbitFan (I := I)
      firstRadius lastRadius vertex directions)
  maxRadius_inverse_count_lt_radius_half :
    max firstRadius lastRadius * (1 / (shared.mesh.count : ℝ)) < radius / 2
  inverse_count_lt_half : 1 / (shared.mesh.count : ℝ) < 1 / 2
  antiDiagonalEdge : ∀ row column,
    row < shared.mesh.count → column < shared.mesh.count →
    CoherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        shared.mesh.count (row + 1) column)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        shared.mesh.count row (column + 1))
  straight : ∀ row column,
    row + 1 < shared.mesh.count → column ≤ shared.mesh.count →
    ScaledStraightRadialGridCertificate (I := I)
      (hingeRadiusPath firstRadius lastRadius
        ((column : ℝ) / shared.mesh.count))
      vertex directions shared.mesh.count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.gridPoint
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) : M :=
  squareGridVertex
    (unequalRadiusUnitDirectionOrbitFan (I := I)
      firstRadius lastRadius vertex directions)
    aligned.shared.mesh.count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.gridPoint_eq_scaled
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) :
    aligned.gridPoint row column =
      squareGridVertex
        (scaledUnitDirectionOrbitFan (I := I)
          (hingeRadiusPath firstRadius lastRadius
            ((column : ℝ) / aligned.shared.mesh.count))
          vertex directions)
        aligned.shared.mesh.count row column :=
  unequalRadiusGridPoint_eq_scaledGridPoint
    firstRadius lastRadius vertex directions aligned.shared.mesh.count row column

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
@[simp] theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.gridPoint_zero
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (column : ℕ) : aligned.gridPoint 0 column = vertex := by
  unfold gridPoint squareGridVertex
  rw [Nat.cast_zero, zero_div]
  exact unequalRadiusUnitDirectionOrbitFan_zero
    firstRadius lastRadius vertex directions _

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.top_first
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions) :
    aligned.gridPoint aligned.shared.mesh.count 0 =
      expMap (I := I) (M := M) vertex
        (firstRadius • (first : TangentSpace I vertex)) := by
  unfold gridPoint squareGridVertex
  rw [Nat.cast_zero, zero_div,
    div_self (by exact_mod_cast aligned.shared.mesh.count_pos.ne')]
  exact unequalRadiusUnitDirectionOrbitFan_first
    firstRadius lastRadius vertex directions

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.top_last
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions) :
    aligned.gridPoint aligned.shared.mesh.count aligned.shared.mesh.count =
      expMap (I := I) (M := M) vertex
        (lastRadius • (last : TangentSpace I vertex)) := by
  unfold gridPoint squareGridVertex
  rw [div_self (by exact_mod_cast aligned.shared.mesh.count_pos.ne')]
  exact unequalRadiusUnitDirectionOrbitFan_last
    firstRadius lastRadius vertex directions

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.radialDiamondPair
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    StraightMinimizingGeodesicEdgePair (I := I)
      (aligned.gridPoint row column)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint (row + 2) column) := by
  rw [aligned.gridPoint_eq_scaled row column,
    aligned.gridPoint_eq_scaled (row + 1) column,
    aligned.gridPoint_eq_scaled (row + 2) column]
  exact (aligned.straight row column hrow hcolumn).toGridPair

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.gridPoint_ne_radial_succ
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) column := by
  by_cases hnext : row + 1 < aligned.shared.mesh.count
  · exact (aligned.radialDiamondPair row column hnext hcolumn).first_ne_middle
  · have hrowPositive : 0 < row := by
      by_contra hrowZero
      have hrowEq : row = 0 := Nat.eq_zero_of_not_pos hrowZero
      subst row
      have hcountEq : aligned.shared.mesh.count = 1 := by omega
      have hinverse := aligned.inverse_count_lt_half
      rw [hcountEq] at hinverse
      norm_num at hinverse
    have hprevious :
        row - 1 + 1 < aligned.shared.mesh.count := by
      rw [Nat.sub_add_cancel hrowPositive]
      exact hrow
    have hpair :=
      (aligned.radialDiamondPair (row - 1) column hprevious hcolumn).middle_ne_last
    have hmiddleIndex : row - 1 + 1 = row :=
      Nat.sub_add_cancel hrowPositive
    have hlastIndex : row - 1 + 2 = row + 1 := by omega
    simpa only [hmiddleIndex, hlastIndex] using hpair

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.radialDirection
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    TangentSpace I (aligned.gridPoint row column) := by
  rw [aligned.gridPoint_eq_scaled row column]
  exact (aligned.straight row column hrow hcolumn).radialDirection

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.radialDirection_norm
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    ‖aligned.radialDirection row column hrow hcolumn‖ = 1 := by
  rw [aligned.gridPoint_eq_scaled row column]
  exact (aligned.straight row column hrow hcolumn).radialDirection_norm

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.radialDirection_first_endpoint
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    expMap (I := I) (M := M) (aligned.gridPoint row column)
        ((dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) column)) •
            aligned.radialDirection row column hrow hcolumn) =
      aligned.gridPoint (row + 1) column := by
  rw [aligned.gridPoint_eq_scaled row column,
    aligned.gridPoint_eq_scaled (row + 1) column]
  exact ScaledStraightRadialGridCertificate.radialDirection_first_endpoint
    (aligned.straight row column hrow hcolumn)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.radialDirection_whole_endpoint
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column ≤ aligned.shared.mesh.count) :
    expMap (I := I) (M := M) (aligned.gridPoint row column)
        ((dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 2) column)) •
            aligned.radialDirection row column hrow hcolumn) =
      aligned.gridPoint (row + 2) column := by
  rw [aligned.gridPoint_eq_scaled row column,
    aligned.gridPoint_eq_scaled (row + 2) column]
  exact ScaledStraightRadialGridCertificate.radialDirection_whole_endpoint
    (aligned.straight row column hrow hcolumn)

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.alphaTriangle
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint row column)
      (aligned.gridPoint (row + 1) (column + 1)) where
  firstSecond :=
    (aligned.radialDiamondPair row column hrow hcolumn.le).firstMiddle.reverse
  secondThird := aligned.shared.diagonalEdge row column (by omega) hcolumn
  thirdFirst := (aligned.shared.columnStepEdge
    (row + 1) column hrow.le hcolumn).reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.betaTriangle
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint (row + 2) column)
      (aligned.gridPoint (row + 1) (column + 1)) where
  firstSecond :=
    (aligned.radialDiamondPair row column hrow hcolumn.le).middleLast
  secondThird := aligned.antiDiagonalEdge (row + 1) column hrow hcolumn
  thirdFirst := (aligned.shared.columnStepEdge
    (row + 1) column hrow.le hcolumn).reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.gammaTriangle
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      (aligned.gridPoint row column)
      (aligned.gridPoint (row + 1) column)
      (aligned.gridPoint (row + 1) (column + 1)) where
  firstSecond :=
    (aligned.radialDiamondPair row column hrow hcolumn.le).firstMiddle
  secondThird := aligned.shared.columnStepEdge
    (row + 1) column hrow.le hcolumn
  thirdFirst :=
    (aligned.shared.diagonalEdge row column (by omega) hcolumn).reverse

set_option maxHeartbeats 10000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_intrinsicRadialDiamondMerge
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    (hpY : aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hqY : aligned.gridPoint (row + 1) column ≠
      aligned.gridPoint (row + 1) (column + 1)) :
    ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
        (pinchingConstant (I := I) hdim cov htor)
        (aligned.gridPoint row column)
        (aligned.gridPoint (row + 2) column)
        (aligned.gridPoint (row + 1) (column + 1)),
      comparison.firstDirection =
          aligned.radialDirection row column hrow hcolumn.le ∧
        comparison.thirdDirection =
          (aligned.shared.diagonalEdge row column (by omega) hcolumn).unitForward := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let bound := comparisonMeshRadius curvature
  let p := aligned.gridPoint row column
  let q := aligned.gridPoint (row + 1) column
  let x := aligned.gridPoint (row + 2) column
  let y := aligned.gridPoint (row + 1) (column + 1)
  let certificate := aligned.straight row column hrow hcolumn.le
  let straight := aligned.radialDiamondPair row column hrow hcolumn.le
  let pY := aligned.shared.diagonalEdge row column (by omega) hcolumn
  let qY := aligned.shared.columnStepEdge (row + 1) column hrow.le hcolumn
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hpq : dist p q < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.lowerRight row column (by omega) hcolumn).1
  have hpy : dist p y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.upperRight row column (by omega) hcolumn).1
  have hqy : dist q y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight row column (by omega) hcolumn).1
    exact (aligned.shared.mesh.upperRight row column (by omega) hcolumn).1
  have hqx : dist q x < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerLeft (row + 1) column hrow hcolumn).1
    exact (aligned.shared.mesh.lowerRight (row + 1) column hrow hcolumn).1
  have hxy : dist x y < 2 * bound := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight (row + 1) column hrow hcolumn).1
    exact (aligned.shared.mesh.upperLeft (row + 1) column hrow hcolumn).1
  have htwo := two_mul_comparisonMeshRadius_lt hcurvature
  have hsix := six_mul_comparisonMeshRadius_lt hcurvature
  have halphaPerimeter : dist q p + dist p y + dist y q <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm q p, dist_comm y q]
    nlinarith
  have hbetaPerimeter : dist q x + dist x y + dist y q <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm y q]
    nlinarith
  have hgammaPerimeter : dist p q + dist q y + dist y p <
      2 * Real.pi / Real.sqrt curvature := by
    rw [dist_comm y p]
    nlinarith
  obtain ⟨alpha, halphaFirst, halphaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.alphaTriangle row column hrow hcolumn)
      straight.first_ne_middle.symm hqY
      (by
        change dist q p < Real.pi / 2 / Real.sqrt curvature
        simpa only [dist_comm q p] using hpq.trans htwo)
      (hqy.trans htwo) halphaPerimeter
  obtain ⟨beta, hbetaFirst, hbetaThird⟩ :=
    exists_intrinsicSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.betaTriangle row column hrow hcolumn)
      straight.middle_ne_last hqY
      (hqx.trans htwo) (hqy.trans htwo) hbetaPerimeter
  obtain ⟨gammaExact, hgammaFirst, hgammaThird⟩ :=
    exists_exactSphericalComparisonTriangle_of_directions
      (I := I) hdim cov htor hmet hpinch
      (aligned.gammaTriangle row column hrow hcolumn).toMetricTriangle
      (aligned.radialDirection row column hrow hcolumn.le) pY.unitForward
      (aligned.radialDirection_norm row column hrow hcolumn.le)
      (pY.unitForward_norm hpY)
      (aligned.radialDirection_first_endpoint row column hrow hcolumn.le)
      (pY.unitForward_endpoint hpY)
      (hpq.trans htwo) (hpy.trans htwo) hgammaPerimeter
  let gamma := gammaExact.toIntrinsic straight.first_ne_middle hpY
  have hsqrt : 0 < Real.sqrt curvature := Real.sqrt_pos.2 hcurvature
  have hboundPos : 0 < bound := by
    dsimp only [bound, comparisonMeshRadius]
    positivity
  have hsixDiameter : 6 * bound < Real.pi / Real.sqrt curvature := by
    calc
      6 * bound = (Real.pi / 2) / Real.sqrt curvature := by
        dsimp only [bound, comparisonMeshRadius]
        ring
      _ < Real.pi / Real.sqrt curvature :=
        (div_lt_div_iff_of_pos_right hsqrt).2 (by linarith [Real.pi_pos])
  have hpx : dist p x < 4 * bound := by
    have hpqStep := certificate.first_distance
    have hpxStep := certificate.whole_distance
    rw [← aligned.gridPoint_eq_scaled row column,
      ← aligned.gridPoint_eq_scaled (row + 1) column] at hpqStep
    rw [← aligned.gridPoint_eq_scaled row column,
      ← aligned.gridPoint_eq_scaled (row + 2) column] at hpxStep
    change dist p q = hingeRadiusPath firstRadius lastRadius
      ((column : ℝ) / aligned.shared.mesh.count) *
        (1 / (aligned.shared.mesh.count : ℝ)) at hpqStep
    change dist p x = 2 * (hingeRadiusPath firstRadius lastRadius
      ((column : ℝ) / aligned.shared.mesh.count) *
        (1 / (aligned.shared.mesh.count : ℝ))) at hpxStep
    rw [hpqStep] at hpq
    rw [hpxStep]
    nlinarith
  have hdeltaSum : dist p x + dist p y < 6 * bound := by nlinarith
  obtain ⟨delta, hdeltaFirst⟩ :=
    exists_exactSphericalSideTriangle_of_direction
      (I := I) hdim hcurvature
      (aligned.radialDirection row column hrow hcolumn.le)
      (aligned.radialDirection_norm row column hrow hcolumn.le)
      (aligned.radialDirection_whole_endpoint row column hrow hcolumn.le)
      (hpx.trans (by nlinarith [hsixDiameter, hboundPos])).le
      (hpy.trans (by nlinarith [hsixDiameter, hboundPos])).le
      (hdeltaSum.trans hsixDiameter).le
  have hpxBound : dist p q + dist q x < Real.pi / Real.sqrt curvature := by
    nlinarith [hpq, hqx, hsixDiameter, hboundPos]
  have hpyBound : dist p y < Real.pi / Real.sqrt curvature := by
    nlinarith [hpy, hsixDiameter, hboundPos]
  have hqyBound : dist q y < Real.pi / Real.sqrt curvature := by
    nlinarith [hqy, hsixDiameter, hboundPos]
  let merged := intrinsicAlexandrovMerge (I := I)
    alpha beta gamma delta straight qY pY.unitForward
      (pY.unitForward_norm hpY) (pY.unitForward_endpoint hpY) hpY hqY
      halphaFirst halphaThird hbetaFirst hbetaThird
      (by
        change InnerProductGeometry.angle delta.firstDirection pY.unitForward =
          InnerProductGeometry.angle gammaExact.firstDirection gammaExact.thirdDirection
        rw [hdeltaFirst, hgammaFirst, hgammaThird]
        )
      hpxBound hpyBound hqyBound
  refine ⟨merged, ?_, ?_⟩
  · exact hdeltaFirst
  · rfl

set_option maxHeartbeats 10000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.intrinsicRadialDiamondMerge_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row + 1 < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint (row + 1) column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      ∃ comparison : IntrinsicSphericalComparisonTriangle (I := I)
          (pinchingConstant (I := I) hdim cov htor)
          (aligned.gridPoint row column)
          (aligned.gridPoint (row + 2) column)
          (aligned.gridPoint (row + 1) (column + 1)),
        comparison.firstDirection =
            aligned.radialDirection row column hrow hcolumn.le ∧
          comparison.thirdDirection =
            (aligned.shared.diagonalEdge row column (by omega) hcolumn).unitForward := by
  by_cases hpY : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inl hpY
  by_cases hqY : aligned.gridPoint (row + 1) column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inr (Or.inl hqY)
  exact Or.inr (Or.inr (aligned.exists_intrinsicRadialDiamondMerge
    hdim cov htor hmet hpinch row column hrow hcolumn hpY hqY))

set_option maxHeartbeats 5000000 in
omit [CompleteSpace E] in
theorem exists_unequalRadiusAlignedUnitDirectionOrbitFanMesh
    [ConnectedSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (radius : ℝ) (hradius : 0 < radius)
    (hcut : ∀ (p : M) (velocity : TangentSpace I p), ‖velocity‖ = 1 →
      radius ≤ cutTime (I := I) (M := M) p velocity)
    (firstRadius lastRadius : ℝ)
    (hfirstRadius : 0 < firstRadius) (hlastRadius : 0 < lastRadius)
    (bound : ℝ) (hbound : 0 < bound)
    (vertex : M) {first last : UnitTangentDirection (I := I) vertex}
    (directions : Path first last) :
    Nonempty (UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions) := by
  letI : PerfectSpace M :=
    perfectSpace_of_connected_positive_manifold_finrank (I := I) (by omega)
  let maximum := max firstRadius lastRadius
  have hmaximum : 0 < maximum := by
    dsimp only [maximum]
    exact hfirstRadius.trans_le (le_max_left _ _)
  let stepBound := min (radius / (2 * maximum)) (1 / 2)
  have hstepBound : 0 < stepBound := by
    dsimp only [stepBound]
    exact lt_min (div_pos hradius (by positivity)) (by norm_num)
  obtain ⟨mesh, hinverse⟩ :=
    exists_uniformPuncturedSquareMesh_with_step_bound
      (unequalRadiusUnitDirectionOrbitFan (I := I)
        firstRadius lastRadius vertex directions)
      (unequalRadiusUnitDirectionOrbitFan_continuous
        (I := I) firstRadius lastRadius vertex directions)
      bound stepBound hbound hstepBound
  let rowStepEdge := fun row column (_ : row < mesh.count)
      (_ : column ≤ mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        mesh.count row column)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        mesh.count (row + 1) column))
  let columnStepEdge := fun row column (_ : row ≤ mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        mesh.count row column)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        mesh.count row (column + 1)))
  let diagonalEdge := fun row column (_ : row < mesh.count)
      (_ : column < mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        mesh.count row column)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        mesh.count (row + 1) (column + 1)))
  let shared : SharedCoherentMinimizingGeodesicEdgeFanMesh (I := I) bound
      (unequalRadiusUnitDirectionOrbitFan (I := I)
        firstRadius lastRadius vertex directions) := {
    mesh := mesh
    rowStepEdge := rowStepEdge
    columnStepEdge := columnStepEdge
    diagonalEdge := diagonalEdge }
  have hmaximumInverse : maximum * (1 / (shared.mesh.count : ℝ)) < radius / 2 := by
    have hratio := hinverse.trans_le
      (min_le_left (radius / (2 * maximum)) (1 / 2))
    have hscaled := mul_lt_mul_of_pos_left hratio hmaximum
    calc
      maximum * (1 / (shared.mesh.count : ℝ)) <
          maximum * (radius / (2 * maximum)) := hscaled
      _ = radius / 2 := by field_simp
  have hinverseHalf : 1 / (shared.mesh.count : ℝ) < 1 / 2 :=
    hinverse.trans_le (min_le_right (radius / (2 * maximum)) (1 / 2))
  let antiDiagonalEdge := fun row column (_ : row < shared.mesh.count)
      (_ : column < shared.mesh.count) => Classical.choice
    (exists_coherentMinimizingGeodesicEdge (I := I)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        shared.mesh.count (row + 1) column)
      (squareGridVertex
        (unequalRadiusUnitDirectionOrbitFan (I := I)
          firstRadius lastRadius vertex directions)
        shared.mesh.count row (column + 1)))
  let straight := fun row column (_ : row + 1 < shared.mesh.count)
      (hcolumn : column ≤ shared.mesh.count) => Classical.choice
    (exists_scaledStraightRadialGridCertificate
      (I := I) radius hcut
      (hingeRadiusPath firstRadius lastRadius
        ((column : ℝ) / shared.mesh.count))
      (hingeRadiusPath_pos hfirstRadius hlastRadius (by
        constructor
        · positivity
        · apply (div_le_one (by exact_mod_cast shared.mesh.count_pos)).2
          exact_mod_cast hcolumn))
      vertex directions shared.mesh.count row column shared.mesh.count_pos (by
        have hscaleBound := hingeRadiusPath_le_max (firstRadius := firstRadius)
          (lastRadius := lastRadius) (parameter :=
            (column : ℝ) / shared.mesh.count) (by
              constructor
              · positivity
              · apply (div_le_one (by exact_mod_cast shared.mesh.count_pos)).2
                exact_mod_cast hcolumn)
        have hinverseNonnegative : 0 ≤ 1 / (shared.mesh.count : ℝ) := by positivity
        have hproduct := mul_le_mul_of_nonneg_right hscaleBound hinverseNonnegative
        dsimp only [maximum] at hmaximumInverse
        nlinarith))
  exact ⟨{
    shared := shared
    maxRadius_inverse_count_lt_radius_half := by
      simpa only [maximum] using hmaximumInverse
    inverse_count_lt_half := hinverseHalf
    antiDiagonalEdge := antiDiagonalEdge
    straight := straight }⟩

structure ExactScalarSphericalHinge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius opposite : ℝ)
    (firstDirection : V) where
  curvature_positive : 0 < curvature
  modelLastDirection : V
  first_unit : ‖firstDirection‖ = 1
  modelLast_unit : ‖modelLastDirection‖ = 1
  opposite_exact : modelHingeDistance curvature firstRadius lastRadius
    firstDirection modelLastDirection = opposite

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def ModelAttachment.DevelopedClosingHinge.toExactScalarSphericalHinge
    {Vmodel : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    {curvature firstRadius lastRadius actualOpposite angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    (hinge : ModelAttachment.DevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite angleBudget
      origin first last) :
    ExactScalarSphericalHinge curvature firstRadius lastRadius
      (modelSphereDistance curvature first last)
      (ModelAttachment.edgeDirection origin first) where
  curvature_positive := hinge.curvature_positive
  modelLastDirection := ModelAttachment.edgeDirection origin last
  first_unit :=
    ModelAttachment.edgeDirection_norm hinge.first_noncollinear
  modelLast_unit :=
    ModelAttachment.edgeDirection_norm hinge.last_noncollinear
  opposite_exact :=
    ModelAttachment.modelHingeDistance_edgeDirections_eq_modelSphereDistance
      hinge.curvature_positive hinge.origin_unit hinge.first_unit
      hinge.last_unit hinge.first_radius_exact hinge.last_radius_exact

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem ExactScalarSphericalHinge.modelDirections_linearIndependent
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    {firstDirection : V}
    (hinge : ExactScalarSphericalHinge curvature
      firstRadius lastRadius opposite firstDirection)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hsumBound :
      firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hlower : |lastRadius - firstRadius| < opposite)
    (hupper : opposite < firstRadius + lastRadius) :
    LinearIndependent ℝ ![firstDirection, hinge.modelLastDirection] := by
  have hne : firstDirection ≠ hinge.modelLastDirection := by
    intro hequal
    have hexact := hinge.opposite_exact
    rw [← hequal, modelHingeDistance_same firstDirection
      hinge.curvature_positive hinge.first_unit
      hfirstRadius hlastRadius hfirstBound hlastBound] at hexact
    linarith
  have hneNeg : firstDirection ≠ -hinge.modelLastDirection := by
    intro hequal
    have hmodel : hinge.modelLastDirection = -firstDirection := by
      have hneg := congrArg Neg.neg hequal
      simpa only [neg_neg] using hneg.symm
    have hexact := hinge.opposite_exact
    rw [hmodel, modelHingeDistance_antipodal firstDirection
      hinge.curvature_positive hinge.first_unit
      hfirstRadius hlastRadius hsumBound] at hexact
    linarith
  exact linearIndependent_unit_pair_of_ne_of_ne_neg
    hinge.first_unit hinge.modelLast_unit hne hneNeg

omit [CompleteSpace E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem tangentModelPolarAmbient_finrank (point : M) :
    Module.finrank ℝ (ModelPolarAmbient (TangentSpace I point)) =
      Module.finrank ℝ E + 1 := by
  letI : FiniteDimensional ℝ (TangentSpace I point) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I point).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I point).injective
  rw [ModelAttachment.finrank_modelPolarAmbient,
    (Submission.GeodesicODE.tangentToModelLinearEquiv I point).finrank_eq]
  omega

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def ExactScalarSphericalHinge.toExactModelSphericalTriangle
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    {firstDirection : V}
    (hinge : ExactScalarSphericalHinge curvature
      firstRadius lastRadius opposite firstDirection)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature) :
    ModelAttachment.ExactModelSphericalTriangle (V := V) curvature
      firstRadius lastRadius opposite where
  first := modelPolarPoint curvature 0 firstDirection
  second := modelPolarPoint curvature firstRadius firstDirection
  third := modelPolarPoint curvature lastRadius hinge.modelLastDirection
  first_unit := modelPolarPoint_norm curvature 0
    firstDirection hinge.first_unit
  second_unit := modelPolarPoint_norm curvature firstRadius
    firstDirection hinge.first_unit
  third_unit := modelPolarPoint_norm curvature lastRadius
    hinge.modelLastDirection hinge.modelLast_unit
  firstSecond_exact := modelHingeDistance_zero_left
    firstDirection firstDirection hinge.curvature_positive hinge.first_unit
    hfirstRadius hfirstBound
  firstThird_exact := modelHingeDistance_zero_left
    firstDirection hinge.modelLastDirection hinge.curvature_positive
    hinge.modelLast_unit hlastRadius hlastBound
  secondThird_exact := hinge.opposite_exact

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem ExactScalarSphericalHinge.toExactModelSphericalTriangle_certificates
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    {firstDirection : V}
    (hinge : ExactScalarSphericalHinge curvature
      firstRadius lastRadius opposite firstDirection)
    (hfirstRadius : 0 < firstRadius) (hlastRadius : 0 < lastRadius)
    (hfirstBound : firstRadius < Real.pi / 2 / Real.sqrt curvature)
    (hlastBound : lastRadius < Real.pi / 2 / Real.sqrt curvature)
    (hsumBound :
      firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hlower : |lastRadius - firstRadius| < opposite)
    (hupper : opposite < firstRadius + lastRadius) :
    let triangle := hinge.toExactModelSphericalTriangle
      hfirstRadius.le hlastRadius.le
      (hfirstBound.trans (by
        apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hinge.curvature_positive)
        linarith [Real.pi_pos])).le
      (hlastBound.trans (by
        apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hinge.curvature_positive)
        linarith [Real.pi_pos])).le
    (¬ ∃ scalar : ℝ, triangle.second = scalar • triangle.first) ∧
      ModelAttachment.normalResidual triangle.first triangle.second
        triangle.third ≠ 0 := by
  dsimp only
  apply ModelAttachment.modelPolarPoint_triple_certificates
    hinge.curvature_positive hfirstRadius hlastRadius hfirstBound hlastBound
  exact hinge.modelDirections_linearIndependent
    hfirstRadius.le hlastRadius.le
    (hfirstBound.trans (by
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hinge.curvature_positive)
      linarith [Real.pi_pos])).le
    (hlastBound.trans (by
      apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hinge.curvature_positive)
      linarith [Real.pi_pos])).le
    hsumBound hlower hupper

set_option maxHeartbeats 3000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_exactScalarSphericalHinge_of_side_bounds
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    (first orthogonal : V)
    (hcurvature : 0 < curvature)
    (hfirstUnit : ‖first‖ = 1) (horthogonalUnit : ‖orthogonal‖ = 1)
    (horthogonal : inner ℝ first orthogonal = 0)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hsumBound : firstRadius + lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hlower : |lastRadius - firstRadius| ≤ opposite)
    (hupper : opposite ≤ firstRadius + lastRadius) :
    Nonempty (ExactScalarSphericalHinge curvature
      firstRadius lastRadius opposite first) := by
  obtain ⟨angle, _, hmodelLastUnit, hoppositeExact⟩ :=
    exists_modelHingeDirection_of_side_bounds first orthogonal
      hcurvature hfirstUnit horthogonalUnit horthogonal
      hfirstRadius hlastRadius hfirstBound hlastBound hsumBound hlower hupper
  exact ⟨{
    curvature_positive := hcurvature
    modelLastDirection := rotateOrthonormalDirection first orthogonal angle
    first_unit := hfirstUnit
    modelLast_unit := hmodelLastUnit
    opposite_exact := hoppositeExact }⟩

set_option maxHeartbeats 4000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exists_exactScalarSphericalHinge_of_perimeter
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    (first orthogonal : V)
    (hcurvature : 0 < curvature)
    (hfirstUnit : ‖first‖ = 1) (horthogonalUnit : ‖orthogonal‖ = 1)
    (horthogonal : inner ℝ first orthogonal = 0)
    (hfirstRadius : 0 ≤ firstRadius) (hlastRadius : 0 ≤ lastRadius)
    (hfirstBound : firstRadius ≤ Real.pi / Real.sqrt curvature)
    (hlastBound : lastRadius ≤ Real.pi / Real.sqrt curvature)
    (hlower : |lastRadius - firstRadius| ≤ opposite)
    (hupper : opposite ≤ firstRadius + lastRadius)
    (hperimeter : firstRadius + lastRadius + opposite ≤
      2 * (Real.pi / Real.sqrt curvature)) :
    Nonempty (ExactScalarSphericalHinge curvature
      firstRadius lastRadius opposite first) := by
  let diameter := Real.pi / Real.sqrt curvature
  by_cases hshort : firstRadius + lastRadius ≤ diameter
  · exact exists_exactScalarSphericalHinge_of_side_bounds first orthogonal
      hcurvature hfirstUnit horthogonalUnit horthogonal
      hfirstRadius hlastRadius hfirstBound hlastBound hshort hlower hupper
  have hnegativeUnit : ‖-first‖ = 1 := by
    rw [norm_neg, hfirstUnit]
  have hnegativeOrthogonal : inner ℝ (-first) orthogonal = 0 := by
    rw [inner_neg_left, horthogonal, neg_zero]
  have hdiameterNonnegative : 0 ≤ diameter := by
    dsimp only [diameter]
    positivity
  have hfirstComplementNonnegative : 0 ≤ diameter - firstRadius := by
    exact sub_nonneg.mpr hfirstBound
  have hlastComplementNonnegative : 0 ≤ diameter - lastRadius := by
    exact sub_nonneg.mpr hlastBound
  have hfirstComplementBound : diameter - firstRadius ≤ diameter := by
    linarith
  have hlastComplementBound : diameter - lastRadius ≤ diameter := by
    linarith
  have hcomplementSum :
      (diameter - firstRadius) + (diameter - lastRadius) ≤ diameter := by
    have hlong : diameter < firstRadius + lastRadius := lt_of_not_ge hshort
    linarith
  have hcomplementLower :
      |(diameter - lastRadius) - (diameter - firstRadius)| ≤ opposite := by
    rw [show (diameter - lastRadius) - (diameter - firstRadius) =
      -(lastRadius - firstRadius) by ring, abs_neg]
    exact hlower
  have hcomplementUpper : opposite ≤
      (diameter - firstRadius) + (diameter - lastRadius) := by
    dsimp only [diameter] at hperimeter ⊢
    linarith
  obtain ⟨complement⟩ :=
    exists_exactScalarSphericalHinge_of_side_bounds (-first) orthogonal
      hcurvature hnegativeUnit horthogonalUnit hnegativeOrthogonal
      hfirstComplementNonnegative hlastComplementNonnegative
      hfirstComplementBound hlastComplementBound hcomplementSum
      hcomplementLower hcomplementUpper
  let modelLastDirection := -complement.modelLastDirection
  have hmodelLastUnit : ‖modelLastDirection‖ = 1 := by
    dsimp only [modelLastDirection]
    rw [norm_neg, complement.modelLast_unit]
  have hoppositeExact : modelHingeDistance curvature
      firstRadius lastRadius first modelLastDirection = opposite := by
    calc
      modelHingeDistance curvature firstRadius lastRadius
          first modelLastDirection =
        modelHingeDistance curvature
          (diameter - firstRadius) (diameter - lastRadius)
          (-first) (-modelLastDirection) := by
            dsimp only [diameter]
            exact (modelHingeDistance_complementaryRadii hcurvature
              firstRadius lastRadius first modelLastDirection).symm
      _ = modelHingeDistance curvature
          (diameter - firstRadius) (diameter - lastRadius)
          (-first) complement.modelLastDirection := by
            simp only [modelLastDirection, neg_neg]
      _ = opposite := complement.opposite_exact
  exact ⟨{
    curvature_positive := hcurvature
    modelLastDirection := modelLastDirection
    first_unit := hfirstUnit
    modelLast_unit := hmodelLastUnit
    opposite_exact := hoppositeExact }⟩

structure ScalarIntrinsicSphericalHinge
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (curvature firstRadius lastRadius opposite : ℝ)
    (firstDirection lastDirection : V)
    extends ExactScalarSphericalHinge curvature firstRadius lastRadius opposite
      firstDirection where
  last_unit : ‖lastDirection‖ = 1
  included_angle_le : InnerProductGeometry.angle
      firstDirection toExactScalarSphericalHinge.modelLastDirection ≤
    InnerProductGeometry.angle firstDirection lastDirection

structure BidirectionalIntrinsicSphericalTriangle
    {Vfirst Vsecond : Type*}
    [NormedAddCommGroup Vfirst] [InnerProductSpace ℝ Vfirst]
    [NormedAddCommGroup Vsecond] [InnerProductSpace ℝ Vsecond]
    (curvature firstSecond firstThird secondThird : ℝ)
    (firstToSecond firstToThird : Vfirst)
    (secondToFirst secondToThird : Vsecond) where
  atFirst : ScalarIntrinsicSphericalHinge curvature
    firstSecond firstThird secondThird firstToSecond firstToThird
  atSecond : ScalarIntrinsicSphericalHinge curvature
    firstSecond secondThird firstThird secondToFirst secondToThird

structure TridirectionalIntrinsicSphericalTriangle
    {Vfirst Vsecond Vthird : Type*}
    [NormedAddCommGroup Vfirst] [InnerProductSpace ℝ Vfirst]
    [NormedAddCommGroup Vsecond] [InnerProductSpace ℝ Vsecond]
    [NormedAddCommGroup Vthird] [InnerProductSpace ℝ Vthird]
    (curvature firstSecond firstThird secondThird : ℝ)
    (firstToSecond firstToThird : Vfirst)
    (secondToFirst secondToThird : Vsecond)
    (thirdToFirst thirdToSecond : Vthird)
    extends BidirectionalIntrinsicSphericalTriangle
      curvature firstSecond firstThird secondThird
      firstToSecond firstToThird secondToFirst secondToThird where
  atThird : ScalarIntrinsicSphericalHinge curvature
    firstThird secondThird firstSecond thirdToFirst thirdToSecond

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def ModelAttachment.DevelopedClosingHinge.toScalarIntrinsicSphericalHinge
    {Vmodel : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    {curvature firstRadius lastRadius actualOpposite angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    (hinge : ModelAttachment.DevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite angleBudget
      origin first last) :
    ScalarIntrinsicSphericalHinge curvature firstRadius lastRadius
      (modelSphereDistance curvature first last)
      (ModelAttachment.edgeDirection origin first)
      (ModelAttachment.edgeDirection origin last) where
  toExactScalarSphericalHinge := hinge.toExactScalarSphericalHinge
  last_unit :=
    ModelAttachment.edgeDirection_norm hinge.last_noncollinear
  included_angle_le := le_rfl

structure SynchronizedDevelopedClosingHinge
    {Vmodel Vscalar : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Vscalar] [InnerProductSpace ℝ Vscalar]
    (curvature firstRadius lastRadius actualOpposite closingBound angleBudget : ℝ)
    (origin first last : ModelPolarAmbient Vmodel)
    (scalarFirst scalarLast : Vscalar) where
  developed : ModelAttachment.DevelopedClosingHinge
    curvature firstRadius lastRadius actualOpposite angleBudget
    origin first last
  scalar : ScalarIntrinsicSphericalHinge
    curvature firstRadius lastRadius closingBound scalarFirst scalarLast
  closing_chord_exact :
    modelSphereDistance curvature first last = closingBound
  developed_angle_eq :
    InnerProductGeometry.angle
        (ModelAttachment.edgeDirection origin first)
        (ModelAttachment.edgeDirection origin last) =
      InnerProductGeometry.angle
        scalarFirst scalar.toExactScalarSphericalHinge.modelLastDirection

namespace SynchronizedDevelopedClosingHinge

theorem actualOpposite_le_closingBound
    {Vmodel Vscalar : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Vscalar] [InnerProductSpace ℝ Vscalar]
    {curvature firstRadius lastRadius actualOpposite closingBound angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    {scalarFirst scalarLast : Vscalar}
    (hinge : SynchronizedDevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite closingBound angleBudget
      origin first last scalarFirst scalarLast) :
    actualOpposite ≤ closingBound :=
  hinge.developed.opposite_dominated.trans_eq hinge.closing_chord_exact

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def ofExactScalarHinge
    {Vmodel Vscalar : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Vscalar] [InnerProductSpace ℝ Vscalar]
    {curvature firstRadius lastRadius actualOpposite closingBound angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    {scalarFirst : Vscalar}
    (developed : ModelAttachment.DevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite angleBudget
      origin first last)
    (scalar : ExactScalarSphericalHinge
      curvature firstRadius lastRadius closingBound scalarFirst)
    (hchord :
      modelSphereDistance curvature first last = closingBound)
    (hangle :
      InnerProductGeometry.angle
          (ModelAttachment.edgeDirection origin first)
          (ModelAttachment.edgeDirection origin last) =
        InnerProductGeometry.angle scalarFirst scalar.modelLastDirection) :
    SynchronizedDevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite closingBound angleBudget
      origin first last scalarFirst scalar.modelLastDirection where
  developed := developed
  scalar := {
    toExactScalarSphericalHinge := scalar
    last_unit := scalar.modelLast_unit
    included_angle_le := le_rfl }
  closing_chord_exact := hchord
  developed_angle_eq := hangle

noncomputable def IsStrict
    {Vmodel Vscalar : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Vscalar] [InnerProductSpace ℝ Vscalar]
    {curvature firstRadius lastRadius actualOpposite closingBound angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    {scalarFirst scalarLast : Vscalar}
    (hinge : SynchronizedDevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite closingBound angleBudget
      origin first last scalarFirst scalarLast) : Prop :=
  hinge.developed.IsStrict

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def transport
    {Vmodel Wmodel Vscalar : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Wmodel] [InnerProductSpace ℝ Wmodel]
    [NormedAddCommGroup Vscalar] [InnerProductSpace ℝ Vscalar]
    {curvature firstRadius lastRadius actualOpposite closingBound angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    {scalarFirst scalarLast : Vscalar}
    (hinge : SynchronizedDevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite closingBound angleBudget
      origin first last scalarFirst scalarLast)
    (isometry :
      ModelPolarAmbient Vmodel ≃ₗᵢ[ℝ] ModelPolarAmbient Wmodel) :
    SynchronizedDevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite closingBound angleBudget
      (isometry origin) (isometry first) (isometry last)
      scalarFirst scalarLast := by
  refine {
    developed := hinge.developed.transport isometry
    scalar := hinge.scalar
    closing_chord_exact := ?_
    developed_angle_eq := ?_ }
  · calc
      modelSphereDistance curvature (isometry first) (isometry last) =
          modelSphereDistance curvature first last := by
            unfold modelSphereDistance
            rw [LinearIsometryEquiv.inner_map_map]
      _ = closingBound := hinge.closing_chord_exact
  · rw [ModelAttachment.edgeDirection_map,
      ModelAttachment.edgeDirection_map]
    change InnerProductGeometry.angle
        (isometry.toLinearIsometry
          (ModelAttachment.edgeDirection origin first))
        (isometry.toLinearIsometry
          (ModelAttachment.edgeDirection origin last)) =
      InnerProductGeometry.angle
        scalarFirst hinge.scalar.toExactScalarSphericalHinge.modelLastDirection
    rw [isometry.toLinearIsometry.angle_map]
    exact hinge.developed_angle_eq

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem IsStrict.transport
    {Vmodel Wmodel Vscalar : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Wmodel] [InnerProductSpace ℝ Wmodel]
    [NormedAddCommGroup Vscalar] [InnerProductSpace ℝ Vscalar]
    {curvature firstRadius lastRadius actualOpposite closingBound angleBudget : ℝ}
    {origin first last : ModelPolarAmbient Vmodel}
    {scalarFirst scalarLast : Vscalar}
    (hinge : SynchronizedDevelopedClosingHinge
      curvature firstRadius lastRadius actualOpposite closingBound angleBudget
      origin first last scalarFirst scalarLast)
    (hstrict : SynchronizedDevelopedClosingHinge.IsStrict hinge)
    (isometry :
      ModelPolarAmbient Vmodel ≃ₗᵢ[ℝ] ModelPolarAmbient Wmodel) :
    SynchronizedDevelopedClosingHinge.IsStrict
      (SynchronizedDevelopedClosingHinge.transport hinge isometry) :=
  ModelAttachment.DevelopedClosingHinge.IsStrict.transport
    hinge.developed hstrict isometry

end SynchronizedDevelopedClosingHinge

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def BidirectionalIntrinsicSphericalTriangle.toExactModelAtFirst
    {Vfirst Vsecond : Type*}
    [NormedAddCommGroup Vfirst] [InnerProductSpace ℝ Vfirst]
    [NormedAddCommGroup Vsecond] [InnerProductSpace ℝ Vsecond]
    {curvature firstSecond firstThird secondThird : ℝ}
    {firstToSecond firstToThird : Vfirst}
    {secondToFirst secondToThird : Vsecond}
    (triangle : BidirectionalIntrinsicSphericalTriangle curvature
      firstSecond firstThird secondThird
      firstToSecond firstToThird secondToFirst secondToThird)
    (hfirstSecond : 0 ≤ firstSecond) (hfirstThird : 0 ≤ firstThird)
    (hfirstSecondBound : firstSecond ≤ Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird ≤ Real.pi / Real.sqrt curvature) :
    ModelAttachment.ExactModelSphericalTriangle (V := Vfirst) curvature
      firstSecond firstThird secondThird :=
  triangle.atFirst.toExactScalarSphericalHinge.toExactModelSphericalTriangle
    hfirstSecond hfirstThird hfirstSecondBound hfirstThirdBound

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def BidirectionalIntrinsicSphericalTriangle.toExactModelAtSecondReordered
    {Vfirst Vsecond : Type*}
    [NormedAddCommGroup Vfirst] [InnerProductSpace ℝ Vfirst]
    [NormedAddCommGroup Vsecond] [InnerProductSpace ℝ Vsecond]
    {curvature firstSecond firstThird secondThird : ℝ}
    {firstToSecond firstToThird : Vfirst}
    {secondToFirst secondToThird : Vsecond}
    (triangle : BidirectionalIntrinsicSphericalTriangle curvature
      firstSecond firstThird secondThird
      firstToSecond firstToThird secondToFirst secondToThird)
    (hfirstSecond : 0 ≤ firstSecond) (hsecondThird : 0 ≤ secondThird)
    (hfirstSecondBound : firstSecond ≤ Real.pi / Real.sqrt curvature)
    (hsecondThirdBound : secondThird ≤ Real.pi / Real.sqrt curvature) :
    ModelAttachment.ExactModelSphericalTriangle (V := Vsecond) curvature
      secondThird firstSecond firstThird :=
  (triangle.atSecond.toExactScalarSphericalHinge.toExactModelSphericalTriangle
    hfirstSecond hsecondThird hfirstSecondBound hsecondThirdBound).reverse.rotate

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def ExactSphericalComparisonTriangle.toScalarIntrinsic
    {curvature : ℝ} {first second third : M}
    {triangle : OrientedMinimizingMetricTriangle first second third}
    (comparison : ExactSphericalComparisonTriangle (I := I)
      curvature first second third triangle)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third) :
    ScalarIntrinsicSphericalHinge curvature
      (dist first second) (dist first third) (dist second third)
      comparison.firstDirection comparison.thirdDirection where
  curvature_positive := comparison.curvature_positive
  modelLastDirection := comparison.modelThirdDirection
  first_unit := comparison.first_unit
  modelLast_unit := comparison.modelThird_unit
  opposite_exact := comparison.opposite_exact
  last_unit := comparison.third_unit
  included_angle_le := comparison.includedAngle_le hfirstSecond hfirstThird

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def OrientedCoherentMinimizingGeodesicTriangle.rebaseSecond
    {first second third : M}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      second first third where
  firstSecond := triangle.firstSecond.reverse
  secondThird := triangle.thirdFirst.reverse
  thirdFirst := triangle.secondThird.reverse

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
noncomputable def OrientedCoherentMinimizingGeodesicTriangle.rebaseThird
    {first second third : M}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third) :
    OrientedCoherentMinimizingGeodesicTriangle (I := I)
      third first second where
  firstSecond := triangle.thirdFirst
  secondThird := triangle.firstSecond
  thirdFirst := triangle.secondThird

set_option maxHeartbeats 5000000 in
theorem exists_bidirectionalIntrinsicSphericalTriangle_of_coherent
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {first second third : M}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    (hfirstSecondBound : dist first second < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hfirstThirdBound : dist first third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hsecondThirdBound : dist second third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hperimeter : dist first second + dist second third + dist third first <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    Nonempty (BidirectionalIntrinsicSphericalTriangle
      (pinchingConstant (I := I) hdim cov htor)
      (dist first second) (dist first third) (dist second third)
      triangle.firstSecond.unitForward triangle.thirdFirst.reverse.unitForward
      triangle.firstSecond.reverse.unitForward triangle.secondThird.unitForward) := by
  obtain ⟨atFirst, hfirstDirection, hfirstThirdDirection⟩ :=
    exists_exactSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch triangle hfirstSecond hfirstThird
      hfirstSecondBound hfirstThirdBound hperimeter
  let rebased := triangle.rebaseSecond
  have hrebasedPerimeter : dist second first + dist first third + dist third second <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
    simpa only [dist_comm first second, dist_comm first third, dist_comm second third,
      add_comm, add_left_comm, add_assoc] using hperimeter
  obtain ⟨atSecond, hsecondDirection, hsecondThirdDirection⟩ :=
    exists_exactSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch rebased hfirstSecond.symm hsecondThird
      (by simpa only [dist_comm] using hfirstSecondBound)
      hsecondThirdBound hrebasedPerimeter
  refine ⟨{
    atFirst := ?_
    atSecond := ?_ }⟩
  · simpa only [hfirstDirection, hfirstThirdDirection] using
      atFirst.toScalarIntrinsic hfirstSecond hfirstThird
  · have hscalar := atSecond.toScalarIntrinsic hfirstSecond.symm hsecondThird
    have hsecondThirdReverse :
        triangle.secondThird.reverse.reverse.unitForward =
          triangle.secondThird.unitForward := rfl
    simpa only [rebased, OrientedCoherentMinimizingGeodesicTriangle.rebaseSecond,
      hsecondDirection, hsecondThirdDirection, dist_comm first second,
      dist_comm first third, dist_comm second third, hsecondThirdReverse] using hscalar

set_option maxHeartbeats 7000000 in
theorem exists_tridirectionalIntrinsicSphericalTriangle_of_coherent
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {first second third : M}
    (triangle : OrientedCoherentMinimizingGeodesicTriangle
      (I := I) first second third)
    (hfirstSecond : first ≠ second) (hfirstThird : first ≠ third)
    (hsecondThird : second ≠ third)
    (hfirstSecondBound : dist first second < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hfirstThirdBound : dist first third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hsecondThirdBound : dist second third < Real.pi / 2 /
      Real.sqrt (pinchingConstant (I := I) hdim cov htor))
    (hperimeter : dist first second + dist second third + dist third first <
      2 * Real.pi / Real.sqrt (pinchingConstant (I := I) hdim cov htor)) :
    Nonempty (TridirectionalIntrinsicSphericalTriangle
      (pinchingConstant (I := I) hdim cov htor)
      (dist first second) (dist first third) (dist second third)
      triangle.firstSecond.unitForward triangle.thirdFirst.reverse.unitForward
      triangle.firstSecond.reverse.unitForward triangle.secondThird.unitForward
      triangle.thirdFirst.unitForward triangle.secondThird.reverse.unitForward) := by
  obtain ⟨atFirstSecond⟩ :=
    exists_bidirectionalIntrinsicSphericalTriangle_of_coherent
      hdim cov htor hmet hpinch triangle
      hfirstSecond hfirstThird hsecondThird
      hfirstSecondBound hfirstThirdBound hsecondThirdBound hperimeter
  let rebased := triangle.rebaseThird
  have hrebasedPerimeter :
      dist third first + dist first second + dist second third <
        2 * Real.pi /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
    simpa only [dist_comm first third, add_comm, add_left_comm, add_assoc]
      using hperimeter
  obtain ⟨atThird, hthirdFirstDirection, hthirdSecondDirection⟩ :=
    exists_exactSphericalComparisonTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch rebased
      hfirstThird.symm hsecondThird.symm
      (by simpa only [dist_comm] using hfirstThirdBound)
      (by simpa only [dist_comm] using hsecondThirdBound)
      hrebasedPerimeter
  refine ⟨{
    toBidirectionalIntrinsicSphericalTriangle := atFirstSecond
    atThird := ?_ }⟩
  have hscalar :=
    atThird.toScalarIntrinsic hfirstThird.symm hsecondThird.symm
  simpa only [rebased, OrientedCoherentMinimizingGeodesicTriangle.rebaseThird,
    hthirdFirstDirection, hthirdSecondDirection,
    dist_comm first second, dist_comm first third, dist_comm second third]
    using hscalar

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exactScalarSphericalHinge_snap
    {Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep firstThird middleThird lastThird : ℝ}
    {alphaFirst : Valpha} {betaFirst : Vbeta}
    {gammaFirst : Vgamma} {deltaFirst : Vdelta}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (alpha : ExactScalarSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst)
    (beta : ExactScalarSphericalHinge curvature
      lastStep middleThird lastThird betaFirst)
    (gamma : ExactScalarSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst)
    (delta : ExactScalarSphericalHinge curvature
      (firstStep + lastStep) firstThird lastThird deltaFirst)
    (hadmissible :
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
        InnerProductGeometry.angle betaFirst beta.modelLastDirection ≤
          Real.pi) :
    InnerProductGeometry.angle deltaFirst delta.modelLastDirection ≤
      InnerProductGeometry.angle gammaFirst gamma.modelLastDirection := by
  exact modelHingeDistance_snap_angle_le delta.curvature_positive
    hfirstStep hlastStep hfirstThird hmiddleThird
    hstepBound hfirstThirdBound hmiddleThirdBound
    alpha.first_unit alpha.modelLast_unit
    beta.first_unit beta.modelLast_unit
    gamma.first_unit gamma.modelLast_unit
    delta.first_unit delta.modelLast_unit
    alpha.opposite_exact gamma.opposite_exact beta.opposite_exact
    delta.opposite_exact hadmissible

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem exactScalarSphericalHinge_snap_strict
    {Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep firstThird middleThird lastThird : ℝ}
    {alphaFirst : Valpha} {betaFirst : Vbeta}
    {gammaFirst : Vgamma} {deltaFirst : Vdelta}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (alpha : ExactScalarSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst)
    (beta : ExactScalarSphericalHinge curvature
      lastStep middleThird lastThird betaFirst)
    (gamma : ExactScalarSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst)
    (delta : ExactScalarSphericalHinge curvature
      (firstStep + lastStep) firstThird lastThird deltaFirst)
    (hadmissible :
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
        InnerProductGeometry.angle betaFirst beta.modelLastDirection <
          Real.pi) :
    InnerProductGeometry.angle deltaFirst delta.modelLastDirection <
      InnerProductGeometry.angle gammaFirst gamma.modelLastDirection := by
  exact modelHingeDistance_snap_angle_lt delta.curvature_positive
    hfirstStep hlastStep hfirstThird hmiddleThird
    hstepBound hfirstThirdBound hmiddleThirdBound
    alpha.first_unit alpha.modelLast_unit
    beta.first_unit beta.modelLast_unit
    gamma.first_unit gamma.modelLast_unit
    delta.first_unit delta.modelLast_unit
    alpha.opposite_exact gamma.opposite_exact beta.opposite_exact
    delta.opposite_exact hadmissible

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem scalarIntrinsicSphericalHinge_snap
    {Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep combined firstThird middleThird lastThird : ℝ}
    {alphaFirst alphaLast : Valpha} {betaFirst betaLast : Vbeta}
    {gammaFirst gammaLast : Vgamma} {deltaFirst : Vdelta}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hcombined : combined = firstStep + lastStep)
    (hactualAngleSum :
      InnerProductGeometry.angle alphaFirst alphaLast +
        InnerProductGeometry.angle betaFirst betaLast = Real.pi)
    (alpha : ScalarIntrinsicSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst alphaLast)
    (beta : ScalarIntrinsicSphericalHinge curvature
      lastStep middleThird lastThird betaFirst betaLast)
    (gamma : ScalarIntrinsicSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst gammaLast)
    (delta : ExactScalarSphericalHinge curvature
      combined firstThird lastThird deltaFirst) :
    InnerProductGeometry.angle deltaFirst delta.modelLastDirection ≤
      InnerProductGeometry.angle gammaFirst gammaLast := by
  have hmodelAngleSum :
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
        InnerProductGeometry.angle betaFirst beta.modelLastDirection ≤ Real.pi := by
    calc
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
          InnerProductGeometry.angle betaFirst beta.modelLastDirection ≤
        InnerProductGeometry.angle alphaFirst alphaLast +
          InnerProductGeometry.angle betaFirst betaLast :=
            add_le_add alpha.included_angle_le beta.included_angle_le
      _ = Real.pi := hactualAngleSum
  have hsnap :
      InnerProductGeometry.angle deltaFirst delta.modelLastDirection ≤
        InnerProductGeometry.angle gammaFirst gamma.modelLastDirection := by
    apply modelHingeDistance_snap_angle_le delta.curvature_positive
      hfirstStep hlastStep hfirstThird hmiddleThird
      hstepBound hfirstThirdBound hmiddleThirdBound
      alpha.first_unit alpha.modelLast_unit beta.first_unit beta.modelLast_unit
      gamma.first_unit gamma.modelLast_unit delta.first_unit delta.modelLast_unit
    · exact alpha.opposite_exact
    · exact gamma.opposite_exact
    · exact beta.opposite_exact
    · simpa only [← hcombined] using delta.opposite_exact
    · exact hmodelAngleSum
  exact hsnap.trans gamma.included_angle_le

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def ScalarIntrinsicSphericalHinge.IsStrict
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {curvature firstRadius lastRadius opposite : ℝ}
    {firstDirection lastDirection : V}
    (hinge : ScalarIntrinsicSphericalHinge curvature
      firstRadius lastRadius opposite firstDirection lastDirection) : Prop :=
  InnerProductGeometry.angle firstDirection hinge.modelLastDirection <
    InnerProductGeometry.angle firstDirection lastDirection

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem scalarIntrinsicSphericalHinge_snap_le_model
    {Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep combined firstThird middleThird lastThird : ℝ}
    {alphaFirst alphaLast : Valpha} {betaFirst betaLast : Vbeta}
    {gammaFirst gammaLast : Vgamma} {deltaFirst : Vdelta}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hcombined : combined = firstStep + lastStep)
    (hactualAngleSum :
      InnerProductGeometry.angle alphaFirst alphaLast +
        InnerProductGeometry.angle betaFirst betaLast = Real.pi)
    (alpha : ScalarIntrinsicSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst alphaLast)
    (beta : ScalarIntrinsicSphericalHinge curvature
      lastStep middleThird lastThird betaFirst betaLast)
    (gamma : ScalarIntrinsicSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst gammaLast)
    (delta : ExactScalarSphericalHinge curvature
      combined firstThird lastThird deltaFirst) :
    InnerProductGeometry.angle deltaFirst delta.modelLastDirection ≤
      InnerProductGeometry.angle gammaFirst gamma.modelLastDirection := by
  apply modelHingeDistance_snap_angle_le delta.curvature_positive
    hfirstStep hlastStep hfirstThird hmiddleThird
    hstepBound hfirstThirdBound hmiddleThirdBound
    alpha.first_unit alpha.modelLast_unit beta.first_unit beta.modelLast_unit
    gamma.first_unit gamma.modelLast_unit delta.first_unit delta.modelLast_unit
  · exact alpha.opposite_exact
  · exact gamma.opposite_exact
  · exact beta.opposite_exact
  · simpa only [← hcombined] using delta.opposite_exact
  · calc
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
          InnerProductGeometry.angle betaFirst beta.modelLastDirection ≤
        InnerProductGeometry.angle alphaFirst alphaLast +
          InnerProductGeometry.angle betaFirst betaLast :=
            add_le_add alpha.included_angle_le beta.included_angle_le
      _ = Real.pi := hactualAngleSum

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem scalarIntrinsicSphericalHinge_snap_lt_of_modelAngleSum
    {Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep combined firstThird middleThird lastThird : ℝ}
    {alphaFirst alphaLast : Valpha} {betaFirst betaLast : Vbeta}
    {gammaFirst gammaLast : Vgamma} {deltaFirst : Vdelta}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hcombined : combined = firstStep + lastStep)
    (alpha : ScalarIntrinsicSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst alphaLast)
    (beta : ScalarIntrinsicSphericalHinge curvature
      lastStep middleThird lastThird betaFirst betaLast)
    (gamma : ScalarIntrinsicSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst gammaLast)
    (delta : ExactScalarSphericalHinge curvature
      combined firstThird lastThird deltaFirst)
    (hmodelAngleSum :
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
        InnerProductGeometry.angle betaFirst beta.modelLastDirection < Real.pi) :
    InnerProductGeometry.angle deltaFirst delta.modelLastDirection <
      InnerProductGeometry.angle gammaFirst gammaLast := by
  have hsnap :
      InnerProductGeometry.angle deltaFirst delta.modelLastDirection <
        InnerProductGeometry.angle gammaFirst gamma.modelLastDirection := by
    apply modelHingeDistance_snap_angle_lt delta.curvature_positive
      hfirstStep hlastStep hfirstThird hmiddleThird
      hstepBound hfirstThirdBound hmiddleThirdBound
      alpha.first_unit alpha.modelLast_unit beta.first_unit beta.modelLast_unit
      gamma.first_unit gamma.modelLast_unit delta.first_unit delta.modelLast_unit
    · exact alpha.opposite_exact
    · exact gamma.opposite_exact
    · exact beta.opposite_exact
    · simpa only [← hcombined] using delta.opposite_exact
    · exact hmodelAngleSum
  exact hsnap.trans_le gamma.included_angle_le

set_option maxHeartbeats 1500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem scalarIntrinsicSphericalHinge_snap_strict
    {Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep combined firstThird middleThird lastThird : ℝ}
    {alphaFirst alphaLast : Valpha} {betaFirst betaLast : Vbeta}
    {gammaFirst gammaLast : Vgamma} {deltaFirst : Vdelta}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hcombined : combined = firstStep + lastStep)
    (hactualAngleSum :
      InnerProductGeometry.angle alphaFirst alphaLast +
        InnerProductGeometry.angle betaFirst betaLast = Real.pi)
    (alpha : ScalarIntrinsicSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst alphaLast)
    (beta : ScalarIntrinsicSphericalHinge curvature
      lastStep middleThird lastThird betaFirst betaLast)
    (gamma : ScalarIntrinsicSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst gammaLast)
    (delta : ExactScalarSphericalHinge curvature
      combined firstThird lastThird deltaFirst)
    (hstrict : alpha.IsStrict ∨ beta.IsStrict ∨ gamma.IsStrict) :
    InnerProductGeometry.angle deltaFirst delta.modelLastDirection <
      InnerProductGeometry.angle gammaFirst gammaLast := by
  rcases hstrict with halpha | hbeta | hgamma
  · apply scalarIntrinsicSphericalHinge_snap_lt_of_modelAngleSum
      hfirstStep hlastStep hfirstThird hmiddleThird hstepBound
      hfirstThirdBound hmiddleThirdBound hcombined alpha beta gamma delta
    calc
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
          InnerProductGeometry.angle betaFirst beta.modelLastDirection <
        InnerProductGeometry.angle alphaFirst alphaLast +
          InnerProductGeometry.angle betaFirst betaLast :=
            add_lt_add_of_lt_of_le halpha beta.included_angle_le
      _ = Real.pi := hactualAngleSum
  · apply scalarIntrinsicSphericalHinge_snap_lt_of_modelAngleSum
      hfirstStep hlastStep hfirstThird hmiddleThird hstepBound
      hfirstThirdBound hmiddleThirdBound hcombined alpha beta gamma delta
    calc
      InnerProductGeometry.angle alphaFirst alpha.modelLastDirection +
          InnerProductGeometry.angle betaFirst beta.modelLastDirection <
        InnerProductGeometry.angle alphaFirst alphaLast +
          InnerProductGeometry.angle betaFirst betaLast :=
            add_lt_add_of_le_of_lt alpha.included_angle_le hbeta
      _ = Real.pi := hactualAngleSum
  · have hsnapModel := scalarIntrinsicSphericalHinge_snap_le_model
      hfirstStep hlastStep hfirstThird hmiddleThird hstepBound
      hfirstThirdBound hmiddleThirdBound hcombined hactualAngleSum
      alpha beta gamma delta
    exact hsnapModel.trans_lt hgamma

set_option maxHeartbeats 2000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem developedClosingHinge_of_scalarSnap
    {Vmodel Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep combined firstThird middleThird lastThird
      actualOpposite angleBudget : ℝ}
    {alphaFirst alphaLast : Valpha} {betaFirst betaLast : Vbeta}
    {gammaFirst gammaLast : Vgamma} {deltaFirst : Vdelta}
    {origin first last : ModelPolarAmbient Vmodel}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hcombined : combined = firstStep + lastStep)
    (hactualAngleSum :
      InnerProductGeometry.angle alphaFirst alphaLast +
        InnerProductGeometry.angle betaFirst betaLast = Real.pi)
    (alpha : ScalarIntrinsicSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst alphaLast)
    (beta : ScalarIntrinsicSphericalHinge curvature
      lastStep middleThird lastThird betaFirst betaLast)
    (gamma : ScalarIntrinsicSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst gammaLast)
    (delta : ExactScalarSphericalHinge curvature
      combined firstThird lastThird deltaFirst)
    (horiginUnit : ‖origin‖ = 1) (hfirstUnit : ‖first‖ = 1)
    (hlastUnit : ‖last‖ = 1)
    (hfirstNoncollinear : ¬ ∃ scalar : ℝ, first = scalar • origin)
    (hlastNoncollinear : ¬ ∃ scalar : ℝ, last = scalar • origin)
    (hfirstRadius :
      modelSphereDistance curvature origin first = combined)
    (hlastRadius :
      modelSphereDistance curvature origin last = firstThird)
    (hopposite :
      modelSphereDistance curvature first last = lastThird)
    (hactualOpposite : actualOpposite ≤ lastThird)
    (hdevelopedAngle :
      InnerProductGeometry.angle
          (ModelAttachment.edgeDirection origin first)
          (ModelAttachment.edgeDirection origin last) =
        InnerProductGeometry.angle deltaFirst delta.modelLastDirection)
    (hangleBudget :
      InnerProductGeometry.angle gammaFirst gammaLast ≤ angleBudget) :
    ModelAttachment.DevelopedClosingHinge
      curvature combined firstThird actualOpposite angleBudget
      origin first last := by
  refine {
    curvature_positive := delta.curvature_positive
    origin_unit := horiginUnit
    first_unit := hfirstUnit
    last_unit := hlastUnit
    first_noncollinear := hfirstNoncollinear
    last_noncollinear := hlastNoncollinear
    first_radius_exact := hfirstRadius
    last_radius_exact := hlastRadius
    opposite_dominated := ?_
    angle_le := ?_ }
  · exact hactualOpposite.trans_eq hopposite.symm
  · rw [hdevelopedAngle]
    exact (scalarIntrinsicSphericalHinge_snap
      hfirstStep hlastStep hfirstThird hmiddleThird
      hstepBound hfirstThirdBound hmiddleThirdBound
      hcombined hactualAngleSum alpha beta gamma delta).trans hangleBudget

set_option maxHeartbeats 2500000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem developedClosingHinge_strict_of_scalarSnap
    {Vmodel Valpha Vbeta Vgamma Vdelta : Type*}
    [NormedAddCommGroup Vmodel] [InnerProductSpace ℝ Vmodel]
    [NormedAddCommGroup Valpha] [InnerProductSpace ℝ Valpha]
    [NormedAddCommGroup Vbeta] [InnerProductSpace ℝ Vbeta]
    [NormedAddCommGroup Vgamma] [InnerProductSpace ℝ Vgamma]
    [NormedAddCommGroup Vdelta] [InnerProductSpace ℝ Vdelta]
    {curvature firstStep lastStep combined firstThird middleThird lastThird
      actualOpposite angleBudget : ℝ}
    {alphaFirst alphaLast : Valpha} {betaFirst betaLast : Vbeta}
    {gammaFirst gammaLast : Vgamma} {deltaFirst : Vdelta}
    {origin first last : ModelPolarAmbient Vmodel}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hcombined : combined = firstStep + lastStep)
    (hactualAngleSum :
      InnerProductGeometry.angle alphaFirst alphaLast +
        InnerProductGeometry.angle betaFirst betaLast = Real.pi)
    (alpha : ScalarIntrinsicSphericalHinge curvature
      firstStep middleThird firstThird alphaFirst alphaLast)
    (beta : ScalarIntrinsicSphericalHinge curvature
      lastStep middleThird lastThird betaFirst betaLast)
    (gamma : ScalarIntrinsicSphericalHinge curvature
      firstStep firstThird middleThird gammaFirst gammaLast)
    (delta : ExactScalarSphericalHinge curvature
      combined firstThird lastThird deltaFirst)
    {hinge : ModelAttachment.DevelopedClosingHinge
      curvature combined firstThird actualOpposite angleBudget
      origin first last}
    (hopposite :
      modelSphereDistance curvature first last = lastThird)
    (hdevelopedAngle :
      InnerProductGeometry.angle
          (ModelAttachment.edgeDirection origin first)
          (ModelAttachment.edgeDirection origin last) =
        InnerProductGeometry.angle deltaFirst delta.modelLastDirection)
    (hangleBudget :
      InnerProductGeometry.angle gammaFirst gammaLast ≤ angleBudget)
    (hstrict : actualOpposite < lastThird ∨
      (alpha.IsStrict ∨ beta.IsStrict ∨ gamma.IsStrict) ∨
      InnerProductGeometry.angle gammaFirst gammaLast < angleBudget) :
    hinge.IsStrict := by
  rcases hstrict with hoppositeStrict | hlocal | hbudget
  · left
    exact hoppositeStrict.trans_eq hopposite.symm
  · right
    rw [hdevelopedAngle]
    exact (scalarIntrinsicSphericalHinge_snap_strict
      hfirstStep hlastStep hfirstThird hmiddleThird
      hstepBound hfirstThirdBound hmiddleThirdBound
      hcombined hactualAngleSum alpha beta gamma delta hlocal).trans_le
        hangleBudget
  · right
    rw [hdevelopedAngle]
    exact (scalarIntrinsicSphericalHinge_snap
      hfirstStep hlastStep hfirstThird hmiddleThird
      hstepBound hfirstThirdBound hmiddleThirdBound
      hcombined hactualAngleSum alpha beta gamma delta).trans_lt hbudget

set_option maxHeartbeats 1000000 in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def bidirectionalIntrinsicSphericalTriangle_snap
    {Vfirst Vmiddle Vlast : Type*}
    [NormedAddCommGroup Vfirst] [InnerProductSpace ℝ Vfirst]
    [NormedAddCommGroup Vmiddle] [InnerProductSpace ℝ Vmiddle]
    [NormedAddCommGroup Vlast] [InnerProductSpace ℝ Vlast]
    {curvature firstStep lastStep firstThird middleThird lastThird : ℝ}
    {firstToMiddle firstToThird : Vfirst}
    {middleToFirst middleToLast middleToThird : Vmiddle}
    {lastToMiddle lastToThird : Vlast}
    (hfirstStep : 0 < firstStep) (hlastStep : 0 < lastStep)
    (hfirstThird : 0 < firstThird) (hmiddleThird : 0 < middleThird)
    (hlastThird : 0 < lastThird)
    (hstepBound : firstStep + lastStep < Real.pi / Real.sqrt curvature)
    (hfirstThirdBound : firstThird < Real.pi / Real.sqrt curvature)
    (hmiddleThirdBound : middleThird < Real.pi / Real.sqrt curvature)
    (hlastThirdBound : lastThird < Real.pi / Real.sqrt curvature)
    (hactualMiddleAngle :
      InnerProductGeometry.angle middleToFirst middleToThird +
        InnerProductGeometry.angle middleToLast middleToThird = Real.pi)
    (firstMiddle : BidirectionalIntrinsicSphericalTriangle curvature
      firstStep firstThird middleThird firstToMiddle firstToThird
      middleToFirst middleToThird)
    (middleLast : BidirectionalIntrinsicSphericalTriangle curvature
      lastStep middleThird lastThird middleToLast middleToThird
      lastToMiddle lastToThird)
    (mergedAtFirst : ExactScalarSphericalHinge curvature
      (firstStep + lastStep) firstThird lastThird firstToMiddle)
    (mergedAtLast : ExactScalarSphericalHinge curvature
      (firstStep + lastStep) lastThird firstThird lastToMiddle) :
    BidirectionalIntrinsicSphericalTriangle curvature
      (firstStep + lastStep) firstThird lastThird
      firstToMiddle firstToThird lastToMiddle lastToThird := by
  have hfirstIncluded :
      InnerProductGeometry.angle firstToMiddle mergedAtFirst.modelLastDirection ≤
        InnerProductGeometry.angle firstToMiddle firstToThird := by
    exact scalarIntrinsicSphericalHinge_snap
      hfirstStep hlastStep hfirstThird hmiddleThird hstepBound
      hfirstThirdBound hmiddleThirdBound rfl hactualMiddleAngle
      firstMiddle.atSecond middleLast.atFirst firstMiddle.atFirst mergedAtFirst
  have hlastIncluded :
      InnerProductGeometry.angle lastToMiddle mergedAtLast.modelLastDirection ≤
        InnerProductGeometry.angle lastToMiddle lastToThird := by
    apply scalarIntrinsicSphericalHinge_snap
      hlastStep hfirstStep hlastThird hmiddleThird
      (by simpa only [add_comm] using hstepBound)
      hlastThirdBound hmiddleThirdBound
      (by ring)
      (by simpa only [add_comm] using hactualMiddleAngle)
      middleLast.atFirst firstMiddle.atSecond middleLast.atSecond mergedAtLast
  exact {
    atFirst := {
      toExactScalarSphericalHinge := mergedAtFirst
      last_unit := firstMiddle.atFirst.last_unit
      included_angle_le := hfirstIncluded }
    atSecond := {
      toExactScalarSphericalHinge := mergedAtLast
      last_unit := middleLast.atSecond.last_unit
      included_angle_le := hlastIncluded } }

inductive OrientedFanCellOrientation
  | lower
  | upper
  deriving DecidableEq

instance : Fintype OrientedFanCellOrientation where
  elems := {.lower, .upper}
  complete value := by cases value <;> simp

structure OrientedFanCell (count : ℕ) where
  row : Fin count
  column : Fin count
  orientation : OrientedFanCellOrientation
  deriving DecidableEq, Fintype

noncomputable def orientedFanCellBlock
    {count : ℕ} (row column : Fin count) : List (OrientedFanCell count) :=
  if row.val = 0 then
    [⟨row, column, .lower⟩]
  else
    [⟨row, column, .upper⟩, ⟨row, column, .lower⟩]

noncomputable def orientedFanRowBlock
    {count : ℕ} (row : Fin count) : List (OrientedFanCell count) :=
  (List.finRange count).flatMap fun column =>
    orientedFanCellBlock row column

noncomputable def orientedFanCellOrder (count : ℕ) : List (OrientedFanCell count) :=
  (List.finRange count).flatMap orientedFanRowBlock

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem OrientedFanCell.mem_orientedFanCellOrder_lower
    {count : ℕ} (row column : Fin count) :
    (⟨row, column, .lower⟩ : OrientedFanCell count) ∈
      orientedFanCellOrder count := by
  simp only [orientedFanCellOrder, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨row, ?_⟩
  simp only [orientedFanRowBlock, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨column, ?_⟩
  simp only [orientedFanCellBlock]
  by_cases hrow : row.val = 0
  · simp [hrow]
  · simp [hrow]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem OrientedFanCell.mem_orientedFanCellOrder_upper
    {count : ℕ} (row column : Fin count) (hrow : row.val ≠ 0) :
    (⟨row, column, .upper⟩ : OrientedFanCell count) ∈
      orientedFanCellOrder count := by
  simp only [orientedFanCellOrder, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨row, ?_⟩
  simp only [orientedFanRowBlock, List.mem_flatMap, List.mem_finRange, true_and]
  refine ⟨column, ?_⟩
  simp [orientedFanCellBlock, hrow]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem OrientedFanCell.mem_orientedFanCellOrder_or_bottomUpper
    {count : ℕ} (cell : OrientedFanCell count) :
    cell ∈ orientedFanCellOrder count ∨
      cell.row.val = 0 ∧ cell.orientation = .upper := by
  rcases cell with ⟨row, column, orientation⟩
  cases orientation with
  | lower =>
      exact Or.inl (OrientedFanCell.mem_orientedFanCellOrder_lower row column)
  | upper =>
      by_cases hrow : row.val = 0
      · exact Or.inr ⟨hrow, rfl⟩
      · exact Or.inl
          (OrientedFanCell.mem_orientedFanCellOrder_upper row column hrow)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem OrientedFanCell.row_eq_of_mem_block
    {count : ℕ} {row column : Fin count} {cell : OrientedFanCell count}
    (hcell : cell ∈ orientedFanCellBlock row column) :
    cell.row = row := by
  simp only [orientedFanCellBlock] at hcell
  split at hcell
  · rw [List.mem_singleton] at hcell
    subst cell
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcell
    rcases hcell with hcell | hcell <;> subst cell <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem OrientedFanCell.column_eq_of_mem_block
    {count : ℕ} {row column : Fin count} {cell : OrientedFanCell count}
    (hcell : cell ∈ orientedFanCellBlock row column) :
    cell.column = column := by
  simp only [orientedFanCellBlock] at hcell
  split at hcell
  · rw [List.mem_singleton] at hcell
    subst cell
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcell
    rcases hcell with hcell | hcell <;> subst cell <;> rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem OrientedFanCell.row_eq_of_mem_rowBlock
    {count : ℕ} {row : Fin count} {cell : OrientedFanCell count}
    (hcell : cell ∈ orientedFanRowBlock row) :
    cell.row = row := by
  simp only [orientedFanRowBlock, List.mem_flatMap, List.mem_finRange,
    true_and] at hcell
  obtain ⟨column, hcolumn⟩ := hcell
  exact OrientedFanCell.row_eq_of_mem_block hcolumn

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem orientedFanRowBlock_nodup
    {count : ℕ} (row : Fin count) :
    (orientedFanRowBlock row).Nodup := by
  rw [orientedFanRowBlock, List.nodup_flatMap]
  constructor
  · intro column _
    simp only [orientedFanCellBlock]
    split <;> simp
  · apply List.pairwise_iff_getElem.mpr
    intro firstIndex lastIndex hfirstIndex hlastIndex hindex
    apply List.disjoint_left.mpr
    intro cell hfirstCell hlastCell
    have hcolumns :=
      (OrientedFanCell.column_eq_of_mem_block hfirstCell).symm.trans
        (OrientedFanCell.column_eq_of_mem_block hlastCell)
    have hequal : firstIndex = lastIndex := by
      simpa using congrArg Fin.val hcolumns
    omega

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem orientedFanCellOrder_nodup (count : ℕ) :
    (orientedFanCellOrder count).Nodup := by
  rw [orientedFanCellOrder, List.nodup_flatMap]
  constructor
  · intro row _
    exact orientedFanRowBlock_nodup row
  · apply List.pairwise_iff_getElem.mpr
    intro firstIndex lastIndex hfirstIndex hlastIndex hindex
    apply List.disjoint_left.mpr
    intro cell hfirstCell hlastCell
    have hrows :=
      (OrientedFanCell.row_eq_of_mem_rowBlock hfirstCell).symm.trans
        (OrientedFanCell.row_eq_of_mem_rowBlock hlastCell)
    have hequal : firstIndex = lastIndex := by
      simpa using congrArg Fin.val hrows
    omega

noncomputable def orientedFanFoldOrder (count : ℕ) : List (OrientedFanCell count) :=
  (orientedFanCellOrder count).reverse

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
theorem orientedFanFoldOrder_nodup (count : ℕ) :
    (orientedFanFoldOrder count).Nodup := by
  rw [orientedFanFoldOrder, List.nodup_reverse]
  exact orientedFanCellOrder_nodup count

omit [CompleteSpace E] [Nonempty M] [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.bottomUpper_spike
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (column : ℕ) :
    aligned.gridPoint 0 column = aligned.gridPoint 0 (column + 1) := by
  rw [aligned.gridPoint_zero column, aligned.gridPoint_zero (column + 1)]

set_option maxHeartbeats 2000000 in
omit [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.lowerTriangle_allSideBounds
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) column) <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) ∧
      dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1)) <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) ∧
      dist (aligned.gridPoint (row + 1) column)
          (aligned.gridPoint (row + 1) (column + 1)) <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirst, hthird, _⟩ :=
    aligned.shared.lowerTriangle_comparisonBounds
      hcurvature rfl row column hrow hcolumn
  have hsecondThirdSmall :
      dist (aligned.gridPoint (row + 1) column)
          (aligned.gridPoint (row + 1) (column + 1)) <
        2 * comparisonMeshRadius curvature := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight row column hrow hcolumn).1
    exact (aligned.shared.mesh.upperRight row column hrow hcolumn).1
  exact ⟨hfirst, hthird,
    hsecondThirdSmall.trans (two_mul_comparisonMeshRadius_lt hcurvature)⟩

set_option maxHeartbeats 2000000 in
omit [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.upperTriangle_allSideBounds
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1)) <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) ∧
      dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)) <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) ∧
      dist (aligned.gridPoint (row + 1) (column + 1))
          (aligned.gridPoint row (column + 1)) <
        Real.pi / 2 /
          Real.sqrt (pinchingConstant (I := I) hdim cov htor) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirst, hthird, _⟩ :=
    aligned.shared.upperTriangle_comparisonBounds
      hcurvature rfl row column hrow hcolumn
  have hsecondThirdSmall :
      dist (aligned.gridPoint (row + 1) (column + 1))
          (aligned.gridPoint row (column + 1)) <
        2 * comparisonMeshRadius curvature := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.upperRight row column hrow hcolumn).1
    exact (aligned.shared.mesh.upperLeft row column hrow hcolumn).1
  exact ⟨hfirst, hthird,
    hsecondThirdSmall.trans (two_mul_comparisonMeshRadius_lt hcurvature)⟩

set_option maxHeartbeats 7000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.lowerExactComparison_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column = aligned.gridPoint (row + 1) column ∨
      aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      ∃ comparison : ExactSphericalComparisonTriangle (I := I)
          (pinchingConstant (I := I) hdim cov htor)
          (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) column)
          (aligned.gridPoint (row + 1) (column + 1))
          (aligned.shared.lowerTriangle row column hrow hcolumn).toMetricTriangle,
        comparison.firstDirection =
            (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.unitForward ∧
          comparison.thirdDirection =
            (aligned.shared.lowerTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward := by
  by_cases hfirstSecond : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) column
  · exact Or.inl hfirstSecond
  by_cases hfirstThird : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inr (Or.inl hfirstThird)
  exact Or.inr (Or.inr (aligned.shared.exists_lowerExactComparisonTriangle
    hdim cov htor hmet hpinch row column hrow hcolumn hfirstSecond hfirstThird))

set_option maxHeartbeats 7000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.upperExactComparison_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint row column = aligned.gridPoint row (column + 1) ∨
      ∃ comparison : ExactSphericalComparisonTriangle (I := I)
          (pinchingConstant (I := I) hdim cov htor)
          (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1))
          (aligned.gridPoint row (column + 1))
          (aligned.shared.upperTriangle row column hrow hcolumn).toMetricTriangle,
        comparison.firstDirection =
            (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.unitForward ∧
          comparison.thirdDirection =
            (aligned.shared.upperTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward := by
  by_cases hfirstSecond : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inl hfirstSecond
  by_cases hfirstThird : aligned.gridPoint row column =
      aligned.gridPoint row (column + 1)
  · exact Or.inr (Or.inl hfirstThird)
  exact Or.inr (Or.inr (aligned.shared.exists_upperExactComparisonTriangle
    hdim cov htor hmet hpinch row column hrow hcolumn hfirstSecond hfirstThird))

set_option maxHeartbeats 9000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.lowerBidirectional_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column = aligned.gridPoint (row + 1) column ∨
      aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint (row + 1) column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      Nonempty (BidirectionalIntrinsicSphericalTriangle
        (pinchingConstant (I := I) hdim cov htor)
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) column))
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1)))
        (dist (aligned.gridPoint (row + 1) column)
          (aligned.gridPoint (row + 1) (column + 1)))
        (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).secondThird.unitForward) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let lowerLeft := aligned.gridPoint row column
  let lowerRight := aligned.gridPoint (row + 1) column
  let upperRight := aligned.gridPoint (row + 1) (column + 1)
  by_cases hfirstSecond : lowerLeft = lowerRight
  · exact Or.inl hfirstSecond
  by_cases hfirstThird : lowerLeft = upperRight
  · exact Or.inr (Or.inl hfirstThird)
  by_cases hsecondThird : lowerRight = upperRight
  · exact Or.inr (Or.inr (Or.inl hsecondThird))
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirstBound, hthirdBound, hperimeter⟩ :=
    aligned.shared.lowerTriangle_comparisonBounds
      hcurvature rfl row column hrow hcolumn
  have hsecondThirdSmall : dist lowerRight upperRight <
      2 * comparisonMeshRadius curvature := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.lowerRight row column hrow hcolumn).1
    exact (aligned.shared.mesh.upperRight row column hrow hcolumn).1
  have hsecondThirdBound : dist lowerRight upperRight <
      Real.pi / 2 / Real.sqrt curvature :=
    hsecondThirdSmall.trans (two_mul_comparisonMeshRadius_lt hcurvature)
  exact Or.inr (Or.inr (Or.inr
    (exists_bidirectionalIntrinsicSphericalTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.shared.lowerTriangle row column hrow hcolumn)
      hfirstSecond hfirstThird hsecondThird
      hfirstBound hthirdBound hsecondThirdBound hperimeter)))

set_option maxHeartbeats 9000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.upperBidirectional_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint row column = aligned.gridPoint row (column + 1) ∨
      aligned.gridPoint (row + 1) (column + 1) =
        aligned.gridPoint row (column + 1) ∨
      Nonempty (BidirectionalIntrinsicSphericalTriangle
        (pinchingConstant (I := I) hdim cov htor)
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1)))
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)))
        (dist (aligned.gridPoint (row + 1) (column + 1))
          (aligned.gridPoint row (column + 1)))
        (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).secondThird.unitForward) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let lowerLeft := aligned.gridPoint row column
  let upperRight := aligned.gridPoint (row + 1) (column + 1)
  let upperLeft := aligned.gridPoint row (column + 1)
  by_cases hfirstSecond : lowerLeft = upperRight
  · exact Or.inl hfirstSecond
  by_cases hfirstThird : lowerLeft = upperLeft
  · exact Or.inr (Or.inl hfirstThird)
  by_cases hsecondThird : upperRight = upperLeft
  · exact Or.inr (Or.inr (Or.inl hsecondThird))
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirstBound, hthirdBound, hperimeter⟩ :=
    aligned.shared.upperTriangle_comparisonBounds
      hcurvature rfl row column hrow hcolumn
  have hsecondThirdSmall : dist upperRight upperLeft <
      2 * comparisonMeshRadius curvature := by
    apply dist_lt_two_mul_of_mem_ball
      (aligned.shared.mesh.upperRight row column hrow hcolumn).1
    exact (aligned.shared.mesh.upperLeft row column hrow hcolumn).1
  have hsecondThirdBound : dist upperRight upperLeft <
      Real.pi / 2 / Real.sqrt curvature :=
    hsecondThirdSmall.trans (two_mul_comparisonMeshRadius_lt hcurvature)
  exact Or.inr (Or.inr (Or.inr
    (exists_bidirectionalIntrinsicSphericalTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.shared.upperTriangle row column hrow hcolumn)
      hfirstSecond hfirstThird hsecondThird
      hfirstBound hthirdBound hsecondThirdBound hperimeter)))

set_option maxHeartbeats 11000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.lowerTridirectional_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column = aligned.gridPoint (row + 1) column ∨
      aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint (row + 1) column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      Nonempty (TridirectionalIntrinsicSphericalTriangle
        (pinchingConstant (I := I) hdim cov htor)
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) column))
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1)))
        (dist (aligned.gridPoint (row + 1) column)
          (aligned.gridPoint (row + 1) (column + 1)))
        (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).secondThird.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).thirdFirst.unitForward
        (aligned.shared.lowerTriangle row column hrow hcolumn).secondThird.reverse.unitForward) := by
  by_cases hfirstSecond : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) column
  · exact Or.inl hfirstSecond
  by_cases hfirstThird : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inr (Or.inl hfirstThird)
  by_cases hsecondThird : aligned.gridPoint (row + 1) column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inr (Or.inr (Or.inl hsecondThird))
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirstBound, hthirdBound, hperimeter⟩ :=
    aligned.shared.lowerTriangle_comparisonBounds
      hcurvature rfl row column hrow hcolumn
  obtain ⟨_, _, hsecondThirdBound⟩ :=
    aligned.lowerTriangle_allSideBounds hdim cov htor hpinch
      row column hrow hcolumn
  exact Or.inr (Or.inr (Or.inr
    (exists_tridirectionalIntrinsicSphericalTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.shared.lowerTriangle row column hrow hcolumn)
      hfirstSecond hfirstThird hsecondThird
      hfirstBound hthirdBound hsecondThirdBound hperimeter)))

set_option maxHeartbeats 11000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.upperTridirectional_or_degenerate
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count) :
    aligned.gridPoint row column =
        aligned.gridPoint (row + 1) (column + 1) ∨
      aligned.gridPoint row column = aligned.gridPoint row (column + 1) ∨
      aligned.gridPoint (row + 1) (column + 1) =
        aligned.gridPoint row (column + 1) ∨
      Nonempty (TridirectionalIntrinsicSphericalTriangle
        (pinchingConstant (I := I) hdim cov htor)
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint (row + 1) (column + 1)))
        (dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)))
        (dist (aligned.gridPoint (row + 1) (column + 1))
          (aligned.gridPoint row (column + 1)))
        (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).secondThird.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).thirdFirst.unitForward
        (aligned.shared.upperTriangle row column hrow hcolumn).secondThird.reverse.unitForward) := by
  by_cases hfirstSecond : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1)
  · exact Or.inl hfirstSecond
  by_cases hfirstThird : aligned.gridPoint row column =
      aligned.gridPoint row (column + 1)
  · exact Or.inr (Or.inl hfirstThird)
  by_cases hsecondThird : aligned.gridPoint (row + 1) (column + 1) =
      aligned.gridPoint row (column + 1)
  · exact Or.inr (Or.inr (Or.inl hsecondThird))
  let curvature := pinchingConstant (I := I) hdim cov htor
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  obtain ⟨hfirstBound, hthirdBound, hperimeter⟩ :=
    aligned.shared.upperTriangle_comparisonBounds
      hcurvature rfl row column hrow hcolumn
  obtain ⟨_, _, hsecondThirdBound⟩ :=
    aligned.upperTriangle_allSideBounds hdim cov htor hpinch
      row column hrow hcolumn
  exact Or.inr (Or.inr (Or.inr
    (exists_tridirectionalIntrinsicSphericalTriangle_of_coherent
      (I := I) hdim cov htor hmet hpinch
      (aligned.shared.upperTriangle row column hrow hcolumn)
      hfirstSecond hfirstThird hsecondThird
      hfirstBound hthirdBound hsecondThirdBound hperimeter)))

set_option maxHeartbeats 9000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_regularDevelopedBlockTail
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    (hAB : aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) column)
    (hAC : aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hBC : aligned.gridPoint (row + 1) column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hAD : aligned.gridPoint row column ≠
      aligned.gridPoint row (column + 1))
    (hCD : aligned.gridPoint (row + 1) (column + 1) ≠
      aligned.gridPoint row (column + 1))
    {lowerModelFirst lowerModelSecond inwardModelLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (lowerShared : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) column)
        (aligned.gridPoint (row + 1) (column + 1)))
      lowerModelFirst lowerModelSecond)
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) (column + 1))
        (aligned.gridPoint row (column + 1)))
      lowerModelSecond inwardModelLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths inwardModelLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint row column)
        (aligned.gridPoint (row + 1) column))
      (dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)) :: doneLengths)
      eastLengths lowerModelFirst) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let A := aligned.gridPoint row column
  let B := aligned.gridPoint (row + 1) column
  let C := aligned.gridPoint (row + 1) (column + 1)
  let D := aligned.gridPoint row (column + 1)
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hhalfDiameter :
      Real.pi / 2 / Real.sqrt curvature <
        Real.pi / Real.sqrt curvature := by
    apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hcurvature)
    linarith [Real.pi_pos]
  obtain ⟨hABBound, hACBound, hBCBound⟩ :=
    aligned.lowerTriangle_allSideBounds hdim cov htor hpinch
      row column hrow hcolumn
  obtain ⟨_, hADBound, hCDBound⟩ :=
    aligned.upperTriangle_allSideBounds hdim cov htor hpinch
      row column hrow hcolumn
  have hlowerData := aligned.lowerBidirectional_or_degenerate
    hdim cov htor hmet hpinch row column hrow hcolumn
  obtain ⟨lower⟩ : Nonempty (BidirectionalIntrinsicSphericalTriangle
      curvature (dist A B) (dist A C) (dist B C)
      (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.unitForward
      (aligned.shared.lowerTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
      (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
      (aligned.shared.lowerTriangle row column hrow hcolumn).secondThird.unitForward) := by
    rcases hlowerData with hequal | hequal | hequal | hregular
    · exact False.elim (hAB hequal)
    · exact False.elim (hAC hequal)
    · exact False.elim (hBC hequal)
    · simpa only [curvature, A, B, C] using hregular
  have hupperData := aligned.upperBidirectional_or_degenerate
    hdim cov htor hmet hpinch row column hrow hcolumn
  obtain ⟨upper⟩ : Nonempty (BidirectionalIntrinsicSphericalTriangle
      curvature (dist A C) (dist A D) (dist C D)
      (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.unitForward
      (aligned.shared.upperTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
      (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
      (aligned.shared.upperTriangle row column hrow hcolumn).secondThird.unitForward) := by
    rcases hupperData with hequal | hequal | hequal | hregular
    · exact False.elim (hAC hequal)
    · exact False.elim (hAD hequal)
    · exact False.elim (hCD hequal)
    · simpa only [curvature, A, C, D] using hregular
  let lowerTriangle := lower.toExactModelAtSecondReordered
    (dist_nonneg : 0 ≤ dist A B) (dist_nonneg : 0 ≤ dist B C)
    (hABBound.trans hhalfDiameter).le
    (hBCBound.trans hhalfDiameter).le
  let upperTriangle := upper.toExactModelAtFirst
    (dist_nonneg : 0 ≤ dist A C) (dist_nonneg : 0 ≤ dist A D)
    (hACBound.trans hhalfDiameter).le
    (hADBound.trans hhalfDiameter).le
  have hlowerEdge :
      ¬ ∃ scalar : ℝ,
        lowerTriangle.second = scalar • lowerTriangle.first :=
    lowerTriangle.firstSecond_noncollinear
      (dist_pos.mpr hBC) (hBCBound.trans hhalfDiameter)
  have hupperEdge :
      ¬ ∃ scalar : ℝ,
        upperTriangle.second = scalar • upperTriangle.first :=
    upperTriangle.firstSecond_noncollinear
      (dist_pos.mpr hAC) (hACBound.trans hhalfDiameter)
  letI : FiniteDimensional ℝ (TangentSpace I A) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I A).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I A).injective
  letI : FiniteDimensional ℝ (TangentSpace I B) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I B).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I B).injective
  letI : FiniteDimensional ℝ (TangentSpace I vertex) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).injective
  apply ModelAttachment.exists_developedBoundaryBlockTail_of_triangles
    (ambientSize := Module.finrank ℝ E + 1)
    (by omega)
    (tangentModelPolarAmbient_finrank (I := I) B)
    (tangentModelPolarAmbient_finrank (I := I) A)
    (tangentModelPolarAmbient_finrank (I := I) vertex)
    hcurvature lowerTriangle hlowerEdge
    (dist_pos.mpr hAB) (hABBound.trans hhalfDiameter)
    (dist_pos.mpr hAC) (hACBound.trans hhalfDiameter)
    upperTriangle hupperEdge
    (dist_pos.mpr hAD) (hADBound.trans hhalfDiameter)
    (dist_pos.mpr hCD) (hCDBound.trans hhalfDiameter)
    lowerShared inward done east

set_option maxHeartbeats 7000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_bottomDevelopedBlockTail
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (column : ℕ) (hcolumn : column < aligned.shared.mesh.count)
    (hAC : aligned.gridPoint 0 column ≠
      aligned.gridPoint 1 (column + 1))
    (hBC : aligned.gridPoint 1 column ≠
      aligned.gridPoint 1 (column + 1))
    {lowerModelFirst lowerModelSecond inwardModelLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (lowerShared : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint 1 column)
        (aligned.gridPoint 1 (column + 1)))
      lowerModelFirst lowerModelSecond)
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint 1 (column + 1))
        (aligned.gridPoint 0 (column + 1)))
      lowerModelSecond inwardModelLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths inwardModelLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint 0 column)
        (aligned.gridPoint 1 column))
      doneLengths eastLengths lowerModelFirst) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let A := aligned.gridPoint 0 column
  let B := aligned.gridPoint 1 column
  let C := aligned.gridPoint 1 (column + 1)
  let D := aligned.gridPoint 0 (column + 1)
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hhalfDiameter :
      Real.pi / 2 / Real.sqrt curvature <
        Real.pi / Real.sqrt curvature := by
    apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hcurvature)
    linarith [Real.pi_pos]
  have hAB : A ≠ B := by
    exact aligned.gridPoint_ne_radial_succ
      0 column aligned.shared.mesh.count_pos hcolumn.le
  have hspike : A = D := by
    exact aligned.bottomUpper_spike column
  obtain ⟨hABBound, hACBound, hBCBound⟩ :=
    aligned.lowerTriangle_allSideBounds hdim cov htor hpinch
      0 column aligned.shared.mesh.count_pos hcolumn
  have hlowerData := aligned.lowerBidirectional_or_degenerate
    hdim cov htor hmet hpinch
    0 column aligned.shared.mesh.count_pos hcolumn
  obtain ⟨lower⟩ : Nonempty (BidirectionalIntrinsicSphericalTriangle
      curvature (dist A B) (dist A C) (dist B C)
      (aligned.shared.lowerTriangle 0 column
        aligned.shared.mesh.count_pos hcolumn).firstSecond.unitForward
      (aligned.shared.lowerTriangle 0 column
        aligned.shared.mesh.count_pos hcolumn).thirdFirst.reverse.unitForward
      (aligned.shared.lowerTriangle 0 column
        aligned.shared.mesh.count_pos hcolumn).firstSecond.reverse.unitForward
      (aligned.shared.lowerTriangle 0 column
        aligned.shared.mesh.count_pos hcolumn).secondThird.unitForward) := by
    rcases hlowerData with hequal | hequal | hequal | hregular
    · exact False.elim (hAB hequal)
    · exact False.elim (hAC hequal)
    · exact False.elim (hBC hequal)
    · simpa only [curvature, A, B, C] using hregular
  let lowerTriangle := lower.toExactModelAtSecondReordered
    (dist_nonneg : 0 ≤ dist A B) (dist_nonneg : 0 ≤ dist B C)
    (hABBound.trans hhalfDiameter).le
    (hBCBound.trans hhalfDiameter).le
  have hlowerEdge :
      ¬ ∃ scalar : ℝ,
        lowerTriangle.second = scalar • lowerTriangle.first :=
    lowerTriangle.firstSecond_noncollinear
      (dist_pos.mpr hBC) (hBCBound.trans hhalfDiameter)
  letI : FiniteDimensional ℝ (TangentSpace I B) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I B).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I B).injective
  letI : FiniteDimensional ℝ (TangentSpace I vertex) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).injective
  obtain ⟨lowerReplacement⟩ :=
    ModelAttachment.exists_developedBoundaryReplacement
      (ambientSize := Module.finrank ℝ E + 1)
      (by omega)
      (tangentModelPolarAmbient_finrank (I := I) B)
      (tangentModelPolarAmbient_finrank (I := I) vertex)
      hcurvature lowerShared lowerTriangle hlowerEdge
      (dist_pos.mpr hAB) (hABBound.trans hhalfDiameter)
      (dist_pos.mpr hAC) (hACBound.trans hhalfDiameter)
  have hinwardLength :
      dist (aligned.gridPoint 1 (column + 1))
          (aligned.gridPoint 0 (column + 1)) =
        dist A C := by
    change dist C D = dist A C
    rw [← hspike, dist_comm C A]
  have inward' : ModelAttachment.DevelopedBoundaryEdge
      curvature (dist A C) lowerModelSecond inwardModelLast := by
    rw [hinwardLength] at inward
    simpa only [curvature] using inward
  exact ModelAttachment.exists_developedBoundaryLowerSpikeTail
    (ambientSize := Module.finrank ℝ E + 1)
    (by omega)
    (tangentModelPolarAmbient_finrank (I := I) vertex)
    hcurvature lowerReplacement inward' done east

omit [IsRiemannianManifold I M] in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_diagonalCollapsedDevelopedBlockTail
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ)
    (hAC : aligned.gridPoint row column =
      aligned.gridPoint (row + 1) (column + 1))
    {lowerModelFirst lowerModelSecond inwardModelLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (lowerShared : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) column)
        (aligned.gridPoint (row + 1) (column + 1)))
      lowerModelFirst lowerModelSecond)
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) (column + 1))
        (aligned.gridPoint row (column + 1)))
      lowerModelSecond inwardModelLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths inwardModelLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint row column)
        (aligned.gridPoint (row + 1) column))
      (dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)) :: doneLengths)
      eastLengths lowerModelFirst) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let A := aligned.gridPoint row column
  let B := aligned.gridPoint (row + 1) column
  let C := aligned.gridPoint (row + 1) (column + 1)
  let D := aligned.gridPoint row (column + 1)
  have hAC' : A = C := by
    simpa only [A, C] using hAC
  have hlowerLength : dist B C = dist A B := by
    rw [← hAC', dist_comm B A]
  have hinwardLength : dist C D = dist A D := by
    rw [← hAC']
  have lowerShared' : ModelAttachment.DevelopedBoundaryEdge
      curvature (dist A B) lowerModelFirst lowerModelSecond := by
    rw [← hlowerLength]
    simpa only [curvature, B, C] using lowerShared
  have inward' : ModelAttachment.DevelopedBoundaryEdge
      curvature (dist A D) lowerModelSecond inwardModelLast := by
    rw [← hinwardLength]
    simpa only [curvature, C, D] using inward
  exact ⟨ModelAttachment.DevelopedBoundaryDiagonalCollapsedTail
    lowerShared' inward' done east⟩

set_option maxHeartbeats 7000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_lowerFocusCollapsedDevelopedBlockTail
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    (hBC : aligned.gridPoint (row + 1) column =
      aligned.gridPoint (row + 1) (column + 1))
    (hAD : aligned.gridPoint row column ≠
      aligned.gridPoint row (column + 1))
    {lowerModelSecond inwardModelLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) (column + 1))
        (aligned.gridPoint row (column + 1)))
      lowerModelSecond inwardModelLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths inwardModelLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint row column)
        (aligned.gridPoint (row + 1) column))
      (dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)) :: doneLengths)
      eastLengths lowerModelSecond) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let A := aligned.gridPoint row column
  let B := aligned.gridPoint (row + 1) column
  let C := aligned.gridPoint (row + 1) (column + 1)
  let D := aligned.gridPoint row (column + 1)
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hhalfDiameter :
      Real.pi / 2 / Real.sqrt curvature <
        Real.pi / Real.sqrt curvature := by
    apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hcurvature)
    linarith [Real.pi_pos]
  have hAB : A ≠ B := by
    exact aligned.gridPoint_ne_radial_succ
      row column hrow hcolumn.le
  have hCD : C ≠ D := by
    exact (aligned.gridPoint_ne_radial_succ
      row (column + 1) hrow (Nat.succ_le_iff.mpr hcolumn)).symm
  have hBC' : B = C := by
    simpa only [B, C] using hBC
  have hAC : A ≠ C := by
    intro hequal
    exact hAB (hequal.trans hBC'.symm)
  obtain ⟨hACBound, hADBound, hCDBound⟩ :=
    aligned.upperTriangle_allSideBounds hdim cov htor hpinch
      row column hrow hcolumn
  have hupperData := aligned.upperBidirectional_or_degenerate
    hdim cov htor hmet hpinch row column hrow hcolumn
  obtain ⟨upper⟩ : Nonempty (BidirectionalIntrinsicSphericalTriangle
      curvature (dist A C) (dist A D) (dist C D)
      (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.unitForward
      (aligned.shared.upperTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
      (aligned.shared.upperTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
      (aligned.shared.upperTriangle row column hrow hcolumn).secondThird.unitForward) := by
    rcases hupperData with hequal | hequal | hequal | hregular
    · exact False.elim (hAC hequal)
    · exact False.elim (hAD hequal)
    · exact False.elim (hCD hequal)
    · simpa only [curvature, A, C, D] using hregular
  let upperTriangle := upper.toExactModelAtSecondReordered
    (dist_nonneg : 0 ≤ dist A C) (dist_nonneg : 0 ≤ dist C D)
    (hACBound.trans hhalfDiameter).le
    (hCDBound.trans hhalfDiameter).le
  have hupperEdge :
      ¬ ∃ scalar : ℝ,
        upperTriangle.second = scalar • upperTriangle.first :=
    upperTriangle.firstSecond_noncollinear
      (dist_pos.mpr hCD) (hCDBound.trans hhalfDiameter)
  letI : FiniteDimensional ℝ (TangentSpace I C) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I C).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I C).injective
  letI : FiniteDimensional ℝ (TangentSpace I vertex) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).injective
  obtain ⟨replacement⟩ :=
    ModelAttachment.exists_developedBoundaryReplacement
      (ambientSize := Module.finrank ℝ E + 1)
      (by omega)
      (tangentModelPolarAmbient_finrank (I := I) C)
      (tangentModelPolarAmbient_finrank (I := I) vertex)
      hcurvature inward upperTriangle hupperEdge
      (dist_pos.mpr hAC) (hACBound.trans hhalfDiameter)
      (dist_pos.mpr hAD) (hADBound.trans hhalfDiameter)
  have hnewInwardLength : dist A C = dist A B := by
    rw [← hBC']
  have tail := replacement.toTail done east
  exact ⟨by simpa only [curvature, hnewInwardLength] using tail⟩

set_option maxHeartbeats 7000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_outerSpikeDevelopedBlockTail
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    (hAC : aligned.gridPoint row column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hBC : aligned.gridPoint (row + 1) column ≠
      aligned.gridPoint (row + 1) (column + 1))
    (hAD : aligned.gridPoint row column =
      aligned.gridPoint row (column + 1))
    {lowerModelFirst lowerModelSecond inwardModelLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (lowerShared : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) column)
        (aligned.gridPoint (row + 1) (column + 1)))
      lowerModelFirst lowerModelSecond)
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) (column + 1))
        (aligned.gridPoint row (column + 1)))
      lowerModelSecond inwardModelLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths inwardModelLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint row column)
        (aligned.gridPoint (row + 1) column))
      doneLengths eastLengths lowerModelFirst) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let A := aligned.gridPoint row column
  let B := aligned.gridPoint (row + 1) column
  let C := aligned.gridPoint (row + 1) (column + 1)
  let D := aligned.gridPoint row (column + 1)
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hhalfDiameter :
      Real.pi / 2 / Real.sqrt curvature <
        Real.pi / Real.sqrt curvature := by
    apply div_lt_div_of_pos_right _ (Real.sqrt_pos.2 hcurvature)
    linarith [Real.pi_pos]
  have hAB : A ≠ B := by
    exact aligned.gridPoint_ne_radial_succ
      row column hrow hcolumn.le
  have hAC' : A ≠ C := by
    simpa only [A, C] using hAC
  have hBC' : B ≠ C := by
    simpa only [B, C] using hBC
  have hAD' : A = D := by
    simpa only [A, D] using hAD
  obtain ⟨hABBound, hACBound, hBCBound⟩ :=
    aligned.lowerTriangle_allSideBounds hdim cov htor hpinch
      row column hrow hcolumn
  have hlowerData := aligned.lowerBidirectional_or_degenerate
    hdim cov htor hmet hpinch row column hrow hcolumn
  obtain ⟨lower⟩ : Nonempty (BidirectionalIntrinsicSphericalTriangle
      curvature (dist A B) (dist A C) (dist B C)
      (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.unitForward
      (aligned.shared.lowerTriangle row column hrow hcolumn).thirdFirst.reverse.unitForward
      (aligned.shared.lowerTriangle row column hrow hcolumn).firstSecond.reverse.unitForward
      (aligned.shared.lowerTriangle row column hrow hcolumn).secondThird.unitForward) := by
    rcases hlowerData with hequal | hequal | hequal | hregular
    · exact False.elim (hAB hequal)
    · exact False.elim (hAC' hequal)
    · exact False.elim (hBC' hequal)
    · simpa only [curvature, A, B, C] using hregular
  let lowerTriangle := lower.toExactModelAtSecondReordered
    (dist_nonneg : 0 ≤ dist A B) (dist_nonneg : 0 ≤ dist B C)
    (hABBound.trans hhalfDiameter).le
    (hBCBound.trans hhalfDiameter).le
  have hlowerEdge :
      ¬ ∃ scalar : ℝ,
        lowerTriangle.second = scalar • lowerTriangle.first :=
    lowerTriangle.firstSecond_noncollinear
      (dist_pos.mpr hBC') (hBCBound.trans hhalfDiameter)
  letI : FiniteDimensional ℝ (TangentSpace I B) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I B).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I B).injective
  letI : FiniteDimensional ℝ (TangentSpace I vertex) :=
    FiniteDimensional.of_injective
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).toLinearMap
      (Submission.GeodesicODE.tangentToModelLinearEquiv I vertex).injective
  obtain ⟨lowerReplacement⟩ :=
    ModelAttachment.exists_developedBoundaryReplacement
      (ambientSize := Module.finrank ℝ E + 1)
      (by omega)
      (tangentModelPolarAmbient_finrank (I := I) B)
      (tangentModelPolarAmbient_finrank (I := I) vertex)
      hcurvature lowerShared lowerTriangle hlowerEdge
      (dist_pos.mpr hAB) (hABBound.trans hhalfDiameter)
      (dist_pos.mpr hAC') (hACBound.trans hhalfDiameter)
  have hinwardLength : dist C D = dist A C := by
    rw [← hAD', dist_comm C A]
  have inward' : ModelAttachment.DevelopedBoundaryEdge
      curvature (dist A C) lowerModelSecond inwardModelLast := by
    rw [← hinwardLength]
    simpa only [curvature, C, D] using inward
  exact ModelAttachment.exists_developedBoundaryLowerSpikeTail
    (ambientSize := Module.finrank ℝ E + 1)
    (by omega)
    (tangentModelPolarAmbient_finrank (I := I) vertex)
    hcurvature lowerReplacement inward' done east

set_option maxHeartbeats 9000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_totalDevelopedBlockTail
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row column : ℕ) (hrow : row < aligned.shared.mesh.count)
    (hcolumn : column < aligned.shared.mesh.count)
    {lowerModelFirst lowerModelSecond inwardModelLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (lowerFocus : ModelAttachment.DevelopedBoundarySegment
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) column)
        (aligned.gridPoint (row + 1) (column + 1)))
      lowerModelFirst lowerModelSecond)
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) (column + 1))
        (aligned.gridPoint row (column + 1)))
      lowerModelSecond inwardModelLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths inwardModelLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint row column)
        (aligned.gridPoint (row + 1) column))
      (dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)) :: doneLengths)
      eastLengths lowerModelFirst) := by
  let curvature := pinchingConstant (I := I) hdim cov htor
  let A := aligned.gridPoint row column
  let B := aligned.gridPoint (row + 1) column
  let C := aligned.gridPoint (row + 1) (column + 1)
  let D := aligned.gridPoint row (column + 1)
  have hcurvature : 0 < curvature := by
    dsimp only [curvature]
    linarith [one_lt_pinchingConstant (I := I) hdim cov htor hpinch]
  have hAB : A ≠ B := by
    exact aligned.gridPoint_ne_radial_succ
      row column hrow hcolumn.le
  have hCD : C ≠ D := by
    exact (aligned.gridPoint_ne_radial_succ
      row (column + 1) hrow (Nat.succ_le_iff.mpr hcolumn)).symm
  by_cases hAC : A = C
  · have hBC : B ≠ C := by
      intro hequal
      exact hAB (hAC.trans hequal.symm)
    let lowerShared :=
      lowerFocus.edgeOfLengthNeZero (dist_ne_zero.mpr hBC)
    exact aligned.exists_diagonalCollapsedDevelopedBlockTail
      hdim cov htor row column
      (by simpa only [A, C] using hAC)
      lowerShared inward done east
  by_cases hBC : B = C
  · have hlengthZero : dist B C = 0 := dist_eq_zero.mpr hBC
    have hmodelEq : lowerModelFirst = lowerModelSecond :=
      lowerFocus.points_eq_of_length_eq_zero hcurvature hlengthZero
    by_cases hAD : A = D
    · have hnewInwardLength : dist C D = dist A B := by
        rw [← hBC, ← hAD, dist_comm B A]
      have inward' : ModelAttachment.DevelopedBoundaryEdge
          curvature (dist A B) lowerModelFirst inwardModelLast := by
        rw [hmodelEq, ← hnewInwardLength]
        simpa only [curvature, C, D] using inward
      let base : ModelAttachment.DevelopedBoundaryTail
          curvature (dist A B) doneLengths eastLengths
          lowerModelFirst := {
        point := inwardModelLast
        doneEnd := doneEnd
        last := modelLast
        inward := inward'
        done := done
        east := east }
      have houterZero : dist A D = 0 := dist_eq_zero.mpr hAD
      exact ⟨by
        simpa only [curvature, A, B, D] using
          base.prependCollapsedDone houterZero⟩
    · obtain ⟨tail⟩ :=
        aligned.exists_lowerFocusCollapsedDevelopedBlockTail
          hdim cov htor hmet hpinch row column hrow hcolumn
          (by simpa only [B, C] using hBC)
          (by simpa only [A, D] using hAD)
          inward done east
      exact ⟨by simpa only [hmodelEq] using tail⟩
  by_cases hAD : A = D
  · let lowerShared :=
      lowerFocus.edgeOfLengthNeZero (dist_ne_zero.mpr hBC)
    obtain ⟨tail⟩ := aligned.exists_outerSpikeDevelopedBlockTail
      hdim cov htor hmet hpinch row column hrow hcolumn
      (by simpa only [A, C] using hAC)
      (by simpa only [B, C] using hBC)
      (by simpa only [A, D] using hAD)
      lowerShared inward done east
    have houterZero : dist A D = 0 := dist_eq_zero.mpr hAD
    exact ⟨by
      simpa only [curvature, A, B, D] using
        tail.prependCollapsedDone houterZero⟩
  · let lowerShared :=
      lowerFocus.edgeOfLengthNeZero (dist_ne_zero.mpr hBC)
    exact aligned.exists_regularDevelopedBlockTail
      hdim cov htor hmet hpinch row column hrow hcolumn
      (by simpa only [A, B] using hAB)
      (by simpa only [A, C] using hAC)
      (by simpa only [B, C] using hBC)
      (by simpa only [A, D] using hAD)
      (by simpa only [C, D] using hCD)
      lowerShared inward done east

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.horizontalLengths
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) : ℕ → List ℝ
  | 0 => []
  | steps + 1 =>
      dist (aligned.gridPoint row column)
          (aligned.gridPoint row (column + 1)) ::
        aligned.horizontalLengths row (column + 1) steps

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
noncomputable def UnequalRadiusAlignedUnitDirectionOrbitFanMesh.verticalInwardLengths
    {radius firstRadius lastRadius bound : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius bound vertex directions)
    (row column : ℕ) : ℕ → List ℝ
  | 0 => []
  | steps + 1 =>
      dist (aligned.gridPoint (row + steps + 1) column)
          (aligned.gridPoint (row + steps) column) ::
        aligned.verticalInwardLengths row column steps

set_option maxHeartbeats 12000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_developedRowTail
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row : ℕ) (hrow : row < aligned.shared.mesh.count)
    (column steps : ℕ) (hbound : column + steps ≤ aligned.shared.mesh.count)
    {outerFirst outerLast innerLast doneEnd modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {doneLengths eastLengths : List ℝ}
    (outer : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      (aligned.horizontalLengths (row + 1) column steps)
      outerFirst outerLast)
    (inward : ModelAttachment.DevelopedBoundaryEdge
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) (column + steps))
        (aligned.gridPoint row (column + steps)))
      outerLast innerLast)
    (done : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      doneLengths innerLast doneEnd)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      eastLengths doneEnd modelLast) :
    Nonempty (ModelAttachment.DevelopedBoundaryTail
      (pinchingConstant (I := I) hdim cov htor)
      (dist (aligned.gridPoint (row + 1) column)
        (aligned.gridPoint row column))
      (aligned.horizontalLengths row column steps ++ doneLengths)
      eastLengths outerFirst) := by
  induction steps generalizing column outerFirst outerLast innerLast with
  | zero =>
      cases outer with
      | nil =>
          exact ⟨{
            point := innerLast
            doneEnd := doneEnd
            last := modelLast
            inward := by simpa using inward
            done := done
            east := east }⟩
  | succ steps inductionHypothesis =>
      cases outer with
      | cons lowerFocus outerTail =>
          have hrecursiveBound :
              column + 1 + steps ≤ aligned.shared.mesh.count := by
            omega
          have hcolumn : column < aligned.shared.mesh.count := by
            omega
          have hlastIndex :
              column + (steps + 1) = column + 1 + steps := by
            omega
          have inward' : ModelAttachment.DevelopedBoundaryEdge
              (pinchingConstant (I := I) hdim cov htor)
              (dist
                (aligned.gridPoint (row + 1) (column + 1 + steps))
                (aligned.gridPoint row (column + 1 + steps)))
              outerLast innerLast := by
            simpa only [hlastIndex] using inward
          obtain ⟨recursiveTail⟩ := inductionHypothesis
            (column := column + 1) hrecursiveBound
            outerTail inward' done
          obtain ⟨result⟩ := aligned.exists_totalDevelopedBlockTail
            hdim cov htor hmet hpinch row column hrow hcolumn
            lowerFocus recursiveTail.inward recursiveTail.done
            recursiveTail.east
          have hradial :
              dist (aligned.gridPoint row column)
                  (aligned.gridPoint (row + 1) column) =
                dist (aligned.gridPoint (row + 1) column)
                  (aligned.gridPoint row column) :=
            dist_comm _ _
          exact ⟨by
            simpa only [horizontalLengths, List.cons_append, hradial]
              using result⟩

set_option maxHeartbeats 16000000 in
theorem UnequalRadiusAlignedUnitDirectionOrbitFanMesh.exists_developedRows
    [ConnectedSpace M] [RegularSpace M] [SigmaCompactSpace M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (cov : CovariantDerivative I E (TangentSpace I (M := M)))
    [ContMDiffCovariantDerivative cov ∞]
    (htor : cov.torsion = 0) (hmet : IsMetricCompatible cov)
    (hpinch : QuarterPinched cov)
    {radius firstRadius lastRadius : ℝ} {vertex : M}
    {first last : UnitTangentDirection (I := I) vertex}
    {directions : Path first last}
    (aligned : UnequalRadiusAlignedUnitDirectionOrbitFanMesh (I := I)
      radius firstRadius lastRadius
      (comparisonMeshRadius (pinchingConstant (I := I) hdim cov htor))
      vertex directions)
    (row steps : ℕ) (hbound : row + steps ≤ aligned.shared.mesh.count)
    {outerFirst outerLast modelLast :
      ModelPolarAmbient (TangentSpace I vertex)}
    {suffixLengths : List ℝ}
    (outer : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      (aligned.horizontalLengths (row + steps) 0
        aligned.shared.mesh.count)
      outerFirst outerLast)
    (east : ModelAttachment.DevelopedBoundaryPath
      (pinchingConstant (I := I) hdim cov htor)
      (aligned.verticalInwardLengths row aligned.shared.mesh.count steps ++
        suffixLengths)
      outerLast modelLast) :
    Nonempty (Σ developedLast : ModelPolarAmbient (TangentSpace I vertex),
      ModelAttachment.DevelopedBoundaryThreePart
        (pinchingConstant (I := I) hdim cov htor)
        (aligned.verticalInwardLengths row 0 steps)
        (aligned.horizontalLengths row 0 aligned.shared.mesh.count)
        suffixLengths outerFirst developedLast) := by
  induction steps generalizing outerFirst outerLast modelLast with
  | zero =>
      exact ⟨⟨modelLast, {
          firstMiddle := outerFirst
          secondMiddle := outerLast
          firstPath := .nil outerFirst
          middlePath := by simpa using outer
          lastPath := by
            simpa only [verticalInwardLengths, List.nil_append] using east
        }⟩⟩
  | succ steps inductionHypothesis =>
      cases east with
      | cons inward eastTail =>
          have hrow :
              row + steps < aligned.shared.mesh.count := by
            omega
          have houterRow :
              row + (steps + 1) = row + steps + 1 := by
            omega
          have outer' : ModelAttachment.DevelopedBoundaryPath
              (pinchingConstant (I := I) hdim cov htor)
              (aligned.horizontalLengths (row + steps + 1) 0
                aligned.shared.mesh.count)
              outerFirst outerLast := by
            simpa only [houterRow] using outer
          have hrightRadial :
              aligned.gridPoint (row + steps + 1)
                  aligned.shared.mesh.count ≠
                aligned.gridPoint (row + steps)
                  aligned.shared.mesh.count :=
            (aligned.gridPoint_ne_radial_succ
              (row + steps) aligned.shared.mesh.count hrow le_rfl).symm
          let inwardEdge :=
            inward.edgeOfLengthNeZero (dist_ne_zero.mpr hrightRadial)
          obtain ⟨rowTail⟩ := aligned.exists_developedRowTail
            hdim cov htor hmet hpinch
            (row + steps) hrow 0 aligned.shared.mesh.count
            (by omega) outer'
            (by simpa using inwardEdge) eastTail (.nil modelLast)
          obtain ⟨split⟩ := rowTail.done.exists_split
            (firstLengths :=
              aligned.horizontalLengths (row + steps) 0
                aligned.shared.mesh.count)
            (secondLengths :=
              aligned.verticalInwardLengths row
                aligned.shared.mesh.count steps ++ suffixLengths)
          have hdoneEnd : rowTail.doneEnd = rowTail.last :=
            rowTail.east.eq_of_nil
          have splitBack : ModelAttachment.DevelopedBoundaryPath
              (pinchingConstant (I := I) hdim cov htor)
              (aligned.verticalInwardLengths row
                aligned.shared.mesh.count steps ++ suffixLengths)
              split.middle rowTail.last := by
            simpa only [hdoneEnd] using split.back
          obtain ⟨⟨developedLast, recursive⟩⟩ := inductionHypothesis
            (modelLast := rowTail.last)
            (outer := split.front) (east := splitBack) (by omega)
          exact ⟨⟨developedLast, {
            firstMiddle := recursive.firstMiddle
            secondMiddle := recursive.secondMiddle
            firstPath := .cons (.regular rowTail.inward) recursive.firstPath
            middlePath := recursive.middlePath
            lastPath := recursive.lastPath }⟩⟩

end Submission.SphereTheorem
