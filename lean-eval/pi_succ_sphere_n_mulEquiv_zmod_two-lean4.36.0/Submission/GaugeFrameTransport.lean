import Mathlib
import Submission.CodomainEquivDelta
import Submission.SOFrameGauge
import Submission.SOGramSchmidtLeftGauge

/-!
# Transport of the orbit frame class along a smooth `SO(n)` codomain gauge

A smooth field `Q : ℝ^{n+1} → SO(n)` acts on the codomain of a framed defining
map, `g ↦ Q · g` (`FramedLevelSet.gaugeTransform` through
`SOFrameGauge.toCLM`).  The zero fiber is unchanged, and at fiber points

* `gradVec (Q · g) j x = ∑ k, Q x j k • gradVec g k x`   (`gradVec_transform`),
* `kerCross (Q · g) x = kerCross g x`                    (`kerCross_transform`),
* `tauField (Q · g) x = tauField g x`                    (`tauField_transform`),

so the whole intrinsic frame is recombined by the block matrix
`tangentNormalBlock 1 (Q x)` acting on the *index*
(`frameAt_transform`).  Since the tamed fields of the two presentations
therefore have the same flow on the common fiber (`flow_transform`), the two
orbit frame loops are Gram--Schmidt projections of the same row frame up to
that left action, and `loopClassZ2_matrixGramSchmidtSO_leftMul` gives the
shift.

Main result: `fundamentalFrameClass_transform` and
`orbitFrameClass_transform`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Matrix InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace unitInterval

namespace Submission

/-- A smooth field of special-orthogonal codomain gauges. -/
structure SmoothSOGauge (n : ℕ) where
  /-- The special-orthogonal matrix at each ambient point. -/
  mat : EuclideanSpace ℝ (Fin (n + 1)) → SOGroup n
  /-- Entrywise smoothness. -/
  smooth : ∀ i j, ContDiff ℝ ∞ fun x =>
    ((mat x : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) i j

namespace SmoothSOGauge

variable {n : ℕ} (G : SmoothSOGauge n)

/-- The continuous-linear codomain action of the gauge. -/
def clm : EuclideanSpace ℝ (Fin (n + 1)) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fun x => SOFrameGauge.toCLM (G.mat x)

theorem contDiff_clm : ContDiff ℝ ∞ G.clm :=
  SOFrameGauge.contDiff_toCLM G.smooth

theorem bijective_clm (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Function.Bijective (G.clm x) :=
  SOFrameGauge.toCLM_bijective (G.mat x)

/-- The gauged presentation. -/
def transform (X : FramedLevelSet n) : FramedLevelSet n :=
  X.gaugeTransform G.clm G.contDiff_clm G.bijective_clm

@[simp] theorem transform_g (X : FramedLevelSet n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (G.transform X).g x = G.clm x (X.g x) := rfl

theorem transform_fiber (X : FramedLevelSet n) :
    (G.transform X).fiber = X.fiber :=
  X.gaugeTransform_fiber _ _ _

theorem mem_transform_fiber {X : FramedLevelSet n}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ X.fiber) :
    x ∈ (G.transform X).fiber := by
  rw [G.transform_fiber X]
  exact hx

theorem mem_fiber_of_mem_transform_fiber {X : FramedLevelSet n}
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (G.transform X).fiber) :
    x ∈ X.fiber := by
  rwa [G.transform_fiber X] at hx

/-! ## The frame of the gauged presentation -/

/-- At a fiber point the component gradients are recombined by the gauge
matrix. -/
theorem gradVec_transform (X : FramedLevelSet n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ X.fiber) (j : Fin n) :
    gradVec (G.transform X).g j x =
      ∑ k, ((G.mat x : SOGroup n) : Matrix (Fin n) (Fin n) ℝ) j k •
        gradVec X.g k x := by
  have hx0 : X.g x = 0 := hx
  have hfd : fderiv ℝ (G.transform X).g x =
      (G.clm x).comp (fderiv ℝ X.g x) :=
    fderiv_gauge_apply_of_eq_zero G.contDiff_clm X.smooth hx0
  apply InnerProductSpace.ext_inner_right_basis
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  intro w
  rw [inner_gradVec, hfd, ContinuousLinearMap.comp_apply]
  change SOFrameGauge.toCLM (G.mat x)
    (fderiv ℝ X.g x ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis w)) j = _
  rw [SOFrameGauge.toCLM_apply_coord, sum_inner]
  simp_rw [real_inner_smul_left, inner_gradVec]

/-- The unnormalized kernel field is unchanged by a special-orthogonal
codomain gauge. -/
theorem kerCross_transform (X : FramedLevelSet n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ X.fiber) :
    kerCross (G.transform X).g x = kerCross X.g x := by
  have hrow : (fun j => gradVec (G.transform X).g j x) =
      normalRowAction ((G.mat x : SOGroup n) : Matrix (Fin n) (Fin n) ℝ)
        (fun j => gradVec X.g j x) := by
    funext j
    exact G.gradVec_transform X hx j
  unfold kerCross
  rw [hrow, crossVec_frameRowAction_normals,
    (Matrix.mem_specialOrthogonalGroup_iff.mp (G.mat x).property).2, one_smul]

/-- The oriented unit kernel field is unchanged by a special-orthogonal
codomain gauge. -/
theorem tauField_transform (X : FramedLevelSet n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ X.fiber) :
    tauField (G.transform X).g x = tauField X.g x := by
  unfold tauField
  rw [G.kerCross_transform X hx]

/-- The intrinsic frame of the gauged presentation is the row action of the
tangent-normal block of the gauge on the original frame. -/
theorem frameAt_transform (X : FramedLevelSet n)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ X.fiber) :
    frameAt (G.transform X) x =
      frameRowAction
        (tangentNormalBlock 1
          ((G.mat x : SOGroup n) : Matrix (Fin n) (Fin n) ℝ))
        (frameAt X x) := by
  funext r
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r, rfl⟩
  · simp [frameRowAction, Fin.sum_univ_succ, tangentNormalBlock, frameAt,
      G.tauField_transform X hx]
  · simp only [frameAt, Fin.cons_succ, G.gradVec_transform X hx]
    simp [frameRowAction, Fin.sum_univ_succ, tangentNormalBlock]

/-! ## The tangent-normal block as an `SO(n+1)` element -/

/-- The tangent-normal block of a special-orthogonal matrix is special
orthogonal. -/
def blockSO (A : SOGroup n) : SOGroup (n + 1) := by
  refine ⟨tangentNormalBlock 1 ((A : Matrix (Fin n) (Fin n) ℝ)), ?_⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  have horth : (A : Matrix (Fin n) (Fin n) ℝ) *
      (A : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).1
  constructor
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext r c
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨r, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨c, rfl⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, tangentNormalBlock, Function.swap]
    · rw [Matrix.one_apply]
      simp [Matrix.mul_apply, Fin.sum_univ_succ, tangentNormalBlock,
        (Fin.succ_ne_zero c).symm, Function.swap]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, tangentNormalBlock, Function.swap]
    · have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M r c) horth
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
        tangentNormalBlock, Function.swap] using h
  · rw [det_tangentNormalBlock,
      (Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2]
    norm_num

@[simp] theorem blockSO_coe (A : SOGroup n) :
    ((blockSO A : SOGroup (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      tangentNormalBlock 1 ((A : Matrix (Fin n) (Fin n) ℝ)) := rfl

theorem continuous_blockSO :
    Continuous fun A : SOGroup n => blockSO A := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact ((continuous_apply j).comp
      ((continuous_apply i).comp continuous_SOGroup_val))

/-! ## The flow of the gauged presentation -/

theorem flow_transform {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    V.flow p = U.flow p := by
  have hp' : p ∈ (G.transform X).fiber := G.mem_transform_fiber hp
  apply V.solution_unique (t₀ := 0)
  · exact V.hasDerivAt_flow p
  · intro t
    have h := U.hasDerivAt_flow p t
    have ht' : U.flow p t ∈ (G.transform X).fiber := U.flow_mem_fiber hp' t
    have ht : U.flow p t ∈ X.fiber := G.mem_fiber_of_mem_transform_fiber ht'
    have hv : V.v (U.flow p t) = U.v (U.flow p t) := by
      rw [V.v_eq_tau_of_mem_fiber ht, U.v_eq_tau_of_mem_fiber ht',
        G.tauField_transform X ht]
    rwa [hv]
  · rw [V.flow_zero, U.flow_zero]

theorem orbit_transform {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    V.orbit p = U.orbit p := by
  unfold TamedField.orbit
  rw [G.flow_transform V U hp]

theorem fundamentalPeriod_transform {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    V.fundamentalPeriod hp =
      U.fundamentalPeriod (G.mem_transform_fiber hp) := by
  have hflow : V.flow p = U.flow p := G.flow_transform V U hp
  apply le_antisymm
  · apply V.fundamentalPeriod_le_period hp
      (U.fundamentalPeriod_pos (G.mem_transform_fiber hp))
    simpa [hflow] using
      U.fundamentalPeriod_periodic (G.mem_transform_fiber hp)
  · apply U.fundamentalPeriod_le_period (G.mem_transform_fiber hp)
      (V.fundamentalPeriod_pos hp)
    simpa [← hflow] using V.fundamentalPeriod_periodic hp

theorem orbitFinset_transform {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X)) :
    V.orbitFinset = U.orbitFinset := by
  apply Finset.ext
  intro O
  simp only [V.mem_orbitFinset, U.mem_orbitFinset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, G.mem_transform_fiber hp, G.orbit_transform V U hp⟩
  · rintro ⟨p, hp, rfl⟩
    have hp' : p ∈ X.fiber := G.mem_fiber_of_mem_transform_fiber hp
    exact ⟨p, hp', (G.orbit_transform V U hp').symm⟩

/-- Canonical identification of the orbit indices of the two presentations. -/
def orbitIndexTransport {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X)) (O : V.OrbitIndex) : U.OrbitIndex :=
  ⟨O.1, by rw [← G.orbitFinset_transform V U]; exact O.2⟩

@[simp] theorem orbitIndexTransport_coe {X : FramedLevelSet n}
    (V : TamedField X) (U : TamedField (G.transform X)) (O : V.OrbitIndex) :
    ((G.orbitIndexTransport V U O : U.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) = (O : Set _) := rfl

end SmoothSOGauge

variable {n : ℕ}

/-! ## The raw row-frame loop -/

theorem matrixRows_rowsMatrix_self {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin k)) :
    matrixRows (rowsMatrix v) = v := rfl

theorem continuous_rowsMatrix_frameAt (X : FramedLevelSet n)
    {T : Type*} [TopologicalSpace T]
    {curve : T → EuclideanSpace ℝ (Fin (n + 1))} (hc : Continuous curve)
    (hreg : ∀ t, curve t ∈ regularSet X.g) :
    Continuous fun t => rowsMatrix (frameAt X (curve t)) := by
  apply continuous_matrix
  intro i j
  have h := continuous_frameAt_comp X hc hreg i
  exact (EuclideanSpace.proj j).continuous.comp h

/-- The raw (un-orthonormalized) row-frame loop of an orbit, run once over the
unit interval. -/
def rawFrameLoop {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    C(I, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) where
  toFun u := rowsMatrix (frameAt X (V.flow p ((u : ℝ) * V.fundamentalPeriod hp)))
  continuous_toFun := by
    apply continuous_rowsMatrix_frameAt X
      ((V.continuous_flow p).comp (continuous_subtype_val.mul continuous_const))
    intro t
    exact X.fiber_subset_regularSet (V.flow_mem_fiber hp _)

@[simp] theorem rawFrameLoop_apply {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) (u : I) :
    rawFrameLoop V hp u =
      rowsMatrix (frameAt X (V.flow p ((u : ℝ) * V.fundamentalPeriod hp))) :=
  rfl

theorem det_rawFrameLoop_pos {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) (u : I) :
    0 < (rawFrameLoop V hp u).det :=
  det_rowsMatrix_frameAt_pos X
    (X.fiber_subset_regularSet (V.flow_mem_fiber hp _))

theorem rawFrameLoop_closed {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    rawFrameLoop V hp 0 = rawFrameLoop V hp 1 := by
  have hper := V.fundamentalPeriod_periodic hp 0
  change rowsMatrix (frameAt X (V.flow p (((0 : I) : ℝ) *
      V.fundamentalPeriod hp))) =
    rowsMatrix (frameAt X (V.flow p (((1 : I) : ℝ) * V.fundamentalPeriod hp)))
  rw [show (((0 : I) : ℝ)) = 0 from rfl, show (((1 : I) : ℝ)) = 1 from rfl,
    zero_mul, one_mul]
  rw [show V.flow p (V.fundamentalPeriod hp) = V.flow p 0 by
    simpa using hper]

/-- The intrinsic frame loop is the Gram--Schmidt projection of the raw row
frame loop. -/
theorem fundamentalFrameLoop_eq {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    V.fundamentalFrameLoop hp =
      positiveMatrixSOMap (rawFrameLoop V hp) (det_rawFrameLoop_pos V hp) := by
  apply ContinuousMap.ext
  intro u
  apply Subtype.ext
  rfl

namespace SmoothSOGauge

variable {n : ℕ} (G : SmoothSOGauge n)

theorem continuous_mat : Continuous G.mat := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  exact (G.smooth i j).continuous

/-- The `SO(n)` loop traced by the gauge along an orbit. -/
def gaugeLoop {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    C(I, SOGroup n) where
  toFun u := G.mat (V.flow p ((u : ℝ) * V.fundamentalPeriod hp))
  continuous_toFun :=
    G.continuous_mat.comp
      ((V.continuous_flow p).comp (continuous_subtype_val.mul continuous_const))

@[simp] theorem gaugeLoop_apply {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) (u : I) :
    G.gaugeLoop V hp u =
      G.mat (V.flow p ((u : ℝ) * V.fundamentalPeriod hp)) := rfl

theorem gaugeLoop_closed {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    G.gaugeLoop V hp 0 = G.gaugeLoop V hp 1 := by
  have hper := V.fundamentalPeriod_periodic hp 0
  change G.mat (V.flow p (((0 : I) : ℝ) * V.fundamentalPeriod hp)) =
    G.mat (V.flow p (((1 : I) : ℝ) * V.fundamentalPeriod hp))
  rw [show (((0 : I) : ℝ)) = 0 from rfl, show (((1 : I) : ℝ)) = 1 from rfl,
    zero_mul, one_mul]
  rw [show V.flow p (V.fundamentalPeriod hp) = V.flow p 0 by
    simpa using hper]

/-- The tangent-normal block of the gauge loop, as a loop in `SO(n+1)`. -/
def blockGaugeLoop {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    C(I, SOGroup (n + 1)) :=
  ⟨fun u => blockSO (G.gaugeLoop V hp u),
    continuous_blockSO.comp (G.gaugeLoop V hp).continuous⟩

@[simp] theorem blockGaugeLoop_apply {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) (u : I) :
    G.blockGaugeLoop V hp u = blockSO (G.gaugeLoop V hp u) := rfl

theorem blockGaugeLoop_closed {X : FramedLevelSet n} (V : TamedField X)
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    G.blockGaugeLoop V hp 0 = G.blockGaugeLoop V hp 1 := by
  change blockSO (G.gaugeLoop V hp 0) = blockSO (G.gaugeLoop V hp 1)
  rw [G.gaugeLoop_closed V hp]

/-- The raw row-frame loop of the gauged presentation is the left gauge action
on the raw row-frame loop of the original. -/
theorem rawFrameLoop_transform {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    rawFrameLoop U (G.mem_transform_fiber hp) =
      soMatrixLeftMul (G.blockGaugeLoop V hp) (rawFrameLoop V hp) := by
  apply ContinuousMap.ext
  intro u
  have hflow : U.flow p = V.flow p := (G.flow_transform V U hp).symm
  have hper : U.fundamentalPeriod (G.mem_transform_fiber hp) =
      V.fundamentalPeriod hp := (G.fundamentalPeriod_transform V U hp).symm
  change rowsMatrix (frameAt (G.transform X)
      (U.flow p ((u : ℝ) * U.fundamentalPeriod (G.mem_transform_fiber hp)))) =
    _
  rw [hflow, hper]
  have hmem : V.flow p ((u : ℝ) * V.fundamentalPeriod hp) ∈ X.fiber :=
    V.flow_mem_fiber hp _
  rw [G.frameAt_transform X hmem, rowsMatrix_frameRowAction]
  rfl

/-- **The gauge shift of the intrinsic frame class at a fiber point.** -/
theorem fundamentalFrameClass_transform {X : FramedLevelSet n}
    (V : TamedField X) (U : TamedField (G.transform X))
    {p : EuclideanSpace ℝ (Fin (n + 1))} (hp : p ∈ X.fiber) :
    U.fundamentalFrameClass (G.mem_transform_fiber hp) =
      loopClassZ2 (G.blockGaugeLoop V hp) (G.blockGaugeLoop_closed V hp) +
        V.fundamentalFrameClass hp := by
  have hmain := loopClassZ2_matrixGramSchmidtSO_leftMul
    (G.blockGaugeLoop V hp) (rawFrameLoop V hp) (det_rawFrameLoop_pos V hp)
    (G.blockGaugeLoop_closed V hp) (rawFrameLoop_closed V hp)
  have hU : U.fundamentalFrameClass (G.mem_transform_fiber hp) =
      loopClassZ2 (positiveMatrixSOMap
          (soMatrixLeftMul (G.blockGaugeLoop V hp) (rawFrameLoop V hp))
          (det_soMatrixLeftMul_pos _ _ (det_rawFrameLoop_pos V hp)))
        (positiveMatrixSOMap_closed _ _
          (soMatrixLeftMul_closed _ _ (G.blockGaugeLoop_closed V hp)
            (rawFrameLoop_closed V hp))) := by
    unfold TamedField.fundamentalFrameClass
    apply loopClassZ2_congr_fun
    rw [fundamentalFrameLoop_eq U (G.mem_transform_fiber hp)]
    congr 1
    exact G.rawFrameLoop_transform V U hp
  have hV : V.fundamentalFrameClass hp =
      loopClassZ2 (positiveMatrixSOMap (rawFrameLoop V hp)
          (det_rawFrameLoop_pos V hp))
        (positiveMatrixSOMap_closed _ _ (rawFrameLoop_closed V hp)) := by
    unfold TamedField.fundamentalFrameClass
    apply loopClassZ2_congr_fun
    exact fundamentalFrameLoop_eq V hp
  rw [hU, hV, hmain]

/-- The `SO(n)` loop traced by the gauge along an orbit component. -/
def orbitGaugeLoop {X : FramedLevelSet n} (V : TamedField X)
    (O : V.OrbitIndex) : C(I, SOGroup n) :=
  G.gaugeLoop V (V.orbitPoint_mem_fiber O)

theorem orbitGaugeLoop_closed {X : FramedLevelSet n} (V : TamedField X)
    (O : V.OrbitIndex) :
    G.orbitGaugeLoop V O 0 = G.orbitGaugeLoop V O 1 :=
  G.gaugeLoop_closed V (V.orbitPoint_mem_fiber O)

/-- The tangent-normal block of the orbit gauge loop. -/
def orbitBlockGaugeLoop {X : FramedLevelSet n} (V : TamedField X)
    (O : V.OrbitIndex) : C(I, SOGroup (n + 1)) :=
  G.blockGaugeLoop V (V.orbitPoint_mem_fiber O)

theorem orbitBlockGaugeLoop_closed {X : FramedLevelSet n} (V : TamedField X)
    (O : V.OrbitIndex) :
    G.orbitBlockGaugeLoop V O 0 = G.orbitBlockGaugeLoop V O 1 :=
  G.blockGaugeLoop_closed V (V.orbitPoint_mem_fiber O)

/-- **The gauge shift of the orbit frame class, in block form.**

A smooth `SO(n)`-valued codomain gauge shifts the `ZMod 2` frame class of every
orbit component by the class of the `SO(n+1)` tangent-normal block loop it
traces along that component. -/
theorem orbitFrameClass_transform {X : FramedLevelSet n} (V : TamedField X)
    (U : TamedField (G.transform X)) (O : V.OrbitIndex) :
    U.orbitFrameClass (G.orbitIndexTransport V U O) =
      V.orbitFrameClass O +
        loopClassZ2 (G.orbitBlockGaugeLoop V O)
          (G.orbitBlockGaugeLoop_closed V O) := by
  have hp : V.orbitPoint O ∈ X.fiber := V.orbitPoint_mem_fiber O
  have hp' : V.orbitPoint O ∈ (G.transform X).fiber := G.mem_transform_fiber hp
  have hOp : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      V.orbit (V.orbitPoint O) := V.orbitPoint_orbit O
  have hOq : ((G.orbitIndexTransport V U O : U.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      U.orbit (U.orbitPoint (G.orbitIndexTransport V U O)) :=
    U.orbitPoint_orbit (G.orbitIndexTransport V U O)
  have hsets : ((G.orbitIndexTransport V U O : U.OrbitIndex) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) := rfl
  have hVU : V.orbit (V.orbitPoint O) = U.orbit (V.orbitPoint O) :=
    G.orbit_transform V U hp
  have hqOrbit : U.orbitPoint (G.orbitIndexTransport V U O) ∈
      U.orbit (V.orbitPoint O) := by
    rw [← hVU, ← hOp, ← hsets, hOq]
    exact U.mem_orbit_self _
  have hbase : U.fundamentalFrameClass (U.orbit_subset_fiber hp' hqOrbit) =
      U.fundamentalFrameClass hp' :=
    U.fundamentalFrameClass_eq_of_mem_orbit hp' hqOrbit
  have hstep : U.fundamentalFrameClass hp' =
      loopClassZ2 (G.blockGaugeLoop V hp) (G.blockGaugeLoop_closed V hp) +
        V.fundamentalFrameClass hp :=
    G.fundamentalFrameClass_transform V U hp
  change U.fundamentalFrameClass
      (U.orbitPoint_mem_fiber (G.orbitIndexTransport V U O)) =
    V.fundamentalFrameClass hp + _
  rw [show U.fundamentalFrameClass
        (U.orbitPoint_mem_fiber (G.orbitIndexTransport V U O)) =
      U.fundamentalFrameClass (U.orbit_subset_fiber hp' hqOrbit) from rfl,
    hbase, hstep, add_comm]
  rfl

end SmoothSOGauge

end Submission
