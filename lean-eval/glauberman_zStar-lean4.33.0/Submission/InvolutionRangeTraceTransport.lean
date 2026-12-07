import Submission.InvolutionConcreteTraceRecombination

namespace Submission

noncomputable section

theorem trace_endomorphismOnRangeOfCommute_eq_trace_mul
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (A P : Module.End K V) (hP : IsIdempotentElem P)
    (hcomm : A * P = P * A) :
    LinearMap.trace K (LinearMap.range P)
        (endomorphismOnRangeOfCommute A P hcomm) =
      LinearMap.trace K V (A * P) := by
  let projection : V →ₗ[K] LinearMap.range P :=
    P.codRestrict (LinearMap.range P) (LinearMap.mem_range_self P)
  let inclusion : LinearMap.range P →ₗ[K] V := (LinearMap.range P).subtype
  let restricted := endomorphismOnRangeOfCommute A P hcomm
  let includedRestricted : LinearMap.range P →ₗ[K] V :=
    inclusion.comp restricted
  have hprojectionIncluded : projection.comp includedRestricted = restricted := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change P (A x.1) = A x.1
    obtain ⟨y, hy⟩ := (restricted x).property
    change P y = A x.1 at hy
    calc
      P (A x.1) = P (P y) := congrArg P hy.symm
      _ = P y := LinearMap.congr_fun hP y
      _ = A x.1 := hy
  have hincludedProjection : includedRestricted.comp projection = A * P := by
    apply LinearMap.ext
    intro x
    rfl
  calc
    LinearMap.trace K (LinearMap.range P) restricted =
        LinearMap.trace K (LinearMap.range P)
          (projection.comp includedRestricted) :=
      congrArg (LinearMap.trace K (LinearMap.range P)) hprojectionIncluded.symm
    _ = LinearMap.trace K V (includedRestricted.comp projection) :=
      (LinearMap.trace_comp_comm' projection includedRestricted).symm
    _ = LinearMap.trace K V (A * P) :=
      congrArg (LinearMap.trace K V) hincludedProjection

set_option maxHeartbeats 1000000 in
theorem idempotentRangeBaseChangeEquiv_conj_restriction
    {R K M : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M]
    (A P : Module.End R M) (hP : IsIdempotentElem P)
    (hcomm : A * P = P * A) :
    (idempotentRangeBaseChangeEquiv (k := K) P hP).conj
        ((endomorphismOnRangeOfCommute A P hcomm).baseChange K) =
      endomorphismOnRangeOfCommute (A.baseChange K) (P.baseChange K)
        (LinearMap.baseChange_commutes_of_commutes A P hcomm) := by
  let rangeEquiv : TensorProduct R K (LinearMap.range P) ≃ₗ[K]
      LinearMap.range (P.baseChange K) :=
    idempotentRangeBaseChangeEquiv (k := K) P hP
  let inclusion : LinearMap.range P →ₗ[R] M := (LinearMap.range P).subtype
  let restricted := endomorphismOnRangeOfCommute A P hcomm
  have hintertwines : inclusion.comp restricted = A.comp inclusion := by
    apply LinearMap.ext
    intro x
    rfl
  have hintertwinesBaseChange :
      inclusion.baseChange K ∘ₗ restricted.baseChange K =
        A.baseChange K ∘ₗ inclusion.baseChange K := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [LinearMap.comp_apply, map_add, hx, hy]
    | tmul a x =>
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul]
        exact congrArg (fun y ↦ a ⊗ₜ[R] y)
          (LinearMap.congr_fun hintertwines x)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change rangeEquiv
      (restricted.baseChange K (rangeEquiv.symm x)) = A.baseChange K x.1
  calc
    (rangeEquiv (restricted.baseChange K (rangeEquiv.symm x))).1 =
        inclusion.baseChange K (restricted.baseChange K (rangeEquiv.symm x)) :=
      idempotentRangeBaseChangeEquiv_apply (k := K) P hP _
    _ = A.baseChange K
        (inclusion.baseChange K (rangeEquiv.symm x)) :=
      LinearMap.congr_fun hintertwinesBaseChange (rangeEquiv.symm x)
    _ = A.baseChange K x.1 := by
      rw [← idempotentRangeBaseChangeEquiv_apply (k := K) P hP]
      simp only [rangeEquiv, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
theorem trace_baseChange_restriction_eq_trace_mul_baseChange
    {R K M : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (A P : Module.End R M) (hP : IsIdempotentElem P)
    (hcomm : A * P = P * A) :
    LinearMap.trace K (TensorProduct R K (LinearMap.range P))
        ((endomorphismOnRangeOfCommute A P hcomm).baseChange K) =
      LinearMap.trace K (TensorProduct R K M)
        (A.baseChange K * P.baseChange K) := by
  let projection : M →ₗ[R] LinearMap.range P :=
    P.codRestrict (LinearMap.range P) (LinearMap.mem_range_self P)
  let inclusion : LinearMap.range P →ₗ[R] M := (LinearMap.range P).subtype
  let restricted := endomorphismOnRangeOfCommute A P hcomm
  let projectionK := projection.baseChange K
  let inclusionK := inclusion.baseChange K
  let restrictedK := restricted.baseChange K
  let includedRestrictedK := inclusionK.comp restrictedK
  have hprojectionInclusion : projection.comp inclusion = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change P x.1 = x.1
    rw [← hy]
    exact LinearMap.congr_fun hP y
  have hinclusionProjection : inclusion.comp projection = P := rfl
  have hinclusionRestricted : inclusion.comp restricted = A.comp inclusion := by
    apply LinearMap.ext
    intro x
    rfl
  have hprojectionInclusionK : projectionK.comp inclusionK = LinearMap.id := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
        simp only [projectionK, inclusionK, LinearMap.comp_apply,
          LinearMap.baseChange_tmul, LinearMap.id_apply]
        exact congrArg (fun y ↦ a ⊗ₜ[R] y)
          (LinearMap.congr_fun hprojectionInclusion x)
  have hinclusionProjectionK : inclusionK.comp projectionK = P.baseChange K := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
        simp only [inclusionK, projectionK, LinearMap.comp_apply,
          LinearMap.baseChange_tmul]
        exact congrArg (fun y ↦ a ⊗ₜ[R] y)
          (LinearMap.congr_fun hinclusionProjection x)
  have hinclusionRestrictedK : inclusionK.comp restrictedK =
      A.baseChange K ∘ₗ inclusionK := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a x =>
        simp only [inclusionK, restrictedK, LinearMap.comp_apply,
          LinearMap.baseChange_tmul]
        exact congrArg (fun y ↦ a ⊗ₜ[R] y)
          (LinearMap.congr_fun hinclusionRestricted x)
  have hright : projectionK.comp includedRestrictedK = restrictedK := by
    apply LinearMap.ext
    intro x
    change projectionK (inclusionK (restrictedK x)) = restrictedK x
    exact LinearMap.congr_fun hprojectionInclusionK (restrictedK x)
  have hleft : includedRestrictedK.comp projectionK =
      A.baseChange K * P.baseChange K := by
    apply LinearMap.ext
    intro x
    change inclusionK (restrictedK (projectionK x)) =
      A.baseChange K (P.baseChange K x)
    calc
      inclusionK (restrictedK (projectionK x)) =
          A.baseChange K (inclusionK (projectionK x)) :=
        LinearMap.congr_fun hinclusionRestrictedK (projectionK x)
      _ = A.baseChange K (P.baseChange K x) :=
        congrArg (A.baseChange K)
          (LinearMap.congr_fun hinclusionProjectionK x)
  calc
    LinearMap.trace K (TensorProduct R K (LinearMap.range P)) restrictedK =
        LinearMap.trace K (TensorProduct R K (LinearMap.range P))
          (projectionK.comp includedRestrictedK) :=
      congrArg (LinearMap.trace K (TensorProduct R K (LinearMap.range P)))
        hright.symm
    _ = LinearMap.trace K (TensorProduct R K M)
        (includedRestrictedK.comp projectionK) :=
      (LinearMap.trace_comp_comm' projectionK includedRestrictedK).symm
    _ = LinearMap.trace K (TensorProduct R K M)
        (A.baseChange K * P.baseChange K) :=
      congrArg (LinearMap.trace K (TensorProduct R K M)) hleft

end

end Submission
