import Submission.InvolutionFractionRootSurjectivity

namespace Submission

noncomputable section

theorem trace_endomorphismOnRangeOfCommute_eq_of_eq
    {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    (A P Q : Module.End K V)
    (hAP : A * P = P * A) (hAQ : A * Q = Q * A) (hPQ : P = Q) :
    LinearMap.trace K (LinearMap.range P)
        (endomorphismOnRangeOfCommute A P hAP) =
      LinearMap.trace K (LinearMap.range Q)
        (endomorphismOnRangeOfCommute A Q hAQ) := by
  subst Q
  rfl

structure CyclicEigenProjectionLiftData
    {R K M : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M]
    (A B : Module.End K (TensorProduct R K M)) (n : ℕ) (μ : K) where
  projector : Module.End R M
  commutes : A * projector.baseChange K = projector.baseChange K * A
  baseChange_eq : projector.baseChange K = cyclicEigenProjection B μ n
  trace_eq_zero :
    LinearMap.trace K (LinearMap.range (projector.baseChange K))
      (endomorphismOnRangeOfCommute A (projector.baseChange K) commutes) = 0

set_option maxHeartbeats 1000000 in
theorem trace_mul_eq_zero_of_cyclicEigenProjection_lifts
    {R K M : Type} [CommRing R] [Field K] [Algebra R K]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    (A B : Module.End K (TensorProduct R K M)) (n : ℕ)
    (hcomm : Commute B A) (hBn : B ^ n = 1) (hn : (n : K) ≠ 0)
    (hspan : ⨆ μ, B.maxGenEigenspace μ = ⊤)
    (hprojector : ∀ μ (_hμ : μ ^ n = 1),
      Nonempty (CyclicEigenProjectionLiftData A B n μ)) :
    LinearMap.trace K (TensorProduct R K M) (A * B) = 0 := by
  apply trace_mul_eq_zero_of_cyclicEigenProjection_traces_zero
    A B n hcomm hBn hn hspan
  intro μ hμ
  obtain ⟨data⟩ := hprojector μ hμ
  calc
    LinearMap.trace K (LinearMap.range (cyclicEigenProjection B μ n))
        (endomorphismOnRangeOfCommute A (cyclicEigenProjection B μ n)
          (cyclicEigenProjection_commutes A B μ n hcomm.symm.eq)) =
        LinearMap.trace K (LinearMap.range (data.projector.baseChange K))
          (endomorphismOnRangeOfCommute A (data.projector.baseChange K)
            data.commutes) :=
      (trace_endomorphismOnRangeOfCommute_eq_of_eq A
        (data.projector.baseChange K) (cyclicEigenProjection B μ n)
        data.commutes (cyclicEigenProjection_commutes A B μ n hcomm.symm.eq)
        data.baseChange_eq).symm
    _ = 0 := data.trace_eq_zero

end

end Submission
