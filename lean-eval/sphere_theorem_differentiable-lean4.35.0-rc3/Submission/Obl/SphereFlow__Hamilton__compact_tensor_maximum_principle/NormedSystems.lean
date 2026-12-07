import Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle.Systems

namespace Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle

open Set

/-- The maximum principle is independent of the chosen norm on the finite-dimensional space. -/
theorem invariant_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (Q : E → E) (hQ : ContDiff ℝ 1 Q) (b : ℝ) (u P : ℝ → K → E)
    (F : Set E) (hF : IsClosed F) (hcv : Convex ℝ F)
    (hinv : ∀ (R : ℝ → E) (c : ℝ), R 0 ∈ F →
      (∀ s ∈ Icc 0 c, HasDerivWithinAt R (Q (R s)) (Icc 0 c) s) →
      ∀ s ∈ Icc 0 c, R s ∈ F)
    (hu : ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Icc 0 b ×ˢ univ))
    (hder : ∀ t ∈ Ioc 0 b, ∀ z, HasDerivWithinAt (fun s => u s z)
      (P t z + Q (u t z)) (Icc 0 b) t)
    (hP : ∀ t ∈ Ioc 0 b, ∀ z, ∀ L : E →L[ℝ] ℝ,
      (∀ w, L (u t w) ≤ L (u t z)) → L (P t z) ≤ 0)
    (hinit : ∀ z, u 0 z ∈ F) : ∀ s ∈ Icc 0 b, ∀ z, u s z ∈ F := by
  let e := toEuclidean (E := E)
  let G := e.symm ⁻¹' F
  let q := fun v => e (Q (e.symm v))
  have hG : IsClosed G := hF.preimage e.symm.continuous
  have hGc : Convex ℝ G := hcv.linear_preimage e.symm.toLinearMap
  have hq : ContDiff ℝ 1 q := e.contDiff.comp (hQ.comp e.symm.contDiff)
  have htangent : ∀ y ∈ G, ∀ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ,
      (∀ v ∈ G, L v ≤ L y) → L (q y) ≤ 0 := by
    intro y hy L hL
    apply reaction_support_nonpos Q hQ F hinv (e.symm y) hy
      (L.comp e.toContinuousLinearMap)
    intro v hv
    have hve : e v ∈ G := by simpa [G] using hv
    simpa using hL (e v) hve
  have hu' : ContinuousOn (fun p : ℝ × K => e (u p.1 p.2)) (Icc 0 b ×ˢ univ) :=
    e.continuous.comp_continuousOn hu
  have hder' : ∀ t ∈ Ioc 0 b, ∀ z, HasDerivWithinAt (fun s => e (u s z))
      (e (P t z) + q (e (u t z))) (Icc 0 b) t := by
    intro t ht z
    convert! e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t (hder t ht z) using 1
    simp [q]
  have hP' : ∀ t ∈ Ioc 0 b, ∀ z,
      ∀ L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ,
      (∀ w, L (e (u t w)) ≤ L (e (u t z))) → L (e (P t z)) ≤ 0 := by
    intro t ht z L hmax
    exact hP t ht z (L.comp e.toContinuousLinearMap) hmax
  have hinit' : ∀ z, e (u 0 z) ∈ G := by
    intro z
    simpa [G] using hinit z
  have h := invariant_innerProduct q hq b (fun t z => e (u t z)) (fun t z => e (P t z))
    G hG hGc htangent hu' hder' hP' hinit'
  intro s hs z
  simpa [G] using h s hs z

end Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle
