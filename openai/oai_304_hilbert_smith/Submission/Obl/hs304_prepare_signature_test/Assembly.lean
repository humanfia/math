import Submission.Obl.hs304_prepare_signature_test.OrbitAverage

namespace Submission.Obl.hs304_prepare_signature_test

open Submission.Lib.HS304LocalInterfaces
open Submission.Seed.HSPort.hs_newman

/-- Preparation on an already stabilized chart. The geometric input consists
of the ordinary domain collapse and one ball pinch of unit degree. -/
theorem prepare_on_chart
    (hcomp : Compactification) (havg : Averaging) (horbit : CompactOrbitSpaces)
    (n p : ℕ) [Fact p.Prime]
    (W : Set (EuclideanSpace ℝ (Fin (2 * n + 3)))) (hW : IsOpen W)
    [A₀ : AddAction (PadicInt p) W] [hA₀ : ContinuousVAdd (PadicInt p) W]
    (hsquare : ∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = b +ᵥ x)
    (hfaith : ∀ b : PadicInt p, b ≠ 0 → ∃ x : W, b +ᵥ x ≠ x)
    (c : C(Sphere (2 * n + 3), OnePoint W))
    (hc : ∀ x : W, c (onePointSphereHomeomorph (2 * n + 2)
      (OnePoint.some (x : EuclideanSpace ℝ (Fin (2 * n + 3))))) = OnePoint.some x)
    (hcout : ∀ x : EuclideanSpace ℝ (Fin (2 * n + 3)), x ∉ W →
      c (onePointSphereHomeomorph (2 * n + 2) (OnePoint.some x)) = OnePoint.infty)
    (hcinfty : c (onePointSphereHomeomorph (2 * n + 2) OnePoint.infty) = OnePoint.infty)
    (z : EuclideanSpace ℝ (Fin (2 * n + 3))) (r : ℝ)
    (hr : 0 < r) (hball : Metric.closedBall z r ⊆ W)
    (f : C(OnePoint W, OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3)))))
    (hf : ∀ w : W, f (OnePoint.some w) = ballCollapse z r (w : EuclideanSpace ℝ (Fin (2 * n + 3))))
    (hfinfty : f OnePoint.infty = OnePoint.infty)
    (hdegree : IsUnit (sphereDegree (2 * n + 2)
      (((onePointSphereHomeomorph (2 * n + 2) : C(_, _)).comp f).comp c))) :
    ∃ (A : AddAction (PadicInt p) W) (B : AddAction (PadicInt p) (OnePoint W)),
      @ContinuousVAdd (PadicInt p) W A.toVAdd inferInstance inferInstance ∧
      @ContinuousVAdd (PadicInt p) (OnePoint W) B.toVAdd inferInstance inferInstance ∧
      (fun (Y : Type) [TopologicalSpace Y] (q : C(OnePoint W, Y)) =>
        (∀ b : PadicInt p, ∃ r : W ≃ₜ W, ∀ x : W, r (r x) = A.vadd b x) ∧
        (∀ (b : PadicInt p) (x : W), B.vadd b (OnePoint.some x) = OnePoint.some (A.vadd b x)) ∧
        (∀ b : PadicInt p, B.vadd b OnePoint.infty = OnePoint.infty) ∧
        TopologicalSpace.MetrizableSpace (OnePoint W) ∧
        TopologicalSpace.MetrizableSpace Y ∧
        ∃ (c : C(Sphere (2 * n + 3), OnePoint W)) (a : C(Y, Sphere (2 * n + 3))),
          (∀ x : W, c (onePointSphereHomeomorph (2 * n + 2)
            (OnePoint.some (x : EuclideanSpace ℝ (Fin (2 * n + 3))))) = OnePoint.some x) ∧
          (∀ x : EuclideanSpace ℝ (Fin (2 * n + 3)), x ∉ W →
            c (onePointSphereHomeomorph (2 * n + 2) (OnePoint.some x)) = OnePoint.infty) ∧
          c (onePointSphereHomeomorph (2 * n + 2) OnePoint.infty) = OnePoint.infty ∧
          (∀ b : PadicInt p, b ≠ 0 → ∃ x : W, A.vadd b x ≠ x) ∧
          (∃ (z : EuclideanSpace ℝ (Fin (2 * n + 3))) (r : ℝ),
            0 < r ∧ Metric.closedBall z r ⊆ W ∧
            ∃ f : C(OnePoint W, OnePoint (EuclideanSpace ℝ (Fin (2 * n + 3)))),
              (∀ w : W, f (OnePoint.some w) = ballCollapse z r (w : EuclideanSpace ℝ (Fin (2 * n + 3)))) ∧
              f OnePoint.infty = OnePoint.infty ∧
              (a.comp q).Homotopic ((onePointSphereHomeomorph (2 * n + 2) : C(_, _)).comp f)) ∧
          IsUnit (sphereDegree (2 * n + 2) ((a.comp q).comp c)))
        (Quotient (@AddAction.orbitRel (PadicInt p) (OnePoint W) inferInstance B))
        (@orbitMap (PadicInt p) (OnePoint W) inferInstance inferInstance B) := by
  letI : LocallyCompactSpace W := hW.locallyCompactSpace
  obtain ⟨B₀, hB₀, hsome, hinfty, hmetric⟩ := hcomp (PadicInt p) W
  letI : AddAction (PadicInt p) (OnePoint W) := B₀
  letI : ContinuousVAdd (PadicInt p) (OnePoint W) := hB₀
  letI : TopologicalSpace.MetrizableSpace (OnePoint W) := hmetric
  obtain ⟨s, a, ha⟩ := exists_averaged_test havg p (2 * n + 3) (OnePoint W)
    ((onePointSphereHomeomorph (2 * n + 2) : C(_, _)).comp f)
  let t : PadicInt p := (p : PadicInt p) ^ s
  have ht : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hA := @continuousVAdd_scaledAction p inferInstance W inferInstance A₀ hA₀ t
  have hB := @continuousVAdd_scaledAction p inferInstance (OnePoint W) inferInstance B₀ hB₀ t
  let A : AddAction (PadicInt p) W := @scaledAction p inferInstance W A₀ t
  let B : AddAction (PadicInt p) (OnePoint W) := @scaledAction p inferInstance (OnePoint W) B₀ t
  letI : AddAction (PadicInt p) W := A
  letI : AddAction (PadicInt p) (OnePoint W) := B
  letI : ContinuousVAdd (PadicInt p) W := hA
  letI : ContinuousVAdd (PadicInt p) (OnePoint W) := hB
  obtain ⟨hcompactY, hmetricY⟩ := horbit (PadicInt p) (OnePoint W)
  refine ⟨A, B, hA, hB, ?_, ?_, ?_, hmetric, hmetricY, c, a,
    hc, hcout, hcinfty, ?_, ⟨z, r, hr, hball, f, hf, hfinfty, ha⟩, ?_⟩
  · intro b
    exact hsquare (t * b)
  · intro b x
    exact hsome (t * b) x
  · intro b
    exact hinfty (t * b)
  · intro b hb
    exact hfaith (t * b) (mul_ne_zero ht hb)
  · have heq := homologicalDegree_homotopic
      (sphereHomologyCoordinate (2 * n + 2)) (sphereHomologyCoordinate (2 * n + 2))
      (ha.comp (ContinuousMap.Homotopic.refl c))
    change IsUnit (homologicalDegree _ _ _)
    rw [heq]
    exact hdegree

end Submission.Obl.hs304_prepare_signature_test
