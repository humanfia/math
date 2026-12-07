import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.SurfaceLifting
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.ProperPolynomial

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A biholomorphic automorphism of the plane is affine. -/
theorem holomorphic_plane_homeomorph_affine (e : ℂ ≃ₜ ℂ)
    (he : Differentiable ℂ e) (hei : Differentiable ℂ e.symm) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ w : ℂ, e w = a * w + b := by
  obtain ⟨P, hP⟩ := entire_isProper_exists_polynomial he e.isProperMap
  obtain ⟨Q, hQ⟩ := entire_isProper_exists_polynomial hei e.symm.isProperMap
  have hcomp : P.comp Q = Polynomial.X := by
    apply Polynomial.funext
    intro w
    simp only [Polynomial.eval_comp, Polynomial.eval_X]
    rw [← hQ, ← hP, e.apply_symm_apply]
  have hdeg : P.natDegree = 1 := by
    have hd := congrArg Polynomial.natDegree hcomp
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hd
    exact Nat.eq_one_of_mul_eq_one_right hd
  obtain ⟨a, ha, b, hform⟩ := Polynomial.natDegree_eq_one.mp hdeg
  refine ⟨a, b, ha, fun w => ?_⟩
  rw [hP, ← hform]
  simp

/-- Deck transformations act transitively on each fiber of a simply
connected covering. This version keeps the continuous inverses explicit. -/
theorem exists_homeomorph_of_cover_fiber
    {D S : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]
    [LocallyPathConnectedSpace D] [TopologicalSpace S]
    {π : D → S} (hπ : IsCoveringMap π) {a b : D} (hab : π a = π b) :
    ∃ e : D ≃ₜ D, e a = b ∧ π ∘ e = π := by
  let f : C(D, S) := ⟨π, hπ.continuous⟩
  obtain ⟨u, ⟨hua, huπ⟩, _⟩ := hπ.existsUnique_continuousMap_lifts f a b hab.symm
  obtain ⟨v, ⟨hvb, hvπ⟩, _⟩ := hπ.existsUnique_continuousMap_lifts f b a hab
  have hvu : (v ∘ u) = id := by
    apply hπ.eq_of_comp_eq (v.continuous.comp u.continuous) continuous_id (a := a)
    · ext w
      exact (congrFun hvπ (u w)).trans (congrFun huπ w)
    · simp [hua, hvb]
  have huv : (u ∘ v) = id := by
    apply hπ.eq_of_comp_eq (u.continuous.comp v.continuous) continuous_id (a := b)
    · ext w
      exact (congrFun huπ (v w)).trans (congrFun hvπ w)
    · simp [hua, hvb]
  exact ⟨⟨⟨u, v, congrFun hvu, congrFun huv⟩, u.continuous, v.continuous⟩, hua, huπ⟩

/-- A deck transformation of an unramified holomorphic plane cover is a
translation. A nontranslation affine map would fix a point, and uniqueness
of covering lifts would then make it the identity. -/
theorem plane_cover_deck_translation
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : ℂ → S} (hcov : IsCoveringMap π)
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0)
    (e : ℂ ≃ₜ ℂ) (he : π ∘ e = π) :
    ∀ w : ℂ, e w = w + e 0 := by
  have hei : π ∘ e.symm = π := by
    ext w
    exact (congrFun he (e.symm w)).symm.trans (by simp)
  have hd := holomorphic_of_continuous_lift hπ hπn hπ e.continuous he
  have hdi := holomorphic_of_continuous_lift hπ hπn hπ e.symm.continuous hei
  obtain ⟨a, b, _, heq⟩ := holomorphic_plane_homeomorph_affine e
    (hd.contDiff.differentiable (by simp)) (hdi.contDiff.differentiable (by simp))
  by_cases ha : a = 1
  · intro w
    simp [heq, ha, add_comm]
  · have hden : 1 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    let z : ℂ := b / (1 - a)
    have hz : e z = z := by rw [heq]; dsimp [z]; field_simp [hden]; ring
    have hid : (e : ℂ → ℂ) = id := hcov.eq_of_comp_eq e.continuous continuous_id
      (by simpa using he) z hz
    intro w
    simp [hid]

/-- Equal fibers of an unramified holomorphic plane cover differ by a
translation which preserves the entire covering map. -/
theorem plane_cover_eq_iff_translation
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
    {π : ℂ → S} (hcov : IsCoveringMap π)
    (hπ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω π)
    (hπn : ∀ w : ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) π w ≠ 0) {a b : ℂ} :
    π a = π b ↔ ∀ w : ℂ, π (w + (b - a)) = π w := by
  constructor
  · intro hab
    obtain ⟨e, hea, heπ⟩ := exists_homeomorph_of_cover_fiber hcov hab
    have heq := plane_cover_deck_translation hcov hπ hπn e heπ
    have he0 : e 0 = b - a := by have := heq a; rw [hea] at this; linear_combination this.symm
    intro w
    rw [← he0, ← heq]
    exact congrFun heπ w
  · intro h
    simpa using (h a).symm

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
