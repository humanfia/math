import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_fit_compactness.Growth
import Submission.Obl.iharm_fit_compactness.FittedLimit
import Submission.Obl.iharm_fit_compactness.ParameterBounds
import Submission.Obl.iharm_fit_compactness.Equicontinuity
import Submission.Obl.iharm_fit_compactness.ViscosityClosure
open Filter Set Topology
open Submission.Obl.iharm_fit_compactness Submission.Seed.IHarm

set_option linter.unusedVariables false

/-!
# `Submission.iharm_fit_compactness`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_fit_compactness`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_fit_compactness/`
belong to this obligation.
-/

theorem Submission.iharm_fit_compactness : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V) (g : ℕ → V → ℝ) (g₀ : V → ℝ) (ξ : ℕ → (V →L[ℝ] ℝ) → V) (ξ₀ : (V →L[ℝ] ℝ) → V), IsOpen U → (∀ k, ContinuousOn (g k) U) → TendstoLocallyUniformlyOn g g₀ Filter.atTop U → Continuous ξ₀ → TendstoLocallyUniformly ξ ξ₀ Filter.atTop → (∀ᶠ k in Filter.atTop, ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g k z → (∀ᶠ y in nhds z, g k y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ k (fderiv ℝ φ z)) (ξ k (fderiv ℝ φ z))) → ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g₀ z → (∀ᶠ y in nhds z, g₀ y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z))) → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) ∧ (∀ v : ℕ → E × ℝ → ℝ, (∀ n, A (v n) ∧ ((v n) (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |(v n) (h, 1 + ℓ)| ≤ C0)) → ∃ f : E × ℝ → ℝ, A f ∧ (f (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |f (h, 1 + ℓ)| ≤ C0) ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoLocallyUniformly (fun n => v (s n)) f Filter.atTop) := by
  intro hST E _ _ _ C0 A d hd hA
  have hfits : ∀ v, A v → Fits C0 v := fun v hv => ((hA v).mp hv).2.2
  obtain ⟨G, hG, hgrowth⟩ := class_growth C0 A hfits
  refine ⟨⟨G, hG, hgrowth⟩, ?_⟩
  intro v hv
  have hc : ∀ n, Continuous (v n) := fun n => ((hA (v n)).mp (hv n).1).1
  have hfit : ∀ n, Fits C0 (v n) := fun n => hfits (v n) (hv n).1
  have hC : 0 ≤ C0 := by
    obtain ⟨p, a, hp⟩ := hfit 0 0 0 1 (by norm_num)
    have hh := hp 0 0 (by norm_num) (by simp)
    simpa using hh
  have hbound : ∀ K : ℝ, 2 ≤ K → ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : ℕ) (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v n (x, t)| ≤ M := by
    intro K hK
    refine ⟨G * K * (1 + Real.log K) ^ 2, by positivity, ?_⟩
    intro n x t hx ht
    exact hgrowth (v n) (hv n).1 (hv n).2 K hK x t hx ht
  have hparams := parameters_bounded_of_local_bounds hC v hfit hbound
  have heq : Equicontinuous v := equicontinuous_of_bounded_fit_parameters hC v hparams
  have hpoint : ∀ z : E × ℝ, ∃ M : ℝ, ∀ n, |v n z| ≤ M := by
    intro z
    let K := max 2 (max ‖z.1‖ |z.2|)
    obtain ⟨M, hM, hb⟩ := hbound K (le_max_left _ _)
    refine ⟨M, fun n => hb n z.1 z.2 ?_ ?_⟩
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨f, hf, hflimit, hcenter, s, hs, hl⟩ :=
    exists_fitted_limit v hc heq hpoint hparams (fun n => (hv n).2)
  have hdcont : Continuous d := continuous_spaceTime_direction d hd
  have hu : IsDirSubsolution d univ f := by
    apply dirSubsolution_limit hdcont (fun n => hc (s n)) hl
    intro n z hz φ hφ ht hupper
    exact (((hA (v (s n))).mp (hv (s n)).1).2.1 z φ hφ ht).1 hupper
  have hlower : ∀ z : E × ℝ, ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z →
      φ z = f z → (∀ᶠ w in nhds z, φ w ≤ f w) →
        fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0 := by
    apply dirSupersolution_limit hdcont (fun n => hc (s n)) hl
    intro n z φ hφ ht hlower
    exact (((hA (v (s n))).mp (hv (s n)).1).2.1 z φ hφ ht).2 hlower
  refine ⟨f, (hA f).mpr ⟨hf, ?_, hflimit⟩, hcenter, s, hs, hl⟩
  intro z φ hφ ht
  exact ⟨hu z (mem_univ z) φ hφ ht, hlower z φ hφ ht⟩
