import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_liouville.Assembly
import Submission.Obl.iharm_fit_compactness
import Submission.Obl.iharm_extremal_contact
import Submission.Obl.iharm_contact_propagation
import Submission.Obl.iharm_final_fitted_limit
import Submission.Obl.iharm_constant_slope_comparison
set_option linter.unusedVariables false

/-!
# `Submission.iharm_liouville`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_liouville`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_liouville/`
belong to this obligation.
-/

open Submission.Obl.iharm_liouville

theorem Submission.iharm_liouville : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) → (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z → (∀ᶠ y in nhds z, g j y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → 0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) → (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V) (g : ℕ → V → ℝ) (g₀ : V → ℝ) (ξ : ℕ → (V →L[ℝ] ℝ) → V) (ξ₀ : (V →L[ℝ] ℝ) → V), IsOpen U → (∀ k, ContinuousOn (g k) U) → TendstoLocallyUniformlyOn g g₀ Filter.atTop U → Continuous ξ₀ → TendstoLocallyUniformly ξ ξ₀ Filter.atTop → (∀ᶠ k in Filter.atTop, ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g k z → (∀ᶠ y in nhds z, g k y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ k (fderiv ℝ φ z)) (ξ k (fderiv ℝ φ z))) → ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g₀ z → (∀ᶠ y in nhds z, g₀ y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z))) → ∀ (m : ℕ) (C0 : ℝ) (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ), 1 ≤ m → Continuous v → (∀ (z : EuclideanSpace ℝ (Fin m) × ℝ) (φ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ≤ 0)) → (∀ (x : EuclideanSpace ℝ (Fin m)) (t R : ℝ), 0 < R → ∃ (p : EuclideanSpace ℝ (Fin m)) (a : ℝ), ∀ (h : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ), |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * R) → ∃ (p : EuclideanSpace ℝ (Fin m)) (q c : ℝ), ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), v (x, t) = inner ℝ p x + q * t + c := by
  intro hSR hST m C0 v _hm hcont hpde hfit
  let E := EuclideanSpace ℝ (Fin m)
  let A : (E × ℝ → ℝ) → Prop := Admissible C0
  have hv : A v := ⟨hcont, hpde, hfit⟩
  have hbounds : Growth A C0 ∧ Compact A C0 :=
    Submission.iharm_fit_compactness hST E C0 A direction
      (fun _ => rfl) (fun _ => Iff.rfl)
  by_contra hnonaffine
  obtain ⟨κ, w, W, hcontact⟩ :=
    Submission.iharm_extremal_contact hSR E C0 A direction
      forward backward barycentric
      (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hbounds.1 hbounds.2 ⟨v, hv, hnonaffine⟩
  have hmarks : Marks C0 forward backward barycentric κ w :=
    Submission.iharm_contact_propagation E C0 A direction
      forward backward barycentric
      (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hbounds.1 κ w W hcontact
  obtain ⟨f, hf, hnonaffine_f, b, B, hslopes⟩ :=
    Submission.iharm_final_fitted_limit E C0 A direction
      forward backward barycentric
      (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hbounds.1 hbounds.2 κ w hcontact.1 hcontact.2.1 hmarks
  obtain ⟨hcomparison, hforward, hbackward⟩ :=
    Submission.iharm_constant_slope_comparison E C0 A direction forward backward
      (fun _ => rfl) (fun _ => Iff.rfl)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) hbounds.1 f b B hf hslopes
  exact hnonaffine_f
    (affine_of_directed_comparison_at f b B hcomparison hforward hbackward)
