import Mathlib
import ChallengeDeps
import Submission.Lib.IHarmRegularityTail
import Submission.Obl.iharm_c1alpha_of_liouville.BadScale
import Submission.Obl.iharm_c1alpha_of_liouville.LiftFamily
import Submission.Obl.iharm_lift_cone_blowup
import Submission.Obl.iharm_three_point
import Submission.Obl.iharm_flatness_modulus
import Submission.Obl.iharm_cylinder_comparison
import Submission.Obl.iharm_nonaffine_limit
set_option linter.unusedVariables false

/-!
# `Submission.iharm_c1alpha_of_liouville`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_c1alpha_of_liouville`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_c1alpha_of_liouville/`
belong to this obligation.

## The glue of the split (paper §§2–3; `.lot/split/PROOF.md` of this split)

1. `iharm_lift_cone_blowup` (Lemmas 2.1, 2.2, Prop 2.3), `iharm_three_point` (Prop 2.5, from (SR))
   and `iharm_flatness_modulus` (Lemma 3.2) give qualitative flatness for the family
   `InFamily (verticalUnit d) 64`.
2. Prop 3.3 (power decay) by contradiction: `select_bad_scales` (Lemma 3.4, `BadScale.lean`, by
   x0004) and `iharm_nonaffine_limit` (Prop 3.6, with `iharm_cylinder_comparison`, Lemma 3.5)
   produce a nonaffine solution satisfying the hypotheses of (LV), which makes it affine.
3. The lift of a normalized `u` lies in the family (`iharm_lift_cone_blowup`).
4. `Submission.Lib.IHarmRegularityTail.holder_bridge` (end of §3, by x0004) concludes.

(ST) is not used here: the children that need it import the accepted o002.
-/

theorem Submission.iharm_c1alpha_of_liouville : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) → (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z → (∀ᶠ y in nhds z, g j y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → 0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) → (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set V) (g : ℕ → V → ℝ) (g₀ : V → ℝ) (ξ : ℕ → (V →L[ℝ] ℝ) → V) (ξ₀ : (V →L[ℝ] ℝ) → V), IsOpen U → (∀ k, ContinuousOn (g k) U) → TendstoLocallyUniformlyOn g g₀ Filter.atTop U → Continuous ξ₀ → TendstoLocallyUniformly ξ ξ₀ Filter.atTop → (∀ᶠ k in Filter.atTop, ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g k z → (∀ᶠ y in nhds z, g k y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ k (fderiv ℝ φ z)) (ξ k (fderiv ℝ φ z))) → ∀ z ∈ U, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g₀ z → (∀ᶠ y in nhds z, g₀ y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z))) → (∀ (m : ℕ) (C0 : ℝ) (v : EuclideanSpace ℝ (Fin m) × ℝ → ℝ), 1 ≤ m → Continuous v → (∀ (z : EuclideanSpace ℝ (Fin m) × ℝ) (φ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)), (1 : ℝ)) ≤ 0)) → (∀ (x : EuclideanSpace ℝ (Fin m)) (t R : ℝ), 0 < R → ∃ (p : EuclideanSpace ℝ (Fin m)) (a : ℝ), ∀ (h : EuclideanSpace ℝ (Fin m)) (ℓ : ℝ), |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * R) → ∃ (p : EuclideanSpace ℝ (Fin m)) (q c : ℝ), ∀ (x : EuclideanSpace ℝ (Fin m)) (t : ℝ), v (x, t) = inner ℝ p x + q * t + c) → ∀ (d : ℕ), 3 ≤ d → ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 3 ∧ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, IsInfinityHarmonic (Metric.ball 0 1) u → BddAbove (u '' Metric.ball 0 1) → BddBelow (u '' Metric.ball 0 1) → (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), DifferentiableAt ℝ u x) ∧ (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient u x‖ ≤ C * (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1))) ∧ (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ‖gradient u x - gradient u y‖ ≤ C * (sSup (u '' Metric.ball 0 1) - sInf (u '' Metric.ball 0 1)) * ‖x - y‖ ^ α) := by
  intro SR ST LV d hd
  obtain ⟨hlift, hlip, hblow⟩ := Submission.iharm_lift_cone_blowup
  have hthree := Submission.iharm_three_point SR
  have hflat := Submission.iharm_flatness_modulus hblow hthree
  have hcyl := Submission.iharm_cylinder_comparison
  -- Prop 3.3 (power decay) for the family with `e = e_b` and Lipschitz constant `64`,
  -- by contradiction: Lemma 3.4 (`select_bad_scales`), Prop 3.6 and Theorem 3.1
  have hPD : ∃ B γ s₀ : ℝ, 0 < B ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < s₀ ∧
      ∀ U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ,
        Submission.Obl.iharm_c1alpha_of_liouville.InFamily
          (Submission.Obl.iharm_c1alpha_of_liouville.verticalUnit d) 64 U →
        ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (3 / 4), ∀ r : ℝ, 0 < r →
          r ≤ s₀ * (3 / 4 - ‖z‖) → ∀ l : ℝ, B * (r / (3 / 4 - ‖z‖)) ^ γ < l → l < 1 →
            Submission.Obl.iharm_c1alpha_of_liouville.CylFit U z r l := by
    by_contra hneg
    let ι := {U : EuclideanSpace ℝ (Fin (d + 1)) → ℝ //
      Submission.Obl.iharm_c1alpha_of_liouville.InFamily
        (Submission.Obl.iharm_c1alpha_of_liouville.verticalUnit d) 64 U}
    have hflat' : ∀ δ : ℝ, 0 < δ → ∃ s₀ : ℝ, 0 < s₀ ∧
        ∀ (i : ι) (z : EuclideanSpace ℝ (Fin (d + 1))), ‖z‖ < 3 / 4 → ∀ r : ℝ, 0 < r →
          r ≤ s₀ * (3 / 4 - ‖z‖) → ∀ l : ℝ, δ < l → l < 1 →
            Submission.Obl.iharm_c1alpha_of_liouville.CylFit i.1 z r l := by
      intro δ hδ
      obtain ⟨s₀, hs₀, H⟩ := hflat (d + 1)
        (Submission.Obl.iharm_c1alpha_of_liouville.verticalUnit d) 64 δ
        (Submission.Obl.iharm_c1alpha_of_liouville.norm_verticalUnit d) hδ
      exact ⟨s₀, hs₀, fun i z hz r hr hrs l hl hl1 =>
        H i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2 z (by simpa using hz) r hr hrs l hl hl1⟩
    have hfail : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ B : ℝ, 0 < B → ∀ s₀ : ℝ, 0 < s₀ →
        ∃ (i : ι) (z : EuclideanSpace ℝ (Fin (d + 1))) (r l : ℝ), ‖z‖ < 3 / 4 ∧ 0 < r ∧
          r ≤ s₀ * (3 / 4 - ‖z‖) ∧ B * (r / (3 / 4 - ‖z‖)) ^ γ < l ∧ l < 1 ∧
            ¬Submission.Obl.iharm_c1alpha_of_liouville.CylFit i.1 z r l := by
      intro γ hγ hγ1 B hB s₀ hs₀
      by_contra hcon
      apply hneg
      refine ⟨B, γ, s₀, hB, hγ, hγ1, hs₀, fun U hU z hz r hr hrs l hl hl1 => ?_⟩
      by_contra hfit
      exact hcon ⟨⟨U, hU⟩, z, r, l, by simpa using hz, hr, hrs, hl, hl1, hfit⟩
    obtain ⟨i, z, r, l, s, h1, hs, hl, hM⟩ :=
      Submission.Obl.iharm_c1alpha_of_liouville.select_bad_scales
        (good := fun (i : ι) z r l => Submission.Obl.iharm_c1alpha_of_liouville.CylFit i.1 z r l)
        (R := 3 / 4) hflat' hfail
    have h1' : ∀ n, ‖z n‖ < 3 / 4 ∧ 0 < r n ∧ 0 < l n ∧
        ¬Submission.Obl.iharm_c1alpha_of_liouville.CylFit (i n).1 (z n) (r n) (l n) :=
      fun n => ⟨(h1 n).2.2.1, (h1 n).2.2.2.1, (h1 n).2.2.2.2.2.1, (h1 n).2.2.2.2.2.2.2⟩
    have hrD : Filter.Tendsto (fun n => r n / (3 / 4 - ‖z n‖)) Filter.atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      · intro n
        have hD : 0 < 3 / 4 - ‖z n‖ := sub_pos.mpr (h1 n).2.2.1
        exact div_nonneg (h1 n).2.2.2.1.le hD.le
      · intro n
        have hD : 0 < 3 / 4 - ‖z n‖ := sub_pos.mpr (h1 n).2.2.1
        exact (div_le_iff₀ hD).2 (h1 n).2.2.2.2.1
    have hM' : ∀ M : ℝ, 2 ≤ M → ∀ᶠ n in Filter.atTop, ∀ (w : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ),
        ‖w - z n‖ ≤ M * r n → 0 < ρ → ρ ≤ M * r n →
          Submission.Obl.iharm_c1alpha_of_liouville.CylFit (i n).1 w ρ (32 * l n) := by
      intro M hM2
      filter_upwards [hM M hM2] with n hn
      intro w ρ hw hρ hρM
      exact ((hn w hw).2 ρ hρ hρM).2
    obtain ⟨C0, v, hv1, hv2, hv3, hv4⟩ := Submission.iharm_nonaffine_limit hcyl d
      (Submission.Obl.iharm_c1alpha_of_liouville.verticalUnit d) 64 (fun n => (i n).1) z r l
      (by omega) (Submission.Obl.iharm_c1alpha_of_liouville.norm_verticalUnit d)
      (fun n => (i n).2.1) (fun n => (i n).2.2.1) (fun n => (i n).2.2.2.1)
      (fun n => (i n).2.2.2.2) h1' hrD hl hM'
    exact hv4 (LV d C0 v (by omega) hv1 hv2 hv3)
  -- the lift of a normalized function belongs to that family (Lemmas 2.1 and 2.2)
  have hmem : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ, IsInfinityHarmonic (Metric.ball 0 1) u →
      u 0 = 0 → (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, u x - u y ≤ 1) →
      Submission.Obl.iharm_c1alpha_of_liouville.InFamily
        (Submission.Obl.iharm_c1alpha_of_liouville.verticalUnit d) 64
        (Submission.Obl.iharm_c1alpha_of_liouville.coordLift u) := by
    intro u hu hu0 hosc
    have hU : IsInfinityHarmonic (Metric.ball 0 1)
        (Submission.Obl.iharm_c1alpha_of_liouville.coordLift u) := hlift d u hu
    refine ⟨hU, Submission.Obl.iharm_c1alpha_of_liouville.coordLift_zero hu0,
      Submission.Obl.iharm_c1alpha_of_liouville.coordLift_add_verticalUnit u, ?_⟩
    intro Z hZ W hW
    have h := hlip (d + 1) (Submission.Obl.iharm_c1alpha_of_liouville.coordLift u) 2 hU
      (fun Z hZ => Submission.Obl.iharm_c1alpha_of_liouville.abs_coordLift_le_two hu0 hosc hZ)
      Z hZ W hW
    linarith
  -- the Hölder gradient estimate and the normalization (end of §3)
  obtain ⟨B, γ, s₀, hB, hγ, hγ1, hs₀, H⟩ := hPD
  exact Submission.Lib.IHarmRegularityTail.holder_bridge d ⟨B, γ, s₀, hB, hγ, hγ1, hs₀,
    fun u hu hu0 hosc z hz r hr hrs l hl hl1 =>
      H _ (hmem u hu hu0 hosc) z hz r hr hrs l hl hl1⟩
