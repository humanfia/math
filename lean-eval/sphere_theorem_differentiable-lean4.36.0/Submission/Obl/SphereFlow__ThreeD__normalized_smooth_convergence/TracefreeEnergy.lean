import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.CovariantReaction

/-!
# The tracefree Ricci energy pair

The tensor flow equation, the metric flow equation, and geometric component
bounds imply the two norm inequalities used in the Bernstein estimate.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Squared norm of the first covariant derivative of a two-tensor. -/
noncomputable def tensorGradientSquare (d : Fin 3 → Derivation ℝ R R)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (P A : Fin 3 → Fin 3 → R) : R :=
  bundlePair (prolongedMetric P (prolongedMetric P P))
    (fun p : Fin 3 × (Fin 3 × Fin 3) =>
      bundleD d (covTwoConnection Γ) p.1 (Function.uncurry A) p.2)
    (fun p : Fin 3 × (Fin 3 × Fin 3) =>
      bundleD d (covTwoConnection Γ) p.1 (Function.uncurry A) p.2)

theorem tracefree_energy_pair_at
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc A : Fin 3 → Fin 3 → R) (S : R)
    (hg : ∀ i j, g i j = g j i) (hPs : ∀ i j, P i j = P j i)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : Fin 3 → Fin 3 → Fin 3 → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hP : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (hAflow : (fun p : Fin 3 × Fin 3 => dt (A p.1 p.2)) =
      bundleLap d (covTwoConnection Γ) Γ P (Function.uncurry A) +
        Function.uncurry (tracefreeReactionTensor g P S A))
    (φ : R →ₐ[ℝ] ℝ)
    (hg0 : ∀ i j, φ (g i j) = if i = j then 1 else 0)
    (hP0 : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hRc : ∀ i j, |φ (Rc i j)| ≤ C) (hS : |φ S| ≤ C)
    (hA : ∀ i j, |φ (A i j)| ≤ C)
    (hDS : ∀ m, |φ (d m S)| ≤ 18 * Real.sqrt (φ (tensorGradientSquare d Γ P A)))
    (hDRc : ∀ m i j, |φ (covDerivativeTwo d Γ Rc m i j)| ≤
      7 * Real.sqrt (φ (tensorGradientSquare d Γ P A)))
    (hRm : ∀ k i j l, |φ (baseCurvature d Γ k i j l)| ≤ 6*C)
    (hDRm : ∀ m i j a b, |φ (bundleEnd2D d (fun i a b => Γ a i b) Γ m
      (fun i j a b => baseCurvature d Γ a i j b) i j a b)| ≤
        42 * Real.sqrt (φ (tensorGradientSquare d Γ P A))) :
    φ (dt (tensorSquareNorm P A)) ≤ φ (scalarLap d Γ P (tensorSquareNorm P A)) -
        2 * φ (tensorGradientSquare d Γ P A) + 900*C*φ (tensorSquareNorm P A) ∧
    φ (dt (tensorGradientSquare d Γ P A)) ≤
      φ (scalarLap d Γ P (tensorGradientSquare d Γ P A)) +
        200000*C*φ (tensorGradientSquare d Γ P A) := by
  let G2 := prolongedMetric P P
  let G3 := prolongedMetric P G2
  let A2 := Function.uncurry A
  let D2 := covTwoConnection Γ
  let D3 := prolongedConnection D2 Γ
  let B := fun i => bundleD d D2 i A2
  let B3 := Function.uncurry B
  let F := Function.uncurry (tracefreeReactionTensor g P S A)
  have hG2 : ∀ p q, φ (G2 p q) = if p = q then 1 else 0 :=
    prolongedMetric_eval_identity φ P P hP0 hP0
  have hG3 : ∀ p q, φ (G3 p q) = if p = q then 1 else 0 :=
    prolongedMetric_eval_identity φ P G2 hP0 hG2
  have hG2s : ∀ p q, G2 p q = G2 q p := prolongedMetric_symm P hPs P hPs
  have hG3s : ∀ p q, G3 p q = G3 q p := prolongedMetric_symm P hPs G2 hG2s
  have hG2d : ∀ m p q, d m (G2 p q) = ∑ r, (D2 m r p * G2 r q + G2 p r * D2 m r q) :=
    covTwoMetric_compatible d Γ P hP
  have hG3d : ∀ m p q, d m (G3 p q) = ∑ r, (D3 m r p * G3 r q + G3 p r * D3 m r q) :=
    prolongedMetric_compatible d D2 Γ P hP G2 hG2d
  have hU : φ (tensorSquareNorm P A) = arraySqNorm (φ ∘ A2) :=
    bundleNorm_eval_identity φ G2 hG2 A2
  have hV : φ (tensorGradientSquare d Γ P A) = arraySqNorm (φ ∘ B3) :=
    bundleNorm_eval_identity φ G3 hG3 B3
  have hV0 : 0 ≤ φ (tensorGradientSquare d Γ P A) := by
    rw [hV]
    exact arraySqNorm_nonneg _
  have hgrad : (∑ i, arraySqNorm (fun a => φ (bundleD d D2 i A2 a))) =
      φ (tensorGradientSquare d Γ P A) := by
    rw [hV]
    simp only [arraySqNorm, Fintype.sum_prod_type, B3, B, Function.comp_def, Function.uncurry]
  have hBA (m i j : Fin 3) : |φ (covDerivativeTwo d Γ A m i j)| ≤
      Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    rw [hV, covDerivativeTwo_eq]
    exact abs_array_component_le_sqrt (φ ∘ B3) (m,(i,j))
  have hdP (i j : Fin 3) : |φ (dt (P i j))| ≤ 2*C := by
    rw [inverse_metric_variation_at dt g P Rc hgP hPg hflow φ hP0, abs_mul]
    norm_num
    exact hRc i j
  have hdG2 (p q : Fin 3 × Fin 3) : |φ (dt (G2 p q))| ≤ 4*C := by
    have hh := abs_prolongedMetric_variation_le dt φ P P hP0 hP0
      (by positivity : 0 ≤ 2*C) (by positivity : 0 ≤ 2*C) hdP hdP p q
    convert hh using 1 <;> ring
  have hdG3 (p q : Fin 3 × (Fin 3 × Fin 3)) : |φ (dt (G3 p q))| ≤ 6*C := by
    have hh := abs_prolongedMetric_variation_le dt φ P G2 hP0 hG2
      (by positivity : 0 ≤ 2*C) (by positivity : 0 ≤ 4*C) hdP hdG2 p q
    convert hh using 1 <;> ring
  have hFe (a : Fin 3 × Fin 3) : φ (dt (A2 a) - bundleLap d D2 Γ P A2 a) = φ (F a) := by
    have hh := congrFun hAflow a
    change dt (A2 a) = bundleLap d D2 Γ P A2 a + F a at hh
    rw [hh, add_sub_cancel_left]
  have hFb (a : Fin 3 × Fin 3) : |φ (dt (A2 a) - bundleLap d D2 Γ P A2 a)| ≤
      (32*C) * Real.sqrt (φ (tensorSquareNorm P A)) := by
    rw [hFe]
    change |φ (tracefreeReactionTensor g P S A a.1 a.2)| ≤ _
    rw [tracefreeReactionTensor_eval φ g P S A hg0 hP0]
    apply abs_tracefreeReactionPolynomial_le _ _ hC (Real.sqrt_nonneg _) hS hA
    intro i j
    rw [hU]
    exact abs_array_component_le_sqrt (φ ∘ A2) (i,j)
  have hu := bundleNorm_evolution_le_at d dt D2 Γ P hPs G2 hG2s hG2d A2 φ hP0 hG2
    (by positivity : 0 ≤ 32*C) (by positivity : 0 ≤ 4*C) hFb hdG2
  norm_num [Fintype.card_prod] at hu
  rw [hgrad] at hu
  have hΓt (q i j : Fin 3) : |φ (dt (Γ q i j))| ≤
      21 * Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    rw [connection_variation_at d dt hdt g P Rc hg hPg Γ hΓ hmet hflow φ hP0,
      abs_neg]
    calc
      _ ≤ |φ (covDerivativeTwo d Γ Rc i j q)| + |φ (covDerivativeTwo d Γ Rc j i q)| +
          |φ (covDerivativeTwo d Γ Rc q i j)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        have h1 := hDRc i j q
        have h2 := hDRc j i q
        have h3 := hDRc q i j
        linarith
  have hdD2 (i : Fin 3) (a b : Fin 3 × Fin 3) : |φ (dt (D2 i a b))| ≤
      42 * Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    have hh := abs_covTwo_time_variation_le dt φ Γ (by positivity) hΓt i a b
    convert hh using 1 <;> ring
  have hK (i j : Fin 3) (a b : Fin 3 × Fin 3) :
      |φ (bundleCurvature d D2 i j a b)| ≤ 12*C := by
    have hh := abs_covTwo_curvature_le d hd φ Γ (by positivity : 0 ≤ 6*C) hRm i j a b
    convert hh using 1 <;> ring
  have hDK (m i j : Fin 3) (a b : Fin 3 × Fin 3) :
      |φ (bundleEnd2D d D2 Γ m (bundleCurvature d D2) i j a b)| ≤
        84 * Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    have hh := abs_covTwo_curvature_covDerivative_le d hd φ Γ (by positivity) hDRm m i j a b
    convert hh using 1 <;> ring
  have hDF (m : Fin 3) (a : Fin 3 × Fin 3) : |φ (bundleD d D2 m F a)| ≤
      67*C*Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    rw [show bundleD d D2 m F a =
      covDerivativeTwo d Γ (tracefreeReactionTensor g P S A) m a.1 a.2 from
        (covDerivativeTwo_eq d Γ _ m a.1 a.2).symm]
    rw [tracefreeReactionTensor_derivative_at d Γ g P hPs hP hmet S A φ hg0 hP0]
    exact abs_tracefreeReactionDifferential_le _ _ _ _ hC (Real.sqrt_nonneg _)
      hS (hDS m) hA (hBA m) a.1 a.2
  have hJ (p : Fin 3 × (Fin 3 × Fin 3)) :
      |φ (dt (B3 p) - bundleLap d D3 Γ P B3 p)| ≤
        (3500*C)*Real.sqrt (φ (tensorGradientSquare d Γ P A)) := by
    rcases p with ⟨m,a⟩
    change |φ (dt (B m a) - bundleLap d D3 Γ P B3 (m,a))| ≤ _
    rw [show bundleLap d D3 Γ P B3 (m,a) = bundleLap1 d D2 Γ P B m a from
      bundleLap_prolonged d D2 Γ P B m a]
    rw [bundle_gradient_evolution_at d dt hd hdt D2 Γ hΓ P hPs hP A2 F hAflow φ hP0]
    have hh := abs_gradientReaction_le (φ ∘ A2) (fun i a => φ (B i a))
      (fun i a => φ (bundleD d D2 i F a)) (fun i a b => φ (dt (D2 i a b)))
      (fun i j a b => φ (bundleCurvature d D2 i j a b))
      (fun k i j l => φ (baseCurvature d Γ k i j l))
      (fun i j k a b => φ (bundleEnd2D d D2 Γ i (bundleCurvature d D2) j k a b))
      hC (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 67) (by norm_num : (0:ℝ) ≤ 42)
      (by norm_num : (0:ℝ) ≤ 12) (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 84)
      (fun a => hA a.1 a.2) (fun i a => by simpa only [covDerivativeTwo_eq] using hBA i a.1 a.2)
      hDF hdD2 hK hRm hDK m a
    norm_num [Fintype.card_prod] at hh
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg (φ (tensorGradientSquare d Γ P A)))]
  have hv := bundleNorm_evolution_le_at d dt D3 Γ P hPs G3 hG3s hG3d B3 φ hP0 hG3
    (by positivity : 0 ≤ 3500*C) (by positivity : 0 ≤ 6*C) hJ hdG3
  norm_num [Fintype.card_prod] at hv
  have hH : 0 ≤ ∑ i, arraySqNorm (fun a => φ (bundleD d D3 i B3 a)) :=
    sum_nonneg fun _ _ => arraySqNorm_nonneg _
  constructor
  · change φ (dt (bundlePair G2 A2 A2)) ≤ _
    change _ ≤ φ (scalarLap d Γ P (bundlePair G2 A2 A2)) -
      2 * φ (tensorGradientSquare d Γ P A) + 900*C*φ (bundlePair G2 A2 A2)
    nlinarith
  · change φ (dt (bundlePair G3 B3 B3)) ≤ _
    change _ ≤ φ (scalarLap d Γ P (bundlePair G3 B3 B3)) + 200000*C*φ (bundlePair G3 B3 B3)
    have hv0 : 0 ≤ φ (bundlePair G3 B3 B3) := hV0
    nlinarith [mul_nonneg hC hv0]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
