import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ReactionEstimates
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Prolongation

/-!
# Pointwise energy inequalities

Evaluation of the differential-algebra identities in an orthonormal basis
reduces them to finite-array estimates. The fibre is arbitrary, so the same
calculus applies after adding further covariant indices.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

section Evaluation

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem bundlePair_eval (φ : R →ₐ[ℝ] ℝ) (G : κ → κ → R) (u v : κ → R) :
    φ (bundlePair G u v) = bundlePair (fun a b => φ (G a b)) (φ ∘ u) (φ ∘ v) := by
  simp [bundlePair, Function.comp_def]

open Classical in
theorem bundlePair_identity [DecidableEq κ] (u v : κ → ℝ) :
    bundlePair (fun a b : κ => if a = b then 1 else 0) u v = ∑ a, u a * v a := by
  simp [bundlePair, ite_mul]

open Classical in
theorem prolongedMetric_eval_identity [DecidableEq ι] [DecidableEq κ] (φ : R →ₐ[ℝ] ℝ)
    (P : ι → ι → R) (G : κ → κ → R)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) (p q : ι × κ) :
    φ (prolongedMetric P G p q) = if p = q then 1 else 0 := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [prolongedMetric, hP, hG, hij, hab]

open Classical in
/-- Evaluation of Bochner's formula, with both metrics orthonormal at the
evaluation point. No choice of normal coordinates is required. -/
theorem bundleNorm_evolution_at [DecidableEq ι] [DecidableEq κ] (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (G : κ → κ → R) (hGs : ∀ a b, G a b = G b a)
    (hGd : ∀ m a b, d m (G a b) = ∑ c, (A m c a * G c b + G a c * A m c b))
    (u : κ → R) (φ : R →ₐ[ℝ] ℝ)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) :
    φ (dt (bundlePair G u u) - scalarLap d Γ P (bundlePair G u u)) =
      2 * (∑ a, φ (dt (u a) - bundleLap d A Γ P u a) * φ (u a)) +
        bundlePair (fun a b => φ (dt (G a b))) (φ ∘ u) (φ ∘ u) -
      2 * ∑ i, arraySqNorm (fun a => φ (bundleD d A i u a)) := by
  have h := congrArg φ (bundleNorm_evolution d dt A Γ P hPs G hGs hGd u)
  simp only [map_add, map_sub, map_mul, map_ofNat, map_sum, bundlePair_eval,
    hP, hG, bundlePair_identity, Function.comp_def, Pi.sub_apply] at h
  simpa [ite_mul, arraySqNorm, sq, Function.comp_def] using h

/-- The upper energy inequality follows from component bounds on the tensor
reaction and the variation of its fibre metric. -/
theorem energy_inequality_of_component_bounds
    (u J : κ → ℝ) (K : κ → κ → ℝ) {e H C D : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : e = 2 * (∑ a, J a * u a) + bundlePair K u u - 2 * H)
    (hJ : ∀ a, |J a| ≤ C * Real.sqrt (arraySqNorm u))
    (hK : ∀ a b, |K a b| ≤ D) :
    e ≤ ((2 * Fintype.card κ : ℝ) * C + (Fintype.card κ : ℝ)^2 * D) *
      arraySqNorm u - 2 * H := by
  have h1 := (le_abs_self (∑ a, J a * u a)).trans (abs_reaction_pairing_le J u hC hJ)
  have h2 := (le_abs_self (bundlePair K u u)).trans
    (abs_bundlePair_le_component_bound K u hD hK)
  rw [he]
  nlinarith

open Classical in
theorem bundleNorm_eval_identity [DecidableEq κ] (φ : R →ₐ[ℝ] ℝ) (G : κ → κ → R)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0) (u : κ → R) :
    φ (bundlePair G u u) = arraySqNorm (φ ∘ u) := by
  rw [bundlePair_eval]
  simp only [hG, bundlePair_identity, arraySqNorm, sq]

open Classical in
/-- A norm inequality for an actual differential-algebra tensor. -/
theorem bundleNorm_evolution_le_at [DecidableEq ι] [DecidableEq κ] (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (G : κ → κ → R) (hGs : ∀ a b, G a b = G b a)
    (hGd : ∀ m a b, d m (G a b) = ∑ c, (A m c a * G c b + G a c * A m c b))
    (u : κ → R) (φ : R →ₐ[ℝ] ℝ)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hJ : ∀ a, |φ (dt (u a) - bundleLap d A Γ P u a)| ≤
      C * Real.sqrt (φ (bundlePair G u u)))
    (hK : ∀ a b, |φ (dt (G a b))| ≤ D) :
    φ (dt (bundlePair G u u)) ≤ φ (scalarLap d Γ P (bundlePair G u u)) -
      2 * ∑ i, arraySqNorm (fun a => φ (bundleD d A i u a)) +
      ((2 * Fintype.card κ : ℝ) * C + (Fintype.card κ : ℝ)^2 * D) *
        φ (bundlePair G u u) := by
  have he := bundleNorm_evolution_at d dt A Γ P hPs G hGs hGd u φ hP hG
  rw [map_sub] at he
  have hn := bundleNorm_eval_identity φ G hG u
  rw [hn] at hJ ⊢
  have hh := energy_inequality_of_component_bounds (φ ∘ u)
    (fun a => φ (dt (u a) - bundleLap d A Γ P u a))
    (fun a b => φ (dt (G a b))) hC hD he hJ hK
  linarith

open Classical in
/-- Variation of a product metric adds the two coefficient bounds at an
orthonormal point. -/
theorem abs_prolongedMetric_variation_le [DecidableEq ι] [DecidableEq κ] (dt : Derivation ℝ R R)
    (φ : R →ₐ[ℝ] ℝ) (P : ι → ι → R) (G : κ → κ → R)
    (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (hG : ∀ a b, φ (G a b) = if a = b then 1 else 0)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdP : ∀ i j, |φ (dt (P i j))| ≤ C)
    (hdG : ∀ a b, |φ (dt (G a b))| ≤ D) (p q : ι × κ) :
    |φ (dt (prolongedMetric P G p q))| ≤ C + D := by
  have hp : |φ (P p.1 q.1)| ≤ 1 := by rw [hP]; split_ifs <;> norm_num
  have hg : |φ (G p.2 q.2)| ≤ 1 := by rw [hG]; split_ifs <;> norm_num
  simp only [prolongedMetric, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul hp (hdG p.2 q.2) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have h2 := mul_le_mul hg (hdP p.1 q.1) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  nlinarith

end Evaluation

section GradientReaction

variable {κ : Type*} [Fintype κ]

/-- The tensor-gradient reaction in an orthonormal basis. Its four terms are
the differentiated reaction, connection variation, curvature action and
covariant derivative of curvature. -/
def gradientReaction (u : κ → ℝ) (B F : Fin 3 → κ → ℝ)
    (V : Fin 3 → κ → κ → ℝ) (K : Fin 3 → Fin 3 → κ → κ → ℝ)
    (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (DK : Fin 3 → Fin 3 → Fin 3 → κ → κ → ℝ) (m : Fin 3) (a : κ) : ℝ :=
  F m a + (∑ b, V m a b * u b) -
    ∑ i, (2 * (∑ b, K i m a b * B i b) -
      (∑ k, Rm k i m i * B k a) + ∑ b, DK i i m a b * u b)

/-- A component estimate for every term in the gradient commutator. -/
theorem abs_gradientReaction_le (u : κ → ℝ) (B F : Fin 3 → κ → ℝ)
    (V : Fin 3 → κ → κ → ℝ) (K : Fin 3 → Fin 3 → κ → κ → ℝ)
    (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (DK : Fin 3 → Fin 3 → Fin 3 → κ → κ → ℝ)
    {C H f v k r q : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hf : 0 ≤ f) (hv : 0 ≤ v) (hk : 0 ≤ k) (hr : 0 ≤ r) (hq : 0 ≤ q)
    (hu : ∀ a, |u a| ≤ C) (hB : ∀ i a, |B i a| ≤ H)
    (hF : ∀ i a, |F i a| ≤ f * C * H)
    (hV : ∀ i a b, |V i a b| ≤ v * H)
    (hK : ∀ i j a b, |K i j a b| ≤ k * C)
    (hRm : ∀ i j l m, |Rm i j l m| ≤ r * C)
    (hDK : ∀ i j l a b, |DK i j l a b| ≤ q * H) (m : Fin 3) (a : κ) :
    |gradientReaction u B F V K Rm DK m a| ≤
      (f + Fintype.card κ * v + 3 * (2 * Fintype.card κ * k + 3*r + Fintype.card κ*q)) * C * H := by
  have hvar : |∑ b, V m a b * u b| ≤ Fintype.card κ * v * C * H := by
    have hh := abs_sum_le_card_bound (fun b => V m a b * u b) (v*C*H) (by
      intro b
      rw [abs_mul]
      exact (mul_le_mul (hV m a b) (hu b) (abs_nonneg _) (mul_nonneg hv hH)).trans_eq (by ring))
    convert hh using 1 <;> ring
  have hcurv (i : Fin 3) : |∑ b, K i m a b * B i b| ≤ Fintype.card κ * k * C * H := by
    have hh := abs_sum_le_card_bound (fun b => K i m a b * B i b) (k*C*H) (by
      intro b
      rw [abs_mul]
      exact mul_le_mul (hK i m a b) (hB i b) (abs_nonneg _) (mul_nonneg hk hC))
    convert hh using 1 <;> ring
  have hbase (i : Fin 3) : |∑ l, Rm l i m i * B l a| ≤ 3*r*C*H := by
    have hh := abs_sum_le_card_bound (fun l => Rm l i m i * B l a) (r*C*H) (by
      intro l
      rw [abs_mul]
      exact mul_le_mul (hRm l i m i) (hB l a) (abs_nonneg _) (mul_nonneg hr hC))
    norm_num at hh
    nlinarith
  have hdc (i : Fin 3) : |∑ b, DK i i m a b * u b| ≤ Fintype.card κ * q * C * H := by
    have hh := abs_sum_le_card_bound (fun b => DK i i m a b * u b) (q*C*H) (by
      intro b
      rw [abs_mul]
      exact (mul_le_mul (hDK i i m a b) (hu b) (abs_nonneg _) (mul_nonneg hq hH)).trans_eq (by ring))
    convert hh using 1 <;> ring
  have hc : |∑ i, (2 * (∑ b, K i m a b * B i b) -
      (∑ l, Rm l i m i * B l a) + ∑ b, DK i i m a b * u b)| ≤
      3 * (2 * Fintype.card κ * k + 3*r + Fintype.card κ*q) * C * H := by
    have hh := abs_sum_le_card_bound (fun i => 2 * (∑ b, K i m a b * B i b) -
        (∑ l, Rm l i m i * B l a) + ∑ b, DK i i m a b * u b)
      ((2 * Fintype.card κ * k + 3*r + Fintype.card κ*q) * C * H) (by
        intro i
        apply (abs_add_le _ _).trans
        apply (add_le_add (abs_sub _ _) le_rfl).trans
        rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h1 := hcurv i
        have h2 := hbase i
        have h3 := hdc i
        nlinarith)
    norm_num at hh
    nlinarith
  unfold gradientReaction
  calc
    _ ≤ |F m a + ∑ b, V m a b * u b| +
        |∑ i, (2 * (∑ b, K i m a b * B i b) -
          (∑ l, Rm l i m i * B l a) + ∑ b, DK i i m a b * u b)| := abs_sub _ _
    _ ≤ (|F m a| + |∑ b, V m a b * u b|) +
        |∑ i, (2 * (∑ b, K i m a b * B i b) -
          (∑ l, Rm l i m i * B l a) + ∑ b, DK i i m a b * u b)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by have hh := hF m a; nlinarith

end GradientReaction

open Classical in
/-- The finite-array gradient reaction is exactly the evaluation of the
derived tensor equation at a point where the base inverse metric is identity. -/
theorem bundle_gradient_evolution_at {R : Type*} [CommRing R] [Algebra ℝ R]
    {κ : Type*} [Fintype κ]
    (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (A : Fin 3 → κ → κ → R) (Γ : Fin 3 → Fin 3 → Fin 3 → R)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (P : Fin 3 → Fin 3 → R)
    (hPs : ∀ i j, P i j = P j i)
    (hPd : ∀ m i j, d m (P i j) = -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (u F : κ → R) (hflow : (fun a => dt (u a)) = bundleLap d A Γ P u + F)
    (φ : R →ₐ[ℝ] ℝ) (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0)
    (m : Fin 3) (a : κ) :
    φ (dt (bundleD d A m u a) - bundleLap1 d A Γ P (fun k => bundleD d A k u) m a) =
      gradientReaction (φ ∘ u) (fun i b => φ (bundleD d A i u b))
        (fun i b => φ (bundleD d A i F b)) (fun i b c => φ (dt (A i b c)))
        (fun i j b c => φ (bundleCurvature d A i j b c))
        (fun k i j l => φ (baseCurvature d Γ k i j l))
        (fun i j k b c => φ (bundleEnd2D d A Γ i (bundleCurvature d A) j k b c)) m a := by
  have h := congrArg φ (bundle_gradient_evolution d dt hd hdt A Γ hΓ P hPs hPd u F hflow m a)
  simpa [gradientReaction, hP, ite_mul, Function.comp_def, map_ofNat] using h

/-- Concrete zeroth-order constants for a covariant tracefree Ricci tensor. -/
theorem tracefree_energy_inequality
    (S : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (K : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℝ) {e H C : ℝ}
    (hC : 0 ≤ C) (hS : |S| ≤ C) (hA : ∀ i j, |A i j| ≤ C)
    (hK : ∀ p q, |K p q| ≤ 4*C)
    (he : e = 2 * (∑ p : Fin 3 × Fin 3, tracefreeReactionPolynomial S A p.1 p.2 * A p.1 p.2) +
      bundlePair K (Function.uncurry A) (Function.uncurry A) - 2*H) :
    e ≤ 900*C*arraySqNorm (Function.uncurry A) - 2*H := by
  have hr (p : Fin 3 × Fin 3) : |tracefreeReactionPolynomial S A p.1 p.2| ≤
      (32*C) * Real.sqrt (arraySqNorm (Function.uncurry A)) :=
    abs_tracefreeReactionPolynomial_le S A hC (Real.sqrt_nonneg _) hS hA
      (fun i j => abs_array_component_le_sqrt (Function.uncurry A) (i,j)) p.1 p.2
  have hh := energy_inequality_of_component_bounds (Function.uncurry A)
    (fun p => tracefreeReactionPolynomial S A p.1 p.2) K
    (by positivity : 0 ≤ 32*C) (by positivity : 0 ≤ 4*C) he hr hK
  norm_num [Fintype.card_prod] at hh
  nlinarith

/-- Concrete first-order constants for a covariant tracefree Ricci tensor.
The Bianchi and three-dimensional curvature bounds provide these hypotheses. -/
theorem tracefree_gradient_energy_inequality
    (u : Fin 3 × Fin 3 → ℝ) (B F : Fin 3 → (Fin 3 × Fin 3) → ℝ)
    (V : Fin 3 → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℝ)
    (K : Fin 3 → Fin 3 → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℝ)
    (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (DK : Fin 3 → Fin 3 → Fin 3 → (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℝ)
    (L : (Fin 3 × (Fin 3 × Fin 3)) → (Fin 3 × (Fin 3 × Fin 3)) → ℝ)
    {e H C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ a, |u a| ≤ C)
    (hF : ∀ i a, |F i a| ≤ 67*C*Real.sqrt (arraySqNorm (Function.uncurry B)))
    (hV : ∀ i a b, |V i a b| ≤ 42*Real.sqrt (arraySqNorm (Function.uncurry B)))
    (hK : ∀ i j a b, |K i j a b| ≤ 12*C)
    (hRm : ∀ i j l m, |Rm i j l m| ≤ 6*C)
    (hDK : ∀ i j l a b, |DK i j l a b| ≤ 84*Real.sqrt (arraySqNorm (Function.uncurry B)))
    (hL : ∀ p q, |L p q| ≤ 6*C)
    (he : e = 2 * (∑ p : Fin 3 × (Fin 3 × Fin 3),
      gradientReaction u B F V K Rm DK p.1 p.2 * B p.1 p.2) +
        bundlePair L (Function.uncurry B) (Function.uncurry B) - 2*H) :
    e ≤ 200000*C*arraySqNorm (Function.uncurry B) - 2*H := by
  have hr (p : Fin 3 × (Fin 3 × Fin 3)) : |gradientReaction u B F V K Rm DK p.1 p.2| ≤
      (3500*C) * Real.sqrt (arraySqNorm (Function.uncurry B)) := by
    have hh := abs_gradientReaction_le u B F V K Rm DK hC (Real.sqrt_nonneg _)
      (by norm_num : (0:ℝ) ≤ 67) (by norm_num : (0:ℝ) ≤ 42)
      (by norm_num : (0:ℝ) ≤ 12) (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (0:ℝ) ≤ 84)
      hu (fun i a => abs_array_component_le_sqrt (Function.uncurry B) (i,a))
      hF hV hK hRm hDK p.1 p.2
    norm_num [Fintype.card_prod] at hh
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg (arraySqNorm (Function.uncurry B)))]
  have hh := energy_inequality_of_component_bounds (Function.uncurry B)
    (fun p => gradientReaction u B F V K Rm DK p.1 p.2) L
    (by positivity : 0 ≤ 3500*C) (by positivity : 0 ≤ 6*C) he hr hL
  norm_num [Fintype.card_prod] at hh
  nlinarith [mul_nonneg hC (arraySqNorm_nonneg (Function.uncurry B))]

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
