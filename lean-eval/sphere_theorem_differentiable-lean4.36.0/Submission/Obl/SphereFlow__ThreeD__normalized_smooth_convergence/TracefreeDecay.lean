import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Anisotropy
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TracefreeNorm
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarIco

/-!
# Zeroth-order decay of the tracefree Ricci tensor

The actual geometric hypotheses imply the norm bound needed as the input of the
Bernstein estimate. The squared norm is expressed in any metric orthonormal frame.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

/-- The tracefree Ricci norm has an improved extinction power, uniformly in space.
This uses the supplied pinching and roundness, without any derivative estimate. -/
theorem tracefree_ricci_sq_decay
    (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ)
          p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
    (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞)
    (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
    (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible
      E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t))
    (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
      ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
      ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)
    {δ C : ℝ} (hδ : 0 < δ)
    (hpin : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
        C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Ico 0 T,
      ∀ t ∈ Ico t₀ T, ∀ x (u v : TangentSpace I x),
        |4 * (T - t) * (g t).inner x (R t x u v v) u -
            ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
          ε * ((g t).inner x u u * (g t).inner x v v)) :
    ∃ a B β : ℝ, a ∈ Ioo 0 T ∧ 0 ≤ B ∧ 0 < β ∧ β ≤ 2 ∧
      ∀ t ∈ Ico a T, ∀ x (e : Fin 3 → TangentSpace I x),
        (∀ i j, (g t).inner x (e i) (e j) = if i = j then 1 else 0) →
        (∑ i, ∑ j, (ricInt (R t) x (e i) (e j) -
          Sint b g R t x / 3 * (g t).inner x (e i) (e j)) ^ 2) ≤
          B * (T - t) ^ (β - 2) := by
  obtain ⟨α, K, hα, hK, a₀, ha₀, haniso⟩ :=
    normalized_ricci_anisotropy_decay T g R hdim hδ hpin hsec
  have hT : 0 < T := ha₀.1.trans_lt ha₀.2
  let a := max a₀ (max (T - 1) (T / 2))
  let α' := min α 1
  have ha : a ∈ Ioo 0 T := by
    refine ⟨?_, max_lt ha₀.2 (max_lt (by linarith) (by linarith))⟩
    exact (by linarith : 0 < T / 2).trans_le
      ((le_max_right (T - 1) (T / 2)).trans (le_max_right _ _))
  refine ⟨a, 9 * (K / 2) ^ 2, 2 * α', ha, by positivity,
    mul_pos (by norm_num) (lt_min hα zero_lt_one), ?_, ?_⟩
  · have : α' ≤ 1 := min_le_right _ _
    linarith
  intro t ht x e he
  have ht₀ : t ∈ Ico a₀ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have htt : t ∈ Ioo 0 T := ⟨ha.1.trans_le ht.1, ht.2⟩
  have hr : 0 < T - t := sub_pos.mpr ht.2
  have hr1 : T - t ≤ 1 := by
    have : T - 1 ≤ t := (le_max_left (T - 1) (T / 2)).trans
      ((le_max_right a₀ _).trans ht.1)
    linarith
  have hpower : (T - t) ^ α ≤ (T - t) ^ α' :=
    Real.rpow_le_rpow_of_exponent_ge hr hr1 (min_le_left _ _)
  have hunscale : ∀ v w : TangentSpace I x,
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      |ricInt (R t) x v v - ricInt (R t) x w w| ≤
        (K / 2) * (T - t) ^ (α' - 1) := by
    intro v w hv hw
    have h := (haniso t ht₀ x v w hv hw).trans
      (mul_le_mul_of_nonneg_left hpower hK)
    change |2 * (T - t) * ricInt (R t) x v v -
      2 * (T - t) * ricInt (R t) x w w| ≤ K * (T - t) ^ α' at h
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * (T - t))] at h
    have heq : (2 * (T - t)) * ((K / 2) * (T - t) ^ (α' - 1)) =
        K * (T - t) ^ α' := by
      rw [Real.rpow_sub_one hr.ne']
      field_simp
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (T - t))).mp
    rw [heq]
    exact h
  have hsym := ricBil_symm_Ioo b T g c R hsm hcs htor hmet hR htt x
  have h := tracefree_sq_sum_le_of_anisotropy hdim (by norm_num) b
    (bil ((g t).inner x)) (ricBil (R t) x)
    (fun v w => (g t).symm x v w) (fun v hv => (g t).pos x v hv)
    (fun v w => congrArg (fun B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ => B v w) hsym)
    (D := (K / 2) * (T - t) ^ (α' - 1)) (by positivity) hunscale e he
  change (∑ i, ∑ j, (ricInt (R t) x (e i) (e j) -
    Sint b g R t x / 3 * (g t).inner x (e i) (e j)) ^ 2) ≤
      (3 : ℝ) ^ 2 * ((K / 2) * (T - t) ^ (α' - 1)) ^ 2 at h
  convert h using 1
  rw [mul_pow, ← Real.rpow_natCast ((T - t) ^ (α' - 1)) 2,
    ← Real.rpow_mul hr.le]
  norm_num only [Nat.cast_ofNat]
  rw [show (α' - 1) * (2 : ℝ) = 2 * α' - 2 by ring]
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
