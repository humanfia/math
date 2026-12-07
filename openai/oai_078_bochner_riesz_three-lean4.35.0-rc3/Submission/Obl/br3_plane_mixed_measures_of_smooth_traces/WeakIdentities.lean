import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.SmoothPlane
import Submission.Obl.br3_plane_mixed_measures_of_smooth_traces.LocalL1

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

lemma compact_ibp {u φ : (ℝ × ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : ℝ × ℝ) :
    (∫ q, u q * fderiv ℝ φ q v) = -(∫ q, fderiv ℝ u q v * φ q) := by
  have hdu : Continuous (fun q => fderiv ℝ u q v) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdφ : Continuous (fun q => fderiv ℝ φ q v) :=
    (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hdu.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    ((hu.continuous.mul hdφ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left)
    ((hu.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun q _ => (hu.differentiable (by norm_num)) q)
    (fun q _ => (hφ.differentiable (by norm_num)) q)

lemma integral_weighted_sum_add {I : Type*} [Fintype I]
    (u : I → (ℝ × ℝ) → ℝ) (b φ : (ℝ × ℝ) → ℝ) (w : I → ℝ) (r : ℝ)
    (hu : ∀ i, Integrable (fun q => u i q * φ q))
    (hb : Integrable (fun q => b q * φ q)) :
    (∫ q, ((∑ i, w i * u i q) + r * b q) * φ q) =
      (∑ i, w i * ∫ q, u i q * φ q) + r * ∫ q, b q * φ q := by
  simp_rw [add_mul, Finset.sum_mul, mul_assoc]
  rw [integral_add (integrable_finsetSum _ (fun i _ => (hu i).const_mul (w i)))
    (hb.const_mul r)]
  rw [integral_finsetSum _ (fun i _ => (hu i).const_mul (w i))]
  simp_rw [integral_const_mul]

variable {n : ℕ} (c : Fin n → ℝ) {W : Set (ℝ × ℝ)}
  {d : Fin (n + 1) → ℝ} {A : Fin (n + 1) → (ℝ × ℝ) → ℝ}
  {g : ℕ → (Fin (n + 1) → ℝ) → ℝ}

lemma gradient_test_tendsto
    (hA : ∀ α, Measurable (A α)) (hAbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0))
    (α : Fin (n + 1)) {ψ : (ℝ × ℝ) → ℝ}
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) (hψW : tsupport ψ ⊆ W) :
    Tendsto (fun l => ∫ q, coordinateDerivative (g l) α (planeMap c q) * ψ q)
      atTop (𝓝 (∫ q, A α q * ψ q)) := by
  apply tendsto_integral_mul_test hψ hcψ
  · intro l
    exact (((coordinateDerivative_contDiff (hg l) α).continuous).comp
      (planeMap c).continuous).continuousOn.integrableOn_compact hcψ
  · exact integrableOn_bounded_measurable (hA α)
      (fun q => by rw [abs_of_nonneg (hAbound α q).1]; exact (hAbound α q).2) hcψ
  · exact hconv (tsupport ψ) hcψ hψW α

lemma potential_test_tendsto {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f)
    (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      Tendsto (fun l => ∫ q in Q, |g l (planeMap c q) - f (planeMap c q)|) atTop (𝓝 0))
    {ψ : (ℝ × ℝ) → ℝ} (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hψW : tsupport ψ ⊆ W) :
    Tendsto (fun l => ∫ q, g l (planeMap c q) * ψ q)
      atTop (𝓝 (∫ q, f (planeMap c q) * ψ q)) := by
  apply tendsto_integral_mul_test hψ hcψ
  · intro l
    exact ((hg l).continuous.comp (planeMap c).continuous).continuousOn.integrableOn_compact hcψ
  · exact (hf.comp (planeMap c).continuous).continuousOn.integrableOn_compact hcψ
  · exact hconv (tsupport ψ) hcψ hψW

lemma potential_weak_identity {f : (Fin (n + 1) → ℝ) → ℝ} (hf : Continuous f)
    (hA : ∀ α, Measurable (A α)) (hAbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv0 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      Tendsto (fun l => ∫ q in Q, |g l (planeMap c q) - f (planeMap c q)|) atTop (𝓝 0))
    (hconv1 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0))
    {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) (v : ℝ × ℝ) :
    (∫ q, f (planeMap c q) * fderiv ℝ φ q v) =
      -(∫ q, ((∑ j : Fin n, (v.1 + c j * v.2) * A j.castSucc q) +
        v.2 * A (Fin.last n) q) * φ q) := by
  have hlim0 := potential_test_tendsto c hf hg hconv0
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (hcφ.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hφW)
  have hlim1 (α : Fin (n + 1)) := gradient_test_tendsto c hA hAbound hg hconv1 α
    hφ.continuous hcφ hφW
  have hAi (α : Fin (n + 1)) : Integrable (fun q => A α q * φ q) :=
    integrable_mul_test (integrableOn_bounded_measurable (hA α)
      (fun q => by rw [abs_of_nonneg (hAbound α q).1]; exact (hAbound α q).2) hcφ)
      hφ.continuous hcφ
  have hlevel (l : ℕ) : (∫ q, g l (planeMap c q) * fderiv ℝ φ q v) =
      -((∑ j : Fin n, (v.1 + c j * v.2) *
        ∫ q, coordinateDerivative (g l) j.castSucc (planeMap c q) * φ q) +
        v.2 * ∫ q, coordinateDerivative (g l) (Fin.last n) (planeMap c q) * φ q) := by
    have hs : ContDiff ℝ 1 (fun q => g l (planeMap c q)) :=
      ((hg l).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp (planeMap c).contDiff
    rw [compact_ibp hs hφ hcφ v]
    simp_rw [fderiv_plane c ((hg l).differentiable (by norm_num))]
    rw [integral_weighted_sum_add
      (fun j q => coordinateDerivative (g l) j.castSucc (planeMap c q))
      (fun q => coordinateDerivative (g l) (Fin.last n) (planeMap c q)) φ
      (fun j => v.1 + c j * v.2) v.2]
    · intro α
      exact ((((coordinateDerivative_contDiff (hg l) α.castSucc).continuous).comp
        (planeMap c).continuous).mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
    · exact ((((coordinateDerivative_contDiff (hg l) (Fin.last n)).continuous).comp
        (planeMap c).continuous).mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left
  rw [integral_weighted_sum_add (fun j q => A j.castSucc q) (A (Fin.last n)) φ
    (fun j => v.1 + c j * v.2) v.2 (fun j => hAi j.castSucc) (hAi (Fin.last n))]
  apply tendsto_nhds_unique hlim0
  have hlim := ((tendsto_finsetSum Finset.univ
    (fun j _ => (hlim1 j.castSucc).const_mul (v.1 + c j * v.2))).add
    ((hlim1 (Fin.last n)).const_mul v.2)).neg
  exact hlim.congr' (Eventually.of_forall (fun l => (hlevel l).symm))

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

lemma sum_characteristic_mixed_eq_zero {I : Type*} [Fintype I]
    (c : I → ℝ) (H : I → I → ℝ) (hsym : ∀ i j, H i j = H j i) :
    (∑ i, ∑ j, (c j - c i) * H i j) = 0 := by
  have hs : (∑ i, ∑ j, (c j - c i) * H i j) =
      -(∑ i, ∑ j, (c j - c i) * H i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
    ring
  linarith

lemma smooth_total_characteristic {n : ℕ} (c : Fin n → ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (q : ℝ × ℝ) :
    (∑ j : Fin n,
      fderiv ℝ (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1)) =
      fderiv ℝ (fun r => coordinateDerivative f (Fin.last n) (planeMap c r)) q (1, 0) := by
  simp_rw [fderiv_plane_characteristic c hf]
  rw [Finset.sum_add_distrib,
    sum_characteristic_mixed_eq_zero c (fun i j => mixedDerivative f i.castSucc j.castSucc (planeMap c q))
      (fun i j => mixedDerivative_symm hf i.castSucc j.castSucc (planeMap c q)), add_zero]
  rw [fderiv_plane_horizontal c
    ((coordinateDerivative_contDiff hf (Fin.last n)).differentiable (by norm_num))]
  apply Finset.sum_congr rfl
  intro j _
  exact mixedDerivative_symm hf _ _ _

lemma smooth_total_characteristic_ibp {n : ℕ} (c : Fin n → ℝ)
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    (∫ q, coordinateDerivative f (Fin.last n) (planeMap c q) * fderiv ℝ φ q (1, 0)) =
      ∑ j : Fin n, ∫ q,
        coordinateDerivative f j.castSucc (planeMap c q) * fderiv ℝ φ q (-c j, 1) := by
  have hs (α : Fin (n + 1)) :
      ContDiff ℝ 1 (fun q => coordinateDerivative f α (planeMap c q)) :=
    (coordinateDerivative_contDiff hf α).comp (planeMap c).contDiff
  rw [compact_ibp (hs (Fin.last n)) hφ hcφ]
  simp_rw [compact_ibp (hs _) hφ hcφ, Finset.sum_neg_distrib]
  rw [← integral_finsetSum]
  · apply congrArg Neg.neg
    apply integral_congr_ae
    exact Eventually.of_forall (fun q => by
      change fderiv ℝ (fun r => coordinateDerivative f (Fin.last n) (planeMap c r)) q (1, 0) * φ q =
        ∑ j : Fin n, fderiv ℝ (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1) * φ q
      rw [← Finset.sum_mul, smooth_total_characteristic c hf])
  · intro j _
    have hd : Continuous (fun q => fderiv ℝ
        (fun r => coordinateDerivative f j.castSucc (planeMap c r)) q (-c j, 1)) :=
      ((hs j.castSucc).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact (hd.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left

lemma total_characteristic_weak_identity {n : ℕ} (c : Fin n → ℝ) {W : Set (ℝ × ℝ)}
    {d : Fin (n + 1) → ℝ} {A : Fin (n + 1) → (ℝ × ℝ) → ℝ}
    {g : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    (hA : ∀ α, Measurable (A α)) (hAbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α)
    (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv1 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0))
    {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) :
    (∫ q, A (Fin.last n) q * fderiv ℝ φ q (1, 0)) =
      ∑ j : Fin n, ∫ q, A j.castSucc q * fderiv ℝ φ q (-c j, 1) := by
  have hlim (α : Fin (n + 1)) (v : ℝ × ℝ) := gradient_test_tendsto c hA hAbound hg hconv1 α
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)
    (hcφ.fderiv_apply ℝ v) ((tsupport_fderiv_apply_subset ℝ v).trans hφW)
  apply tendsto_nhds_unique (hlim (Fin.last n) (1, 0))
  exact (tendsto_finsetSum Finset.univ (fun j _ => hlim j.castSucc (-c j, 1))).congr'
    (Eventually.of_forall (fun l => (smooth_total_characteristic_ibp c (hg l) hφ hcφ).symm))

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

namespace Submission.Obl.br3_plane_mixed_measures_of_smooth_traces

open Filter MeasureTheory Set Topology

lemma first_order_weak_identities {n : ℕ} (c : Fin n → ℝ) {W : Set (ℝ × ℝ)}
    {d : Fin (n + 1) → ℝ} {A : Fin (n + 1) → (ℝ × ℝ) → ℝ}
    {f : (Fin (n + 1) → ℝ) → ℝ} {g : ℕ → (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (hA : ∀ α, Measurable (A α))
    (hAbound : ∀ α q, 0 ≤ A α q ∧ A α q ≤ d α) (hg : ∀ l, ContDiff ℝ 2 (g l))
    (hconv0 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
      Tendsto (fun l => ∫ q in Q, |g l (planeMap c q) - f (planeMap c q)|) atTop (𝓝 0))
    (hconv1 : ∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ α,
      Tendsto (fun l => ∫ q in Q,
        |coordinateDerivative (g l) α (planeMap c q) - A α q|) atTop (𝓝 0))
    {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (hφW : tsupport φ ⊆ W) :
    (∫ q, f (planeMap c q) * fderiv ℝ φ q (1, 0)) =
        -(∫ q, (∑ j : Fin n, A j.castSucc q) * φ q) ∧
    (∫ q, f (planeMap c q) * fderiv ℝ φ q (0, 1)) =
        -(∫ q, ((∑ j : Fin n, c j * A j.castSucc q) + A (Fin.last n) q) * φ q) ∧
    (∫ q, A (Fin.last n) q * fderiv ℝ φ q (1, 0)) =
        ∑ j : Fin n, ∫ q, A j.castSucc q * fderiv ℝ φ q (-c j, 1) := by
  refine ⟨?_, ?_, total_characteristic_weak_identity c hA hAbound hg hconv1 hφ hcφ hφW⟩
  · simpa using potential_weak_identity c hf hA hAbound hg hconv0 hconv1 hφ hcφ hφW (1, 0)
  · simpa using potential_weak_identity c hf hA hAbound hg hconv0 hconv1 hφ hcφ hφW (0, 1)

end Submission.Obl.br3_plane_mixed_measures_of_smooth_traces
