import Mathlib

namespace Submission.Obl.iharm_sum_regularization

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma perturbation_fderiv {φ q : E → ℝ} {x : E}
    (hφ : DifferentiableAt ℝ φ x) (hq : DifferentiableAt ℝ q x) (c : ℝ) :
    fderiv ℝ (fun y => φ y + c • q y) x = fderiv ℝ φ x + c • fderiv ℝ q x := by
  exact (hφ.hasFDerivAt.add (hq.hasFDerivAt.const_smul c)).fderiv

lemma perturbation_fderiv2 {φ q : E → ℝ} {x : E}
    (hφ : ContDiffAt ℝ 2 φ x) (hq : ContDiffAt ℝ 2 q x) (c : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => φ y + c • q y)) x =
      fderiv ℝ (fderiv ℝ φ) x + c • fderiv ℝ (fderiv ℝ q) x := by
  have heq : fderiv ℝ (fun y => φ y + c • q y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ φ y + c • fderiv ℝ q y := by
    filter_upwards [hφ.eventually (by norm_num), hq.eventually (by norm_num)] with y hy hqy
    exact perturbation_fderiv (hy.differentiableAt (by norm_num))
      (hqy.differentiableAt (by norm_num)) c
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDq : DifferentiableAt ℝ (fderiv ℝ q) x :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [heq.fderiv_eq]
  exact (hDφ.hasFDerivAt.add (hDq.hasFDerivAt.const_smul c)).fderiv

/-- Vanishing smooth perturbations preserve the limiting first and second derivatives. -/
lemma perturbation_jet_limits {φ q : E → ℝ} {x₀ : E}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hq : ContDiffAt ℝ 2 q x₀)
    {ε : ℕ → ℝ} {x : ℕ → E}
    (hε : Tendsto ε atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => fderiv ℝ (fun y => φ y + ε k • q y) (x k)) atTop
      (𝓝 (fderiv ℝ φ x₀)) ∧
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (fun y => φ y + ε k • q y)) (x k)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) x₀)) := by
  have hDφ := (hφ.continuousAt_fderiv (by norm_num)).tendsto.comp hx
  have hDq := (hq.continuousAt_fderiv (by norm_num)).tendsto.comp hx
  have hDDφ := ((hφ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
    (by norm_num)).tendsto.comp hx
  have hDDq := ((hq.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
    (by norm_num)).tendsto.comp hx
  constructor
  · have hlim := hDφ.add (hε.smul hDq)
    simp only [zero_smul, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [hx.eventually (hφ.eventually (by norm_num)),
      hx.eventually (hq.eventually (by norm_num))] with k hk hqk
    exact (perturbation_fderiv (hk.differentiableAt (by norm_num))
      (hqk.differentiableAt (by norm_num)) (ε k)).symm
  · have hlim := hDDφ.add (hε.smul hDDq)
    simp only [zero_smul, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [hx.eventually (hφ.eventually (by norm_num)),
      hx.eventually (hq.eventually (by norm_num))] with k hk hqk
    exact (perturbation_fderiv2 hk hqk (ε k)).symm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}

/-- The derivative in a single coordinate is a fixed restriction of the full derivative. -/
lemma partial_fderiv_eq {φ : (Fin N → V) → ℝ} {x : Fin N → V}
    (hφ : DifferentiableAt ℝ φ x) (j : Fin N) :
    fderiv ℝ (fun y => φ (Function.update x j y)) (x j) =
      (fderiv ℝ φ x).comp (ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ V))) := by
  have hd : HasFDerivAt φ (fderiv ℝ φ x) (Function.update x j (x j)) := by
    simpa only [Function.update_eq_self] using hφ.hasFDerivAt
  exact (hd.comp (x j) (hasFDerivAt_update x (x j))).fderiv

lemma partial_jet_limit {Φ : ℕ → (Fin N → V) → ℝ} {φ : (Fin N → V) → ℝ}
    {x : ℕ → Fin N → V} {x₀ : Fin N → V}
    (hΦ : ∀ᶠ k in atTop, DifferentiableAt ℝ (Φ k) (x k))
    (hφ : DifferentiableAt ℝ φ x₀)
    (hD : Tendsto (fun k => fderiv ℝ (Φ k) (x k)) atTop (𝓝 (fderiv ℝ φ x₀))) :
    ∀ j, Tendsto (fun k => fderiv ℝ (fun y => Φ k (Function.update (x k) j y)) (x k j))
      atTop (𝓝 (fderiv ℝ (fun y => φ (Function.update x₀ j y)) (x₀ j))) := by
  intro j
  rw [partial_fderiv_eq hφ j]
  let A : V →L[ℝ] (Fin N → V) :=
    ContinuousLinearMap.pi (Pi.single j (ContinuousLinearMap.id ℝ V))
  have hc : Continuous (fun L : (Fin N → V) →L[ℝ] ℝ => L.comp A) := by fun_prop
  have hlim := (hc.tendsto (fderiv ℝ φ x₀)).comp hD
  apply hlim.congr'
  filter_upwards [hΦ] with k hk
  exact (partial_fderiv_eq hk j).symm

/-- The two limits needed for the regularized sum contacts. -/
lemma perturbation_partial_jet_limits {φ q : (Fin N → V) → ℝ} {x₀ : Fin N → V}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hq : ContDiffAt ℝ 2 q x₀)
    {ε : ℕ → ℝ} {x : ℕ → Fin N → V}
    (hε : Tendsto ε atTop (𝓝 0)) (hx : Tendsto x atTop (𝓝 x₀)) :
    (∀ j, Tendsto
      (fun k => fderiv ℝ (fun y => φ (Function.update (x k) j y) +
        ε k • q (Function.update (x k) j y)) (x k j)) atTop
      (𝓝 (fderiv ℝ (fun y => φ (Function.update x₀ j y)) (x₀ j)))) ∧
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (fun y => φ y + ε k • q y)) (x k)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) x₀)) := by
  have hlim := perturbation_jet_limits hφ hq hε hx
  refine ⟨partial_jet_limit ?_ (hφ.differentiableAt (by norm_num)) hlim.1, hlim.2⟩
  filter_upwards [hx.eventually (hφ.eventually (by norm_num)),
    hx.eventually (hq.eventually (by norm_num))] with k hk hqk
  exact (hk.differentiableAt (by norm_num)).add
    ((hqk.differentiableAt (by norm_num)).const_smul (ε k))

/-- A fixed perturbation flat through order two also preserves both limiting jets. -/
lemma flat_perturbation_partial_jet_limits {φ q : (Fin N → V) → ℝ} {x₀ : Fin N → V}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hq : ContDiffAt ℝ 2 q x₀)
    (hqD : fderiv ℝ q x₀ = 0) (hqDD : fderiv ℝ (fderiv ℝ q) x₀ = 0)
    {x : ℕ → Fin N → V} (hx : Tendsto x atTop (𝓝 x₀)) :
    (∀ j, Tendsto
      (fun k => fderiv ℝ (fun y => φ (Function.update (x k) j y) +
        q (Function.update (x k) j y)) (x k j)) atTop
      (𝓝 (fderiv ℝ (fun y => φ (Function.update x₀ j y)) (x₀ j)))) ∧
    Tendsto (fun k => fderiv ℝ (fderiv ℝ (fun y => φ y + q y)) (x k)) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) x₀)) := by
  have hΦ : ContDiffAt ℝ 2 (fun y => φ y + q y) x₀ := hφ.add hq
  have hD₀ : fderiv ℝ (fun y => φ y + q y) x₀ = fderiv ℝ φ x₀ := by
    simpa only [one_smul, hqD, add_zero] using
      perturbation_fderiv (hφ.differentiableAt (by norm_num))
        (hq.differentiableAt (by norm_num)) 1
  have hDD₀ : fderiv ℝ (fderiv ℝ (fun y => φ y + q y)) x₀ =
      fderiv ℝ (fderiv ℝ φ) x₀ := by
    simpa only [one_smul, hqDD, add_zero] using perturbation_fderiv2 hφ hq 1
  have hD := (hΦ.continuousAt_fderiv (by norm_num)).tendsto.comp hx
  have hDD := ((hΦ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
    (by norm_num)).tendsto.comp hx
  rw [hD₀] at hD
  rw [hDD₀] at hDD
  refine ⟨partial_jet_limit ?_ (hφ.differentiableAt (by norm_num)) hD, hDD⟩
  filter_upwards [hx.eventually (hΦ.eventually (by norm_num))] with k hk
  exact hk.differentiableAt (by norm_num)

end Submission.Obl.iharm_sum_regularization
