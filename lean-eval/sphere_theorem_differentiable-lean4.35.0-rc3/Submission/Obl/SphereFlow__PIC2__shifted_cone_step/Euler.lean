import Submission.Obl.SphereFlow__PIC2__shifted_cone_step.ODE

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__PIC2__shifted_cone_step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma euler_rescaled (V : Submodule ℝ E) (f : E → E) (C : Set E)
    (hf : ∀ (r : ℝ) (x : E), f (r • x) = r ^ 2 • f x)
    (hC : ∀ r : ℝ, 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    {c τ : ℝ}
    (he : ∀ x ∈ C, ‖x‖ = 1 → ∀ t ∈ Ioc 0 τ, ∀ y ∈ V,
      ‖y - (x + t • f x)‖ ≤ c * t → y ∈ C)
    {x y : E} (hx : x ∈ C) (hxn : 0 < ‖x‖) (hy : y ∈ V)
    {t : ℝ} (ht : 0 < t) (htτ : t * ‖x‖ ≤ τ)
    (hb : ‖y - (x + t • f x)‖ ≤ c * t * ‖x‖ ^ 2) : y ∈ C := by
  have hn : ‖x‖ ≠ 0 := ne_of_gt hxn
  have hi : 0 < ‖x‖⁻¹ := inv_pos.mpr hxn
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi, inv_mul_cancel₀ hn]
  have hid : ‖x‖⁻¹ • x + (t * ‖x‖) • f (‖x‖⁻¹ • x) =
      ‖x‖⁻¹ • (x + t • f x) := by
    rw [hf, smul_add, smul_smul, smul_smul]
    congr 1
    congr 1
    field_simp
  apply (hC ‖x‖⁻¹ hi y).mp
  apply he _ ((hC ‖x‖⁻¹ hi x).mpr hx) hnorm (t * ‖x‖) ⟨mul_pos ht hxn, htτ⟩
    (‖x‖⁻¹ • y) (V.smul_mem _ hy)
  rw [hid, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hi]
  calc
    ‖x‖⁻¹ * ‖y - (x + t • f x)‖ ≤ ‖x‖⁻¹ * (c * t * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hb hi.le
    _ = c * (t * ‖x‖) := by field_simp

lemma euler_eventually_mem (V : Submodule ℝ E) (f : E → E) (C : Set E)
    (hf : ∀ (r : ℝ) (x : E), f (r • x) = r ^ 2 • f x)
    (hC : ∀ r : ℝ, 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    {c τ : ℝ} (hτ : 0 < τ)
    (he : ∀ x ∈ C, ‖x‖ = 1 → ∀ t ∈ Ioc 0 τ, ∀ y ∈ V,
      ‖y - (x + t • f x)‖ ≤ c * t → y ∈ C)
    {R : ℝ → E} {a b u : ℝ} {v : E} (hu : u ∈ Ico a b)
    (hR : ∀ t ∈ Icc a b, R t ∈ V)
    (hd : HasDerivWithinAt R v (Icc a b) u)
    (hmem : R u ∈ C) (hn : 0 < ‖R u‖)
    (hmargin : ‖v - f (R u)‖ < c * ‖R u‖ ^ 2) :
    ∀ᶠ t in 𝓝[>] u, R t ∈ C := by
  let ε := c * ‖R u‖ ^ 2 - ‖v - f (R u)‖
  have hε : 0 < ε := sub_pos.mpr hmargin
  have hder := (derivWithin_Icc_right hd hu).Ioi_of_Ici.isLittleO.bound hε
  have htime : ∀ᶠ t : ℝ in 𝓝[>] u, (t - u) * ‖R u‖ ≤ τ := by
    have hc : ContinuousAt (fun t : ℝ => (t - u) * ‖R u‖) u := by fun_prop
    have hh : (u - u) * ‖R u‖ < τ := by simpa using hτ
    exact ((hc.eventually_lt continuousAt_const hh).filter_mono nhdsWithin_le_nhds).mono
      (fun _ h => h.le)
  have hI : ∀ᶠ t in 𝓝[>] u, t ∈ Ioc u b := Ioc_mem_nhdsGT hu.2
  filter_upwards [hder, htime, hI] with t hdt htt ht
  apply euler_rescaled V f C hf hC he hmem hn
    (hR t ⟨hu.1.trans ht.1.le, ht.2⟩) (sub_pos.mpr ht.1) htt
  have htn : ‖t - u‖ = t - u := Real.norm_of_nonneg (sub_nonneg.mpr ht.1.le)
  have heq : R t - (R u + (t - u) • f (R u)) =
      (R t - R u - (t - u) • v) + (t - u) • (v - f (R u)) := by
    rw [smul_sub]
    abel
  rw [heq]
  calc
    ‖R t - R u - (t - u) • v + (t - u) • (v - f (R u))‖ ≤
      ‖R t - R u - (t - u) • v‖ + ‖(t - u) • (v - f (R u))‖ := norm_add_le _ _
    _ ≤ ε * (t - u) + (t - u) * ‖v - f (R u)‖ := by
      rw [norm_smul, htn]
      exact add_le_add (by simpa only [htn] using hdt) le_rfl
    _ = c * (t - u) * ‖R u‖ ^ 2 := by dsimp [ε]; ring

lemma cone_invariant [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (f : E → E) (C : Set E)
    (hf : LocallyLipschitz f)
    (hhom : ∀ (r : ℝ) (x : E), f (r • x) = r ^ 2 • f x)
    (hV : ∀ x ∈ V, f x ∈ V) (hCV : C ⊆ V) (hclosed : IsClosed C)
    (hC : ∀ r : ℝ, 0 < r → ∀ x, r • x ∈ C ↔ x ∈ C)
    {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (he : ∀ x ∈ C, ‖x‖ = 1 → ∀ t ∈ Ioc 0 τ, ∀ y ∈ V,
      ‖y - (x + t • f x)‖ ≤ c * t → y ∈ C) : Invariant f C := by
  intro R T hR0 hR
  have hRV := subspace_mem_of_deriv V f hf hV (hCV hR0) hR
  have hcont : ContinuousOn R (Icc 0 T) := fun t ht => (hR t ht).continuousWithinAt
  have hcl : IsClosed ({t | R t ∈ C} ∩ Icc 0 T) := by
    simpa only [Set.preimage, inter_comm] using hcont.preimage_isClosed_of_isClosed isClosed_Icc hclosed
  apply hcl.Icc_subset_of_forall_mem_nhdsWithin hR0
  rintro u ⟨hum, hu⟩
  by_cases hzero : R u = 0
  · have hf0 : f 0 = 0 := by simpa using hhom 0 (0 : E)
    have hz : ∀ t ∈ Icc u T, R t = 0 := by
      have hmem : R u ∈ (⊥ : Submodule ℝ E) := by simpa using hzero
      have hh := subspace_mem_of_deriv (⊥ : Submodule ℝ E) f hf
        (by simp [hf0]) hmem
        (fun t ht => (hR t ⟨hu.1.trans ht.1, ht.2⟩).mono
          (Icc_subset_Icc hu.1 le_rfl))
      simpa using hh
    filter_upwards [Ioc_mem_nhdsGT hu.2] with t ht
    change R t ∈ C
    rw [hz t ⟨ht.1.le, ht.2⟩]
    simpa [hzero] using hum
  · exact euler_eventually_mem V f C hhom hC hτ he hu hRV
      (hR u ⟨hu.1, hu.2.le⟩) hum (norm_pos_iff.mpr hzero)
      (by simpa only [sub_self, norm_zero] using
        mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hzero)))

end Submission.Obl.SphereFlow__PIC2__shifted_cone_step
