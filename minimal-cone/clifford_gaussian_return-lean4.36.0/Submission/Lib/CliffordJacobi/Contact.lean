import Submission.Lib.CliffordProfile
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Second derivative test on a regular level -/

open Set Filter Submission.Lib.CliffordProfile
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordJacobi

theorem second_test {f : ℝ → ℝ} {b : ℝ} (hf : ContDiffAt ℝ ∞ f 0)
    (hm : IsLocalMax f 0) (hd : HasDerivAt (deriv f) b 0) : b ≤ 0 := by
  by_contra! hb
  have he : ∀ᶠ x in 𝓝[>] (0 : ℝ),
      0 < deriv f x ∧ f x ≤ f 0 ∧ DifferentiableAt ℝ f x := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)
    filter_upwards [hs.eventually (lt_mem_nhds hb), self_mem_nhdsWithin,
      nhdsWithin_le_nhds (show {x | f x ≤ f 0} ∈ 𝓝 0 from hm),
      (near_diff hf).filter_mono nhdsWithin_le_nhds] with x h hx hle hdiff
    have hx' : 0 < x := hx
    rw [slope_def_field, hm.deriv_eq_zero, sub_zero, sub_zero, lt_div_iff₀ hx',
      zero_mul] at h
    exact ⟨h, hle, hdiff⟩
  obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨v, hv, hvu⟩ := exists_between (show 0 < u from hu)
  have hdiff : DifferentiableOn ℝ f (Icc 0 v) := by
    rintro t ⟨ht, htv⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact (hf.differentiableAt (by simp)).differentiableWithinAt
    · exact (hs ⟨ht, htv.trans_lt hvu⟩).2.2.differentiableWithinAt
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope f hv hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  apply not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (hs (show v ∈ Ioo 0 u from ⟨hv, hvu⟩)).2.1) (sub_nonneg.mpr hv.le))
  exact h ▸ (hs (show t ∈ Ioo 0 u from ⟨ht.1, ht.2.trans hvu⟩)).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Directional derivative with a fixed direction. -/
def dir (v : E) (F : E → ℝ) (p : E) := fderiv ℝ F p v

variable {p : E} {F H : E → ℝ}

theorem dir_smooth (hf : ContDiffAt ℝ ∞ F p) (v : E) :
    ContDiffAt ℝ ∞ (dir v F) p :=
  (deriv_smooth hf).clm_apply contDiffAt_const

theorem dir_dir (hf : ContDiffAt ℝ ∞ F p) (v w : E) :
    dir v (dir w F) p = fderiv ℝ (fderiv ℝ F) p v w := by
  have h := ((deriv_smooth hf).differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) w p)
  delta dir
  rw [h.fderiv]
  simp

theorem commute (hf : ContDiffAt ℝ ∞ F p) (v w : E) :
    dir v (dir w F) p = dir w (dir v F) p := by
  rw [dir_dir hf, dir_dir hf]
  exact (hf.isSymmSndFDerivAt (by simp)).eq v w

theorem along {c : ℝ → E} {v : E} (hf : ContDiffAt ℝ ∞ F (c 0))
    (hc : ContDiffAt ℝ ∞ c 0) (hd : HasDerivAt c v 0) :
    HasDerivAt (deriv (F ∘ c))
      (dir v (dir v F) (c 0) + dir (deriv (deriv c) 0) F (c 0)) 0 := by
  have he : deriv (F ∘ c) =ᶠ[𝓝 0] fun t => fderiv ℝ F (c t) (deriv c t) := by
    filter_upwards [hc.continuousAt.eventually (near_diff hf), near_diff hc] with t ht hd'
    exact (ht.hasFDerivAt.comp_hasDerivAt t hd'.hasDerivAt).deriv
  have h := (((deriv_smooth hf).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    0 hd).clm_apply (((hc.derivWithin (m := ∞) (by simp)).differentiableAt
      (by simp)).hasDerivAt)
  rw [dir_dir hf]
  rw [hd.deriv] at h
  exact h.congr_of_eventuallyEq he

variable [CompleteSpace E]

/-- Realize every tangent vector by a smooth curve in the level, by straightening
the level by a map whose differential is the identity. -/
theorem tangent_curve (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    {n : E} (hn : dir n H p = 1) {v : E} (hv : dir v H p = 0) :
    ∃ c : ℝ → E, c 0 = p ∧ ContDiffAt ℝ ∞ c 0 ∧ HasDerivAt c v 0 ∧
      ∀ᶠ t in 𝓝 0, H (c t) = 0 := by
  let L := fderiv ℝ H p
  let G : E → E := fun x => x + (H x - L (x - p)) • n
  have hg : ContDiffAt ℝ ∞ G p := by dsimp [G]; fun_prop
  have hd : HasFDerivAt G ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) p := by
    have h₁ := (hasFDerivAt_id (𝕜 := ℝ) p).sub_const p
    have h₂ := ((hh.differentiableAt (by simp)).hasFDerivAt.sub
      (L.hasFDerivAt.comp p h₁)).smul_const n
    convert (hasFDerivAt_id (𝕜 := ℝ) p).add h₂ using 1
    · rfl
    ext w
    simp [L]
  have he := hg.hasStrictFDerivAt hd (by simp)
  have hgp : G p = p := by simp [G, hz]
  let K := hg.localInverse hd (by simp)
  have hk : ContDiffAt ℝ ∞ K p := by
    have h := hg.to_localInverse hd (by simp)
    rw [hgp] at h
    exact h
  have hkp : K p = p := by
    have h := hg.localInverse_apply_image hd (by simp)
    rw [hgp] at h
    exact h
  have hkd : HasFDerivAt K (ContinuousLinearMap.id ℝ E) p := by
    have h := he.to_localInverse.hasFDerivAt
    rw [hgp] at h
    exact h
  have hki : ∀ᶠ y in 𝓝 p, G (K y) = y := by
    have h := he.eventually_right_inverse
    rw [hgp] at h
    exact h
  let γ : ℝ → E := fun t => p + t • v
  have hγ : γ 0 = p := by simp [γ]
  have dγ : HasDerivAt γ v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  refine ⟨K ∘ γ, by simp [hγ,hkp], ContDiffAt.comp _ (by rwa [hγ])
    (by dsimp [γ]; fun_prop), ?_, ?_⟩
  · have hkd' : HasFDerivAt K (ContinuousLinearMap.id ℝ E) (γ 0) := by rwa [hγ]
    exact hkd'.comp_hasDerivAt 0 dγ
  · have ht : Tendsto γ (𝓝 0) (𝓝 p) := hγ ▸ dγ.continuousAt.tendsto
    filter_upwards [ht.eventually hki] with t ht'
    have heq := congrArg (fun z => L (z - p)) ht'
    have hn' : L n = 1 := hn
    have hv' : L v = 0 := hv
    simp only [G, map_sub, map_add, map_smul, smul_eq_mul, hn', mul_one] at heq
    rw [show γ t = p + t • v from rfl, map_add, map_smul, hv', smul_eq_mul] at heq
    change H (K (γ t)) = 0
    dsimp [γ] at *
    linarith

theorem tangent_frechet (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    {n : E} (hn : dir n H p = 1) (hf : DifferentiableAt ℝ F p)
    (hm : ∀ᶠ q in 𝓝 p, H q = 0 → F q ≤ F p)
    {v : E} (hv : dir v H p = 0) : dir v F p = 0 := by
  obtain ⟨c, hp, _, hd, he⟩ := tangent_curve hh hz hn hv
  have h₁ : IsLocalMax (F ∘ c) 0 := by
    have ht : Tendsto c (𝓝 0) (𝓝 p) := hp ▸ hd.continuousAt.tendsto
    filter_upwards [ht.eventually hm, he] with t h ht'
    simpa only [Function.comp_apply, hp] using h ht'
  have h₂ := (show DifferentiableAt ℝ F (c 0) by rwa [hp]).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [hp, dir] using h₁.hasDerivAt_eq_zero h₂

/-- Second order necessary conditions for constrained extrema. -/
theorem contact (hh : ContDiffAt ℝ ∞ H p) (hz : H p = 0)
    {n : E} (hn : dir n H p = 1) (hf : ContDiffAt ℝ ∞ F p)
    (hm : ∀ᶠ q in 𝓝 p, H q = 0 → F q ≤ F p) :
    ∃ a : ℝ, (∀ v, dir v F p = a * dir v H p) ∧
      ∀ v, dir v H p = 0 → dir v (dir v F) p ≤ a * dir v (dir v H) p := by
  have h₁ (v : E) : dir v F p = dir n F p * dir v H p := by
    have ht : dir (v - dir v H p • n) H p = 0 := by
      delta dir at *
      rw [map_sub, map_smul, hn, smul_eq_mul, mul_one, sub_self]
    have hd := tangent_frechet hh hz hn (hf.differentiableAt (by simp)) hm ht
    change fderiv ℝ F p (v - dir v H p • n) = 0 at hd
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero, mul_comm] at hd
    exact hd
  refine ⟨_, h₁, fun v hv => ?_⟩
  obtain ⟨c, hp, hc, hd, he⟩ := tangent_curve hh hz hn hv
  have ht : Tendsto c (𝓝 0) (𝓝 p) := hp ▸ hd.continuousAt.tendsto
  have h₂ : IsLocalMax (F ∘ c) 0 := by
    filter_upwards [ht.eventually hm, he] with t h ht'
    simpa only [Function.comp_apply, hp] using h ht'
  have hf' : ContDiffAt ℝ ∞ F (c 0) := hp.symm ▸ hf
  have hh' : ContDiffAt ℝ ∞ H (c 0) := hp.symm ▸ hh
  have h₃ := second_test (hf'.comp _ hc) h₂ (along hf' hc hd)
  have he' : H ∘ c =ᶠ[𝓝 0] fun _ => 0 := he
  have h₄ := (along hh' hc hd).unique
    (((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (show deriv (H ∘ c) =ᶠ[𝓝 0] fun _ => 0 by simpa using he'.deriv)))
  rw [hp, h₁ (deriv (deriv c) 0)] at h₃
  rw [hp] at h₄
  linear_combination h₃ - dir n F p * h₄

end Submission.Lib.CliffordJacobi
