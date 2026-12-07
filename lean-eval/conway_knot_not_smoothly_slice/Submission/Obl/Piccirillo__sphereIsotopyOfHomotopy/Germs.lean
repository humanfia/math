import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Isotopy

/-! Transfer a compactified isotopy across a coordinate change defined only near one point. -/

noncomputable section

open Set Filter Topology
open scoped OnePoint NNReal

namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

local notation "P" => OnePoint ℂ

theorem compactified_conjugate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f : X ≃ₜ X} (hf : Isotopic f.onePointCongr (Homeomorph.refl _)) :
    Isotopic ((e.symm.trans f).trans e).onePointCongr (Homeomorph.refl _) := by
  rw [compactify_trans, compactify_trans]
  exact isotopic_conjugate e.onePointCongr hf

/-- Blow up the germ at zero by conjugating with scalar dilation. -/
private def magnify (f : ℂ ≃ₜ ℂ) (t : unitInterval) : ℂ ≃ₜ ℂ :=
  if ht : (t : ℝ) = 0 then Homeomorph.refl ℂ else
    let e : ℂ ≃ₜ ℂ := Homeomorph.smulOfNeZero (t : ℝ) ht
    (e.trans f).trans e.symm

private theorem magnify_pos (f : ℂ ≃ₜ ℂ) {t : unitInterval} (ht : (t : ℝ) ≠ 0) (z : ℂ) :
    magnify f t z = (t : ℝ)⁻¹ • f ((t : ℝ) • z) := by
  simp only [magnify, ht, dite_false]
  rfl

private theorem continuous_magnify (f : ℂ ≃ₜ ℂ) (hf : ⇑f =ᶠ[𝓝 0] id) :
    Continuous (fun p : unitInterval × ℂ => magnify f p.1 p.2) := by
  have ht : Continuous (fun p : unitInterval × ℂ => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun p : unitInterval × ℂ => (p.1 : ℝ) • p.2) :=
    ht.smul continuous_snd
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, z⟩
  by_cases h0 : (t : ℝ) = 0
  · have hlim : Tendsto (fun p : unitInterval × ℂ => (p.1 : ℝ) • p.2) (𝓝 (t,z)) (𝓝 0) := by
      simpa only [h0, zero_smul] using hd.tendsto (t,z)
    apply continuous_snd.continuousAt.congr_of_eventuallyEq
    filter_upwards [hlim.eventually hf] with p hp
    by_cases h : (p.1 : ℝ) = 0
    · simp [magnify, h]
    · rw [magnify_pos f h, hp]
      exact inv_smul_smul₀ h _
  · apply (((ht.continuousAt.inv₀ h0).smul (f.continuous.comp hd).continuousAt)).congr_of_eventuallyEq
    filter_upwards [(isOpen_ne.preimage ht).mem_nhds h0] with p hp
    exact magnify_pos f hp p.2

private theorem compactified_fix_zero_germ (f : ℂ ≃ₜ ℂ) (hf : ⇑f =ᶠ[𝓝 0] id) :
    Isotopic f.onePointCongr (Homeomorph.refl P) := by
  have hfi : ⇑f.symm =ᶠ[𝓝 0] id := by
    filter_upwards [hf] with z hz
    exact f.symm_apply_eq.mpr hz.symm
  have hinv (t : unitInterval) : (magnify f t).symm = magnify f.symm t := by
    by_cases ht : (t : ℝ) = 0
    · simp [magnify, ht]
    · simp only [magnify, ht, dite_false]
      rfl
  have h := compactify_isotopy (magnify f) (continuous_magnify f hf)
    (by simpa only [hinv] using continuous_magnify f.symm hfi)
  have h₀ : magnify f 0 = Homeomorph.refl ℂ := by simp [magnify]
  have h₁ : magnify f 1 = f := Homeomorph.ext (fun z => by
    rw [magnify_pos f (by norm_num : ((1 : unitInterval) : ℝ) ≠ 0)]
    simp)
  rw [h₀, h₁, compactify_refl] at h
  exact h.symm

/-- Agreement near one point suffices to transfer isotopy between compactified plane maps. -/
theorem compactified_isotopic_of_germ (f g : ℂ ≃ₜ ℂ) {a : ℂ} (hfg : ⇑f =ᶠ[𝓝 a] g) :
    Isotopic f.onePointCongr g.onePointCongr := by
  let T := Homeomorph.addRight a
  let k := (T.trans (f.trans g.symm)).trans T.symm
  have hT : Tendsto T (𝓝 0) (𝓝 a) := by simpa [T] using T.continuous.tendsto 0
  have hk : ⇑k =ᶠ[𝓝 0] id := by
    filter_upwards [hT.eventually hfg] with z hz
    change T.symm (g.symm (f (T z))) = z
    rw [hz, g.symm_apply_apply, T.symm_apply_apply]
  have h := compactified_conjugate T (compactified_fix_zero_germ k hk)
  have heq : (T.symm.trans k).trans T = f.trans g.symm := by
    ext z
    simp [k]
  rw [heq] at h
  have h' := isotopic_comp h (isotopic_refl g.onePointCongr)
  rw [← compactify_trans,
    show (f.trans g.symm).trans g = f from Homeomorph.ext (fun z => g.apply_symm_apply _)] at h'
  exact h'

/-- The exponential chart near zero extends to a global plane homeomorphism. -/
private theorem exponential_germ : ∃ e : ℂ ≃ₜ ℂ, ⇑e =ᶠ[𝓝 0] Complex.exp := by
  let L := ContinuousLinearEquiv.refl ℝ ℂ
  have hd : HasStrictFDerivAt Complex.exp (L : ℂ →L[ℝ] ℂ) 0 := by
    convert Complex.hasStrictFDerivAt_exp_real 0 using 1
    ext w
    simp [L]
  let K := lipschitzExtensionConstant ℂ
  have hK : 0 < K := lipschitzExtensionConstant_pos _
  let c := (2 * K)⁻¹
  have hc : 0 < c := inv_pos.mpr (mul_pos (by norm_num) hK)
  obtain ⟨S, hS, h⟩ := hd.approximates_deriv_on_nhds (.inr hc)
  have hsmall : K * c < ‖(L.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change K * (2 * K)⁻¹ < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id, inv_one, mul_inv, ← mul_assoc, mul_comm K,
      mul_assoc, mul_inv_cancel₀ hK.ne', mul_one]
    norm_num
  obtain ⟨e, he⟩ := h.exists_homeomorph_extension (.inr hsmall)
  exact ⟨e, Filter.mem_of_superset hS (fun z hz => (he hz).symm)⟩

/-- The lift and the original map have the same compactified isotopy class up to conjugacy. -/
theorem isotopic_of_exponential_lift (f F : ℂ ≃ₜ ℂ) (h₀ : F 0 = 0)
    (hF : ∀ w, (F w).exp = f w.exp)
    (hi : Isotopic F.onePointCongr (Homeomorph.refl P)) :
    Isotopic f.onePointCongr (Homeomorph.refl P) := by
  obtain ⟨e, he⟩ := exponential_germ
  have hF₀ : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [h₀] using F.continuous.tendsto 0
  have hG : ⇑((e.symm.trans F).trans e) =ᶠ[𝓝 (e 0)] f := by
    rw [← e.map_nhds_eq, Filter.eventuallyEq_map]
    filter_upwards [he, hF₀.eventually he] with w hw hFw
    change e (F (e.symm (e w))) = f (e w)
    rw [e.symm_apply_apply, hFw, hw, hF]
  exact (compactified_isotopic_of_germ _ _ hG.symm).trans (compactified_conjugate e hi)

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
