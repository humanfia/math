import Mathlib

/-!
# One-variable calculus for `unique_on_overlap`

* `deriv_deriv_nonpos_of_isLocalMax`: the second-order necessary condition at a local maximum
  (with `deriv` junk values allowed).
* `integral_deriv_of_isMaxOn`: for a `C²` function `g τ r` on a box, if
  `r ↦ ∫ τ in s..t, g τ r` is maximal at `r = 0`, then `∫ ∂ᵣg(τ,0) = 0` and `∫ ∂ᵣ²g(τ,0) ≤ 0`.
* `continuousOn_deriv_slice`: the slices `τ ↦ ∂ᵣg(τ,0)`, `τ ↦ ∂ᵣ²g(τ,0)` are continuous.
-/

open Set Filter Topology MeasureTheory

namespace Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

/-- Second-order necessary condition at a local maximum. No differentiability is assumed:
if `deriv (deriv F) x₀ > 0` the second derivative test makes `x₀` also a local minimum, so `F`
is locally constant and `deriv (deriv F) x₀ = 0`. -/
theorem deriv_deriv_nonpos_of_isLocalMax {F : ℝ → ℝ} {x₀ : ℝ} (h : IsLocalMax F x₀)
    (hc : ContinuousAt F x₀) : deriv (deriv F) x₀ ≤ 0 := by
  by_contra hpos
  have hmin : IsLocalMin F x₀ :=
    isLocalMin_of_deriv_deriv_pos (not_le.mp hpos) h.deriv_eq_zero hc
  have hconst : F =ᶠ[𝓝 x₀] fun _ => F x₀ := by
    filter_upwards [h, hmin] with y h1 h2
    exact le_antisymm h1 h2
  have h0 : deriv (deriv F) x₀ = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

/-- The `r`-derivatives of a `C²` function `g τ r` on an open box: joint continuity of
`(τ, r) ↦ ∂ᵣg(τ,r)` and `(τ, r) ↦ ∂ᵣ²g(τ,r)`, and the corresponding `HasDerivAt` facts. -/
lemma deriv_slice_of_contDiffOn {g : ℝ → ℝ → ℝ} {a b ρ : ℝ}
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ioo a b ×ˢ Ioo (-ρ) ρ)) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (g p.1) p.2) (Ioo a b ×ˢ Ioo (-ρ) ρ) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (g p.1)) p.2) (Ioo a b ×ˢ Ioo (-ρ) ρ) ∧
    (∀ p ∈ Ioo a b ×ˢ Ioo (-ρ) ρ, HasDerivAt (g p.1) (deriv (g p.1) p.2) p.2) ∧
    (∀ p ∈ Ioo a b ×ˢ Ioo (-ρ) ρ,
      HasDerivAt (deriv (g p.1)) (deriv (deriv (g p.1)) p.2) p.2) := by
  set B := Ioo a b ×ˢ Ioo (-ρ) ρ with hB_def
  have hB : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  set G := Function.uncurry g with hG_def
  set e : ℝ × ℝ := (0, 1) with he
  have hD1 : ContDiffOn ℝ 1 (fun p => fderiv ℝ G p e) B :=
    (hg.fderiv_of_isOpen hB (by norm_num)).clm_apply contDiffOn_const
  have hline : ∀ p : ℝ × ℝ, HasDerivAt (fun r : ℝ => (p.1, r)) e p.2 := fun p =>
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  -- first derivative along the slice
  have hGd : ∀ p ∈ B, HasDerivAt (g p.1) (fderiv ℝ G p e) p.2 := by
    intro p hp
    have h1 : HasFDerivAt G (fderiv ℝ G p) p :=
      (((hg.differentiableOn (by norm_num)) p hp).differentiableAt
        (hB.mem_nhds hp)).hasFDerivAt
    exact h1.comp_hasDerivAt (x := p.2) (f := fun r : ℝ => (p.1, r)) (hline p)
  -- second derivative along the slice
  have hDd : ∀ p ∈ B, HasDerivAt (fun r => fderiv ℝ G (p.1, r) e)
      (fderiv ℝ (fun p => fderiv ℝ G p e) p e) p.2 := by
    intro p hp
    have h1 : HasFDerivAt (fun p => fderiv ℝ G p e) (fderiv ℝ (fun p => fderiv ℝ G p e) p) p :=
      (((hD1.differentiableOn (by norm_num)) p hp).differentiableAt
        (hB.mem_nhds hp)).hasFDerivAt
    exact h1.comp_hasDerivAt (x := p.2) (f := fun r : ℝ => (p.1, r)) (hline p)
  have hEq1 : ∀ p ∈ B, deriv (g p.1) p.2 = fderiv ℝ G p e := fun p hp => (hGd p hp).deriv
  have hev : ∀ p ∈ B, deriv (g p.1) =ᶠ[𝓝 p.2] fun r => fderiv ℝ G (p.1, r) e := by
    intro p hp
    filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with r hr
    exact hEq1 (p.1, r) ⟨hp.1, hr⟩
  have hDd' : ∀ p ∈ B, HasDerivAt (deriv (g p.1))
      (fderiv ℝ (fun p => fderiv ℝ G p e) p e) p.2 := fun p hp =>
    (hDd p hp).congr_of_eventuallyEq (hev p hp)
  have hEq2 : ∀ p ∈ B, deriv (deriv (g p.1)) p.2 = fderiv ℝ (fun p => fderiv ℝ G p e) p e :=
    fun p hp => (hDd' p hp).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hD1.continuousOn.congr hEq1
  · exact ((hD1.continuousOn_fderiv_of_isOpen hB le_rfl).clm_apply continuousOn_const).congr hEq2
  · intro p hp
    rw [hEq1 p hp]
    exact hGd p hp
  · intro p hp
    rw [hEq2 p hp]
    exact hDd' p hp

set_option maxHeartbeats 20000000 in
/-- The slices of the first and second `r`-derivatives of a `C²` function on a box are
continuous in `τ`. -/
theorem continuousOn_deriv_slice {g : ℝ → ℝ → ℝ} {a b ρ : ℝ} (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ioo a b ×ˢ Ioo (-ρ) ρ)) :
    ContinuousOn (fun τ => deriv (g τ) 0) (Ioo a b) ∧
      ContinuousOn (fun τ => deriv (deriv (g τ)) 0) (Ioo a b) := by
  obtain ⟨hc1, hc2, -, -⟩ := deriv_slice_of_contDiffOn hg
  have hmaps : MapsTo (fun τ : ℝ => (τ, (0 : ℝ))) (Ioo a b) (Ioo a b ×ˢ Ioo (-ρ) ρ) :=
    fun τ hτ => ⟨hτ, ⟨by linarith, hρ⟩⟩
  have hcont : ContinuousOn (fun τ : ℝ => (τ, (0 : ℝ))) (Ioo a b) :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact ⟨hc1.comp hcont hmaps, hc2.comp hcont hmaps⟩

/-- Differentiation under the integral sign for a slice family `φ τ r` with jointly continuous
`φ`, `∂ᵣφ` on the box. -/
lemma hasDerivAt_integral_slice {φ φ' : ℝ → ℝ → ℝ} {a b s t ρ : ℝ} (has : a < s)
    (hst : s ≤ t) (htb : t < b)
    (hφ : ContinuousOn (fun p : ℝ × ℝ => φ p.1 p.2) (Ioo a b ×ˢ Ioo (-ρ) ρ))
    (hφ' : ContinuousOn (fun p : ℝ × ℝ => φ' p.1 p.2) (Ioo a b ×ˢ Ioo (-ρ) ρ))
    (hd : ∀ p ∈ Ioo a b ×ˢ Ioo (-ρ) ρ, HasDerivAt (φ p.1) (φ' p.1 p.2) p.2)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (-(ρ / 2)) (ρ / 2)) :
    HasDerivAt (fun r => ∫ τ in s..t, φ τ r) (∫ τ in s..t, φ' τ r₀) r₀ := by
  have hρ : 0 < ρ := by linarith [hr₀.1, hr₀.2]
  set B := Ioo a b ×ˢ Ioo (-ρ) ρ with hB_def
  set K := Icc s t ×ˢ Icc (-(ρ / 2)) (ρ / 2) with hK_def
  have hKB : K ⊆ B := by
    rintro ⟨τ, r⟩ ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hφ'.mono hKB)
  have hIoc : Set.uIoc s t ⊆ Icc s t := by
    rw [uIoc_of_le hst]
    exact Ioc_subset_Icc_self
  have hslice : ∀ f : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) B →
      ∀ r ∈ Ioo (-ρ) ρ, ContinuousOn (fun τ => f τ r) (Icc s t) := by
    intro f hf r hr
    refine hf.comp (continuous_id.prodMk continuous_const).continuousOn ?_
    intro τ hτ
    exact ⟨⟨lt_of_lt_of_le has hτ.1, lt_of_le_of_lt hτ.2 htb⟩, hr⟩
  have hr₀' : r₀ ∈ Ioo (-ρ) ρ := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hnhds : Ioo (-(ρ / 2)) (ρ / 2) ∈ 𝓝 r₀ := Ioo_mem_nhds hr₀.1 hr₀.2
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := s) (b := t)
    (F := fun r τ => φ τ r) (F' := fun r τ => φ' τ r) (x₀ := r₀) (bound := fun _ => C)
    hnhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_
  · exact key.2
  · filter_upwards [hnhds] with r hr
    exact ((hslice φ hφ r ⟨by linarith [hr.1], by linarith [hr.2]⟩).mono hIoc).aestronglyMeasurable
      measurableSet_uIoc
  · exact (hslice φ hφ r₀ hr₀').intervalIntegrable_of_Icc hst
  · exact ((hslice φ' hφ' r₀ hr₀').mono hIoc).aestronglyMeasurable measurableSet_uIoc
  · refine Filter.Eventually.of_forall (fun τ hτ r hr => ?_)
    exact hC (τ, r) ⟨hIoc hτ, Ioo_subset_Icc_self hr⟩
  · refine Filter.Eventually.of_forall (fun τ hτ r hr => ?_)
    exact hd (τ, r) (hKB ⟨hIoc hτ, Ioo_subset_Icc_self hr⟩)

/-- First and second order conditions under the integral sign: if `g` is `C²` on a box
`(a,b) × (-ρ,ρ)` with `[s,t] ⊆ (a,b)`, and `r ↦ ∫ τ in s..t, g τ r` is maximal at `0` on
`(-ρ,ρ)`, then `∫ ∂ᵣg(τ,0) dτ = 0` and `∫ ∂ᵣ²g(τ,0) dτ ≤ 0`. -/
theorem integral_deriv_of_isMaxOn {g : ℝ → ℝ → ℝ} {a b s t ρ : ℝ} (has : a < s) (hst : s ≤ t)
    (htb : t < b) (hρ : 0 < ρ)
    (hg : ContDiffOn ℝ 2 (Function.uncurry g) (Ioo a b ×ˢ Ioo (-ρ) ρ))
    (hmax : ∀ r ∈ Ioo (-ρ) ρ, ∫ τ in s..t, g τ r ≤ ∫ τ in s..t, g τ 0) :
    (∫ τ in s..t, deriv (g τ) 0) = 0 ∧ (∫ τ in s..t, deriv (deriv (g τ)) 0) ≤ 0 := by
  obtain ⟨hc1, hc2, hd1, hd2⟩ := deriv_slice_of_contDiffOn hg
  have hc0 : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ioo a b ×ˢ Ioo (-ρ) ρ) :=
    hg.continuousOn
  set F := fun r => ∫ τ in s..t, g τ r with hF
  have hmem : (0 : ℝ) ∈ Ioo (-(ρ / 2)) (ρ / 2) := ⟨by linarith, by linarith⟩
  have hF1 : ∀ r ∈ Ioo (-(ρ / 2)) (ρ / 2), HasDerivAt F (∫ τ in s..t, deriv (g τ) r) r :=
    fun r hr => hasDerivAt_integral_slice has hst htb hc0 hc1 hd1 hr
  have hF2 : HasDerivAt (fun r => ∫ τ in s..t, deriv (g τ) r)
      (∫ τ in s..t, deriv (deriv (g τ)) 0) 0 :=
    hasDerivAt_integral_slice has hst htb hc1 hc2 hd2 hmem
  have hloc : IsLocalMax F 0 := by
    have : Ioo (-ρ) ρ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hρ
    filter_upwards [this] with r hr
    exact hmax r hr
  have hcont : ContinuousAt F 0 := (hF1 0 hmem).continuousAt
  have hD1 : deriv F 0 = ∫ τ in s..t, deriv (g τ) 0 := (hF1 0 hmem).deriv
  have hev : deriv F =ᶠ[𝓝 0] fun r => ∫ τ in s..t, deriv (g τ) r := by
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with r hr
    exact (hF1 r hr).deriv
  have hD2 : deriv (deriv F) 0 = ∫ τ in s..t, deriv (deriv (g τ)) 0 := by
    rw [hev.deriv_eq]
    exact hF2.deriv
  refine ⟨?_, ?_⟩
  · rw [← hD1]
    exact hloc.deriv_eq_zero
  · rw [← hD2]
    exact deriv_deriv_nonpos_of_isLocalMax hloc hcont

end Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
