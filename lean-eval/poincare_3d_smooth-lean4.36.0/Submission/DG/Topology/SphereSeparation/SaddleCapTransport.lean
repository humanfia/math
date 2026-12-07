-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PlanarJordan/SaddleCapSides.lean, DifferentialGeometry/Topology/Morse/RegularLevel/LocalTransport.lean, DifferentialGeometry/Topology/Morse/RegularLevel/SaddleTransport.lean, DifferentialGeometry/Topology/SphereSeparation/SaddleCapTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.External.Schoenflies.Subarc
import Submission.DG.Topology.PlanarJordan.RegularCurve
import Submission.DG.Topology.Morse.NormalForm.Saddle
import Submission.DG.Topology.PlanarJordan.Regions
import Submission.DG.Topology.Connected.ComponentIn
import Submission.DG.Topology.Connected.Frontier
import Submission.DG.Topology.Morse.RegularLevel.RelativeVectorField
import Submission.DG.Topology.Diffeomorph.Flow
import Submission.DG.Topology.Embedding.AmbientIsotopy
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Topology.Morse.NormalForm.SaddleField
import Submission.DG.Analysis.ODE.IntegralCurveNaturality
import Submission.DG.Topology.Morse.RegularLevel.CriticalSeparation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/SaddleCapSides.lean ======
section


open Set Schoenflies
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.PlanarJordan

private theorem mem_closure_outside_inter_of_continuous_chord
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsSeparating C)
    {γ : ℝ → Schoenflies.Plane} (hγ : ContinuousOn γ (Icc 0 1))
    (hend : γ 1 ∈ Schoenflies.outside C)
    (havoid : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ C)
    {W : Set Schoenflies.Plane} (hW : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ W) :
    γ 0 ∈ closure (Schoenflies.outside C ∩ W) := by
  have hsub : MapsTo γ (Ioc (0 : ℝ) 1) Cᶜ := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | ht1
    · exact hend.1
    · exact havoid t ⟨ht.1, ht1⟩
  have h := hγ.mem_closure_connectedComponentIn_inter zero_lt_one hsub hW
  rwa [hC.connectedComponentIn_eq_outside hend] at h


private theorem mem_closure_outside_saddle_sublevel_of_vertical_chord
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsSeparating C)
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) {u v s c a : ℝ}
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hv : v ≠ 0)
    (hlevel : c + (1 - u ^ 2) * (v ^ 2 + 2 * s) / 2 = a)
    (hcurve : ∀ y ∈ Icc (-|v|) |v|, B (u, y) ∈ C →
      c + (1 - u ^ 2) * (y ^ 2 + 2 * s) / 2 = a)
    (hopp : B (u, -v) ∉ closure (Schoenflies.inside C)) :
    B (u, v) ∈ closure (Schoenflies.outside C ∩
      {p | c + (1 - (B.symm p).1 ^ 2) * ((B.symm p).2 ^ 2 + 2 * s) / 2 < a}) := by
  let γ : ℝ → Schoenflies.Plane := fun t => B (u, (1 - 2 * t) * v)
  have hγ : Continuous γ := B.continuous.comp
    (continuous_const.prodMk ((continuous_const.sub (continuous_const.mul continuous_id)).mul
      continuous_const))
  have hγ0 : γ 0 = B (u, v) := by simp [γ]
  have hγ1 : γ 1 = B (u, -v) := by norm_num [γ]
  have hden : 0 < 1 - u ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0 < u + 1)]
  have hstrict (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      c + (1 - u ^ 2) * (((1 - 2 * t) * v) ^ 2 + 2 * s) / 2 < a := by
    have hcoeff : (1 - 2 * t) ^ 2 < 1 := by
      nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
    have hsq : ((1 - 2 * t) * v) ^ 2 < v ^ 2 := by
      rw [mul_pow]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hcoeff (sq_pos_of_ne_zero hv)
    have hh := mul_lt_mul_of_pos_left (add_lt_add_right hsq (2 * s)) hden
    linarith
  have hbound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : (1 - 2 * t) * v ∈ Icc (-|v|) |v| := by
    apply abs_le.mp
    rw [abs_mul]
    have hcoeff : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoeff (abs_nonneg v)
  rw [← hγ0]
  apply mem_closure_outside_inter_of_continuous_chord hC hγ.continuousOn
  · rw [hγ1, hC.outside_eq_compl_closure_inside]
    exact hopp
  · intro t ht hmem
    exact (hstrict t ht).ne (hcurve _ (hbound t ht) hmem)
  · intro t ht
    change c + (1 - (B.symm (B (u, (1 - 2 * t) * v))).1 ^ 2) *
      ((B.symm (B (u, (1 - 2 * t) * v))).2 ^ 2 + 2 * s) / 2 < a
    rw [B.symm_apply_apply]
    exact hstrict t ht


private theorem mem_closure_outside_saddle_sublevel_of_saddleBandLevelCurve
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsSeparating C)
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) {s τ σ u c R : ℝ}
    (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1) (hu : u ∈ Ioo (-1 : ℝ) 1)
    (hR : |(saddleBandLevelCurve s τ σ u).2| ≤ R)
    (hcurve : ∀ y ∈ Icc (-R) R, B (u, y) ∈ C →
      c + (1 - u ^ 2) * (y ^ 2 + 2 * s) / 2 = c + s + τ)
    (hopp : B (saddleBandLevelCurve s τ (-σ) u) ∉ closure (Schoenflies.inside C)) :
    B (saddleBandLevelCurve s τ σ u) ∈ closure (Schoenflies.outside C ∩
      {p | c + (1 - (B.symm p).1 ^ 2) * ((B.symm p).2 ^ 2 + 2 * s) / 2 < c + s + τ}) := by
  have hσne : σ ≠ 0 := by intro hz; rw [hz] at hσ; norm_num at hσ
  have hv := right_ne_zero_of_mul (saddleBandLevelCurve_regular hs hτ hσne hu)
  apply mem_closure_outside_saddle_sublevel_of_vertical_chord hC B hu hv
    (saddleBandLevelCurve_height hs hτ hσ hu c)
  · intro y hy
    exact hcurve y ⟨by linarith [hy.1], hy.2.trans hR⟩
  · simpa only [saddleBandLevelCurve, neg_mul] using hopp


private theorem fderiv_comp_inverse_ne_zero
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (c s a : ℝ) {z : ℝ × ℝ}
    (hz : (1 - z.1 ^ 2) * z.2 ≠ 0) :
    fderiv ℝ (fun x : Plane => c + (1 - (B.symm x).1 ^ 2) *
      ((B.symm x).2 ^ 2 + 2 * s) / 2 - a) (B z) ≠ 0 := by
  let q : ℝ × ℝ → ℝ := fun z => c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - a
  let f : Plane → ℝ := fun x => q (B.symm x)
  change fderiv ℝ f (B z) ≠ 0
  have hq : ContDiff ℝ ∞ q := by fun_prop
  have hf : ContDiff ℝ ∞ f := hq.comp B.symm.contDiff
  have heq : f ∘ B = q := by funext z; simp [f]
  have hd := fderiv_comp z (hf.differentiable (by simp) (B z))
    (B.contDiff.differentiable (by simp) z)
  rw [heq] at hd
  intro hzero
  rw [hzero, ContinuousLinearMap.zero_comp] at hd
  apply hz
  have happly := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) hd
  simpa only [q, fderiv_sub_const, fderiv_saddle_band_apply_vertical, zero_apply] using happly

private theorem eq_saddleBandLevelCurve_of_height
    {s τ σ c : ℝ} (hσ : σ ^ 2 = 1)
    {z : ℝ × ℝ} (hz : z.1 ∈ Ioo (-1 : ℝ) 1) (hzsign : 0 < σ * z.2)
    (hheight : c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ) :
    z = saddleBandLevelCurve s τ σ z.1 := by
  have hden : 0 < 1 - z.1 ^ 2 := by nlinarith [hz.1, hz.2]
  have hsq : z.2 ^ 2 = 2 * (τ + s * z.1 ^ 2) / (1 - z.1 ^ 2) := by
    apply (eq_div_iff hden.ne').mpr
    nlinarith [hheight]
  apply Prod.ext
  · rfl
  change z.2 = σ * Real.sqrt (2 * (τ + s * z.1 ^ 2) / (1 - z.1 ^ 2))
  rw [← hsq, Real.sqrt_sq_eq_abs]
  rcases sq_eq_one_iff.mp hσ with rfl | rfl
  · simp only [one_mul, abs_of_pos (by simpa using hzsign)]
  · have hzneg : z.2 < 0 := by simpa only [neg_one_mul, neg_pos] using hzsign
    rw [abs_of_neg hzneg]
    ring


private theorem exists_open_side_neighborhood_of_saddleBandLevelCurve_of_mem_closure
    {C : Set Plane} (hC : IsSeparating C) (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    {s τ σ c k : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1) (hk : k < 1)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hcurve : saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ U)
    (hselected : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ C)
    (hlevel : ∀ z ∈ U, B z ∈ C →
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ)
    (houtside : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈
      closure (outside C ∩ {x | c + (1 - (B.symm x).1 ^ 2) *
        ((B.symm x).2 ^ 2 + 2 * s) / 2 < c + s + τ})) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V ∧ V ⊆ U ∧
      (∀ z ∈ V, B z ∈ inside C ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
      (∀ z ∈ V, B z ∈ closure (inside C) ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) := by
  classical
  let f : Plane → ℝ := fun x => c + (1 - (B.symm x).1 ^ 2) *
    ((B.symm x).2 ^ 2 + 2 * s) / 2 - (c + s + τ)
  let W : Set (ℝ × ℝ) := U ∩ {z | z.1 ∈ Ioo (-k) k ∧ 0 < σ * z.2}
  have hW : IsOpen W := hU.inter (((isOpen_Ioo (a := -k) (b := k)).preimage continuous_fst).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_const (y := σ)).mul continuous_snd)))
  have hBW : IsOpen (B '' W) := B.toHomeomorph.isOpenMap _ hW
  have hinterval : Ioo (-k) k ⊆ Ioo (-1 : ℝ) 1 :=
    fun u hu => ⟨by linarith [hu.1], hu.2.trans hk⟩
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have hmem (u : ℝ) (hu : u ∈ Ioo (-k) k) : saddleBandLevelCurve s τ σ u ∈ W := by
    refine ⟨hcurve ⟨u, hu, rfl⟩, hu, ?_⟩
    change 0 < σ * (σ * Real.sqrt (2 * (τ + s * u ^ 2) / (1 - u ^ 2)))
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
    apply Real.sqrt_pos.mpr
    exact div_pos (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg hτ (mul_nonneg hs (sq_nonneg u))))
      (by have := hinterval hu; nlinarith [this.1, this.2])
  have hf : ContDiff ℝ ∞ f := by
    have hB := B.symm.contDiff
    dsimp [f]
    fun_prop
  have hzero : ∀ x ∈ B '' W, x ∈ C ↔ f x = 0 := by
    rintro x ⟨z, hz, rfl⟩
    simp only [f, B.symm_apply_apply]
    constructor
    · intro h
      exact sub_eq_zero.mpr (hlevel z hz.1 h)
    · intro h
      have heq := eq_saddleBandLevelCurve_of_height hσ (hinterval hz.2.1) hz.2.2
        (sub_eq_zero.mp h)
      rw [heq]
      exact hselected z.1 hz.2.1
  have hlocal (u : Ioo (-k) k) :
      ∃ N : Set Plane, IsOpen N ∧ B (saddleBandLevelCurve s τ σ u) ∈ N ∧
        N ⊆ B '' W ∧ (∀ x ∈ N, fderiv ℝ f x ≠ 0) ∧
        (∀ x ∈ N, x ∈ inside C ↔ 0 < f x) ∧
        (∀ x ∈ N, x ∈ closure (inside C) ↔ 0 ≤ f x) := by
    apply exists_neighborhood_inside_iff_pos_of_regular_defining_function hC hBW
      (hselected u u.property) ⟨_, hmem u u.property, rfl⟩ hf.contDiffOn hzero
    · exact fderiv_comp_inverse_ne_zero B c s (c + s + τ)
        (saddleBandLevelCurve_regular hs hτ hσne (hinterval u.property))
    · simpa only [f, sub_neg] using houtside u u.property
  choose N hNo hNmem hNW hNreg hNin hNcl using hlocal
  let V := B ⁻¹' ⋃ u, N u
  have hVU : V ⊆ U := by
    intro z hz
    obtain ⟨u, hu⟩ := mem_iUnion.mp hz
    obtain ⟨w, hw, heq⟩ := hNW u hu
    have hwz := B.injective heq
    exact hwz ▸ hw.1
  refine ⟨V, (isOpen_iUnion hNo).preimage B.continuous, ?_, hVU, ?_, ?_⟩
  · rintro z ⟨u, hu, rfl⟩
    exact mem_iUnion.mpr ⟨⟨u, hu⟩, hNmem ⟨u, hu⟩⟩
  · intro z hz
    obtain ⟨u, hu⟩ := mem_iUnion.mp hz
    simpa only [f, B.symm_apply_apply, sub_pos] using hNin u (B z) hu
  · intro z hz
    obtain ⟨u, hu⟩ := mem_iUnion.mp hz
    simpa only [f, B.symm_apply_apply, sub_nonneg] using hNcl u (B z) hu


private theorem exists_open_side_neighborhood_of_saddleBandLevelCurve_local
    {C : Set Plane} (hC : IsSeparating C) (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    {s τ σ c k R : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1) (hk : k < 1)
    (hR : ∀ u ∈ Ioo (-k) k, |(saddleBandLevelCurve s τ σ u).2| < R)
    (hselected : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ C)
    (hopp : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ (-σ) u) ∉ closure (inside C))
    (hlevel : ∀ z ∈ Icc (-k) k ×ˢ Icc (-R) R, B z ∈ C →
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V ∧
      V ⊆ Ioo (-k) k ×ˢ Ioo (-R) R ∧
      (∀ z ∈ V, B z ∈ inside C ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
      (∀ z ∈ V, B z ∈ closure (inside C) ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) := by
  apply exists_open_side_neighborhood_of_saddleBandLevelCurve_of_mem_closure hC B hs hτ hσ hk
    (isOpen_Ioo.prod isOpen_Ioo)
  · rintro z ⟨u, hu, rfl⟩
    exact ⟨hu, abs_lt.mp (hR u hu)⟩
  · exact hselected
  · intro z hz
    exact hlevel z ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.1.le, hz.2.2.le⟩
  · intro u hu
    apply mem_closure_outside_saddle_sublevel_of_saddleBandLevelCurve hC B.toHomeomorph
      hs hτ hσ ⟨by linarith [hu.1], hu.2.trans hk⟩ (hR u hu).le
    · intro y hy
      exact hlevel (u, y) ⟨⟨hu.1.le, hu.2.le⟩, hy⟩
    · exact hopp u hu

theorem mem_inside_and_closure_inside_iff_of_saddleBandLevelCurve
    {C : Set Plane} (hC : IsSeparating C) (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    {s τ σ c k R : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1) (hk : k < 1)
    (hR : ∀ u ∈ Ioo (-k) k, |(saddleBandLevelCurve s τ σ u).2| < R)
    (hselected : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ C)
    (hopp : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ (-σ) u) ∉ closure (inside C))
    (hlevel : ∀ z ∈ Icc (-k) k ×ˢ Icc (-R) R, B z ∈ C →
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ)
    {z : ℝ × ℝ} (hz : z ∈ Ioo (-k) k ×ˢ Ioo (-R) R) :
    (B z ∈ inside C ↔
      c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
    (B z ∈ closure (inside C) ↔
      c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) := by
  obtain ⟨V, hV, hcurveV, _, hVin, _⟩ :=
    exists_open_side_neighborhood_of_saddleBandLevelCurve_local hC B hs hτ hσ hk
      hR hselected hopp hlevel
  let u := z.1
  let ρ := Real.sqrt (2 * (τ + s * u ^ 2) / (1 - u ^ 2))
  let γ₀ : ℝ → ℝ × ℝ := fun t => (u, σ * t)
  let γ : ℝ → Plane := B ∘ γ₀
  have hu : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1.1], hz.1.2.trans hk⟩
  have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hρ : 0 < ρ := Real.sqrt_pos.mpr
    (div_pos (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg hτ (mul_nonneg hs (sq_nonneg u)))) hden)
  have hσabs : |σ| = 1 := by
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> norm_num
  have hsquare (t : ℝ) : (σ * t) ^ 2 = t ^ 2 := by rw [mul_pow, hσ, one_mul]
  have hρR : ρ < R := by
    have h := hR u hz.1
    change |σ * ρ| < R at h
    rwa [abs_mul, hσabs, one_mul, abs_of_pos hρ] at h
  have hRpos : 0 < R := hρ.trans hρR
  have hγ₀ : Continuous γ₀ := continuous_const.prodMk (continuous_const.mul continuous_id)
  have hγ : Continuous γ := B.continuous.comp hγ₀
  have hroot : c + (1 - u ^ 2) * (ρ ^ 2 + 2 * s) / 2 = c + s + τ := by
    have h := saddleBandLevelCurve_height hs hτ hσ hu c
    simpa only [saddleBandLevelCurve, hsquare] using h
  have hγroot : γ ρ ∈ C := hselected u hz.1
  have hγopp : γ (-ρ) ∈ outside C := by
    rw [hC.outside_eq_compl_closure_inside]
    change B (u, σ * (-ρ)) ∉ closure (inside C)
    simpa only [saddleBandLevelCurve, mul_neg, neg_mul, ρ] using hopp u hz.1
  have hcoord {t : ℝ} (ht : t ∈ Ioo (-R) R) : σ * t ∈ Ioo (-R) R := by
    apply abs_lt.mp
    rw [abs_mul, hσabs, one_mul]
    exact abs_lt.mpr ht
  have hcross {t : ℝ} (ht : t ∈ Ioo (-R) R) : γ t ∈ C ↔ t = ρ := by
    constructor
    · intro htC
      have ht' := hcoord ht
      have hh := hlevel (u, σ * t) ⟨⟨hz.1.1.le, hz.1.2.le⟩, ht'.1.le, ht'.2.le⟩ htC
      simp only [hsquare] at hh
      have hsq : t ^ 2 = ρ ^ 2 := by nlinarith [hden]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
      · exact heq
      · exact False.elim (hγopp.1 (heq ▸ htC))
    · rintro rfl
      exact hγroot
  have hlow : γ '' Ioo (-R) ρ ⊆ outside C := by
    have h := (isPreconnected_Ioo.image γ hγ.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem γ (show -ρ ∈ Ioo (-R) ρ from ⟨by linarith, by linarith⟩))
      (F := Cᶜ) ?_
    · rwa [hC.connectedComponentIn_eq_outside hγopp] at h
    · rintro _ ⟨t, ht, rfl⟩ hCmem
      exact ht.2.ne ((hcross ⟨ht.1, ht.2.trans hρR⟩).mp hCmem)
  have hseed : ∃ t ∈ Ioo ρ R, γ t ∈ inside C := by
    have hc : γ₀ ρ ∈ closure (γ₀ '' Ioo ρ R) :=
      hγ₀.continuousAt.continuousWithinAt.mem_closure_image (by
        rw [closure_Ioo hρR.ne]
        exact ⟨le_rfl, hρR.le⟩)
    obtain ⟨w, hwV, t, ht, rfl⟩ := mem_closure_iff.mp hc V hV (hcurveV ⟨u, hz.1, rfl⟩)
    refine ⟨t, ht, (hVin _ hwV).mpr ?_⟩
    change c + s + τ < c + (1 - u ^ 2) * ((σ * t) ^ 2 + 2 * s) / 2
    rw [hsquare]
    have hsq : ρ ^ 2 < t ^ 2 := by nlinarith [ht.1]
    nlinarith [mul_pos hden (sub_pos.mpr hsq)]
  have hhigh : γ '' Ioo ρ R ⊆ inside C := by
    obtain ⟨t, ht, htC⟩ := hseed
    have h := (isPreconnected_Ioo.image γ hγ.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem γ ht) (F := Cᶜ) ?_
    · rwa [hC.connectedComponentIn_eq_inside htC] at h
    · rintro _ ⟨w, hw, rfl⟩ hCmem
      have hwR : w ∈ Ioo (-R) R := ⟨by linarith [hw.1], hw.2⟩
      exact hw.1.ne' ((hcross hwR).mp hCmem)
  let w := σ * z.2
  have hw : w ∈ Ioo (-R) R := hcoord hz.2
  have hγw : γ w = B z := by
    change B (u, σ * (σ * z.2)) = B z
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
  have hin : B z ∈ inside C ↔ ρ < w := by
    rw [← hγw]
    constructor
    · intro h
      rcases lt_trichotomy w ρ with hlt | heq | hgt
      · exact False.elim (disjoint_left.mp disjoint_inside_outside h
          (hlow ⟨w, ⟨hw.1, hlt⟩, rfl⟩))
      · exact False.elim (h.1 ((hcross hw).mpr heq))
      · exact hgt
    · intro h
      exact hhigh ⟨w, ⟨h, hw.2⟩, rfl⟩
  have hclosed : B z ∈ closure (inside C) ↔ ρ ≤ w := by
    rw [(IsRegionOf.inside C).closure_eq hC, mem_union, hin, ← hγw, hcross hw]
    constructor
    · rintro (h | h)
      · exact h.le
      · exact h.symm.le
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
  have hdiff : c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s + τ) =
      (1 - u ^ 2) * (w ^ 2 - ρ ^ 2) / 2 := by
    dsimp [w]
    rw [hsquare]
    dsimp [u] at hroot ⊢
    nlinarith [hroot]
  rw [hin, hclosed]
  constructor
  · constructor
    · intro h
      have hsq : ρ ^ 2 < w ^ 2 := by nlinarith
      exact ⟨by nlinarith [mul_pos hden (sub_pos.mpr hsq)], hρ.trans h⟩
    · rintro ⟨hheight, hsign⟩
      by_contra h
      have hsq : w ^ 2 ≤ ρ ^ 2 := by
        have hwρ : w ≤ ρ := le_of_not_gt h
        change 0 < w at hsign
        nlinarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hden.le (sub_nonpos.mpr hsq)]
  · constructor
    · intro h
      have hsq : ρ ^ 2 ≤ w ^ 2 := by nlinarith
      exact ⟨by nlinarith [mul_nonneg hden.le (sub_nonneg.mpr hsq)], hρ.trans_le h⟩
    · rintro ⟨hheight, hsign⟩
      by_contra h
      have hsq : w ^ 2 < ρ ^ 2 := by
        have hwρ : w < ρ := lt_of_not_ge h
        change 0 < w at hsign
        nlinarith
      nlinarith [mul_neg_of_pos_of_neg hden (sub_neg.mpr hsq)]

theorem exists_open_side_neighborhood_of_saddleBandLevelCurve
    {C : Set Plane} (hC : IsSeparating C) (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    {s τ σ c k R : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1) (hk : k < 1)
    (hR : ∀ u ∈ Ioo (-k) k, |(saddleBandLevelCurve s τ σ u).2| < R)
    (hselected : ∀ u ∈ Ioo (-k) k, B (saddleBandLevelCurve s τ σ u) ∈ C)
    (hopp : ∀ u ∈ Ioo (-k) k,
      B (saddleBandLevelCurve s τ (-σ) u) ∉ closure (inside C))
    (hlevel : ∀ z ∈ Icc (-k) k ×ˢ Icc (-R) R, B z ∈ C →
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V ∧
      V ⊆ Ioo (-k) k ×ˢ Ioo (-R) R ∧
      (∀ z ∈ V, B z ∈ inside C ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
      (∀ z ∈ V, B z ∈ closure (inside C) ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) := by
  let V := (Ioo (-k) k ×ˢ Ioo (-R) R) ∩ {z : ℝ × ℝ | 0 < σ * z.2}
  refine ⟨V, (isOpen_Ioo.prod isOpen_Ioo).inter
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd)), ?_, inter_subset_left,
    ?_, ?_⟩
  · rintro z ⟨u, hu, rfl⟩
    refine ⟨⟨hu, abs_lt.mp (hR u hu)⟩, ?_⟩
    change 0 < σ * (σ * Real.sqrt (2 * (τ + s * u ^ 2) / (1 - u ^ 2)))
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
    apply Real.sqrt_pos.mpr
    have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans hk⟩
    exact div_pos (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg hτ (mul_nonneg hs (sq_nonneg u))))
      (by nlinarith [hu'.1, hu'.2])
  · intro z hz
    exact (mem_inside_and_closure_inside_iff_of_saddleBandLevelCurve
      hC B hs hτ hσ hk hR hselected hopp hlevel hz.1).1.trans (and_iff_left hz.2)
  · intro z hz
    exact (mem_inside_and_closure_inside_iff_of_saddleBandLevelCurve
      hC B hs hτ hσ hk hR hselected hopp hlevel hz.1).2.trans (and_iff_left hz.2)

open Metric in
theorem eq_saddleBandLevelCurve_of_mem_image_sphere
    (B : ℝ × ℝ → Plane) (G : Plane ≃ₜ Plane)
    {s τ σ c k R r : ℝ} (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hside : ∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
      (B z ∈ interior (G '' closedBall 0 r) ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
      (B z ∈ G '' closedBall 0 r ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2))
    {z : ℝ × ℝ} (hz : z ∈ Ioo (-k) k ×ˢ Ioo (-R) R)
    (hcircle : B z ∈ G '' sphere 0 r) :
    z = saddleBandLevelCurve s τ σ z.1 := by
  have hclosed : B z ∈ G '' closedBall 0 r := image_mono sphere_subset_closedBall hcircle
  have hninter : B z ∉ interior (G '' closedBall 0 r) := by
    rw [← G.image_interior, interior_closedBall _ hr.ne']
    rintro ⟨x, hx, hxe⟩
    obtain ⟨y, hy, hye⟩ := hcircle
    have hxy := G.injective (hxe.trans hye.symm)
    subst y
    exact (mem_ball.mp hx).ne (mem_sphere.mp hy)
  have hsign := ((hside z hz).2.mp hclosed).2
  have hge := ((hside z hz).2.mp hclosed).1
  have hle : c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ c + s + τ := by
    by_contra h
    exact hninter ((hside z hz).1.mpr ⟨lt_of_not_ge h, hsign⟩)
  exact eq_saddleBandLevelCurve_of_height hσ
    ⟨by linarith [hz.1.1], hz.1.2.trans hk⟩ hsign (hle.antisymm hge)

open Metric in
theorem image_sphere_diff_saddleBandLevelCurve_subset
    (B : ℝ × ℝ → Plane) (G : Plane ≃ₜ Plane)
    {s τ σ c k R r b Q : ℝ} (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r)
    (hb : b < k) (hQ : Q < R) (J : Set ℝ)
    (hside : ∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
      (B z ∈ interior (G '' closedBall 0 r) ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
      (B z ∈ G '' closedBall 0 r ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2)) :
    (G '' sphere 0 r) \ B '' (saddleBandLevelCurve s τ σ '' J) ⊆
      (B '' (Icc (-b) b ×ˢ Icc (-Q) Q))ᶜ ∪
        B '' (saddleBandLevelCurve s τ σ '' (Icc (-b) b \ J)) := by
  intro y hy
  by_cases hbox : y ∈ B '' (Icc (-b) b ×ˢ Icc (-Q) Q)
  · right
    obtain ⟨z, hz, rfl⟩ := hbox
    have hzopen : z ∈ Ioo (-k) k ×ˢ Ioo (-R) R := by
      constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    have heq := eq_saddleBandLevelCurve_of_mem_image_sphere B G hσ hk hr hside hzopen hy.1
    have houtside : z.1 ∉ J := by
      intro hmem
      exact hy.2 ⟨z, ⟨z.1, hmem, heq.symm⟩, rfl⟩
    exact ⟨z, ⟨z.1, ⟨hz.1, houtside⟩, heq.symm⟩, rfl⟩
  · exact Or.inl hbox

theorem isArcBetween_image_saddleBandLevelCurve
    {B : (ℝ × ℝ) → Schoenflies.Plane} (hB : Continuous B) (hBi : Function.Injective B)
    {s τ h σ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hh : 0 < h) (hh1 : h < 1) :
    Schoenflies.IsArcBetween (B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h))
      (B (saddleBandLevelCurve s τ σ (-h))) (B (saddleBandLevelCurve s τ σ h)) := by
  let f := B ∘ saddleBandLevelCurve s τ σ
  have hI : Icc (-h) h ⊆ Ioo (-1 : ℝ) 1 := by
    intro u hu
    constructor <;> linarith [hu.1, hu.2]
  have hmap : MapsTo (Schoenflies.reparam (-h) h) (Icc (0 : ℝ) 1) (Icc (-h) h) := by
    simpa only [uIcc_of_le (by linarith : -h ≤ h)] using
      (Schoenflies.mapsTo_reparam (a := -h) (b := h))
  have hc : ContinuousOn (Schoenflies.subarc f (-h) h) (Icc (0 : ℝ) 1) :=
    (hB.comp_continuousOn ((contDiffOn_saddleBandLevelCurve hs hτ σ).continuousOn.mono hI)).comp
      Schoenflies.continuous_reparam.continuousOn hmap
  have hi : Function.Injective f := by
    intro u v huv
    exact congrArg Prod.fst (hBi huv)
  refine ⟨Schoenflies.subarc f (-h) h, hc,
    Schoenflies.injOn_subarc hi.injOn (by linarith), ?_,
    Schoenflies.subarc_zero, Schoenflies.subarc_one⟩
  rw [Schoenflies.subarc_image, uIcc_of_le (by linarith : -h ≤ h), image_comp]

open Metric in
theorem not_mem_image_closedBall_of_lt_saddleBandLevelCurve
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) (G : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {s t σ h R r : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hσ : σ ^ 2 = 1) (hh : h < 1)
    {Γ S : Set Schoenflies.Plane}
    (hcircle : G '' sphere 0 r =
      B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) ∪ Γ)
    (hΓ : Γ ∩ B '' (Icc (-h) h ×ˢ Icc (-R) R) ⊆
      {B (saddleBandLevelCurve s t σ (-h)), B (saddleBandLevelCurve s t σ h)})
    (hcontact : (G '' closedBall 0 r) ∩ S = G '' sphere 0 r)
    (hopposite : B '' (saddleBandLevelCurve s t (-σ) '' Icc (-h) h) ⊆ S)
    (hrectangle : saddleBandLevelCurve s t (-σ) '' Icc (-h) h ⊆
      Icc (-h) h ×ˢ Icc (-R) R)
    {z : ℝ × ℝ} (hz : z ∈ Icc (-h) h ×ˢ Icc (-R) R)
    (hzside : σ * z.2 < σ * (saddleBandLevelCurve s t σ z.1).2) :
    B z ∉ G '' closedBall 0 r := by
  let Q : Set (ℝ × ℝ) := Icc (-h) h ×ˢ Icc (-R) R
  let D : Set Schoenflies.Plane := G '' closedBall 0 r
  have hroot (u : ℝ) (hu : u ∈ Icc (-h) h) :
      0 < σ * (saddleBandLevelCurve s t σ u).2 := by
    have hu' : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    change 0 < σ * (σ * Real.sqrt (2 * (t + s * u ^ 2) / (1 - u ^ 2)))
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
    apply Real.sqrt_pos.mpr
    apply div_pos
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg ht (mul_nonneg hs (sq_nonneg u))))
    nlinarith [hu'.1, hu'.2]
  have hlocal (x : ℝ × ℝ) (hx : x ∈ Q) (hxc : B x ∈ G '' sphere 0 r) :
      x = saddleBandLevelCurve s t σ x.1 := by
    have hselected : B x ∈ B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) := by
      rcases hcircle.subset hxc with hsel | hother
      · exact hsel
      · have he := hΓ ⟨hother, mem_image_of_mem B hx⟩
        rcases he with he | he
        · exact ⟨_, ⟨-h, ⟨le_rfl, le_trans hx.1.1 hx.1.2⟩, rfl⟩, he.symm⟩
        · exact ⟨_, ⟨h, ⟨le_trans hx.1.1 hx.1.2, le_rfl⟩, rfl⟩, (mem_singleton_iff.mp he).symm⟩
    obtain ⟨_, ⟨u, _, rfl⟩, hxu⟩ := hselected
    have hxu' := B.injective hxu
    have hu' : u = x.1 := congrArg Prod.fst hxu'
    simpa only [hu'] using hxu'.symm
  let w := saddleBandLevelCurve s t (-σ) z.1
  have hwQ : w ∈ Q := hrectangle ⟨z.1, hz.1, rfl⟩
  have hwside : σ * w.2 < σ * (saddleBandLevelCurve s t σ z.1).2 := by
    have hp := hroot z.1 hz.1
    change σ * (-σ * _) < σ * (σ * _)
    dsimp only [saddleBandLevelCurve] at hp
    nlinarith
  have hwS : B w ∈ S := hopposite ⟨_, ⟨z.1, hz.1, rfl⟩, rfl⟩
  have hwD : B w ∉ D := by
    intro hw
    have hc : B w ∈ G '' sphere 0 r := hcontact.subset ⟨hw, hwS⟩
    have heq := congrArg (fun p : ℝ × ℝ => σ * p.2) (hlocal w hwQ hc)
    exact hwside.ne heq
  let f : ℝ → ℝ × ℝ := fun a => (z.1, (1 - a) * z.2 + a * w.2)
  have hf : Continuous f := by fun_prop
  have hfQ (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : f a ∈ Q := by
    refine ⟨hz.1, ?_⟩
    have h0 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
    constructor
    · dsimp [f]
      nlinarith [mul_le_mul_of_nonneg_left hz.2.1 h0,
        mul_le_mul_of_nonneg_left hwQ.2.1 ha.1]
    · dsimp [f]
      nlinarith [mul_le_mul_of_nonneg_left hz.2.2 h0,
        mul_le_mul_of_nonneg_left hwQ.2.2 ha.1]
  have hfside (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      σ * (f a).2 < σ * (saddleBandLevelCurve s t σ z.1).2 := by
    have h1 := mul_le_mul_of_nonneg_left hzside.le (sub_nonneg.mpr ha.2)
    rcases eq_or_lt_of_le ha.1 with ha0 | ha0
    · rw [← ha0]
      simpa only [f, sub_zero, one_mul, zero_mul, add_zero] using hzside
    · have h2' := mul_lt_mul_of_pos_left hwside ha0
      dsimp [f]
      nlinarith
  have hfront : frontier D ⊆ G '' sphere 0 r := by
    rw [← G.image_frontier]
    exact image_mono frontier_closedBall_subset_sphere
  have hdisj : Disjoint ((B ∘ f) '' Icc (0 : ℝ) 1) (frontier Dᶜ) := by
    rw [frontier_compl]
    apply disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ hmem
    have heq := congrArg (fun p : ℝ × ℝ => σ * p.2)
      (hlocal (f a) (hfQ a ha) (hfront hmem))
    exact (hfside a ha).ne heq
  have hclosed : IsClosed D := G.isClosedMap _ isClosed_closedBall
  have hsub : (B ∘ f) '' Icc (0 : ℝ) 1 ⊆ interior Dᶜ :=
    DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
      (isPreconnected_Icc.image _ (B.continuous.comp hf).continuousOn) hdisj
      ⟨B w, ⟨1, ⟨by norm_num, le_rfl⟩, by simp [f, w, saddleBandLevelCurve]⟩,
        by rw [hclosed.isOpen_compl.interior_eq]; exact hwD⟩
  exact interior_subset (hsub ⟨0, ⟨le_rfl, by norm_num⟩, by simp [f]⟩)

open Metric in
theorem exists_cthickening_saddle_band_sublevel_disjoint_image_closedBall
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) (G : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {s t σ h R r : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hσ : σ ^ 2 = 1) (hh : h < 1)
    {Γ S : Set Schoenflies.Plane}
    (hcircle : G '' sphere 0 r =
      B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) ∪ Γ)
    (hΓ : Γ ∩ B '' (Icc (-h) h ×ˢ Icc (-R) R) ⊆
      {B (saddleBandLevelCurve s t σ (-h)), B (saddleBandLevelCurve s t σ h)})
    (hcontact : (G '' closedBall 0 r) ∩ S = G '' sphere 0 r)
    (hopposite : B '' (saddleBandLevelCurve s t (-σ) '' Icc (-h) h) ⊆ S)
    (hrectangle : saddleBandLevelCurve s t (-σ) '' Icc (-h) h ⊆
      Icc (-h) h ×ˢ Icc (-R) R)
    {a : ℝ} (ha : a < t) :
    ∃ ε > 0, cthickening ε
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
      (G '' closedBall 0 r)ᶜ := by
  let K : Set (ℝ × ℝ) := {z | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le (show Continuous (fun z : ℝ × ℝ =>
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) by fun_prop) continuous_const)
  have hKD : B '' K ⊆ (G '' closedBall 0 r)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    apply not_mem_image_closedBall_of_lt_saddleBandLevelCurve B G hs ht hσ hh
      hcircle hΓ hcontact hopposite hrectangle hz.1
    have hu : z.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩
    have hden : 0 < 1 - z.1 ^ 2 := by nlinarith [hu.1, hu.2]
    let v := (saddleBandLevelCurve s t σ z.1).2
    have hheight : (1 - z.1 ^ 2) * (v ^ 2 + 2 * s) / 2 = s + t := by
      simpa only [zero_add, saddleBandLevelCurve, v] using saddleBandLevelCurve_height hs ht hσ hu 0
    have hsq : z.2 ^ 2 < v ^ 2 := by
      by_contra hn
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hden.le
      nlinarith [hz.2]
    have hv : 0 < σ * v := by
      change 0 < σ * (σ * Real.sqrt (2 * (t + s * z.1 ^ 2) / (1 - z.1 ^ 2)))
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
      exact Real.sqrt_pos.mpr (div_pos
        (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg ht (mul_nonneg hs (sq_nonneg z.1)))) hden)
    have hsquare (w : ℝ) : (σ * w) ^ 2 = w ^ 2 := by rw [mul_pow, hσ, one_mul]
    have hsq' : (σ * z.2) ^ 2 < (σ * v) ^ 2 := by simpa only [hsquare] using hsq
    change σ * z.2 < σ * v
    nlinarith
  exact (hK.image B.continuous).exists_cthickening_subset_open
    (G.isClosedMap _ isClosed_closedBall).isOpen_compl hKD

open Metric in
theorem not_mem_interior_image_closedBall_of_le_saddleBandLevelCurve
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) (G : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {s t σ h R r : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (hσ : σ ^ 2 = 1) (hh : h < 1)
    {Γ S : Set Schoenflies.Plane}
    (hcircle : G '' sphere 0 r =
      B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) ∪ Γ)
    (hΓ : Γ ∩ B '' (Icc (-h) h ×ˢ Icc (-R) R) ⊆
      {B (saddleBandLevelCurve s t σ (-h)), B (saddleBandLevelCurve s t σ h)})
    (hcontact : (G '' closedBall 0 r) ∩ S = G '' sphere 0 r)
    (hopposite : B '' (saddleBandLevelCurve s t (-σ) '' Icc (-h) h) ⊆ S)
    (hrectangle : saddleBandLevelCurve s t (-σ) '' Icc (-h) h ⊆
      Icc (-h) h ×ˢ Icc (-R) R)
    {z : ℝ × ℝ} (hz : z ∈ Icc (-h) h ×ˢ Icc (-R) R)
    (hzside : σ * z.2 ≤ σ * (saddleBandLevelCurve s t σ z.1).2) :
    B z ∉ interior (G '' closedBall 0 r) := by
  rcases lt_or_eq_of_le hzside with hlt | heq
  · exact fun hzD => not_mem_image_closedBall_of_lt_saddleBandLevelCurve B G hs ht hσ hh
      hcircle hΓ hcontact hopposite hrectangle hz hlt (interior_subset hzD)
  · have hσne : σ ≠ 0 := by
      intro hzero
      rw [hzero] at hσ
      norm_num at hσ
    have hzcurve : z = saddleBandLevelCurve s t σ z.1 :=
      Prod.ext rfl (mul_left_cancel₀ hσne heq)
    have hboundary : B z ∈ frontier (G '' closedBall 0 r) := by
      rw [← G.image_frontier, frontier_closedBall']
      apply hcircle.symm.subset
      exact Or.inl ⟨_, ⟨z.1, hz.1, hzcurve.symm⟩, rfl⟩
    exact fun hi => disjoint_left.mp disjoint_interior_frontier hi hboundary

open Metric in
theorem cap_circle_height_eq_on_side_neighborhood
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {s t₀ r : ℝ} (hr : 0 < r) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hside : ∀ z ∈ V, B z ∈ G '' closedBall 0 r ↔
      s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {z : ℝ × ℝ} (hz : z ∈ V) (hzC : B z ∈ G '' sphere 0 r) :
    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t₀ := by
  have hzD : B z ∈ G '' closedBall 0 r := image_mono sphere_subset_closedBall hzC
  have hle := (hside z hz).mp hzD
  apply le_antisymm _ hle
  by_contra hn
  have hlt : s + t₀ < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := lt_of_not_ge hn
  let O : Set (ℝ × ℝ) := V ∩ {z | s + t₀ < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2}
  have hO : IsOpen O := hV.inter (isOpen_lt continuous_const (by fun_prop))
  have hinterior : B z ∈ interior (G '' closedBall 0 r) := by
    apply mem_interior.mpr
    refine ⟨B '' O, ?_, B.isOpenMap _ hO, mem_image_of_mem B ⟨hz, hlt⟩⟩
    rintro _ ⟨w, hw, rfl⟩
    exact (hside w hw.1).mpr hw.2.le
  have hfront : B z ∈ frontier (G '' closedBall 0 r) := by
    rw [← G.image_frontier, frontier_closedBall (0 : Schoenflies.Plane) hr.ne']
    exact hzC
  exact disjoint_left.mp disjoint_interior_frontier hinterior hfront

end DifferentialGeometry.Topology.PlanarJordan
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/SaddleCapSides.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/LocalTransport.lean ======
section


open Set Filter Manifold
open scoped ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_diffeomorph_family_local_level_transport_relative
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) {K C U O : Set M}
    (hK : IsCompact K) (hregular : ∀ x ∈ K, ¬ IsCriticalPointAt I f x)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (W : (x : M) → TangentSpace I x)
    (hW : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) U)
    (hWdf : ∀ x ∈ U,
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ) f x (W x)) = 1) :
    ∃ δ > 0, ∃ N P : Set M, IsOpen N ∧ K ⊆ N ∧ IsOpen P ∧ C ⊆ P ∧ P ⊆ U ∧
      ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
        Φ 0 = Diffeomorph.refl I M ∞ ∧
        (∀ t ∈ Icc (-δ) δ, ∀ x ∈ N, Φ t x ∈ O ∧ f (Φ t x) = f x + t) ∧
        (∀ t ∈ Icc (-δ) δ, MapsTo (Φ t) P U) ∧
        (∀ x ∈ P, IsMIntegralCurveOn (fun t => Φ t x) W (Icc (-δ) δ)) ∧
        ∃ S : Set M, IsCompact S ∧ ∀ t, EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hregopen : IsOpen {x | ¬ IsCriticalPointAt I f x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨A, hxA, hA, Z, hZ, _⟩ := exists_open_unitSpeedVectorField_at_noncritical I f hf hx
    filter_upwards [hA.mem_nhds hxA] with y hy hh
    have hz := hZ y hy
    change mfderiv I 𝓘(ℝ) f y = 0 at hh
    rw [hh] at hz
    simp at hz
  obtain ⟨L, hL, hKL, hLsub, hLc⟩ :=
    exists_open_between_and_isCompact_closure hK (hO.inter hregopen)
      (fun x hx => ⟨hKO hx, hregular x hx⟩)
  have hneg (x : M) : (mfderiv I 𝓘(ℝ) (fun y => -f y) x : E →L[ℝ] ℝ) =
      -(mfderiv I 𝓘(ℝ) f x : E →L[ℝ] ℝ) :=
    mfderiv_neg
  obtain ⟨X, hX, hXc, hXrate, _, hXW⟩ :=
    exists_unitSpeedVectorField_eq_nhds_on_compact hf.neg hLc
      (by
        intro x hx hh
        apply (hLsub hx).2
        change (mfderiv I 𝓘(ℝ) f x : E →L[ℝ] ℝ) = 0
        change (mfderiv I 𝓘(ℝ) (fun y => -f y) x : E →L[ℝ] ℝ) = 0 at hh
        exact neg_eq_zero.mp ((hneg x).symm.trans hh))
      hC hU hCU W hW (by
        intro x hx
        exact (congrArg (fun A : E →L[ℝ] ℝ => A (W x)) (hneg x)).trans
          (congrArg Neg.neg (hWdf x hx)))
  have hunit (x : M) (hx : x ∈ L) :
      NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ) f x (X x)) = 1 := by
    have hh := hXrate x (subset_closure hx)
    have hnegvalue := (congrArg (fun A : E →L[ℝ] ℝ => A (X x)) (hneg x)).symm.trans hh
    change -(NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ) f x (X x))) = -1 at hnegvalue
    linarith
  obtain ⟨N, hN, hKN, hNL, hNc⟩ := exists_open_between_and_isCompact_closure hK hL hKL
  obtain ⟨ε, hε, hheight⟩ := Diffeomorph.exists_pos_compactSupportFlow_height
    X hX hXc f hNc hL hNL hunit
  obtain ⟨P, hP, hCP, hPW⟩ := eventually_nhdsSet_iff_exists.mp hXW
  let Φ := Diffeomorph.compactSupportFlow X hX hXc
  have hΦ := Diffeomorph.contMDiff_compactSupportFlow X hX hXc
  have hzero (x : M) : Φ 0 x = x :=
    DFunLike.congr_fun (Diffeomorph.compactSupportFlow_zero X hX hXc) x
  have hslice : ({0} : Set ℝ) ×ˢ C ⊆ (fun p : ℝ × M => Φ p.1 p.2) ⁻¹' (P ∩ U) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht0 : t = 0 := ht
    subst t
    change Φ 0 x ∈ P ∩ U
    rw [hzero]
    exact ⟨hCP hx, hCU hx⟩
  obtain ⟨T, Q, hT, hQ, h0T, hCQ, hTQ⟩ :=
    generalized_tube_lemma isCompact_singleton hC ((hP.inter hU).preimage hΦ.continuous) hslice
  obtain ⟨ζ, hζ, hζT⟩ := Metric.isOpen_iff.mp hT 0 (h0T (mem_singleton 0))
  let δ := min (ε / 2) (ζ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos hζ)
  have hstay (x : M) (hx : x ∈ Q) (t : ℝ) (ht : t ∈ Icc (-δ) δ) : Φ t x ∈ P ∩ U := by
    apply hTQ (a := (t, x))
    refine ⟨hζT ?_, hx⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    have hb : δ ≤ ζ / 2 := min_le_right _ _
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨δ, hδ, N, Q, hN, hKN, hQ, hCQ,
    fun x hx => by simpa only [hzero] using (hstay x hx 0 ⟨by linarith, hδ.le⟩).2, Φ,
    Diffeomorph.contMDiff_compactSupportFlow X hX hXc,
    Diffeomorph.contMDiff_compactSupportFlow_symm X hX hXc,
    Diffeomorph.compactSupportFlow_zero X hX hXc, ?_, ?_, ?_,
    tsupport X, hXc, Diffeomorph.compactSupportFlow_eqOn_compl_tsupport X hX hXc⟩
  · intro t ht x hx
    have hb : δ ≤ ε / 2 := min_le_left _ _
    have hh := hheight x (subset_closure hx) t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨(hLsub (subset_closure hh.1)).1, hh.2⟩
  · intro t ht x hx
    exact (hstay x hx t ht).2
  · intro x hx t ht
    rw [← hPW (Φ t x) (hstay x hx t ht).1]
    exact (Diffeomorph.isMIntegralCurve_compactSupportFlow X hX hXc x t).hasMFDerivWithinAt

end DifferentialGeometry.Topology.Morse

namespace Manifold

private theorem exists_contDiff_compact_ambient_isotopy_diffeomorph_family
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hΦ0 : Φ 0 = Diffeomorph.refl I M ∞) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ H : ℝ → F ≃ₘ[ℝ] F,
      ContDiff ℝ ∞ (fun p : ℝ × F => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × F => (H p.1).symm p.2) ∧
      H 0 = Diffeomorph.refl 𝓘(ℝ, F) F ∞ ∧
      (∀ t ∈ Icc (-δ) δ, ∀ x, H t (e x) = e (Φ t x) ∧
        (H t).symm (e (Φ t x)) = e x) ∧
      ∃ S : Set F, IsCompact S ∧ ∀ t, EqOn (H t) id Sᶜ ∧ EqOn (H t).symm id Sᶜ := by
  obtain ⟨A, hA, hAi, _, hAe, S, hS, _, hAfix⟩ :=
    exists_contDiff_compact_ambient_isotopy (he.contMDiff.comp hΦ)
      (fun t => he.comp_diffeomorph (Φ t)) (a := -δ) (b := δ)
      isOpen_univ (subset_univ _)
  let H (t : ℝ) := (A 0).symm.trans (A t)
  have hH : ContDiff ℝ ∞ (fun p : ℝ × F => H p.1 p.2) :=
    hA.comp (contDiff_fst.prodMk ((A 0).symm.contDiff.comp contDiff_snd))
  have hHi : ContDiff ℝ ∞ (fun p : ℝ × F => (H p.1).symm p.2) :=
    (A 0).contDiff.comp hAi
  have hHzero : H 0 = Diffeomorph.refl 𝓘(ℝ, F) F ∞ := by
    ext x
    exact (A 0).apply_symm_apply x
  refine ⟨H, hH, hHi, hHzero, ?_, S, hS, ?_⟩
  · intro t ht x
    have hz : (A 0).symm (e x) = e (Φ (-δ) x) := by
      simpa only [Function.comp_apply, hΦ0, Diffeomorph.coe_refl, id_eq] using
        (hAe 0 ⟨neg_nonpos.mpr hδ, hδ⟩ x).2
    have hmain : H t (e x) = e (Φ t x) := by
      change A t ((A 0).symm (e x)) = _
      rw [hz]
      exact (hAe t ht x).1
    refine ⟨hmain, ?_⟩
    rw [← hmain]
    exact (H t).symm_apply_apply _
  · intro t
    constructor
    · intro x hx
      change A t ((A 0).symm x) = x
      rw [(hAfix 0).2 hx, id_eq, (hAfix t).1 hx]
      rfl
    · intro x hx
      change A 0 ((A t).symm x) = x
      rw [(hAfix t).2 hx, id_eq, (hAfix 0).1 hx]
      rfl

end Manifold

namespace DifferentialGeometry.Topology.Morse

theorem exists_ambient_isotopy_local_level_transport_relative
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : M → F} (he : IsSmoothEmbedding I 𝓘(ℝ, F) ∞ e) (l : F →L[ℝ] ℝ)
    {K C U O : Set M} (hK : IsCompact K)
    (hregular : ∀ x ∈ K, ¬ IsCriticalPointAt I (l ∘ e) x)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U)
    (W : (x : M) → TangentSpace I x)
    (hW : ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, W x⟩ : TangentBundle I M)) U)
    (hWdf : ∀ x ∈ U,
      NormedSpace.fromTangentSpace (l (e x)) (mfderiv I 𝓘(ℝ) (l ∘ e) x (W x)) = 1) :
    ∃ δ > 0, ∃ N P : Set M, IsOpen N ∧ K ⊆ N ∧ IsOpen P ∧ C ⊆ P ∧ P ⊆ U ∧
      ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
        Φ 0 = Diffeomorph.refl I M ∞ ∧
        (∀ t ∈ Icc (-δ) δ, ∀ x ∈ N, Φ t x ∈ O ∧ l (e (Φ t x)) = l (e x) + t) ∧
        (∀ t ∈ Icc (-δ) δ, MapsTo (Φ t) P U) ∧
        (∀ x ∈ P, IsMIntegralCurveOn (fun t => Φ t x) W (Icc (-δ) δ)) ∧
        ∃ A : ℝ → F ≃ₘ[ℝ] F,
          ContDiff ℝ ∞ (fun p : ℝ × F => A p.1 p.2) ∧
          ContDiff ℝ ∞ (fun p : ℝ × F => (A p.1).symm p.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, F) F ∞ ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x, A t (e x) = e (Φ t x) ∧
            (A t).symm (e (Φ t x)) = e x) ∧
          ∃ S : Set F, IsCompact S ∧ ∀ t, EqOn (A t) id Sᶜ ∧ EqOn (A t).symm id Sᶜ := by
  obtain ⟨δ, hδ, N, P, hN, hKN, hP, hCP, hPU, Φ, hΦ, hΦi, hΦ0, hheight, hstay, hcurve, _⟩ :=
    exists_diffeomorph_family_local_level_transport_relative (l.contMDiff.comp he.contMDiff)
      hK hregular hO hKO hC hU hCU W hW hWdf
  obtain ⟨A, hA, hAi, hA0, hAe, hsupport⟩ :=
    Manifold.exists_contDiff_compact_ambient_isotopy_diffeomorph_family he Φ hΦ hΦ0 hδ.le
  exact ⟨δ, hδ, N, P, hN, hKN, hP, hCP, hPU, Φ, hΦ, hΦi, hΦ0, hheight, hstay, hcurve,
    A, hA, hAi, hA0, hAe, hsupport⟩

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/LocalTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/SaddleTransport.lean ======
section


open Set Manifold
open scoped ContDiff
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.Morse

theorem exists_ambient_isotopy_local_level_transport_saddle
    {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (hdim : Module.finrank ℝ F = 2)
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] E) {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β U)
    {c s : ℝ} (hgraph : ∀ z ∈ U,
      e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {K C O : Set M} (hK : IsCompact K)
    (hregular : ∀ x ∈ K, ¬ IsCriticalPointAt I (fun x => (e x).2) x)
    (hO : IsOpen O) (hKO : K ⊆ O) (hC : IsCompact C)
    (hCβ : C ⊆ β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0}) :
    ∃ δ > 0, ∃ N P : Set M, IsOpen N ∧ K ⊆ N ∧ IsOpen P ∧ C ⊆ P ∧
      P ⊆ β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} ∧
      ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
        Φ 0 = Diffeomorph.refl I M ∞ ∧
        (∀ t ∈ Icc (-δ) δ, ∀ x ∈ N, Φ t x ∈ O ∧ (e (Φ t x)).2 = (e x).2 + t) ∧
        (∀ t ∈ Icc (-δ) δ,
          MapsTo (Φ t) P (β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0})) ∧
        (∀ x ∈ P, IsIntegralCurveOn (fun t => B.symm (e (Φ t x)).1)
          (fun _ => saddleBandVectorField) (Icc (-δ) δ)) ∧
        ∃ A : ℝ → (E × ℝ) ≃ₘ[ℝ] (E × ℝ),
          ContDiff ℝ ∞ (fun p : ℝ × (E × ℝ) => A p.1 p.2) ∧
          ContDiff ℝ ∞ (fun p : ℝ × (E × ℝ) => (A p.1).symm p.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞ ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x, A t (e x) = e (Φ t x) ∧
            (A t).symm (e (Φ t x)) = e x) ∧
          ∃ S : Set (E × ℝ), IsCompact S ∧ ∀ t,
            EqOn (A t) id Sᶜ ∧ EqOn (A t).symm id Sᶜ := by
  let _ : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_pos (by omega)
  let L : E ≃L[ℝ] (ℝ × ℝ) :=
    (B.symm.isLocalDiffeomorph 0).mfderivToContinuousLinearEquiv (by simp)
  let _ : FiniteDimensional ℝ E := FiniteDimensional.of_injective L.toLinearMap L.injective
  obtain ⟨χ, hsource, _, hχ, _, W, hW, hcoords, hdf⟩ :=
    exists_unitSpeedVectorField_on_saddle_band hdim he.contMDiff B hU hβ hgraph
  let V := β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0}
  have hV : IsOpen V := by
    have hmodel : IsOpen {z : ℝ × ℝ | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} :=
      hU.inter (isOpen_ne.preimage (by fun_prop))
    rw [show V = χ '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} by rw [hχ]]
    exact χ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hmodel
      (fun z hz => hsource.symm ▸ hz.1)
  let W' : (x : M) → TangentSpace I x := fun x => -W x
  have hW' : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, W' x⟩ : TangentBundle I M)) V :=
    hW.neg_section
  have hdf' (x : M) (hx : x ∈ V) :
      NormedSpace.fromTangentSpace ((e x).2)
        (mfderiv I 𝓘(ℝ) (fun x => (e x).2) x (W' x)) = 1 := by
    simp only [W', map_neg, hdf x hx, neg_neg]
  obtain ⟨δ, hδ, N, P, hN, hKN, hP, hCP, hPV, Φ, hΦ, hΦi, hΦ0, hheight,
      hstay, hcurve, A, hA, hAi, hA0, hAe, hsupport⟩ :=
    exists_ambient_isotopy_local_level_transport_relative he (ContinuousLinearMap.snd ℝ E ℝ)
      hK hregular hO hKO hC hV hCβ W' hW' hdf'
  refine ⟨δ, hδ, N, P, hN, hKN, hP, hCP, hPV, Φ, hΦ, hΦi, hΦ0, hheight,
    hstay, ?_, A, hA, hAi, hA0, hAe, hsupport⟩
  intro x hx
  have hG : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => B.symm (e x).1) :=
    B.symm.contMDiff.comp (contDiff_fst.contMDiff.comp he.contMDiff)
  apply isMIntegralCurveOn_iff_isIntegralCurveOn.mp
  apply (hcurve x hx).map (fun t _ => hG.mdifferentiable (by simp) _)
  intro t ht
  have hc := hcoords (Φ t x) (hstay t ht hx)
  change mfderiv I 𝓘(ℝ, ℝ × ℝ) (fun x => B.symm (e x).1) (Φ t x) (-W (Φ t x)) = _
  rw [map_neg, hc]
  apply Prod.ext
  · change -(0 : ℝ) = 0
    exact neg_zero
  · change -(-((1 - (B.symm (e (Φ t x)).1).1 ^ 2) * (B.symm (e (Φ t x)).1).2)⁻¹) = _
    exact neg_neg _

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/SaddleTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SaddleCapTransport.lean ======
section


open Set Metric Manifold
open scoped ContDiff
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE (saddleBandVectorField)
open Schoenflies (Plane)

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_uniform_box_clearance {M : Type*} [TopologicalSpace M] [CompactSpace M]
    {g : M → ℝ × ℝ} (hg : Continuous g)
    {Φ : ℝ → M → M} (hΦ : Continuous (fun p : ℝ × M => Φ p.1 p.2))
    (hzero : ∀ x, Φ 0 x = x) {h b v Q : ℝ} (hb : h < b) (hQ : v < Q) :
    ∃ ε > 0, ∀ t ∈ Icc (-ε) ε, ∀ x,
      g x ∉ Ioo (-b) b ×ˢ Ioo (-Q) Q →
        g (Φ t x) ∉ Icc (-h) h ×ˢ Icc (-v) v := by
  let K := g ⁻¹' (Ioo (-b) b ×ˢ Ioo (-Q) Q)ᶜ
  have hK : IsCompact K := ((isOpen_Ioo.prod isOpen_Ioo).isClosed_compl.preimage hg).isCompact
  have hsmall : Icc (-h) h ×ˢ Icc (-v) v ⊆ Ioo (-b) b ×ˢ Ioo (-Q) Q := by
    intro z hz
    constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hgood : IsOpen {p : ℝ × M | g (Φ p.1 p.2) ∉ Icc (-h) h ×ˢ Icc (-v) v} :=
    (isClosed_Icc.prod isClosed_Icc).isOpen_compl.preimage (hg.comp hΦ)
  have hslice : ({0} : Set ℝ) ×ˢ K ⊆ {p : ℝ × M | g (Φ p.1 p.2) ∉ Icc (-h) h ×ˢ Icc (-v) v} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have ht0 : t = 0 := ht
    subst t
    change g (Φ 0 x) ∉ Icc (-h) h ×ˢ Icc (-v) v
    rw [hzero]
    exact fun hs => hx (hsmall hs)
  obtain ⟨T, V, hT, _, h0T, hKV, hTV⟩ :=
    generalized_tube_lemma isCompact_singleton hK hgood hslice
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.mp hT 0 (h0T rfl)
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro t ht x hx
  apply hTV (a := (t, x))
  refine ⟨hεT ?_, hKV hx⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

private theorem isCompact_and_subset_regular_saddle_band
    {M : Type*} [TopologicalSpace M] {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hβ : ContinuousOn β U) {h b Q d c s : ℝ} (hs : 0 < s)
    (hb : b < 1) (hd : d < s * h ^ 2)
    (hbox : Icc (-b) b ×ˢ Icc (-Q) Q ⊆ U) :
    let C := β '' {z : ℝ × ℝ | z ∈ Icc (-b) b ×ˢ Icc (-Q) Q ∧
      h ^ 2 ≤ z.1 ^ 2 ∧ |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d}
    IsCompact C ∧ C ⊆ β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} := by
  let L := {z : ℝ × ℝ | z ∈ Icc (-b) b ×ˢ Icc (-Q) Q ∧
    h ^ 2 ≤ z.1 ^ 2 ∧ |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d}
  have hsq : IsClosed {z : ℝ × ℝ | h ^ 2 ≤ z.1 ^ 2} :=
    isClosed_le continuous_const (by fun_prop)
  have hheight : IsClosed {z : ℝ × ℝ |
      |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d} :=
    isClosed_le (by fun_prop) continuous_const
  have hL : IsCompact L := (isCompact_Icc.prod isCompact_Icc).inter_right (hsq.inter hheight)
  have hLU : L ⊆ U := fun _ hz => hbox hz.1
  refine ⟨hL.image_of_continuousOn (hβ.mono hLU), ?_⟩
  apply image_mono
  intro z hz
  refine ⟨hLU hz, ?_⟩
  have hden : 0 < 1 - z.1 ^ 2 := by
    have hu : -1 < z.1 ∧ z.1 < 1 := by
      constructor <;> linarith [hz.1.1.1, hz.1.1.2]
    nlinarith [mul_pos (sub_pos.mpr hu.2) (by linarith [hu.1] : 0 < z.1 + 1)]
  intro hn
  have hz2 : z.2 = 0 := (mul_eq_zero.mp hn).resolve_left hden.ne'
  have hbound := (abs_le.mp hz.2.2).1
  rw [hz2] at hbound
  have hmul := mul_le_mul_of_nonneg_left hz.2.1 hs.le
  nlinarith

private theorem saddle_source_complement_subset
    {M : Type*} {e : M → Plane × ℝ} (he : Function.Injective e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (G : Plane ≃ₜ Plane)
    {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} {s τ σ c k R r h b Q d : ℝ}
    (hσ : σ ^ 2 = 1) (hk : k < 1) (hr : 0 < r) (hh : 0 ≤ h)
    (hb : b < k) (hQ : Q < R) (hτ : τ ∈ Icc (0 : ℝ) d)
    (hbox : Icc (-b) b ×ˢ Icc (-Q) Q ⊆ U)
    (hgraph : ∀ z ∈ U,
      e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hside : ∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
      (B z ∈ interior (G '' closedBall 0 r) ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
      (B z ∈ G '' closedBall 0 r ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2)) :
    {x | (e x).2 = c + s + τ ∧ (e x).1 ∈ (G '' sphere 0 r) \
      B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} ⊆
      β '' {z : ℝ × ℝ | z ∈ Icc (-b) b ×ˢ Icc (-Q) Q ∧
        h ^ 2 ≤ z.1 ^ 2 ∧ |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d} ∪
      {x | B.symm (e x).1 ∉ Icc (-b) b ×ˢ Icc (-Q) Q} := by
  intro x hx
  let z := B.symm (e x).1
  by_cases hz : z ∈ Icc (-b) b ×ˢ Icc (-Q) Q
  · left
    have hBz : B z = (e x).1 := B.apply_symm_apply _
    have hzopen : z ∈ Ioo (-k) k ×ˢ Ioo (-R) R := by
      constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
    have hκ :=
      DifferentialGeometry.Topology.PlanarJordan.eq_saddleBandLevelCurve_of_mem_image_sphere
      B G hσ hk hr hside hzopen (by simpa only [hBz] using hx.2.1)
    have houtside : z.1 ∉ Ioo (-h) h := by
      intro hin
      exact hx.2.2 ⟨z, ⟨z.1, hin, hκ.symm⟩, hBz⟩
    have hsquare : h ^ 2 ≤ z.1 ^ 2 := by
      by_contra hn
      apply houtside
      constructor <;> nlinarith
    have hheight : c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ := by
      have hd := ((hside z hzopen).2.mp (image_mono sphere_subset_closedBall
        (by simpa only [hBz] using hx.2.1))).1
      have hnot : B z ∉ interior (G '' closedBall 0 r) := by
        rw [← G.image_interior, interior_closedBall _ hr.ne']
        rintro ⟨y, hy, hye⟩
        obtain ⟨w, hw, hwe⟩ := hx.2.1
        have heq := G.injective ((hye.trans hBz).trans hwe.symm)
        subst w
        exact (mem_ball.mp hy).ne (mem_sphere.mp hw)
      have hle : c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ c + s + τ := by
        by_contra hh
        exact hnot ((hside z hzopen).1.mpr
          ⟨lt_of_not_ge hh, ((hside z hzopen).2.mp
            (image_mono sphere_subset_closedBall (by simpa only [hBz] using hx.2.1))).2⟩)
      exact hle.antisymm hd
    refine ⟨z, ⟨hz, hsquare, ?_⟩, ?_⟩
    · rw [hheight, add_sub_cancel_left, abs_of_nonneg hτ.1]
      exact hτ.2
    · apply he
      rw [hgraph z (hbox hz)]
      exact Prod.ext hBz (hheight.trans hx.1.symm)
  · exact Or.inr hz

theorem exists_saddle_closing_arc_transport_inter_rectangle
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (hdim : Module.finrank ℝ F = 2)
    {e : M → Plane × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, Plane × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β U)
    {c s h b k Q R : ℝ} (hs : 0 < s) (hh : 0 < h) (hhb : h < b)
    (hbk : b < k) (hk : k < 1) (hQ : 0 < Q) (hQR : Q < R)
    (hbox : Icc (-b) b ×ˢ Icc (-Q) Q ⊆ U)
    (hgraph : ∀ z ∈ U,
      e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hcritical : ∀ x, (e x).2 = c + s → IsCriticalPointAt I (fun x => (e x).2) x →
      B.symm (e x).1 ∈ Ioo (-b) b ×ˢ Ioo (-Q) Q) :
    ∃ d > 0, d < s * h ^ 2 ∧
      let C := β '' {z : ℝ × ℝ | z ∈ Icc (-b) b ×ˢ Icc (-Q) Q ∧
        h ^ 2 ≤ z.1 ^ 2 ∧ |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d}
      ∃ δ > 0, δ ≤ d ∧ ∃ N P : Set M, IsOpen N ∧
        C ∪ {x | |(e x).2 - (c + s)| ≤ d ∧
          B.symm (e x).1 ∉ Ioo (-b) b ×ˢ Ioo (-Q) Q} ⊆ N ∧ IsOpen P ∧ C ⊆ P ∧
        P ⊆ β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} ∧
      ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
        Φ 0 = Diffeomorph.refl I M ∞ ∧
        (∀ t ∈ Icc (-δ) δ, MapsTo (Φ t) P
          (β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0})) ∧
        (∀ x ∈ P, IsIntegralCurveOn (fun t => B.symm (e (Φ t x)).1)
          (fun _ => saddleBandVectorField) (Icc (-δ) δ)) ∧
        (∀ x ∈ N, ∀ t ∈ Icc (-δ) δ, (e (Φ t x)).2 = (e x).2 + t) ∧
        (∀ τ ∈ Ioo (0 : ℝ) δ, ∀ σ : ℝ, σ ^ 2 = 1 →
          ∀ (G : Plane ≃ₜ Plane) (r : ℝ), 0 < r →
            (∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
              (B z ∈ interior (G '' closedBall 0 r) ↔
                c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
              (B z ∈ G '' closedBall 0 r ↔
                c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2)) →
            {x | (e x).2 = c + s + τ ∧ (e x).1 ∈ (G '' sphere 0 r) \
              B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} ⊆ N ∧
            (∀ t ∈ Icc (-δ) δ, ∀ x,
              (e x).2 = c + s + τ →
              (e x).1 ∈ (G '' sphere 0 r) \
                B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) →
              B.symm (e (Φ t x)).1 ∈ Icc (-h) h ×ˢ Icc (-(Q / 2)) (Q / 2) →
              B.symm (e (Φ t x)).1 = saddleBandLevelCurve s (τ + t) σ (-h) ∨
                B.symm (e (Φ t x)).1 = saddleBandLevelCurve s (τ + t) σ h) ∧
            (∀ t ∈ Icc (-δ) δ, ∀ x,
              (e x).2 = c + s + τ →
              (e x).1 ∈ (G '' sphere 0 r) \
                B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) →
              B.symm (e (Φ t x)).1 ∉
                Icc (-(h / 2)) (h / 2) ×ˢ Icc (-(Q / 2)) (Q / 2)) ∧
            ∀ t ∈ Icc (-δ) δ, 0 < τ + t →
              B (saddleBandLevelCurve s (τ + t) σ 0) ∉
                (fun x => (e (Φ t x)).1) ''
                  {x | (e x).2 = c + s + τ ∧ (e x).1 ∈ (G '' sphere 0 r) \
                    B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)}) ∧
        ∃ A : ℝ → (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
          ContDiff ℝ ∞ (fun p : ℝ × (Plane × ℝ) => A p.1 p.2) ∧
          ContDiff ℝ ∞ (fun p : ℝ × (Plane × ℝ) => (A p.1).symm p.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, Plane × ℝ) (Plane × ℝ) ∞ ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x, A t (e x) = e (Φ t x) ∧
            (A t).symm (e (Φ t x)) = e x) ∧
          ∃ S : Set (Plane × ℝ), IsCompact S ∧ ∀ t,
            EqOn (A t) id Sᶜ ∧ EqOn (A t).symm id Sᶜ := by
  let g : M → ℝ × ℝ := fun x => B.symm (e x).1
  have hg : Continuous g := B.symm.continuous.comp (continuous_fst.comp he.contMDiff.continuous)
  let V := g ⁻¹' (Ioo (-b) b ×ˢ Ioo (-Q) Q)
  have hV : IsOpen V := (isOpen_Ioo.prod isOpen_Ioo).preimage hg
  obtain ⟨ρ, hρ, hF, hFreg⟩ := exists_pos_regular_strip_sdiff
    ((contDiff_snd.contMDiff.comp he.contMDiff).of_le (by simp)) isCompact_univ hV (c := c + s)
    (fun x _ hx hxc => hcritical x hx hxc)
  let d := min ρ (s * h ^ 2 / 2)
  have hsh : 0 < s * h ^ 2 := mul_pos hs (sq_pos_of_pos hh)
  have hd : 0 < d := lt_min hρ (half_pos hsh)
  have hdρ : d ≤ ρ := min_le_left _ _
  have hdsh : d < s * h ^ 2 := (min_le_right _ _).trans_lt (by linarith)
  let C := β '' {z : ℝ × ℝ | z ∈ Icc (-b) b ×ˢ Icc (-Q) Q ∧
    h ^ 2 ≤ z.1 ^ 2 ∧ |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d}
  have hC := isCompact_and_subset_regular_saddle_band (c := c)
    hβ.continuousOn hs (hbk.trans hk) hdsh hbox
  obtain ⟨_, _, _, _, _, W, _, _, hdf⟩ :=
    exists_unitSpeedVectorField_on_saddle_band hdim he.contMDiff B hU hβ hgraph
  have hCreg (x : M) (hx : x ∈ C) : ¬ IsCriticalPointAt I (fun x => (e x).2) x := by
    intro hxc
    have hv := hdf x (hC.2 hx)
    change mfderiv I 𝓘(ℝ) (fun x => (e x).2) x = 0 at hxc
    rw [hxc] at hv
    simp at hv
  obtain ⟨ζ, hζ, N, P, hN, hKN, hP, hCP, hPreg, Φ, hΦ, hΦi, hΦ0,
      hheight, hstay, hcurve, A, hA, hAi, hA0, hAe, hsupport⟩ :=
    exists_ambient_isotopy_local_level_transport_saddle hdim he B hU hβ hgraph
      (hC.1.union hF) (fun x hx => hx.elim (hCreg x) (hFreg x))
      isOpen_univ (subset_univ _) hC.1 hC.2
  obtain ⟨ε, hε, hclear⟩ := exists_uniform_box_clearance (Φ := fun t x => Φ t x) hg hΦ.continuous
    (fun x => by simpa using DFunLike.congr_fun hΦ0 x) hhb (show Q / 2 < Q by linarith)
  let δ := min ζ (min ε (min d (min (s * h ^ 2 / 2) (Q ^ 2 / 16))))
  have hδ : 0 < δ := lt_min hζ (lt_min hε (lt_min hd
    (lt_min (half_pos hsh) (div_pos (sq_pos_of_pos hQ) (by norm_num)))))
  have hδζ : δ ≤ ζ := min_le_left _ _
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδd : δ ≤ d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδsh : δ ≤ s * h ^ 2 / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδQ : δ ≤ Q ^ 2 / 16 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htime : Icc (-δ) δ ⊆ Icc (-ζ) ζ := Icc_subset_Icc (neg_le_neg hδζ) hδζ
  refine ⟨d, hd, hdsh, δ, hδ, hδd, N, P, hN, ?_, hP, hCP, hPreg, Φ, hΦ, hΦi, hΦ0,
    fun t ht => hstay t (htime ht), fun x hx => (hcurve x hx).mono htime,
    fun x hx t ht => (hheight t (htime ht) x hx).2, ?_,
    A, hA, hAi, hA0, fun t ht => hAe t (htime ht), hsupport⟩
  · intro x hx
    apply hKN
    rcases hx with hx | hx
    · exact Or.inl hx
    · refine Or.inr ⟨⟨mem_univ _, ?_⟩, hx.2⟩
      have ha := abs_le.mp hx.1
      change (e x).2 ∈ Icc (c + s - ρ) (c + s + ρ)
      constructor <;> linarith [ha.1, ha.2]
  · intro τ hτ σ hσ G r hr hside
    constructor
    · intro x hx
      apply hKN
      have hsplit :=
        saddle_source_complement_subset he.isEmbedding.injective B G hσ hk hr hh.le hbk hQR
        (show τ ∈ Icc (0 : ℝ) d from ⟨hτ.1.le, hτ.2.le.trans hδd⟩) hbox hgraph hside hx
      rcases hsplit with hxC | hxFar
      · exact Or.inl hxC
      · refine Or.inr ⟨⟨mem_univ _, ?_⟩, ?_⟩
        · change (e x).2 ∈ Icc (c + s - ρ) (c + s + ρ)
          rw [hx.1]
          constructor <;> linarith [hτ.1, hτ.2]
        · intro hlarge
          exact hxFar ⟨⟨hlarge.1.1.le, hlarge.1.2.le⟩, ⟨hlarge.2.1.le, hlarge.2.2.le⟩⟩
    have hbox_contact : ∀ t ∈ Icc (-δ) δ, ∀ x,
        (e x).2 = c + s + τ →
        (e x).1 ∈ (G '' sphere 0 r) \
          B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) →
        g (Φ t x) ∈ Icc (-h) h ×ˢ Icc (-(Q / 2)) (Q / 2) →
        g (Φ t x) = saddleBandLevelCurve s (τ + t) σ (-h) ∨
          g (Φ t x) = saddleBandLevelCurve s (τ + t) σ h := by
      intro t ht x hxheight hxcircle hmem
      have hx := And.intro hxheight hxcircle
      have hsplit :=
        saddle_source_complement_subset he.isEmbedding.injective B G hσ hk hr hh.le hbk hQR
        (show τ ∈ Icc (0 : ℝ) d from ⟨hτ.1.le, hτ.2.le.trans hδd⟩) hbox hgraph hside hx
      rcases hsplit with hxC | hxFar
      · have hxP : x ∈ P := hCP hxC
        obtain ⟨z, hz, hzx⟩ := hxC
        have hreg (v : ℝ) (hv : v ∈ Icc (-δ) δ) :
            (1 - (B.symm (e (Φ v x)).1).1 ^ 2) * (B.symm (e (Φ v x)).1).2 ≠ 0 := by
          obtain ⟨w, hw, hwe⟩ := hstay v (htime hv) hxP
          rw [← hwe, hgraph w hw.1, B.symm_apply_apply]
          exact hw.2
        have hzopen : z ∈ Ioo (-k) k ×ˢ Ioo (-R) R := by
          constructor <;> constructor <;> linarith [hz.1.1.1, hz.1.1.2, hz.1.2.1, hz.1.2.2]
        have hBz : B z = (e x).1 := by rw [← hzx, hgraph z (hbox hz.1)]
        have hzκ :=
          DifferentialGeometry.Topology.PlanarJordan.eq_saddleBandLevelCurve_of_mem_image_sphere
          B G hσ hk hr hside hzopen (by simpa only [hBz] using hx.2.1)
        have htimepos : δ < τ + s * z.1 ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hz.2.1 hs.le
          linarith [hτ.1]
        have hinit : B.symm (e (Φ 0 x)).1 = saddleBandLevelCurve s τ σ z.1 := by
          rw [hΦ0]
          change B.symm (e x).1 = _
          rw [← hBz, B.symm_apply_apply]
          exact hzκ
        have heq := eq_saddleBandLevelCurve_of_isIntegralCurveOn hδ
          ((hcurve x hxP).mono htime) hreg hinit htimepos hσ
          (show z.1 ∈ Ioo (-1 : ℝ) 1 by
            constructor <;> linarith [hzopen.1.1, hzopen.1.2])
        change B.symm (e (Φ t x)).1 ∈ _ at hmem
        have heqt : B.symm (e (Φ t x)).1 = saddleBandLevelCurve s (τ + t) σ z.1 := heq ht
        rw [heqt] at hmem
        have hu : -h ≤ z.1 ∧ z.1 ≤ h := hmem.1
        have hcases : z.1 = -h ∨ z.1 = h := by
          have hp := mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hu.1)
          have hsquare : z.1 ^ 2 = h ^ 2 := by nlinarith [hz.2.1]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsquare with hzpos | hzneg
          · exact Or.inr hzpos
          · exact Or.inl hzneg
        rcases hcases with hzleft | hzright
        · left
          exact heqt.trans (congrArg (saddleBandLevelCurve s (τ + t) σ) hzleft)
        · right
          exact heqt.trans (congrArg (saddleBandLevelCurve s (τ + t) σ) hzright)
      · have hfar : g x ∉ Ioo (-b) b ×ˢ Ioo (-Q) Q := by
          intro hxopen
          exact hxFar ⟨⟨hxopen.1.1.le, hxopen.1.2.le⟩, ⟨hxopen.2.1.le, hxopen.2.2.le⟩⟩
        exact False.elim (hclear t (Icc_subset_Icc (neg_le_neg hδε) hδε ht) x hfar hmem)
    have hcore : ∀ t ∈ Icc (-δ) δ, ∀ x,
        (e x).2 = c + s + τ →
        (e x).1 ∈ (G '' sphere 0 r) \
          B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) →
        g (Φ t x) ∉ Icc (-(h / 2)) (h / 2) ×ˢ Icc (-(Q / 2)) (Q / 2) := by
      intro t ht x hxheight hxcircle hmem
      have hfull : g (Φ t x) ∈ Icc (-h) h ×ˢ Icc (-(Q / 2)) (Q / 2) :=
        ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩, hmem.2⟩
      rcases hbox_contact t ht x hxheight hxcircle hfull with heq | heq
      · rw [heq] at hmem
        have hm : -(h / 2) ≤ -h := hmem.1.1
        linarith
      · rw [heq] at hmem
        have hm : h ≤ h / 2 := hmem.1.2
        linarith
    refine ⟨hbox_contact, hcore, ?_⟩
    intro t ht hτt hmem
    obtain ⟨x, hx, hxt⟩ := hmem
    change (e (Φ t x)).1 = B (saddleBandLevelCurve s (τ + t) σ 0) at hxt
    apply hcore t ht x hx.1 hx.2
    change B.symm (e (Φ t x)).1 ∈ Icc (-(h / 2)) (h / 2) ×ˢ Icc (-(Q / 2)) (Q / 2)
    rw [hxt, B.symm_apply_apply]
    have hradsq : (Real.sqrt (2 * (τ + t))) ^ 2 = 2 * (τ + t) :=
      Real.sq_sqrt (by positivity)
    have hsigsq : (σ * Real.sqrt (2 * (τ + t))) ^ 2 = 2 * (τ + t) := by
      rw [mul_pow, hσ, one_mul, hradsq]
    suffices 0 ∈ Icc (-(h / 2)) (h / 2) ∧
        σ * Real.sqrt (2 * (τ + t)) ∈ Icc (-(Q / 2)) (Q / 2) by
      simpa only [saddleBandLevelCurve, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero,
        sub_zero, div_one, mem_prod] using this
    constructor
    · exact ⟨by linarith, by linarith⟩
    · constructor <;> nlinarith [ht.2, hτ.2]

theorem exists_saddle_closing_arc_transport
    {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] (hdim : Module.finrank ℝ F = 2)
    {e : M → Plane × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, Plane × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β U)
    {c s h b k Q R : ℝ} (hs : 0 < s) (hh : 0 < h) (hhb : h < b)
    (hbk : b < k) (hk : k < 1) (hQ : 0 < Q) (hQR : Q < R)
    (hbox : Icc (-b) b ×ˢ Icc (-Q) Q ⊆ U)
    (hgraph : ∀ z ∈ U,
      e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hcritical : ∀ x, (e x).2 = c + s → IsCriticalPointAt I (fun x => (e x).2) x →
      B.symm (e x).1 ∈ Ioo (-b) b ×ˢ Ioo (-Q) Q) :
    ∃ d > 0, d < s * h ^ 2 ∧
      let C := β '' {z : ℝ × ℝ | z ∈ Icc (-b) b ×ˢ Icc (-Q) Q ∧
        h ^ 2 ≤ z.1 ^ 2 ∧ |c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - (c + s)| ≤ d}
      ∃ δ > 0, δ ≤ d ∧ ∃ N P : Set M, IsOpen N ∧
        C ∪ {x | |(e x).2 - (c + s)| ≤ d ∧
          B.symm (e x).1 ∉ Ioo (-b) b ×ˢ Ioo (-Q) Q} ⊆ N ∧ IsOpen P ∧ C ⊆ P ∧
        P ⊆ β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} ∧
      ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
        ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
        Φ 0 = Diffeomorph.refl I M ∞ ∧
        (∀ t ∈ Icc (-δ) δ, MapsTo (Φ t) P
          (β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0})) ∧
        (∀ x ∈ P, IsIntegralCurveOn (fun t => B.symm (e (Φ t x)).1)
          (fun _ => saddleBandVectorField) (Icc (-δ) δ)) ∧
        (∀ x ∈ N, ∀ t ∈ Icc (-δ) δ, (e (Φ t x)).2 = (e x).2 + t) ∧
        (∀ τ ∈ Ioo (0 : ℝ) δ, ∀ σ : ℝ, σ ^ 2 = 1 →
          ∀ (G : Plane ≃ₜ Plane) (r : ℝ), 0 < r →
            (∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
              (B z ∈ interior (G '' closedBall 0 r) ↔
                c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
              (B z ∈ G '' closedBall 0 r ↔
                c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2)) →
            {x | (e x).2 = c + s + τ ∧ (e x).1 ∈ (G '' sphere 0 r) \
              B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} ⊆ N ∧
            (∀ t ∈ Icc (-δ) δ, ∀ x,
              (e x).2 = c + s + τ →
              (e x).1 ∈ (G '' sphere 0 r) \
                B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) →
              B.symm (e (Φ t x)).1 ∉
                Icc (-(h / 2)) (h / 2) ×ˢ Icc (-(Q / 2)) (Q / 2)) ∧
            ∀ t ∈ Icc (-δ) δ, 0 < τ + t →
              B (saddleBandLevelCurve s (τ + t) σ 0) ∉
                (fun x => (e (Φ t x)).1) ''
                  {x | (e x).2 = c + s + τ ∧ (e x).1 ∈ (G '' sphere 0 r) \
                    B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)}) ∧
        ∃ A : ℝ → (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
          ContDiff ℝ ∞ (fun p : ℝ × (Plane × ℝ) => A p.1 p.2) ∧
          ContDiff ℝ ∞ (fun p : ℝ × (Plane × ℝ) => (A p.1).symm p.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, Plane × ℝ) (Plane × ℝ) ∞ ∧
          (∀ t ∈ Icc (-δ) δ, ∀ x, A t (e x) = e (Φ t x) ∧
            (A t).symm (e (Φ t x)) = e x) ∧
          ∃ S : Set (Plane × ℝ), IsCompact S ∧ ∀ t,
            EqOn (A t) id Sᶜ ∧ EqOn (A t).symm id Sᶜ := by
  obtain ⟨d, hd, hdsh, δ, hδ, hδd, N, P, hN, hKN, hP, hCP, hPreg,
      Φ, hΦ, hΦi, hΦ0, hstay, hcurve, hheight, hav,
      A, hA, hAi, hA0, hAe, hsupport⟩ :=
    exists_saddle_closing_arc_transport_inter_rectangle hdim he B hU hβ hs hh hhb
      hbk hk hQ hQR hbox hgraph hcritical
  refine ⟨d, hd, hdsh, δ, hδ, hδd, N, P, hN, hKN, hP, hCP, hPreg,
    Φ, hΦ, hΦi, hΦ0, hstay, hcurve, hheight, ?_, A, hA, hAi, hA0, hAe, hsupport⟩
  intro τ hτ σ hσ G r hr hside
  have hh := hav τ hτ σ hσ G r hr hside
  exact ⟨hh.1, hh.2.2.1, hh.2.2.2⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SaddleCapTransport.lean ======
