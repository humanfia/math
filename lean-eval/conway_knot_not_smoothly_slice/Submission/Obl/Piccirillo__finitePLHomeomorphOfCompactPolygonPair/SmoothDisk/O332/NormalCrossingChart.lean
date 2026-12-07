import Mathlib

noncomputable section

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
section LocalChart
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_smooth_chart_of_contDiffOn, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean:27-65, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
/-- Inverse function theorem chart of a map smooth on an open set, with source inside that set,
the map itself as forward map and smooth inverse on the whole target. -/
theorem exists_smooth_chart_of_contDiffOn {F : X → Y} {W : Set X} (hW : IsOpen W)
    (hF : ContDiffOn ℝ ∞ F W) {a : X} (ha : a ∈ W) {A : X ≃L[ℝ] Y}
    (hA : HasFDerivAt F (A : X →L[ℝ] Y) a) :
    ∃ e : OpenPartialHomeomorph X Y, a ∈ e.source ∧ e.source ⊆ W ∧ (∀ p, e p = F p) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hFa : ContDiffAt ℝ ∞ F a := hF.contDiffAt (hW.mem_nhds ha)
  let e₀ := hFa.toOpenPartialHomeomorph F hA (by simp)
  have ha₀ : a ∈ e₀.source := hFa.mem_toOpenPartialHomeomorph_source hA (by simp)
  -- points of `W` where the derivative is invertible
  let O := {p | p ∈ W ∧ (fderiv ℝ F p).IsInvertible}
  have hO : IsOpen O := by
    have hc : ContinuousOn (fderiv ℝ F) W := hF.continuousOn_fderiv_of_isOpen hW (by simp)
    have := hc.isOpen_inter_preimage hW
      (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := X) (F := Y))
    convert this using 1
    ext p
    exact Iff.rfl
  have haO : a ∈ O := ⟨ha, A, hA.fderiv.symm⟩
  let e := e₀.restrOpen O hO
  have he : ∀ p, e p = F p := fun p => rfl
  refine ⟨e, ⟨ha₀, haO⟩, fun p hp => hp.2.1, he, ?_, ?_⟩
  · intro p hp
    exact ((hF p hp.2.1).contDiffAt (hW.mem_nhds hp.2.1)).contDiffWithinAt.congr
      (fun q _ => he q) (he p)
  · intro y hy
    have hp : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨L, hL⟩ := hp.2.2
    have hFd : HasFDerivAt F (fderiv ℝ F (e.symm y)) (e.symm y) :=
      ((hF _ hp.2.1).differentiableWithinAt (by simp)).differentiableAt
        (hW.mem_nhds hp.2.1) |>.hasFDerivAt
    have hed : HasFDerivAt e (L : X →L[ℝ] Y) (e.symm y) := by
      rw [hL]
      exact hFd.congr_of_eventuallyEq (Eventually.of_forall fun q => he q)
    have hec : ContDiffAt ℝ ∞ e (e.symm y) :=
      ((hF _ hp.2.1).contDiffAt (hW.mem_nhds hp.2.1)).congr_of_eventuallyEq
        (Eventually.of_forall fun q => he q)
    exact (e.contDiffAt_symm hy hed hec).contDiffWithinAt

end LocalChart
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.E3, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean:69-69, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
abbrev E3 := EuclideanSpace ℝ (Fin 3)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
section Crossing
open Module

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_kernel_complement, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean:75-99, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
/-- A surjection `E3 → ℝ × ℝ` is completed to an injection by the inner product with a vector
of its kernel. -/
theorem exists_kernel_complement (P : E3 →L[ℝ] ℝ × ℝ) (hP : Surjective P) :
    ∃ n : E3, P n = 0 ∧ ∀ y, P y = 0 → inner ℝ n y = 0 → y = 0 := by
  let Pl : E3 →ₗ[ℝ] ℝ × ℝ := P
  have hrange : finrank ℝ (LinearMap.range Pl) = 2 := by
    rw [LinearMap.range_eq_top.mpr hP, finrank_top]
    simp
  have hker : finrank ℝ (LinearMap.ker Pl) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker Pl
    rw [hrange, finrank_euclideanSpace_fin] at this
    omega
  have hne : LinearMap.ker Pl ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hker
    exact zero_ne_one hker
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨n, hn, fun y hy hny => ?_⟩
  have hn' : (⟨n, hn⟩ : LinearMap.ker Pl) ≠ 0 := fun h => hn0 (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hker hn' ⟨y, hy⟩
  have hcy : c • n = y := congrArg Subtype.val hc
  rw [← hcy, inner_smul_right, mul_eq_zero] at hny
  rcases hny with h | h
  · rw [← hcy, h, zero_smul]
  · exact absurd (inner_self_eq_zero.mp h) hn0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_equiv_of_injective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean:101-106, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
/-- A linear map `E3 → ℂ × ℝ` that is injective is an isomorphism. -/
theorem exists_equiv_of_injective (A : E3 →L[ℝ] ℂ × ℝ) (hA : Injective A) :
    ∃ A' : E3 ≃L[ℝ] ℂ × ℝ, (A' : E3 →L[ℝ] ℂ × ℝ) = A := by
  have hd : finrank ℝ E3 = finrank ℝ (ℂ × ℝ) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact ⟨(A.toLinearMap.linearEquivOfInjective hA hd).toContinuousLinearEquiv, rfl⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_normalCrossingChart, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean:108-163, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
/-- **Normal crossing chart** at an interior crossing: two smooth sheet functions with
independent differentials at `y₀` are the coordinates `t` and `Im` of one smooth chart. -/
theorem exists_normalCrossingChart {u₁ u₂ : E3 → ℝ} {W : Set E3} (hW : IsOpen W)
    (hu₁ : ContDiffOn ℝ ∞ u₁ W) (hu₂ : ContDiffOn ℝ ∞ u₂ W) {y₀ : E3} (hy₀ : y₀ ∈ W)
    (h₁ : u₁ y₀ = 0) (h₂ : u₂ y₀ = 0)
    (htr : Surjective fun v : E3 => (fderiv ℝ u₁ y₀ v, fderiv ℝ u₂ y₀ v)) :
    ∃ φ : OpenPartialHomeomorph E3 (ℂ × ℝ), y₀ ∈ φ.source ∧ φ.source ⊆ W ∧ φ y₀ = (0, 0) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.source, (φ y).2 = u₁ y ∧ (φ y).1.im = u₂ y := by
  set L₁ := fderiv ℝ u₁ y₀
  set L₂ := fderiv ℝ u₂ y₀
  have hd₁ : HasFDerivAt u₁ L₁ y₀ :=
    ((hu₁ y₀ hy₀).differentiableWithinAt (by simp)).differentiableAt
      (hW.mem_nhds hy₀) |>.hasFDerivAt
  have hd₂ : HasFDerivAt u₂ L₂ y₀ :=
    ((hu₂ y₀ hy₀).differentiableWithinAt (by simp)).differentiableAt
      (hW.mem_nhds hy₀) |>.hasFDerivAt
  obtain ⟨n, hn, hninj⟩ := exists_kernel_complement (L₁.prod L₂) htr
  let F : E3 → ℂ × ℝ := fun y =>
    (Complex.equivRealProdCLM.symm (inner ℝ n (y - y₀), u₂ y), u₁ y)
  let A : E3 →L[ℝ] ℂ × ℝ :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((innerSL ℝ n).prod L₂)).prod L₁
  have hAinj : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : L₁ y = 0 := congrArg Prod.snd hy
    have h23 : Complex.equivRealProdCLM.symm (inner ℝ n y, L₂ y) = 0 := congrArg Prod.fst hy
    have h2 : inner ℝ n y = 0 := by
      have := congrArg Complex.re h23
      simpa using this
    have h3 : L₂ y = 0 := by
      have := congrArg Complex.im h23
      simpa using this
    exact hninj y (Prod.ext h1 h3) h2
  obtain ⟨A', hA'⟩ := exists_equiv_of_injective A hAinj
  have hFc : ContDiffOn ℝ ∞ F W :=
    ((Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      ((((innerSL ℝ n).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn).prodMk hu₂)).prodMk
        hu₁)
  have hFd : HasFDerivAt F (A' : E3 →L[ℝ] ℂ × ℝ) y₀ := by
    rw [hA']
    have hin : HasFDerivAt (fun y : E3 => inner ℝ n (y - y₀)) (innerSL ℝ n) y₀ := by
      have hfun : (fun y : E3 => inner ℝ n (y - y₀)) =
          fun y => innerSL ℝ n y - inner ℝ n y₀ := by
        funext y
        simp [inner_sub_right]
      rw [hfun]
      exact ((innerSL ℝ n).hasFDerivAt).sub_const _
    exact (Complex.equivRealProdCLM.symm.hasFDerivAt.comp y₀ (hin.prodMk hd₂)).prodMk hd₁
  obtain ⟨e, hy₀e, heW, he, hes, hes'⟩ := exists_smooth_chart_of_contDiffOn hW hFc hy₀ hFd
  refine ⟨e, hy₀e, heW, ?_, hes, hes', fun y _ => ⟨?_, ?_⟩⟩
  · rw [he]
    simp [F, h₁, h₂]
  · rw [he]
  · rw [he]
    simp [F]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_normalCrossingChart_boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalCrossingChart.lean:165-219, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o273/x0477, hs_level_loop_theorem_smooth_neat_surface_disk/NormalCrossingChart.lean.
/-- **Normal crossing chart** at a crossing on the level `ρ = 0`: with `dρ, du₂, du₁`
independent, the chart reads `s • ρ`, `u₂`, `u₁` as `Re`, `Im`, `t`. -/
theorem exists_normalCrossingChart_boundary {u₁ u₂ ρ : E3 → ℝ} {W : Set E3} (hW : IsOpen W)
    (hu₁ : ContDiffOn ℝ ∞ u₁ W) (hu₂ : ContDiffOn ℝ ∞ u₂ W) (hρ : ContDiff ℝ ∞ ρ)
    {y₀ : E3} (hy₀ : y₀ ∈ W) (h₁ : u₁ y₀ = 0) (h₂ : u₂ y₀ = 0) (hρ₀ : ρ y₀ = 0)
    {s : ℝ} (hs : s ≠ 0)
    (htr : Injective fun v : E3 => (fderiv ℝ ρ y₀ v, fderiv ℝ u₂ y₀ v, fderiv ℝ u₁ y₀ v)) :
    ∃ φ : OpenPartialHomeomorph E3 (ℂ × ℝ), y₀ ∈ φ.source ∧ φ.source ⊆ W ∧ φ y₀ = (0, 0) ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
        ∀ y ∈ φ.source, (φ y).2 = u₁ y ∧ (φ y).1.im = u₂ y ∧ (φ y).1.re = s * ρ y := by
  set L₁ := fderiv ℝ u₁ y₀
  set L₂ := fderiv ℝ u₂ y₀
  set R := fderiv ℝ ρ y₀
  have hd₁ : HasFDerivAt u₁ L₁ y₀ :=
    ((hu₁ y₀ hy₀).differentiableWithinAt (by simp)).differentiableAt
      (hW.mem_nhds hy₀) |>.hasFDerivAt
  have hd₂ : HasFDerivAt u₂ L₂ y₀ :=
    ((hu₂ y₀ hy₀).differentiableWithinAt (by simp)).differentiableAt
      (hW.mem_nhds hy₀) |>.hasFDerivAt
  have hdρ : HasFDerivAt ρ R y₀ := (hρ.differentiable (by simp)).differentiableAt.hasFDerivAt
  let F : E3 → ℂ × ℝ := fun y => (Complex.equivRealProdCLM.symm (s * ρ y, u₂ y), u₁ y)
  let A : E3 →L[ℝ] ℂ × ℝ :=
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((s • R).prod L₂)).prod L₁
  have hAinj : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : L₁ y = 0 := congrArg Prod.snd hy
    have h23 : Complex.equivRealProdCLM.symm ((s • R) y, L₂ y) = 0 := congrArg Prod.fst hy
    have h2 : s * R y = 0 := by
      have := congrArg Complex.re h23
      simpa using this
    have h3 : L₂ y = 0 := by
      have := congrArg Complex.im h23
      simpa using this
    have hR : R y = 0 := (mul_eq_zero.mp h2).resolve_left hs
    apply htr
    simp only [map_zero]
    rw [hR, h3, h1]
  obtain ⟨A', hA'⟩ := exists_equiv_of_injective A hAinj
  have hFc : ContDiffOn ℝ ∞ F W :=
    ((Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      (((contDiff_const.mul hρ).contDiffOn).prodMk hu₂)).prodMk hu₁)
  have hFd : HasFDerivAt F (A' : E3 →L[ℝ] ℂ × ℝ) y₀ := by
    rw [hA']
    exact (Complex.equivRealProdCLM.symm.hasFDerivAt.comp y₀
      ((hdρ.const_mul s).prodMk hd₂)).prodMk hd₁
  obtain ⟨e, hy₀e, heW, he, hes, hes'⟩ := exists_smooth_chart_of_contDiffOn hW hFc hy₀ hFd
  refine ⟨e, hy₀e, heW, ?_, hes, hes', fun y _ => ⟨?_, ?_, ?_⟩⟩
  · rw [he]
    simp [F, h₁, h₂, hρ₀]
  · rw [he]
  · rw [he]
    simp [F]
  · rw [he]
    simp [F]

end Crossing
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
