-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCoordinates.lean.
import Mathlib

/-! Local smooth coordinates retaining one or two prescribed transverse
defining functions for a three-dimensional region. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates

open Set Function Filter Manifold Topology
open scoped ContDiff

-- Adapted from LeanPool.HopfProblem, Recognition/Smale1.lean,
-- private SmoothMorseLemma.exists_partialDiffeomorph_of_contDiffOn.
theorem smooth_inverse_chart {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (a : E)
    (ha : a ∈ U) (f' : E ≃L[ℝ] F) (hderiv : HasFDerivAt f (f' : E →L[ℝ] F) a) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞,
      a ∈ e.source ∧ e.source ⊆ U ∧ ∀ x : E, e x = f x := by
  have hfa : ContDiffAt ℝ ∞ f a := hf.contDiffAt (hU.mem_nhds ha)
  have hdc : ContinuousAt (fderiv ℝ f) a :=
    (hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds ha)
  have hinv : {x : E | ∃ l : E ≃L[ℝ] F, (l : E →L[ℝ] F) = fderiv ℝ f x} ∈ 𝓝 a := by
    have hn := f'.nhds
    rw [← hderiv.fderiv] at hn
    exact hdc.preimage_mem_nhds hn
  obtain ⟨W, hWsub, hWopen, haW⟩ := mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds ha) hinv)
  let e : OpenPartialHomeomorph E F := (hfa.toOpenPartialHomeomorph f hderiv (by simp)).restr W
  have heW : e.source ⊆ W := by
    intro x hx
    change x ∈ ((hfa.toOpenPartialHomeomorph f hderiv (by simp)).restr W).source at hx
    rw [OpenPartialHomeomorph.restr_source' _ _ hWopen] at hx
    exact hx.2
  have heU : e.source ⊆ U := fun x hx => (hWsub (heW hx)).1
  have hae : a ∈ e.source := by
    change a ∈ ((hfa.toOpenPartialHomeomorph f hderiv (by simp)).restr W).source
    rw [OpenPartialHomeomorph.restr_source' _ _ hWopen]
    exact ⟨hfa.mem_toOpenPartialHomeomorph_source hderiv (by simp), haW⟩
  refine
    ⟨{  toPartialEquiv := e.toPartialEquiv
        open_source := e.open_source
        open_target := e.open_target
        contMDiffOn_toFun := ?_
        contMDiffOn_invFun := ?_ }, hae, heU, fun _ => rfl⟩
  · change ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f e.source
    exact (hf.mono heU).contMDiffOn
  · apply ContDiffOn.contMDiffOn
    intro y hy
    have hxW := heW (e.map_target hy)
    obtain ⟨hxU, l, hl⟩ := hWsub hxW
    have hfx : ContDiffAt ℝ ∞ f (e.symm y) := hf.contDiffAt (hU.mem_nhds hxU)
    have hdx : HasFDerivAt f (l : E →L[ℝ] F) (e.symm y) := by
      rw [hl]
      exact (hfx.differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy hdx hfx).contDiffWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.E, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/Region.lean:9-9, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology
abbrev E := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.surjective_pair_of_not_smul, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerLinear.lean:12-38, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin
/-- The two independent face differentials prescribe arbitrary two heights. -/
theorem surjective_pair_of_not_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : F →L[ℝ] ℝ) (hA : A ≠ 0) (hB : ∀ c : ℝ, B ≠ c • A) :
    Function.Surjective (A.prod B) := by
  have hAv : ∃ v, A v ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  obtain ⟨v, hv⟩ := hAv
  let w : F := (A v)⁻¹ • v
  have hw : A w = 1 := by simp [w, hv]
  have hker : ∃ u, A u = 0 ∧ B u ≠ 0 := by
    by_contra! h
    apply hB (B w)
    ext x
    have hx : A (x - A x • w) = 0 := by simp [hw]
    have he := h (x - A x • w) hx
    simp only [map_sub, map_smul, smul_eq_mul] at he
    simpa only [smul_apply, smul_eq_mul, mul_comm] using sub_eq_zero.mp he
  obtain ⟨u, huA, huB⟩ := hker
  rintro ⟨a, b⟩
  refine ⟨a • w + ((b - a * B w) / B u) • u, ?_⟩
  apply Prod.ext
  · simp [hw, huA]
  · change B (a • w + ((b - a * B w) / B u) • u) = b
    simp only [map_add, map_smul, smul_eq_mul]
    rw [div_mul_cancel₀ _ huB]
    ring

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_submersion_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerChart.lean:18-54, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Mathoverflow1973 | open scoped ContDiff
/-- Smooth submersion coordinates, retaining the value of the submersion as
the first coordinate. The construction generalizes the scalar-height proof in
`LeanPool.HopfProblem`, `Recognition/Smale1.lean`,
`Smale.RegularLevel.exists_height_partialDiffeomorph`; the smooth inverse
function theorem used below is imported from that same module. -/
theorem exists_submersion_chart
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {f : F → G} {U : Set F} {x : F} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hsurj : Function.Surjective (fderiv ℝ f x)) :
    ∃ φ : OpenPartialHomeomorph F (G × (fderiv ℝ f x).ker),
      x ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ y, (φ y).1 = f y) ∧ φ x = (f x, 0) := by
  let L := fderiv ℝ f x
  have hs : HasStrictFDerivAt f L x :=
    (hf.contDiffAt (hU.mem_nhds hx)).hasStrictFDerivAt_fderiv (by simp)
  have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hk : L.ker.ClosedComplemented := L.ker_closedComplemented_of_finiteDimensional_range
  let D := hs.implicitFunctionDataOfComplemented f L hr hk
  have hD : ContDiffOn ℝ ∞ D.prodFun U := by
    apply hf.prodMk
    change ContDiffOn ℝ ∞ (fun y => Classical.choose hk (y - x)) U
    exact (Classical.choose hk).contDiff.comp_contDiffOn
      (contDiffOn_id.sub contDiffOn_const)
  obtain ⟨B,hB⟩ := D.isInvertible_fderiv_prodFun
  obtain ⟨Φ, hΦ, hΦU, hΦf⟩ := smooth_inverse_chart hU hD x hx B
    (by rw [hB]; exact ((hD.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
  refine ⟨Φ.toOpenPartialHomeomorph, hΦ, hΦU,
    Φ.contMDiffOn.contDiffOn, Φ.symm.contMDiffOn.contDiffOn, ?_, ?_⟩
  · intro y
    change (Φ y).1 = f y
    rw [hΦf]
    rfl
  · change Φ x = (f x, 0)
    rw [hΦf]
    change (f x, Classical.choose hk (x - x)) = (f x, 0)
    simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_corner_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerChart.lean:56-73, lib 73afa41051ce.
--   where it stands there: section | section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Mathoverflow1973 | open scoped ContDiff
/-- The two defining functions are independent coordinates at a transverse
corner. The remaining coordinate is their common derivative kernel. -/
theorem exists_corner_chart
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ρ ψ : F → ℝ} {U : Set F} {x : F} (hU : IsOpen U) (hx : x ∈ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hρreg : fderiv ℝ ρ x ≠ 0)
    (htrans : ∀ c : ℝ, fderiv ℝ ψ x ≠ c • fderiv ℝ ρ x) :
    ∃ φ : OpenPartialHomeomorph F
        ((ℝ × ℝ) × (fderiv ℝ (fun y => (ρ y, ψ y)) x).ker),
      x ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ y, (φ y).1 = (ρ y, ψ y)) ∧ φ x = ((ρ x, ψ x), 0) := by
  apply exists_submersion_chart hU hx (hρ.prodMk hψ)
  have hρd := ((hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hψd := ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  rw [(hρd.prodMk hψd).fderiv]
  exact surjective_pair_of_not_smul _ _ hρreg htrans

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_three_dimensional_corner_chart, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/CornerCoordinates.lean:11-48, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set | open scoped ContDiff
/-- The two face heights and a real coordinate along their intersection form
a smooth chart in dimension three. -/
theorem exists_three_dimensional_corner_chart {ρ ψ : E → ℝ} {U : Set E} {x : E} (hU : IsOpen U) (hx : x ∈ U)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hρreg : fderiv ℝ ρ x ≠ 0)
    (htrans : ∀ c : ℝ, fderiv ℝ ψ x ≠ c • fderiv ℝ ρ x) :
    ∃ φ : OpenPartialHomeomorph E ((ℝ × ℝ) × ℝ),
      x ∈ φ.source ∧ φ.source ⊆ U ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ y, (φ y).1 = (ρ y, ψ y)) ∧ φ x = ((ρ x, ψ x), 0) := by
  obtain ⟨φ, hxφ, hφU, hφ, hφs, hfirst, hcenter⟩ :=
    exists_corner_chart hU hx hρ hψ hρreg htrans
  let L := fderiv ℝ (fun y => (ρ y, ψ y)) x
  have hsurj : Function.Surjective L := by
    have hρd := ((hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hψd := ((hψ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    dsimp [L]
    rw [(hρd.prodMk hψd).fderiv]
    exact surjective_pair_of_not_smul _ _ hρreg htrans
  have hdim : Module.finrank ℝ L.ker = Module.finrank ℝ ℝ := by
    have h := L.toLinearMap.finrank_range_add_finrank_ker
    change Module.finrank ℝ L.range + Module.finrank ℝ L.ker = Module.finrank ℝ E at h
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp [E, Module.finrank_prod] at h ⊢
    omega
  let k : L.ker ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq hdim
  let K : ((ℝ × ℝ) × L.ker) ≃L[ℝ] ((ℝ × ℝ) × ℝ) :=
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr k
  let Φ := φ.trans K.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨Φ, ⟨hxφ, mem_univ _⟩, fun y hy => hφU hy.1, ?_, ?_, ?_, ?_⟩
  · exact K.contDiff.comp_contDiffOn (hφ.mono (fun _ hy => hy.1))
  · apply hφs.comp K.symm.contDiff.contDiffOn
    exact fun y hy => hy.2
  · exact hfirst
  · change K (φ x) = _
    rw [hcenter]
    change ((ρ x, ψ x), k 0) = _
    rw [map_zero]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCoordinates
