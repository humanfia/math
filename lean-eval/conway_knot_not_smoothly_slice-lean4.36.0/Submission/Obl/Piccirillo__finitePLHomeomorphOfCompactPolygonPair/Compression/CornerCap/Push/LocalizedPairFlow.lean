-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/LocalizedPairFlow.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FlowRounding
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFields
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFlow
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeOpen
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.ScalarChainRule
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothFlow

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.RelativePairFlows, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/LocalizedPairFlow.lean:16-47, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- A diagonal flow and a copy supported near a selected compact part of the
corner, agreeing for a uniform time near that compact set. -/
structure RelativePairFlows (a b : M → ℝ) (K U : Set M) where
  G : Flow ℝ M
  J : Flow ℝ M
  χ : M → ℝ
  η : M → ℝ
  smoothJ : ContMDiff ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) ∞
    (fun p : M × ℝ => J p.2 p.1)
  derivGa : ∀ x t, HasDerivAt (fun u : ℝ => a (G u x)) (χ (G t x)) t
  derivGb : ∀ x t, HasDerivAt (fun u : ℝ => b (G u x)) (χ (G t x)) t
  derivJa : ∀ x t, HasDerivAt (fun u : ℝ => a (J u x)) (η (J t x)) t
  derivJb : ∀ x t, HasDerivAt (fun u : ℝ => b (J u x)) (η (J t x)) t
  bound : ∀ x, η x ∈ Icc 0 1
  W : Set M
  openW : IsOpen W
  cornerW : {x | a x = 0 ∧ b x = 0} ⊆ W
  oneW : ∀ x ∈ W, χ x = 1
  chartsW : ∀ x ∈ W,
    ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
      x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y)
  N : Set M
  compactN : IsCompact N
  subsetU : N ⊆ U
  fixed : ∀ x ∉ N, ∀ t, J t x = x
  Z : Set M
  openZ : IsOpen Z
  subsetZ : K ⊆ Z
  r : ℝ
  pos : 0 < r
  agree : ∀ x ∈ Z, ∀ t : ℝ, |t| < r →
    J t x = G t x ∧ a (G t x) = a x + t ∧ b (G t x) = b x + t

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Filter Topology Manifold
open scoped ContDiff
variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_relativePairFlows, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/LocalizedPairFlow.lean:49-147, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Filter Topology Manifold Mathoverflow1973 | open scoped ContDiff | variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace F M]
/-- Localize the same native vector field, so that undoing the first flow
restores boundary points exactly, including their tangential coordinate. -/
theorem exists_relativePairFlows
    [FiniteDimensional ℝ F] [IsManifold (𝓘(ℝ, F)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {a b : M → ℝ}
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (hC : IsCompact {x | a x = 0 ∧ b x = 0})
    (hcharts : ∀ x, a x = 0 → b x = 0 →
      ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
        x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y))
    {K U : Set M} (hK : IsCompact K) (hKC : K ⊆ {x | a x = 0 ∧ b x = 0})
    (hU : IsOpen U) (hKU : K ⊆ U) :
    Nonempty (RelativePairFlows (F := F) a b K U) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace F M
  obtain ⟨Uc, hUc, hCUc, hchartUc⟩ := exists_pair_chart_neighborhood
    (K := {x | a x = 0 ∧ b x = 0}) (fun x hx => hcharts x hx.1 hx.2)
  obtain ⟨v, χ, W, hv, hvc, hW, hCW, hone, hder, -, hχ, hχbound⟩ :=
    exists_compact_pair_field_bounded ha hb hC hUc hCUc hchartUc (1, 1)
  let G := NativeFlow.toFlow (hv.of_le (by simp)) hvc
  have hGa (x : M) (t : ℝ) : HasDerivAt (fun u : ℝ => a (G u x)) (χ (G t x)) t := by
    have h := scalar_derivative_along_integralCurve ha
      (NativeFlow.isMIntegralCurve_toFlow (hv.of_le (by simp)) hvc x) t
    simpa only [G, Function.comp_def, (hder _).1, mul_one] using h
  have hGb (x : M) (t : ℝ) : HasDerivAt (fun u : ℝ => b (G u x)) (χ (G t x)) t := by
    have h := scalar_derivative_along_integralCurve hb
      (NativeFlow.isMIntegralCurve_toFlow (hv.of_le (by simp)) hvc x) t
    simpa only [G, Function.comp_def, (hder _).2, mul_one] using h
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK (hU.inter hW)
    (subset_inter hKU (hKC.trans hCW))
  obtain ⟨N, hN, hLN, hNU⟩ := exists_compact_between hL (hU.inter hW) hLU
  obtain ⟨β, hβ, hβbound, hsupp, hβone⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := 𝓘(ℝ, F)) (n := ⊤) isOpen_interior hL.isClosed hLN
  let w : (x : M) → TangentSpace (𝓘(ℝ, F)) x := fun x => β x • v x
  have hw : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
      (fun x => (⟨x, w x⟩ : TangentBundle (𝓘(ℝ, F)) M)) := hβ.smul_section hv
  have hwc : IsCompact (closure {x | w x ≠ 0}) := by
    apply hvc.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx hzero
    exact hx (by simp only [w, hzero, smul_zero])
  let J := NativeFlow.toFlow (hw.of_le (by simp)) hwc
  let η : M → ℝ := fun x => β x * χ x
  have hJa (x : M) (t : ℝ) : HasDerivAt (fun u : ℝ => a (J u x)) (η (J t x)) t := by
    have h := scalar_derivative_along_integralCurve ha
      (NativeFlow.isMIntegralCurve_toFlow (hw.of_le (by simp)) hwc x) t
    simpa only [J, Function.comp_def, w, map_smul, smul_eq_mul, (hder _).1, mul_one, η] using h
  have hJb (x : M) (t : ℝ) : HasDerivAt (fun u : ℝ => b (J u x)) (η (J t x)) t := by
    have h := scalar_derivative_along_integralCurve hb
      (NativeFlow.isMIntegralCurve_toFlow (hw.of_le (by simp)) hwc x) t
    simpa only [J, Function.comp_def, w, map_smul, smul_eq_mul, (hder _).2, mul_one, η] using h
  have hη (x : M) : η x ∈ Icc 0 1 := by
    obtain ⟨hβ0, hβ1⟩ := hβbound (mem_range_self x)
    obtain ⟨hχ0, hχ1⟩ := hχbound (mem_range_self x)
    exact ⟨mul_nonneg hβ0 hχ0, mul_le_one₀ hβ1 hχ0 hχ1⟩
  have hfixed (x : M) (hx : x ∉ N) (t : ℝ) : J t x = x := by
    have hb0 : β x = 0 := by
      apply Function.notMem_support.mp
      rw [hsupp]
      exact fun h => hx (interior_subset h)
    exact NativeFlow.flow_fixed_of_zero (hw.of_le (by simp)) hwc
      (by simp only [w, hb0, zero_smul]) t
  obtain ⟨Z, hZ, hKZ, r, hr, hstay⟩ := exists_uniform_flow_neighborhood G hK
    (isOpen_interior.inter hW) (subset_inter hKL (hKC.trans hCW))
  refine ⟨{
    G := G
    J := J
    χ := χ
    η := η
    smoothJ := NativeFlow.contMDiff_toFlow hw hwc
    derivGa := hGa
    derivGb := hGb
    derivJa := hJa
    derivJb := hJb
    bound := hη
    W := W ∩ Uc
    openW := hW.inter hUc
    cornerW := subset_inter hCW hCUc
    oneW := fun x hx => hone x hx.1
    chartsW := fun x hx => hchartUc x hx.2
    N := N
    compactN := hN
    subsetU := fun x hx => (hNU hx).1
    fixed := hfixed
    Z := Z
    openZ := hZ
    subsetZ := hKZ
    r := r
    pos := hr
    agree := ?_ }⟩
  intro x hx t ht
  have heq (u : ℝ) (hu : |u| < r) : w (G u x) = v (G u x) := by
    have hβ1 := (hβone (G u x)).mp (interior_subset (hstay x hx u hu).1)
    simp only [w, hβ1, one_smul]
  refine ⟨native_flow_eq_of_field_eq_along (hv.of_le (by simp)) (hw.of_le (by simp))
    hvc hwc hr x heq ht, ?_, ?_⟩
  · exact flow_height_eq_add G hGa hone hr (fun u hu => (hstay x hx u hu).2) ht
  · exact flow_height_eq_add G hGb hone hr (fun u hu => (hstay x hx u hu).2) ht

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
