-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/InwardDisplacement.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FlowRounding
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFlow
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.ScalarChainRule
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.ScalarFlow
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.SmoothFlow

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_relative_inward_displacement, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/InwardDisplacement.lean:12-84, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Remove all remaining zero-level intersections of a compact nonpositive
set, relative to a neighborhood of its selected edge. -/
theorem exists_relative_inward_displacement
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {b : M → ℝ} (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (hreg : ∀ x, b x = 0 → mvfderiv (𝓘(ℝ, F)) b x ≠ 0)
    {P K O : Set M} (hP : IsCompact P) (hK : IsCompact K)
    (hnonpos : ∀ x ∈ P, b x ≤ 0) (hKzero : ∀ x ∈ K, b x = 0)
    (hO : IsOpen O) (hKO : K ⊆ O)
    (hlocal : ∀ x ∈ P, x ∈ O → b x = 0 → x ∈ K) :
    ∃ D : Diffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, F)) M M ∞,
      (∀ x ∈ P, b (D x) = 0 ↔ x ∈ K) ∧
      ∃ W : Set M, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, D x = x := by
  let L : Set M := (P ∩ {x | b x = 0}) \ O
  have hL : IsCompact L :=
    (hP.inter_right (isClosed_eq hb.continuous continuous_const)).diff hO
  have hLK : Disjoint L K := by
    apply disjoint_left.mpr
    intro x hx hxK
    exact hx.2 (hKO hxK)
  obtain ⟨U, W, hU, hW, hLU, hKW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isCompact hL hK hLK
  obtain ⟨v, χ, V, hv, hχ, hvc, hV, hLV, -, hone, hder, hzero⟩ :=
    exists_compact_scalar_field hb hL hU hLU (fun x hx => hreg x hx.1.2)
  let w : (x : M) → TangentSpace (𝓘(ℝ, F)) x := fun x => -v x
  have hw : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) ∞
      (fun x => (⟨x, w x⟩ : TangentBundle (𝓘(ℝ, F)) M)) := hv.neg_section
  have hwc : IsCompact (closure {x | w x ≠ 0}) := by
    simpa only [w, neg_ne_zero] using hvc
  let G := NativeFlow.toFlow (hw.of_le (by simp)) hwc
  have hG : ContMDiff ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) ∞
      (fun p : M × ℝ => G p.2 p.1) := NativeFlow.contMDiff_toFlow hw hwc
  have hd (x : M) (t : ℝ) :
      HasDerivAt (fun u : ℝ => b (G u x)) (-(χ (G t x) ^ 2)) t := by
    have h := scalar_derivative_along_integralCurve hb
      (NativeFlow.isMIntegralCurve_toFlow (hw.of_le (by simp)) hwc x) t
    simpa only [G, Function.comp_def, w, map_neg, hder] using h
  have hdneg (x : M) (t : ℝ) :
      HasDerivAt (fun u : ℝ => -b (G u x)) (χ (G t x) ^ 2) t := by
    simpa only [neg_one_mul, neg_neg] using (hd x t).const_mul (-1)
  have hanti (x : M) : Antitone (fun t : ℝ => b (G t x)) :=
    antitone_of_deriv_nonpos (fun t => (hd x t).differentiableAt)
      (fun t => by rw [(hd x t).deriv]; exact neg_nonpos.mpr (sq_nonneg _))
  obtain ⟨N, -, hLN, r, hr, hstay⟩ := exists_uniform_flow_neighborhood G hL hV hLV
  let t : ℝ := r / 2
  have ht : 0 < t := half_pos hr
  have htr : |t| < r := by rw [abs_of_pos ht]; dsimp [t]; linarith
  let D := smoothInvariantFlowShift G hG (fun _ => t) contMDiff_const (fun _ _ => rfl)
  have hfix (x : M) (hx : x ∈ W) : D x = x := by
    have hxU : x ∉ U := fun hu => disjoint_left.mp hUW hu hx
    exact NativeFlow.flow_fixed_of_zero (hw.of_le (by simp)) hwc
      (by simp only [w, hzero x hxU, neg_zero]) t
  refine ⟨D, ?_, W, hW, hKW, hfix⟩
  intro x hx
  constructor
  · intro hDx
    by_contra hxK
    have hle : b (D x) ≤ b x := by
      change b (G t x) ≤ b x
      have h := hanti x ht.le
      simpa only [G.map_zero_apply] using h
    have hx0 : b x = 0 := le_antisymm (hnonpos x hx) (by rw [hDx] at hle; exact hle)
    have hxL : x ∈ L := ⟨⟨hx, hx0⟩, fun hxO => hxK (hlocal x hx hxO hx0)⟩
    have he := flow_height_eq_add G (a := fun x => -b x) hdneg
      (χ := fun x => χ x ^ 2) (W := V)
      (fun x hx => by rw [hone x hx, one_pow]) hr (hstay x (hLN hxL)) htr
    change -b (D x) = -b x + t at he
    rw [hDx, hx0] at he
    linarith
  · intro hxK
    rw [hfix x (hKW hxK), hKzero x hxK]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
