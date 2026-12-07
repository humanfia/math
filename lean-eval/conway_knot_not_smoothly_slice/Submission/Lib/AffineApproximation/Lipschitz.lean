-- Adapted from: here:o069
import Submission.Lib.CubicalNeighborhood.Cuts
import Mathlib.Analysis.Calculus.MeanValue

namespace Submission.Lib.AffineApproximation

open Set Filter LeanEval.KnotTheory Submission.Lib.CubicalNeighborhood
open scoped Topology NNReal

/-- A uniform distance bound from each point to its sufficiently near neighbors
on a convex set extends along every segment to the same global bound. -/
theorem lipschitzOn_of_eventually_dist_le {E Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [PseudoMetricSpace Y] {K : Set E} (hK : Convex ℝ K)
    {f : E → Y} (hf : Continuous f) {k : ℝ≥0}
    (hloc : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, dist (f y) (f x) ≤ k * dist y x) :
    LipschitzOnWith k f K := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy x hx
  let γ : ℝ → E := AffineMap.lineMap x y
  have hγ : Continuous γ := (lipschitzWith_lineMap (𝕜 := ℝ) x y).continuous
  have hstay : MapsTo γ (Icc 0 1) K := hK.mapsTo_lineMap hx hy
  let S := {t : ℝ | dist (f (γ t)) (f x) ≤ k * t * dist x y}
  have hclosed : IsClosed S := isClosed_le ((hf.comp hγ).dist continuous_const)
    ((continuous_const.mul continuous_id).mul continuous_const)
  have hstart : (0 : ℝ) ∈ S := by simp [S, γ]
  have hfull : Icc (0 : ℝ) 1 ⊆ S := by
    apply (hclosed.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin hstart
    rintro t ⟨ht, ht₀, ht₁⟩
    have hdist := eventually_nhdsWithin_iff.mp (hloc (γ t) (hstay ⟨ht₀, ht₁.le⟩))
    have hnear := hγ.continuousAt.tendsto.eventually hdist
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht₁)] with u hu htu hu₁
    have htu' : t < u := htu
    have hstep := hu (hstay ⟨ht₀.trans htu'.le, le_of_lt hu₁⟩)
    rw [show dist (γ u) (γ t) = (u-t)*dist x y by
      change dist (AffineMap.lineMap x y u) (AffineMap.lineMap x y t) = _
      rw [dist_lineMap_lineMap, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu'.le)]] at hstep
    change dist (f (γ t)) (f x) ≤ k * t * dist x y at ht
    change dist (f (γ u)) (f x) ≤ k * u * dist x y
    calc
      _ ≤ dist (f (γ u)) (f (γ t)) + dist (f (γ t)) (f x) := dist_triangle ..
      _ ≤ k * ((u-t)*dist x y) + k*t*dist x y := add_le_add hstep ht
      _ = _ := by ring
  have he := hfull (right_mem_Icc.mpr zero_le_one)
  simpa [S, γ, dist_comm x y] using he

/-- Every sufficiently close point has the old point in its closed sign cell. -/
theorem eventually_keepsSigns (F : Finset Cut) (x : R3) :
    ∀ᶠ y in 𝓝 x, KeepsSigns F y x := by
  classical
  apply (F.eventually_all).mpr
  intro L hL
  by_cases hx : 0 ≤ L x
  · exact Eventually.of_forall (fun _ _ => hx)
  · filter_upwards [(L.continuous_of_finiteDimensional.continuousAt.eventually_lt_const
        (lt_of_not_ge hx))] with y hy h
    exact (hy.not_ge h).elim

/-- Lipschitz estimates on individual closed sign cells retain their constant
across all cell interfaces. -/
theorem lipschitzOn_of_sign_cells {Y : Type*} [PseudoMetricSpace Y] (F : Finset Cut)
    {K : Set R3} (hK : Convex ℝ K) {f : R3 → Y} (hf : Continuous f) {k : ℝ≥0}
    (h : ∀ x ∈ K, LipschitzOnWith k f (K ∩ {z | KeepsSigns F x z})) :
    LipschitzOnWith k f K := by
  apply lipschitzOn_of_eventually_dist_le hK hf
  intro x hx
  filter_upwards [(eventually_keepsSigns F x).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hyK
  exact (h y hyK).dist_le_mul _ ⟨hyK, fun _ _ h => h⟩ _ ⟨hx, hy⟩

/-- A closed sign cell is an intersection of closed affine half-spaces. -/
theorem convex_sign_cell (F : Finset Cut) (x : R3) : Convex ℝ {z | KeepsSigns F x z} := by
  intro y hy z hz a b ha hb hab L hL hx
  have hc := (convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage L
  exact hc (hy L hL hx) (hz L hL hx) ha hb hab

/-- Smooth formulas may have different derivatives on the two sides of a cut.
A common bound on their operator norms still controls the complete map. -/
theorem lipschitzOn_of_cell_derivatives {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Finset Cut) {K : Set R3} (hK : Convex ℝ K) {f : R3 → Y}
    (hf : Continuous f) {k : ℝ≥0}
    (h : ∀ x ∈ K, ∃ (u : R3 → Y) (D : R3 → R3 →L[ℝ] Y),
      EqOn f u (K ∩ {z | KeepsSigns F x z}) ∧
        ∀ z ∈ K ∩ {w | KeepsSigns F x w}, HasFDerivAt u (D z) z ∧ ‖D z‖ ≤ k) :
    LipschitzOnWith k f K := by
  apply lipschitzOn_of_sign_cells F hK hf
  intro x hx
  obtain ⟨u, D, he, hD⟩ := h x hx
  have hc := hK.inter (convex_sign_cell F x)
  apply hc.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := D)
  · intro z hz
    exact (hD z hz).1.hasFDerivWithinAt.congr he (he hz)
  · exact fun z hz => (hD z hz).2

end Submission.Lib.AffineApproximation
