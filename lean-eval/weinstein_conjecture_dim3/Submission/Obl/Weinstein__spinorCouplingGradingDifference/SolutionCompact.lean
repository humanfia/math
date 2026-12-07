import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Physical
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.GraphCompact

/-! # Compactness for normalized modes along the spinor edge

The graph sampling argument is adapted from o008/x0023, HessianCompact.lean
at cdadef8. At the solution endpoint the energy estimate and cell gauges
apply directly to the physical Hessian and its covariant gradient.
-/

noncomputable section

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Estimates Estimates.SpectralBands Estimates.HessianGradient Estimates.BandSampling
open Estimates.ChartGaugeGradient Physical
open Set Filter Metric MeasureTheory
open scoped ContDiff Manifold Topology GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

omit [FiniteDimensional ℝ E] in
private def samples (n : ℕ) [NeZero n] (χ : Fin c.size → BoxGrid.Index n → BoxSpace → ℝ)
    (hχ : ∀ i j, ContDiffOn ℝ ∞ (χ i j) wideBox) :
    Domain g →ₗ[ℝ] (Fin c.size → BoxGrid.Index n → Variation) where
  toFun v i j := ∫ p in BoxGrid.cell n j, gauged (χ i j) (field g v ∘ c.chart i) p
  map_add' v w := by
    funext i j
    have hi (z : Domain g) : IntegrableOn (gauged (χ i j) (field g z ∘ c.chart i)) (BoxGrid.cell n j) :=
      ((chart_gauged_smooth (c.smooth i) (field_smooth g z) (hχ i j)).continuousOn.mono
        (cell_in_wide n j)).integrableOn_compact (BoxGrid.cell_compact n j)
    exact (integral_congr_ae (ae_of_all _ (fun p ↦
      (turn (rotor (χ i j) p)).map_add (field g v (c.chart i p)) (field g w (c.chart i p))))).trans
      (integral_add (hi v) (hi w))
  map_smul' k v := by
    funext i j
    exact (integral_congr_ae (ae_of_all _ (fun p ↦
      (turn (rotor (χ i j) p)).map_smul k (field g v (c.chart i p))))).trans (integral_smul k _)

variable [CompactSpace M] [T2Space M] [BorelSpace M] [I.Boundaryless] [BackgroundData g]

/-- On the kernel of fine cell averages the physical norm is a small multiple
of the graph norm. The mesh may depend on the fixed solution. -/
theorem compact_at_solution {h : OneForm I (M := M)} {L r : ℝ} {u : Configuration I M}
    (hL : 1 ≤ L) (hr : 1 ≤ r) (hu : Solves g h r u) (hp : Pointwise g L r u) :
    IsCompactOperator (GraphHilbert.inclusion (operator g hu.1 r 1)) := by
  let A := operator g hu.1 r 1
  have hr₀ := zero_le_one.trans hr
  have h1 := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  obtain ⟨T,hT,sampling⟩ := sampling_estimate g
  obtain ⟨C,hC,energy⟩ := hessian_energy_estimate g h L hL
  obtain ⟨G,hG,gauges⟩ := cell_gauges g h L hL
  apply GraphHilbert.compact_inclusion_of_samples
  intro ε hε
  let d (n : ℕ) := BoxGrid.scale / n
  have hd : Tendsto d atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hlim : Tendsto (fun n ↦ T*(d n)^2 * (C*r + (G*r*d n)^2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T) |>.mul (hd.pow 2)).mul
      (tendsto_const_nhds (x := C*r) |>.add ((tendsto_const_nhds (x := G*r) |>.mul hd).pow 2))
  obtain ⟨n,hn,hmesh⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hlim.eventually_lt_const (sq_pos_of_pos hε))).exists
  let _ : NeZero n := ⟨hn.ne'⟩
  choose χ hχ hres using gauges r u 1 hr h1 hu hp n
  let F := (samples g n χ hχ).comp (GraphHilbert.value A).toLinearMap
  refine ⟨F.ker,Module.Finite.equiv F.quotKerEquivRange.symm,?_⟩
  intro v hv
  let z := GraphHilbert.value A v
  have hm (i : Fin c.size) (j : BoxGrid.Index n) :
      (∫ p in BoxGrid.cell n j, gauged (χ i j) (field g z ∘ c.chart i) p) = 0 :=
    congrFun (congrFun (LinearMap.mem_ker.mp hv) i) j
  let η := G*r*d n
  have hη : 0 ≤ η := mul_nonneg (mul_nonneg (zero_le_one.trans hG) hr₀)
    (div_nonneg BoxGrid.scale_nonneg (Nat.cast_nonneg n))
  have hs := sampling (1 • u.potential) n χ η hη hχ hres (field g z) (field_smooth g z) hm
  have he := energy r u 1 hr h1 hu hp (field g z) (field_smooth g z)
  have hz₂ : l2Pair g (field g z) (field g z) = ‖z‖^2 := (norm_sq_eq g z).symm
  have hA₂ : l2Pair g (hessian g r u 1 (field g z)) (hessian g r u 1 (field g z)) =
      ‖A z‖^2 := (norm_sq_eq g (A z)).symm
  rw [hA₂,hz₂] at he
  rw [hz₂] at hs
  change (∫ x, kinetic g.frame (1 • u.potential) (field g z) x ∂g.vol) ≤
    C * (‖A z‖^2 + r*‖z‖^2) at he
  change ‖z‖^2 ≤ T*(d n)^2 * ((∫ x, kinetic g.frame (1 • u.potential) (field g z) x ∂g.vol) + η^2*‖z‖^2) at hs
  have hnorm : ‖v‖^2 = ‖z‖^2 + ‖A z‖^2 := GraphHilbert.norm_sq A v
  have hen : C*(‖A z‖^2 + r*‖z‖^2) ≤ (C*r)*‖v‖^2 := by
    rw [hnorm]
    nlinarith only [mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg ‖A z‖))]
  have hz : ‖z‖^2 ≤ ‖v‖^2 := by rw [hnorm]; linarith [sq_nonneg ‖A z‖]
  apply le_of_sq_le_sq _ (mul_nonneg hε.le (norm_nonneg v))
  calc
    ‖z‖^2 ≤ _ := hs
    _ ≤ T*(d n)^2 * ((C*r + η^2)*‖v‖^2) := by
      rw [add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (he.trans hen)
        (mul_le_mul_of_nonneg_left hz (sq_nonneg η))) (mul_nonneg (zero_le_one.trans hT) (sq_nonneg _))
    _ = (T*(d n)^2 * (C*r + η^2))*‖v‖^2 := (mul_assoc ..).symm
    _ ≤ ε^2 * ‖v‖^2 := mul_le_mul_of_nonneg_right hmesh.le (sq_nonneg _)
    _ = _ := (mul_pow ..).symm

/-- Compactness of the completed graph yields a subsequence of smooth fields
converging in the physical completion. -/
theorem graph_subsequence {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (hc : IsCompactOperator (GraphHilbert.inclusion A))
    (v : ℕ → V) (hv : ∀ n, ‖v n‖ = 1) {C : ℝ} (hC : ∀ n, ‖A (v n)‖ ≤ C) :
    ∃ u : UniformSpace.Completion V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ (v (φ n) : UniformSpace.Completion V)) atTop (𝓝 u) := by
  obtain ⟨K,hK,hinc⟩ := hc.image_closedBall_subset_compact (1+C)
  have hm (n : ℕ) : (v n : UniformSpace.Completion V) ∈ K := by
    let z := (GraphHilbert.value A).symm (v n)
    refine hinc ⟨(z : GraphHilbert.Space A),?_,?_⟩
    · rw [mem_closedBall,dist_zero_right,UniformSpace.Completion.norm_coe]
      apply le_trans _ (add_le_add (hv n).le (hC n))
      apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      rw [GraphHilbert.norm_sq]
      change ‖v n‖^2 + ‖A (v n)‖^2 ≤ _
      nlinarith only [mul_nonneg (norm_nonneg (v n)) (norm_nonneg (A (v n)))]
    · exact (GraphHilbert.inclusion_coe ..).trans (by simp [z])
  obtain ⟨w,_,k,hk,lim⟩ := hK.isSeqCompact hm
  exact ⟨w,k,hk,lim⟩

end Submission.Obl.Weinstein__spinorCouplingGradingDifference
