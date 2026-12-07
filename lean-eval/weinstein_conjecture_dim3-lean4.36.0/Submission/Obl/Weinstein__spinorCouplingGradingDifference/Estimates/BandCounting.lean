-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/BandCounting.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandSampling

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandCounting

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open SpectralBands HessianGradient ChartGaugeGradient BandSampling MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

omit [FiniteDimensional ℝ E] in
/-- The linear sample of a variation consists of its gauged vector mean in each chart cell. -/
def sample (r : ℝ) (u : Configuration I M) (t : ℝ) (J : Set ℝ) (n : ℕ) [NeZero n]
    (χ : Fin c.size → BoxGrid.Index n → BoxSpace → ℝ) (hχ : ∀ i j, ContDiffOn ℝ ∞ (χ i j) wideBox) :
    band g r u t J →ₗ[ℝ] (Fin c.size → BoxGrid.Index n → Variation) where
  toFun v i j := ∫ p in BoxGrid.cell n j, gauged (χ i j) ((v : M → Variation) ∘ c.chart i) p
  map_add' v w := by
    funext i j
    have hi (z : band g r u t J) : IntegrableOn (gauged (χ i j) ((z : M → Variation) ∘ c.chart i)) (BoxGrid.cell n j) :=
      (((chart_gauged_smooth (c.smooth i) (band_smooth g r u t z.property) (hχ i j)).continuousOn).mono
        (cell_in_wide n j)).integrableOn_compact (BoxGrid.cell_compact n j)
    exact (integral_congr_ae (ae_of_all _ (fun p => (turn (rotor (χ i j) p)).map_add ((v : M → Variation) (c.chart i p)) ((w : M → Variation) (c.chart i p))))).trans (integral_add (hi v) (hi w))
  map_smul' k v := by
    funext i j
    exact (integral_congr_ae (ae_of_all _ (fun p => (turn (rotor (χ i j) p)).map_smul k ((v : M → Variation) (c.chart i p))))).trans (integral_smul k _)

omit [FiniteDimensional ℝ E] [MeasurableSpace M] in
theorem samples_rank (c : BoxCover I M) (n : ℕ) :
    Module.finrank ℝ (Fin c.size → BoxGrid.Index n → Variation) = 8*c.size*(2*n)^3 := by
  have hv : Module.finrank ℝ Variation = 8 := by
    simp [Variation,Spinor,Module.finrank_prod,Complex.finrank_real_complex]
  simp only [Module.finrank_pi_fintype,hv,Finset.sum_const,Finset.card_univ,BoxGrid.card_index,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  ring

private theorem exists_mesh (T H A : ℝ) :
    ∃ k : ℕ, 0 < k ∧ T*(BoxGrid.scale/k)^2*(H+A^2*(BoxGrid.scale/k)^2)<1 := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat BoxGrid.scale).pow 2
  have hlim : Tendsto (fun k : ℕ => T*(BoxGrid.scale/k)^2*(H+A^2*(BoxGrid.scale/k)^2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := T) |>.mul ht).mul
      ((tendsto_const_nhds (x := H)).add ((tendsto_const_nhds (x := A^2)).mul ht))
  exact ((eventually_gt_atTop (0:ℕ)).and (hlim.eventually_lt_const zero_lt_one)).exists

private theorem mesh_bound {k m : ℕ} (hk : 0 < k) {r : ℝ} (hr : 1 ≤ r) (hm : Real.sqrt r ≤ m) :
    r*(BoxGrid.scale/(k*m : ℕ))^2 ≤ (BoxGrid.scale/k)^2 := by
  have hk₀ : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hs := Real.one_le_sqrt.mpr hr
  have hm₀ : (0:ℝ) < m := zero_lt_one.trans_le (hs.trans hm)
  have hscale := BoxGrid.scale_nonneg
  have h : Real.sqrt r*(BoxGrid.scale/(k*m : ℕ)) ≤ BoxGrid.scale/k := by
    rw [Nat.cast_mul]
    calc
      _ = (Real.sqrt r/m)*(BoxGrid.scale/k) := by ring
      _ ≤ 1*(BoxGrid.scale/k) := mul_le_mul_of_nonneg_right ((div_le_one hm₀).mpr hm) (by positivity)
      _ = _ := one_mul _
  have hle := (sq_le_sq₀ (show 0 ≤ Real.sqrt r*(BoxGrid.scale/(k*m : ℕ)) by positivity) (by positivity)).mpr h
  rwa [mul_pow,Real.sq_sqrt (zero_le_one.trans hr)] at hle

variable [BorelSpace M] [CompactSpace M] [BackgroundData g]

/-- A covariant gradient bound and small-cell gauges give a dimension estimate
for a smooth band at any specified spectral scale. -/
theorem dimension_of_estimates (G A : ℝ) (hG : 1 ≤ G) (hA : 1 ≤ A) :
    ∃ C ≥ (1:ℝ), ∀ r, 1 ≤ r → ∀ q (u : Configuration I M) t (J : Set ℝ) (P : OneForm I (M := M)),
      (∀ v ∈ band g q u t J, (∫ x, kinetic g.frame P v x ∂g.vol) ≤ G*r*l2Pair g v v) →
      (∀ (n : ℕ) [NeZero n] (i : Fin c.size) (j : BoxGrid.Index n), ∃ χ : BoxSpace → ℝ,
        ContDiffOn ℝ ∞ χ wideBox ∧ ∀ p ∈ BoxGrid.cell n j,
          ‖chartForm I (c.chart i) P p - fderiv ℝ χ p‖ ≤ A*r*(BoxGrid.scale/n)) →
      FiniteDimensional ℝ (band g q u t J) ∧ (Module.finrank ℝ (band g q u t J) : ℝ) ≤ C*r*Real.sqrt r := by
  obtain ⟨T,hT,sampling⟩ := sampling_estimate g
  obtain ⟨k,hk,hmesh⟩ := exists_mesh T G A
  let C : ℝ := 8*(c.size:ℝ)*(4*(k:ℝ))^3
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro r hr q u t J P henergy hgauges
  let m := ⌈Real.sqrt r⌉₊
  let n := k*m
  have hr₀ := zero_le_one.trans hr
  have hs := Real.one_le_sqrt.mpr hr
  have hm : Real.sqrt r ≤ m := Nat.le_ceil _
  have hm₀ : 0 < m := Nat.ceil_pos.mpr (zero_lt_one.trans_le hs)
  let _ : NeZero n := ⟨(Nat.mul_pos hk hm₀).ne'⟩
  let ρ := BoxGrid.scale/n
  let η := A*r*ρ
  have hρ : 0 ≤ ρ := div_nonneg BoxGrid.scale_nonneg (Nat.cast_nonneg _)
  have hη : 0 ≤ η := mul_nonneg (mul_nonneg (zero_le_one.trans hA) hr₀) hρ
  choose χ hχ hres using hgauges n
  let F := sample g q u t J n χ hχ
  have hmesh₁ : r*ρ^2 ≤ (BoxGrid.scale/k)^2 := mesh_bound hk hr hm
  have hcoef : T*(r*ρ^2)*(G+A^2*(r*ρ^2)) < 1 := by
    apply lt_of_le_of_lt _ hmesh
    have hG₀ : 0 ≤ G+A^2*(r*ρ^2) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmesh₁ (zero_le_one.trans hT))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmesh₁ (sq_nonneg A))) hG₀ (by positivity)
  have hinj : Function.Injective F := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv => by
    have hm (i : Fin c.size) (j : BoxGrid.Index n) : (∫ p in BoxGrid.cell n j, gauged (χ i j) ((v : M → Variation) ∘ c.chart i) p) = 0 :=
      congrFun (congrFun hv i) j
    let V := l2Pair g (v : M → Variation) v
    have hV : 0 ≤ V := integral_nonneg (fun x => fiberPair_nonneg _)
    have hbound := sampling P n χ η hη hχ hres v (band_smooth g q u t v.property) hm
    have hgrad := henergy v v.property
    have hforce : V ≤ (T*(r*ρ^2)*(G+A^2*(r*ρ^2)))*V := by
      calc
        V ≤ _ := hbound
        _ ≤ T*ρ^2*(G*r*V+η^2*V) := mul_le_mul_of_nonneg_left (add_le_add_left hgrad _) (by positivity)
        _ = _ := by dsimp only [η]; ring
    have hzero : V = 0 := by
      by_contra hh
      have hx := mul_lt_mul_of_pos_right hcoef (lt_of_le_of_ne hV (Ne.symm hh))
      linarith only [hx,hforce]
    exact Subtype.ext ((l2Pair_self_eq_zero g (band_continuous g v.property)).mp hzero)))
  refine ⟨FiniteDimensional.of_injective F hinj,?_⟩
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  rw [samples_rank] at hh
  have hcard : (Module.finrank ℝ (band g q u t J):ℝ) ≤ 8*(c.size:ℝ)*(2*(n:ℝ))^3 := by exact_mod_cast hh
  have hm₂ : (m:ℝ) ≤ 2*Real.sqrt r := by
    have hh := Nat.ceil_lt_add_one (Real.sqrt_nonneg r)
    dsimp only [m]
    linarith only [hh,hs]
  have hn₂ : 2*(n:ℝ) ≤ (4*(k:ℝ))*Real.sqrt r := by
    dsimp only [n]
    rw [Nat.cast_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hm₂ (Nat.cast_nonneg k)]
  calc
    _ ≤ _ := hcard
    _ ≤ 8*(c.size:ℝ)*((4*(k:ℝ))*Real.sqrt r)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn₂ _) (by positivity)
    _ = C*r*Real.sqrt r := by rw [mul_pow,show (Real.sqrt r)^3 = r*Real.sqrt r by rw [pow_succ,Real.sq_sqrt hr₀]]; dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 C) hr₀) (Real.sqrt_nonneg _)

variable [T2Space M] [I.Boundaryless]

/-- Every algebraic band in a window of radius K sqrt(r) is finite dimensional.
The bound on its dimension is uniform along the straight grading path and grows as r^(3/2). -/
theorem low_band_dimension (h : OneForm I (M := M)) (L K : ℝ) (hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ r (u : Configuration I M) t, 1 ≤ r → t ∈ Icc (0:ℝ) 1 →
      Solves g h r u → Pointwise g L r u → ∀ J : Set ℝ, (∀ e ∈ J, |e| ≤ K*Real.sqrt r) →
      FiniteDimensional ℝ (band g r u t J) ∧ (Module.finrank ℝ (band g r u t J) : ℝ) ≤ C*r*Real.sqrt r := by
  obtain ⟨G,hG,henergy⟩ := band_gradient_bound g h L K hL
  obtain ⟨A,hA,hgauges⟩ := cell_gauges g h L hL
  obtain ⟨C,hC,hcount⟩ := dimension_of_estimates g G A hG hA
  exact ⟨C,hC,fun r u t hr ht hu hp J hJ => hcount r hr r u t J (t•u.potential)
    (henergy r u t hr ht hu hp J hJ) (hgauges r u t hr ht hu hp)⟩

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandCounting
