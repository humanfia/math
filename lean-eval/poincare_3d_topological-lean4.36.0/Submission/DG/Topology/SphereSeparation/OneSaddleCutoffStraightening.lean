-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Interpolation/ParabolicCompression.lean, DifferentialGeometry/Topology/Compactness/BoundaryCollar.lean, DifferentialGeometry/Topology/Morse/NormalForm/SaddleCutoffGraph.lean, DifferentialGeometry/Topology/PlanarJordan/SmoothArc.lean, DifferentialGeometry/Topology/Morse/RegularLevel/HeightComponents.lean, DifferentialGeometry/Topology/Morse/RegularLevel/QuadraticCap.lean, DifferentialGeometry/Topology/SphereSeparation/SaddleCapClosingArc.lean, DifferentialGeometry/Topology/Morse/SaddleComponents.lean, DifferentialGeometry/Topology/Order/LocalExtrema.lean, DifferentialGeometry/Topology/Morse/CriticalLevelComponents.lean, DifferentialGeometry/Topology/Morse/SphereLevelComponents.lean, DifferentialGeometry/Topology/Morse/OneSaddleOrder.lean, DifferentialGeometry/Topology/Morse/OneSaddleSuperlevels.lean, DifferentialGeometry/Topology/Morse/OneSaddleIncidence.lean, DifferentialGeometry/Topology/SphereSeparation/OneSaddleIncidence.lean, DifferentialGeometry/Topology/SphereSeparation/OneSaddleCapNormalForm.lean, DifferentialGeometry/Topology/SphereSeparation/OneSaddleClosingArcFamily.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapGraphNeighborhood.lean, DifferentialGeometry/Topology/Embedding/LevelArcCollar.lean, DifferentialGeometry/Topology/Embedding/ArcGluing.lean, DifferentialGeometry/Topology/SphereSeparation/SaddleCutoffRegion.lean, DifferentialGeometry/Topology/SphereSeparation/SaddleCutoffCollar.lean, DifferentialGeometry/Topology/SphereSeparation/OneSaddleCutoffStraightening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Homeomorph.Defs
import Submission.DG.Analysis.Calculus.Inverse.MonotoneGraph
import Submission.DG.Topology.Morse.NormalForm.SaddleCutoffProjection
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.AddCircle.ParameterDerivative
import Submission.DG.Topology.Manifold.ImmersionCriterion
import Submission.DG.Topology.Manifold.SmoothEmbeddingCompositionBoundary
import Submission.DG.Topology.Manifold.LocalDiffeomorphImmersion
import Submission.DG.Topology.PlanarJordan.CutPair
import Submission.DG.External.Schoenflies.FaceCyclesLand
import Submission.DG.Topology.Morse.RegularLevel.Components
import Submission.DG.Topology.LevelSet.QuadraticGraph
import Submission.DG.Topology.SphereSeparation.HeightStraightening
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Topology.Embedding.Graph
import Submission.DG.Topology.Homeomorph.LevelIsotopy
import Submission.DG.Topology.PlanarJordan.InnermostDisk
import Submission.DG.Topology.Diffeomorph.Fiberwise
import Submission.DG.Analysis.InnerProductSpace.EuclideanSplit
import Submission.DG.Topology.SphereSeparation.StandardSphere
import Submission.DG.Topology.SphereSeparation.SaddleCapTransport
import Submission.DG.Topology.Morse.NormalForm.Saddle
import Submission.DG.Topology.Embedding.Sphere
import Submission.DG.Topology.Embedding.Lift
import Mathlib.Analysis.Convex.Topology
import Submission.DG.Topology.Manifold.PartialDiffeomorph.LeftInverse
import Submission.DG.Topology.Connected.ComponentIn
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Order.OrderClosed
import Submission.DG.Topology.Manifold.RegularLevel.Components
import Submission.DG.Topology.Morse.CriticalExtrema
import Submission.DG.Topology.Morse.OneSaddleComponents
import Submission.DG.Topology.Morse.RegularLevel.NoCriticalValues
import Submission.DG.Topology.Morse.QuadraticSublevel
import Submission.DG.Topology.Handle.SphereComplement
import Submission.DG.Topology.Morse.QuadraticComponent
import Submission.DG.Topology.Compactness.ConnectedIntersection
import Submission.DG.Topology.SphereSeparation.HeightCapChart
import Submission.DG.Topology.Embedding.LinearEquiv
import Submission.DG.Topology.PlanarJordan.SaddleCutoffIsotopy
import Submission.DG.Topology.SphereSeparation.HeightSection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Connected.Clopen
import Submission.DG.Analysis.ODE.QuadraticLevelScaling
import Submission.DG.Topology.Embedding.Diffeomorph
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Gradient.Basic
import Submission.DG.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import Submission.DG.Topology.Manifold.InverseFunction.ContDiffOn
import Submission.DG.Topology.Manifold.PartialDiffeomorph.Basic
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Submission.DG.Analysis.Calculus.Inverse.LocalDiffeomorphStraightening
import Submission.DG.Analysis.Calculus.Inverse.IntervalInverseDerivative
import Submission.DG.Topology.PlanarJordan.ArcCollar
import Submission.DG.External.Schoenflies.Concatenate
import Submission.DG.Topology.PlanarJordan.Regions
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Submission.DG.Topology.Manifold.PartialDiffeomorph
import Submission.DG.Topology.Morse.GraphReplacement
import Submission.DG.Topology.Diffeomorph.LocalizedGraph
import Submission.DG.Topology.PlanarJordan.ParabolicLens
import Submission.DG.Topology.Diffeomorph.FiberwiseReparametrization
import Submission.DG.Topology.Embedding.Cylinder

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Interpolation/ParabolicCompression.lean ======
section


open Set Filter Metric
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

theorem exists_contDiff_interval_compression {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧
      (∀ x, f x ≤ x) ∧ f β < ε ∧
      ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo 0 1 ∧ EqOn f id Kᶜ := by
  let c := min ε β / 2
  have hc : 0 < c := half_pos (lt_min hε hβ)
  have hcε : c < ε := (half_lt_self (lt_min hε hβ)).trans_le (min_le_left _ _)
  have hcβ : c < β := (half_lt_self (lt_min hε hβ)).trans_le (min_le_right _ _)
  let z := (c + β) / 2
  let rin := (β - c) / 2
  let rout := (rin + min z (1 - z)) / 2
  have hri : 0 < rin := by dsimp [rin]; linarith
  have hmargin : rin < min z (1 - z) := by rw [lt_min_iff]; dsimp [rin, z]; constructor <;> linarith
  have hrir : rin < rout := by dsimp [rout]; linarith
  have hrout : rout < min z (1 - z) := by dsimp [rout]; linarith
  let b : ContDiffBump z := ⟨rin, rout, hri, hrir⟩
  have hK : closedBall z rout ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    have hab : |x - z| ≤ rout := by simpa only [mem_closedBall, Real.dist_eq] using hx
    exact ⟨by linarith [(abs_le.mp hab).1, hrout.trans_le (min_le_left _ _)],
      by linarith [(abs_le.mp hab).2, hrout.trans_le (min_le_right _ _)]⟩
  have hb1 {x : ℝ} (hx : x ∈ Icc c β) : b x = 1 := by
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -rin ≤ x - z ∧ x - z ≤ rin
    dsimp [rin, z]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport b.hasCompactSupport b.contDiff
    (show (∞ : ℕ∞ω) ≠ 0 by simp)
  let δ : ℝ := (2 * ((L : ℝ) + 1))⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδL : δ * (L : ℝ) < 1 := by
    dsimp [δ]
    rw [inv_mul_eq_div, div_lt_one (by positivity)]
    linarith [L.coe_nonneg]
  let g : ℝ → ℝ := fun x => x - δ * b x
  have hg : ContDiff ℝ ∞ g := contDiff_id.sub (contDiff_const.mul b.contDiff)
  have hgder (x : ℝ) : deriv g x = 1 - δ * deriv b x :=
    ((hasDerivAt_id x).sub
      ((((show ContDiff ℝ ∞ (b : ℝ → ℝ) from b.contDiff).differentiable (by simp))
        x).hasDerivAt.const_mul δ)).deriv
  have hgpos (x : ℝ) : 0 < deriv g x := by
    rw [hgder]
    have hb : ‖deriv b x‖ ≤ (L : ℝ) := norm_deriv_le_of_lipschitz (x₀ := x) hL
    have hd : deriv b x ≤ (L : ℝ) :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)
    nlinarith [mul_le_mul_of_nonneg_left hd hδ.le]
  have hgle (x : ℝ) : g x ≤ x := by
    change x - δ * b x ≤ x
    exact sub_le_self _ (mul_nonneg hδ.le b.nonneg)
  have hfix {x : ℝ} (hx : x ∉ closedBall z rout) : g x = x := by
    have hx' : x ∉ Function.support b := fun hb => hx (ball_subset_closedBall (b.support_eq ▸ hb))
    have hb := Function.notMem_support.mp hx'
    dsimp [g]
    rw [hb, mul_zero, sub_zero]
  have hiterle : ∀ n : ℕ, ∀ x : ℝ, g^[n] x ≤ x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [Function.iterate_succ_apply']; exact (hgle _).trans (ih x)
  have hiter : ∀ n : ℕ, ContDiff ℝ ∞ (g^[n]) ∧ ∀ x, 0 < deriv (g^[n]) x := by
    intro n
    induction n with
    | zero => exact ⟨contDiff_id, fun x => by simp⟩
    | succ n ih =>
      have he : g^[n + 1] = g ∘ g^[n] := funext (Function.iterate_succ_apply' g n)
      rw [he]
      refine ⟨hg.comp ih.1, ?_⟩
      intro x
      rw [deriv_comp x (hg.differentiable (by simp) _) (ih.1.differentiable (by simp) _)]
      exact mul_pos (hgpos _) (ih.2 x)
  have hex : ∃ n : ℕ, g^[n] β < c := by
    by_contra hn
    push Not at hn
    have he : ∀ n : ℕ, g^[n] β = β - n * δ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        change g^[n] β - δ * b (g^[n] β) = _
        rw [hb1 ⟨hn n, hiterle n β⟩, mul_one, ih, Nat.cast_add, Nat.cast_one]
        ring
    obtain ⟨n, hn'⟩ := exists_nat_gt ((β - c) / δ)
    have hnn := hn n
    rw [he n] at hnn
    have hmul := (div_lt_iff₀ hδ).mp hn'
    linarith
  obtain ⟨n, hn⟩ := hex
  refine ⟨g^[n], (hiter n).1, (hiter n).2, hiterle n, hn.trans hcε,
    closedBall z rout, isCompact_closedBall _ _, hK, ?_⟩
  intro x hx
  exact Function.IsFixedPt.iterate (hfix hx) n


private theorem exists_contDiff_unit_lens_compression
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hinner : ∀ p ∈ K, 0 < p.1 ∧ p.1 < 1 - p.2 ^ 2)
    {f : (ℝ × ℝ) → ℝ} (hf : ContinuousOn f K) (hpos : ∀ p ∈ K, 0 < f p) :
    ∃ H : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ H ∧
      (∀ p, 0 < fderiv ℝ H p (1, 0)) ∧
      (∀ p, H p ≤ p.1) ∧ (∀ p, 0 ≤ p.1 → 0 ≤ H p) ∧
      (∀ p ∈ K, H p < f p) ∧
      ∃ L : Set (ℝ × ℝ), IsCompact L ∧
        L ⊆ {p | 0 < p.1 ∧ p.1 < 1 - p.2 ^ 2} ∧ EqOn H Prod.fst Lᶜ := by
  classical
  by_cases hne : K.Nonempty
  swap
  · have he : K = ∅ := not_nonempty_iff_eq_empty.mp hne
    subst K
    refine ⟨Prod.fst, contDiff_fst, ?_, fun _ => le_rfl, fun _ hp => hp,
      by simp, ∅, isCompact_empty, empty_subset _, ?_⟩
    · intro p
      rw [fderiv_fst]
      exact zero_lt_one
    · exact fun _ _ => rfl
  have hu {p : ℝ × ℝ} (hp : p ∈ K) : |p.2| < 1 := by
    have hh := hinner p hp
    exact abs_lt.mpr ⟨by nlinarith [sq_nonneg (p.2 + 1)], by nlinarith [sq_nonneg (p.2 - 1)]⟩
  obtain ⟨p₀, hp₀, hmax⟩ := hK.exists_isMaxOn hne continuous_snd.abs.continuousOn
  let ρ₀ := (|p₀.2| + 1) / 2
  let ρ₁ := (ρ₀ + 1) / 2
  let ρ₂ := (ρ₁ + 1) / 2
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; linarith [abs_nonneg p₀.2]
  have hρ₀₁ : ρ₀ < 1 := by dsimp [ρ₀]; linarith [hu hp₀]
  have hρ₀ρ₁ : ρ₀ < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁ρ₂ : ρ₁ < ρ₂ := by dsimp [ρ₁, ρ₂]; linarith
  have hρ₂₁ : ρ₂ < 1 := by dsimp [ρ₁, ρ₂]; linarith
  have hku {p : ℝ × ℝ} (hp : p ∈ K) : |p.2| < ρ₀ := by
    have hh : |p.2| ≤ |p₀.2| := hmax hp
    dsimp [ρ₀]
    linarith [hu hp₀]
  let κ : ContDiffBump (0 : ℝ) := ⟨ρ₀, ρ₁, hρ₀, hρ₀ρ₁⟩
  let η : ContDiffBump (0 : ℝ) := ⟨ρ₁, ρ₂, hρ₀.trans hρ₀ρ₁, hρ₁ρ₂⟩
  let w : ℝ → ℝ := fun u => 1 - (η u * u) ^ 2
  have hw : ContDiff ℝ ∞ w := contDiff_const.sub ((η.contDiff.mul contDiff_id).pow 2)
  have hwpos (u : ℝ) : 0 < w u := by
    by_cases huu : u ∈ ball (0 : ℝ) ρ₂
    · have hule : |η u * u| ≤ |u| := by
        rw [abs_mul, abs_of_nonneg η.nonneg]
        exact mul_le_of_le_one_left (abs_nonneg u) η.le_one
      have huu' : |u| < ρ₂ := by simpa only [mem_ball, Real.dist_eq, sub_zero] using huu
      have hh := hule.trans_lt (huu'.trans hρ₂₁)
      change 0 < 1 - (η u * u) ^ 2
      have hh' := (sq_lt_one_iff_abs_lt_one _).mpr hh
      linarith
    · have hz : η u = 0 := Function.notMem_support.mp (by rwa [η.support_eq])
      simp only [w, hz, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sub_zero, zero_lt_one]
  have hweq {u : ℝ} (hu : u ∈ closedBall (0 : ℝ) ρ₁) : w u = 1 - u ^ 2 := by
    dsimp [w]
    rw [η.one_of_mem_closedBall hu, one_mul]
  have hkone {p : ℝ × ℝ} (hp : p ∈ K) : κ p.2 = 1 := by
    apply κ.one_of_mem_closedBall
    change dist p.2 0 ≤ ρ₀
    simpa only [Real.dist_eq, sub_zero] using (hku hp).le
  have hwK {p : ℝ × ℝ} (hp : p ∈ K) : w p.2 = 1 - p.2 ^ 2 :=
    hweq (by simpa only [mem_closedBall, Real.dist_eq, sub_zero] using ((hku hp).trans hρ₀ρ₁).le)
  let v : (ℝ × ℝ) → ℝ := fun p => p.1 / w p.2
  have hv : ContDiff ℝ ∞ v := contDiff_fst.div (hw.comp contDiff_snd) (fun p => (hwpos p.2).ne')
  have hvK {p : ℝ × ℝ} (hp : p ∈ K) : 0 < v p ∧ v p < 1 := by
    refine ⟨div_pos (hinner p hp).1 (hwpos p.2), ?_⟩
    apply (div_lt_one (hwpos p.2)).mpr
    rw [hwK hp]
    exact (hinner p hp).2
  obtain ⟨p₁, hp₁, hvmax⟩ := hK.exists_isMaxOn hne hv.continuous.continuousOn
  let β := (v p₁ + 1) / 2
  have hβ : 0 < β := by dsimp [β]; linarith [(hvK hp₁).1]
  have hβ₁ : β < 1 := by dsimp [β]; linarith [(hvK hp₁).2]
  have hvβ {p : ℝ × ℝ} (hp : p ∈ K) : v p ≤ β := by
    have hh : v p ≤ v p₁ := hvmax hp
    dsimp [β]
    linarith [(hvK hp₁).2]
  have hratio : ContinuousOn (fun p => f p / w p.2) K :=
    hf.div (hw.continuous.comp continuous_snd).continuousOn (fun p _ => (hwpos p.2).ne')
  obtain ⟨p₂, hp₂, hmin⟩ := hK.exists_isMinOn hne hratio
  obtain ⟨φ, hφ, hφd, hφle, hφβ, M, hM, hM01, hφfix⟩ :=
    exists_contDiff_interval_compression (div_pos (hpos p₂ hp₂) (hwpos p₂.2)) hβ hβ₁
  have hφ0 : φ 0 = 0 := hφfix (fun h => (hM01 h).1.false)
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφd
  let H : (ℝ × ℝ) → ℝ := fun p => (1 - κ p.2) * p.1 + κ p.2 * w p.2 * φ (v p)
  have hH : ContDiff ℝ ∞ H :=
    ((contDiff_const.sub (κ.contDiff.comp contDiff_snd)).mul contDiff_fst).add
      (((κ.contDiff.comp contDiff_snd).mul (hw.comp contDiff_snd)).mul (hφ.comp hv))
  have hcancel (p : ℝ × ℝ) : w p.2 * v p = p.1 := by
    dsimp [v]
    exact mul_div_cancel₀ _ (hwpos p.2).ne'
  let L := (fun p : ℝ × ℝ => (w p.2 * p.1, p.2)) '' (M ×ˢ closedBall (0 : ℝ) ρ₁)
  have hL : IsCompact L :=
    (hM.prod (isCompact_closedBall _ _)).image
      (((hw.continuous.comp continuous_snd).mul continuous_fst).prodMk continuous_snd)
  have hLinner : L ⊆ {p | 0 < p.1 ∧ p.1 < 1 - p.2 ^ 2} := by
    rintro _ ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    refine ⟨mul_pos (hwpos u) (hM01 ht).1, ?_⟩
    change w u * t < 1 - u ^ 2
    rw [← hweq hu]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (hM01 ht).2 (hwpos u)
  refine ⟨H, hH, ?_, ?_, ?_, ?_, L, hL, hLinner, ?_⟩
  · intro p
    have hpath : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hd : HasDerivAt (fun t : ℝ => H (t, p.2)) (fderiv ℝ H p (1, 0)) p.1 := by
      have hh := ((hH.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq
        p.1 hpath (Prod.eta p).symm
      exact hh
    have hφv := ((hφ.differentiable (by simp)) (v p)).hasDerivAt.comp p.1
      ((hasDerivAt_id p.1).div_const (w p.2))
    have hh := ((hasDerivAt_id p.1).const_mul (1 - κ p.2)).add
      (hφv.const_mul (κ p.2 * w p.2))
    have he : fderiv ℝ H p (1, 0) = (1 - κ p.2) + κ p.2 * deriv φ (v p) := by
      have he := hd.unique hh
      convert he using 1
      field_simp [(hwpos p.2).ne']
    rw [he]
    by_cases hk : κ p.2 = 0
    · rw [hk]; norm_num
    · have hkp : 0 < κ p.2 := lt_of_le_of_ne κ.nonneg (Ne.symm hk)
      have hh := mul_pos hkp (hφd (v p))
      linarith [κ.le_one (x := p.2)]
  · intro p
    have hh := mul_le_mul_of_nonneg_left (hφle (v p)) (mul_nonneg (κ.nonneg' p.2) (hwpos p.2).le)
    have he : κ p.2 * w p.2 * v p = κ p.2 * p.1 := by rw [mul_assoc, hcancel]
    change (1 - κ p.2) * p.1 + κ p.2 * w p.2 * φ (v p) ≤ p.1
    rw [he] at hh
    nlinarith
  · intro p hp
    have hvp : 0 ≤ v p := div_nonneg hp (hwpos p.2).le
    have hφp : 0 ≤ φ (v p) := by simpa only [hφ0] using hφmono.monotone hvp
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr κ.le_one) hp)
      (mul_nonneg (mul_nonneg (κ.nonneg' p.2) (hwpos p.2).le) hφp)
  · intro p hp
    have hcmp := ((hφmono.monotone (hvβ hp)).trans_lt hφβ).trans_le (hmin hp)
    have hh := mul_lt_mul_of_pos_left hcmp (hwpos p.2)
    rw [mul_div_cancel₀ _ (hwpos p.2).ne'] at hh
    simpa only [H, hkone hp, sub_self, zero_mul, one_mul, zero_add] using hh
  · intro p hp
    by_cases hk : κ p.2 = 0
    · simp only [H, hk, sub_zero, one_mul, zero_mul, add_zero]
    · have hu : p.2 ∈ closedBall (0 : ℝ) ρ₁ := ball_subset_closedBall (κ.support_eq ▸ hk)
      have hvM : v p ∉ M := by
        intro hvm
        exact hp ⟨(v p, p.2), ⟨hvm, hu⟩, Prod.ext (hcancel p) rfl⟩
      rw [show H p = (1 - κ p.2) * p.1 + κ p.2 * w p.2 * φ (v p) from rfl, hφfix hvM]
      change (1 - κ p.2) * p.1 + κ p.2 * w p.2 * v p = p.1
      rw [mul_assoc, hcancel]
      ring

theorem exists_contDiff_parabolic_compression_below_on_isCompact
    {a A B : ℝ} (ha : a < A) (hB : 0 < B)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hinner : ∀ p ∈ K, a < p.1 ∧ p.1 < A - B * p.2 ^ 2)
    {f : (ℝ × ℝ) → ℝ} (hf : ContinuousOn f K) (hpos : ∀ p ∈ K, a < f p) :
    ∃ H : (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ H ∧
      (∀ p, 0 < fderiv ℝ H p (1, 0)) ∧
      (∀ p, H p ≤ p.1) ∧ (∀ p, a ≤ p.1 → a ≤ H p) ∧
      (∀ p ∈ K, H p < f p) ∧
      ∃ L : Set (ℝ × ℝ), IsCompact L ∧
        L ⊆ {p | a < p.1 ∧ p.1 < A - B * p.2 ^ 2} ∧ EqOn H Prod.fst Lᶜ := by
  let d := A - a
  let r := Real.sqrt (d / B)
  have hd : 0 < d := sub_pos.mpr ha
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos hd hB)
  have hrsq : B * r ^ 2 = d := by
    rw [Real.sq_sqrt (div_pos hd hB).le, mul_div_cancel₀ _ hB.ne']
  let N : (ℝ × ℝ) → (ℝ × ℝ) := fun p => ((p.1 - a) / d, p.2 / r)
  let S : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (a + d * p.1, r * p.2)
  have hN : ContDiff ℝ ∞ N := ((contDiff_fst.sub contDiff_const).div_const d).prodMk
    (contDiff_snd.div_const r)
  have hS : ContDiff ℝ ∞ S := (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    (contDiff_const.mul contDiff_snd)
  have hSN (p : ℝ × ℝ) : S (N p) = p := by
    dsimp [S, N]
    rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hr.ne', add_sub_cancel]
  have hNS (p : ℝ × ℝ) : N (S p) = p := by
    dsimp [S, N]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne', mul_div_cancel_left₀ _ hr.ne']
  have hSmem {p : ℝ × ℝ} (hp : 0 < p.1 ∧ p.1 < 1 - p.2 ^ 2) :
      a < (S p).1 ∧ (S p).1 < A - B * (S p).2 ^ 2 := by
    have hsq : B * (r * p.2) ^ 2 = d * p.2 ^ 2 := by nlinarith [hrsq]
    dsimp [S]
    rw [hsq]
    constructor
    · exact lt_add_of_pos_right _ (mul_pos hd hp.1)
    · have hh := mul_lt_mul_of_pos_left hp.2 hd
      dsimp [d] at *
      nlinarith
  have hNmem {p : ℝ × ℝ} (hp : a < p.1 ∧ p.1 < A - B * p.2 ^ 2) :
      0 < (N p).1 ∧ (N p).1 < 1 - (N p).2 ^ 2 := by
    have he := congrArg Prod.fst (hSN p)
    have he' := congrArg Prod.snd (hSN p)
    change a + d * (N p).1 = p.1 at he
    change r * (N p).2 = p.2 at he'
    have hsq : B * p.2 ^ 2 = d * (N p).2 ^ 2 := by rw [← he']; nlinarith [hrsq]
    refine ⟨div_pos (sub_pos.mpr hp.1) hd, ?_⟩
    have hh := hp.2
    rw [hsq] at hh
    have : d * (N p).1 < d * (1 - (N p).2 ^ 2) := by dsimp [d] at *; nlinarith
    exact (mul_lt_mul_iff_right₀ hd).mp this
  let fN := fun p => (f (S p) - a) / d
  have hfN : ContinuousOn fN (N '' K) :=
    ((hf.comp hS.continuous.continuousOn (by rintro _ ⟨p, hp, rfl⟩; simpa only [hSN] using hp)).sub
      continuousOn_const).div_const d
  obtain ⟨H₀, hH₀, hH₀d, hH₀le, hH₀pos, hH₀f, L₀, hL₀, hL₀in, hH₀fix⟩ :=
    exists_contDiff_unit_lens_compression (hK.image hN.continuous)
      (by rintro _ ⟨p, hp, rfl⟩; exact hNmem (hinner p hp)) hfN
      (by rintro _ ⟨p, hp, rfl⟩; dsimp [fN]; rw [hSN]; exact div_pos (sub_pos.mpr (hpos p hp)) hd)
  let H := fun p => a + d * H₀ (N p)
  have hH : ContDiff ℝ ∞ H := contDiff_const.add (contDiff_const.mul (hH₀.comp hN))
  refine ⟨H, hH, ?_, ?_, ?_, ?_, S '' L₀, hL₀.image hS.continuous,
    by rintro _ ⟨p, hp, rfl⟩; exact hSmem (hL₀in hp), ?_⟩
  · intro p
    have hpath : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hnpath : HasDerivAt (fun t : ℝ => N (t, p.2)) (d⁻¹ • (1, 0)) p.1 := by
      simpa [N, div_eq_mul_inv] using
        HasDerivAt.prodMk (((hasDerivAt_id p.1).sub_const a).div_const d)
          (hasDerivAt_const p.1 (p.2 / r))
    have hc := (((hH₀.differentiable (by simp)) (N p)).hasFDerivAt.comp_hasDerivAt_of_eq
      p.1 hnpath (congrArg N (Prod.eta p)).symm).const_mul d |>.const_add a
    have hdirect := ((hH.differentiable (by simp)) p).hasFDerivAt.comp_hasDerivAt_of_eq
      p.1 hpath (Prod.eta p).symm
    have heq : fderiv ℝ H p (1, 0) = d * (d⁻¹ * fderiv ℝ H₀ (N p) (1, 0)) := by
      simpa only [map_smul, smul_eq_mul] using hdirect.unique hc
    rw [heq, ← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
    exact hH₀d _
  · intro p
    have hh := mul_le_mul_of_nonneg_left (hH₀le (N p)) hd.le
    have he := congrArg Prod.fst (hSN p)
    change a + d * (N p).1 = p.1 at he
    dsimp [H]
    linarith
  · intro p hp
    exact le_add_of_nonneg_right
      (mul_nonneg hd.le (hH₀pos (N p) (div_nonneg (sub_nonneg.mpr hp) hd.le)))
  · intro p hp
    have hh := mul_lt_mul_of_pos_left (hH₀f (N p) (mem_image_of_mem N hp)) hd
    dsimp [fN] at hh
    rw [hSN, mul_div_cancel₀ _ hd.ne'] at hh
    dsimp [H]
    linarith
  · intro p hp
    have hn : N p ∉ L₀ := fun hn => hp ⟨N p, hn, hSN p⟩
    change a + d * H₀ (N p) = p.1
    rw [hH₀fix hn]
    exact congrArg Prod.fst (hSN p)

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Interpolation/ParabolicCompression.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/BoundaryCollar.lean ======
section


open Set Filter
open scoped Topology

private theorem IsCompact.exists_prod_Icc_inter_subset_of_local_cylinder
    {X : Type*} [TopologicalSpace X] {K B C : Set X} (hK : IsCompact K)
    {S N : Set (X × ℝ)} (hS : IsClosed S) (hN : IsOpen N) {a : ℝ}
    (hzero : S ∩ (K ×ˢ {a}) ⊆ B ×ˢ univ)
    (hBN : B ×ˢ {a} ⊆ N) (hcylinder : N ∩ S ⊆ C ×ˢ univ) :
    ∃ ε > 0, (K ×ˢ Icc (a - ε) (a + ε)) ∩ S ⊆ C ×ˢ univ := by
  have hcover : K ×ˢ {a} ⊆ N ∪ Sᶜ := by
    intro p hp
    by_cases hs : p ∈ S
    · exact Or.inl (hBN ⟨(hzero ⟨hs, hp⟩).1, hp.2⟩)
    · exact Or.inr hs
  obtain ⟨U, V, _, hV, hKU, haV, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton (hN.union hS.isOpen_compl) hcover
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV a (haV (mem_singleton a))
  refine ⟨r / 2, half_pos hr, ?_⟩
  rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hs⟩
  have htV : t ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have hbound : |t - a| ≤ r / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hbound.trans_lt (half_lt_self hr))
  rcases hUV ⟨hKU hx, htV⟩ with hn | hn
  · exact hcylinder ⟨hn, hs⟩
  · exact False.elim (hn hs)

theorem IsCompact.exists_disjoint_interior_prod_Icc_of_boundary_collar
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {S N : Set (X × ℝ)} (hS : IsClosed S) (hN : IsOpen N) {a : ℝ}
    (hzero : Disjoint S (interior K ×ˢ {a}))
    (hBN : frontier K ×ˢ {a} ⊆ N)
    (hcollar : N ∩ S ⊆ (interior K)ᶜ ×ˢ univ) :
    ∃ ε > 0, Disjoint S (interior K ×ˢ Icc (a - ε) (a + ε)) := by
  have hcontact : S ∩ (K ×ˢ {a}) ⊆ frontier K ×ˢ univ := by
    rintro ⟨x, t⟩ ⟨hs, hx, ht⟩
    refine ⟨⟨subset_closure hx, ?_⟩, mem_univ _⟩
    exact fun hi => Set.disjoint_left.mp hzero hs ⟨hi, ht⟩
  obtain ⟨ε, hε, hεS⟩ := hK.exists_prod_Icc_inter_subset_of_local_cylinder
    hS hN hcontact hBN hcollar
  refine ⟨ε, hε, Set.disjoint_left.mpr ?_⟩
  rintro ⟨x, t⟩ hs ⟨hx, ht⟩
  exact (hεS ⟨⟨interior_subset hx, ht⟩, hs⟩).1 hx

theorem Continuous.disjoint_range_prod_singleton_of_not_isLocalMax
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {e : M → X × ℝ} (he : Continuous e) {U : Set X} (hU : IsOpen U)
    {a b : ℝ} (hab : a < b)
    (hupper : Disjoint (range e) (U ×ˢ Ioc a b))
    (hregular : ∀ x, (e x).1 ∈ U → (e x).2 = a →
      ¬ IsLocalMax (fun y => (e y).2) x) :
    Disjoint (range e) (U ×ˢ {a}) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨x, rfl⟩ ⟨hx, ht⟩
  have heq : (e x).2 = a := mem_singleton_iff.mp ht
  apply hregular x hx heq
  have hxn : ∀ᶠ y in 𝓝 x, (e y).1 ∈ U :=
    (he.fst.continuousAt).preimage_mem_nhds (hU.mem_nhds hx)
  have htn : ∀ᶠ y in 𝓝 x, (e y).2 < b :=
    (he.snd.continuousAt).preimage_mem_nhds (Iio_mem_nhds (heq ▸ hab))
  filter_upwards [hxn, htn] with y hy hyt
  rw [heq]
  by_contra hn
  exact Set.disjoint_left.mp hupper (mem_range_self y) ⟨hy, lt_of_not_ge hn, hyt.le⟩

theorem Continuous.exists_disjoint_interior_prod_Icc_of_boundary_collar
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {e : M → X × ℝ} (he : Continuous e) (hclosed : IsClosed (range e))
    {K : Set X} (hK : IsCompact K) {a b : ℝ} (hab : a < b)
    (hupper : Disjoint (range e) (interior K ×ˢ Ioc a b))
    (hregular : ∀ x, (e x).1 ∈ interior K → (e x).2 = a →
      ¬ IsLocalMax (fun y => (e y).2) x)
    {N : Set (X × ℝ)} (hN : IsOpen N)
    (hBN : frontier K ×ˢ {a} ⊆ N)
    (hcollar : N ∩ range e ⊆ (interior K)ᶜ ×ˢ univ) :
    ∃ ε > 0, Disjoint (range e) (interior K ×ˢ Icc (a - ε) (a + ε)) :=
  hK.exists_disjoint_interior_prod_Icc_of_boundary_collar hclosed hN
    (he.disjoint_range_prod_singleton_of_not_isLocalMax isOpen_interior hab hupper hregular)
    hBN hcollar

theorem Continuous.disjoint_range_interior_prod_Icc_of_boundary_collar
    {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {e : M → X × ℝ} (he : Continuous e) (hclosed : IsClosed (range e))
    {K : Set X} (hK : IsCompact K) {a b : ℝ}
    (hupper : Disjoint (range e) (interior K ×ˢ {b}))
    (hregular : ∀ x, (e x).1 ∈ interior K → (e x).2 ∈ Ico a b →
      ¬ IsLocalMax (fun y => (e y).2) x)
    {N : Set (X × ℝ)} (hN : IsOpen N)
    (hBN : frontier K ×ˢ Icc a b ⊆ N)
    (hcollar : N ∩ range e ⊆ (interior K)ᶜ ×ˢ univ) :
    Disjoint (range e) (interior K ×ˢ Icc a b) := by
  let C := (K ×ˢ Icc a b) ∩ range e ∩ Nᶜ
  have hC : IsCompact C :=
    ((hK.prod isCompact_Icc).inter_right hclosed).inter_right hN.isClosed_compl
  apply Set.disjoint_left.mpr
  intro p hp hpt
  have hpC : p ∈ C := ⟨⟨⟨interior_subset hpt.1, hpt.2⟩, hp⟩,
    fun hn => (hcollar ⟨hn, hp⟩).1 hpt.1⟩
  obtain ⟨q, hq, hmax⟩ := hC.exists_isMaxOn ⟨p, hpC⟩ continuous_snd.continuousOn
  have hqint : q.1 ∈ interior K := by
    by_contra hn
    exact hq.2 (hBN ⟨⟨subset_closure hq.1.1.1, hn⟩, hq.1.1.2⟩)
  have hqb : q.2 < b := lt_of_le_of_ne hq.1.1.2.2 (by
    intro heq
    exact Set.disjoint_left.mp hupper hq.1.2 ⟨hqint, mem_singleton_iff.mpr heq⟩)
  obtain ⟨x, rfl⟩ := hq.1.2
  apply hregular x hqint ⟨hq.1.1.2.1, hqb⟩
  have hxn : ∀ᶠ y in 𝓝 x, (e y).1 ∈ interior K :=
    (he.fst.continuousAt).preimage_mem_nhds (isOpen_interior.mem_nhds hqint)
  have htn : ∀ᶠ y in 𝓝 x, (e y).2 < b :=
    (he.snd.continuousAt).preimage_mem_nhds (Iio_mem_nhds hqb)
  filter_upwards [hxn, htn] with y hy hyt
  by_cases hay : a ≤ (e y).2
  · apply hmax
    exact ⟨⟨⟨interior_subset hy, hay, hyt.le⟩, mem_range_self y⟩,
      fun hn => (hcollar ⟨hn, mem_range_self y⟩).1 hy⟩
  · exact (lt_of_not_ge hay).le.trans hq.1.1.2.1
end
-- ====== end DifferentialGeometry/Topology/Compactness/BoundaryCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/NormalForm/SaddleCutoffGraph.lean ======
section


open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Topology.Morse

private theorem exists_contDiffOn_saddle_band_profile_graph
    {β A : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hA : ContDiff ℝ ∞ A)
    {s c a b : ℝ} (hab : a < b) (hAb : A b = 0)
    (hderiv : ∀ t ∈ Ioo a b, deriv A t < 0) :
    let U : Set (ℝ × ℝ) := {z | 0 < β z.1 ∧
      s + c - β z.1 * A a < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 < s + c}
    ∃ g : (ℝ × ℝ) → ℝ, ContDiffOn ℝ ∞ g U ∧
      (∀ z ∈ U, g z ∈ Ioo a b ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + c - β z.1 * A (g z)) ∧
      ∀ z ∈ U, ∀ t ∈ Icc a b,
        ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + c - β z.1 * A t ↔ t = g z) ∧
        ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + c - β z.1 * A t ↔ g z ≤ t) ∧
        ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 < s + c - β z.1 * A t ↔ g z < t) := by
  let q : ℝ × ℝ → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2
  let U : Set (ℝ × ℝ) := {z | 0 < β z.1 ∧ s + c - β z.1 * A a < q z ∧ q z < s + c}
  have hq : ContDiff ℝ ∞ q := by fun_prop
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (hβ.continuous.comp continuous_fst)).inter
      ((isOpen_lt (show Continuous (fun z : ℝ × ℝ => s + c - β z.1 * A a) by fun_prop)
        hq.continuous).inter (isOpen_lt hq.continuous (continuous_const (y := s + c))))
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => β p.1.1 * A p.2 - (s + c - q p.1)
  have hF : ContDiff ℝ ∞ F := by dsimp [F]; fun_prop
  have hFt (z : ℝ × ℝ) (t : ℝ) :
      HasDerivAt (fun t => F (z, t)) (β z.1 * deriv A t) t := by
    exact (((hA.differentiable (by simp) t).hasDerivAt).const_mul (β z.1)).sub_const (s + c - q z)
  obtain ⟨g, hg, hgeq, hsign⟩ :=
    DifferentialGeometry.Analysis.exists_contDiffOn_implicit_graph_of_deriv_neg
      (by simp : (∞ : ℕ∞ω) ≠ 0) hU hab hF.contDiffOn
      (fun z _ => (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun z hz t ht => by rw [(hFt z t).deriv]; exact mul_neg_of_pos_of_neg hz.1 (hderiv t ht))
      (fun z hz => by dsimp [F]; linarith [hz.2.1])
      (fun z hz => by dsimp [F]; rw [hAb, mul_zero]; linarith [hz.2.2])
  refine ⟨g, hg, ?_, ?_⟩
  · intro z hz
    refine ⟨(hgeq z hz).1, ?_⟩
    have heq := (hgeq z hz).2
    dsimp [F] at heq
    change q z = _
    linarith
  · intro z hz t ht
    obtain ⟨heq, hle, hlt⟩ := hsign z hz t ht
    change (q z = s + c - β z.1 * A t ↔ t = g z) ∧
      (q z ≤ s + c - β z.1 * A t ↔ g z ≤ t) ∧
      (q z < s + c - β z.1 * A t ↔ g z < t)
    refine ⟨?_, ?_, ?_⟩
    · convert heq using 1
      dsimp [F]
      constructor <;> intro h <;> linarith
    · rw [← not_lt, ← not_lt, ← hlt]
      dsimp [F]
      constructor <;> intro h <;> linarith
    · rw [← not_le, ← not_le, ← hle]
      dsimp [F]
      constructor <;> intro h <;> linarith

theorem exists_contDiffOn_saddle_band_cutoff_graph
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {s t₀ a : ℝ} (ht₀ : 0 < t₀) (ha : a < t₀ / 2)
    {θ : ℝ × ℝ → ℝ}
    (hθ : ∀ t u, θ (t, u) =
      1 - (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * β u) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ∃ g : (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ U, g z ∈ Ioo a (t₀ / 2)) ∧
      (∀ z ∈ U, 0 < β z.1 ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 =
          s + g z + θ (g z, z.1) * (t₀ - g z)) ∧
      ∀ z : ℝ × ℝ, 0 < β z.1 → ∀ t ∈ Ioo a (t₀ / 2),
        ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t + θ (t, z.1) * (t₀ - t) ↔
          z ∈ U ∧ t = g z) := by
  let A : ℝ → ℝ := fun t =>
    (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * (t₀ - t)
  have hwidth : t₀ / 2 - t₀ / 4 = t₀ / 4 := by ring
  have hab : t₀ / 4 < t₀ / 2 := by linarith
  have hbc : t₀ / 2 ≤ t₀ := by linarith
  have hA : ContDiff ℝ ∞ A := by
    simpa only [hwidth] using Real.smoothTransition.contDiff_one_sub_mul_sub (t₀ / 4) (t₀ / 2) t₀
  have hAb : A (t₀ / 2) = 0 := by
    simpa only [A, hwidth] using Real.smoothTransition.one_sub_mul_sub_eq_zero (c := t₀) hab le_rfl
  have hAanti : StrictAntiOn A (Iio (t₀ / 2)) := by
    simpa only [hwidth] using Real.smoothTransition.strictAntiOn_one_sub_mul_sub hab hbc
  have hAderiv (t : ℝ) (ht : t < t₀ / 2) : deriv A t < 0 := by
    simpa only [hwidth] using Real.smoothTransition.deriv_one_sub_mul_sub_neg hab hbc ht
  have hprofile (t u : ℝ) : t + θ (t, u) * (t₀ - t) = t₀ - β u * A t := by
    rw [hθ]
    dsimp only [A]
    ring
  let q : ℝ × ℝ → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2
  let U : Set (ℝ × ℝ) := {z | 0 < β z.1 ∧ s + t₀ - β z.1 * A a < q z ∧ q z < s + t₀}
  have hq : ContDiff ℝ ∞ q := by fun_prop
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const (y := (0 : ℝ))) (hβ.continuous.comp continuous_fst)).inter
      ((isOpen_lt (show Continuous (fun z : ℝ × ℝ => s + t₀ - β z.1 * A a) by fun_prop)
        hq.continuous).inter (isOpen_lt hq.continuous (continuous_const (y := s + t₀))))
  obtain ⟨g, hg, hgeq, hsign⟩ := exists_contDiffOn_saddle_band_profile_graph
    hβ hA (s := s) ha hAb (fun t ht => hAderiv t ht.2)
  have hmodel (z : ℝ × ℝ) (t : ℝ) :
      q z = s + t + θ (t, z.1) * (t₀ - t) ↔ q z = s + t₀ - β z.1 * A t := by
    rw [add_assoc, hprofile, add_sub_assoc]
  refine ⟨U, hU, g, hg, (fun z hz => (hgeq z hz).1), ?_, ?_⟩
  · intro z hz
    exact ⟨hz.1, (hmodel z (g z)).mpr (hgeq z hz).2⟩
  · intro z hz t ht
    change q z = _ ↔ _
    rw [hmodel]
    constructor
    · intro heq
      have hAt : 0 < A t := by
        have hχ : 0 < 1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4)) :=
          sub_pos.mpr (Real.smoothTransition.lt_one_of_lt_one
            ((div_lt_one (by linarith : 0 < t₀ / 4)).mpr (by linarith [ht.2])))
        exact mul_pos hχ (by linarith [ht.2])
      have hlow := mul_lt_mul_of_pos_left (hAanti ha ht.2 ht.1) hz
      have hzU : z ∈ U := ⟨hz, by linarith, by
        have := mul_pos hz hAt
        linarith⟩
      exact ⟨hzU, ((hsign z hzU t (Ioo_subset_Icc_self ht)).1).mp heq⟩
    · rintro ⟨hzU, rfl⟩
      exact (hgeq z hzU).2

theorem exists_isOpen_inter_eq_graph_of_saddle_band_cutoff
    {E : Type*} [TopologicalSpace E] (B : (ℝ × ℝ) ≃ₜ E)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {s t₀ a ell : ℝ}
    (ht₀ : 0 < t₀) (ha : a < t₀ / 2) {θ : ℝ × ℝ → ℝ}
    (hθ : ∀ t u, θ (t, u) =
      1 - (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * β u)
    {S Z : Set (E × ℝ)} (hZ : IsOpen Z)
    (hmodel : Z ∩ S = Z ∩ {q |
      (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
        s + (q.2 - ell) + θ (q.2 - ell, (B.symm q.1).1) * (t₀ - (q.2 - ell))}) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ ∃ g : (ℝ × ℝ) → ℝ,
      ContDiffOn ℝ ∞ g U ∧ (∀ z ∈ U, g z ∈ Ioo a (t₀ / 2)) ∧
      ∃ W : Set (E × ℝ), IsOpen W ∧ W ⊆ Z ∧
        W ⊆ {q | B.symm q.1 ∈ U ∧ q.2 - ell ∈ Ioo a (t₀ / 2)} ∧
        Z ∩ S ∩ {q | 0 < β (B.symm q.1).1 ∧ q.2 - ell ∈ Ioo a (t₀ / 2)} ⊆ W ∧
        W ∩ S = W ∩ {q | q.2 = ell + g (B.symm q.1)} := by
  obtain ⟨U, hU, g, hg, hgt, hgeq, hgraph⟩ :=
    exists_contDiffOn_saddle_band_cutoff_graph hβ (s := s) ht₀ ha hθ
  let W := Z ∩ {q : E × ℝ | B.symm q.1 ∈ U ∧ q.2 - ell ∈ Ioo a (t₀ / 2)}
  have hW : IsOpen W := hZ.inter
    ((hU.preimage (B.symm.continuous.comp continuous_fst)).inter
      (isOpen_Ioo.preimage (continuous_snd.sub continuous_const)))
  have hUpos (z : ℝ × ℝ) (hz : z ∈ U) : 0 < β z.1 := (hgeq z hz).1
  refine ⟨U, hU, g, hg, hgt, W, hW, inter_subset_left, inter_subset_right, ?_, ?_⟩
  · rintro q ⟨hq, hβq, ht⟩
    have heq := (hmodel.subset hq).2
    exact ⟨hq.1, ((hgraph _ hβq _ ht).mp heq).1, ht⟩
  · ext q
    constructor
    · rintro ⟨hq, hqS⟩
      have heq := (hmodel.subset ⟨hq.1, hqS⟩).2
      have ht := ((hgraph _ (hUpos _ hq.2.1) _ hq.2.2).mp heq).2
      exact ⟨hq, by change q.2 = _; linarith⟩
    · rintro ⟨hq, hqg⟩
      change q.2 = ell + g (B.symm q.1) at hqg
      refine ⟨hq, (hmodel.symm.subset ⟨hq.1, ?_⟩).2⟩
      apply (hgraph _ (hUpos _ hq.2.1) _ hq.2.2).mpr
      exact ⟨hq.2.1, by linarith⟩

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/NormalForm/SaddleCutoffGraph.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/SmoothArc.lean ======
section


open Set
open scoped Manifold ContDiff

noncomputable section

namespace Schoenflies

theorem isArcBetween_range_of_isEmbedding {α : unitInterval → Plane}
    (hα : Topology.IsEmbedding α) : IsArcBetween (range α) (α 0) (α 1) := by
  let f : ℝ → Plane := fun t => α (projIcc 0 1 (by norm_num) t)
  refine ⟨f, (hα.continuous.comp continuous_projIcc).continuousOn, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h := hα.injective hxy
    simpa only [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hx,
      projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hy, Subtype.mk.injEq] using h
  · apply Subset.antisymm
    · rintro z ⟨t, ht, rfl⟩
      exact mem_range_self _
    · rintro z ⟨t, rfl⟩
      exact ⟨t, t.property, by
        dsimp [f]; rw [projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) t.property]⟩
  · simp [f]
  · simp [f]

end Schoenflies

namespace DifferentialGeometry.Topology.PlanarJordan

private theorem isSmoothEmbedding_interval_addCircle
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    {a b : ℝ} (hab : a ≠ b) (hlen : |b - a| < 1) :
    Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞
      (fun t : unitInterval => γ ((a + (b - a) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ))) := by
  have hlin : Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun t : ℝ => a + (b - a) * t) := by
    apply DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
    intro t
    rw [mfderiv_eq_fderiv]
    change Function.Injective (fderiv ℝ (fun t : ℝ => a + (b - a) * t) t)
    have hd : HasDerivAt (fun t : ℝ => a + (b - a) * t) (b - a) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    rw [hd.hasFDerivAt.fderiv]
    intro x y hxy
    change x * (b - a) = y * (b - a) at hxy
    exact mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (by simpa using hxy)
  have hq := DifferentialGeometry.Topology.Manifold.isImmersion_of_isLocalDiffeomorph
    AddCircle.isLocalDiffeomorph_coe
  have hi := hlin.comp hq (by simp)
  have hfull := hi.comp hγ.isImmersion (by simp)
  have himm := (isSmoothEmbedding_subtypeVal_Icc (x := (0 : ℝ)) (y := 1)
    (n := ∞)).isImmersion.comp_of_boundarylessManifold_middle hfull (by simp)
  refine ⟨himm, ?_⟩
  apply Topology.IsClosedEmbedding.isEmbedding
  apply himm.contMDiff.continuous.isClosedEmbedding
  intro x y hxy
  apply Subtype.ext
  have hmem (t : unitInterval) : a + (b - a) * (t : ℝ) ∈ Ico (min a b) (min a b + 1) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h]
      have hd := (abs_lt.mp hlen).2
      constructor <;> nlinarith [t.property.1, t.property.2]
    · rw [min_eq_right h]
      have hd := (abs_lt.mp hlen).1
      constructor <;> nlinarith [t.property.1, t.property.2]
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem x) (hmem y)).mp
    (hγ.isEmbedding.injective hxy)
  have hmul : (b - a) * (x : ℝ) = (b - a) * (y : ℝ) := by linarith
  exact mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) hmul

private theorem exists_complementary_arc_affine_parameter
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Topology.IsEmbedding γ) {A : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A p q) (hsub : A ⊆ range γ) :
    ∃ a b : ℝ, a ≠ b ∧ |b - a| < 1 ∧
      γ (a : AddCircle (1 : ℝ)) = p ∧ γ (b : AddCircle (1 : ℝ)) = q ∧
      Schoenflies.IsCutPair (range γ) p q A
        ((fun t : ℝ => γ ((a + (b - a) * t : ℝ) : AddCircle (1 : ℝ))) '' Icc 0 1) := by
  obtain ⟨z, hz⟩ := hsub hA.left_mem
  obtain ⟨w, hw⟩ := hsub hA.right_mem
  obtain ⟨a, _, ha⟩ := AddCircle.eq_coe_Ico z
  obtain ⟨θ, hθ, hθeq⟩ := AddCircle.eq_coe_Ico (w - z)
  have hθpos : 0 < θ := by
    apply hθ.1.lt_of_ne'
    intro hzero
    have hwz : w = z := sub_eq_zero.mp (by simpa [hzero] using hθeq.symm)
    exact hA.ne (hz.symm.trans (hwz ▸ hw))
  have hp : γ (a : AddCircle (1 : ℝ)) = p := ha ▸ hz
  have hq : γ ((a + θ : ℝ) : AddCircle (1 : ℝ)) = q := by
    rw [AddCircle.coe_add, ha, hθeq, add_sub_cancel]
    exact hw
  let f : ℝ → Schoenflies.Plane := fun t => γ ((a + t : ℝ) : AddCircle (1 : ℝ))
  have hf : Schoenflies.IsLoop f := by
    refine ⟨?_, ?_, ?_⟩
    · exact (hγ.continuous.comp (AddCircle.contMDiff_coe.continuous.comp
        (continuous_const.add continuous_id))).continuousOn
    · simp [f, AddCircle.coe_period]
    · intro x hx y hy hxy
      have he := hγ.injective hxy
      have hx' : a + x ∈ Ico a (a + 1) := by constructor <;> linarith only [hx.1, hx.2]
      have hy' : a + y ∈ Ico a (a + 1) := by constructor <;> linarith only [hy.1, hy.2]
      have := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hy').mp he
      linarith only [this]
  have hrange : f '' Icc (0 : ℝ) 1 = range γ := by
    apply Subset.antisymm
    · rintro _ ⟨t, _, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨y, rfl⟩
      obtain ⟨t, ht, heq⟩ := AddCircle.eq_coe_Ico (y - (a : AddCircle (1 : ℝ)))
      refine ⟨t, ⟨ht.1, ht.2.le⟩, ?_⟩
      dsimp [f]
      rw [heq, add_sub_cancel]
  have hfront : f '' Icc 0 0 ∪ f '' Icc θ 1 = f '' Icc θ 1 := by
    rw [Icc_self, image_singleton, hf.closes]
    exact union_eq_right.mpr (singleton_subset_iff.mpr ⟨1, ⟨hθ.2.le, le_rfl⟩, rfl⟩)
  have h0 : f 0 = p := by simpa only [f, add_zero] using hp
  have hθq : f θ = q := hq
  have hcut : Schoenflies.IsCutPair (range γ) p q (f '' Icc 0 θ) (f '' Icc θ 1) := by
    rw [← hrange, ← h0, ← hθq]
    refine ⟨hf.middle_IsArcBetween Schoenflies.zero_mem_I ⟨hθpos.le, hθ.2.le⟩ hθ.2.ne hθpos,
      ?_, ?_, ?_⟩
    · simpa only [hf.closes] using
        (hf.back_IsArcBetween ⟨hθpos.le, hθ.2.le⟩ hθ.2.ne hθpos).reverse
    · simpa only [hfront] using
        (Schoenflies.IsLoop.pieces_cover (f := f) Schoenflies.zero_mem_I ⟨hθpos.le, hθ.2.le⟩)
    · simpa only [hfront] using (hf.pieces_meet_at_ends Schoenflies.zero_mem_I
        ⟨hθpos.le, hθ.2.le⟩ (by norm_num) hθ.2.ne hθpos)
  have himage (x y : ℝ) :
      (fun t : ℝ => γ ((a + x + (a + y - (a + x)) * t : ℝ) : AddCircle (1 : ℝ))) '' Icc 0 1 =
        f '' uIcc x y := by
    rw [← Schoenflies.subarc_image (f := f) (a := x) (b := y)]
    congr 1
    funext t
    apply congrArg (fun v : ℝ => γ (v : AddCircle (1 : ℝ)))
    dsimp only [Schoenflies.subarc, Schoenflies.reparam, f]
    ring
  rcases hA.eq_fst_or_eq_snd_of_subset hsub hcut with heq | heq
  · refine ⟨a + 1, a + θ, by linarith only [hθ.2], ?_, ?_, hq, ?_⟩
    · rw [show a + θ - (a + 1) = θ - 1 by ring, abs_of_neg (by linarith only [hθ.2])]
      linarith only [hθpos]
    · simpa only [AddCircle.coe_add, AddCircle.coe_period, add_zero] using hp
    · rw [himage 1 θ, uIcc_of_ge hθ.2.le, heq]
      exact hcut
  · refine ⟨a, a + θ, by linarith only [hθpos], ?_, hp, hq, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos hθpos]
      exact hθ.2
    · have hi := himage 0 θ
      simp only [add_zero, uIcc_of_le hθpos.le] at hi
      rw [hi, heq]
      exact hcut.symm

private theorem exists_smooth_complementary_arc_parameter
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    {A : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A p q) (hsub : A ⊆ range γ) :
    ∃ f : ℝ → Schoenflies.Plane, ContDiff ℝ ∞ f ∧
      (∀ t, deriv f t ≠ 0) ∧ (∀ t, f t ∈ range γ) ∧ InjOn f (Icc 0 1) ∧ f 0 = p ∧ f 1 = q ∧
      Schoenflies.IsCutPair (range γ) p q A (f '' Icc 0 1) := by
  obtain ⟨a, b, hab, hlen, hp, hq, hcut⟩ :=
    exists_complementary_arc_affine_parameter hγ.isEmbedding hA hsub
  let l : ℝ → ℝ := fun t => a + (b - a) * t
  let f : ℝ → Schoenflies.Plane := fun t => γ (l t : AddCircle (1 : ℝ))
  have hlin : Manifold.IsImmersion 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ l := by
    apply DifferentialGeometry.Topology.Manifold.isImmersion_of_injective_mfderiv (by simp)
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
    intro t
    rw [mfderiv_eq_fderiv]
    change Function.Injective (fderiv ℝ l t)
    have hd : HasDerivAt l (b - a) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (b - a)).const_add a
    rw [hd.hasFDerivAt.fderiv]
    intro x y hxy
    change x * (b - a) = y * (b - a) at hxy
    exact mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (by simpa using hxy)
  have hcoe := DifferentialGeometry.Topology.Manifold.isImmersion_of_isLocalDiffeomorph
    AddCircle.isLocalDiffeomorph_coe
  have hf := (hlin.comp hcoe (by simp)).comp hγ.isImmersion (by simp)
  refine ⟨f, hf.contMDiff.contDiff, ?_, fun t => mem_range_self _, ?_, by simpa [f, l] using hp,
    by simpa [f, l] using hq, hcut⟩
  · intro t ht
    have hi := (hf.isImmersionAt t).mfderiv_injective (by simp)
    rw [mfderiv_eq_fderiv] at hi
    change Function.Injective (fderiv ℝ f t) at hi
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hi (ht.trans (map_zero _).symm))
  · intro x hx y hy heq
    have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ Ico (min a b) (min a b + 1) := by
      rcases le_total a b with h | h
      · rw [min_eq_left h]
        have hd := (abs_lt.mp hlen).2
        constructor <;> dsimp only [l] <;> nlinarith [ht.1, ht.2]
      · rw [min_eq_right h]
        have hd := (abs_lt.mp hlen).1
        constructor <;> dsimp only [l] <;> nlinarith [ht.1, ht.2]
    have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem x hx) (hmem y hy)).mp
      (hγ.isEmbedding.injective heq)
    have hmul : (b - a) * x = (b - a) * y := by linarith only [he]
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab.symm) hmul

private theorem exists_smooth_parameter_of_circle_cut_pair
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    {A C : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hcut : Schoenflies.IsCutPair (range γ) p q A C) :
    ∃ f : ℝ → Schoenflies.Plane, ContDiff ℝ ∞ f ∧
      (∀ t, deriv f t ≠ 0) ∧ (∀ t, f t ∈ range γ) ∧ InjOn f (Icc 0 1) ∧
      f 0 = p ∧ f 1 = q ∧ f '' Icc 0 1 = C := by
  obtain ⟨f, hf, hdf, hfrange, hinj, h0, h1, hfcut⟩ :=
    exists_smooth_complementary_arc_parameter hγ hcut.fst hcut.fst_subset
  obtain ⟨x, hx, hxpq⟩ := Set.not_subset.mp hcut.fst.not_subset_pair
  exact ⟨f, hf, hdf, hfrange, hinj, h0, h1,
    (hfcut.eq_of_mem_diff hcut hx hx hxpq).2⟩

theorem exists_smooth_parameter_of_arc_subset_circle
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    {C : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hC : Schoenflies.IsArcBetween C p q) (hsub : C ⊆ range γ) :
    ∃ f : ℝ → Schoenflies.Plane, ContDiff ℝ ∞ f ∧
      (∀ t, deriv f t ≠ 0) ∧ (∀ t, f t ∈ range γ) ∧ InjOn f (Icc 0 1) ∧
      f 0 = p ∧ f 1 = q ∧ f '' Icc 0 1 = C := by
  obtain ⟨_, _, _, _, _, _, _, hcut⟩ :=
    exists_smooth_complementary_arc_parameter hγ hC hsub
  exact exists_smooth_parameter_of_circle_cut_pair hγ hcut.symm


theorem exists_isSmoothEmbedding_complementary_arc
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    {A : Set Schoenflies.Plane} {p q : Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A p q) (hsub : A ⊆ range γ) :
    ∃ β : unitInterval → Schoenflies.Plane,
      Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞ β ∧
      β 0 = p ∧ β 1 = q ∧ Schoenflies.IsCutPair (range γ) p q A (range β) := by
  obtain ⟨a, b, hab, hlen, hp, hq, hcut⟩ :=
    exists_complementary_arc_affine_parameter hγ.isEmbedding hA hsub
  let β : unitInterval → Schoenflies.Plane := fun t =>
    γ ((a + (b - a) * (t : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hβ := isSmoothEmbedding_interval_addCircle hγ hab hlen
  have hrange : range β =
      (fun t : ℝ => γ ((a + (b - a) * t : ℝ) : AddCircle (1 : ℝ))) '' Icc 0 1 := by
    rw [← @Subtype.range_coe ℝ (Icc (0 : ℝ) 1), ← range_comp]
    rfl
  refine ⟨β, hβ, ?_, ?_, ?_⟩
  · simpa [β] using hp
  · simpa [β] using hq
  · rwa [hrange]

theorem exists_isSmoothEmbedding_complementary_arc_of_isEmbedding
    {γ : AddCircle (1 : ℝ) → Schoenflies.Plane}
    (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ)
    {α : unitInterval → Schoenflies.Plane} (hα : Topology.IsEmbedding α)
    (hsub : range α ⊆ range γ) :
    ∃ β : unitInterval → Schoenflies.Plane,
      Manifold.IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞ β ∧
      β 0 = α 0 ∧ β 1 = α 1 ∧
      range α ∪ range β = range γ ∧ range α ∩ range β = {α 0, α 1} := by
  obtain ⟨β, hβ, h0, h1, hcut⟩ := exists_isSmoothEmbedding_complementary_arc hγ
    (Schoenflies.isArcBetween_range_of_isEmbedding hα) hsub
  exact ⟨β, hβ, h0, h1, hcut.union_eq, hcut.inter_eq⟩

end DifferentialGeometry.Topology.PlanarJordan
end
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/SmoothArc.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/HeightComponents.lean ======
section


open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem image_superlevel_component_level_of_no_critical_values
    {E H M X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace X]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {e : M → X × ℝ} (he : _root_.Topology.IsEmbedding e)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).2))
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact ((fun x => (e x).2) ⁻¹' Icc a b))
    (hregular : ∀ x, (e x).2 ∈ Icc a b → ¬ IsCriticalPointAt I (fun y => (e y).2) x)
    {p : M} (hp : b ≤ (e p).2) (Φ : ℝ → X → X)
    (hΦ : ∀ x, (e x).2 = a → ContinuousOn (fun t => Φ t (e x).1) (Icc a b))
    (hΦa : EqOn (Φ a) id ((fun x => (e x).1) '' {x | (e x).2 = a}))
    (hlevels : ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) '' {x | (e x).2 = a}) =
        (fun x => (e x).1) '' {x | (e x).2 = t}) :
    ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) ''
        (connectedComponentIn {x | a ≤ (e x).2} p ∩ {x | (e x).2 = a})) =
      (fun x => (e x).1) ''
        (connectedComponentIn {x | t ≤ (e x).2} p ∩ {x | (e x).2 = t}) := by
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hpath (x : M) (hx : (e x).2 = a) :
      ∃ γ : Icc a b → M, Continuous γ ∧
        (∀ t, e (γ t) = (Φ t.val (e x).1, t.val)) ∧
        γ ⟨a, le_rfl, hab⟩ = x := by
    have hrange (t : Icc a b) : (Φ t.val (e x).1, t.val) ∈ range e := by
      have hm : Φ t.val (e x).1 ∈ (fun x => (e x).1) '' {x | (e x).2 = t.val} := by
        rw [← hlevels t.val t.property]
        exact ⟨(e x).1, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyeq⟩ := hm
      exact ⟨y, Prod.ext hyeq hy⟩
    let γ : Icc a b → M := fun t => he.toHomeomorph.symm
      ⟨(Φ t.val (e x).1, t.val), hrange t⟩
    have heq (t : Icc a b) : e (γ t) = (Φ t.val (e x).1, t.val) :=
      congrArg Subtype.val (he.toHomeomorph.apply_symm_apply
        ⟨(Φ t.val (e x).1, t.val), hrange t⟩)
    refine ⟨γ, he.toHomeomorph.symm.continuous.comp
      (((continuousOn_iff_continuous_domRestrict.mp (hΦ x hx)).prodMk
        continuous_subtype_val).subtype_mk _), heq, ?_⟩
    apply he.injective
    rw [heq]
    exact Prod.ext (hΦa ⟨x, hx, rfl⟩) hx.symm
  have hpathmem (x : M) (hx : (e x).2 = a) (t : Icc a b) :
      ∃ y ∈ connectedComponentIn {x | a ≤ (e x).2} x,
        e y = (Φ t.val (e x).1, t.val) := by
    obtain ⟨γ, hγ, heq, hγa⟩ := hpath x hx
    refine ⟨γ t, ?_, heq t⟩
    apply (isPreconnected_range hγ).subset_connectedComponentIn
      (show x ∈ range γ from ⟨⟨a, le_rfl, hab⟩, hγa⟩)
    · rintro _ ⟨u, rfl⟩
      change a ≤ (e (γ u)).2
      rw [heq]
      exact u.property.1
    · exact mem_range_self t
  intro t ht
  have hnested := connectedComponentIn_superlevel_inter_eq_of_no_critical_values hf ht.1
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage hf.continuous)
      (fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩))
    (fun x hx => hregular x ⟨hx.1, hx.2.trans ht.2⟩) (ht.2.trans hp)
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, ⟨hxC, hxlevel⟩, rfl⟩, rfl⟩
    obtain ⟨y, hyC, hyeq⟩ := hpathmem x hxlevel ⟨t, ht⟩
    have hylevel : (e y).2 = t := congrArg Prod.snd hyeq
    refine ⟨y, ⟨?_, hylevel⟩, congrArg Prod.fst hyeq⟩
    rw [← hnested]
    refine ⟨?_, hylevel.ge⟩
    rw [connectedComponentIn_eq hxC]
    exact hyC
  · rintro _ ⟨y, ⟨hyC, hylevel⟩, rfl⟩
    have hymem : (e y).1 ∈ (fun x => (e x).1) '' {x | (e x).2 = t} :=
      ⟨y, hylevel, rfl⟩
    rw [← hlevels t ht] at hymem
    obtain ⟨_, ⟨x, hxlevel, rfl⟩, hxy⟩ := hymem
    obtain ⟨z, hzC, hzeq⟩ := hpathmem x hxlevel ⟨t, ht⟩
    have hzy : z = y := he.injective (hzeq.trans (Prod.ext hxy hylevel.symm))
    subst z
    refine ⟨(e x).1, ⟨x, ⟨?_, hxlevel⟩, rfl⟩, hxy⟩
    have hyCa : y ∈ connectedComponentIn {x | a ≤ (e x).2} p :=
      connectedComponentIn_mono p (fun z hz => ht.1.trans (show t ≤ (e z).2 from hz)) hyC
    rw [connectedComponentIn_eq hyCa, ← connectedComponentIn_eq hzC]
    exact mem_connectedComponentIn hxlevel.ge

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/HeightComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/QuadraticCap.lean ======
section


open Set Metric Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem image_superlevel_component_level_eq_sphere_of_quadratic_cap
    {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {e : M → F × ℝ} (he : _root_.Topology.IsEmbedding e)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).2))
    {a b c α r : ℝ} (hab : a ≤ b) (hb : b = c + α / 2 * r ^ 2)
    (hα : α ≠ 0) (hr : 0 ≤ r)
    (hcompact : IsCompact ((fun x => (e x).2) ⁻¹' Icc a b))
    (hregular : ∀ x, (e x).2 ∈ Icc a b → ¬ IsCriticalPointAt I (fun y => (e y).2) x)
    {p : M} (hp : b ≤ (e p).2) (A : F × ℝ → F × ℝ)
    (hA : ∀ z, (A z).2 = z.2)
    (hcap : e '' connectedComponentIn {x | b ≤ (e x).2} p =
      (fun y => A (y, c + α / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (Φ : ℝ → F ≃ F)
    (hΦ : ∀ x, (e x).2 = a → ContinuousOn (fun t => Φ t (e x).1) (Icc a b))
    (hΦa : EqOn (Φ a) id ((fun x => (e x).1) '' {x | (e x).2 = a}))
    (hlevels : ∀ t ∈ Icc a b,
      Φ t '' ((fun x => (e x).1) '' {x | (e x).2 = a}) =
        (fun x => (e x).1) '' {x | (e x).2 = t}) :
    ∀ t ∈ Icc a b,
      (fun x => (e x).1) ''
        (connectedComponentIn {x | t ≤ (e x).2} p ∩ {x | (e x).2 = t}) =
      (fun y => Φ t ((Φ b).symm (A (y, b)).1)) '' sphere 0 r := by
  let C := connectedComponentIn {x | b ≤ (e x).2} p
  have hcap' : (fun x : C => e x.val) '' univ =
      (fun y => A (y, c + α / 2 * ‖y‖ ^ 2)) '' closedBall 0 r := by
    rw [image_univ]
    change range (e ∘ (Subtype.val : C → M)) = _
    rw [range_comp, Subtype.range_coe]
    exact hcap
  have htop' := Function.image_level_eq_image_sphere_of_image_quadratic_graph_eq
    (fun x : C => e x.val) A hA hα hr (subset_univ _) hcap'
  rw [← hb] at htop'
  have htop : (fun x => (e x).1) ''
      (connectedComponentIn {x | b ≤ (e x).2} p ∩ {x | (e x).2 = b}) =
      (fun y => (A (y, b)).1) '' sphere 0 r := by
    rw [← htop']
    ext y
    constructor
    · rintro ⟨x, ⟨hxC, hxlevel⟩, rfl⟩
      exact ⟨⟨x, hxC⟩, hxlevel, rfl⟩
    · rintro ⟨x, hxlevel, rfl⟩
      exact ⟨x.val, ⟨x.property, hxlevel⟩, rfl⟩
  have htransport := image_superlevel_component_level_of_no_critical_values he hf hab hcompact
    hregular hp (fun t => Φ t) hΦ hΦa hlevels
  have hbase : (fun x => (e x).1) ''
      (connectedComponentIn {x | a ≤ (e x).2} p ∩ {x | (e x).2 = a}) =
      (Φ b).symm '' ((fun y => (A (y, b)).1) '' sphere 0 r) := by
    have h := congrArg (fun S : Set F => (Φ b).symm '' S)
      ((htransport b ⟨hab, le_rfl⟩).trans htop)
    exact ((Φ b).symm_image_image _).symm.trans h
  intro t ht
  rw [← htransport t ht, hbase, image_image, image_image]

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/QuadraticCap.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SaddleCapClosingArc.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
noncomputable section

open DifferentialGeometry.Topology.Morse
  (saddleBandLevelCurve contDiffOn_saddleBandLevelCurve IsCriticalPointAt
    image_superlevel_component_level_eq_sphere_of_quadratic_cap
    eq_saddleBandLevelCurve_of_isIntegralCurveOn)
open DifferentialGeometry.Analysis.ODE (saddleBandVectorField)

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_circle_parametrization_image_sphere
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane) {r : ℝ} (hr : 0 < r) :
    ∃ γ : AddCircle (1 : ℝ) → Schoenflies.Plane,
      IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Schoenflies.Plane) ∞ γ ∧
      range γ = G '' sphere 0 r := by
  obtain ⟨γ, hγ, hγrange⟩ := exists_isSmoothEmbedding_addCircle_range_eq_sphere
    (E := Schoenflies.Plane) (by simp) 0 hr
  refine ⟨G ∘ γ, hγ.diffeomorph_comp G, ?_⟩
  rw [range_comp, hγrange]

private theorem isEmbedding_saddleBandLevelCurve_interval
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) {s τ h : ℝ}
    (hs : 0 ≤ s) (hτ : 0 < τ) (hh : 0 < h) (hh1 : h < 1) (σ : ℝ) :
    Topology.IsEmbedding (fun t : unitInterval =>
      B (saddleBandLevelCurve s τ σ (-h + (2 * h) * (t : ℝ)))) := by
  have hmem (t : unitInterval) : -h + (2 * h) * (t : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> nlinarith [t.property.1, t.property.2]
  have hc : Continuous (fun t : unitInterval =>
      B (saddleBandLevelCurve s τ σ (-h + (2 * h) * (t : ℝ)))) :=
    B.continuous.comp ((contDiffOn_saddleBandLevelCurve hs hτ σ).continuousOn.comp_continuous
      (by fun_prop) hmem)
  apply (hc.isClosedEmbedding ?_).isEmbedding
  intro x y hxy
  have heq := congrArg Prod.fst (B.injective hxy)
  change -h + (2 * h) * (x : ℝ) = -h + (2 * h) * (y : ℝ) at heq
  apply Subtype.ext
  nlinarith

theorem exists_saddleBandLevelCurve_complementary_arc_lift
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    {e : M → Schoenflies.Plane × ℝ}
    (he : IsSmoothEmbedding I 𝓘(ℝ, Schoenflies.Plane × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s τ σ h r a : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hh : 0 < h) (hh1 : h < 1)
    (hr : 0 < r)
    (hselected : B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ⊆ G '' sphere 0 r)
    (hcircle : (fun y => (y, a)) '' (G '' sphere 0 r) ⊆ range e) :
    ∃ β : unitInterval → Schoenflies.Plane, ∃ η : unitInterval → M,
      IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞ β ∧
      ContMDiff (𝓡∂ 1) I ∞ η ∧ Topology.IsEmbedding η ∧
      (∀ t, e (η t) = (β t, a)) ∧
      β 0 = B (saddleBandLevelCurve s τ σ (-h)) ∧
      β 1 = B (saddleBandLevelCurve s τ σ h) ∧
      B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∪ range β = G '' sphere 0 r ∧
      B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∩ range β =
        {B (saddleBandLevelCurve s τ σ (-h)), B (saddleBandLevelCurve s τ σ h)} := by
  let α : unitInterval → Schoenflies.Plane := fun t =>
    B (saddleBandLevelCurve s τ σ (-h + (2 * h) * (t : ℝ)))
  have hα : Topology.IsEmbedding α := isEmbedding_saddleBandLevelCurve_interval B hs hτ hh hh1 σ
  have hαrange : range α = B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) := by
    have hp : range (fun t : unitInterval => -h + (2 * h) * (t : ℝ)) = Icc (-h) h := by
      have heq : (fun t : unitInterval => -h + (2 * h) * (t : ℝ)) =
          Schoenflies.reparam (-h) h ∘ (Subtype.val : unitInterval → ℝ) := by
        funext t
        dsimp [Schoenflies.reparam]
        ring
      rw [heq, range_comp, Subtype.range_coe, Schoenflies.image_reparam_I,
        uIcc_of_le (by linarith : -h ≤ h)]
    change range ((B ∘ saddleBandLevelCurve s τ σ) ∘ _) = _
    rw [range_comp, hp, image_comp]
  have hα0 : α 0 = B (saddleBandLevelCurve s τ σ (-h)) := by simp [α]
  have hα1 : α 1 = B (saddleBandLevelCurve s τ σ h) := by
    change B (saddleBandLevelCurve s τ σ (-h + (2 * h) * 1)) = _
    congr 2
    ring
  obtain ⟨γ, hγ, hγrange⟩ := exists_circle_parametrization_image_sphere G hr
  obtain ⟨β, hβ, h0, h1, hunion, hinter⟩ :=
    DifferentialGeometry.Topology.PlanarJordan.exists_isSmoothEmbedding_complementary_arc_of_isEmbedding
      hγ hα (by rw [hαrange, hγrange]; exact hselected)
  have hβcircle : range β ⊆ G '' sphere 0 r := by
    rw [← hγrange, ← hunion]
    exact subset_union_right
  have hβe : range (fun t => (β t, a)) ⊆ range e := by
    rintro _ ⟨t, rfl⟩
    exact hcircle ⟨β t, hβcircle (mem_range_self t), rfl⟩
  let η := he.lift (fun t => (β t, a)) hβe
  have hη : ContMDiff (𝓡∂ 1) I ∞ η :=
    he.contMDiff_lift (hβ.contMDiff.prodMk_space contMDiff_const) hβe
  have heq : ∀ t, e (η t) = (β t, a) := he.comp_lift hβe
  have hηemb : Topology.IsEmbedding η := by
    apply Topology.IsEmbedding.of_comp hη.continuous he.contMDiff.continuous
    have hh := (isEmbedding_prodMkLeft a).comp hβ.isEmbedding
    simpa only [Function.comp_def, heq] using hh
  refine ⟨β, η, hβ, hη, hηemb, heq, h0.trans hα0, h1.trans hα1, ?_, ?_⟩
  · simpa only [hαrange, hγrange] using hunion
  · simpa only [hαrange, hα0, hα1] using hinter

theorem contMDiff_and_isSmoothEmbedding_level_arc_transport
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H}
    {e : M → Schoenflies.Plane × ℝ}
    (he : IsSmoothEmbedding I 𝓘(ℝ, Schoenflies.Plane × ℝ) ∞ e)
    {β : unitInterval → Schoenflies.Plane} {η : unitInterval → M}
    (hβ : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞ β)
    (hη : ContMDiff (𝓡∂ 1) I ∞ η)
    (Φ : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2))
    (hΦi : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2))
    (hΦ0 : Φ 0 = Diffeomorph.refl I M ∞)
    {N : Set M} (hN : IsOpen N) (hηN : range η ⊆ N)
    {ell d δ τ : ℝ} (hwindow : δ + |τ| < d)
    (hheight : ∀ t ∈ Icc (-d) d, ∀ x ∈ N, (e (Φ t x)).2 = (e x).2 + t)
    (hηeq : ∀ u, e (η u) = (β u, ell + τ))
    (A : ℝ → (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (hAe : ∀ t ∈ Icc (-d) d, ∀ x, A t (e x) = e (Φ t x)) :
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) I ∞
      (fun q : ℝ × unitInterval => Φ (q.1 - τ) (η q.2)) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Schoenflies.Plane) ∞
      (fun q : ℝ × unitInterval => (e (Φ (q.1 - τ) (η q.2))).1) ∧
    (∀ t ∈ Icc (-δ) δ,
      IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞
        (fun u => (e (Φ (t - τ) (η u))).1) ∧
      ∀ u, (e (Φ (t - τ) (η u))).2 = ell + t) ∧
    (∀ u, Φ (τ - τ) (η u) = η u ∧
      (e (Φ (τ - τ) (η u))).1 = β u) ∧
    IsCompact ((fun q : ℝ × unitInterval => e (Φ (q.1 - τ) (η q.2))) ''
      (Icc (-δ) δ ×ˢ univ)) ∧
    ∃ V : Set (Schoenflies.Plane × ℝ), IsOpen V ∧
      e '' ((fun q : ℝ × M => Φ q.1 q.2) ''
        (Ioo (-d) d ×ˢ (N ∩ {x | (e x).2 = ell + τ}))) = V ∩ range e ∧
      (fun q : ℝ × unitInterval => e (Φ (q.1 - τ) (η q.2))) ''
        (Icc (-δ) δ ×ˢ univ) ⊆ V := by
  have hfamily : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) I ∞
      (fun q : ℝ × unitInterval => Φ (q.1 - τ) (η q.2)) :=
    hΦ.comp ((contMDiff_fst.sub contMDiff_const).prodMk (hη.comp contMDiff_snd))
  have hspatial := he.contMDiff.comp hfamily
  have hplane : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Schoenflies.Plane) ∞
      (fun q : ℝ × unitInterval => (e (Φ (q.1 - τ) (η q.2))).1) :=
    contDiff_fst.contMDiff.comp hspatial
  have htime (t : ℝ) (ht : t ∈ Icc (-δ) δ) : t - τ ∈ Ioo (-d) d := by
    constructor <;> linarith [ht.1, ht.2, neg_abs_le τ, le_abs_self τ]
  have hh (t : ℝ) (ht : t ∈ Icc (-δ) δ) (u : unitInterval) :
      (e (Φ (t - τ) (η u))).2 = ell + t := by
    rw [hheight (t - τ) ⟨(htime t ht).1.le, (htime t ht).2.le⟩
      (η u) (hηN (mem_range_self u)), hηeq]
    ring
  refine ⟨hfamily, hplane, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨?_, hh t ht⟩
    have hbase : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane × ℝ) ∞
        (fun u => (β u, ell + τ)) := hβ.graph contDiff_const
    have hshift : IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane × ℝ) ∞
        (fun u => e (Φ (t - τ) (η u))) := by
      have h := hbase.diffeomorph_comp (A (t - τ))
      convert h using 1
      funext u
      change e (Φ (t - τ) (η u)) = A (t - τ) (β u, ell + τ)
      rw [← hηeq, hAe (t - τ) ⟨(htime t ht).1.le, (htime t ht).2.le⟩]
    exact hshift.fst_Icc_of_snd_eq_const (hh t ht)
  · intro u
    rw [sub_self, hΦ0]
    exact ⟨rfl, congrArg Prod.fst (hηeq u)⟩
  · exact (isCompact_Icc.prod isCompact_univ).image hspatial.continuous
  · have hΩ : IsOpen ((fun q : ℝ × M => Φ q.1 q.2) ''
        (Ioo (-d) d ×ˢ (N ∩ {x | (e x).2 = ell + τ}))) := by
      apply Homeomorph.isOpen_image_prod_level_of_height_translation
        (fun t => (Φ t).toHomeomorph) hΦi.continuous
        (continuous_snd.comp he.contMDiff.continuous) hN isOpen_Ioo
      intro t ht x hx
      exact hheight t ⟨ht.1.le, ht.2.le⟩ x hx
    obtain ⟨V, hV, hVe⟩ := he.isEmbedding.isInducing.image_eq_isOpen_inter_range hΩ
    refine ⟨V, hV, hVe, ?_⟩
    rintro _ ⟨⟨t, u⟩, ⟨ht, _⟩, rfl⟩
    have hz : e (Φ (t - τ) (η u)) ∈ e ''
        ((fun q : ℝ × M => Φ q.1 q.2) ''
          (Ioo (-d) d ×ˢ (N ∩ {x | (e x).2 = ell + τ}))) :=
      ⟨Φ (t - τ) (η u), ⟨(t - τ, η u),
        ⟨htime t ht, hηN (mem_range_self u), congrArg Prod.snd (hηeq u)⟩, rfl⟩, rfl⟩
    rw [hVe] at hz
    exact hz.1

theorem isCutPair_of_level_arc
    {M : Type*} [TopologicalSpace M]
    {e : M → Schoenflies.Plane × ℝ} (he : Continuous e) (hei : Function.Injective e)
    {η : unitInterval → M} (hη : Continuous η) (hηi : Function.Injective η)
    {a : ℝ} (hlevel : ∀ t, (e (η t)).2 = a) {p : M}
    (hbase : η 0 ∈ connectedComponentIn {x | a ≤ (e x).2} p)
    {C : Set Schoenflies.Plane} (hC : Schoenflies.IsJordanCurve C)
    (hcircle : (fun x => (e x).1) ''
      (connectedComponentIn {x | a ≤ (e x).2} p ∩ {x | (e x).2 = a}) = C)
    {A : Set Schoenflies.Plane}
    (hA : Schoenflies.IsArcBetween A (e (η 0)).1 (e (η 1)).1)
    (hAsub : A ⊆ C)
    (hne : ∃ z ∈ A, z ∉ range (fun t => (e (η t)).1)) :
    Schoenflies.IsCutPair C (e (η 0)).1 (e (η 1)).1 A
      (range (fun t => (e (η t)).1)) := by
  have hcomponent : range η ⊆ connectedComponentIn {x | a ≤ (e x).2} p := by
    rw [connectedComponentIn_eq hbase]
    apply (isPreconnected_range hη).subset_connectedComponentIn (mem_range_self (0 : unitInterval))
    rintro _ ⟨t, rfl⟩
    exact (hlevel t).ge
  have hsub : range (fun t => (e (η t)).1) ⊆ C := by
    rintro _ ⟨t, rfl⟩
    rw [← hcircle]
    exact ⟨η t, ⟨hcomponent (mem_range_self t), hlevel t⟩, rfl⟩
  have hemb : _root_.Topology.IsEmbedding (fun t => (e (η t)).1) := by
    apply ((he.comp hη).fst.isClosedEmbedding ?_).isEmbedding
    intro t u htu
    apply hηi
    apply hei
    exact Prod.ext htu ((hlevel t).trans (hlevel u).symm)
  have harc := Schoenflies.isArcBetween_range_of_isEmbedding hemb
  obtain ⟨A₀, A₁, hcut₀⟩ := Schoenflies.exists_isCutPair hC
    (hAsub hA.left_mem) (hAsub hA.right_mem) hA.ne
  have hcutA : ∃ B, Schoenflies.IsCutPair C (e (η 0)).1 (e (η 1)).1 A B := by
    rcases hA.eq_fst_or_eq_snd_of_subset hAsub hcut₀ with h | h
    · exact ⟨A₁, h.symm ▸ hcut₀⟩
    · exact ⟨A₀, h.symm ▸ hcut₀.symm⟩
  obtain ⟨B, hcut⟩ := hcutA
  rcases harc.eq_fst_or_eq_snd_of_subset hsub hcut with h | h
  · obtain ⟨z, hzA, hz⟩ := hne
    exact False.elim (hz (h.symm ▸ hzA))
  · simpa only [h] using hcut

theorem exists_diffeomorph_height_cap_component_level
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p : SphereTwo} {a r : ℝ} (hr : 0 < r) (hab : a ≤ e p 2 - r ^ 2 / 2)
    (hregular : ∀ x, e x 2 ∈ Ico a (e p 2) →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x)
    (A : ((EuclideanSpace ℝ (Fin 2)) × ℝ) ≃ₘ[ℝ] ((EuclideanSpace ℝ (Fin 2)) × ℝ))
    (hA : ∀ z, (A z).2 = z.2)
    (hcap : (EuclideanSpace.equivProdLast 2 ∘ e) ''
      connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
        (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)))
    (hΦ : Continuous (fun z : ℝ × (EuclideanSpace ℝ (Fin 2)) => Φ z.1 z.2))
    (hΦa : Φ a = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞)
    (hlevels : ∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
      Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = a}) =
        (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t})
    {t : ℝ} (ht : t ∈ Icc a (e p 2 - r ^ 2 / 2)) :
    ∃ G : (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
      (G : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))) =
        (fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm (A (y, e p 2 - r ^ 2 / 2)).1)) ∧
      (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
        (connectedComponentIn {x | t ≤ e x 2} p ∩ {x | e x 2 = t}) = G '' sphere 0 r := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hbp : e p 2 - r ^ 2 / 2 < e p 2 := by nlinarith [sq_pos_of_pos hr]
  have hboundary := image_superlevel_component_level_eq_sphere_of_quadratic_cap
    (e := L ∘ e) (I := 𝓡 2) (c := e p 2) (α := -1)
    (L.toHomeomorph.isEmbedding.comp he.isEmbedding) hf hab
    (by ring) (by norm_num) hr.le
    (isClosed_Icc.preimage hf.continuous).isCompact
    (fun x hx => hregular x ⟨hx.1, hx.2.trans_lt hbp⟩) hbp.le A hA hcap
    (fun v => (Φ v).toEquiv)
    (fun x _ => (hΦ.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (by intro y _; change Φ a y = y; rw [hΦa]; rfl) hlevels
  let Ap : ((EuclideanSpace ℝ (Fin 2)) × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ),
      (𝓡 2).prod 𝓘(ℝ)⟯ ((EuclideanSpace ℝ (Fin 2)) × ℝ) :=
    { toEquiv := A.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.symm.contMDiff }
  let G := (Ap.restrictFiber hA (e p 2 - r ^ 2 / 2)).trans
    ((Φ (e p 2 - r ^ 2 / 2)).symm.trans (Φ t))
  exact ⟨G, rfl, hboundary t ht⟩

theorem isCutPair_of_height_cap_level_arc
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p : SphereTwo} {a r : ℝ} (hr : 0 < r) (hab : a ≤ e p 2 - r ^ 2 / 2)
    (hregular : ∀ x, e x 2 ∈ Ico a (e p 2) →
      ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt (𝓡 2) (fun y => e y 2) x)
    (A : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (hA : ∀ z, (A z).2 = z.2)
    (hcap : (EuclideanSpace.equivProdLast 2 ∘ e) ''
      connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
        (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (Φ : ℝ → Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (hΦ : Continuous (fun z : ℝ × Schoenflies.Plane => Φ z.1 z.2))
    (hΦa : Φ a = Diffeomorph.refl (𝓡 2) Schoenflies.Plane ∞)
    (hlevels : ∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
      Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = a}) =
        (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t})
    {t : ℝ} (ht : t ∈ Icc a (e p 2 - r ^ 2 / 2))
    {η : unitInterval → SphereTwo} (hη : Continuous η) (hηi : Function.Injective η)
    (hlevel : ∀ u, e (η u) 2 = t)
    {Arc : Set Schoenflies.Plane}
    (hArc : Schoenflies.IsArcBetween Arc
      (EuclideanSpace.equivProdLast 2 (e (η 0))).1
      (EuclideanSpace.equivProdLast 2 (e (η 1))).1)
    (hselected : Arc ⊆ (fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
      (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r)
    (hne : ∃ z ∈ Arc, z ∉ range (fun u => (EuclideanSpace.equivProdLast 2 (e (η u))).1)) :
    Schoenflies.IsCutPair
      ((fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
        (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r)
      (EuclideanSpace.equivProdLast 2 (e (η 0))).1
      (EuclideanSpace.equivProdLast 2 (e (η 1))).1 Arc
      (range (fun u => (EuclideanSpace.equivProdLast 2 (e (η u))).1)) := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  have heL := L.toHomeomorph.isEmbedding.comp he.isEmbedding
  obtain ⟨G, hG, hboundary⟩ := exists_diffeomorph_height_cap_component_level
    he hr hab hregular A hA hcap Φ hΦ hΦa hlevels ht
  have hC : Schoenflies.IsJordanCurve (G '' sphere 0 r) :=
    PlanarJordan.isJordanCurve_image_sphere G.toHomeomorph 0 hr
  rw [hG] at hC hboundary
  have hbase : η 0 ∈ connectedComponentIn {x | t ≤ e x 2} p := by
    have hm := hselected hArc.left_mem
    obtain ⟨x, ⟨hx, hxlevel⟩, hxeq⟩ := hboundary.symm.subset hm
    have hxη : x = η 0 := heL.injective
      (Prod.ext hxeq (hxlevel.trans (hlevel 0).symm))
    exact hxη ▸ hx
  exact isCutPair_of_level_arc heL.continuous heL.injective hη hηi
    hlevel hbase hC hboundary hArc hselected hne

theorem range_eq_sdiff_image_saddleBandLevelCurve
    {X P : Type*} {γ : X → P} {B : (ℝ × ℝ) → P}
    (hB : Function.Injective B) {s τ σ h : ℝ} {C : Set P}
    (hunion : B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∪ range γ = C)
    (hinter : B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∩ range γ =
      {B (saddleBandLevelCurve s τ σ (-h)), B (saddleBandLevelCurve s τ σ h)}) :
    range γ = C \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) := by
  have hinj : Function.Injective (fun u => B (saddleBandLevelCurve s τ σ u)) := by
    intro u v huv
    exact congrArg Prod.fst (hB huv)
  have hdiff : B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) =
      (B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h)) \ range γ := by
    simp only [image_image] at hinj ⊢
    rw [← Icc_sdiff_both, image_sdiff hinj, image_pair]
    rw [← image_image, ← hinter]
    ext y
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [hdiff, ← hunion]
  ext y
  simp only [mem_sdiff, mem_union]
  tauto

theorem range_lift_eq_sdiff_image_saddleBandLevelCurve
    {M X P : Type*} {e : M → P × ℝ} (he : Function.Injective e)
    {η : X → M} {γ : X → P} {B : (ℝ × ℝ) → P}
    (hB : Function.Injective B) {s τ σ h a : ℝ} {C : Set P}
    (heq : ∀ u, e (η u) = (γ u, a))
    (hunion : B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∪ range γ = C)
    (hinter : B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∩ range γ =
      {B (saddleBandLevelCurve s τ σ (-h)), B (saddleBandLevelCurve s τ σ h)}) :
    range η = {x | (e x).2 = a ∧ (e x).1 ∈
      C \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} := by
  have hγ := range_eq_sdiff_image_saddleBandLevelCurve hB hunion hinter
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rw [mem_ofPred_eq, heq]
    exact ⟨rfl, hγ ▸ mem_range_self u⟩
  · rintro ⟨hx, hxc⟩
    rw [← hγ] at hxc
    obtain ⟨u, hu⟩ := hxc
    refine ⟨u, he ?_⟩
    rw [heq, hu, ← hx]

theorem exists_open_endpoint_saddleBandLevelCurve_transport
    {M : Type*} [TopologicalSpace M] {e : M → Schoenflies.Plane × ℝ}
    {η : unitInterval → M} (hη : Continuous η)
    {γ : unitInterval → Schoenflies.Plane} (hγ : Continuous γ)
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) (G : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {s τ σ c h k R r D : ℝ} (hs : 0 ≤ s) (hσ : σ ^ 2 = 1)
    (hh : 0 ≤ h) (hk : k < 1) (hr : 0 < r) (hD : 0 < D) (hDsh : D < τ + s * h ^ 2)
    (heq : ∀ u, e (η u) = (γ u, c + s + τ))
    (hγ0 : γ 0 = B (saddleBandLevelCurve s τ σ (-h)))
    (hγ1 : γ 1 = B (saddleBandLevelCurve s τ σ h))
    (hend0 : saddleBandLevelCurve s τ σ (-h) ∈ Ioo (-k) k ×ˢ Ioo (-R) R)
    (hend1 : saddleBandLevelCurve s τ σ h ∈ Ioo (-k) k ×ˢ Ioo (-R) R)
    (hside : ∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
      (B z ∈ interior (G '' closedBall 0 r) ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
      (B z ∈ G '' closedBall 0 r ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2))
    (hsub : range γ ⊆ (G '' sphere 0 r) \
      B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h))
    {P : Set M} (hP : IsOpen P) (hη0 : η 0 ∈ P) (hη1 : η 1 ∈ P)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ x ∈ P, IsIntegralCurveOn (fun t => B.symm (e (Φ t x)).1)
      (fun _ => saddleBandVectorField) (Icc (-D) D))
    (hreg : ∀ x ∈ P, ∀ t ∈ Icc (-D) D,
      (1 - (B.symm (e (Φ t x)).1).1 ^ 2) * (B.symm (e (Φ t x)).1).2 ≠ 0) :
    ∃ W : Set unitInterval, IsOpen W ∧ (0 : unitInterval) ∈ W ∧ (1 : unitInterval) ∈ W ∧
      W ⊆ η ⁻¹' P ∧
      ∀ u ∈ W,
        B.symm (γ u) ∈ Ioo (-k) k ×ˢ Ioo (-R) R ∧
        h ^ 2 ≤ (B.symm (γ u)).1 ^ 2 ∧
        γ u = B (saddleBandLevelCurve s τ σ (B.symm (γ u)).1) ∧
        ∀ t ∈ Icc (-D) D,
          (e (Φ t (η u))).1 = B (saddleBandLevelCurve s (τ + t) σ (B.symm (γ u)).1) := by
  let W := η ⁻¹' P ∩ (fun u => B.symm (γ u)) ⁻¹' (Ioo (-k) k ×ˢ Ioo (-R) R)
  have hW : IsOpen W := (hP.preimage hη).inter
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (B.symm.continuous.comp hγ))
  have hzero : (0 : unitInterval) ∈ W := by
    refine ⟨hη0, ?_⟩
    change B.symm (γ 0) ∈ Ioo (-k) k ×ˢ Ioo (-R) R
    rw [hγ0, B.symm_apply_apply]
    exact hend0
  have hone : (1 : unitInterval) ∈ W := by
    refine ⟨hη1, ?_⟩
    change B.symm (γ 1) ∈ Ioo (-k) k ×ˢ Ioo (-R) R
    rw [hγ1, B.symm_apply_apply]
    exact hend1
  refine ⟨W, hW, hzero, hone, inter_subset_left, ?_⟩
  intro u hu
  let z := B.symm (γ u)
  have hz : z ∈ Ioo (-k) k ×ˢ Ioo (-R) R := hu.2
  have hκ : z = saddleBandLevelCurve s τ σ z.1 :=
    PlanarJordan.eq_saddleBandLevelCurve_of_mem_image_sphere B G hσ hk hr hside hz
      (by simpa only [z, B.apply_symm_apply] using (hsub (mem_range_self u)).1)
  have hnot : z.1 ∉ Ioo (-h) h := by
    intro hin
    exact (hsub (mem_range_self u)).2 ⟨z, ⟨z.1, hin, hκ.symm⟩, B.apply_symm_apply _⟩
  have hsquare : h ^ 2 ≤ z.1 ^ 2 := by
    by_contra hn
    apply hnot
    constructor <;> nlinarith
  have hinit : B.symm (e (Φ 0 (η u))).1 = saddleBandLevelCurve s τ σ z.1 := by
    rw [hΦ0, heq]
    exact hκ
  have htime : D < τ + s * z.1 ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsquare hs
    linarith
  have heqcurve := eq_saddleBandLevelCurve_of_isIntegralCurveOn hD
    (hflow (η u) hu.1) (hreg (η u) hu.1) hinit htime hσ
    (show z.1 ∈ Ioo (-1 : ℝ) 1 by constructor <;> linarith [hz.1.1, hz.1.2])
  refine ⟨hz, hsquare, ?_, ?_⟩
  · exact (B.apply_symm_apply _).symm.trans (congrArg B hκ)
  · intro t ht
    have hh := congrArg B (heqcurve ht)
    simpa only [B.apply_symm_apply] using hh

theorem exists_height_preserving_diffeomorph_of_transported_level_arc
    {M : Type*} {f : M → Schoenflies.Plane × ℝ}
    {η : unitInterval → M} {γ : unitInterval → Schoenflies.Plane}
    {Φ : ℝ → M → M} {ell δ τ h ρ : ℝ}
    (hτ : τ ∈ Icc (-δ) δ) (hzero : ∀ x, Φ 0 x = x)
    (hinitial : ∀ u, f (η u) = (γ u, ell + τ))
    (hfamily : ContMDiffOn (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Schoenflies.Plane) ∞
      (fun q : ℝ × unitInterval => (f (Φ (q.1 - τ) (η q.2))).1)
      (Icc (-δ) δ ×ˢ univ))
    (hslices : ∀ t ∈ Icc (-δ) δ, IsSmoothEmbedding (𝓡∂ 1)
      𝓘(ℝ, Schoenflies.Plane) ∞ (fun u => (f (Φ (t - τ) (η u))).1))
    (hheight : ∀ t ∈ Icc (-δ) δ, ∀ u, (f (Φ (t - τ) (η u))).2 = ell + t)
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane)
    (havoid : ∀ t ∈ Icc (-δ) δ, ∀ u,
      B.symm (f (Φ (t - τ) (η u))).1 ∉ Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ)
    {W : Set ℝ} (hW : IsOpen W) (hIW : Icc (ell - δ) (ell + δ) ⊆ W) :
    ∃ D : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ),
      (∀ y, (D y).2 = y.2) ∧
      (∀ y, D (y, ell + τ) = (y, ell + τ)) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ u, D (γ u, ell + t) = f (Φ (t - τ) (η u))) ∧
      (∀ t ∈ Icc (-δ) δ, ∀ u, D.symm (f (Φ (t - τ) (η u))) = (γ u, ell + t)) ∧
      D '' (range γ ×ˢ Icc (ell - δ) (ell + δ)) =
        (fun q : ℝ × unitInterval => f (Φ (q.1 - τ) (η q.2))) ''
          (Icc (-δ) δ ×ˢ univ) ∧
      ∃ K : Set (Schoenflies.Plane × ℝ), IsCompact K ∧
        K ⊆ (B '' (Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ))ᶜ ×ˢ W ∧
        EqOn D id Kᶜ ∧ EqOn D.symm id Kᶜ := by
  let _ : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 1) unitInterval)
  let _ : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
    inferInstanceAs (IsManifold (𝓡∂ 1) ∞ unitInterval)
  let ζ : ℝ × unitInterval → Schoenflies.Plane :=
    fun q => (f (Φ (q.1 - ell - τ) (η q.2))).1
  have hshift : ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓘(ℝ).prod (𝓡∂ 1)) ∞
      (fun q : ℝ × unitInterval => (q.1 - ell, q.2)) :=
    (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
  have hshiftmem {z : ℝ} (hz : z ∈ Icc (ell - δ) (ell + δ)) :
      z - ell ∈ Icc (-δ) δ := by constructor <;> linarith [hz.1, hz.2]
  have hζ : ContMDiffOn (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Schoenflies.Plane) ∞ ζ
      (Icc (ell - δ) (ell + δ) ×ˢ univ) :=
    hfamily.comp hshift.contMDiffOn (fun _ hz => ⟨hshiftmem hz.1, mem_univ _⟩)
  have hζemb (z : ℝ) (hz : z ∈ Icc (ell - δ) (ell + δ)) :
      IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Schoenflies.Plane) ∞ (fun u => ζ (z, u)) :=
    hslices (z - ell) (hshiftmem hz)
  have hcore : IsCompact (B '' (Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ)) :=
    (isCompact_Icc.prod isCompact_Icc).image B.continuous
  have hζavoid : ζ '' (Icc (ell - δ) (ell + δ) ×ˢ univ) ⊆
      (B '' (Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ))ᶜ := by
    rintro _ ⟨⟨z, u⟩, ⟨hz, _⟩, rfl⟩ ⟨w, hw, heq⟩
    apply havoid (z - ell) (hshiftmem hz) u
    change B.symm (ζ (z, u)) ∈ _
    simpa only [← heq, B.symm_apply_apply] using hw
  have hc : ell + τ ∈ Icc (ell - δ) (ell + δ) := by
    constructor <;> linarith [hτ.1, hτ.2]
  obtain ⟨D, hDheight, hDfix, hDζ, _, K, hK, hKsub, hKid⟩ :=
    exists_height_preserving_diffeomorph_of_halfspace_level_family_at
      hc hζ hζemb hcore.isClosed.isOpen_compl hζavoid hW hIW
  have hζbase (u : unitInterval) : ζ (ell + τ, u) = γ u := by
    dsimp [ζ]
    rw [show ell + τ - ell - τ = 0 by ring, hzero, hinitial]
  have hforward (t : ℝ) (ht : t ∈ Icc (-δ) δ) (u : unitInterval) :
      D (γ u, ell + t) = f (Φ (t - τ) (η u)) := by
    have hzt : ell + t ∈ Icc (ell - δ) (ell + δ) := by
      constructor <;> linarith [ht.1, ht.2]
    have heq := hDζ (ell + t) hzt u
    rw [hζbase] at heq
    convert heq using 1
    apply Prod.ext
    · simp [ζ]
    · exact hheight t ht u
  refine ⟨D, hDheight, hDfix, hforward, ?_, ?_, K, hK, hKsub, hKid, ?_⟩
  · intro t ht u
    rw [← hforward t ht u, D.symm_apply_apply]
  · ext z
    constructor
    · rintro ⟨⟨y, t⟩, ⟨⟨u, rfl⟩, ht⟩, rfl⟩
      refine ⟨(t - ell, u), ⟨hshiftmem ht, mem_univ _⟩, ?_⟩
      simpa only [add_sub_cancel] using (hforward (t - ell) (hshiftmem ht) u).symm
    · rintro ⟨⟨t, u⟩, ⟨ht, _⟩, rfl⟩
      refine ⟨(γ u, ell + t), ⟨mem_range_self u, ?_⟩, hforward t ht u⟩
      constructor <;> linarith [ht.1, ht.2]
  · intro x hx
    apply D.injective
    change D (D.symm x) = D x
    rw [D.apply_symm_apply, hKid hx]
    rfl

end DifferentialGeometry.Topology.SphereSeparation
end
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SaddleCapClosingArc.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/SaddleComponents.lean ======
section


open Set Metric
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem exists_saddle_sectors_subset_connectedComponentIn
    {M : Type*} [TopologicalSpace M] (χ : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hzero : (0, 0) ∈ χ.source) {f : M → ℝ} {c : ℝ}
    (hmodel : ∀ z ∈ χ.source, f (χ z) = c + (z.2 ^ 2 - z.1 ^ 2) / 2)
    {p q : M}
    (hp : χ (0, 0) ∈ closure (connectedComponentIn {x | c < f x} p))
    (hq : χ (0, 0) ∈ closure (connectedComponentIn {x | c < f x} q))
    (hne : connectedComponentIn {x | c < f x} p ≠ connectedComponentIn {x | c < f x} q) :
    ∃ r > 0, ball (0 : ℝ × ℝ) r ⊆ χ.source ∧
      ((χ '' (ball 0 r ∩ {z | |z.1| < z.2}) ⊆ connectedComponentIn {x | c < f x} p ∧
        χ '' (ball 0 r ∩ {z | |z.1| < -z.2}) ⊆ connectedComponentIn {x | c < f x} q) ∨
      (χ '' (ball 0 r ∩ {z | |z.1| < z.2}) ⊆ connectedComponentIn {x | c < f x} q ∧
        χ '' (ball 0 r ∩ {z | |z.1| < -z.2}) ⊆ connectedComponentIn {x | c < f x} p)) := by
  obtain ⟨r, hr, hrχ⟩ := Metric.isOpen_iff.mp χ.open_source (0, 0) hzero
  have hcone (σ : ℝ) : Convex ℝ {z : ℝ × ℝ | |z.1| < σ * z.2} := by
    have h₁ : Convex ℝ {z : ℝ × ℝ | z.1 - σ * z.2 < 0} :=
      convex_halfSpace_lt ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩ 0
    have h₂ : Convex ℝ {z : ℝ × ℝ | -z.1 - σ * z.2 < 0} :=
      convex_halfSpace_lt ⟨fun _ _ => by simp; ring, fun _ _ => by simp; ring⟩ 0
    convert h₁.inter h₂ using 1
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hcpos : IsPreconnected (χ '' (ball 0 r ∩ {z : ℝ × ℝ | |z.1| < z.2})) := by
    apply ((convex_ball (0 : ℝ × ℝ) r).inter (by simpa using hcone 1)).isPreconnected.image
    exact χ.continuousOn.mono (inter_subset_left.trans hrχ)
  have hcneg : IsPreconnected (χ '' (ball 0 r ∩ {z : ℝ × ℝ | |z.1| < -z.2})) := by
    apply ((convex_ball (0 : ℝ × ℝ) r).inter (by simpa using hcone (-1))).isPreconnected.image
    exact χ.continuousOn.mono (inter_subset_left.trans hrχ)
  have hN : χ '' ball (0 : ℝ × ℝ) r ∈ 𝓝 (χ (0, 0)) :=
    ((χ.isOpen_image_iff_of_subset_source hrχ).mpr isOpen_ball).mem_nhds
      (mem_image_of_mem χ (mem_ball_self hr))
  have hsplit (z : ℝ × ℝ) : z.1 ^ 2 < z.2 ^ 2 ↔ |z.1| < z.2 ∨ |z.1| < -z.2 := by
    rw [← sq_abs z.1, ← sq_abs z.2, sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)]
    exact lt_abs
  have hcover : (χ '' ball (0 : ℝ × ℝ) r) ∩ {x | c < f x} =
      χ '' (ball 0 r ∩ {z | |z.1| < z.2}) ∪ χ '' (ball 0 r ∩ {z | |z.1| < -z.2}) := by
    ext x
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hxf⟩
      rw [mem_ofPred_eq, hmodel z (hrχ hz)] at hxf
      have hsq : z.1 ^ 2 < z.2 ^ 2 := by linarith
      rcases (hsplit z).mp hsq with hpos | hneg
      · exact Or.inl ⟨z, ⟨hz, hpos⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨hz, hneg⟩, rfl⟩
    · rintro (⟨z, ⟨hz, hsign⟩, rfl⟩ | ⟨z, ⟨hz, hsign⟩, rfl⟩)
      · refine ⟨⟨z, hz, rfl⟩, ?_⟩
        rw [mem_ofPred_eq, hmodel z (hrχ hz)]
        have hsq := (hsplit z).mpr (Or.inl hsign)
        linarith
      · refine ⟨⟨z, hz, rfl⟩, ?_⟩
        rw [mem_ofPred_eq, hmodel z (hrχ hz)]
        have hsq := (hsplit z).mpr (Or.inr hsign)
        linarith
  exact ⟨r, hr, hrχ,
    hcpos.subset_connectedComponentIn_pair_of_mem_closure hcneg hN hcover hp hq hne⟩

theorem exists_saddle_band_sectors_subset_connectedComponentIn
    {M : Type*} [TopologicalSpace M] (χ : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hzero : (0, 0) ∈ χ.source) {f : M → ℝ} {c s : ℝ} (hs : 0 < s)
    (hmodel : ∀ z ∈ χ.source, f (χ z) = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {p q : M}
    (hp : χ (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} p))
    (hq : χ (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} q))
    (hne : connectedComponentIn {x | c + s < f x} p ≠ connectedComponentIn {x | c + s < f x} q) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ (0, 0) ∈ V ∧ V ⊆ χ.source ∧
      ((χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ 0 < z.2} ⊆ connectedComponentIn {x | c + s < f x} p ∧
        χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ z.2 < 0} ⊆ connectedComponentIn {x | c + s < f x} q) ∨
      (χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ 0 < z.2} ⊆ connectedComponentIn {x | c + s < f x} q ∧
        χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ z.2 < 0} ⊆
          connectedComponentIn {x | c + s < f x} p)) := by
  let F : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) := (saddleBandChart hs).trans
    (((EuclideanSpace.equiv (Fin 2) ℝ).trans
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toDiffeomorph)
  have hF (z : ℝ × ℝ) : F z = (Real.sqrt (z.2 ^ 2 + 2 * s) * z.1, z.2) := by
    rfl
  have hFzero : F (0, 0) = (0, 0) := by simp only [hF, mul_zero]
  have hFsymmzero : F.symm (0, 0) = (0, 0) := by
    apply F.injective
    change F (F.symm (0, 0)) = F (0, 0)
    rw [F.apply_symm_apply, hFzero]
  let ψ := F.symm.toHomeomorph.toOpenPartialHomeomorph.trans χ
  have hψ (w : ℝ × ℝ) : ψ w = χ (F.symm w) := rfl
  have hψsource : ψ.source = F.symm ⁻¹' χ.source := by
    simp only [ψ, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Homeomorph.toOpenPartialHomeomorph_apply, univ_inter]
    rfl
  have hψzero : ψ (0, 0) = χ (0, 0) := by rw [hψ, hFsymmzero]
  have hmodelF (z : ℝ × ℝ) (hz : z ∈ χ.source) :
      f (χ z) = c + s + ((F z).2 ^ 2 - (F z).1 ^ 2) / 2 := by
    rw [hmodel z hz, hF, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hmodelψ (w : ℝ × ℝ) (hw : w ∈ ψ.source) :
      f (ψ w) = c + s + (w.2 ^ 2 - w.1 ^ 2) / 2 := by
    rw [hψ, hmodelF (F.symm w) (by simpa only [hψsource, mem_preimage] using hw),
      F.apply_symm_apply]
  obtain ⟨r, hr, hrψ, hparts⟩ := exists_saddle_sectors_subset_connectedComponentIn ψ
    (by rw [hψsource]; change F.symm (0, 0) ∈ χ.source; rw [hFsymmzero]; exact hzero) hmodelψ
    (hψzero.symm ▸ hp) (hψzero.symm ▸ hq) hne
  let V := F ⁻¹' ball (0 : ℝ × ℝ) r
  have hV : IsOpen V := isOpen_ball.preimage F.continuous
  have hVzero : (0, 0) ∈ V := by change F (0, 0) ∈ ball 0 r; rw [hFzero]; exact mem_ball_self hr
  have hVχ : V ⊆ χ.source := by
    intro z hz
    have hm := hrψ hz
    rw [hψsource] at hm
    simpa only [mem_preimage, F.symm_apply_apply] using hm
  have hpos : χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ 0 < z.2} ⊆
      ψ '' (ball 0 r ∩ {w | |w.1| < w.2}) := by
    rintro x ⟨z, ⟨hz, hzf, hzpos⟩, rfl⟩
    have hsq : (F z).1 ^ 2 < (F z).2 ^ 2 := by rw [hmodelF z (hVχ hz)] at hzf; linarith
    have hpos : 0 < (F z).2 := by simpa only [hF] using hzpos
    refine ⟨F z, ⟨hz, ?_⟩, ?_⟩
    · change |(F z).1| < (F z).2
      rw [← sq_lt_sq₀ (abs_nonneg _) hpos.le, sq_abs]
      exact hsq
    · rw [hψ, F.symm_apply_apply]
  have hneg : χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ z.2 < 0} ⊆
      ψ '' (ball 0 r ∩ {w | |w.1| < -w.2}) := by
    rintro x ⟨z, ⟨hz, hzf, hzneg⟩, rfl⟩
    have hsq : (F z).1 ^ 2 < (F z).2 ^ 2 := by rw [hmodelF z (hVχ hz)] at hzf; linarith
    have hneg : 0 < -(F z).2 := by simpa only [hF, neg_pos] using hzneg
    refine ⟨F z, ⟨hz, ?_⟩, ?_⟩
    · change |(F z).1| < -(F z).2
      rw [← sq_lt_sq₀ (abs_nonneg _) hneg.le, sq_abs, neg_sq]
      exact hsq
    · rw [hψ, F.symm_apply_apply]
  refine ⟨V, hV, hVzero, hVχ, ?_⟩
  rcases hparts with hparts | hparts
  · exact Or.inl ⟨hpos.trans hparts.1, hneg.trans hparts.2⟩
  · exact Or.inr ⟨hpos.trans hparts.1, hneg.trans hparts.2⟩

theorem exists_saddleBandLevelCurve_subset_connectedComponentIn
    {M : Type*} [TopologicalSpace M] (χ : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hzero : (0, 0) ∈ χ.source) {f : M → ℝ} {c s : ℝ} (hs : 0 < s)
    (hmodel : ∀ z ∈ χ.source, f (χ z) = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {p q : M}
    (hp : χ (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} p))
    (hq : χ (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} q))
    (hne : connectedComponentIn {x | c + s < f x} p ≠ connectedComponentIn {x | c + s < f x} q) :
    ∃ δ k : ℝ, 0 < δ ∧ 0 < k ∧ k < 1 ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ t ∈ Ioo (0 : ℝ) δ,
        saddleBandLevelCurve s t σ '' Icc (-k) k ⊆ χ.source ∧
        saddleBandLevelCurve s t (-σ) '' Icc (-k) k ⊆ χ.source ∧
        χ '' (saddleBandLevelCurve s t σ '' Icc (-k) k) ⊆ connectedComponentIn {x | c + s < f x} p ∧
        χ '' (saddleBandLevelCurve s t (-σ) '' Icc (-k) k) ⊆
          connectedComponentIn {x | c + s < f x} q := by
  obtain ⟨V, hV, hVzero, hVχ, hparts⟩ :=
    exists_saddle_band_sectors_subset_connectedComponentIn χ hzero hs hmodel hp hq hne
  obtain ⟨δ, k, hδ, hk, hkone, hsmall⟩ := exists_saddleBandLevelCurve_subset_open s hV hVzero
  have hcoord {t σ u : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ)
      (hσ : σ ∈ ({-1, 1} : Set ℝ)) (hu : u ∈ Icc (-k) k) :
      saddleBandLevelCurve s t σ u ∈ V ∧ c + s < f (χ (saddleBandLevelCurve s t σ u)) ∧
        0 < σ * (saddleBandLevelCurve s t σ u).2 := by
    have huone : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans_lt hkone⟩
    have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσne : σ ≠ 0 := by intro h; rw [h] at hσsq; norm_num at hσsq
    have hzV := hsmall t ⟨ht.1.le, ht.2.le⟩ σ hσ ⟨u, hu, rfl⟩
    have hheight := saddleBandLevelCurve_height hs.le ht.1 hσsq huone c
    have hregular := saddleBandLevelCurve_regular hs.le ht.1 hσne huone
    have hnonneg : 0 ≤ σ * (saddleBandLevelCurve s t σ u).2 := by
      simp only [saddleBandLevelCurve, ← mul_assoc, ← pow_two, hσsq, one_mul]
      exact Real.sqrt_nonneg _
    refine ⟨hzV, ?_, ?_⟩
    · rw [hmodel _ (hVχ hzV), hheight]
      exact lt_add_of_pos_right (c + s) ht.1
    · exact lt_of_le_of_ne hnonneg (mul_ne_zero hσne (mul_ne_zero_iff.mp hregular).2).symm
  have hsub {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) (σ : ℝ) (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
      saddleBandLevelCurve s t σ '' Icc (-k) k ⊆ χ.source := by
    rintro z ⟨u, hu, rfl⟩
    exact hVχ (hcoord ht hσ hu).1
  have hpos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) :
      χ '' (saddleBandLevelCurve s t 1 '' Icc (-k) k) ⊆
        χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ 0 < z.2} := by
    apply image_mono
    rintro z ⟨u, hu, rfl⟩
    simpa only [mem_ofPred_eq, one_mul] using hcoord ht (by simp : (1 : ℝ) ∈ ({-1, 1} : Set ℝ)) hu
  have hneg {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) :
      χ '' (saddleBandLevelCurve s t (-1) '' Icc (-k) k) ⊆
        χ '' {z | z ∈ V ∧ c + s < f (χ z) ∧ z.2 < 0} := by
    apply image_mono
    rintro z ⟨u, hu, rfl⟩
    simpa only [mem_ofPred_eq, neg_one_mul, neg_pos] using
      hcoord ht (by simp : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ)) hu
  refine ⟨δ, k, hδ, hk, hkone, ?_⟩
  rcases hparts with hparts | hparts
  · refine ⟨1, by simp, ?_⟩
    intro t ht
    exact ⟨hsub ht 1 (by simp), hsub ht (-1) (by simp),
      (hpos ht).trans hparts.1, (hneg ht).trans hparts.2⟩
  · refine ⟨-1, by simp, ?_⟩
    intro t ht
    simpa only [neg_neg] using And.intro (hsub ht (-1) (by simp))
      ⟨hsub ht 1 (by simp), (hneg ht).trans hparts.2, (hpos ht).trans hparts.1⟩

theorem exists_saddleBandLevelCurve_subset_closure_connectedComponentIn
    {M : Type*} [TopologicalSpace M] (χ : OpenPartialHomeomorph (ℝ × ℝ) M)
    (hzero : (0, 0) ∈ χ.source) {f : M → ℝ} {c s b : ℝ} (hs : 0 < s) (hb : c + s < b)
    (hmodel : ∀ z ∈ χ.source, f (χ z) = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {p q : M}
    (hp : χ (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} p))
    (hq : χ (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} q))
    (hne : connectedComponentIn {x | c + s < f x} p ≠ connectedComponentIn {x | c + s < f x} q)
    (hcover : ∀ a ∈ Ioo (c + s) b, {x | a < f x} =
      connectedComponentIn {x | a < f x} p ∪ connectedComponentIn {x | a < f x} q) :
    ∃ δ k : ℝ, 0 < δ ∧ c + s + δ ≤ b ∧ 0 < k ∧ k < 1 ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ t ∈ Ioo (0 : ℝ) δ,
        saddleBandLevelCurve s t σ '' Icc (-k) k ⊆ χ.source ∧
        saddleBandLevelCurve s t (-σ) '' Icc (-k) k ⊆ χ.source ∧
        χ '' (saddleBandLevelCurve s t σ '' Icc (-k) k) ⊆
          closure (connectedComponentIn {x | c + s + t < f x} p) ∧
        χ '' (saddleBandLevelCurve s t (-σ) '' Icc (-k) k) ⊆
          closure (connectedComponentIn {x | c + s + t < f x} q) := by
  obtain ⟨δ₀, k, hδ₀, hk, hkone, σ, hσ, hcurves⟩ :=
    exists_saddleBandLevelCurve_subset_connectedComponentIn χ hzero hs hmodel hp hq hne
  let δ := min δ₀ (b - (c + s))
  have hδ : 0 < δ := lt_min hδ₀ (sub_pos.mpr hb)
  have hδbound : c + s + δ ≤ b := by dsimp [δ]; linarith [min_le_right δ₀ (b - (c + s))]
  have ht₀ {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ) : t ∈ Ioo (0 : ℝ) δ₀ :=
    ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hlimit (ε : ℝ) (hε : ε ^ 2 = 1) {p' q' : M}
      (hne' : connectedComponentIn {x | c + s < f x} p' ≠ connectedComponentIn {x | c + s < f x} q')
      (htrack : ∀ v ∈ Ioo (0 : ℝ) δ₀,
        saddleBandLevelCurve s v ε '' Icc (-k) k ⊆ χ.source ∧
        χ '' (saddleBandLevelCurve s v ε '' Icc (-k) k) ⊆ connectedComponentIn {x | c + s < f x} p')
      {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) δ)
      (hcover' : {x | c + s + t < f x} = connectedComponentIn {x | c + s + t < f x} p' ∪
        connectedComponentIn {x | c + s + t < f x} q') :
      χ '' (saddleBandLevelCurve s t ε '' Icc (-k) k) ⊆
        closure (connectedComponentIn {x | c + s + t < f x} p') := by
    rintro x ⟨z, ⟨u, hu, rfl⟩, rfl⟩
    have huone : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans_lt hkone⟩
    have hcurve : Continuous (fun v => saddleBandLevelCurve s v ε u) := by
      unfold saddleBandLevelCurve
      fun_prop
    have hc : ContinuousAt (fun v => χ (saddleBandLevelCurve s v ε u)) t :=
      (χ.continuousAt ((htrack t (ht₀ ht)).1 ⟨u, hu, rfl⟩)).comp
        (f := fun v => saddleBandLevelCurve s v ε u) (x := t) hcurve.continuousAt
    apply hc.continuousWithinAt.mem_closure (s := Ioo t δ)
      (by rw [closure_Ioo ht.2.ne]; exact ⟨le_rfl, ht.2.le⟩)
    intro v hv
    have hv₀ : v ∈ Ioo (0 : ℝ) δ₀ := ht₀ ⟨ht.1.trans hv.1, hv.2⟩
    have hvχ := (htrack v hv₀).1 ⟨u, hu, rfl⟩
    have hvcomp := (htrack v hv₀).2 ⟨saddleBandLevelCurve s v ε u, ⟨u, hu, rfl⟩, rfl⟩
    have hvf : c + s + t < f (χ (saddleBandLevelCurve s v ε u)) := by
      rw [hmodel _ hvχ, saddleBandLevelCurve_height hs.le hv₀.1 hε huone c]
      linarith [hv.1]
    rcases hcover'.subset hvf with hleft | hright
    · exact hleft
    · have hright' : χ (saddleBandLevelCurve s v ε u) ∈ connectedComponentIn {x | c + s < f x} q' :=
        connectedComponentIn_mono q'
          (fun y hy => lt_trans (lt_add_of_pos_right (c + s) ht.1) hy) hright
      exact False.elim
        (hne' ((connectedComponentIn_eq hvcomp).trans (connectedComponentIn_eq hright').symm))
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine ⟨δ, k, hδ, hδbound, hk, hkone, σ, hσ, ?_⟩
  intro t ht
  have hcovert := hcover (c + s + t) ⟨lt_add_of_pos_right (c + s) ht.1, by linarith [ht.2]⟩
  refine ⟨(hcurves t (ht₀ ht)).1, (hcurves t (ht₀ ht)).2.1, ?_, ?_⟩
  · exact hlimit σ hσsq hne (fun v hv => ⟨(hcurves v hv).1, (hcurves v hv).2.2.1⟩) ht hcovert
  · apply hlimit (-σ) (by simpa only [neg_sq] using hσsq) (Ne.symm hne)
      (fun v hv => ⟨(hcurves v hv).2.1, (hcurves v hv).2.2.2⟩) ht
    exact hcovert.trans (union_comm _ _)

theorem exists_saddleBandLevelCurve_subset_closure_connectedComponentIn_of_graph
    {E P H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
    (hdim : Module.finrank ℝ E = 2) (e : M → P × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] P)
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β U)
    (hefst : ∀ z ∈ U, ContMDiffAt I 𝓘(ℝ, P) ∞ (fun x => (e x).1) (β z))
    {c s b : ℝ} (hs : 0 < s) (hb : c + s < b)
    (hgraph : ∀ z ∈ U, e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {p q : M}
    (hp : β (0, 0) ∈ closure (connectedComponentIn {x | c + s < (e x).2} p))
    (hq : β (0, 0) ∈ closure (connectedComponentIn {x | c + s < (e x).2} q))
    (hne : connectedComponentIn {x | c + s < (e x).2} p ≠
      connectedComponentIn {x | c + s < (e x).2} q)
    (hcover : ∀ a ∈ Ioo (c + s) b, {x | a < (e x).2} =
      connectedComponentIn {x | a < (e x).2} p ∪ connectedComponentIn {x | a < (e x).2} q) :
    ∃ δ k : ℝ, 0 < δ ∧ c + s + δ ≤ b ∧ 0 < k ∧ k < 1 ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ t ∈ Ioo (0 : ℝ) δ,
        saddleBandLevelCurve s t σ '' Icc (-k) k ⊆ U ∧
        saddleBandLevelCurve s t (-σ) '' Icc (-k) k ⊆ U ∧
        β '' (saddleBandLevelCurve s t σ '' Icc (-k) k) ⊆
          closure (connectedComponentIn {x | c + s + t < (e x).2} p) ∧
        β '' (saddleBandLevelCurve s t (-σ) '' Icc (-k) k) ⊆
          closure (connectedComponentIn {x | c + s + t < (e x).2} q) := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  let G : M → ℝ × ℝ := fun x => B.symm (e x).1
  have hleft : LeftInvOn G β U := by
    intro z hz
    change B.symm (e (β z)).1 = z
    rw [hgraph z hz]
    exact B.symm_apply_apply z
  obtain ⟨χ, hsource, _, hχ, _⟩ := hleft.exists_partialDiffeomorph hU hβ
    (fun z hz => B.symm.contMDiff.contMDiffAt.comp (β z) (hefst z hz))
    (by simp [Module.finrank_prod, hdim])
  have hχcoe : (χ.toOpenPartialHomeomorph : (ℝ × ℝ) → M) = β := hχ
  have hχzero : (0, 0) ∈ χ.toOpenPartialHomeomorph.source := by
    change (0, 0) ∈ χ.source
    rwa [hsource]
  have hmodel (z : ℝ × ℝ) (hz : z ∈ χ.toOpenPartialHomeomorph.source) :
      (e (χ.toOpenPartialHomeomorph z)).2 = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := by
    have hzχ : z ∈ χ.source := hz
    rw [hsource] at hzχ
    rw [hχcoe, hgraph z hzχ]
  obtain ⟨δ, k, hδ, hδb, hk, hkone, σ, hσ, hcurves⟩ :=
    exists_saddleBandLevelCurve_subset_closure_connectedComponentIn χ.toOpenPartialHomeomorph
      hχzero hs hb hmodel (by simpa only [hχcoe] using hp)
      (by simpa only [hχcoe] using hq) hne hcover
  refine ⟨δ, k, hδ, hδb, hk, hkone, σ, hσ, ?_⟩
  intro t ht
  have h := hcurves t ht
  change _ ⊆ χ.source ∧ _ ⊆ χ.source ∧ _ ∧ _ at h
  simpa only [hsource, hχcoe] using h

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/SaddleComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Order/LocalExtrema.lean ======
section


open Set

theorem not_isLocalMax_iff_mem_closure_gt {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] {f : X → α} {x : X} :
    ¬ IsLocalMax f x ↔ x ∈ closure {y | f x < f y} := by
  simp only [mem_closure_iff_frequently, Filter.Frequently, mem_ofPred_eq, not_lt,
    IsLocalMax, IsMaxFilter]

theorem not_isLocalMin_iff_mem_closure_lt {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] {f : X → α} {x : X} :
    ¬ IsLocalMin f x ↔ x ∈ closure {y | f y < f x} :=
  not_isLocalMax_iff_mem_closure_gt (α := OrderDual α)

theorem Continuous.closure_gt_eq_ge_of_not_isLocalMax {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    {f : X → α} (hf : Continuous f) {a : α}
    (ha : ∀ x, f x = a → ¬ IsLocalMax f x) :
    closure {x | a < f x} = {x | a ≤ f x} := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx => hx.le) (isClosed_le continuous_const hf)
  · intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · have hc := not_isLocalMax_iff_mem_closure_gt.mp (ha x h.symm)
      simpa [h] using hc
    · exact subset_closure h

theorem Continuous.closure_lt_eq_le_of_not_isLocalMin {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α]
    {f : X → α} (hf : Continuous f) {a : α}
    (ha : ∀ x, f x = a → ¬ IsLocalMin f x) :
    closure {x | f x < a} = {x | f x ≤ a} :=
  hf.closure_gt_eq_ge_of_not_isLocalMax (α := OrderDual α) ha
end
-- ====== end DifferentialGeometry/Topology/Order/LocalExtrema.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/CriticalLevelComponents.lean ======
section


open Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless] [IsManifold I ∞ M]

theorem inter_closure_superlevel_components_eq_singleton
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {c : ℝ} {p q s : M}
    (hp : c < f p) (hq : c < f q)
    (hconn : IsPreconnected {x | c ≤ f x})
    (hmax : ¬ IsLocalMax f s)
    (hcover : {x | c < f x} = connectedComponentIn {x | c < f x} p ∪
      connectedComponentIn {x | c < f x} q)
    (hne : connectedComponentIn {x | c < f x} p ≠ connectedComponentIn {x | c < f x} q)
    (hcritical : ∀ x, f x = c → IsCriticalPointAt I f x → x = s) :
    closure (connectedComponentIn {x | c < f x} p) ∩
      closure (connectedComponentIn {x | c < f x} q) = {s} := by
  let C := connectedComponentIn {x | c < f x} p
  let D := connectedComponentIn {x | c < f x} q
  have hunion : closure C ∪ closure D = {x | c ≤ f x} := by
    rw [← closure_union, ← hcover]
    apply hf.continuous.closure_gt_eq_ge_of_not_isLocalMax
    intro x hx hxmax
    have hxs := hcritical x hx
      (isCriticalPointAt_of_isLocalMax (I := I) hxmax BoundarylessManifold.isInteriorPoint)
    exact hmax (hxs ▸ hxmax)
  have hinter : closure C ∩ closure D ⊆ {s} := by
    rintro x ⟨hxC, hxD⟩
    have hxlevel : c ≤ f x := hunion.subset (Or.inl hxC)
    have hxeq : f x = c := by
      apply le_antisymm _ hxlevel
      by_contra h
      have hxU : c < f x := lt_of_not_ge h
      have hxCp : x ∈ C := (closure_connectedComponentIn_inter {y | c < f y} p).subset ⟨hxC, hxU⟩
      have hxDq : x ∈ D := (closure_connectedComponentIn_inter {y | c < f y} q).subset ⟨hxD, hxU⟩
      exact hne ((connectedComponentIn_eq hxCp).trans (connectedComponentIn_eq hxDq).symm)
    have hxc : IsCriticalPointAt I f x := by
      by_contra hr
      exact hne (
        DifferentialGeometry.Manifold.RegularLevel.superlevel_connectedComponentIn_eq_of_mem_closure
          I hf hxeq hr hxC hxD)
    exact hcritical x hxeq hxc
  have hpC : p ∈ closure C := subset_closure (mem_connectedComponentIn hp)
  have hqD : q ∈ closure D := subset_closure (mem_connectedComponentIn hq)
  obtain ⟨x, _, hxC, hxD⟩ := isPreconnected_closed_iff.mp hconn
    (closure C) (closure D) isClosed_closure isClosed_closure hunion.symm.subset
    ⟨p, hp.le, hpC⟩ ⟨q, hq.le, hqD⟩
  apply Subset.antisymm hinter
  exact singleton_subset_iff.mpr (mem_singleton_iff.mp (hinter ⟨hxC, hxD⟩) ▸ ⟨hxC, hxD⟩)

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/CriticalLevelComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/SphereLevelComponents.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

open DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

theorem isConnected_superlevel_of_no_critical_values_above_minimum (m : ℕ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1 → ℝ}
    (hf : ContMDiff (𝓡 (m + 1)) 𝓘(ℝ, ℝ) ∞ f)
    {p : sphere (0 : EuclideanSpace ℝ (Fin ((m + 1) + 1))) 1}
    (hnd : IsNondegenerateCriticalPointAt (𝓡 (m + 1)) f p)
    (hmin : ∀ x, x ≠ p → f p < f x) {a : ℝ} (ha : f p < a)
    (hregular : ∀ x, f x ∈ Ioc (f p) a → ¬ IsCriticalPointAt (𝓡 (m + 1)) f x) :
    IsConnected {x | a < f x} := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
  have hm : IsMinOn f univ p := by
    intro x _
    by_cases hx : x = p
    · exact le_of_eq (congrArg f hx).symm
    · exact (hmin x hx).le
  have hchart₀ := exists_quadratic_chart_of_isLocalMin hf hnd
    (hm.isLocalMin Filter.univ_mem)
  rw [hdim] at hchart₀
  obtain ⟨R, hR, χ₀, hsource₀, hχ₀0, hnormal₀⟩ := hchart₀
  have hzero₀ : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ χ₀.source := hsource₀ ▸ mem_ball_self hR
  obtain ⟨R₀, hR₀, hsrc₀, hsub₀⟩ :=
    χ₀.toOpenPartialHomeomorph.exists_closedBall_image_sublevel_of_unique_minimum
      hzero₀ hf.continuous (by norm_num : (0 : ℝ) < 1)
      (fun y hy => by
        change f (χ₀ y) = f (χ₀ 0) + 1 / 2 * ‖y‖ ^ 2
        rw [hχ₀0, hnormal₀ y hy]
        ring)
      (by simpa only [show χ₀.toOpenPartialHomeomorph 0 = p from hχ₀0] using hmin)
  simp only [show χ₀.toOpenPartialHomeomorph 0 = p from hχ₀0] at hsub₀
  obtain ⟨r₀, hr₀, hr₀small⟩ := exists_between
    (lt_min hR₀ (Real.sqrt_pos.mpr (sub_pos.mpr ha)))
  have hr₀R : r₀ ≤ R₀ := (hr₀small.trans_le (min_le_left _ _)).le
  have hr₀sq : r₀ ^ 2 < a - f p := by
    have h := sq_lt_sq₀ hr₀.le (Real.sqrt_nonneg (a - f p)) |>.mpr
      (hr₀small.trans_le (min_le_right _ _))
    rwa [Real.sq_sqrt (sub_pos.mpr ha).le] at h
  let b := f p + 1 / 2 * r₀ ^ 2
  have hmb : f p < b := by dsimp [b]; nlinarith [sq_pos_of_pos hr₀]
  have hba : b < a := by dsimp [b]; nlinarith [sq_nonneg r₀]
  have hr₀src : closedBall 0 r₀ ⊆ χ₀.source :=
    (closedBall_subset_closedBall hr₀R).trans hsrc₀
  let u := fun x : ClosedCell (m + 1) => χ₀ (r₀ • x.val)
  have hu : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u :=
    isSmoothEmbedding_scaled_closedCell_sphere_chart m χ₀ hr₀ hr₀src
  have hurange : range u = χ₀ '' closedBall 0 r₀ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨r₀ • z.val, ?_, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀]
      exact (mul_le_mul_of_nonneg_left z.property hr₀.le).trans_eq (mul_one _)
    · rintro ⟨z, hz, rfl⟩
      have hn : ‖r₀⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr₀)]
        simpa only [inv_mul_cancel₀ hr₀.ne'] using
          mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (inv_nonneg.mpr hr₀.le)
      refine ⟨⟨r₀⁻¹ • z, hn⟩, ?_⟩
      change χ₀ (r₀ • (r₀⁻¹ • z)) = χ₀ z
      rw [smul_smul, mul_inv_cancel₀ hr₀.ne', one_smul]
  have hlow : IsConnected {x | b < f x} := by
    have hc := isConnected_compl_range_closedCell_sphere m hu
    have hlevel : χ₀ '' closedBall 0 r₀ = {x | f x ≤ b} := (hsub₀ r₀ hr₀.le hr₀R).1
    rw [hurange, hlevel] at hc
    convert hc using 1
    ext x
    change b < f x ↔ ¬ f x ≤ b
    exact lt_iff_not_ge
  obtain ⟨D, hD⟩ := no_critical_values f hf hba.le
    (isClosed_Icc.preimage hf.continuous).isCompact (fun x hx => hregular x ⟨hmb.trans_le hx.1, hx.2⟩)
  have hDcompl : D.toEquiv '' {x | b < f x} = {x | a < f x} := by
    have h := D.toEquiv.image_compl (sublevel f b)
    rw [hD] at h
    have hcompl (t : ℝ) : (sublevel f t)ᶜ = {x | t < f x} := by
      ext x
      change ¬ f x ≤ t ↔ t < f x
      exact not_le
    simpa only [hcompl] using h
  rw [← hDcompl]
  exact hlow.image D D.contMDiff.continuous.continuousOn

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/SphereLevelComponents.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/OneSaddleOrder.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
namespace DifferentialGeometry.Topology.Morse
local notation "S₂" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem exists_ordered_criticalPoints_of_one_saddle
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | f x < a}) :
    ∃ m s p q : S₂,
      f m < f s ∧ f s < f p ∧ f p < f q ∧
      IsMinOn f univ m ∧ IsMaxOn f univ q ∧ IsLocalMax f p ∧
      {x | IsCriticalPointAt (𝓡 2) f x} = {m, s, p, q} ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) s).symm y))
        (extChartAt (𝓡 2) s s)) = 1 ∧
      ∀ a ∈ Ioo (f s) (f p), ∀ x, f x ∈ Ico a (f p) →
        ¬ IsCriticalPointAt (𝓡 2) f x := by
  obtain ⟨m, s, p, q, hms, hmp, hpq, hsq, hm, hq, hpmax, hC, _, hsindex, hpindex, _⟩ :=
    exists_min_saddle_two_max_of_one_saddle hf hnd hinj hone hconn
  have hmc : IsCriticalPointAt (𝓡 2) f m := hC.symm.subset (by simp)
  have hsc : IsCriticalPointAt (𝓡 2) f s := hC.symm.subset (by simp)
  have hpc : IsCriticalPointAt (𝓡 2) f p := hC.symm.subset (by simp)
  have hmin (x : S₂) (hxm : x ≠ m) : f m < f x := by
    apply lt_of_le_of_ne (hm (mem_univ x))
    intro h
    exact hxm (eq_of_isMin_of_injOn_criticalPoints hinj
      (fun y => (show f x = f m from h.symm).le.trans (hm (mem_univ y))) (fun y => hm (mem_univ y)))
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hsp : f s < f p := by
    by_contra hnot
    have hps : f p < f s := lt_of_le_of_ne (le_of_not_gt hnot) (by
      intro h
      have hspoint := hinj hpc hsc h
      rw [hspoint] at hpindex
      omega)
    have hchart₁ := exists_quadratic_chart_of_isLocalMax hf (hnd p hpc) hpmax
    rw [hdim] at hchart₁
    obtain ⟨R₁, hR₁, χ₁, hsource₁, hχ₁0, hnormal₁⟩ := hchart₁
    obtain ⟨r₁, hr₁, hr₁small⟩ := exists_between
      (lt_min hR₁ (Real.sqrt_pos.mpr (sub_pos.mpr hmp)))
    have hr₁sq : r₁ ^ 2 < f p - f m := by
      have h := sq_lt_sq₀ hr₁.le (Real.sqrt_nonneg (f p - f m)) |>.mpr
        (hr₁small.trans_le (min_le_right _ _))
      rwa [Real.sq_sqrt (sub_pos.mpr hmp).le] at h
    let a := f p + (-1) / 2 * r₁ ^ 2
    have hma : f m < a := by dsimp [a]; nlinarith [sq_nonneg r₁]
    have hap : a < f p := by dsimp [a]; nlinarith [sq_pos_of_pos hr₁]
    have hhigh : IsPreconnected {x | a < f x} := by
      apply (isConnected_superlevel_of_no_critical_values_above_minimum
        1 hf (hnd m hmc) hmin hma ?_).isPreconnected
      intro x hx hc
      have hmem : x ∈ {y | IsCriticalPointAt (𝓡 2) f y} := hc
      rw [hC] at hmem
      change f m < f x ∧ f x ≤ a at hx
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
    have hqcomp : q ∈ connectedComponentIn {x | a ≤ f x} p :=
      hhigh.subset_connectedComponentIn (show p ∈ {x | a < f x} from hap)
        (by intro x hx; exact (show a < f x from hx).le) (hap.trans hpq)
    have hr₁src : closedBall 0 r₁ ⊆ χ₁.source := by
      rw [hsource₁]
      exact closedBall_subset_ball (hr₁small.trans_le (min_le_left _ _))
    have hcomp := χ₁.toOpenPartialHomeomorph.closedBall_image_eq_connectedComponentIn_superlevel
      hr₁.le (isCompact_closedBall 0 r₁) hr₁src (by norm_num : (-1 : ℝ) < 0)
      (f := f) (fun y hy => by
        change f (χ₁ y) = f (χ₁ 0) + (-1) / 2 * ‖y‖ ^ 2
        rw [hχ₁0, hnormal₁ y hy]
        ring)
    simp only [show χ₁.toOpenPartialHomeomorph 0 = p from hχ₁0] at hcomp
    change χ₁ '' closedBall 0 r₁ = connectedComponentIn {x | a ≤ f x} p at hcomp
    rw [← hcomp] at hqcomp
    obtain ⟨y, hy, hyq⟩ := hqcomp
    have hnormal := hnormal₁ y (hr₁src hy)
    rw [hyq] at hnormal
    nlinarith [sq_nonneg ‖y‖]
  refine ⟨m, s, p, q, hms, hsp, hpq, hm, hq, hpmax, hC, hsindex, ?_⟩
  intro a ha x hx hc
  have hmem : x ∈ {y | IsCriticalPointAt (𝓡 2) f y} := hc
  rw [hC] at hmem
  change a ≤ f x ∧ f x < f p at hx
  have hsa : f s < a := ha.1
  rcases hmem with rfl | rfl | rfl | rfl <;> linarith

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/OneSaddleOrder.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/OneSaddleSuperlevels.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

local notation "S₂" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem exists_superlevel_components_of_one_saddle
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | f x < a}) :
    ∃ m s p q : S₂,
      f m < f s ∧ f s < f p ∧ f p < f q ∧
      IsMinOn f univ m ∧ IsMaxOn f univ q ∧ IsLocalMax f p ∧
      {x | IsCriticalPointAt (𝓡 2) f x} = {m, s, p, q} ∧
      sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) s).symm y))
        (extChartAt (𝓡 2) s s)) = 1 ∧
      (∀ a ∈ Ioo (f s) (f p), ∀ x, f x ∈ Ico a (f p) →
        ¬ IsCriticalPointAt (𝓡 2) f x) ∧
      (∀ a ∈ Ico (f s) (f p),
        {x | a < f x} = connectedComponentIn {x | a < f x} p ∪
          connectedComponentIn {x | a < f x} q ∧
        Disjoint (connectedComponentIn {x | a < f x} p)
          (connectedComponentIn {x | a < f x} q) ∧
        IsMaxOn f (connectedComponentIn {x | a < f x} p) p) ∧
      closure (connectedComponentIn {x | f s < f x} p) ∩
        closure (connectedComponentIn {x | f s < f x} q) = {s} := by
  obtain ⟨m, s, p, q, hms, hsp, hpq, hm, hq, hpmax, hC, hsindex, hregular⟩ :=
    exists_ordered_criticalPoints_of_one_saddle hf hnd hinj hone hconn
  have hmc : IsCriticalPointAt (𝓡 2) f m := hC.symm.subset (by simp)
  have hsc : IsCriticalPointAt (𝓡 2) f s := hC.symm.subset (by simp)
  have hpc : IsCriticalPointAt (𝓡 2) f p := hC.symm.subset (by simp)
  have hcomponents (a : ℝ) (ha : a ∈ Ico (f s) (f p)) :
      {x | a < f x} = connectedComponentIn {x | a < f x} p ∪
        connectedComponentIn {x | a < f x} q ∧
      Disjoint (connectedComponentIn {x | a < f x} p)
        (connectedComponentIn {x | a < f x} q) ∧
      IsMaxOn f (connectedComponentIn {x | a < f x} p) p := by
    have hmax : IsMaxOn f (connectedComponentIn {x | a < f x} p) p := by
      apply isMaxOn_connectedComponentIn_gt_of_no_critical_values hf (hnd p hpc) hpmax
        (isClosed_Icc.preimage hf.continuous).isCompact
      intro x hx hc
      have hmem : x ∈ {y | IsCriticalPointAt (𝓡 2) f y} := hc
      rw [hC] at hmem
      change a < f x ∧ f x < f p at hx
      have hsa : f s ≤ a := ha.1
      rcases hmem with rfl | rfl | rfl | rfl <;> linarith
    refine ⟨?_, ?_, hmax⟩
    · apply Subset.antisymm _ (union_subset (connectedComponentIn_subset _ _)
        (connectedComponentIn_subset _ _))
      intro x hx
      obtain ⟨r, hr, _, hrc, _⟩ := exists_index_finrank_mem_connectedComponentIn_gt hf
        (isClosed_le continuous_const hf.continuous).isCompact (fun r _ hc => hnd r hc) hx
      have har : a < f r := connectedComponentIn_subset {y | a < f y} x hr
      have hrpq : r = p ∨ r = q := by
        have hmem : r ∈ {y | IsCriticalPointAt (𝓡 2) f y} := hrc
        rw [hC] at hmem
        have hsa : f s ≤ a := ha.1
        rcases hmem with rfl | rfl | rfl | rfl
        · exact False.elim (by linarith)
        · exact False.elim (by linarith)
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hrpq with rfl | rfl
      · left
        rw [← connectedComponentIn_eq hr]
        exact mem_connectedComponentIn hx
      · right
        rw [← connectedComponentIn_eq hr]
        exact mem_connectedComponentIn hx
    · apply disjoint_left.mpr
      intro x hxp hxq
      have heq := (connectedComponentIn_eq hxp).trans (connectedComponentIn_eq hxq).symm
      have hqin : q ∈ connectedComponentIn {x | a < f x} p := by
        rw [heq]
        exact mem_connectedComponentIn (ha.2.trans hpq)
      exact hpq.not_ge (hmax hqin)
  refine ⟨m, s, p, q, hms, hsp, hpq, hm, hq, hpmax, hC, hsindex, hregular, hcomponents, ?_⟩
  have hmin (x : S₂) (hxm : x ≠ m) : f m < f x := by
    apply lt_of_le_of_ne (hm (mem_univ x))
    intro h
    exact hxm (eq_of_isMin_of_injOn_criticalPoints hinj
      (fun y => (show f x = f m from h.symm).le.trans (hm (mem_univ y)))
      (fun y => hm (mem_univ y)))
  have hclosed : IsPreconnected {x | f s ≤ f x} := by
    apply hf.continuous.isPreconnected_ge_of_isPreconnected_gt hms
      (isClosed_le continuous_const hf.continuous).isCompact
    intro t ht
    apply (isConnected_superlevel_of_no_critical_values_above_minimum
      1 hf (hnd m hmc) hmin ht.1 ?_).isPreconnected
    intro x hx hc
    have hmem : x ∈ {y | IsCriticalPointAt (𝓡 2) f y} := hc
    rw [hC] at hmem
    change f m < f x ∧ f x ≤ t at hx
    have hts : t < f s := ht.2
    rcases hmem with rfl | rfl | rfl | rfl <;> linarith
  have hsmax : ¬ IsLocalMax f s := by
    intro hsmax
    have hi := maximum_morse_index_eq_finrank hf (hnd s hsc) hsmax
    rw [hsindex] at hi
    norm_num at hi
  obtain ⟨hcover, hdisj, _⟩ := hcomponents (f s) ⟨le_rfl, hsp⟩
  apply inter_closure_superlevel_components_eq_singleton (𝓡 2) hf hsp (hsp.trans hpq)
    hclosed hsmax hcover
  · intro heq
    exact disjoint_left.mp hdisj (mem_connectedComponentIn hsp)
      (heq ▸ mem_connectedComponentIn hsp)
  · intro x hx hc
    exact hinj hc hsc hx

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/OneSaddleSuperlevels.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/OneSaddleIncidence.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

local notation "S₂" => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

theorem exists_saddleBandLevelCurve_subset_superlevel_components_of_one_saddle
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : S₂ → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    (hone : {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | f x < a})
    {g : S₂ → P} (B : (ℝ × ℝ) ≃ₘ[ℝ] P)
    {β : (ℝ × ℝ) → S₂} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    (hg : ∀ z ∈ U, ContMDiffAt (𝓡 2) 𝓘(ℝ, P) ∞ g (β z))
    {c s : ℝ} (hs : 0 < s)
    (hfst : ∀ z ∈ U, g (β z) = B z)
    (hheight : ∀ z ∈ U, f (β z) = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    (hβcrit : IsCriticalPointAt (𝓡 2) f (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) (β (0, 0))).symm y))
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ m p q : S₂,
      f m < f (β (0, 0)) ∧ f (β (0, 0)) < f p ∧ f p < f q ∧
      IsMinOn f univ m ∧ IsMaxOn f univ q ∧ IsLocalMax f p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) f p ∧
      {x | IsCriticalPointAt (𝓡 2) f x} = {m, β (0, 0), p, q} ∧
      (∀ a ∈ Ioo (f (β (0, 0))) (f p), ∀ x, f x ∈ Ico a (f p) →
        ¬ IsCriticalPointAt (𝓡 2) f x) ∧
      ∃ δ k : ℝ, 0 < δ ∧ c + s + δ ≤ f p ∧ 0 < k ∧ k < 1 ∧
        ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ t ∈ Ioo (0 : ℝ) δ,
          saddleBandLevelCurve s t σ '' Icc (-k) k ⊆ U ∧
          saddleBandLevelCurve s t (-σ) '' Icc (-k) k ⊆ U ∧
          β '' (saddleBandLevelCurve s t σ '' Icc (-k) k) ⊆
            connectedComponentIn {x | c + s + t ≤ f x} p ∩ {x | f x = c + s + t} ∧
          β '' (saddleBandLevelCurve s t (-σ) '' Icc (-k) k) ⊆
            connectedComponentIn {x | c + s + t ≤ f x} q ∩ {x | f x = c + s + t} ∧
          Disjoint (connectedComponentIn {x | c + s + t ≤ f x} p)
            (connectedComponentIn {x | c + s + t ≤ f x} q) := by
  obtain ⟨m, xₛ, p, q, hms, hsp, hpq, hm, hqmax, hpmax, hC, hsindex, hregular,
    hcomponents, hinter⟩ := exists_superlevel_components_of_one_saddle hf hnd hinj hone hconn
  have hsc : IsCriticalPointAt (𝓡 2) f xₛ := hC.symm.subset (by simp)
  have hpc : IsCriticalPointAt (𝓡 2) f p := hC.symm.subset (by simp)
  have hsβ : xₛ = β (0, 0) := by
    obtain ⟨r, hr⟩ := ncard_eq_one.mp hone
    have hsset : xₛ ∈ {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
        (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1} :=
      ⟨hsc, hsindex⟩
    have hβset : β (0, 0) ∈ {p | IsCriticalPointAt (𝓡 2) f p ∧ sigNeg (chartHessianAt
        (fun y => f ((extChartAt (𝓡 2) p).symm y)) (extChartAt (𝓡 2) p p)) = 1} :=
      ⟨hβcrit, hβindex⟩
    rw [hr] at hsset hβset
    exact (mem_singleton_iff.mp hsset).trans (mem_singleton_iff.mp hβset).symm
  subst xₛ
  have hβheight : f (β (0, 0)) = c + s := by
    simpa using hheight (0, 0) hzero
  have hclosures : β (0, 0) ∈ closure (connectedComponentIn {x | c + s < f x} p) ∩
      closure (connectedComponentIn {x | c + s < f x} q) := by
    rw [← hβheight, hinter]
    exact mem_singleton _
  have hne : connectedComponentIn {x | c + s < f x} p ≠
      connectedComponentIn {x | c + s < f x} q := by
    rw [← hβheight]
    intro heq
    have hdisj := (hcomponents (f (β (0, 0))) ⟨le_rfl, hsp⟩).2.1
    exact disjoint_left.mp hdisj (mem_connectedComponentIn hsp)
      (heq ▸ mem_connectedComponentIn hsp)
  obtain ⟨δ, k, hδ, hδbound, hk, hkone, σ, hσ, hcurves⟩ :=
    exists_saddleBandLevelCurve_subset_closure_connectedComponentIn_of_graph
      (I := 𝓡 2) (by simp) (fun x => (g x, f x)) B hU hzero hβ hg hs
      (by rw [← hβheight]; exact hsp)
      (fun z hz => Prod.ext (hfst z hz) (hheight z hz))
      hclosures.1 hclosures.2 hne
      (fun a ha => (hcomponents a ⟨by rw [hβheight]; exact ha.1.le, ha.2⟩).1)
  refine ⟨m, p, q, hms, hsp, hpq, hm, hqmax, hpmax, hnd p hpc, hC, hregular,
    δ, k, hδ, hδbound, hk, hkone, σ, hσ, ?_⟩
  intro t ht
  have hcurvest := hcurves t ht
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hlevel (ε : ℝ) (hε : ε ^ 2 = 1)
      (hUε : saddleBandLevelCurve s t ε '' Icc (-k) k ⊆ U) :
      β '' (saddleBandLevelCurve s t ε '' Icc (-k) k) ⊆ {x | f x = c + s + t} := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [mem_ofPred_eq, hheight _ (hUε ⟨u, hu, rfl⟩)]
    exact saddleBandLevelCurve_height hs.le ht.1 hε
      ⟨by linarith [hu.1], hu.2.trans_lt hkone⟩ c
  have hclosed : IsClosed {x | c + s + t ≤ f x} := isClosed_le continuous_const hf.continuous
  refine ⟨hcurvest.1, hcurvest.2.1, ?_, ?_, ?_⟩
  · exact subset_inter
      (hcurvest.2.2.1.trans (closure_connectedComponentIn_subset hclosed
        (fun x hx => (show c + s + t < f x from hx).le) p))
      (hlevel σ hσsq hcurvest.1)
  · exact subset_inter
      (hcurvest.2.2.2.trans (closure_connectedComponentIn_subset hclosed
        (fun x hx => (show c + s + t < f x from hx).le) q))
      (hlevel (-σ) (by simpa only [neg_sq] using hσsq) hcurvest.2.1)
  · have ha : c + s + t ∈ Ioo (f (β (0, 0))) (f p) := by
      rw [hβheight]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hmax := isMaxOn_connectedComponentIn_superlevel_of_no_critical_values hf (hnd p hpc)
      hpmax ha.2 (isClosed_Icc.preimage hf.continuous).isCompact
      (hregular (c + s + t) ha)
    apply disjoint_left.mpr
    intro x hxp hxq
    have heq := (connectedComponentIn_eq hxp).trans (connectedComponentIn_eq hxq).symm
    have hqin : q ∈ connectedComponentIn {x | c + s + t ≤ f x} p := by
      rw [heq]
      exact mem_connectedComponentIn (ha.2.trans hpq).le
    exact hpq.not_ge (hmax hqin)

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/OneSaddleIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OneSaddleIncidence.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem image_subset_and_disjoint_of_component_level
    {M X Z : Type*} [TopologicalSpace M] (e : M → X × ℝ) (he : Function.Injective e)
    (β : Z → M) (B : Z → X) {a : ℝ} {p q : M} {Kp Kq : Set Z} {D C : Set X}
    (hB : ∀ z ∈ Kp ∪ Kq, (e (β z)).1 = B z)
    (hKp : β '' Kp ⊆ connectedComponentIn {x | a ≤ (e x).2} p ∩ {x | (e x).2 = a})
    (hKq : β '' Kq ⊆ connectedComponentIn {x | a ≤ (e x).2} q ∩ {x | (e x).2 = a})
    (hdisj : Disjoint (connectedComponentIn {x | a ≤ (e x).2} p)
      (connectedComponentIn {x | a ≤ (e x).2} q))
    (hcircle : (fun x => (e x).1) ''
      (connectedComponentIn {x | a ≤ (e x).2} p ∩ {x | (e x).2 = a}) = C)
    (hdisk : D ∩ ((fun x => (e x).1) '' {x | (e x).2 = a}) = C) :
    B '' Kp ⊆ C ∧ Disjoint (B '' Kq) D := by
  constructor
  · rintro y ⟨z, hz, rfl⟩
    exact hcircle.subset ⟨β z, hKp (mem_image_of_mem β hz), hB z (Or.inl hz)⟩
  · apply disjoint_left.mpr
    rintro y ⟨z, hz, rfl⟩ hzD
    have hzq := hKq (mem_image_of_mem β hz)
    have hzC := hdisk.subset ⟨hzD, ⟨β z, hzq.2, hB z (Or.inr hz)⟩⟩
    obtain ⟨x, ⟨hxp, hxa⟩, hxB⟩ := hcircle.symm.subset hzC
    have heq : x = β z := he (Prod.ext (hxB.trans (hB z (Or.inr hz)).symm)
      (hxa.trans hzq.2.symm))
    exact disjoint_left.mp hdisj (heq ▸ hxp) hzq.1

theorem exists_saddleBandLevelCurve_incidence_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo,
      IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ δ k : ℝ, 0 < δ ∧ c + s + δ ≤ e p 2 ∧ 0 < k ∧ k < 1 ∧
        ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ τ ∈ Ioo (0 : ℝ) δ,
          let a := c + s + τ
          let Kp := saddleBandLevelCurve s τ σ '' Icc (-k) k
          let Kq := saddleBandLevelCurve s τ (-σ) '' Icc (-k) k
          IsCompact Kp ∧ IsCompact Kq ∧ IsCompact (Kp ∪ Kq) ∧ Kp ∪ Kq ⊆ U ∧
          (∀ z ∈ Kp ∪ Kq, (1 - z.1 ^ 2) * z.2 ≠ 0) ∧
          (∀ z ∈ Kp ∪ Kq, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = a) ∧
          a < e p 2 ∧
          (∀ x, e x 2 ∈ Ico a (e p 2) → ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) ∧
          ∀ r : ℝ, 0 < r → a < e p 2 - r ^ 2 / 2 →
          ∀ A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
            (∀ z, (A z).2 = z.2) →
            (EuclideanSpace.equivProdLast 2 ∘ e) ''
                connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
              (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r →
          ∀ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
            ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) →
            Φ a = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ →
            (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
              Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = a}) =
                (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) →
            let T := fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
              (A (y, e p 2 - r ^ 2 / 2)).1)
            T '' closedBall 0 r ∩
                ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = a}) =
              T '' sphere 0 r →
            B '' Kp ⊆ T '' sphere 0 r ∧ Disjoint (B '' Kq) (T '' closedBall 0 r) := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun x => (L (e x)).1) :=
    contDiff_fst.contMDiff.comp (L.contDiff.contMDiff.comp he.contMDiff)
  have hheight (z : ℝ × ℝ) (hz : z ∈ U) :
      e (β z) 2 = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 :=
    congrArg Prod.snd (hgraph z hz)
  have hβheight : e (β (0, 0)) 2 = c + s := by simpa using hheight (0, 0) hzero
  obtain ⟨m, p, q, _, hsp, hpq, _, _, hpmax, hpnd, _, hregular,
    δ, k, hδ, hδbound, hk, hkone, σ, hσ, hcurves⟩ :=
    exists_saddleBandLevelCurve_subset_superlevel_components_of_one_saddle hf hnd hinj hone hconn
      B hU hzero hβ (fun z _ => hg.contMDiffAt) hs
      (fun z hz => congrArg Prod.fst (hgraph z hz)) hheight hβcrit hβindex
  refine ⟨p, hpmax, hpnd, (fun hpglob => hpq.not_ge (hpglob (mem_univ q))),
    δ, k, hδ, hδbound, hk, hkone, σ, hσ, ?_⟩
  intro τ hτ
  dsimp only
  let a := c + s + τ
  let Kp := saddleBandLevelCurve s τ σ '' Icc (-k) k
  let Kq := saddleBandLevelCurve s τ (-σ) '' Icc (-k) k
  have hI : Icc (-k) k ⊆ Ioo (-1 : ℝ) 1 := by
    intro u hu
    exact ⟨by linarith [hu.1], hu.2.trans_lt hkone⟩
  have hcompact (ε : ℝ) : IsCompact (saddleBandLevelCurve s τ ε '' Icc (-k) k) :=
    isCompact_Icc.image_of_continuousOn ((contDiffOn_saddleBandLevelCurve hs.le hτ.1 ε).continuousOn.mono hI)
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσne : σ ≠ 0 := by intro h; rw [h] at hσsq; norm_num at hσsq
  have hregcurve (ε : ℝ) (hε : ε ≠ 0) : ∀ z ∈ saddleBandLevelCurve s τ ε '' Icc (-k) k,
      (1 - z.1 ^ 2) * z.2 ≠ 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact saddleBandLevelCurve_regular hs.le hτ.1 hε (hI hu)
  have hlevelcurve (ε : ℝ) (hε : ε ^ 2 = 1) : ∀ z ∈ saddleBandLevelCurve s τ ε '' Icc (-k) k,
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = a := by
    rintro _ ⟨u, hu, rfl⟩
    exact saddleBandLevelCurve_height hs.le hτ.1 hε (hI hu) c
  have ha : a ∈ Ioo (e (β (0, 0)) 2) (e p 2) := by
    rw [hβheight]
    exact ⟨by dsimp [a]; linarith [hτ.1], by dsimp [a]; linarith [hτ.2]⟩
  have hcurvest := hcurves τ hτ
  have hKU : Kp ∪ Kq ⊆ U := union_subset hcurvest.1 hcurvest.2.1
  refine ⟨hcompact σ, hcompact (-σ), (hcompact σ).union (hcompact (-σ)), hKU,
    ?_, ?_, ha.2, hregular a ha, ?_⟩
  · intro z hz
    rcases hz with hz | hz
    · exact hregcurve σ hσne z hz
    · exact hregcurve (-σ) (neg_ne_zero.mpr hσne) z hz
  · intro z hz
    rcases hz with hz | hz
    · exact hlevelcurve σ hσsq z hz
    · exact hlevelcurve (-σ) (by simpa only [neg_sq] using hσsq) z hz
  intro r hr hab A hA hcap Φ hΦ hΦa hlevels hdisk
  have hbp : e p 2 - r ^ 2 / 2 < e p 2 := by nlinarith [sq_pos_of_pos hr]
  have hboundary := image_superlevel_component_level_eq_sphere_of_quadratic_cap
    (e := L ∘ e) (I := 𝓡 2) (c := e p 2) (α := -1)
    (L.toHomeomorph.isEmbedding.comp he.isEmbedding) hf hab.le
    (by ring) (by norm_num) hr.le
    (isClosed_Icc.preimage hf.continuous).isCompact
    (fun x hx => hregular a ha x ⟨hx.1, hx.2.trans_lt hbp⟩) hbp.le A hA hcap
    (fun t => (Φ t).toEquiv)
    (fun x _ => (hΦ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)
    (by intro y _; change Φ a y = y; rw [hΦa]; rfl) hlevels
  exact image_subset_and_disjoint_of_component_level (L ∘ e)
    (L.injective.comp he.isEmbedding.injective) β B
    (fun z hz => congrArg Prod.fst (hgraph z (hKU hz)))
    hcurvest.2.2.1 hcurvest.2.2.2.1 hcurvest.2.2.2.2
    (hboundary a ⟨le_rfl, hab.le⟩) hdisk

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OneSaddleIncidence.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OneSaddleCapNormalForm.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Topology.PlanarJordan
open Schoenflies

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_open_saddle_side_of_transport_and_graph_box
    {M : Type*} (e : M → Schoenflies.Plane × ℝ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (A : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ)) (hA : ∀ z, (A z).2 = z.2)
    (Φ : ℝ → Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s τ σ c k R b r : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1)
    (hk : 0 ≤ k) (hkone : k < 1) (hr : 0 < r)
    (hbound : saddleBandLevelCurve s τ σ '' Icc (-k) k ⊆ ball (0 : ℝ × ℝ) R)
    (hbox : ∀ z ∈ closedBall (0 : ℝ × ℝ) R,
      (B z, c + s + τ) ∈ range e ↔
        c + s + τ = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    (hselected : B '' (saddleBandLevelCurve s τ σ '' Icc (-k) k) ⊆
      (fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' sphere 0 r)
    (hopp : Disjoint (B '' (saddleBandLevelCurve s τ (-σ) '' Icc (-k) k))
      ((fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' closedBall 0 r))
    (hcontact : ((fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' closedBall 0 r) ∩
        ((fun x => (e x).1) '' {x | (e x).2 = c + s + τ}) =
      (fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' sphere 0 r) :
    (∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
      (B z ∈ interior
          ((fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' closedBall 0 r) ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
      (B z ∈ ((fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' closedBall 0 r) ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2)) ∧
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V ∧
      V ⊆ Ioo (-k) k ×ˢ Ioo (-R) R ∧
      (∀ z ∈ V, B z ∈ interior
          ((fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' closedBall 0 r) ↔
        c + s + τ < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
      (∀ z ∈ V, B z ∈
          ((fun y => Φ (c + s + τ) ((Φ b).symm (A (y, b)).1)) '' closedBall 0 r) ↔
        c + s + τ ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) := by
  let G := (A.toHomeomorph.restrictFiber hA b).trans
    ((Φ b).symm.toHomeomorph.trans (Φ (c + s + τ)).toHomeomorph)
  let C := G '' sphere 0 r
  have hC : IsSeparating C := jordan_curve_theorem (isJordanCurve_image_sphere G 0 hr)
  have hdisk : G '' closedBall 0 r = closure (inside C) :=
    image_closedBall_eq_closure_inside_image_sphere G 0 hr
  have hinterior : interior (G '' closedBall 0 r) = inside C := by
    rw [← G.image_interior, interior_closedBall _ hr.ne']
    exact image_ball_eq_inside_image_sphere G 0 hr
  have hknorm : ‖saddleBandLevelCurve s τ σ k‖ < R := by
    exact mem_ball_zero_iff.mp (hbound ⟨k, ⟨by linarith, le_rfl⟩, rfl⟩)
  have hkR : k < R := by
    have h := (norm_fst_le (saddleBandLevelCurve s τ σ k)).trans_lt hknorm
    simpa only [saddleBandLevelCurve, Real.norm_eq_abs, abs_of_nonneg hk] using h
  have hrectangle : Icc (-k) k ×ˢ Icc (-R) R ⊆ closedBall (0 : ℝ × ℝ) R := by
    intro z hz
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact ⟨(show ‖z.1‖ ≤ k by simpa only [Real.norm_eq_abs] using abs_le.mpr hz.1).trans hkR.le,
      by simpa only [Real.norm_eq_abs] using abs_le.mpr hz.2⟩
  have hR (u : ℝ) (hu : u ∈ Ioo (-k) k) : |(saddleBandLevelCurve s τ σ u).2| < R := by
    exact (norm_snd_le _).trans_lt
      (mem_ball_zero_iff.mp (hbound ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩))
  have hcurve (u : ℝ) (hu : u ∈ Ioo (-k) k) : B (saddleBandLevelCurve s τ σ u) ∈ C :=
    hselected ⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, rfl⟩
  have hout (u : ℝ) (hu : u ∈ Ioo (-k) k) :
      B (saddleBandLevelCurve s τ (-σ) u) ∉ closure (inside C) := by
    rw [← hdisk]
    exact disjoint_left.mp hopp ⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, rfl⟩
  have hlevel (z : ℝ × ℝ) (hz : z ∈ Icc (-k) k ×ˢ Icc (-R) R) (hzC : B z ∈ C) :
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = c + s + τ := by
    have hzlevel := (hcontact.symm.subset hzC).2
    obtain ⟨x, hx, hBx⟩ := hzlevel
    have he : (B z, c + s + τ) ∈ range e := ⟨x, Prod.ext hBx hx⟩
    exact ((hbox z (hrectangle hz)).mp he).symm
  refine ⟨?_, ?_⟩
  · intro z hz
    change (B z ∈ interior (G '' closedBall 0 r) ↔ _) ∧
      (B z ∈ G '' closedBall 0 r ↔ _)
    rw [hinterior, hdisk]
    exact mem_inside_and_closure_inside_iff_of_saddleBandLevelCurve
      hC B hs hτ hσ hkone hR hcurve hout hlevel hz
  obtain ⟨V, hV, hKV, hVU, hVin, hVcl⟩ :=
    exists_open_side_neighborhood_of_saddleBandLevelCurve hC B hs hτ hσ hkone
      hR hcurve hout hlevel
  refine ⟨V, hV, hKV, hVU, ?_, ?_⟩
  · intro z hz
    change B z ∈ interior (G '' closedBall 0 r) ↔ _
    rw [hinterior]
    exact hVin z hz
  · intro z hz
    change B z ∈ G '' closedBall 0 r ↔ _
    rw [hdisk]
    exact hVcl z hz


theorem exists_height_level_isotopy_saddle_cap_normal_form_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ δ k R : ℝ, 0 < δ ∧ c + s + δ ≤ e p 2 ∧ 0 < k ∧ k < 1 ∧
        0 < R ∧ k < R ∧ closedBall (0 : ℝ × ℝ) R ⊆ U ∧
        (∀ z ∈ closedBall (0 : ℝ × ℝ) R, ∀ t ∈ closedBall (c + s) δ,
          (B z, t) ∈ range (EuclideanSpace.equivProdLast 2 ∘ e) ↔
            t = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
        ∃ σ ∈ ({-1, 1} : Set ℝ), ∀ τ ∈ Ioo (0 : ℝ) δ,
          let a := c + s + τ
          let Kp := saddleBandLevelCurve s τ σ '' Icc (-k) k
          let Kq := saddleBandLevelCurve s τ (-σ) '' Icc (-k) k
          let K := Kp ∪ Kq
          IsCompact Kp ∧ IsCompact Kq ∧ IsCompact K ∧ K ⊆ U ∧
          (∀ z ∈ K, (1 - z.1 ^ 2) * z.2 ≠ 0) ∧
          (∀ z ∈ K, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = a) ∧
          a < e p 2 ∧
          (∀ x, e x 2 ∈ Ico a (e p 2) → ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) ∧
          ∃ r : ℝ, 0 < r ∧ a < e p 2 - r ^ 2 / 2 ∧
            ∃ A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
              (∀ z, (A z).2 = z.2) ∧
              (∃ R τ : ℝ, r < R ∧ 0 < τ ∧ r ^ 2 / 2 < τ ∧
                ((closedBall 0 R ×ˢ closedBall (e p 2) τ) ∩
                    range (fun x => A.symm (EuclideanSpace.equivProdLast 2 (e x)))) =
                  (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R) ∧
              (EuclideanSpace.equivProdLast 2 ∘ e) ''
                  connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
                (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
              ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
                ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) ∧
                ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ z.1).symm z.2) ∧
                Φ a = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
                (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
                  Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
                    {x | e x 2 = a}) =
                    (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) ∧
                (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
                  ((fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                      (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ∩
                      ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) =
                    (fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                      (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r) ∧
                (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsCompact S ∧ ∀ t : ℝ,
                  EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ) ∧
                (∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧
                  ∀ t ∈ Icc (a - δ₀) (a + δ₀), ∀ z ∈ cthickening ε K,
                    Φ t (B z) = B (saddleBandCurve z (t - a))) ∧
                (∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, r < R ∧
                  ∀ t ∈ Icc (e p 2 - r ^ 2 / 2 - δ) (e p 2 - r ^ 2 / 2 + δ),
                    ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                      Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm (A (x, e p 2 - r ^ 2 / 2)).1) =
                        (A (quadraticLevelScaling (e p 2 - r ^ 2 / 2) (e p 2) x t, t)).1) ∧
                B '' Kp ⊆ (fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
                  (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r ∧
                Disjoint (B '' Kq) ((fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
                  (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ∧
                ∃ V : Set (ℝ × ℝ), IsOpen V ∧
                  saddleBandLevelCurve s τ σ '' Ioo (-k) k ⊆ V ∧ V ⊆ U ∧
                  (∀ z ∈ V, B z ∈ interior ((fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
                      (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ↔
                    a < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
                  (∀ z ∈ V, B z ∈ ((fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
                      (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ↔
                    a ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
                  Icc (-k) k ×ˢ Icc (-R) R ⊆ U ∧
                    (∀ z ∈ Ioo (-k) k ×ˢ Ioo (-R) R,
                      (B z ∈ interior ((fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
                          (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ↔
                        a < c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2) ∧
                      (B z ∈ ((fun y => Φ a ((Φ (e p 2 - r ^ 2 / 2)).symm
                          (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ↔
                        a ≤ c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ∧ 0 < σ * z.2)) ∧
                  ∃ D : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ]
                      (EuclideanSpace ℝ (Fin 2) × ℝ),
                    (∀ z, (D z).2 = z.2) ∧
                    (∀ t ≤ e p 2 - r ^ 2 / 2, ∀ x,
                      D (quadraticLevelScaling (e p 2 - r ^ 2 / 2) (e p 2) x t, t) =
                        (Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                          (A (x, e p 2 - r ^ 2 / 2)).1), t)) ∧
                    (∃ ρ > r, ∀ t, e p 2 - r ^ 2 / 2 ≤ t →
                      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ, D (x, t) = A (x, t)) ∧
                    (D '' {z | a ≤ z.2 ∧ z.2 ≤ e p 2 - ‖z.1‖ ^ 2 / 2}) ∩
                        range (EuclideanSpace.equivProdLast 2 ∘ e) =
                      D '' {z | a ≤ z.2 ∧ z.2 = e p 2 - ‖z.1‖ ^ 2 / 2} := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  have heL := he.continuousLinearEquiv_comp L
  obtain ⟨Rbox, hRbox, tbox, htbox, hRboxU, hqbox, hbox⟩ :=
    heL.isEmbedding.isInducing.exists_prod_closedBall_mem_range_iff_of_smooth_parametrization
      B hU hβ
      (fun z _ => ((ContinuousLinearMap.fst ℝ Schoenflies.Plane ℝ).contDiff.contMDiff.comp
        heL.contMDiff).contMDiffAt)
      (by simp [Module.finrank_prod]) hgraph hzero
  obtain ⟨p, hpmax, hpnd, hpnglob, δ₀, k, hδ₀, hδ₀bound, hk, hkone, σ, hσ, hdata⟩ :=
    exists_saddleBandLevelCurve_incidence_of_one_saddle he hnd hinj hone hconn
      B (hU.inter isOpen_ball) ⟨hzero, mem_ball_self hRbox⟩
      (hβ.mono inter_subset_left) hs (fun z hz => hgraph z hz.1) hβcrit hβindex
  let δ := min δ₀ tbox
  have hδ : 0 < δ := lt_min hδ₀ htbox
  have hδbound : c + s + δ ≤ e p 2 := by
    have hd := min_le_left δ₀ tbox
    dsimp [δ]
    linarith
  have hkR : k < Rbox := by
    have hhδ : δ / 2 ∈ Ioo (0 : ℝ) δ₀ :=
      ⟨half_pos hδ, (half_lt_self hδ).trans_le (min_le_left δ₀ tbox)⟩
    obtain ⟨_, _, _, hKhalf, _⟩ := hdata (δ / 2) hhδ
    have hb := mem_ball_zero_iff.mp
      (hKhalf (Or.inl ⟨k, ⟨by linarith, le_rfl⟩, rfl⟩)).2
    have hh := (norm_fst_le (saddleBandLevelCurve s (δ / 2) σ k)).trans_lt hb
    simpa only [saddleBandLevelCurve, Real.norm_eq_abs, abs_of_pos hk] using hh
  refine ⟨p, hpmax, hpnd, hpnglob, δ, k, Rbox, hδ, hδbound, hk, hkone,
    hRbox, hkR, hRboxU, ?_, σ, hσ, ?_⟩
  · intro z hz t ht
    exact hbox z hz t (by
      simpa using (closedBall_subset_closedBall (min_le_right δ₀ tbox)) ht)
  intro τ hτ
  dsimp only
  let a := c + s + τ
  have hτ₀ : τ ∈ Ioo (0 : ℝ) δ₀ := ⟨hτ.1, hτ.2.trans_le (min_le_left δ₀ tbox)⟩
  obtain ⟨hKp, hKq, hK, hKU, hKreg, hKlevel, hap, hreg, hinc⟩ := hdata τ hτ₀
  have hKU₀ := hKU.trans inter_subset_left
  have hKbox := hKU.trans inter_subset_right
  obtain ⟨r, hr, hab, A, hA, hnormalbox, hcap, Φ, hΦ, hΦinv, hΦa, hlevels,
    hcontact, hsupport, hsaddlegerm, hmaxgerm, hchart⟩ :=
    exists_height_cap_diffeomorph_and_level_isotopy he hpnd hpmax B hU hβ hgraph
      hK hKU₀ hKreg hKlevel hap hreg
  have hboth := hinc r hr hab A hA hcap Φ hΦ hΦa hlevels (hcontact a ⟨le_rfl, hab.le⟩)
  have haBox : a ∈ closedBall (c + s) tbox := by
    rw [mem_closedBall, Real.dist_eq]
    have heq : a - (c + s) = τ := by dsimp [a]; ring
    rw [heq, abs_of_pos hτ.1]
    exact hτ.2.le.trans (min_le_right δ₀ tbox)
  have hσsq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hfull, V, hV, hcurveV, hVrect, hVint, hVdisk⟩ :=
    exists_open_saddle_side_of_transport_and_graph_box (L ∘ e) B A hA Φ
      hs.le hτ.1 hσsq hk.le hkone hr
      (fun z hz => hKbox (Or.inl hz))
      (fun z hz => hbox z hz a (by simpa using haBox))
      hboth.1 hboth.2 (hcontact a ⟨le_rfl, hab.le⟩)
  have hrectangleU : Icc (-k) k ×ˢ Icc (-Rbox) Rbox ⊆ U := by
    intro z hz
    apply hRboxU
    change z ∈ closedBall (0 : ℝ × ℝ) Rbox
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact ⟨(show ‖z.1‖ ≤ k by simpa only [Real.norm_eq_abs] using
      (abs_le.mpr hz.1)).trans hkR.le,
      by simpa only [Real.norm_eq_abs] using (abs_le.mpr hz.2)⟩
  have hVU : V ⊆ U := by
    intro z hz
    have hzrect := hVrect hz
    apply hRboxU
    change z ∈ closedBall (0 : ℝ × ℝ) Rbox
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    exact ⟨(show ‖z.1‖ ≤ k by simpa only [Real.norm_eq_abs] using
      (abs_lt.mpr hzrect.1).le).trans hkR.le,
      by simpa only [Real.norm_eq_abs] using (abs_lt.mpr hzrect.2).le⟩
  obtain ⟨D, hD, hDmodel, hDupper, hDregion, hDgraph⟩ := hchart
  refine ⟨hKp, hKq, hK, hKU₀, hKreg, hKlevel, hap, hreg,
    r, hr, hab, A, hA, hnormalbox, hcap, Φ, hΦ, hΦinv, hΦa, hlevels,
    hcontact, hsupport, hsaddlegerm, hmaxgerm, hboth.1, hboth.2,
    V, hV, hcurveV, hVU, hVint, hVdisk, hrectangleU, hfull, D, hD, hDmodel, hDupper, ?_⟩
  rw [hDregion]
  exact hDgraph

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OneSaddleCapNormalForm.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OneSaddleClosingArcFamily.lean ======
section


open Set Metric Manifold Schoenflies
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.PlanarJordan

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_pos_endpoint_intervals_subset {W : Set unitInterval} (hW : IsOpen W)
    (h0 : (0 : unitInterval) ∈ W) (h1 : (1 : unitInterval) ∈ W) :
    ∃ ε > 0, ∀ u : unitInterval, (u : ℝ) < ε ∨ 1 - ε < (u : ℝ) → u ∈ W := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hW 0 h0
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hW 1 h1
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, ?_⟩
  intro u hu
  rcases hu with hu | hu
  · apply hball₀
    change dist (u : ℝ) 0 < r₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg u.property.1]
    exact hu.trans_le (min_le_left _ _)
  · apply hball₁
    change dist (u : ℝ) 1 < r₁
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr u.property.2)]
    linarith [min_le_right r₀ r₁]

private theorem exists_fixed_saddle_endpoint_parameters {s k Q : ℝ} (hs : 0 < s) (hk : 0 < k) (hQ : 0 < Q) :
    ∃ h b d : ℝ, 0 < h ∧ h < b ∧ b < k ∧ b < 1 ∧ 0 < d ∧ d < s * h ^ 2 ∧
      ∀ t ∈ Icc (0 : ℝ) d, ∀ σ ∈ ({-1, 1} : Set ℝ),
        saddleBandLevelCurve s t σ '' Icc (-b) b ⊆ Ioo (-k) k ×ˢ Ioo (-Q) Q := by
  obtain ⟨D, b, hD, hb, hb1, hsub⟩ := exists_saddleBandLevelCurve_subset_open s
    (isOpen_Ioo.prod isOpen_Ioo) (show (0, 0) ∈ Ioo (-k) k ×ˢ Ioo (-Q) Q by
      exact ⟨⟨neg_neg_of_pos hk, hk⟩, ⟨neg_neg_of_pos hQ, hQ⟩⟩)
  have hbk : b < k := (hsub 0 ⟨le_rfl, hD.le⟩ 1 (by simp)
    ⟨b, ⟨by linarith, le_rfl⟩, rfl⟩).1.2
  have hh : 0 < b / 2 := half_pos hb
  have hsquare : 0 < s * (b / 2) ^ 2 := mul_pos hs (sq_pos_of_pos hh)
  refine ⟨b / 2, b, min D (s * (b / 2) ^ 2 / 2), hh, half_lt_self hb, hbk, hb1,
    lt_min hD (half_pos hsquare), (min_le_right _ _).trans_lt (half_lt_self hsquare), ?_⟩
  intro t ht σ hσ
  exact hsub t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ σ hσ

theorem exists_closing_arc_family_and_height_cap_inter_rectangle_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ r : ℝ, 0 < r ∧ c + s + τ < e p 2 - r ^ 2 / 2 ∧
      ∃ Acap : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
        (∀ z, (Acap z).2 = z.2) ∧
        (∃ R T : ℝ, r < R ∧ 0 < T ∧ r ^ 2 / 2 < T ∧
          (closedBall 0 R ×ˢ closedBall (e p 2) T) ∩ range (fun x => Acap.symm (L (e x))) =
            (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R) ∧
        (L ∘ e) '' connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
          (fun y => Acap (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
      ∃ Ψ : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => Ψ z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (Ψ z.1).symm z.2) ∧
        Ψ (c + s + τ) = Diffeomorph.refl (𝓡 2) Plane ∞ ∧
      ∃ Gcap : ℝ → Plane ≃ₘ[ℝ] Plane,
        (∀ t y, Gcap t y = Ψ t ((Ψ (e p 2 - r ^ 2 / 2)).symm
          (Acap (y, e p 2 - r ^ 2 / 2)).1)) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => Gcap z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (Gcap z.1).symm z.2) ∧
        (∀ t ∈ Icc τ (e p 2 - r ^ 2 / 2 - (c + s)),
          C t = Gcap (c + s + t) '' sphere 0 r) ∧
        (∀ t ∈ Icc (c + s + τ) (e p 2 - r ^ 2 / 2),
          (Gcap t '' closedBall 0 r) ∩ ((fun x => (L (e x)).1) '' {x | e x 2 = t}) =
            Gcap t '' sphere 0 r) ∧
        (∃ d : ℝ, 0 < d ∧ ∃ R : ℝ, r < R ∧
          ∀ t ∈ Icc (e p 2 - r ^ 2 / 2 - d) (e p 2 - r ^ 2 / 2 + d),
            ∀ x ∈ closedBall (0 : Plane) R,
              Gcap t x = (Acap (DifferentialGeometry.Analysis.ODE.quadraticLevelScaling
                (e p 2 - r ^ 2 / 2) (e p 2) x t, t)).1) ∧
      ∃ γ : unitInterval → Plane, ∃ η : unitInterval → SphereTwo,
        IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ γ ∧
        ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
        (∀ u, L (e (η u)) = (γ u, c + s + τ)) ∧
        γ 0 = B (saddleBandLevelCurve s τ σ (-h)) ∧
        γ 1 = B (saddleBandLevelCurve s τ σ h) ∧
        range γ = C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) ∧
        range η = {x | e x 2 = c + s + τ ∧ (L (e x)).1 ∈
          C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      ∃ D : ℝ, 0 < D ∧ 4 * δ < D ∧ D < s * h ^ 2 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : Set SphereTwo, IsOpen N ∧ range η ⊆ N ∧
        (∀ v ∈ Icc (-D) D, ∀ x ∈ N, e (Φ v x) 2 = e x 2 + v) ∧
        (∀ x ∈ N, e x 2 = c + s + τ → (L (e x)).1 ∈ C τ) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡 2) ∞
          (fun q : ℝ × unitInterval => Φ (q.1 - τ) (η q.2)) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞
          (fun q : ℝ × unitInterval => (L (e (Φ (q.1 - τ) (η q.2)))).1) ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => (L (e (Φ (t - τ) (η u)))).1) ∧
          (∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
          (L (e (Φ (t - τ) (η 0)))).1 = B (saddleBandLevelCurve s t σ (-h)) ∧
          (L (e (Φ (t - τ) (η 1)))).1 = B (saddleBandLevelCurve s t σ h) ∧
          ∀ u, B.symm (L (e (Φ (t - τ) (η u)))).1 ∉
            Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ) ∧
        (∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ u : unitInterval,
          (u : ℝ) < ε ∨ 1 - ε < (u : ℝ) →
          (B.symm (γ u)).1 ∈ Ioo (-1 : ℝ) 1 ∧
          h ^ 2 ≤ (B.symm (γ u)).1 ^ 2 ∧
          ∀ t ∈ Icc (-δ) δ,
            0 < t + s * (B.symm (γ u)).1 ^ 2 ∧
            (L (e (Φ (t - τ) (η u)))).1 =
              B (saddleBandLevelCurve s t σ (B.symm (γ u)).1)) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => (L (e (Φ (t - τ) (η u)))).1))) ∧
        (∃ A : ℝ → (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
          ContDiff ℝ ∞ (fun q : ℝ × (Plane × ℝ) => A q.1 q.2) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (Plane × ℝ) => (A q.1).symm q.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, Plane × ℝ) (Plane × ℝ) ∞ ∧
          (∀ v ∈ Icc (-D) D, ∀ x, A v (L (e x)) = L (e (Φ v x)) ∧
            (A v).symm (L (e (Φ v x))) = L (e x)) ∧
          ∃ S : Set (Plane × ℝ), IsCompact S ∧ ∀ v,
            EqOn (A v) id Sᶜ ∧ EqOn (A v).symm id Sᶜ) ∧
        IsCompact ((fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
          (Icc (-δ) δ ×ˢ univ)) ∧
        ∃ V : Set (Plane × ℝ), IsOpen V ∧
          (L ∘ e) '' ((fun q : ℝ × SphereTwo => Φ q.1 q.2) ''
            (Ioo (-D) D ×ˢ (N ∩ {x | e x 2 = c + s + τ}))) = V ∩ range (L ∘ e) ∧
          (fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
            (Icc (-δ) δ ×ˢ univ) ⊆ V ∧
          (∀ t ∈ Icc (-δ) δ, ∀ u,
            B.symm (L (e (Φ (t - τ) (η u)))).1 ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ →
            B.symm (L (e (Φ (t - τ) (η u)))).1 = saddleBandLevelCurve s t σ (-h) ∨
              B.symm (L (e (Φ (t - τ) (η u)))).1 = saddleBandLevelCurve s t σ h) ∧
          (∀ t ∈ Icc (-δ) δ, ∀ σ' : ℝ, σ' ^ 2 = 1 →
            ∀ u ∈ Icc (-h) h,
              saddleBandLevelCurve s t σ' u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ) ∧
          Icc (-h) h ×ˢ Icc (-ρ) ρ ⊆ U ∧
          ∀ z ∈ Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * ρ)) (2 * ρ),
            ∀ t ∈ Icc (-(2 * δ)) (2 * δ),
              (B z, c + s + t) ∈ range (L ∘ e) ↔
                (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  have heL := he.continuousLinearEquiv_comp L
  obtain ⟨p, hpmax, hpnd, hpnotmax, δcap, k, R, hδcap, hδcapp, hk, hkone,
      hR, hkR, hRU, hboxlevel, σ, hσmem, hcapdata⟩ :=
    exists_height_level_isotopy_saddle_cap_normal_form_of_one_saddle
      he hnd hinj hone hconn B hU hzero hβ hs hgraph hβcrit hβindex
  have hσ : σ ^ 2 = 1 := by
    have hcases : σ = -1 ∨ σ = 1 := by simpa only [mem_insert_iff, mem_singleton_iff] using hσmem
    rcases hcases with rfl | rfl <;> norm_num
  obtain ⟨h, v, δparam, hh, hhv, hvk, hvone, hδparam, hδparamsh, hparams⟩ :=
    exists_fixed_saddle_endpoint_parameters hs (half_pos hk) (show 0 < R / 4 by positivity)
  have hhb : h < k / 2 := hhv.trans hvk
  have hbox : Icc (-(k / 2)) (k / 2) ×ˢ Icc (-(R / 2)) (R / 2) ⊆ U := by
    intro z hz
    apply hRU
    rw [mem_closedBall_zero_iff, norm_prod_le_iff]
    have hx : |z.1| ≤ k / 2 := abs_le.mpr hz.1
    have hy : |z.2| ≤ R / 2 := abs_le.mpr hz.2
    simpa only [Real.norm_eq_abs] using And.intro (hx.trans (by linarith)) (hy.trans (by linarith))
  have hzeroeq : L (e (β (0, 0))) = (B (0, 0), c + s) := by
    simpa using hgraph (0, 0) hzero
  have hcritical : ∀ x, (L (e x)).2 = c + s →
      IsCriticalPointAt (𝓡 2) (fun y => (L (e y)).2) x →
      B.symm (L (e x)).1 ∈ Ioo (-(k / 2)) (k / 2) ×ˢ Ioo (-(R / 2)) (R / 2) := by
    intro x hx hxc
    have hxe : x = β (0, 0) :=
      hinj hxc hβcrit (hx.trans (congrArg Prod.snd hzeroeq).symm)
    rw [hxe, hzeroeq, B.symm_apply_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨d, hd, hdsh, δflow, hδflow, hδflowd, N, P, hN, hfixedN, hP, hCP, hPreg,
      Φ, hΦ, hΦi, hΦ0, hstay, hcurve, hheight, hav, Aflow, hAflow, hAflowi, hAflow0,
      hAflowe, hAflowsupp⟩ := exists_saddle_closing_arc_transport_inter_rectangle (by simp) heL B hU hβ hs hh hhb
        (show k / 2 < k by linarith) hkone (half_pos hR) (half_lt_self hR) hbox hgraph hcritical
  let δ := min (δflow / 8) (min (δcap / 2) (δparam / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδflowbound : δ ≤ δflow / 8 := min_le_left _ _
  have hδcapbound : δ ≤ δcap / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδparambound : δ ≤ δparam / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let τ := δ / 2
  have hτ : τ ∈ Ioo (0 : ℝ) δcap := ⟨half_pos hδ, by dsimp [τ]; linarith⟩
  have hτflow : τ ∈ Ioo (0 : ℝ) δflow := ⟨half_pos hδ, by dsimp [τ]; linarith⟩
  have hτparam : τ ∈ Icc (0 : ℝ) δparam := ⟨hτ.1.le, by dsimp [τ]; linarith⟩
  obtain ⟨hKp, hKq, hK, hKU, hKreg, hKlevel, hap, hregular,
      r, hr, hab, Acap, hAcap, hnormal, hcap, Ψ, hΨ, hΨi, hΨa, hlevels,
      hcontact, hsupport, hgerm, hcapgerm, hselected, hopp, Vside, hVside,
      hKVside, hVsideU, hinside, hclosed, hrectU, hside, htail⟩ := hcapdata τ hτ
  let Ap : (Plane × ℝ) ≃ₘ⟮𝓘(ℝ, Plane).prod 𝓘(ℝ), 𝓘(ℝ, Plane).prod 𝓘(ℝ)⟯ (Plane × ℝ) :=
    { toEquiv := Acap.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact Acap.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact Acap.symm.contMDiff }
  let G := (Ap.restrictFiber hAcap (e p 2 - r ^ 2 / 2)).trans
    ((Ψ (e p 2 - r ^ 2 / 2)).symm.trans (Ψ (c + s + τ)))
  have hcircle : (fun y => (y, c + s + τ)) '' (G '' sphere 0 r) ⊆ range (L ∘ e) := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem := (hcontact (c + s + τ) ⟨le_rfl, hab.le⟩).symm.subset hy
    obtain ⟨x, hx, hxy⟩ := hmem.2
    exact ⟨x, Prod.ext hxy hx⟩
  have hselectedh : B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ⊆ G '' sphere 0 r := by
    exact (image_mono (image_mono (Icc_subset_Icc
      (show -k ≤ -h by linarith) (show h ≤ k by linarith)))).trans hselected
  obtain ⟨γ, η, hγ, hη, hηemb, hηeq, hγ0, hγ1, hunion, hinter⟩ :=
    exists_saddleBandLevelCurve_complementary_arc_lift heL B G hs.le hτ.1 hh
      (hhv.trans hvone) hr hselectedh hcircle
  have hηrange := range_lift_eq_sdiff_image_saddleBandLevelCurve heL.isEmbedding.injective
    B.injective hηeq hunion hinter
  have hηsub := hηrange.subset
  have hηN : range η ⊆ N := hηsub.trans (hav τ hτflow σ hσ G.toHomeomorph r hr hside).1
  have hcircleJordan : IsJordanCurve (G '' sphere 0 r) :=
    isJordanCurve_image_sphere G.toHomeomorph 0 hr
  have hcirclepre : G '' sphere 0 r ⊆
      (fun y : Plane => L.symm (y, c + s + τ)) ⁻¹' range e := by
    intro y hy
    obtain ⟨x, hx⟩ := hcircle ⟨y, hy, rfl⟩
    exact ⟨x, L.injective (by simpa using hx)⟩
  obtain ⟨O, hO, hOlevel⟩ := exists_isOpen_inter_height_level_eq_of_isJordanCurve he
    (c + s + τ) (fun x hx => hregular x ⟨hx.ge, hx.trans_lt hap⟩) hcircleJordan hcirclepre
  let N' := N ∩ (fun x => (L (e x)).1) ⁻¹' O
  have hN' : IsOpen N' := hN.inter (hO.preimage (continuous_fst.comp heL.contMDiff.continuous))
  have hηN' : range η ⊆ N' := by
    intro x hx
    refine ⟨hηN hx, ?_⟩
    obtain ⟨u, rfl⟩ := hx
    change ((L ∘ e) (η u)).1 ∈ O
    rw [hηeq]
    exact (hOlevel.symm.subset ((hunion ▸ subset_union_right) (mem_range_self u))).1
  have hwindow : δ + |τ| < δflow := by rw [abs_of_pos hτ.1]; dsimp [τ]; linarith
  have hfamily := contMDiff_and_isSmoothEmbedding_level_arc_transport heL hγ hη Φ hΦ hΦi hΦ0
    hN' hηN' hwindow (fun t ht x hx => hheight x hx.1 t ht) hηeq Aflow
    (fun t ht x => (hAflowe t ht x).1)
  have hκsmall (u : ℝ) (hu : u ∈ Icc (-h) h) :
      saddleBandLevelCurve s τ σ u ∈ Ioo (-(k / 2)) (k / 2) ×ˢ Ioo (-(R / 4)) (R / 4) :=
    hparams τ hτparam σ hσmem ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  have hκbox (u : ℝ) (hu : u ∈ Icc (-h) h) :
      saddleBandLevelCurve s τ σ u ∈ Icc (-(k / 2)) (k / 2) ×ˢ Icc (-(R / 2)) (R / 2) := by
    have ht := hκsmall u hu
    exact ⟨⟨ht.1.1.le, ht.1.2.le⟩, ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩⟩
  have huone (u : ℝ) (hu : u ∈ Icc (-h) h) : u ∈ Ioo (-1 : ℝ) 1 := by
    constructor <;> linarith [hu.1, hu.2]
  have hκheight (u : ℝ) (hu : u ∈ Icc (-h) h) :=
    saddleBandLevelCurve_height hs.le hτ.1 hσ (huone u hu) c
  have hendP (u : ℝ) (hu : u = -h ∨ u = h) : β (saddleBandLevelCurve s τ σ u) ∈ P := by
    have hucc : u ∈ Icc (-h) h := by rcases hu with rfl | rfl <;> constructor <;> linarith
    apply hCP
    refine ⟨saddleBandLevelCurve s τ σ u, ⟨hκbox u hucc, ?_, ?_⟩, rfl⟩
    · change h ^ 2 ≤ u ^ 2
      rcases hu with rfl | rfl <;> nlinarith
    · rw [hκheight u hucc]
      have heq : c + s + τ - (c + s) = τ := by ring
      rw [heq, abs_of_pos hτ.1]
      exact hτflow.2.le.trans hδflowd
  have hηend (v : unitInterval) (u : ℝ) (hu : u ∈ Icc (-h) h)
      (hvu : γ v = B (saddleBandLevelCurve s τ σ u)) : η v = β (saddleBandLevelCurve s τ σ u) := by
    apply heL.isEmbedding.injective
    rw [hηeq, hvu]
    change (B (saddleBandLevelCurve s τ σ u), c + s + τ) = L (e (β (saddleBandLevelCurve s τ σ u)))
    rw [hgraph _ (hbox (hκbox u hu)), hκheight u hu]
  have hη0P : η 0 ∈ P := by
    rw [hηend 0 (-h) ⟨le_rfl, by linarith⟩ hγ0]
    exact hendP (-h) (Or.inl rfl)
  have hη1P : η 1 ∈ P := by
    rw [hηend 1 h ⟨by linarith, le_rfl⟩ hγ1]
    exact hendP h (Or.inr rfl)
  have hγsub : range γ ⊆ (G '' sphere 0 r) \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) := by
    intro y hy
    obtain ⟨u, rfl⟩ := hy
    simpa only [hηeq, Diffeomorph.coe_toEquiv] using (hηsub (mem_range_self u)).2
  have hregflow (x : SphereTwo) (hx : x ∈ P) (t : ℝ) (ht : t ∈ Icc (-δflow) δflow) :
      (1 - (B.symm (L (e (Φ t x))).1).1 ^ 2) * (B.symm (L (e (Φ t x))).1).2 ≠ 0 := by
    obtain ⟨z, hz, hzx⟩ := hstay t ht hx
    rw [← hzx, hgraph z hz.1, B.symm_apply_apply]
    exact hz.2
  have hendbig (u : ℝ) (hu : u ∈ Icc (-h) h) :
      saddleBandLevelCurve s τ σ u ∈ Ioo (-k) k ×ˢ Ioo (-R) R := by
    have ht := hκsmall u hu
    constructor <;> constructor <;> linarith [ht.1.1, ht.1.2, ht.2.1, ht.2.2]
  obtain ⟨W, hW, hW0, hW1, hWP, hWcurve⟩ :=
    exists_open_endpoint_saddleBandLevelCurve_transport hη.continuous hγ.contMDiff.continuous
      B.toHomeomorph G.toHomeomorph hs.le hσ hh.le hkone hr hδflow
      (show δflow < τ + s * h ^ 2 by linarith [hτ.1]) hηeq hγ0 hγ1
      (hendbig (-h) ⟨le_rfl, by linarith⟩) (hendbig h ⟨by linarith, le_rfl⟩)
      hside hγsub hP hη0P hη1P (fun t x => Φ t x)
      (fun x => by rw [hΦ0]; rfl) hcurve hregflow
  have htime (t : ℝ) (ht : t ∈ Icc (-δ) δ) : t - τ ∈ Icc (-δflow) δflow := by
    have hτpos := hτ.1
    dsimp [τ] at *
    constructor <;> linarith [ht.1, ht.2]
  have hendpoint (u : unitInterval) (hu : u ∈ W) (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      (L (e (Φ (t - τ) (η u)))).1 = B (saddleBandLevelCurve s t σ (B.symm (γ u)).1) := by
    have hh := (hWcurve u hu).2.2.2 (t - τ) (htime t ht)
    rw [show τ + (t - τ) = t by ring] at hh
    exact hh
  have hendpoint0 (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      (L (e (Φ (t - τ) (η 0)))).1 = B (saddleBandLevelCurve s t σ (-h)) := by
    simpa only [hγ0, B.symm_apply_apply, saddleBandLevelCurve] using hendpoint 0 hW0 t ht
  have hendpoint1 (t : ℝ) (ht : t ∈ Icc (-δ) δ) :
      (L (e (Φ (t - τ) (η 1)))).1 = B (saddleBandLevelCurve s t σ h) := by
    simpa only [hγ1, B.symm_apply_apply, saddleBandLevelCurve] using hendpoint 1 hW1 t ht
  have hexclude (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) δ) :
      B (saddleBandLevelCurve s t σ 0) ∉ range (fun u => (L (e (Φ (t - τ) (η u)))).1) := by
    have havt := (hav τ hτflow σ hσ G.toHomeomorph r hr hside).2.2.2 (t - τ)
      (htime t ⟨by linarith [ht.1], ht.2⟩) (by linarith [ht.1])
    have heq : τ + (t - τ) = t := by ring
    rw [heq] at havt
    rintro ⟨u, hu⟩
    exact havt ⟨η u, hηsub (mem_range_self u), hu⟩
  let C (t : ℝ) := (fun x => (L (e x)).1) ''
    (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
  have hCτ : C τ = G '' sphere 0 r := by
    obtain ⟨G', hG', hboundary⟩ := exists_diffeomorph_height_cap_component_level he hr hab.le
      hregular Acap hAcap hcap Ψ hΨ.continuous hΨa hlevels ⟨le_rfl, hab.le⟩
    rw [hG'] at hboundary
    exact hboundary
  have hN'circle (x : SphereTwo) (hx : x ∈ N') (hxlevel : e x 2 = c + s + τ) :
      (L (e x)).1 ∈ C τ := by
    rw [hCτ, ← hOlevel]
    refine ⟨hx.2, ?_⟩
    change L.symm ((L (e x)).1, c + s + τ) ∈ range e
    refine ⟨x, ?_⟩
    apply L.injective
    rw [L.apply_symm_apply]
    exact Prod.ext rfl hxlevel
  have hcore (t : ℝ) (ht : t ∈ Icc (-δ) δ) (u : unitInterval) :
      B.symm (L (e (Φ (t - τ) (η u)))).1 ∉
        Icc (-(h / 2)) (h / 2) ×ˢ Icc (-(R / 4)) (R / 4) := by
    have havt := (hav τ hτflow σ hσ G.toHomeomorph r hr hside).2.2.1
      (t - τ) (htime t ht) (η u) (hηsub (mem_range_self u)).1 (hηsub (mem_range_self u)).2
    simpa only [Function.comp_apply, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using havt
  have hcontactRect (t : ℝ) (ht : t ∈ Icc (-δ) δ) (u : unitInterval)
      (hmem : B.symm (L (e (Φ (t - τ) (η u)))).1 ∈
        Icc (-h) h ×ˢ Icc (-(R / 4)) (R / 4)) :
      B.symm (L (e (Φ (t - τ) (η u)))).1 = saddleBandLevelCurve s t σ (-h) ∨
        B.symm (L (e (Φ (t - τ) (η u)))).1 = saddleBandLevelCurve s t σ h := by
    have havt := (hav τ hτflow σ hσ G.toHomeomorph r hr hside).2.1
      (t - τ) (htime t ht) (η u) (hηsub (mem_range_self u)).1
      (hηsub (mem_range_self u)).2
      (by simpa only [Function.comp_apply, div_div,
        show (2 : ℝ) * 2 = 4 by norm_num] using hmem)
    simpa only [add_sub_cancel, Function.comp_apply] using havt
  have hrectangle : Icc (-h) h ×ˢ Icc (-(R / 4)) (R / 4) ⊆ U := by
    intro z hz
    apply hbox
    constructor <;> constructor <;> linarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hrectangleLevel (z : ℝ × ℝ)
      (hz : z ∈ Icc (-(2 * h)) (2 * h) ×ˢ Icc (-(2 * (R / 4))) (2 * (R / 4)))
      (t : ℝ) (ht : t ∈ Icc (-(2 * δ)) (2 * δ)) :
      (B z, c + s + t) ∈ range (L ∘ e) ↔
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t := by
    have hzball : z ∈ closedBall (0 : ℝ × ℝ) R := by
      rw [mem_closedBall_zero_iff, norm_prod_le_iff]
      simpa only [Real.norm_eq_abs] using And.intro
        ((abs_le.mpr hz.1).trans (by linarith))
        ((abs_le.mpr hz.2).trans (by linarith))
    have htball : c + s + t ∈ closedBall (c + s) δcap := by
      rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.mpr ht).trans (by linarith)
    change (B z, c + s + t) ∈ range (EuclideanSpace.equivProdLast 2 ∘ e) ↔ _
    rw [hboxlevel z hzball (c + s + t) htball]
    constructor <;> intro heq <;> linarith
  have hmodelRect (t : ℝ) (ht : t ∈ Icc (-δ) δ) (σ' : ℝ) (hσ' : σ' ^ 2 = 1)
      (u : ℝ) (hu : u ∈ Icc (-h) h) :
      saddleBandLevelCurve s t σ' u ∈ Icc (-h) h ×ˢ Icc (-(R / 4)) (R / 4) := by
    have hσ'mem : σ' ∈ ({-1, 1} : Set ℝ) := by
      rcases sq_eq_one_iff.mp hσ' with hpos | hneg
      · simp only [mem_insert_iff, mem_singleton_iff]
        exact Or.inr hpos
      · simp only [mem_insert_iff, mem_singleton_iff]
        exact Or.inl hneg
    have hupper := hparams δ ⟨hδ.le, by linarith⟩ σ' hσ'mem
      ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
    apply saddleBandLevelCurve_mem_rectangle_of_le ht.2 (huone u hu)
    exact ⟨hu, hupper.2.1.le, hupper.2.2.le⟩
  have hcoverage (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) δ) :
      IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
        (B (saddleBandLevelCurve s t σ h))
        (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
        (range (fun u => (L (e (Φ (t - τ) (η u)))).1)) := by
    have htt : t ∈ Icc (-δ) δ := ⟨by linarith [ht.1], ht.2⟩
    have htcap : t ∈ Ioo (0 : ℝ) δcap := ⟨ht.1, by linarith [ht.2]⟩
    obtain ⟨_, _, _, _, _, _, htmax, htregular,
        rt, hrt, hatbt, At, hAt, _, hcapt, Ψt, hΨt, _, hΨta, hlevelst,
        _, _, _, _, hselectedt, _⟩ := hcapdata t htcap
    obtain ⟨Gt, hGt, hCt⟩ := exists_diffeomorph_height_cap_component_level he hrt hatbt.le
      htregular At hAt hcapt Ψt hΨt.continuous hΨta hlevelst ⟨le_rfl, hatbt.le⟩
    have hArc₀ := isArcBetween_image_saddleBandLevelCurve B.continuous B.injective hs.le ht.1 hh
      (hhv.trans hvone) (σ := σ)
    have hArc : IsArcBetween (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
        (L (e (Φ (t - τ) (η 0)))).1 (L (e (Φ (t - τ) (η 1)))).1 := by
      rw [hendpoint0 t htt, hendpoint1 t htt]
      exact hArc₀
    have hsubt : B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) ⊆
        (fun y => Ψt (c + s + t) ((Ψt (e p 2 - rt ^ 2 / 2)).symm
          (At (y, e p 2 - rt ^ 2 / 2)).1)) '' sphere 0 rt :=
      (image_mono (image_mono (Icc_subset_Icc (show -k ≤ -h by linarith)
        (show h ≤ k by linarith)))).trans hselectedt
    have hc := isCutPair_of_height_cap_level_arc he hrt hatbt.le htregular At hAt hcapt Ψt
      hΨt.continuous hΨta hlevelst ⟨le_rfl, hatbt.le⟩
      ((Φ (t - τ)).continuous.comp hη.continuous)
      ((Φ (t - τ)).injective.comp hηemb.injective)
      (hfamily.2.2.1 t htt).2 hArc hsubt
      ⟨B (saddleBandLevelCurve s t σ 0),
        ⟨saddleBandLevelCurve s t σ 0, ⟨0, ⟨by linarith, hh.le⟩, rfl⟩, rfl⟩,
        hexclude t ht⟩
    change IsCutPair _ (L (e (Φ (t - τ) (η 0)))).1
      (L (e (Φ (t - τ) (η 1)))).1 _ _ at hc
    rw [hendpoint0 t htt, hendpoint1 t htt] at hc
    change IsCutPair ((fun x => (L (e x)).1) ''
      (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})) _ _ _ _
    rw [hCt, hGt]
    exact hc
  have hγrange := range_eq_sdiff_image_saddleBandLevelCurve B.injective hunion hinter
  rw [← hCτ] at hγrange hηrange
  obtain ⟨ε₀, hε₀, hεW⟩ := exists_pos_endpoint_intervals_subset hW hW0 hW1
  let ε := min ε₀ (1 / 4)
  have hε : 0 < ε := lt_min hε₀ (by norm_num)
  have hεsmall : ε < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hεsub (u : unitInterval) (hu : (u : ℝ) < ε ∨ 1 - ε < (u : ℝ)) : u ∈ W := by
    apply hεW
    rcases hu with hu | hu
    · exact Or.inl (hu.trans_le (min_le_left _ _))
    · right
      linarith [min_le_left ε₀ (1 / 4)]
  obtain ⟨hsourcefamily, hplanefamily, hslices, hfamilyτ, hcompact, V, hV, hVe, htraceV⟩ := hfamily
  let Gbase := (Ap.restrictFiber hAcap (e p 2 - r ^ 2 / 2)).trans (Ψ (e p 2 - r ^ 2 / 2)).symm
  let Gcap : ℝ → Plane ≃ₘ[ℝ] Plane := fun t => Gbase.trans (Ψ t)
  have hGcap : ContDiff ℝ ∞ (fun z : ℝ × Plane => Gcap z.1 z.2) :=
    hΨ.comp (contDiff_fst.prodMk (Gbase.contDiff.comp contDiff_snd))
  have hGcapi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (Gcap z.1).symm z.2) :=
    Gbase.symm.contDiff.comp hΨi
  refine ⟨p, hpmax, hpnd, hpnotmax, σ, hσmem, h, hh, hhv.trans hvone, δ, hδ,
    r, hr, hab, Acap, hAcap, hnormal, hcap, Ψ, hΨ, hΨi, hΨa,
    Gcap, (fun _ _ => rfl), hGcap, hGcapi, ?_, hcontact, hcapgerm,
    γ, η, hγ, hη, hηeq, hγ0, hγ1, hγrange, hηrange,
    Φ, hΦ, hΦi, hΦ0, δflow, hδflow, ?_, hδflowd.trans_lt hdsh,
    R / 4, by positivity, N', hN', hηN', ?_, hN'circle,
    hsourcefamily, hplanefamily, ?_, ?_, hcoverage,
    ⟨Aflow, hAflow, hAflowi, hAflow0, hAflowe, hAflowsupp⟩,
    hcompact, V, hV, hVe, htraceV, hcontactRect, hmodelRect, hrectangle, hrectangleLevel⟩
  · intro t ht
    change t ∈ Icc τ (e p 2 - r ^ 2 / 2 - (c + s)) at ht
    obtain ⟨Gt, hGt, hCt⟩ := exists_diffeomorph_height_cap_component_level he hr hab.le
      hregular Acap hAcap hcap Ψ hΨ.continuous hΨa hlevels
      (show c + s + t ∈ Icc (c + s + τ) (e p 2 - r ^ 2 / 2) by
        constructor <;> linarith [ht.1, ht.2])
    rw [hGt] at hCt
    exact hCt
  · linarith
  · intro t ht x hx
    exact hheight x hx.1 t ht
  · intro t ht
    exact ⟨(hslices t ht).1, (hslices t ht).2, hendpoint0 t ht, hendpoint1 t ht, hcore t ht⟩
  · refine ⟨ε, hε, hεsmall, ?_⟩
    intro u hu
    have huW := hεsub u hu
    have hrect := (hWcurve u huW).1.1
    change (B.symm (γ u)).1 ∈ Ioo (-k) k at hrect
    have hsq := (hWcurve u huW).2.1
    change h ^ 2 ≤ (B.symm (γ u)).1 ^ 2 at hsq
    refine ⟨⟨by linarith [hrect.1], by linarith [hrect.2]⟩, hsq, ?_⟩
    intro t ht
    refine ⟨?_, hendpoint u huW t ht⟩
    have hmul := mul_le_mul_of_nonneg_left hsq hs.le
    linarith [ht.1, hδflowd.trans_lt hdsh]

theorem exists_closing_arc_family_and_height_cap_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ r : ℝ, 0 < r ∧ c + s + τ < e p 2 - r ^ 2 / 2 ∧
      ∃ Acap : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
        (∀ z, (Acap z).2 = z.2) ∧
        (∃ R T : ℝ, r < R ∧ 0 < T ∧ r ^ 2 / 2 < T ∧
          (closedBall 0 R ×ˢ closedBall (e p 2) T) ∩ range (fun x => Acap.symm (L (e x))) =
            (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R) ∧
        (L ∘ e) '' connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
          (fun y => Acap (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
      ∃ Ψ : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => Ψ z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (Ψ z.1).symm z.2) ∧
        Ψ (c + s + τ) = Diffeomorph.refl (𝓡 2) Plane ∞ ∧
      ∃ Gcap : ℝ → Plane ≃ₘ[ℝ] Plane,
        (∀ t y, Gcap t y = Ψ t ((Ψ (e p 2 - r ^ 2 / 2)).symm
          (Acap (y, e p 2 - r ^ 2 / 2)).1)) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => Gcap z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (Gcap z.1).symm z.2) ∧
        (∀ t ∈ Icc τ (e p 2 - r ^ 2 / 2 - (c + s)),
          C t = Gcap (c + s + t) '' sphere 0 r) ∧
        (∀ t ∈ Icc (c + s + τ) (e p 2 - r ^ 2 / 2),
          (Gcap t '' closedBall 0 r) ∩ ((fun x => (L (e x)).1) '' {x | e x 2 = t}) =
            Gcap t '' sphere 0 r) ∧
        (∃ d : ℝ, 0 < d ∧ ∃ R : ℝ, r < R ∧
          ∀ t ∈ Icc (e p 2 - r ^ 2 / 2 - d) (e p 2 - r ^ 2 / 2 + d),
            ∀ x ∈ closedBall (0 : Plane) R,
              Gcap t x = (Acap (DifferentialGeometry.Analysis.ODE.quadraticLevelScaling
                (e p 2 - r ^ 2 / 2) (e p 2) x t, t)).1) ∧
      ∃ γ : unitInterval → Plane, ∃ η : unitInterval → SphereTwo,
        IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ γ ∧
        ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
        (∀ u, L (e (η u)) = (γ u, c + s + τ)) ∧
        γ 0 = B (saddleBandLevelCurve s τ σ (-h)) ∧
        γ 1 = B (saddleBandLevelCurve s τ σ h) ∧
        range γ = C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) ∧
        range η = {x | e x 2 = c + s + τ ∧ (L (e x)).1 ∈
          C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      ∃ D : ℝ, 0 < D ∧ 4 * δ < D ∧ D < s * h ^ 2 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : Set SphereTwo, IsOpen N ∧ range η ⊆ N ∧
        (∀ v ∈ Icc (-D) D, ∀ x ∈ N, e (Φ v x) 2 = e x 2 + v) ∧
        (∀ x ∈ N, e x 2 = c + s + τ → (L (e x)).1 ∈ C τ) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡 2) ∞
          (fun q : ℝ × unitInterval => Φ (q.1 - τ) (η q.2)) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞
          (fun q : ℝ × unitInterval => (L (e (Φ (q.1 - τ) (η q.2)))).1) ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => (L (e (Φ (t - τ) (η u)))).1) ∧
          (∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
          (L (e (Φ (t - τ) (η 0)))).1 = B (saddleBandLevelCurve s t σ (-h)) ∧
          (L (e (Φ (t - τ) (η 1)))).1 = B (saddleBandLevelCurve s t σ h) ∧
          ∀ u, B.symm (L (e (Φ (t - τ) (η u)))).1 ∉
            Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ) ∧
        (∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ u : unitInterval,
          (u : ℝ) < ε ∨ 1 - ε < (u : ℝ) →
          (B.symm (γ u)).1 ∈ Ioo (-1 : ℝ) 1 ∧
          h ^ 2 ≤ (B.symm (γ u)).1 ^ 2 ∧
          ∀ t ∈ Icc (-δ) δ,
            0 < t + s * (B.symm (γ u)).1 ^ 2 ∧
            (L (e (Φ (t - τ) (η u)))).1 =
              B (saddleBandLevelCurve s t σ (B.symm (γ u)).1)) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => (L (e (Φ (t - τ) (η u)))).1))) ∧
        (∃ A : ℝ → (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
          ContDiff ℝ ∞ (fun q : ℝ × (Plane × ℝ) => A q.1 q.2) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (Plane × ℝ) => (A q.1).symm q.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, Plane × ℝ) (Plane × ℝ) ∞ ∧
          (∀ v ∈ Icc (-D) D, ∀ x, A v (L (e x)) = L (e (Φ v x)) ∧
            (A v).symm (L (e (Φ v x))) = L (e x)) ∧
          ∃ S : Set (Plane × ℝ), IsCompact S ∧ ∀ v,
            EqOn (A v) id Sᶜ ∧ EqOn (A v).symm id Sᶜ) ∧
        IsCompact ((fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
          (Icc (-δ) δ ×ˢ univ)) ∧
        ∃ V : Set (Plane × ℝ), IsOpen V ∧
          (L ∘ e) '' ((fun q : ℝ × SphereTwo => Φ q.1 q.2) ''
            (Ioo (-D) D ×ˢ (N ∩ {x | e x 2 = c + s + τ}))) = V ∩ range (L ∘ e) ∧
          (fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
            (Icc (-δ) δ ×ˢ univ) ⊆ V := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      r, hr, hab, Acap, hAcap, hnormal, hcap, Ψ, hΨ, hΨi, hΨa,
      Gcap, hGformula, hGcap, hGcapi, hCcap, hcontact, hgerm,
      γ, η, hγ, hη, hηeq, hγ0, hγ1, hγrange, hηrange,
      Φ, hΦ, hΦi, hΦ0, D, hD, hδD, hDsh, ρ, hρ, N, hN, hηN,
      hheight, hNcircle, hsourcefamily, hplanefamily, hslices, hendpoints,
      hcoverage, hambient, hcompact, V, hV, hVe, htraceV, _, _⟩ :=
    exists_closing_arc_family_and_height_cap_inter_rectangle_of_one_saddle
      he hnd hinj hone hconn B hU hzero hβ hs hgraph hβcrit hβindex
  exact ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
    r, hr, hab, Acap, hAcap, hnormal, hcap, Ψ, hΨ, hΨi, hΨa,
    Gcap, hGformula, hGcap, hGcapi, hCcap, hcontact, hgerm,
    γ, η, hγ, hη, hηeq, hγ0, hγ1, hγrange, hηrange,
    Φ, hΦ, hΦi, hΦ0, D, hD, hδD, hDsh, ρ, hρ, N, hN, hηN,
    hheight, hNcircle, hsourcefamily, hplanefamily, hslices, hendpoints,
    hcoverage, hambient, hcompact, V, hV, hVe, htraceV⟩

theorem exists_closing_arc_family_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ γ : unitInterval → Plane, ∃ η : unitInterval → SphereTwo,
        IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ γ ∧
        ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
        (∀ u, L (e (η u)) = (γ u, c + s + τ)) ∧
        γ 0 = B (saddleBandLevelCurve s τ σ (-h)) ∧
        γ 1 = B (saddleBandLevelCurve s τ σ h) ∧
        range γ = C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) ∧
        range η = {x | e x 2 = c + s + τ ∧ (L (e x)).1 ∈
          C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h)} ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      ∃ D : ℝ, 0 < D ∧ 4 * δ < D ∧ D < s * h ^ 2 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : Set SphereTwo, IsOpen N ∧ range η ⊆ N ∧
        (∀ v ∈ Icc (-D) D, ∀ x ∈ N, e (Φ v x) 2 = e x 2 + v) ∧
        (∀ x ∈ N, e x 2 = c + s + τ → (L (e x)).1 ∈ C τ) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) (𝓡 2) ∞
          (fun q : ℝ × unitInterval => Φ (q.1 - τ) (η q.2)) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞
          (fun q : ℝ × unitInterval => (L (e (Φ (q.1 - τ) (η q.2)))).1) ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => (L (e (Φ (t - τ) (η u)))).1) ∧
          (∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
          (L (e (Φ (t - τ) (η 0)))).1 = B (saddleBandLevelCurve s t σ (-h)) ∧
          (L (e (Φ (t - τ) (η 1)))).1 = B (saddleBandLevelCurve s t σ h) ∧
          ∀ u, B.symm (L (e (Φ (t - τ) (η u)))).1 ∉
            Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ) ∧
        (∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ ∀ u : unitInterval,
          (u : ℝ) < ε ∨ 1 - ε < (u : ℝ) →
          (B.symm (γ u)).1 ∈ Ioo (-1 : ℝ) 1 ∧
          h ^ 2 ≤ (B.symm (γ u)).1 ^ 2 ∧
          ∀ t ∈ Icc (-δ) δ,
            0 < t + s * (B.symm (γ u)).1 ^ 2 ∧
            (L (e (Φ (t - τ) (η u)))).1 =
              B (saddleBandLevelCurve s t σ (B.symm (γ u)).1)) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => (L (e (Φ (t - τ) (η u)))).1))) ∧
        (∃ A : ℝ → (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
          ContDiff ℝ ∞ (fun q : ℝ × (Plane × ℝ) => A q.1 q.2) ∧
          ContDiff ℝ ∞ (fun q : ℝ × (Plane × ℝ) => (A q.1).symm q.2) ∧
          A 0 = Diffeomorph.refl 𝓘(ℝ, Plane × ℝ) (Plane × ℝ) ∞ ∧
          (∀ v ∈ Icc (-D) D, ∀ x, A v (L (e x)) = L (e (Φ v x)) ∧
            (A v).symm (L (e (Φ v x))) = L (e x)) ∧
          ∃ S : Set (Plane × ℝ), IsCompact S ∧ ∀ v,
            EqOn (A v) id Sᶜ ∧ EqOn (A v).symm id Sᶜ) ∧
        IsCompact ((fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
          (Icc (-δ) δ ×ˢ univ)) ∧
        ∃ V : Set (Plane × ℝ), IsOpen V ∧
          (L ∘ e) '' ((fun q : ℝ × SphereTwo => Φ q.1 q.2) ''
            (Ioo (-D) D ×ˢ (N ∩ {x | e x 2 = c + s + τ}))) = V ∩ range (L ∘ e) ∧
          (fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
            (Icc (-δ) δ ×ˢ univ) ⊆ V := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      r, hr, hab, Acap, hAcap, hnormal, hcap, Ψ, hΨ, hΨi, hΨa,
      Gcap, hGformula, hGcap, hGcapi, hCcap, hcontact, hgerm, hfamily⟩ :=
    exists_closing_arc_family_and_height_cap_of_one_saddle he hnd hinj hone hconn
      B hU hzero hβ hs hgraph hβcrit hβindex
  exact ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ, hfamily⟩

theorem exists_height_preserving_diffeomorph_closing_arc_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ γ : unitInterval → Plane, ∃ η : unitInterval → SphereTwo,
        IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ γ ∧
        ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
        (∀ u, L (e (η u)) = (γ u, c + s + τ)) ∧
        range γ = C τ \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-h) h) ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => (L (e (Φ (t - τ) (η u)))).1) ∧
          ∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => (L (e (Φ (t - τ) (η u)))).1))) ∧
      ∃ D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
        (∀ y, (D y).2 = y.2) ∧
        (∀ y, D (y, c + s + τ) = (y, c + s + τ)) ∧
        (∀ t ∈ Icc (-δ) δ, ∀ u, D (γ u, c + s + t) = L (e (Φ (t - τ) (η u)))) ∧
        (∀ t ∈ Icc (-δ) δ, ∀ u, D.symm (L (e (Φ (t - τ) (η u)))) = (γ u, c + s + t)) ∧
        D '' (range γ ×ˢ Icc (c + s - δ) (c + s + δ)) =
          (fun q : ℝ × unitInterval => L (e (Φ (q.1 - τ) (η q.2)))) ''
            (Icc (-δ) δ ×ˢ univ) ∧
        ∃ K : Set (Plane × ℝ), IsCompact K ∧
          K ⊆ (B '' (Icc (-(h / 2)) (h / 2) ×ˢ Icc (-ρ) ρ))ᶜ ×ˢ
            Ioo (c + s - 2 * δ) (c + s + 2 * δ) ∧
          EqOn D id Kᶜ ∧ EqOn D.symm id Kᶜ := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      γ, η, hγ, hη, hηeq, hγ0, hγ1, hγrange, hηrange,
      Φ, hΦ, hΦi, hΦ0, T, hT, hδT, hTsh, ρ, hρ, N, hN, hηN, hheight, hNcircle,
      hsourcefamily, hplanefamily, hslices, hendpoints, hcoverage, hambient,
      hcompact, V, hV, hVe, htraceV⟩ :=
    exists_closing_arc_family_of_one_saddle he hnd hinj hone hconn B hU hzero hβ hs hgraph hβcrit hβindex
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  obtain ⟨D, hDheight, hDfix, hDforward, hDinverse, hDimage, K, hK, hKsub, hKid, hKiid⟩ :=
    exists_height_preserving_diffeomorph_of_transported_level_arc
      (f := L ∘ e) (Φ := fun t x => Φ t x) (B := B.toHomeomorph)
      (show δ / 2 ∈ Icc (-δ) δ by constructor <;> linarith)
      (fun x => by rw [hΦ0]; rfl) hηeq hplanefamily.contMDiffOn
      (fun t ht => (hslices t ht).1) (fun t ht => (hslices t ht).2.1)
      (fun t ht => (hslices t ht).2.2.2.2) isOpen_Ioo
      (show Icc (c + s - δ) (c + s + δ) ⊆ Ioo (c + s - 2 * δ) (c + s + 2 * δ) by
        intro t ht; constructor <;> linarith [ht.1, ht.2])
  exact ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ, ρ, hρ,
    γ, η, hγ, hη, hηeq, hγrange, Φ, hΦ, hΦi, hΦ0,
    (fun t ht => ⟨(hslices t ht).1, (hslices t ht).2.1⟩), hcoverage,
    D, hDheight, hDfix, hDforward, hDinverse, hDimage, K, hK, hKsub, hKid, hKiid⟩

theorem exists_ambient_isotopy_closing_arc_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ η : unitInterval → SphereTwo,
        ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - δ / 2) (η q.2)))).1
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ γ ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => γ (t, u)) ∧
          ∀ u, e (Φ (t - δ / 2) (η u)) 2 = c + s + t) ∧
        ∀ t₀ ∈ Ioo (0 : ℝ) δ,
        ∃ ε > 0, Icc (t₀ - ε) (t₀ + ε) ⊆ Ioo (0 : ℝ) δ ∧
          ∃ P : ℝ → Plane ≃ₘ[ℝ] Plane,
            ContDiff ℝ ∞ (fun q : ℝ × Plane => P q.1 q.2) ∧
            ContDiff ℝ ∞ (fun q : ℝ × Plane => (P q.1).symm q.2) ∧
            P t₀ = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞ ∧
            (∀ t ∈ Icc (-δ) δ, ∀ u, P t (γ (t₀, u)) = γ (t, u)) ∧
            (∃ V : Set (ℝ × ℝ), IsOpen V ∧
              saddleBandLevelCurve s t₀ σ '' Icc (-h) h ⊆ V ∧
              (∀ z ∈ V, z.1 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < σ * z.2) ∧
              (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ z ∈ V,
                0 < 1 + 2 * (1 - z.1 ^ 2)⁻¹ * (t - t₀) / z.2 ^ 2) ∧
              ∀ t ∈ Icc (t₀ - ε) (t₀ + ε), ∀ z ∈ V,
                P t (B z) = B (DifferentialGeometry.Analysis.ODE.saddleBandCurve z (t - t₀))) ∧
            (∀ t ∈ Icc (t₀ - ε) (t₀ + ε), P t '' C t₀ = C t) ∧
            ∃ S : Set Plane, IsCompact S ∧ ∀ t,
              EqOn (P t) id Sᶜ ∧ EqOn (P t).symm id Sᶜ := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      γ₀, η, hγ₀, hη, hηeq, hγ₀0, hγ₀1, hγrange, hηrange,
      Φ, hΦ, hΦi, hΦ0, T, hT, hδT, hTsh, ρ, hρ, N, hN, hηN, hheight, hNcircle,
      hsourcefamily, hplanefamily, hslices, hendpoints, hcoverage, hambient,
      hcompact, V, hV, hVe, htraceV⟩ :=
    exists_closing_arc_family_of_one_saddle he hnd hinj hone hconn B hU hzero hβ hs hgraph hβcrit hβindex
  refine ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
    η, hη, Φ, hΦ, hΦi, hΦ0, hplanefamily,
    (fun t ht => ⟨(hslices t ht).1, (hslices t ht).2.1⟩), ?_⟩
  intro t₀ ht₀
  obtain ⟨ε, hε, hεhalf, hendpoint⟩ := hendpoints
  let W : Set unitInterval := {u | (u : ℝ) < ε ∨ 1 - ε < (u : ℝ)}
  have hW : IsOpen W := (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)
  have hW0 : (0 : unitInterval) ∈ W := Or.inl (by simpa using hε)
  have hW1 : (1 : unitInterval) ∈ W := Or.inr (by change 1 - ε < 1; linarith)
  have hσsq : σ ^ 2 = 1 := by
    rcases hσ with hσ | hσ
    · rw [hσ]; norm_num
    · rw [mem_singleton_iff.mp hσ]; norm_num
  exact exists_ambient_isotopy_closing_arc_eqOn_saddle hplanefamily B hs.le hσsq hh1 ht₀
    (fun t ht => (hslices t ht).1) hW hW0 hW1
    (v := fun u => (B.symm (γ₀ u)).1)
    (fun u hu => ⟨(hendpoint u hu).1, fun t ht => ((hendpoint u hu).2.2 t ht).2⟩)
    (fun t ht => ⟨(hslices t ⟨by linarith [ht.1], ht.2⟩).2.2.1,
      (hslices t ⟨by linarith [ht.1], ht.2⟩).2.2.2.1⟩) hcoverage

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OneSaddleClosingArcFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapGraphNeighborhood.lean ======
section


open Set Manifold Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Analysis.ODE (quadraticLevelScaling)

namespace DifferentialGeometry.Topology.SphereSeparation

theorem eq_height_cap_vertex_of_image_connectedComponentIn_superlevel
    {E M : Type*} [NormedAddCommGroup E] [TopologicalSpace M]
    (e : M → E × ℝ) (A D : E × ℝ → E × ℝ) (hA : ∀ z, (A z).2 = z.2)
    {p : M} {c r : ℝ} (hc : (e p).2 = c)
    (hcap : e '' connectedComponentIn {x | c - r ^ 2 / 2 ≤ (e x).2} p =
      (fun y => A (y, c + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r)
    (hhi : ∃ ρ > r, ∀ t, c - r ^ 2 / 2 ≤ t →
      ∀ x ∈ ball (0 : E) ρ, D (x, t) = A (x, t)) :
    e p = D (0, c) := by
  have hp : p ∈ connectedComponentIn {x | c - r ^ 2 / 2 ≤ (e x).2} p :=
    mem_connectedComponentIn
      (by change c - r ^ 2 / 2 ≤ (e p).2; rw [hc]; nlinarith [sq_nonneg r])
  have hmem := hcap.subset (mem_image_of_mem e hp)
  have hvertex : e p = A (0, c) :=
    Function.eq_vertex_of_mem_image_quadratic_graph A hA (by norm_num : (-1 : ℝ) ≠ 0) hmem hc
  obtain ⟨y, hy, _⟩ := hmem
  obtain ⟨ρ, hrρ, hDA⟩ := hhi
  have hρ : 0 < ρ := ((norm_nonneg y).trans (mem_closedBall_zero_iff.mp hy)).trans_lt hrρ
  exact hvertex.trans (hDA c (by nlinarith [sq_nonneg r]) 0 (mem_ball_self hρ)).symm

theorem exists_cthickening_height_cap_graph_neighborhood
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) {a c d : ℝ} (had : a < d)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2}) :
    ∃ V : Set (E × ℝ), IsOpen V ∧
      D '' {z | a < z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2} ⊆ V ∧
      (∀ z ∈ V, (D.symm z).1 ∈ ball (0 : E) (Real.sqrt (2 * (c - a)))) ∧
      V ∩ range e = V ∩ D '' {z | z.2 = c - ‖z.1‖ ^ 2 / 2} ∧
      ∃ δ : ℝ, 0 < δ ∧
        cthickening δ (D '' {z | d ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ⊆ V := by
  let q : E → ℝ := fun y => c - ‖y‖ ^ 2 / 2
  let U : Set E := ball 0 (Real.sqrt (2 * (c - a)))
  let f := D.symm ∘ e
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  have hUiff (y : E) : y ∈ U ↔ a < q y := by
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg y)]
    dsimp [q]
    constructor <;> intro h <;> linarith
  have hf : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ f := he.diffeomorph_comp D.symm
  have hgraph : (fun y => (y, q y)) '' U ⊆ range f := by
    rintro z ⟨y, hy, rfl⟩
    have hmem := hcap.symm.subset (mem_image_of_mem D
      (show (y, q y) ∈ {z : E × ℝ | a ≤ z.2 ∧ z.2 = q z.1} from
        ⟨(hUiff y).mp hy |>.le, rfl⟩))
    obtain ⟨x, hx⟩ := hmem.2
    exact ⟨x, by simp only [f, Function.comp_def, hx, D.symm_apply_apply]⟩
  obtain ⟨V₀, hV₀, hgraphV₀, hV₀U, hV₀eq⟩ :=
    hf.exists_isOpen_inter_range_eq_graph isOpen_ball hq.contDiffOn hdim hgraph
  let C : Set (E × ℝ) := {z | a < z.2 ∧ z.2 < q z.1}
  have hC : IsOpen C := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd (hq.continuous.comp continuous_fst))
  have hCU : C ⊆ U ×ˢ univ := fun z hz => ⟨(hUiff z.1).mpr (hz.1.trans hz.2), mem_univ _⟩
  have hclear (z : E × ℝ) (hz : z ∈ C) : z ∉ range f := by
    rintro ⟨x, hx⟩
    have hex : e x = D z := by
      have hh := congrArg D hx
      simpa only [f, Function.comp_def, D.apply_symm_apply] using hh
    have hmem := hcap.subset
      ⟨mem_image_of_mem D (show z ∈ {w : E × ℝ | a ≤ w.2 ∧ w.2 ≤ q w.1} from
        ⟨hz.1.le, hz.2.le⟩), x, hex⟩
    obtain ⟨w, hw, hwz⟩ := hmem
    have hwz' := D.injective hwz
    subst w
    exact hz.2.ne hw.2
  have hWeq : (V₀ ∪ C) ∩ range f = (V₀ ∪ C) ∩ {z | z.2 = q z.1} := by
    ext z
    constructor
    · rintro ⟨hz | hz, hfz⟩
      · exact ⟨Or.inl hz, (hV₀eq.subset ⟨hz, hfz⟩).2⟩
      · exact (hclear z hz hfz).elim
    · rintro ⟨hz | hz, hqz⟩
      · exact ⟨Or.inl hz, (hV₀eq.symm.subset ⟨hz, hqz⟩).2⟩
      · exact (hz.2.ne hqz).elim
  have hcontains : {z : E × ℝ | a < z.2 ∧ z.2 ≤ q z.1} ⊆ V₀ ∪ C := by
    intro z hz
    rcases hz.2.eq_or_lt with hqz | hqz
    · exact Or.inl (hgraphV₀ ⟨z.1, (hUiff z.1).mpr (hz.1.trans_eq hqz),
        Prod.ext rfl hqz.symm⟩)
    · exact Or.inr ⟨hz.1, hqz⟩
  let V := D '' (V₀ ∪ C)
  have hV : IsOpen V := D.toHomeomorph.isOpenMap _ (hV₀.union hC)
  have hDsub : D '' {z | a < z.2 ∧ z.2 ≤ q z.1} ⊆ V := image_mono hcontains
  have hrange : D '' range f = range e := by
    rw [← range_comp]
    congr 1
    funext x
    exact D.apply_symm_apply (e x)
  have hVeq : V ∩ range e = V ∩ D '' {z | z.2 = q z.1} := by
    change (D '' (V₀ ∪ C)) ∩ range e = (D '' (V₀ ∪ C)) ∩ D '' _
    have hinj : Function.Injective (D : E × ℝ → E × ℝ) := D.injective
    rw [← hrange, ← image_inter hinj, hWeq, image_inter hinj]
  have hcompact : IsCompact {z : E × ℝ | d ≤ z.2 ∧ z.2 ≤ q z.1} := by
    have hclosed : IsClosed {z : E × ℝ | d ≤ z.2 ∧ z.2 ≤ q z.1} :=
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (hq.continuous.comp continuous_fst))
    apply IsCompact.of_isClosed_subset
      ((isCompact_closedBall (0 : E) (Real.sqrt (2 * (c - d)))).prod
        (isCompact_Icc (a := d) (b := c))) hclosed
    intro z hz
    have hqn : z.2 ≤ c - ‖z.1‖ ^ 2 / 2 := hz.2
    exact ⟨mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le (by linarith [hz.1])),
      hz.1, by linarith [sq_nonneg ‖z.1‖]⟩
  have hraised : {z : E × ℝ | d ≤ z.2 ∧ z.2 ≤ q z.1} ⊆
      {z | a < z.2 ∧ z.2 ≤ q z.1} := fun _ hz => ⟨had.trans_le hz.1, hz.2⟩
  obtain ⟨δ, hδ, hδV⟩ := (hcompact.image D.continuous).exists_cthickening_subset_open hV
    ((image_mono hraised).trans hDsub)
  refine ⟨V, hV, hDsub, ?_, hVeq, δ, hδ, hδV⟩
  rintro z ⟨w, hw, rfl⟩
  rw [D.symm_apply_apply]
  exact ((union_subset hV₀U hCU) hw).1

theorem image_connectedComponentIn_superlevel_eq_height_cap
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ z, (D z).2 = z.2)
    {a c d : ℝ} (had : a < d) (hdc : d ≤ c)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2})
    {p : M} (hp : e p = D (0, c)) :
    e '' connectedComponentIn {x | d ≤ (e x).2} p =
      D '' {z | d ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2} := by
  let q : E → ℝ := fun y => c - ‖y‖ ^ 2 / 2
  let X : Set (E × ℝ) := {z | d ≤ z.2 ∧ z.2 = q z.1}
  let K := e ⁻¹' (D '' X)
  let S := {x | d ≤ (e x).2}
  have hq : Continuous q := continuous_const.sub (continuous_norm.pow 2 |>.div_const 2)
  have hgraph : X = (fun y => (y, q y)) '' closedBall (0 : E) (Real.sqrt (2 * (c - d))) := by
    ext z
    constructor
    · intro hz
      refine ⟨z.1, mem_closedBall_zero_iff.mpr (Real.le_sqrt_of_sq_le ?_), ?_⟩
      · dsimp [X, q] at hz
        linarith
      · exact Prod.ext rfl hz.2.symm
    · rintro ⟨y, hy, rfl⟩
      have hy' : ‖y‖ ^ 2 ≤ 2 * (c - d) :=
        (Real.le_sqrt (norm_nonneg y) (by linarith : 0 ≤ 2 * (c - d))).mp
          (mem_closedBall_zero_iff.mp hy)
      exact ⟨by dsimp [q]; linarith, rfl⟩
  have hXcompact : IsCompact X := by
    rw [hgraph]
    exact (isCompact_closedBall (0 : E) (Real.sqrt (2 * (c - d)))).image
      (continuous_id.prodMk hq)
  have hXpre : IsPreconnected X := by
    rw [hgraph]
    exact (convex_closedBall (0 : E) _).isPreconnected.image _
      (continuous_id.prodMk hq).continuousOn
  have hXrange : D '' X ⊆ range e := by
    intro z hz
    have hz' : z ∈ D '' {z | a ≤ z.2 ∧ z.2 = q z.1} := by
      exact image_mono (show X ⊆ {z : E × ℝ | a ≤ z.2 ∧ z.2 = q z.1} from
        fun y hy => ⟨had.le.trans hy.1, hy.2⟩) hz
    exact (hcap.symm.subset hz').2
  have heK : e '' K = D '' X := by
    exact image_preimage_eq_of_subset hXrange
  have hKclosed : IsClosed K := (hXcompact.image D.continuous).isClosed.preimage he.contMDiff.continuous
  have hKpre : IsPreconnected K := he.isEmbedding.isInducing.isPreconnected_image.mp (by
    rw [heK]
    exact hXpre.image D D.continuous.continuousOn)
  have hpK : p ∈ K := by
    change e p ∈ D '' X
    rw [hp]
    exact mem_image_of_mem D ⟨hdc, by simp [q]⟩
  have hKS : K ⊆ S := by
    rintro x ⟨z, hz, hzx⟩
    change d ≤ (e x).2
    rw [← hzx, hD]
    exact hz.1
  obtain ⟨V, hV, hbodyV, _, hVeq, _⟩ :=
    exists_cthickening_height_cap_graph_neighborhood he hdim D had hcap
  have hKV : K = S ∩ e ⁻¹' V := by
    ext x
    constructor
    · intro hx
      refine ⟨hKS hx, ?_⟩
      obtain ⟨z, hz, hzx⟩ := hx
      exact hbodyV ⟨z, ⟨had.trans_le hz.1, hz.2.le⟩, hzx⟩
    · rintro ⟨hxS, hxV⟩
      have hm := (hVeq.subset ⟨hxV, mem_range_self x⟩).2
      obtain ⟨z, hz, hzx⟩ := hm
      refine ⟨z, ⟨?_, hz⟩, hzx⟩
      change d ≤ (e x).2 at hxS
      rwa [← hzx, hD] at hxS
  have hKclopen : IsClopen ((Subtype.val : S → M) ⁻¹' K) := by
    refine ⟨hKclosed.preimage continuous_subtype_val, ?_⟩
    have heq : (Subtype.val : S → M) ⁻¹' K = (fun x : S => e x) ⁻¹' V := by
      ext x
      simp only [mem_preimage, hKV, mem_inter_iff, x.property, true_and]
    rw [heq]
    exact hV.preimage (he.contMDiff.continuous.comp continuous_subtype_val)
  have hKcomp : K = connectedComponentIn S p := by
    apply Subset.antisymm (hKpre.subset_connectedComponentIn hpK hKS)
    rw [connectedComponentIn_eq_image (hKS hpK)]
    rintro x ⟨y, hy, rfl⟩
    exact hKclopen.connectedComponent_subset hpK hy
  rw [← hKcomp]
  exact heK

open DifferentialGeometry.Analysis.ODE in
theorem image_connectedComponentIn_superlevel_inter_level_eq_image_sphere
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ z, (D z).2 = z.2)
    {a b c d r : ℝ} (hr : 0 < r) (hb : b = c - r ^ 2 / 2)
    (had : a < d) (hdb : d ≤ b)
    (hcap : (D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2}) ∩ range e =
      D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2})
    {p : M} (hp : e p = D (0, c)) (G : E → E)
    (hlo : ∀ y, D (quadraticLevelScaling b c y d, d) = (G y, d)) :
    (fun x => (e x).1) ''
      (connectedComponentIn {x | d ≤ (e x).2} p ∩ {x | (e x).2 = d}) =
        G '' sphere 0 r := by
  have hbc : b < c := by rw [hb]; nlinarith [sq_pos_of_pos hr]
  have hdc : d < c := hdb.trans_lt hbc
  have hratio : 0 < (d - c) / (b - c) :=
    div_pos_of_neg_of_neg (sub_neg.mpr hdc) (sub_neg.mpr hbc)
  have hscaleSphere :
      (fun y : E => quadraticLevelScaling b c y d) '' sphere 0 r =
        sphere 0 (Real.sqrt (2 * (c - d))) := by
    rw [quadraticLevelScaling_image_sphere b c hratio r]
    congr 1
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hr.le) (Real.sqrt_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hratio.le, Real.sq_sqrt (by linarith : 0 ≤ 2 * (c - d)),
      div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hbc.ne), hb]
    ring
  have hcomponent := image_connectedComponentIn_superlevel_eq_height_cap
    he hdim D hD had hdc.le hcap hp
  apply Subset.antisymm
  · rintro z ⟨x, ⟨hx, hxd⟩, rfl⟩
    obtain ⟨w, ⟨_, hwq⟩, hw⟩ := hcomponent.subset (mem_image_of_mem e hx)
    have hwd : w.2 = d := (hD w).symm.trans ((congrArg Prod.snd hw).trans hxd)
    have hwSphere : w.1 ∈ sphere 0 (Real.sqrt (2 * (c - d))) := by
      rw [mem_sphere_zero_iff_norm]
      apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * (c - d))]
      rw [hwd] at hwq
      linarith
    obtain ⟨y, hy, hyscale⟩ := hscaleSphere.symm.subset hwSphere
    refine ⟨y, hy, ?_⟩
    have hweq : w = (quadraticLevelScaling b c y d, d) := Prod.ext hyscale.symm hwd
    rw [hweq, hlo] at hw
    exact congrArg Prod.fst hw
  · rintro z ⟨y, hy, rfl⟩
    have hwSphere := hscaleSphere.subset (mem_image_of_mem _ hy)
    have hwNorm : ‖quadraticLevelScaling b c y d‖ ^ 2 = 2 * (c - d) := by
      rw [mem_sphere_zero_iff_norm.mp hwSphere, Real.sq_sqrt (by linarith : 0 ≤ 2 * (c - d))]
    have hq : (quadraticLevelScaling b c y d, d) ∈
        {z : E × ℝ | d ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2} :=
      ⟨le_rfl, by dsimp only; linarith⟩
    obtain ⟨x, hx, hfx⟩ := hcomponent.symm.subset (mem_image_of_mem D hq)
    have heq : e x = (G y, d) := hfx.trans (hlo y)
    exact ⟨x, ⟨hx, congrArg Prod.snd heq⟩, congrArg Prod.fst heq⟩

theorem exists_isOpen_inter_range_eq_paraboloid_of_cylinder
    {E P H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ P H} [I.Boundaryless] [IsManifold I ∞ M]
    {e : M → E × ℝ} (he : IsSmoothEmbedding I 𝓘(ℝ, E × ℝ) ∞ e)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ P)
    (Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (G : E ≃ E) (ψ : ℝ ≃ ℝ)
    {a d b m r : ℝ} (hdb : d ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {A : Set E} (hA : IsClosed A)
    (hwall : (G '' sphere 0 r \ A) ×ˢ Ioo a d ⊆ range e) :
    ∃ W : Set (E × ℝ), IsOpen W ∧ Q '' ((G '' sphere 0 r \ A) ×ˢ Ioo a d) ⊆ W ∧
      W ∩ range (Q ∘ e) = W ∩ {z : E × ℝ | z.2 = m - ‖z.1‖ ^ 2 / 2} := by
  let q : E → ℝ := fun y => m - ‖y‖ ^ 2 / 2
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  let O : Set E := {y | ψ a < q y ∧ q y < ψ d ∧ (Q.symm (y, q y)).1 ∉ A}
  have hO : IsOpen O :=
    (isOpen_lt continuous_const hq.continuous).inter
      ((isOpen_lt hq.continuous continuous_const).inter
        (hA.isOpen_compl.preimage (Q.symm.continuous.comp (continuous_id.prodMk hq.continuous)).fst))
  have hψdb : ψ d ≤ b := by simpa only [hψb] using hψ.monotone hdb
  have himage := Diffeomorph.image_reference_cylinder Q G ψ hbm hr hrsq hψ hψb hQfull (j := a)
  have hQheight (z : E × ℝ) (hz : z.2 ≤ b) : (Q z).2 = ψ z.2 :=
    congrArg Prod.snd (hQfull z.2 hz z.1)
  have hgraphO : (fun y => (y, q y)) '' O ⊆ range (Q ∘ e) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hQz⟩ := himage.symm.subset
      (show (y, q y) ∈ {p : E × ℝ | ψ a ≤ p.2 ∧ p.2 ≤ b ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}
        from ⟨hy.1.le, hy.2.1.le.trans hψdb, rfl⟩)
    have htime : ψ z.2 = q y := (hQheight z hz.2.2).symm.trans (congrArg Prod.snd hQz)
    have hzA : z.1 ∉ A := by
      have hsymm : Q.symm (y, q y) = z := by rw [← hQz, Q.symm_apply_apply]
      rw [← hsymm]
      exact hy.2.2
    have hzt : z.2 ∈ Ioo a d := by
      constructor
      · exact hψ.lt_iff_lt.mp (by rw [htime]; exact hy.1)
      · exact hψ.lt_iff_lt.mp (by rw [htime]; exact hy.2.1)
    obtain ⟨x, hx⟩ := hwall ⟨⟨hz.1, hzA⟩, hzt⟩
    exact ⟨x, (congrArg Q hx).trans hQz⟩
  obtain ⟨W, hW, hgraphW, _, hWeq⟩ := (he.diffeomorph_comp Q).exists_isOpen_inter_range_eq_graph
    hO hq.contDiffOn hdim hgraphO
  refine ⟨W, hW, ?_, hWeq⟩
  rintro _ ⟨z, hz, rfl⟩
  have hlevel : (Q z).2 = q (Q z).1 :=
    (himage.subset ⟨z, ⟨hz.1.1, hz.2.1.le, hz.2.2.le.trans hdb⟩, rfl⟩).2.2
  apply hgraphW
  refine ⟨(Q z).1, ?_, Prod.ext rfl hlevel.symm⟩
  change ψ a < q (Q z).1 ∧ q (Q z).1 < ψ d ∧ (Q.symm ((Q z).1, q (Q z).1)).1 ∉ A
  rw [← hlevel]
  refine ⟨?_, ?_, ?_⟩
  · rw [hQheight z (hz.2.2.le.trans hdb)]
    exact hψ hz.2.1
  · rw [hQheight z (hz.2.2.le.trans hdb)]
    exact hψ hz.2.2
  · simpa only [Prod.eta, Q.symm_apply_apply] using hz.1.2


end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapGraphNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/LevelArcCollar.lean ======
section


open Set Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology

private theorem isLocalDiffeomorphAt_of_regular_level_columns
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {F : ℝ × ℝ → E} {f : E → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (hp : p ∈ U)
    {v : E} {c : ℝ} (hv : v ≠ 0) (hc : c ≠ 0)
    (hcol : fderiv ℝ F p (0, 1) = v)
    (hdf : (fderiv ℝ f (F p)).comp (fderiv ℝ F p) =
      c • ContinuousLinearMap.fst ℝ ℝ ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ F p := by
  let L := fderiv ℝ F p
  have hLi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro z hz
    have hz₁ : z.1 = 0 := by
      have he := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A z) hdf
      change fderiv ℝ f (F p) (L z) = c * z.1 at he
      rw [hz, map_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left hc
    have hz₂ : z.2 = 0 := by
      have he : L z = z.2 • v := by
        calc
          L z = L (z.2 • ((0, 1) : ℝ × ℝ)) := congrArg L (by ext <;> simp [hz₁])
          _ = z.2 • v := by rw [map_smul]; exact congrArg (fun w : E => z.2 • w) hcol
      rw [he] at hz
      exact (smul_eq_zero.mp hz).resolve_right hv
    exact Prod.ext hz₁ hz₂
  have hdim' : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ E := by
    rw [hdim, Module.finrank_prod]
    norm_num
  have hLs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hLi
  let A := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hLi) (LinearMap.range_eq_top.mpr hLs)
  exact Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv F
    hF.contMDiffOn hU p hp A ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt

private theorem isLocalDiffeomorphAt_level_parameter
    {E : Type*}
    {F : ℝ × ℝ → E} {f : E → ℝ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hU : IsOpen U) (hH : ContDiffOn ℝ ∞ (fun z => (f (F z), z.2)) U) (hp : p ∈ U)
    {c : ℝ} (hc : c ≠ 0)
    (hdf : fderiv ℝ (fun z => f (F z)) p = c • ContinuousLinearMap.fst ℝ ℝ ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => (f (F z), z.2)) p := by
  let A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc)).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)
  have hh := ((hH.contDiffAt (hU.mem_nhds hp)).fst.differentiableAt (by simp)).hasFDerivAt.prodMk
    (hasFDerivAt_snd (p := p))
  have hA : HasFDerivAt (fun z => (f (F z), z.2)) (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    apply hh.congr_fderiv
    rw [hdf]
    ext <;> simp [A, mul_comm]
  exact Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
    (fun z => (f (F z), z.2)) hH.contMDiffOn hU p hp A hA.hasMFDerivAt

private theorem exists_partialDiffeomorph_level_rectification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {f : E → ℝ} {β : ℝ → E} {a l r : ℝ}
    (hlr : l ≤ r) (hβinj : InjOn β (Icc l r))
    (hbase : ∀ u ∈ Icc l r, F (a, u) = β u)
    (hlevel : ∀ u ∈ Icc l r, f (β u) = a)
    {O : Set E} (hO : IsOpen O) (hβO : β '' Icc l r ⊆ O)
    (hF : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ F ({a} ×ˢ Icc l r))
    (hH : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p => (f (F p), p.2)) ({a} ×ˢ Icc l r))
    (χ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞)
    (hχ : ∀ p ∈ χ.source, f (χ p) = p.1)
    (hcorners : ∀ u ∈ ({l, r} : Set ℝ), (a, u) ∈ χ.source ∧
      F =ᶠ[𝓝 (a, u)] χ) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞,
      {a} ×ˢ Icc l r ⊆ D.source ∧ D.target ⊆ O ∧
      (∀ u ∈ Icc l r, D (a, u) = β u) ∧
      (∀ p ∈ D.source, f (D p) = p.1) ∧
      ∀ u ∈ ({l, r} : Set ℝ), (D : (ℝ × ℝ) → E) =ᶠ[𝓝 (a, u)] χ := by
  let K : Set (ℝ × ℝ) := {a} ×ˢ Icc l r
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  have hne : K.Nonempty := ⟨(a, l), rfl, le_rfl, hlr⟩
  have hFi : InjOn F K := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩ ⟨s, v⟩ ⟨hs, hv⟩ he
    have ht' : t = a := ht
    have hs' : s = a := hs
    subst t s
    rw [hbase u hu, hbase v hv] at he
    exact Prod.ext rfl (hβinj hu hv he)
  obtain ⟨C, hKC, hCF⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hF hK hne hFi
  have hHid : EqOn (fun p => (f (F p), p.2)) id K := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    have ht' : t = a := ht
    subst t
    change (f (F (a, u)), u) = (a, u)
    rw [hbase u hu, hlevel u hu]
  obtain ⟨A, hKA, hAH⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hH hK hne (by intro p hp q hq he; simpa only [hHid hp, hHid hq, id_eq] using he)
  have hAK (p : ℝ × ℝ) (hp : p ∈ K) : A p = p := (congrFun hAH p).trans (hHid hp)
  have hAiK (p : ℝ × ℝ) (hp : p ∈ K) : A.symm p = p := by
    have he : A.symm (A p) = p := A.left_inv (hKA hp)
    rw [hAK p hp] at he
    exact he
  let Ψ := A.symm.trans C
  have hKΨ : K ⊆ Ψ.source := by
    intro p hp
    refine ⟨?_, ?_⟩
    · rw [← hAK p hp]
      exact A.map_source (hKA hp)
    · change A.symm p ∈ C.source
      rw [hAiK p hp]
      exact hKC hp
  have hΨbase (u : ℝ) (hu : u ∈ Icc l r) : Ψ (a, u) = β u := by
    change C (A.symm (a, u)) = β u
    rw [hAiK (a, u) (show (a, u) ∈ K from ⟨rfl, hu⟩), hCF, hbase u hu]
  let W := Ψ.source ∩ Ψ ⁻¹' O
  have hW : IsOpen W := Ψ.contMDiffOn.continuousOn.isOpen_inter_preimage Ψ.open_source hO
  have hKW : K ⊆ W := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    have ht' : t = a := ht
    subst t
    exact ⟨hKΨ ⟨rfl, hu⟩, by change Ψ (a, u) ∈ O; rw [hΨbase u hu]; exact hβO ⟨u, hu, rfl⟩⟩
  obtain ⟨D, hDs, hDt, hDΨ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_injOn
    (f := Ψ) (U := W) (fun p => Ψ.isLocalDiffeomorphAt _ _ _ p.property.1) hW
    (hne.mono hKW) (Ψ.toPartialEquiv.injOn.mono inter_subset_left)
  refine ⟨D, hDs ▸ hKW, ?_, ?_, ?_, ?_⟩
  · rw [hDt]
    rintro y ⟨p, hp, rfl⟩
    exact hp.2
  · intro u hu
    rw [hDΨ]
    exact hΨbase u hu
  · intro p hp
    have hpW : p ∈ W := hDs ▸ hp
    have he := A.right_inv hpW.1.1
    rw [hAH] at he
    have he' := congrArg Prod.fst he
    change f (F (A.symm p)) = p.1 at he'
    rw [hDΨ]
    change f (C (A.symm p)) = p.1
    rwa [hCF]
  · intro u hu
    have hui : u ∈ Icc l r := by
      rcases mem_insert_iff.mp hu with rfl | hh
      · exact ⟨le_rfl, hlr⟩
      · have hh' : u = r := hh; subst u; exact ⟨hlr, le_rfl⟩
    have hpK : (a, u) ∈ K := ⟨rfl, hui⟩
    obtain ⟨hpχ, hgerm⟩ := hcorners u hu
    have hAid : (A : (ℝ × ℝ) → (ℝ × ℝ)) =ᶠ[𝓝 (a, u)] id := by
      filter_upwards [hgerm, χ.open_source.mem_nhds hpχ] with p hp hpχ'
      rw [hAH]
      exact Prod.ext (by simpa only [hp, id_eq] using hχ p hpχ') rfl
    have hpAt : (a, u) ∈ A.target := by
      rw [← hAK _ hpK]
      exact A.map_source (hKA hpK)
    have hcont := A.symm.contMDiffOn.continuousOn.continuousAt (A.open_target.mem_nhds hpAt)
    have ht : Tendsto A.symm (𝓝 (a, u)) (𝓝 (a, u)) := by
      simpa only [hAiK _ hpK] using hcont.tendsto
    have hAiid : (A.symm : (ℝ × ℝ) → (ℝ × ℝ)) =ᶠ[𝓝 (a, u)] id := by
      filter_upwards [hAid.comp_tendsto ht, A.open_target.mem_nhds hpAt] with p hp hpA
      exact hp.symm.trans (A.right_inv hpA)
    filter_upwards [hAiid, hgerm] with p hpA hpF
    rw [hDΨ]
    change C (A.symm p) = χ p
    rw [hpA, hCF]
    exact hpF


private theorem linear_form_eq_smul_fst
    (L : (ℝ × ℝ) →L[ℝ] ℝ) {c : ℝ} (hfst : L (1, 0) = c) (hsnd : L (0, 1) = 0) :
    L = c • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro z
  have he : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  calc
    L z = L (z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ)) := congrArg L he
    _ = c * z.1 := by rw [map_add, map_smul, map_smul, hfst, hsnd]; simp [mul_comm]
    _ = (c • ContinuousLinearMap.fst ℝ ℝ ℝ) z := rfl

private theorem exists_transverse_band_eq_corner_chart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {O : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {β : ℝ → E} {a l r : ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ u ∈ Icc l r, β u ∈ O)
    (hreg : ∀ u ∈ Icc l r, fderiv ℝ f (β u) ≠ 0)
    (hlevel : ∀ u ∈ Icc l r, (fun x => f (β x)) =ᶠ[𝓝 u] (fun _ => a))
    (χ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞)
    (hχ : ∀ p ∈ χ.source, f (χ p) = p.1)
    (hcorners : ∀ u ∈ ({l, r} : Set ℝ), (a, u) ∈ χ.source ∧
      β =ᶠ[𝓝 u] (fun x => χ (a, x))) :
    ∃ F : (ℝ × ℝ) → E, ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      {a} ×ˢ Icc l r ⊆ U ∧ ContDiffOn ℝ ∞ F U ∧
      (∀ u, F (a, u) = β u) ∧
      (∀ u ∈ Icc l r, fderiv ℝ F (a, u) (0, 1) = deriv β u) ∧
      (∀ u ∈ Icc l r, ∃ c : ℝ, 0 < c ∧
        (fderiv ℝ f (F (a, u))).comp (fderiv ℝ F (a, u)) =
          c • ContinuousLinearMap.fst ℝ ℝ ℝ) ∧
      ∀ u ∈ ({l, r} : Set ℝ), F =ᶠ[𝓝 (a, u)] χ := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let V : Set ℝ := interior {u | β u = χ (a, u)}
  have hVc : ({l, r} : Set ℝ) ⊆ V := by
    intro u hu
    exact mem_interior_iff_mem_nhds.mpr (hcorners u hu).2
  let C : Set (ℝ × ℝ) := (fun u => (a, u)) '' ({l, r} : Set ℝ)
  have hC : IsCompact C :=
    (isCompact_singleton.insert l).image (continuous_const.prodMk continuous_id)
  let W := χ.source ∩ Prod.snd ⁻¹' V
  have hW : IsOpen W := χ.open_source.inter (isOpen_interior.preimage continuous_snd)
  have hCW : C ⊆ W := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(hcorners u hu).1, hVc hu⟩
  obtain ⟨ρ, hρ, _, hρone, hρW, hρ01⟩ := Analysis.exists_bump_compact hC hW hCW
  let w : ℝ → E := fun u => gradient f (β u)
  let F₀ : (ℝ × ℝ) → E := fun p => β p.2 + (p.1 - a) • w p.2
  let F : (ℝ × ℝ) → E := fun p => (1 - ρ p) • F₀ p + ρ p • χ p
  let U : Set (ℝ × ℝ) := (fun p => β p.2) ⁻¹' O
  have hU : IsOpen U := hO.preimage (hβ.continuous.comp continuous_snd)
  have hKU : {a} ×ˢ Icc l r ⊆ U := fun p hp => hβO p.2 hp.2
  have hgrad : ContDiffOn ℝ ∞ (gradient f) O := by
    intro x hx
    exact (((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.contDiffAt).comp x
      ((hf.contDiffAt (hO.mem_nhds hx)).fderiv_right (by simp))).contDiffWithinAt
  have hw : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => w p.2) U :=
    hgrad.comp (hβ.comp contDiff_snd).contDiffOn (fun _ hp => hp)
  have hF₀ : ContDiffOn ℝ ∞ F₀ U := (hβ.comp contDiff_snd).contDiffOn.add
    ((contDiff_fst.sub contDiff_const).contDiffOn.smul hw)
  have hρχ : ContDiff ℝ ∞ (fun p => ρ p • χ p) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ tsupport ρ
    · exact hρ.contDiffAt.smul (χ.contMDiffOn.contDiffOn.contDiffAt
        (χ.open_source.mem_nhds (hρW hp).1))
    · apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hp] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
  have hF : ContDiffOn ℝ ∞ F U := ((contDiff_const.sub hρ).contDiffOn.smul hF₀).add hρχ.contDiffOn
  have hbase (u : ℝ) : F (a, u) = β u := by
    by_cases hz : ρ (a, u) = 0
    · simp only [F, F₀, hz, sub_zero, one_smul, zero_smul, add_zero, sub_self]
    · have he : β u = χ (a, u) :=
        (interior_subset : V ⊆ {u | β u = χ (a, u)}) (hρW (subset_tsupport ρ hz)).2
      simp only [F, F₀, sub_self, zero_smul, add_zero, ← he]
      rw [← add_smul]
      simp
  have hcolu (u : ℝ) (hu : u ∈ Icc l r) : fderiv ℝ F (a, u) (0, 1) = deriv β u := by
    have hd := ((hF.contDiffAt
      (hU.mem_nhds (hKU (show (a, u) ∈ {a} ×ˢ Icc l r from ⟨rfl, hu⟩)))).differentiableAt
        (by simp)).hasFDerivAt
    have he := hd.comp_hasDerivAt u ((hasDerivAt_const u a).prodMk (hasDerivAt_id u))
    have hfun : (fun x => F (a, x)) = β := funext hbase
    simpa only [Function.comp_def, hfun] using he.deriv.symm
  have hdfu (u : ℝ) (hu : u ∈ Icc l r) : fderiv ℝ f (β u) (deriv β u) = 0 := by
    have hd := ((hf.contDiffAt (hO.mem_nhds (hβO u hu))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt u
      (hβ.differentiable (by simp) u).hasDerivAt
    have he := hd.deriv
    dsimp only [Function.comp_def] at he
    rw [(hlevel u hu).deriv_eq, deriv_const] at he
    exact he.symm
  have hwdf (u : ℝ) : fderiv ℝ f (β u) (w u) = ‖w u‖ ^ 2 := by
    rw [← inner_gradient_left]
    exact real_inner_self_eq_norm_sq _
  have hwpos (u : ℝ) (hu : u ∈ Icc l r) : 0 < ‖w u‖ ^ 2 := by
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro hz
    apply hreg u hu
    have he := congrArg (InnerProductSpace.toDual ℝ E) hz
    simpa only [w, toDual_gradient, map_zero] using he
  refine ⟨F, U, hU, hKU, hF, hbase, hcolu, ?_, ?_⟩
  · intro u hu
    have hpU : (a, u) ∈ U := hKU (show (a, u) ∈ {a} ×ˢ Icc l r from ⟨rfl, hu⟩)
    have hdF := ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
    have hdtF := hdF.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a u))
    have hdfcolu : ((fderiv ℝ f (F (a, u))).comp (fderiv ℝ F (a, u))) (0, 1) = 0 := by
      change fderiv ℝ f (F (a, u)) (fderiv ℝ F (a, u) (0, 1)) = 0
      rw [hbase, hcolu u hu, hdfu u hu]
    by_cases hpρ : (a, u) ∈ tsupport ρ
    · have hpχ := (hρW hpρ).1
      have he : β u = χ (a, u) := (interior_subset : V ⊆ {u | β u = χ (a, u)}) (hρW hpρ).2
      have hχd := ((χ.contMDiffOn.contDiffOn.contDiffAt
        (χ.open_source.mem_nhds hpχ)).differentiableAt
        (by simp)).hasFDerivAt
      let v := fderiv ℝ χ (a, u) (1, 0)
      have hχt : HasDerivAt (fun t => χ (t, u)) v a :=
        hχd.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a u))
      have hρt := (hρ.differentiable (by simp) (a, u)).hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a u))
      have hF₀t : HasDerivAt (fun t => F₀ (t, u)) (w u) a := by
        simpa only [F₀, sub_self, one_smul, zero_add, Pi.add_def, id_eq] using
          (hasDerivAt_const a (β u)).add (((hasDerivAt_id a).sub_const a).smul_const (w u))
      have ht := ((hρt.const_sub 1).smul hF₀t).add (hρt.smul hχt)
      have ht' : HasDerivAt (fun t => F (t, u)) ((1 - ρ (a, u)) • w u + ρ (a, u) • v) a := by
        apply ht.congr_deriv
        simp only [F₀, sub_self, zero_smul, add_zero, ← he, Function.comp_def, id_eq]
        module
      have hχdf : fderiv ℝ f (β u) v = 1 := by
        have hfd := ((hf.contDiffAt (hO.mem_nhds (hβO u hu))).differentiableAt
          (by simp)).hasFDerivAt
        rw [he] at hfd
        have hh := hfd.comp_hasDerivAt a hχt
        have hlocal : (fun t => f (χ (t, u))) =ᶠ[𝓝 a] id := by
          have hn := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
            (χ.open_source.mem_nhds hpχ)
          filter_upwards [hn] with t ht
          exact hχ (t, u) ht
        have hd : deriv (fun t => f (χ (t, u))) a = fderiv ℝ f (χ (a, u)) v := hh.deriv
        have hr := hd.symm.trans hlocal.deriv_eq
        simpa only [deriv_id, ← he] using hr
      let c := (1 - ρ (a, u)) * ‖w u‖ ^ 2 + ρ (a, u)
      have hc : 0 < c := by
        have hb := hρ01 (mem_range_self (a, u))
        have hh := hwpos u hu
        dsimp only [c]
        nlinarith only [hb.1, hb.2, hh, mul_nonneg (sub_nonneg.mpr hb.2) hh.le]
      refine ⟨c, hc, linear_form_eq_smul_fst _ ?_ hdfcolu⟩
      change fderiv ℝ f (F (a, u)) (fderiv ℝ F (a, u) (1, 0)) = c
      rw [hbase, hdtF.unique ht', map_add, map_smul, map_smul, hwdf, hχdf]
      simp only [smul_eq_mul, mul_one, c]
    · have hgerm : F =ᶠ[𝓝 (a, u)] F₀ := by
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds hpρ] with p hp
        have hz := image_eq_zero_of_notMem_tsupport hp
        simp only [F, hz, sub_zero, one_smul, zero_smul, add_zero]
      have hdt : HasDerivAt (fun t => F₀ (t, u)) (w u) a := by
        simpa only [F₀, sub_self, one_smul, zero_add, Pi.add_def, id_eq] using
          (hasDerivAt_const a (β u)).add (((hasDerivAt_id a).sub_const a).smul_const (w u))
      have he : fderiv ℝ F (a, u) (1, 0) = w u :=
        hdtF.unique (hdt.congr_of_eventuallyEq
          (hgerm.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt.tendsto))
      refine ⟨‖w u‖ ^ 2, hwpos u hu, linear_form_eq_smul_fst _ ?_ hdfcolu⟩
      change fderiv ℝ f (F (a, u)) (fderiv ℝ F (a, u) (1, 0)) = ‖w u‖ ^ 2
      rw [hbase, he, hwdf]
  · intro u hu
    have hpC : (a, u) ∈ C := ⟨u, hu, rfl⟩
    have hgerm := hρone.filter_mono (nhds_le_nhdsSet hpC)
    filter_upwards [hgerm] with p hp
    simp only [F, hp, Pi.one_apply, sub_self, zero_smul, one_smul, zero_add]


theorem exists_partialDiffeomorph_regular_level_arc_eq_corner_chart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2)
    {f : E → ℝ} {O : Set E} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    {β : ℝ → E} {a l r : ℝ} (hlr : l < r) (hβ : ContDiff ℝ ∞ β)
    (hβd : ∀ u ∈ Icc l r, deriv β u ≠ 0) (hβinj : InjOn β (Icc l r))
    (hβO : ∀ u ∈ Icc l r, β u ∈ O)
    (hreg : ∀ u ∈ Icc l r, fderiv ℝ f (β u) ≠ 0)
    (hlevel : ∀ u ∈ Icc l r, f (β u) = a)
    (χ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞)
    (hχ : ∀ p ∈ χ.source, f (χ p) = p.1)
    (hcorners : ∀ u ∈ ({l, r} : Set ℝ), (a, u) ∈ χ.source ∧
      β =ᶠ[𝓝 u] (fun x => χ (a, x))) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞,
      {a} ×ˢ Icc l r ⊆ D.source ∧ D.target ⊆ O ∧
      (∀ u ∈ Icc l r, D (a, u) = β u) ∧
      (∀ p ∈ D.source, f (D p) = p.1) ∧
      ∀ u ∈ ({l, r} : Set ℝ), (D : (ℝ × ℝ) → E) =ᶠ[𝓝 (a, u)] χ := by
  have hlevelGerm (u : ℝ) (hu : u ∈ Icc l r) :
      (fun x => f (β x)) =ᶠ[𝓝 u] (fun _ => a) := by
    by_cases hend : u ∈ ({l, r} : Set ℝ)
    · obtain ⟨hc, hg⟩ := hcorners u hend
      have hn := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        (χ.open_source.mem_nhds hc)
      filter_upwards [hg, hn] with x hx hp
      rw [hx]
      exact hχ (a, x) hp
    · have hi : u ∈ Ioo l r := by
        simp only [mem_insert_iff, mem_singleton_iff, not_or] at hend
        exact ⟨lt_of_le_of_ne hu.1 (Ne.symm hend.1), lt_of_le_of_ne hu.2 hend.2⟩
      filter_upwards [isOpen_Ioo.mem_nhds hi] with x hx
      exact hlevel x (Ioo_subset_Icc_self hx)
  obtain ⟨F, U, hU, hKU, hF, hbase, hcol, hcoefficient, hgerm⟩ :=
    exists_transverse_band_eq_corner_chart hO hf hβ hβO hreg hlevelGerm χ hχ hcorners
  have hFlocal : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ F ({a} ×ˢ Icc l r) := by
    rintro ⟨⟨t, u⟩, ht, hu⟩
    have ht' : t = a := ht
    subst t
    obtain ⟨c, hc, hcf⟩ := hcoefficient u hu
    exact isLocalDiffeomorphAt_of_regular_level_columns hdim hU hF
      (hKU ⟨rfl, hu⟩) (hβd u hu) hc.ne' (hcol u hu) hcf
  let V := U ∩ F ⁻¹' O
  have hV : IsOpen V := hF.continuousOn.isOpen_inter_preimage hU hO
  have hKV : {a} ×ˢ Icc l r ⊆ V := by
    rintro ⟨t, u⟩ ⟨ht, hu⟩
    have ht' : t = a := ht
    subst t
    exact ⟨hKU ⟨rfl, hu⟩, by change F (a, u) ∈ O; rw [hbase]; exact hβO u hu⟩
  have hfF : ContDiffOn ℝ ∞ (fun p => f (F p)) V := hf.comp (hF.mono inter_subset_left)
    (fun _ hp => hp.2)
  have hHlocal : IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p => (f (F p), p.2)) ({a} ×ˢ Icc l r) := by
    rintro ⟨⟨t, u⟩, ht, hu⟩
    have ht' : t = a := ht
    subst t
    obtain ⟨c, hc, hcf⟩ := hcoefficient u hu
    have hdF := (hF.contDiffAt
      (hU.mem_nhds (hKU (show (a, u) ∈ {a} ×ˢ Icc l r from ⟨rfl, hu⟩)))).differentiableAt
        (by simp)
    have hfd := (hf.contDiffAt
      (hO.mem_nhds (show F (a, u) ∈ O by rw [hbase]; exact hβO u hu))).differentiableAt
        (by simp)
    have he : fderiv ℝ (fun p => f (F p)) (a, u) = c • ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hfd.hasFDerivAt.comp (a, u) hdF.hasFDerivAt).fderiv.trans hcf
    exact isLocalDiffeomorphAt_level_parameter hV (hfF.prodMk contDiffOn_snd)
      (hKV ⟨rfl, hu⟩) hc.ne' he
  exact exists_partialDiffeomorph_level_rectification hlr.le hβinj (fun u _ => hbase u)
    hlevel hO (by rintro y ⟨u, hu, rfl⟩; exact hβO u hu) hFlocal hHlocal χ hχ
    (fun u hu => ⟨(hcorners u hu).1, hgerm u hu⟩)


theorem exists_partialDiffeomorph_height_arc_eq_corner_chart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    {g : E → ℝ} {O : Set E} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    {β : ℝ → E} {ell a l r : ℝ} (hlr : l < r) (hβ : ContDiff ℝ ∞ β)
    (hβd : ∀ u ∈ Icc l r, deriv β u ≠ 0) (hβinj : InjOn β (Icc l r))
    (hβO : ∀ u ∈ Icc l r, β u ∈ O)
    (hbottom : ∀ u ∈ Icc l r, g (β u) = ψ (ell + a) ∧ fderiv ℝ g (β u) ≠ 0)
    (χ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞)
    (hχ : ∀ p ∈ χ.source, g (χ p) = ψ (ell + p.1))
    (hcorners : ∀ u ∈ ({l, r} : Set ℝ), (a, u) ∈ χ.source ∧
      β =ᶠ[𝓝 u] (fun x => χ (a, x))) :
    ∃ D : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (ℝ × ℝ) E ∞,
      {a} ×ˢ Icc l r ⊆ D.source ∧ D.target ⊆ O ∧
      (∀ u ∈ Icc l r, D (a, u) = β u) ∧
      (∀ p ∈ D.source, g (D p) = ψ (ell + p.1)) ∧
      ∀ u ∈ ({l, r} : Set ℝ), (D : (ℝ × ℝ) → E) =ᶠ[𝓝 (a, u)] χ := by
  let f : E → ℝ := fun x => ψ.symm (g x) - ell
  have hf : ContDiffOn ℝ ∞ f O := (ψ.symm.contDiff.comp_contDiffOn hg).sub contDiffOn_const
  have hlevel (u : ℝ) (hu : u ∈ Icc l r) : f (β u) = a := by
    simp only [f, (hbottom u hu).1, ψ.symm_apply_apply, add_sub_cancel_left]
  have hreg (u : ℝ) (hu : u ∈ Icc l r) : fderiv ℝ f (β u) ≠ 0 := by
    intro hz
    have hfd := (hf.contDiffAt (hO.mem_nhds (hβO u hu))).differentiableAt (by simp)
    have hd := (ψ.contDiff.differentiable (by simp) (f (β u) + ell)).hasFDerivAt.comp (β u)
      (hfd.hasFDerivAt.add_const ell)
    have he : (fun x => ψ (f x + ell)) = g := by
      funext x
      simp only [f, sub_add_cancel, ψ.apply_symm_apply]
    change HasFDerivAt (fun x => ψ (f x + ell))
      ((fderiv ℝ ψ (f (β u) + ell)).comp (fderiv ℝ f (β u))) (β u) at hd
    rw [he] at hd
    apply (hbottom u hu).2
    rw [hd.fderiv, hz, ContinuousLinearMap.comp_zero]
  have hχf (p : ℝ × ℝ) (hp : p ∈ χ.source) : f (χ p) = p.1 := by
    simp only [f, hχ p hp, ψ.symm_apply_apply, add_sub_cancel_left]
  obtain ⟨D, hDs, hDt, hDb, hDf, hDχ⟩ := exists_partialDiffeomorph_regular_level_arc_eq_corner_chart
    hdim hO hf hlr hβ hβd hβinj hβO hreg hlevel χ hχf hcorners
  refine ⟨D, hDs, hDt, hDb, ?_, hDχ⟩
  intro p hp
  have he := hDf p hp
  change ψ.symm (g (D p)) - ell = p.1 at he
  have he' : ψ.symm (g (D p)) = ell + p.1 := by linarith only [he]
  rw [← he', ψ.apply_symm_apply]

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Embedding/LevelArcCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/ArcGluing.lean ======
section


open Set Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology

private theorem exists_diffeomorph_realizing_scalar_germ
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : deriv f 0 ≠ 0) :
    ∃ D : ℝ ≃ₘ[ℝ] ℝ, (D : ℝ → ℝ) =ᶠ[𝓝 0] f := by
  let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv f 0) hd)
  have hA : HasFDerivAt f (A : ℝ →L[ℝ] ℝ) 0 := by
    have h : (A : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.toSpanSingleton ℝ (deriv f 0) := rfl
    rw [h]
    exact ((hf.differentiable (by simp)) 0).hasDerivAt.hasFDerivAt
  obtain ⟨J, hJ, _⟩ :=
    DifferentialGeometry.Analysis.exists_compact_diffeomorph_realizing_germ_up_to_derivative
    isOpen_univ (mem_univ 0) hf.contDiffOn A hA isOpen_univ (mem_univ (f 0))
  let D := (A.toDiffeomorph.trans (translateDiffeomorph (f 0))).trans J
  exact ⟨D, hJ⟩

private theorem contDiff_glue_curves_of_germ
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} {a : ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (heq : f =ᶠ[𝓝 a] g) :
    ContDiff ℝ ∞ (fun t => if t < a then f t else g t) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases lt_trichotomy t a with ht | rfl | ht
  · apply hf.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with u hu
    change u < a at hu
    simp only [ite_eq_left hu]
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [heq] with u hu
    split_ifs <;> first | assumption | rfl
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change a < u at hu
    simp only [ite_eq_right (not_lt.mpr hu.le)]

private theorem exists_contDiff_curve_attaching_ends
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f α₀ α₁ : ℝ → F} (hf : ContDiff ℝ ∞ f)
    (hα₀ : ContDiff ℝ ∞ α₀) (hα₁ : ContDiff ℝ ∞ α₁)
    (D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ)
    (h₀ : (fun t => α₀ (D₀ t)) =ᶠ[𝓝 0] f)
    (h₁ : (fun t => α₁ (D₁ t)) =ᶠ[𝓝 1] f) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧
      (∀ t ≤ 0, g t = α₀ (D₀ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, g t = f t) ∧
      (∀ t ≥ 1, g t = α₁ (D₁ t)) ∧
      g =ᶠ[𝓝 0] (fun t => α₀ (D₀ t)) ∧
      g =ᶠ[𝓝 1] (fun t => α₁ (D₁ t)) := by
  let l : ℝ → F := fun t => if t < 0 then α₀ (D₀ t) else f t
  have hl : ContDiff ℝ ∞ l := contDiff_glue_curves_of_germ
    (hα₀.comp D₀.contMDiff.contDiff) hf h₀
  have hl₁ : l =ᶠ[𝓝 (1 : ℝ)] f := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    change 0 < t at ht
    simp only [l, ite_eq_right (not_lt.mpr ht.le)]
  let g : ℝ → F := fun t => if t < 1 then l t else α₁ (D₁ t)
  have hg : ContDiff ℝ ∞ g := contDiff_glue_curves_of_germ hl
    (hα₁.comp D₁.contMDiff.contDiff) (hl₁.trans h₁.symm)
  refine ⟨g, hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht (by norm_num)
    dsimp only [g, l]
    rw [ite_eq_left ht1]
    rcases ht.eq_or_lt with rfl | ht
    · rw [ite_eq_right (lt_irrefl 0)]
      exact h₀.self_of_nhds.symm
    · rw [ite_eq_left ht]
  · intro t ht
    dsimp only [g, l]
    rw [ite_eq_right (not_lt.mpr ht.1)]
    split_ifs with ht1
    · rfl
    · have ht' : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst t
      exact h₁.self_of_nhds
  · intro t ht
    exact ite_eq_right (not_lt.mpr ht)
  · filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1), h₀] with t ht he
    change t < 1 at ht
    dsimp only [g, l]
    rw [ite_eq_left ht]
    split_ifs <;> first | rfl | exact he.symm
  · filter_upwards [hl₁, h₁] with t hl hf
    dsimp only [g]
    split_ifs <;> first | rfl | exact hl.trans hf.symm

private theorem deriv_ne_zero_of_regular_curve_coordinate
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f α : ℝ → F} {R : F → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hα : ContDiff ℝ ∞ α) (hR : ContDiff ℝ ∞ R)
    (hdf : deriv f a ≠ 0) (hcoord : f =ᶠ[𝓝 a] fun t => α (R (f t))) :
    deriv (fun t => R (f t)) a ≠ 0 := by
  intro hzero
  have hread : ContDiff ℝ ∞ (fun t => R (f t)) := hR.comp hf
  have hd := ((hα.differentiable (by simp)) (R (f a))).hasFDerivAt.comp_hasDerivAt a
    ((hread.differentiable (by simp)) a).hasDerivAt
  have hcomp : deriv (fun t => α (R (f t))) a = 0 := by
    change deriv (α ∘ fun t => R (f t)) a = 0
    rw [hd.deriv, hzero, map_zero]
  exact hdf (hcoord.deriv_eq.trans hcomp)

private theorem strictMono_diffeomorph_of_arc_attachment
    {F : Type*} {f α : ℝ → F} {a b : ℝ} (hab : a < b)
    (D : ℝ ≃ₘ[ℝ] ℝ) (hD₀ : D 0 = b)
    (hgerm : (fun t => α (D t)) =ᶠ[𝓝 0] f)
    (hmeet : ∀ v ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, α v = f t → t = 0) :
    StrictMono D := by
  rcases D.continuous.strictMono_of_inj D.injective with hm | hm
  · exact hm
  · have hDa : a < D 0 := hD₀ ▸ hab
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t < 1 ∧ a < D t ∧ α (D t) = f t := by
      filter_upwards [((show ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 from
        Iio_mem_nhds (by norm_num)).filter_mono inf_le_left),
        ((D.continuous.continuousAt.eventually (Ioi_mem_nhds hDa)).filter_mono inf_le_left),
        hgerm.filter_mono inf_le_left] with t ht hDt heq
      exact ⟨ht, hDt, heq⟩
    obtain ⟨t, ⟨ht1, hDt, heq⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    change 0 < t at ht0
    have hDb : D t < b := hD₀ ▸ hm ht0
    have ht := hmeet (D t) ⟨hDt.le, hDb.le⟩ t ⟨ht0.le, ht1.le⟩ heq
    exact (ht0.ne' ht).elim

private theorem strictAnti_diffeomorph_of_arc_attachment
    {F : Type*} {f α : ℝ → F} {a b : ℝ} (hab : a < b)
    (D : ℝ ≃ₘ[ℝ] ℝ) (hD₁ : D 1 = b)
    (hgerm : (fun t => α (D t)) =ᶠ[𝓝 1] f)
    (hmeet : ∀ v ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, α v = f t → t = 1) :
    StrictAnti D := by
  rcases D.continuous.strictMono_of_inj D.injective with hm | hm
  · have hDa : a < D 1 := hD₁ ▸ hab
    have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        0 < t ∧ a < D t ∧ α (D t) = f t := by
      filter_upwards [((show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from
        Ioi_mem_nhds (by norm_num)).filter_mono inf_le_left),
        ((D.continuous.continuousAt.eventually (Ioi_mem_nhds hDa)).filter_mono inf_le_left),
        hgerm.filter_mono inf_le_left] with t ht hDt heq
      exact ⟨ht, hDt, heq⟩
    obtain ⟨t, ⟨ht0, hDt, heq⟩, ht1⟩ := (hev.and self_mem_nhdsWithin).exists
    change t < 1 at ht1
    have hDb : D t < b := hD₁ ▸ hm ht1
    have ht := hmeet (D t) ⟨hDt.le, hDb.le⟩ t ⟨ht0.le, ht1.le⟩ heq
    exact (ht1.ne ht).elim
  · exact hm

private theorem deriv_ne_zero_of_smooth_left_inverse
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ → F} {R : F → ℝ} (hα : ContDiff ℝ ∞ α) (hR : ContDiff ℝ ∞ R)
    (hleft : Function.LeftInverse R α) (t : ℝ) : deriv α t ≠ 0 := by
  intro hzero
  have hd := ((hR.differentiable (by simp)) (α t)).hasFDerivAt.comp_hasDerivAt t
    ((hα.differentiable (by simp)) t).hasDerivAt
  have hid : HasDerivAt (R ∘ α) 1 t := by
    have he : R ∘ α = id := funext hleft
    rw [he]
    exact hasDerivAt_id t
  have he := hd.unique hid
  rw [hzero, map_zero] at he
  exact zero_ne_one he

theorem exists_smooth_arc_attaching_ends
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f α₀ α₁ : ℝ → F} {R₀ R₁ : F → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiff ℝ ∞ f) (hdf : ∀ t, deriv f t ≠ 0) (hfinj : InjOn f (Icc 0 1))
    (hα₀ : ContDiff ℝ ∞ α₀) (hα₁ : ContDiff ℝ ∞ α₁) (hR₀ : ContDiff ℝ ∞ R₀) (hR₁ : ContDiff ℝ ∞ R₁)
    (hleft₀ : Function.LeftInverse R₀ α₀) (hleft₁ : Function.LeftInverse R₁ α₁)
    (hf₀ : f 0 = α₀ b) (hf₁ : f 1 = α₁ b)
    (hgerm₀ : f =ᶠ[𝓝 0] fun t => α₀ (R₀ (f t)))
    (hgerm₁ : f =ᶠ[𝓝 1] fun t => α₁ (R₁ (f t)))
    (hmeet₀ : ∀ v ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, α₀ v = f t → t = 0)
    (hmeet₁ : ∀ v ∈ Icc a b, ∀ t ∈ Icc (0 : ℝ) 1, α₁ v = f t → t = 1)
    (hdisjoint : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, α₀ v ≠ α₁ w) :
    ∃ g : ℝ → F, ∃ u v : ℝ, u < 0 ∧ 1 < v ∧ ContDiff ℝ ∞ g ∧
      (∀ t, deriv g t ≠ 0) ∧ InjOn g (Icc u v) ∧ g u = α₀ a ∧ g v = α₁ a ∧
      g '' Icc u v = α₀ '' Icc a b ∪ f '' Icc 0 1 ∪ α₁ '' Icc a b ∧
      (∃ D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ, StrictMono D₀ ∧ StrictAnti D₁ ∧
        D₀ u = a ∧ D₁ v = a ∧
        g =ᶠ[𝓝 u] (fun t => α₀ (D₀ t)) ∧
        g =ᶠ[𝓝 v] (fun t => α₁ (D₁ t))) := by
  let read₀ : ℝ → ℝ := fun t => R₀ (f t)
  let read₁ : ℝ → ℝ := fun t => R₁ (f t)
  have hread₀ : ContDiff ℝ ∞ read₀ := hR₀.comp hf
  have hread₁ : ContDiff ℝ ∞ read₁ := hR₁.comp hf
  have hd₀ : deriv read₀ 0 ≠ 0 :=
    deriv_ne_zero_of_regular_curve_coordinate hf hα₀ hR₀ (hdf 0) hgerm₀
  have hd₁ : deriv read₁ 1 ≠ 0 :=
    deriv_ne_zero_of_regular_curve_coordinate hf hα₁ hR₁ (hdf 1) hgerm₁
  obtain ⟨D₀, hD₀⟩ := exists_diffeomorph_realizing_scalar_germ hread₀ hd₀
  have hreadshift : ContDiff ℝ ∞ (fun t : ℝ => read₁ (t + 1)) :=
    hread₁.comp (contDiff_id.add contDiff_const)
  have hreadshiftder : deriv (fun t : ℝ => read₁ (t + 1)) 0 = deriv read₁ 1 := by
    have hd := ((hread₁.differentiable (by simp)) ((0 : ℝ) + 1)).hasDerivAt.comp
      (h := fun t : ℝ => t + 1) (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const 1)
    simpa only [Function.comp_def, id_eq, zero_add, mul_one] using hd.deriv
  obtain ⟨D, hD⟩ := exists_diffeomorph_realizing_scalar_germ hreadshift
    (hreadshiftder ▸ hd₁)
  let D₁ := (translateDiffeomorph (-1 : ℝ)).trans D
  have hD₁ : (D₁ : ℝ → ℝ) =ᶠ[𝓝 1] read₁ := by
    have ht : Tendsto (fun t : ℝ => t - 1) (𝓝 1) (𝓝 0) := by
      have ht := (show Continuous (fun t : ℝ => t - 1) by fun_prop).tendsto 1
      simpa only [sub_self] using ht
    filter_upwards [hD.comp_tendsto ht] with t ht
    change D (t + -1) = read₁ t
    simpa only [Function.comp_apply, sub_add_cancel, sub_eq_add_neg, neg_add_cancel_right] using ht
  have hDb₀ : D₀ 0 = b := by rw [hD₀.self_of_nhds]; exact congrArg R₀ hf₀ |>.trans (hleft₀ b)
  have hDb₁ : D₁ 1 = b := by rw [hD₁.self_of_nhds]; exact congrArg R₁ hf₁ |>.trans (hleft₁ b)
  have h₀ : (fun t => α₀ (D₀ t)) =ᶠ[𝓝 0] f :=
    (hD₀.fun_comp α₀).trans hgerm₀.symm
  have h₁ : (fun t => α₁ (D₁ t)) =ᶠ[𝓝 1] f :=
    (hD₁.fun_comp α₁).trans hgerm₁.symm
  have hm₀ := strictMono_diffeomorph_of_arc_attachment hab D₀ hDb₀ h₀ hmeet₀
  have hm₁ := strictAnti_diffeomorph_of_arc_attachment hab D₁ hDb₁ h₁ hmeet₁
  obtain ⟨g, hg, hgL, hgM, hgR, hg₀, hg₁⟩ :=
    exists_contDiff_curve_attaching_ends hf hα₀ hα₁ D₀ D₁ h₀ h₁
  have hregL (t : ℝ) : deriv (fun t => α₀ (D₀ t)) t ≠ 0 := by
    apply deriv_ne_zero_of_smooth_left_inverse (hα₀.comp D₀.contMDiff.contDiff)
      (D₀.symm.contMDiff.contDiff.comp hR₀) (R := fun y => D₀.symm (R₀ y))
    intro t
    change D₀.symm (R₀ (α₀ (D₀ t))) = t
    rw [hleft₀, D₀.symm_apply_apply]
  have hregR (t : ℝ) : deriv (fun t => α₁ (D₁ t)) t ≠ 0 := by
    apply deriv_ne_zero_of_smooth_left_inverse (hα₁.comp D₁.contMDiff.contDiff)
      (D₁.symm.contMDiff.contDiff.comp hR₁) (R := fun y => D₁.symm (R₁ y))
    intro t
    change D₁.symm (R₁ (α₁ (D₁ t))) = t
    rw [hleft₁, D₁.symm_apply_apply]
  have hgreg (t : ℝ) : deriv g t ≠ 0 := by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have he : g =ᶠ[𝓝 t] fun s => α₀ (D₀ s) := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        exact hgL s (show s < 0 from hs).le
      rw [he.deriv_eq]
      exact hregL t
    · rw [hg₀.deriv_eq]
      exact hregL 0
    · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have he : g =ᶠ[𝓝 t] f := by
          filter_upwards [Ioo_mem_nhds ht ht1] with s hs
          exact hgM s ⟨hs.1.le, hs.2.le⟩
        rw [he.deriv_eq]
        exact hdf t
      · rw [hg₁.deriv_eq]
        exact hregR 1
      · have he : g =ᶠ[𝓝 t] fun s => α₁ (D₁ s) := by
          filter_upwards [Ioi_mem_nhds ht1] with s hs
          exact hgR s (show 1 < s from hs).le
        rw [he.deriv_eq]
        exact hregR t
  let u := D₀.symm a
  let v := D₁.symm a
  have huD : D₀ u = a := D₀.apply_symm_apply a
  have hvD : D₁ v = a := D₁.apply_symm_apply a
  have hu : u < 0 := hm₀.lt_iff_lt.mp (by rw [huD, hDb₀]; exact hab)
  have hv : 1 < v := hm₁.lt_iff_gt.mp (by rw [hvD, hDb₁]; exact hab)
  have hLmap {t : ℝ} (ht : t ∈ Icc u 0) : D₀ t ∈ Icc a b := by
    rw [← huD, ← hDb₀]
    exact ⟨hm₀.monotone ht.1, hm₀.monotone ht.2⟩
  have hRmap {t : ℝ} (ht : t ∈ Icc 1 v) : D₁ t ∈ Icc a b := by
    rw [← hvD, ← hDb₁]
    exact ⟨hm₁.antitone ht.2, hm₁.antitone ht.1⟩
  have hGL : InjOn g (Icc u 0) := by
    intro x hx y hy hxy
    rw [hgL x hx.2, hgL y hy.2] at hxy
    exact D₀.injective (hleft₀.injective hxy)
  have hGM : InjOn g (Icc 0 1) := by
    intro x hx y hy hxy
    exact hfinj hx hy ((hgM x hx).symm.trans (hxy.trans (hgM y hy)))
  have hGR : InjOn g (Icc 1 v) := by
    intro x hx y hy hxy
    rw [hgR x hx.1, hgR y hy.1] at hxy
    exact D₁.injective (hleft₁.injective hxy)
  have hLM {x y : ℝ} (hx : x ∈ Icc u 0) (hy : y ∈ Icc 0 1) (heq : g x = g y) : x = y := by
    have he : α₀ (D₀ x) = f y := (hgL x hx.2).symm.trans (heq.trans (hgM y hy))
    have hy₀ := hmeet₀ (D₀ x) (hLmap hx) y hy he
    subst y
    have hx₀ : D₀ x = D₀ 0 := by
      apply hleft₀.injective
      rw [hDb₀, ← hf₀]
      exact he
    exact D₀.injective hx₀
  have hMR {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 1 v) (heq : g x = g y) : x = y := by
    have he : α₁ (D₁ y) = f x := (hgR y hy.1).symm.trans (heq.symm.trans (hgM x hx))
    have hx₁ := hmeet₁ (D₁ y) (hRmap hy) x hx he
    subst x
    have hy₁ : D₁ y = D₁ 1 := by
      apply hleft₁.injective
      rw [hDb₁, ← hf₁]
      exact he
    exact (D₁.injective hy₁).symm
  have hLR {x y : ℝ} (hx : x ∈ Icc u 0) (hy : y ∈ Icc 1 v) : g x ≠ g y := by
    rw [hgL x hx.2, hgR y hy.1]
    exact hdisjoint (D₀ x) (hLmap hx) (D₁ y) (hRmap hy)
  have hi : InjOn g (Icc u v) := by
    intro x hx y hy hxy
    rcases le_or_gt x 0 with hx0 | hx0
    · rcases le_or_gt y 0 with hy0 | hy0
      · exact hGL ⟨hx.1, hx0⟩ ⟨hy.1, hy0⟩ hxy
      · rcases le_or_gt y 1 with hy1 | hy1
        · exact hLM ⟨hx.1, hx0⟩ ⟨hy0.le, hy1⟩ hxy
        · exact (hLR ⟨hx.1, hx0⟩ ⟨hy1.le, hy.2⟩ hxy).elim
    · rcases le_or_gt x 1 with hx1 | hx1
      · rcases le_or_gt y 0 with hy0 | hy0
        · exact (hLM ⟨hy.1, hy0⟩ ⟨hx0.le, hx1⟩ hxy.symm).symm
        · rcases le_or_gt y 1 with hy1 | hy1
          · exact hGM ⟨hx0.le, hx1⟩ ⟨hy0.le, hy1⟩ hxy
          · exact hMR ⟨hx0.le, hx1⟩ ⟨hy1.le, hy.2⟩ hxy
      · rcases le_or_gt y 0 with hy0 | hy0
        · exact (hLR ⟨hy.1, hy0⟩ ⟨hx1.le, hx.2⟩ hxy.symm).elim
        · rcases le_or_gt y 1 with hy1 | hy1
          · exact (hMR ⟨hy0.le, hy1⟩ ⟨hx1.le, hx.2⟩ hxy.symm).symm
          · exact hGR ⟨hx1.le, hx.2⟩ ⟨hy1.le, hy.2⟩ hxy
  have hleftimage : g '' Icc u 0 = α₀ '' Icc a b := by
    rw [image_congr (s := Icc u 0) (fun t ht => hgL t ht.2), ← image_image,
      D₀.continuous.continuousOn.image_Icc_of_monotoneOn hu.le (hm₀.monotone.monotoneOn _),
      huD, hDb₀]
  have hrightimage : g '' Icc 1 v = α₁ '' Icc a b := by
    rw [image_congr (s := Icc 1 v) (fun t ht => hgR t ht.1), ← image_image,
      D₁.continuous.continuousOn.image_Icc_of_antitoneOn hv.le (hm₁.antitone.antitoneOn _),
      hvD, hDb₁]
  refine ⟨g, u, v, hu, hv, hg, hgreg, hi, by rw [hgL u hu.le, huD],
    by rw [hgR v hv.le, hvD], ?_, D₀, D₁, hm₀, hm₁, huD, hvD, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hu.le (zero_le_one.trans hv.le),
      ← Icc_union_Icc_eq_Icc zero_le_one hv.le, image_union, image_union,
      hleftimage, hrightimage, image_congr hgM, union_assoc]
  · filter_upwards [Iio_mem_nhds hu] with t ht
    exact hgL t (show t < 0 from ht).le
  · filter_upwards [Ioi_mem_nhds hv] with t ht
    exact hgR t (show 1 < t from ht).le


private theorem deriv_neg_of_antitone_diffeomorph
    (D : ℝ ≃ₘ[ℝ] ℝ) (hD : Antitone D) (x : ℝ) : deriv D x < 0 := by
  have hd := D.contDiff.differentiable (by simp)
  have hi := D.symm.contDiff.differentiable (by simp)
  have he := ((hi (D x)).hasDerivAt.comp x (hd x).hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => (D.symm_apply_apply y).symm)
  have hn : deriv D x ≠ 0 := by
    intro h
    have hh := he.unique (hasDerivAt_id x)
    rw [h, mul_zero] at hh
    exact zero_ne_one hh
  exact lt_of_le_of_ne hD.deriv_nonpos hn

private theorem exists_increasing_affine_diffeomorph
    {a b u v : ℝ} (hab : a < b) (huv : u < v) :
    ∃ L : ℝ ≃ₘ[ℝ] ℝ, StrictMono L ∧ L a = u ∧ L b = v := by
  let c := (v - u) / (b - a)
  have hc : 0 < c := div_pos (sub_pos.mpr huv) (sub_pos.mpr hab)
  let A := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne')
  let L := A.toDiffeomorph.trans (DifferentialGeometry.Topology.translateDiffeomorph (u - c * a))
  have hL (x : ℝ) : L x = x * c + (u - c * a) := rfl
  refine ⟨L, fun x y hxy => by
      rw [hL, hL];
      have hh := mul_lt_mul_of_pos_right hxy hc;
      linarith only [hh],
    ?_, ?_⟩
  · rw [hL]; ring
  · rw [hL]
    dsimp only [c]
    field_simp [sub_ne_zero.mpr hab.ne']
    ring

theorem exists_smooth_arc_eq_endpoint_parameters
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g α₀ α₁ : ℝ → F} {f : ℝ → ℝ} {a b u v : ℝ} {V : Set ℝ}
    (hab : a < b) (huv : u < v) (hg : ContDiff ℝ ∞ g)
    (hgderiv : ∀ t, deriv g t ≠ 0) (hginj : InjOn g (Icc u v))
    (D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ) (hm₀ : StrictMono D₀) (hm₁ : StrictAnti D₁)
    (hV : IsOpen V) (haV : a ∈ V) (hbV : b ∈ V) (hf : ContDiffOn ℝ ∞ f V)
    (hfa : f a = D₀ u) (hfb : f b = D₁ v)
    (hd₀ : 0 < deriv f a) (hd₁ : deriv f b < 0)
    (hga : g =ᶠ[𝓝 u] (fun x => α₀ (D₀ x)))
    (hgb : g =ᶠ[𝓝 v] (fun x => α₁ (D₁ x))) :
    ∃ β : ℝ → F, ContDiff ℝ ∞ β ∧ (∀ t, deriv β t ≠ 0) ∧
      InjOn β (Icc a b) ∧ β '' Icc a b = g '' Icc u v ∧
      β =ᶠ[𝓝 a] (fun x => α₀ (f x)) ∧ β =ᶠ[𝓝 b] (fun x => α₁ (f x)) := by
  obtain ⟨L, hLmono, hLa, hLb⟩ := exists_increasing_affine_diffeomorph hab huv
  let f₀ : ℝ → ℝ := fun x => L.symm (D₀.symm (f x))
  let f₁ : ℝ → ℝ := fun x => L.symm (D₁.symm (f x))
  have hLmi : StrictMono L.symm := by
    intro x y hxy
    apply hLmono.lt_iff_lt.mp
    simpa only [L.apply_symm_apply] using hxy
  have hDmi : StrictMono D₀.symm := by
    intro x y hxy
    apply hm₀.lt_iff_lt.mp
    simpa only [D₀.apply_symm_apply] using hxy
  have hDai : StrictAnti D₁.symm := by
    intro x y hxy
    apply hm₁.lt_iff_gt.mp
    simpa only [D₁.apply_symm_apply] using hxy
  have hLf (x : ℝ) : 0 < deriv L.symm x :=
    DifferentialGeometry.Analysis.deriv_pos_of_monotone_left_inverse
      (L.symm.contDiff.differentiable (by simp))
      (L.contDiff.differentiable (by simp)) L.apply_symm_apply hLmi.monotone x
  have hD₀f (x : ℝ) : 0 < deriv D₀.symm x :=
    DifferentialGeometry.Analysis.deriv_pos_of_monotone_left_inverse
      (D₀.symm.contDiff.differentiable (by simp))
      (D₀.contDiff.differentiable (by simp)) D₀.apply_symm_apply hDmi.monotone x
  have hD₁f (x : ℝ) : deriv D₁.symm x < 0 :=
    deriv_neg_of_antitone_diffeomorph D₁.symm hDai.antitone x
  have hf₀ : ContDiffOn ℝ ∞ f₀ V := L.symm.contDiff.comp_contDiffOn
    (D₀.symm.contDiff.comp_contDiffOn hf)
  have hf₁ : ContDiffOn ℝ ∞ f₁ V := L.symm.contDiff.comp_contDiffOn
    (D₁.symm.contDiff.comp_contDiffOn hf)
  have he₀ : f₀ a = a := by simp only [f₀, hfa, D₀.symm_apply_apply, ← hLa, L.symm_apply_apply]
  have he₁ : f₁ b = b := by simp only [f₁, hfb, D₁.symm_apply_apply, ← hLb, L.symm_apply_apply]
  have hdf₀ : 0 < deriv f₀ a := by
    have hfda := ((hf.contDiffAt (hV.mem_nhds haV)).differentiableAt (by simp)).hasDerivAt
    have he := (((L.symm.contDiff.differentiable (by simp)) _).hasDerivAt.comp a
      (((D₀.symm.contDiff.differentiable (by simp)) _).hasDerivAt.comp a hfda)).deriv
    rw [show deriv f₀ a = _ from he]
    exact mul_pos (hLf _) (mul_pos (hD₀f _) hd₀)
  have hdf₁ : 0 < deriv f₁ b := by
    have hfdb := ((hf.contDiffAt (hV.mem_nhds hbV)).differentiableAt (by simp)).hasDerivAt
    have he := (((L.symm.contDiff.differentiable (by simp)) _).hasDerivAt.comp b
      (((D₁.symm.contDiff.differentiable (by simp)) _).hasDerivAt.comp b hfdb)).deriv
    rw [show deriv f₁ b = _ from he]
    exact mul_pos (hLf _) (mul_pos_of_neg_of_neg (hD₁f _) hd₁)
  obtain ⟨E, hEmono, hEa, hEb, hEI⟩ :=
    DifferentialGeometry.Analysis.exists_diffeomorph_eq_endpoint_germs hab
    hV haV hf₀ hV hbV hf₁ he₀ he₁ hdf₀ hdf₁
  let ρ := E.trans L
  have hρa : ρ a = u := by change L (E a) = u; rw [hEa.self_of_nhds, he₀, hLa]
  have hρb : ρ b = v := by change L (E b) = v; rw [hEb.self_of_nhds, he₁, hLb]
  have hρmono : StrictMono ρ := hLmono.comp hEmono
  have hρI : ρ '' Icc a b = Icc u v := by
    rw [ρ.continuous.continuousOn.image_Icc_of_monotoneOn hab.le
      (hρmono.monotone.monotoneOn _), hρa, hρb]
  let β : ℝ → F := fun x => g (ρ x)
  have hβ : ContDiff ℝ ∞ β := hg.comp ρ.contDiff
  refine ⟨β, hβ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hdρ : 0 < deriv ρ x := DifferentialGeometry.Analysis.deriv_pos_of_monotone_left_inverse
      (ρ.contDiff.differentiable (by simp)) (ρ.symm.contDiff.differentiable (by simp))
      ρ.symm_apply_apply hρmono.monotone x
    rw [show deriv β x = deriv ρ x • deriv g (ρ x) from
      ((hg.differentiable (by simp) _).hasDerivAt.scomp x
        (ρ.contDiff.differentiable (by simp) _).hasDerivAt).deriv]
    exact smul_ne_zero hdρ.ne' (hgderiv _)
  · exact hginj.comp ρ.injective.injOn (fun x hx => hρI ▸ mem_image_of_mem ρ hx)
  · exact (image_comp g ρ (Icc a b)).trans (congrArg (image g) hρI)
  · have ht : Tendsto ρ (𝓝 a) (𝓝 u) := hρa ▸ ρ.continuous.continuousAt.tendsto
    filter_upwards [hga.comp_tendsto ht, hEa] with x hx he
    change g (ρ x) = α₀ (f x)
    dsimp only [Function.comp_def] at hx
    rw [hx]
    change α₀ (D₀ (L (E x))) = _
    rw [he]
    simp only [f₀, L.apply_symm_apply, D₀.apply_symm_apply]
  · have ht : Tendsto ρ (𝓝 b) (𝓝 v) := hρb ▸ ρ.continuous.continuousAt.tendsto
    filter_upwards [hgb.comp_tendsto ht, hEb] with x hx he
    change g (ρ x) = α₁ (f x)
    dsimp only [Function.comp_def] at hx
    rw [hx]
    change α₁ (D₁ (L (E x))) = _
    rw [he]
    simp only [f₁, L.apply_symm_apply, D₁.apply_symm_apply]


end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Embedding/ArcGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SaddleCutoffRegion.lean ======
section


open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.ODE (saddleBandCurve saddleBandCurve_zero quadraticLevelScaling)
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

private noncomputable def lowerSaddleArm (s a τ σ v : ℝ) : ℝ × ℝ :=
  (τ * Real.sqrt ((v ^ 2 - 2 * a) / (v ^ 2 + 2 * s)), σ * v)

private theorem lowerSaddleArm_properties {s a τ σ : ℝ}
    (hs : 0 < s) (ha : a < 0) (hτ : τ ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    ContDiff ℝ ∞ (lowerSaddleArm s a τ σ) ∧
      Function.Injective (lowerSaddleArm s a τ σ) ∧
      ∀ v, 0 < τ * (lowerSaddleArm s a τ σ v).1 ∧
        σ * (lowerSaddleArm s a τ σ v).2 = v ∧
        (1 - (lowerSaddleArm s a τ σ v).1 ^ 2) *
          ((lowerSaddleArm s a τ σ v).2 ^ 2 + 2 * s) / 2 - s = a := by
  have hden (v : ℝ) : 0 < v ^ 2 + 2 * s := by positivity
  have hnum (v : ℝ) : 0 < v ^ 2 - 2 * a := by nlinarith [sq_nonneg v]
  have hrad (v : ℝ) : 0 < (v ^ 2 - 2 * a) / (v ^ 2 + 2 * s) :=
    div_pos (hnum v) (hden v)
  have hσne : σ ≠ 0 := by intro heq; rw [heq] at hσ; norm_num at hσ
  refine ⟨?_, ?_, ?_⟩
  · unfold lowerSaddleArm
    apply ContDiff.prodMk
    · exact contDiff_const.mul ((((contDiff_id.pow 2).sub contDiff_const).div
        ((contDiff_id.pow 2).add contDiff_const) (fun v => (hden v).ne')).sqrt
        (fun v => (hrad v).ne'))
    · fun_prop
  · intro v w heq
    have he := congrArg Prod.snd heq
    exact mul_left_cancel₀ hσne he
  · intro v
    have hroot := Real.sq_sqrt (hrad v).le
    refine ⟨?_, ?_, ?_⟩
    · change τ * (τ * Real.sqrt _) > 0
      rw [← mul_assoc, ← pow_two, hτ, one_mul]
      exact Real.sqrt_pos.mpr (hrad v)
    · change σ * (σ * v) = v
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
    · simp only [lowerSaddleArm, mul_pow, hτ, hσ, one_mul, hroot]
      field_simp [(hden v).ne']
      ring

private theorem lowerSaddleArm_width_iff {s a τ σ k v : ℝ}
    (hs : 0 < s) (ha : a < 0) (hτ : τ ^ 2 = 1) (hk : 0 ≤ k) (hk1 : k < 1) :
    |(lowerSaddleArm s a τ σ v).1| ≤ k ↔
      v ^ 2 ≤ 2 * (a + s * k ^ 2) / (1 - k ^ 2) := by
  have hden : 0 < v ^ 2 + 2 * s := by positivity
  have hnum : 0 < v ^ 2 - 2 * a := by nlinarith [sq_nonneg v]
  have hkden : 0 < 1 - k ^ 2 := by nlinarith
  have habsτ : |τ| = 1 := by
    rcases sq_eq_one_iff.mp hτ with rfl | rfl <;> norm_num
  simp only [lowerSaddleArm, abs_mul, habsτ, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.sqrt_le_iff, and_iff_right hk, div_le_iff₀ hden, le_div_iff₀ hkden]
  constructor <;> intro h <;> nlinarith

private theorem lowerSaddleArm_mem_half_band
    {s a j τ σ k v₀ v₁ v : ℝ} (hs : 0 < s) (ha : a < 0)
    (hτ : τ ^ 2 = 1) (hσ : σ ^ 2 = 1) (hk : 0 ≤ k) (hk1 : k < 1)
    (hv₀₁ : v₀ ≤ v₁)
    (hvk : v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2)) (haj : a ≤ j)
    (hv : v ∈ Icc (-v₀) v₁) :
    let z := lowerSaddleArm s a τ σ v
    |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j := by
  have hprops := (lowerSaddleArm_properties hs ha hτ hσ).2.2 v
  dsimp only
  refine ⟨?_, by simpa only [hprops.2.1] using hv.1, ?_, ?_⟩
  · apply (lowerSaddleArm_width_iff hs ha hτ hk hk1).mpr
    rw [← hvk]
    nlinarith [hv.1, hv.2]
  · exact hprops.2.2.ge
  · exact hprops.2.2.le.trans haj

private theorem lowerSaddleArm_right_endpoint {s a τ σ k v₁ : ℝ}
    (hs : 0 < s) (hk : 0 ≤ k) (hk1 : k < 1)
    (hvk : v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2)) :
    lowerSaddleArm s a τ σ v₁ = (τ * k, σ * v₁) := by
  have hden : v₁ ^ 2 + 2 * s ≠ 0 := ne_of_gt (by positivity)
  have hkden : 1 - k ^ 2 ≠ 0 := ne_of_gt (by nlinarith : 0 < 1 - k ^ 2)
  have hmul : v₁ ^ 2 * (1 - k ^ 2) = 2 * (a + s * k ^ 2) :=
    (eq_div_iff hkden).mp hvk
  have hratio : (v₁ ^ 2 - 2 * a) / (v₁ ^ 2 + 2 * s) = k ^ 2 := by
    apply (div_eq_iff hden).mpr
    nlinarith
  simp only [lowerSaddleArm, hratio, Real.sqrt_sq hk]

private theorem lower_saddle_boundary_parameters
    {s a j σ k v₀ : ℝ} (hs : 0 < s) (ha : a < 0) (hσ : σ ^ 2 = 1)
    (hk : 0 < k) (hk1 : k < 1) (hak : 0 < a + s * k ^ 2)
    (hv₀ : 0 < v₀) (hv₀j : v₀ ^ 2 / 2 < j)
    (hside : ∀ z : ℝ × ℝ, |z.1| ≤ k → -v₀ ≤ σ * z.2 →
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j →
      |z.1| = k → 0 < σ * z.2) :
    let v₁ := Real.sqrt (2 * (a + s * k ^ 2) / (1 - k ^ 2))
    let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    0 < v₁ ∧ v₀ < v₁ ∧ 0 < u₀ ∧ u₀ < k ∧
      v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2) ∧
      u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s) := by
  let v₁ := Real.sqrt (2 * (a + s * k ^ 2) / (1 - k ^ 2))
  let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
  have hkden : 0 < 1 - k ^ 2 := by nlinarith
  have hv₁ : 0 < v₁ := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hak) hkden)
  have hv₁sq : v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2) :=
    Real.sq_sqrt (div_pos (mul_pos (by norm_num) hak) hkden).le
  have hlevel : (1 - k ^ 2) * (v₁ ^ 2 + 2 * s) / 2 - s = a := by
    have hm := (eq_div_iff hkden.ne').mp hv₁sq
    nlinarith
  have hσmul (v : ℝ) : σ * (σ * v) = v := by rw [← mul_assoc, ← pow_two, hσ, one_mul]
  have hv₀₁ : v₀ < v₁ := by
    by_contra hn
    have hle : v₁ ≤ v₀ := le_of_not_gt hn
    have hpos := hside (k, -(σ * v₁)) (by simp only [abs_of_pos hk, le_refl])
      (by simp only [mul_neg, hσmul]; linarith)
      (by simp only [neg_sq, mul_pow, hσ, one_mul, hlevel, le_refl])
      (by simp only [neg_sq, mul_pow, hσ, one_mul, hlevel]; nlinarith)
      (by simp only [abs_of_pos hk])
    simp only [mul_neg, hσmul] at hpos
    linarith
  have hden : 0 < v₀ ^ 2 + 2 * s := by positivity
  have hnum : 0 < v₀ ^ 2 - 2 * a := by nlinarith [sq_nonneg v₀]
  have hu₀ : 0 < u₀ := Real.sqrt_pos.mpr (div_pos hnum hden)
  have hu₀sq : u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s) :=
    Real.sq_sqrt (div_pos hnum hden).le
  have hu₀k : u₀ < k := by
    have hmul := (eq_div_iff hden.ne').mp hu₀sq
    have hvk := (eq_div_iff hkden.ne').mp hv₁sq
    have hsq : v₀ ^ 2 < v₁ ^ 2 := by nlinarith
    have hprod := mul_pos hkden (sub_pos.mpr hsq)
    have hcomp : (u₀ ^ 2 - k ^ 2) * (v₀ ^ 2 + 2 * s) < 0 := by nlinarith
    by_contra hn
    have hh : 0 ≤ u₀ ^ 2 - k ^ 2 := by nlinarith [le_of_not_gt hn]
    exact (not_lt_of_ge (mul_nonneg hh hden.le)) hcomp
  exact ⟨hv₁, hv₀₁, hu₀, hu₀k, hv₁sq, hu₀sq⟩

private theorem negative_edge_mem_half_band
    {s a j σ k v₀ u₀ u : ℝ} (hs : 0 < s) (hσ : σ ^ 2 = 1)
    (hv₀j : v₀ ^ 2 / 2 ≤ j) (hu₀k : u₀ ≤ k)
    (hu₀sq : u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (hu : u ∈ Icc (-u₀) u₀) :
    let z : ℝ × ℝ := (u, -(σ * v₀))
    |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j := by
  have hden : 0 < v₀ ^ 2 + 2 * s := by positivity
  have hm := (eq_div_iff hden.ne').mp hu₀sq
  have husq : u ^ 2 ≤ u₀ ^ 2 := by nlinarith [hu.1, hu.2]
  have hmul := mul_le_mul_of_nonneg_right husq hden.le
  have hσmul : σ * (-(σ * v₀)) = -v₀ := by
    rw [mul_neg, ← mul_assoc, ← pow_two, hσ, one_mul]
  dsimp only
  refine ⟨(abs_le.mpr hu).trans hu₀k, hσmul.ge, ?_, ?_⟩
  · simp only [neg_sq, mul_pow, hσ, one_mul]
    nlinarith
  · simp only [neg_sq, mul_pow, hσ, one_mul]
    have hp := mul_nonneg (sq_nonneg u) hden.le
    nlinarith

private theorem isArcBetween_image_interval {P : (ℝ × ℝ) → Schoenflies.Plane}
    {f : ℝ → ℝ × ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn (P ∘ f) (Icc a b))
    (hinj : InjOn (P ∘ f) (Icc a b)) :
    Schoenflies.IsArcBetween (P '' (f '' Icc a b)) (P (f a)) (P (f b)) := by
  have hmap : MapsTo (Schoenflies.reparam a b) (Icc (0 : ℝ) 1) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using (Schoenflies.mapsTo_reparam (a := a) (b := b))
  refine ⟨Schoenflies.subarc (P ∘ f) a b,
    hcont.comp Schoenflies.continuous_reparam.continuousOn hmap,
    Schoenflies.injOn_subarc (by simpa only [uIcc_of_le hab.le] using hinj) hab.ne, ?_,
    Schoenflies.subarc_zero, Schoenflies.subarc_one⟩
  rw [Schoenflies.subarc_image, uIcc_of_le hab.le, image_comp]

private theorem isCutPair_lower_saddle_boundary
    (P : (ℝ × ℝ) → Schoenflies.Plane) (hP : Continuous P)
    {s a j σ k v₀ v₁ u₀ : ℝ}
    (hs : 0 < s) (ha : a < 0) (hσ : σ ^ 2 = 1)
    (hk : 0 < k) (hk1 : k < 1) (hv₀ : 0 < v₀) (hv₀₁ : v₀ < v₁)
    (hv₀j : v₀ ^ 2 / 2 ≤ j) (hu₀ : 0 < u₀) (hu₀k : u₀ < k)
    (hv₁sq : v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2))
    (hu₀def : u₀ = Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s)))
    (hu₀sq : u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (hinj : InjOn P {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j})
    {C : Set Schoenflies.Plane}
    (hC : Schoenflies.IsArcBetween C (P (-k, σ * v₁)) (P (k, σ * v₁)))
    (hcontact : ∀ z : ℝ × ℝ, |z.1| ≤ k → -v₀ ≤ σ * z.2 →
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j →
      P z ∈ C → z = (-k, σ * v₁) ∨ z = (k, σ * v₁)) :
    let N := P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀)
    let Bottom := ((P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁)) ∪ C ∪
          (P '' (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁)))
    Schoenflies.IsCutPair (N ∪ Bottom) (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀))) N Bottom := by
  let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
    a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
  have haj : a ≤ j := by nlinarith [sq_nonneg v₀]
  have hτleft : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hτright : (1 : ℝ) ^ 2 = 1 := by norm_num
  have harm (τ : ℝ) (hτ : τ ^ 2 = 1) (v : ℝ) (hv : v ∈ Icc (-v₀) v₁) :
      lowerSaddleArm s a τ σ v ∈ R :=
    lowerSaddleArm_mem_half_band hs ha hτ hσ hk.le hk1 hv₀₁.le hv₁sq haj hv
  have hedge (u : ℝ) (hu : u ∈ Icc (-u₀) u₀) : (u, -(σ * v₀)) ∈ R :=
    negative_edge_mem_half_band hs hσ hv₀j hu₀k.le hu₀sq hu
  have hbottom (τ : ℝ) : lowerSaddleArm s a τ σ (-v₀) = (τ * u₀, -(σ * v₀)) := by
    simp only [lowerSaddleArm, neg_sq, mul_neg, hu₀def]
  have htop (τ : ℝ) : lowerSaddleArm s a τ σ v₁ = (τ * k, σ * v₁) :=
    lowerSaddleArm_right_endpoint hs hk.le hk1 hv₁sq
  have hArc (τ : ℝ) (hτ : τ ^ 2 = 1) :
      Schoenflies.IsArcBetween (P '' (lowerSaddleArm s a τ σ '' Icc (-v₀) v₁))
        (P (τ * u₀, -(σ * v₀))) (P (τ * k, σ * v₁)) := by
    have hp := lowerSaddleArm_properties hs ha hτ hσ
    have hh := isArcBetween_image_interval (show -v₀ < v₁ by linarith)
      (hP.comp hp.1.continuous).continuousOn
      (fun v hv w hw heq => hp.2.1 (hinj (harm τ hτ v hv) (harm τ hτ w hw) heq))
    simpa only [hbottom, htop] using hh
  have hL := hArc (-1) hτleft
  have hR := hArc 1 hτright
  simp only [neg_one_mul, one_mul] at hL hR
  have hN : Schoenflies.IsArcBetween
      (P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀))
      (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀))) :=
    isArcBetween_image_interval (by linarith)
      (hP.comp (by fun_prop)).continuousOn
      (fun u hu v hv heq => congrArg Prod.fst (hinj (hedge u hu) (hedge v hv) heq))
  have hmeetLC : ∀ x ∈ P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁),
      x ∈ C → x = P (-k, σ * v₁) := by
    rintro x ⟨z, ⟨v, hv, rfl⟩, rfl⟩ hxC
    have hz := harm (-1) hτleft v hv
    rcases hcontact _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hxC with heq | heq
    · exact congrArg P heq
    · have hsign := (lowerSaddleArm_properties hs ha hτleft hσ).2.2 v |>.1
      rw [heq] at hsign
      norm_num at hsign
      linarith
  have hLC := hL.concatenate hC hmeetLC
  have hmeetRLC : ∀ x ∈ (P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁)) ∪ C,
      x ∈ P '' (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁) → x = P (k, σ * v₁) := by
    rintro x hx ⟨z, ⟨v, hv, rfl⟩, rfl⟩
    have hz := harm 1 hτright v hv
    rcases hx with ⟨w, ⟨u, hu, rfl⟩, heq⟩ | hxC
    · have hzw := hinj (harm (-1) hτleft u hu) hz heq
      have hneg := (lowerSaddleArm_properties hs ha hτleft hσ).2.2 u |>.1
      have hpos := (lowerSaddleArm_properties hs ha hτright hσ).2.2 v |>.1
      rw [hzw] at hneg
      norm_num at hneg hpos
      linarith
    · rcases hcontact _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hxC with heq | heq
      · have hsign := (lowerSaddleArm_properties hs ha hτright hσ).2.2 v |>.1
        rw [heq] at hsign
        norm_num at hsign
        linarith
      · exact congrArg P heq
  have hB := hLC.concatenate hR.reverse hmeetRLC
  have hmeet : ∀ x ∈ P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀),
      x ∈ (P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁)) ∪ C ∪
        (P '' (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁)) →
      x = P (-u₀, -(σ * v₀)) ∨ x = P (u₀, -(σ * v₀)) := by
    rintro x ⟨z, ⟨u, hu, rfl⟩, rfl⟩ hx
    have hz := hedge u hu
    have hnotC : P (u, -(σ * v₀)) ∉ C := by
      intro hxC
      rcases hcontact _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hxC with heq | heq <;>
        have he := congrArg Prod.fst heq <;> dsimp only at he <;> linarith [hu.1, hu.2]
    have hσne : σ ≠ 0 := by intro heq; rw [heq] at hσ; norm_num at hσ
    have hmeetArm (τ : ℝ) (hτ : τ ^ 2 = 1)
        (hxA : P (u, -(σ * v₀)) ∈ P '' (lowerSaddleArm s a τ σ '' Icc (-v₀) v₁)) :
        (u, -(σ * v₀)) = (τ * u₀, -(σ * v₀)) := by
      obtain ⟨z, ⟨v, hv, rfl⟩, heq⟩ := hxA
      have hp := hinj (harm τ hτ v hv) hz heq
      have hv' : v = -v₀ := by
        have he := congrArg Prod.snd hp
        change σ * v = -(σ * v₀) at he
        rw [← mul_neg] at he
        exact mul_left_cancel₀ hσne he
      rw [hv', hbottom] at hp
      exact hp.symm
    rcases hx with (hxL | hxC) | hxR
    · exact Or.inl (congrArg P (by simpa only [neg_one_mul] using hmeetArm (-1) hτleft hxL))
    · exact (hnotC hxC).elim
    · exact Or.inr (congrArg P (by simpa only [one_mul] using hmeetArm 1 hτright hxR))
  refine ⟨hN, hB, rfl, ?_⟩
  apply Subset.antisymm
  · intro x hx
    exact (hmeet x hx.1 hx.2).elim (fun h => Or.inl h) (fun h => Or.inr h)
  · rintro x (rfl | hx)
    · exact ⟨hN.left_mem, hB.left_mem⟩
    · obtain rfl := mem_singleton_iff.mp hx
      exact ⟨hN.right_mem, hB.right_mem⟩


private theorem isArcBetween_reference_circle_compl_selected
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s t₀ σ k r : ℝ} (hs : 0 ≤ s) (ht₀ : 0 < t₀) (hk : 0 < k) (hk1 : k < 1)
    (hr : 0 < r)
    (hcurve : B '' (saddleBandLevelCurve s t₀ σ '' Icc (-k) k) ⊆ G '' Metric.sphere 0 r) :
    Schoenflies.IsArcBetween
      (G '' Metric.sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-k) k))
      (B (saddleBandLevelCurve s t₀ σ (-k))) (B (saddleBandLevelCurve s t₀ σ k)) := by
  let A := B '' (saddleBandLevelCurve s t₀ σ '' Icc (-k) k)
  let p := B (saddleBandLevelCurve s t₀ σ (-k))
  let q := B (saddleBandLevelCurve s t₀ σ k)
  have hA : Schoenflies.IsArcBetween A p q :=
    PlanarJordan.isArcBetween_image_saddleBandLevelCurve B.continuous B.injective hs ht₀ hk hk1
  have hpq : p ≠ q := by
    intro heq
    have h := congrArg Prod.fst (B.injective heq)
    change -k = k at h
    linarith
  obtain ⟨A₀, A₁, hcut⟩ := Schoenflies.exists_isCutPair
    (PlanarJordan.isJordanCurve_image_sphere G.toHomeomorph 0 hr)
    (hcurve hA.left_mem) (hcurve hA.right_mem) hpq
  have hpair : ∃ D, Schoenflies.IsCutPair (G '' Metric.sphere 0 r) p q A D := by
    rcases hA.eq_fst_or_eq_snd_of_subset hcurve hcut with heq | heq
    · exact ⟨A₁, heq.symm ▸ hcut⟩
    · exact ⟨A₀, heq.symm ▸ hcut.symm⟩
  obtain ⟨D, hD⟩ := hpair
  have hopen : B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-k) k) = A \ {p, q} := by
    ext y
    constructor
    · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, rfl⟩, ?_⟩
      rintro (heq | heq)
      · have h := congrArg Prod.fst (B.injective heq)
        exact hu.1.ne' h
      · have h := congrArg Prod.fst (B.injective (mem_singleton_iff.mp heq))
        exact hu.2.ne h
    · rintro ⟨⟨z, ⟨u, hu, rfl⟩, rfl⟩, hn⟩
      refine ⟨_, ⟨u, ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · apply lt_of_le_of_ne hu.1
        intro heq
        apply hn
        exact Or.inl (by rw [← heq])
      · apply lt_of_le_of_ne hu.2
        intro heq
        apply hn
        exact Or.inr (by rw [heq]; rfl)
  have heq : G '' Metric.sphere 0 r \ (A \ {p, q}) = D := by
    ext y
    constructor
    · rintro ⟨hy, hn⟩
      rcases hD.union_eq.symm ▸ hy with hA | hB
      · have hpq' : y ∈ ({p, q} : Set Schoenflies.Plane) := by
          by_contra hnot
          exact hn ⟨hA, hnot⟩
        rcases hpq' with rfl | hpq'
        · exact hD.snd.left_mem
        · exact (mem_singleton_iff.mp hpq') ▸ hD.snd.right_mem
      · exact hB
    · intro hy
      refine ⟨hD.snd_subset hy, ?_⟩
      rintro ⟨hA, hn⟩
      exact hn (hD.inter_eq ▸ ⟨hA, hy⟩)
  rw [hopen, heq]
  exact hD.snd

private theorem isCutPair_cutoff_lower_boundary
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (θ : ℝ × ℝ → ℝ)
    {s a j ℓ t₀ δ σ h k ρ r v₀ : ℝ}
    (hs : 0 < s) (ha : a < 0) (ht₀ : 0 < t₀) (ht₀δ : t₀ < δ)
    (hσ : σ ^ 2 = 1) (hk : 0 < k) (hkh : k < h) (hh1 : h < 1)
    (hak : 0 < a + s * k ^ 2) (hr : 0 < r) (hv₀ : 0 < v₀)
    (hv₀j : v₀ ^ 2 / 2 < j) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hθ : ∀ t u, k ≤ |u| → θ (t, u) = 1)
    (hcurve : B '' (saddleBandLevelCurve s t₀ σ '' Icc (-k) k) ⊆ G '' sphere 0 r)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ b < t₀, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + b}) ⊆
          (G '' closedBall 0 r)ᶜ) :
    let q : (ℝ × ℝ) → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-k) k)
    let S := ((fun z => ((T (B z, ℓ + q z)).1, q z)) '' R) ∪ C ×ˢ Icc a j
    let P : (ℝ × ℝ) → Schoenflies.Plane := fun z => (Q (T (B z, ℓ + q z))).1
    let v₁ := Real.sqrt (2 * (a + s * k ^ 2) / (1 - k ^ 2))
    let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (∀ z ∈ R, |z.1| = k → 0 < σ * z.2) →
    (∀ z ∈ R, T (B z, ℓ + q z) =
      (B (saddleBandCurve z (θ (q z, z.1) * (t₀ - q z))), ℓ + q z)) →
    (∀ z ∈ R, -v₀ ≤ σ * (B.symm (T (B z, ℓ + q z)).1).2) →
    (∀ z ∈ R, (1 - (B.symm (T (B z, ℓ + q z)).1).1 ^ 2) *
      ((B.symm (T (B z, ℓ + q z)).1).2 ^ 2 + 2 * s) / 2 ≤ s + t₀) →
    InjOn (fun p : Schoenflies.Plane × ℝ => (Q (p.1, ℓ + p.2)).1) S →
    let N := P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀)
    let Bottom := ((P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁)) ∪
          ((fun y => (Q (y, ℓ + a)).1) '' C) ∪
          (P '' (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁)))
    Schoenflies.IsCutPair (N ∪ Bottom) (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀))) N Bottom := by
  intro q R C S P v₁ u₀ hside hmodel hbottom henergy hproj
  have hk1 : k < 1 := hkh.trans hh1
  have haj : a ≤ j := by nlinarith [sq_nonneg v₀]
  have hparams := lower_saddle_boundary_parameters hs ha hσ hk hk1 hak hv₀ hv₀j
    (fun z hz hv ha hj heq => hside z ⟨hz, hv, ha, hj⟩ heq)
  change 0 < v₁ ∧ v₀ < v₁ ∧ 0 < u₀ ∧ u₀ < k ∧
    v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2) ∧
      u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s) at hparams
  obtain ⟨hv₁, hv₀₁, hu₀, hu₀k, hv₁sq, hu₀sq⟩ := hparams
  let f : (ℝ × ℝ) → Schoenflies.Plane × ℝ := fun z => ((T (B z, ℓ + q z)).1, q z)
  let H : Schoenflies.Plane → Schoenflies.Plane := fun y => (Q (y, ℓ + a)).1
  have hfS {z : ℝ × ℝ} (hz : z ∈ R) : f z ∈ S := Or.inl ⟨z, hz, rfl⟩
  have hcS {y : Schoenflies.Plane} (hy : y ∈ C) : (y, a) ∈ S :=
    Or.inr ⟨hy, le_rfl, haj⟩
  have hheight {z : ℝ × ℝ} (hz : z ∈ R) : (T (B z, ℓ + q z)).2 = ℓ + q z := by
    rw [hmodel z hz]
  have hP {z : ℝ × ℝ} (hz : z ∈ R) : P z = (Q ((f z).1, ℓ + (f z).2)).1 := by
    apply congrArg (fun p : Schoenflies.Plane × ℝ => (Q p).1)
    exact Prod.ext rfl (hheight hz)
  have hinj : InjOn P R := by
    intro z hz w hw heq
    have hf := hproj (hfS hz) (hfS hw) ((hP hz).symm.trans (heq.trans (hP hw)))
    have ht : T (B z, ℓ + q z) = T (B w, ℓ + q w) := by
      apply Prod.ext
      · change (f z).1 = (f w).1
        exact congrArg Prod.fst hf
      · rw [hheight hz, hheight hw]
        exact congrArg (fun x : ℝ => ℓ + x) (congrArg Prod.snd hf)
    exact B.injective (congrArg Prod.fst (T.injective ht))
  have hHinj : InjOn H C := by
    intro y hy z hz heq
    exact congrArg Prod.fst (hproj (hcS hy) (hcS hz) heq)
  have hH : Continuous H := (Q.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have hC := isArcBetween_reference_circle_compl_selected B G hs.le ht₀ hk hk1 hr hcurve
  have hHC := hC.image_of_injOn Subset.rfl hH.continuousOn hHinj
  have hend (τ : ℝ) (hτ : τ = -1 ∨ τ = 1) :
      H (B (saddleBandLevelCurve s t₀ σ (τ * k))) = P (τ * k, σ * v₁) := by
    have hτsq : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have habsτ : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have htop := lowerSaddleArm_right_endpoint (τ := τ) (σ := σ) hs hk.le hk1 hv₁sq
    have hz : (τ * k, σ * v₁) ∈ R := by
      rw [← htop]
      exact lowerSaddleArm_mem_half_band hs ha hτsq hσ hk.le hk1 hv₀₁.le hv₁sq haj
        ⟨by linarith, le_rfl⟩
    have hqa : q (τ * k, σ * v₁) = a := by
      rw [← htop]
      exact (lowerSaddleArm_properties hs ha hτsq hσ).2.2 v₁ |>.2.2
    have hunit : τ * k ∈ Ioo (-1 : ℝ) 1 := by
      rcases hτ with rfl | rfl <;> constructor <;> simp only [neg_one_mul, one_mul] <;> linarith
    have hcur : saddleBandLevelCurve s a σ (τ * k) = (τ * k, σ * v₁) := by
      simp only [saddleBandLevelCurve, mul_pow, hτsq, one_mul]
      rfl
    have hrad : 0 < a + s * (τ * k) ^ 2 := by simpa only [mul_pow, hτsq, one_mul] using hak
    have hshift := saddleBandCurve_saddleBandLevelCurve hrad
      (add_pos_of_pos_of_nonneg ht₀ (mul_nonneg hs.le (sq_nonneg (τ * k)))).le hσ hunit
    rw [hcur] at hshift
    dsimp only [P, H]
    rw [hmodel _ hz, hqa, hθ a (τ * k) (by simp only [abs_mul, habsτ, one_mul, abs_of_pos hk, le_refl]),
      one_mul, hshift]
  have hCactual : Schoenflies.IsArcBetween (H '' C) (P (-k, σ * v₁)) (P (k, σ * v₁)) := by
    have hl := hend (-1) (Or.inl rfl)
    have hr := hend 1 (Or.inr rfl)
    simp only [neg_one_mul, one_mul] at hl hr
    simpa only [hl, hr] using hHC
  let E : Set (ℝ × ℝ) := (fun z => B.symm (T (B z, ℓ + q z)).1) '' R
  have hcoord (z : ℝ × ℝ) (hz : z ∈ R) :
      (B.symm (T (B z, ℓ + q z)).1).1 = z.1 := by
    rw [hmodel z hz, B.symm_apply_apply]
    rfl
  have hcapInter := saddle_lower_band_inter_cap_circle_subset B G hs.le ht₀ ht₀δ hσ hh1 hkh
    hv₀.le hv₀t hupper hclear (K := E)
    (by rintro z ⟨w, hw, rfl⟩; rw [hcoord w hw]; exact hw.1)
    (by rintro z ⟨w, hw, rfl⟩; exact hbottom w hw)
    (by rintro z ⟨w, hw, rfl⟩; exact henergy w hw)
  have hcontact : ∀ z : ℝ × ℝ, |z.1| ≤ k → -v₀ ≤ σ * z.2 →
      a ≤ q z → q z ≤ j → P z ∈ H '' C →
        z = (-k, σ * v₁) ∨ z = (k, σ * v₁) := by
    intro z hzwidth hzbottom hzlower hzupper hzC
    have hz : z ∈ R := ⟨hzwidth, hzbottom, hzlower, hzupper⟩
    obtain ⟨y, hy, heq⟩ := hzC
    have hfeq := hproj (hfS hz) (hcS hy) ((hP hz).symm.trans heq.symm)
    have hfy : (T (B z, ℓ + q z)).1 = y := congrArg Prod.fst hfeq
    have hqa : q z = a := congrArg Prod.snd hfeq
    have hyE : y ∈ B '' E := by
      refine ⟨B.symm y, ?_, B.apply_symm_apply y⟩
      exact ⟨z, hz, congrArg B.symm hfy⟩
    obtain ⟨w, ⟨u, hu, huw⟩, hwy⟩ := hcapInter ⟨hyE, hy.1⟩
    have huy : B (saddleBandLevelCurve s t₀ σ u) = y := by rw [huw]; exact hwy
    have hzu : z.1 = u := by
      have he : B.symm y = saddleBandLevelCurve s t₀ σ u := by rw [← huy, B.symm_apply_apply]
      have hc := hcoord z hz
      rw [hfy, he] at hc
      exact hc.symm
    have hn : u ∉ Ioo (-k) k := by
      intro huopen
      exact hy.2 ⟨_, ⟨u, huopen, rfl⟩, huy⟩
    have huend : u = -k ∨ u = k := by
      by_cases hl : u = -k
      · exact Or.inl hl
      · right
        by_contra hr
        exact hn ⟨lt_of_le_of_ne hu.1 (Ne.symm hl), lt_of_le_of_ne hu.2 hr⟩
    have hwidth : |z.1| = k := by
      rw [hzu]
      rcases huend with rfl | rfl <;> simp only [abs_neg, abs_of_pos hk]
    have hpos := hside z hz hwidth
    have hunit : z.1 ∈ Ioo (-1 : ℝ) 1 := by
      have hh := abs_le.mp hzwidth
      constructor <;> linarith [hh.1, hh.2]
    have hden : 1 - z.1 ^ 2 ≠ 0 := by nlinarith [hunit.1, hunit.2]
    have hcur := saddleBandCurve_eq_saddleBandLevelCurve (s := s) (t := 0) hσ hden hpos (by simp)
    simp only [saddleBandCurve_zero, add_zero] at hcur
    change z = saddleBandLevelCurve s (q z) σ z.1 at hcur
    rw [hqa, hzu] at hcur
    rcases huend with rfl | rfl
    · left
      simpa only [saddleBandLevelCurve, neg_sq] using hcur
    · right
      exact hcur
  exact isCutPair_lower_saddle_boundary P (by dsimp only [P, q]; fun_prop)
    hs ha hσ hk hk1 hv₀ hv₀₁ hv₀j.le hu₀ hu₀k hv₁sq rfl hu₀sq hinj
    hCactual hcontact

private theorem saddle_half_band_lower_faces
    {s a j σ k v₀ v₁ u₀ : ℝ} (hs : 0 < s) (ha : a < 0) (hσ : σ ^ 2 = 1)
    (hv₁ : 0 ≤ v₁) (hu₀ : 0 ≤ u₀)
    (hv₁sq : v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2))
    (hu₀sq : u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (hk : 0 ≤ k) (hk1 : k < 1)
    {z : ℝ × ℝ}
    (hz : |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j)
    : ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = a →
      z ∈ (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁) ∪
        (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁)) ∧
      (σ * z.2 = -v₀ → z ∈ (fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀) := by
  have hσmul : σ * (σ * z.2) = z.2 := by rw [← mul_assoc, ← pow_two, hσ, one_mul]
  constructor
  · intro hlevel
    have hden : 0 < (σ * z.2) ^ 2 + 2 * s := by positivity
    have hratio : ((σ * z.2) ^ 2 - 2 * a) / ((σ * z.2) ^ 2 + 2 * s) = z.1 ^ 2 := by
      apply (div_eq_iff hden.ne').mpr
      simp only [mul_pow, hσ, one_mul]
      nlinarith
    have hwidth : (σ * z.2) ^ 2 ≤ v₁ ^ 2 := by
      rw [hv₁sq]
      apply (lowerSaddleArm_width_iff hs ha (σ := σ) (τ := 1) (by norm_num) hk hk1).mp
      simpa only [lowerSaddleArm, one_mul, hratio, Real.sqrt_sq_eq_abs, abs_abs] using hz.1
    have hv : σ * z.2 ∈ Icc (-v₀) v₁ := ⟨hz.2.1, by nlinarith⟩
    by_cases hu : z.1 < 0
    · left
      refine ⟨σ * z.2, hv, ?_⟩
      simp only [lowerSaddleArm, hratio, Real.sqrt_sq_eq_abs, abs_of_neg hu, neg_mul,
        one_mul, neg_neg, hσmul]
    · right
      refine ⟨σ * z.2, hv, ?_⟩
      simp only [lowerSaddleArm, hratio, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (le_of_not_gt hu), one_mul, hσmul]
  · intro hnegative
    have hv : z.2 = -(σ * v₀) := by
      have he := congrArg (σ * ·) hnegative
      rw [hσmul, mul_neg] at he
      exact he
    have hden : 0 < v₀ ^ 2 + 2 * s := by positivity
    have hm := (eq_div_iff hden.ne').mp hu₀sq
    have hl := hz.2.2.1
    rw [hv] at hl
    simp only [neg_sq, mul_pow, hσ, one_mul] at hl
    have hsq : z.1 ^ 2 ≤ u₀ ^ 2 := by
      by_contra hn
      have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hden
      nlinarith
    refine ⟨z.1, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    exact Prod.ext rfl hv.symm

private theorem actual_lower_boundary_application
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (θ : ℝ × ℝ → ℝ) {V : Set (ℝ × (ℝ × ℝ))}
    {c s h ε d t₀ δ j σ ρ r v₀ : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hh1 : h < 1) (hε : 0 < ε)
    (hεh : ε < s * h ^ 2 / 16) (ht₀ : 0 < t₀) (ht₀δ : t₀ < δ)
    (ht₀d : t₀ < d) (hj : j ∈ Ioo (t₀ / 2) t₀)
    (hσ : σ ^ 2 = 1) (hr : 0 < r) (hv₀ : 0 < v₀) (hv₀t : v₀ ^ 2 / 2 < t₀ / 4)
    (hθ01 : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1)
    (hθ1 : ∀ t u, h / 2 ≤ |u| → θ (t, u) = 1)
    (hcurve : ∀ u ∈ Ioo (-h) h, B (saddleBandLevelCurve s t₀ σ u) ∈ G '' sphere 0 r)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ b < t₀, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + b}) ⊆
          (G '' closedBall 0 r)ᶜ)
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hVreg : ∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
      (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) / q.2.2 ^ 2))
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))
    let S := ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ C ×ˢ Icc (-ε / 2) j
    let P : (ℝ × ℝ) → Schoenflies.Plane := fun z =>
      (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
    let v₁ := Real.sqrt (2 * (-ε / 2 + s * (5 * h / 8) ^ 2) / (1 - (5 * h / 8) ^ 2))
    let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * (-ε / 2)) / (v₀ ^ 2 + 2 * s))
    (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) →
    (∀ p ∈ J '' R, -v₀ ≤ σ * p.1.2) →
    InjOn (fun q : Schoenflies.Plane × ℝ => (Q (q.1, c + s + q.2)).1) S →
    let N := P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀)
    let Bottom := ((P '' (lowerSaddleArm s (-ε / 2) (-1) σ '' Icc (-v₀) v₁)) ∪
          ((fun y => (Q (y, c + s + (-ε / 2))).1) '' C) ∪
          (P '' (lowerSaddleArm s (-ε / 2) 1 σ '' Icc (-v₀) v₁)))
    Schoenflies.IsCutPair (N ∪ Bottom) (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀))) N Bottom := by
  intro R J C S P v₁ u₀ hside hbottom hproj
  have hcertificate := saddle_cutoff_half_band_coordinates_and_height B T hh.le hε.le
    (hj.2.trans ht₀d).le hj.2.le (fun q => (hθ01 q).2) hKV hVreg hTmodel
    (v₀ := v₀) (σ := σ)
  have hc (u v : ℝ) :
      c + s + ((1 - u ^ 2) * (v ^ 2 + 2 * s) / 2 - s) =
        c + (1 - u ^ 2) * (v ^ 2 + 2 * s) / 2 := by ring
  have hmodel (z : ℝ × ℝ) (hz : z ∈ R) :
      T (B z, c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) =
        (B (saddleBandCurve z
          (θ (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z.1) *
            (t₀ - ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))),
          c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) := by
    apply hTmodel (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z)
    exact hKV ⟨⟨by linarith [hz.2.2.1], hz.2.2.2.trans (hj.2.trans ht₀d).le⟩,
      hz.1.trans (by linarith), by ring⟩
  have hS : ((fun z : ℝ × ℝ =>
      ((T (B z, c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) '' R) ∪ C ×ˢ Icc (-ε / 2) j = S := by
    change _ = ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ _
    rw [image_image]
    congr 1
    apply image_congr
    intro z _
    simp only [J, B.apply_symm_apply, hc]
  have h := isCutPair_cutoff_lower_boundary B G T Q θ hs (by linarith) ht₀ ht₀δ hσ
    (k := 5 * h / 8) (a := -ε / 2) (j := j) (ℓ := c + s)
    (by positivity) (by linarith) hh1
    (by nlinarith [mul_pos hs (sq_pos_of_pos hh)]) hr hv₀ (by linarith [hj.1]) (by linarith)
    (fun t u hu => hθ1 t u (by linarith))
    (by rintro _ ⟨z, ⟨u, hu, rfl⟩, rfl⟩; exact hcurve u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    hupper hclear hside hmodel
    (fun z hz => by simpa only [hc] using hbottom (J z) ⟨z, hz, rfl⟩)
    (fun z hz => by simpa only [hc] using (hcertificate z hz).2)
    (hS ▸ hproj)
  simpa only [hc] using h

private theorem image_interior_subset_interior_image_of_partialDiffeomorph
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) E F ∞)
    {R : Set E} (hR : R ⊆ χ.source) :
    χ '' interior R ⊆ interior (χ '' R) := by
  have hopen : IsOpen (χ '' interior R) :=
    χ.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hR)
  exact interior_maximal (image_mono interior_subset) hopen

private theorem source_projection_interior
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (B : E ≃ₘ[ℝ] F) (T Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {q : E → ℝ} (hq : ContDiff ℝ ∞ q) {U : Set E} (hU : IsOpen U)
    {S : Set (F × ℝ)} (hsource : ∀ z ∈ U, T (B z, q z) ∈ S)
    {g : F → ℝ} {O : Set F} (hO : IsOpen O) (hg : ContDiffOn ℝ ∞ g O)
    {W : Set (F × ℝ)} (hW : IsOpen W) (hWO : W ⊆ {p | p.1 ∈ O})
    (hgraph : W ∩ Q '' S = W ∩ {p | p.2 = g p.1})
    {R : Set E} (hRU : R ⊆ U) (hRW : (fun z => Q (T (B z, q z))) '' R ⊆ W) :
    (fun z => (Q (T (B z, q z))).1) '' interior R ⊆
      interior ((fun z => (Q (T (B z, q z))).1) '' R) := by
  obtain ⟨χ, hχsource, hχ, _⟩ :=
    exists_partialDiffeomorph_projection_of_graph_neighborhood B (T.trans Q) hq hU hO hg hW hWO
      (fun z hz hzw => by
        have hw : Q (T (B z, q z)) ∈ W ∩ Q '' S :=
          ⟨hzw, mem_image_of_mem Q (hsource z hz)⟩
        rw [hgraph] at hw
        exact hw.2)
  have hRχ : R ⊆ χ.source := by
    rw [hχsource]
    exact fun z hz => ⟨hRU hz, hRW (mem_image_of_mem _ hz)⟩
  simpa only [hχ, Diffeomorph.coe_trans, Function.comp_apply] using
    image_interior_subset_interior_image_of_partialDiffeomorph χ hRχ

private theorem saddle_half_band_strict_subset_interior {s a j σ k v₀ : ℝ} :
    {z : ℝ × ℝ | |z.1| < k ∧ -v₀ < σ * z.2 ∧
      a < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s < j} ⊆
    interior {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j} := by
  apply interior_maximal
  · exact fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  · have hc : Continuous (fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) := by
      fun_prop
    exact (isOpen_lt continuous_fst.abs continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.mul continuous_snd)).inter
        ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)))

private theorem saddle_half_band_boundary_faces {s a j σ k v₀ : ℝ}
    {z : ℝ × ℝ}
    (hz : |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j)
    (hn : z ∉ interior {w : ℝ × ℝ | |w.1| ≤ k ∧ -v₀ ≤ σ * w.2 ∧
      a ≤ (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2 - s ≤ j}) :
    |z.1| = k ∨ σ * z.2 = -v₀ ∨
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = a ∨
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = j := by
  by_contra h
  push Not at h
  apply hn
  apply saddle_half_band_strict_subset_interior
  exact ⟨lt_of_le_of_ne hz.1 h.1,
    lt_of_le_of_ne hz.2.1 h.2.1.symm, lt_of_le_of_ne hz.2.2.1 h.2.2.1.symm,
    lt_of_le_of_ne hz.2.2.2 h.2.2.2⟩

private theorem actual_source_projection_interior {M : Type*} (e : M → Schoenflies.Plane × ℝ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {c s : ℝ}
    (hgraph : ∀ z ∈ U, e (β z) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hTheight : ∀ q, (T q).2 = q.2) {R : Set (ℝ × ℝ)}
    (hRU : R ⊆ U) (hzeroR : (0, 0) ∈ interior R)
    {C : Set Schoenflies.Plane} {a j : ℝ} {Ucap : Set (Schoenflies.Plane × ℝ)}
    {OQ : Set Schoenflies.Plane} (hOQ : IsOpen OQ)
    {gQ : Schoenflies.Plane → ℝ} (hgQ : ContDiffOn ℝ ∞ gQ OQ)
    {WQ : Set (Schoenflies.Plane × ℝ)} (hWQ : IsOpen WQ)
    (hWQO : WQ ⊆ {q | q.1 ∈ OQ})
    (hWQeq : WQ ∩ Q '' range (T ∘ e) = WQ ∩ {q | q.2 = gQ q.1}) :
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let S : Set (Schoenflies.Plane × ℝ) :=
      ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ C ×ˢ Icc a j
    let K := ((fun q : Schoenflies.Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪ Ucap
    let P := fun z : ℝ × ℝ => (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
    Q '' K ⊆ WQ →
      P '' interior R ⊆ interior (Prod.fst '' (Q '' K)) ∧
      (interior (Prod.fst '' (Q '' K))).Nonempty := by
  intro J S K P hKWQ
  let q : (ℝ × ℝ) → ℝ := fun z => c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2
  have hq : ContDiff ℝ ∞ q := by dsimp only [q]; fun_prop
  have hsource (z : ℝ × ℝ) (hz : z ∈ U) : T (B z, q z) ∈ range (T ∘ e) := by
    refine ⟨β z, ?_⟩
    change T (e (β z)) = T (B z, q z)
    rw [hgraph z hz]
  have hraw (z : ℝ × ℝ) (hz : z ∈ R) : T (B z, q z) ∈ K := by
    apply Or.inl
    refine ⟨(B (J z).1, (J z).2), Or.inl ⟨J z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    apply Prod.ext
    · exact B.apply_symm_apply _
    · change c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) = (T (B z, q z)).2
      rw [hTheight]
      dsimp only [q]
      ring
  have hRW : (fun z => Q (T (B z, q z))) '' R ⊆ WQ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hKWQ (mem_image_of_mem Q (hraw z hz))
  have hPint := source_projection_interior B T Q hq hU hsource hOQ hgQ hWQ hWQO hWQeq hRU hRW
  have hPK : P '' R ⊆ Prod.fst '' (Q '' K) := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Q (T (B z, q z)), mem_image_of_mem Q (hraw z hz), rfl⟩
  have hfinal : P '' interior R ⊆ interior (Prod.fst '' (Q '' K)) :=
    hPint.trans (interior_mono hPK)
  exact ⟨hfinal, ⟨P (0, 0), hfinal (mem_image_of_mem P hzeroR)⟩⟩

private theorem actual_reference_cylinder_application
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (T : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {s c h ε j v₀ σ d τ : ℝ} {C : Set F}
    (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h < 1) (hτ : 0 < τ)
    (hv₀ : 0 ≤ v₀) (hσ : σ ^ 2 = 1) (hε : 0 < ε)
    (hεh : ε < s * h ^ 2 / 16) (hjd : j ≤ d)
    {θ : ℝ × ℝ → ℝ}
    (hθ : ∀ t u, τ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (τ - q.1))), c + s + q.1)) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let S := ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪
      (C \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc (-ε / 2) j
    {p : F × ℝ | p.1 ∈ C ∧ p.2 ∈ Icc (-ε / 2) j ∧
      (τ / 2 ≤ p.2 ∨ p.1 ∉ B '' (saddleBandLevelCurve s τ σ '' Icc (-(h / 2)) (h / 2)))} ⊆ S := by
  intro R J S
  have hmodel : ∀ z : ℝ × ℝ, |z.1| ≤ 5 * h / 8 → -v₀ ≤ σ * z.2 →
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j →
      T (B z, c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) =
        (B (saddleBandCurve z (θ (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z.1) *
          (τ - ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))),
          c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) := by
    intro z hz _ hza hzj
    apply hTmodel (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z)
    exact hKV ⟨⟨by linarith only [hza, hε], hzj.trans hjd⟩,
      hz.trans (by linarith only [hh]), by ring⟩
  have hsub := reference_cylinder_subset_image_saddle_cutoff_half_band (B : (ℝ × ℝ) → F) (T : F × ℝ → F × ℝ) hs hh.le hτ
    (k := 5 * h / 8) (by linarith only [hh, hh1]) hv₀ hσ hεh hθ hmodel (C := C)
  have hS : S =
      ((fun z : ℝ × ℝ =>
        ((T (B z, c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1,
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) '' R) ∪
        (C \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc (-ε / 2) j := by
    dsimp only [S]
    rw [image_image]
    congr 1
    apply image_congr
    intro z _
    dsimp only [J, Function.comp_apply]
    rw [B.apply_symm_apply]
    rw [show c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) =
      c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 by ring]
  rw [hS]
  exact hsub

private theorem frontier_projection_saddle_patch_subset
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ)) (ψ : ℝ ≃ ℝ)
    {s τ σ h k v₀ a j ℓ b m r : ℝ}
    (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1) (hh1 : h < 1)
    (hk : h / 2 < k) (hkh : k < h) (ha : a < 0) (hj : j ∈ Ioo (τ / 2) τ)
    (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ) (hbaseb : ℓ + τ < b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {Ucap : Set (Schoenflies.Plane × ℝ)}
    (hQcap : Q '' Ucap = {z : Schoenflies.Plane × ℝ | b ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2})
    (hcurve : ∀ u ∈ Ioo (-h) h, B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    {J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ} {κ A : ℝ → ℝ}
    (hκ : ∀ u, h / 2 ≤ |u| → κ u = 0) (hAj : A j = 0) :
    let q := fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R := {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-k) k)
    let S := ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ C ×ˢ Icc a j
    let K := ((fun p : Schoenflies.Plane × ℝ => (p.1, ℓ + p.2)) '' S) ∪
      ((G '' sphere 0 r) ×ˢ Icc (ℓ + j) b ∪ Ucap)
    let P := fun z : ℝ × ℝ => (Q (B (J z).1, ℓ + (J z).2)).1
    let Y := (fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K
    IsCompact K →
    (∀ z ∈ R, (J z).1.1 = z.1 ∧ (J z).2 = q z ∧ -v₀ ≤ σ * (J z).1.2 ∧
      (1 - (J z).1.1 ^ 2) * ((J z).1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ (J z).1.1 * A (q z) = 0) →
    ({p : Schoenflies.Plane × ℝ | p.1 ∈ G '' sphere 0 r ∧ p.2 ∈ Icc a j ∧
      (τ / 2 ≤ p.2 ∨ p.1 ∉ B '' (saddleBandLevelCurve s τ σ '' Icc (-(h / 2)) (h / 2)))} ⊆ S) →
    P '' interior R ⊆ interior Y →
    frontier Y ⊆
      P '' {z ∈ R | q z = a ∨ σ * z.2 = -v₀} ∪
        (fun y => (Q (y, ℓ + a)).1) '' C := by
  intro q R C S K P Y hK hJ hwall hinner
  let C₀ := G '' sphere 0 r
  let A₀ := B '' (saddleBandLevelCurve s τ σ '' Icc (-(h / 2)) (h / 2))
  have hA₀ : IsClosed A₀ :=
    ((isCompact_Icc.image_of_continuousOn
      ((contDiffOn_saddleBandLevelCurve hs hτ σ).continuousOn.mono
        (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩))).image B.continuous).isClosed
  have hCsub : C ⊆ C₀ \ A₀ := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
    exact hy.2 ⟨_, ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩, heq⟩
  have hlow : (C₀ \ A₀) ×ˢ Ioo (ℓ + a) (ℓ + j) ⊆ K := by
    intro z hz
    refine Or.inl ⟨(z.1, z.2 - ℓ), ?_, by ext <;> simp⟩
    apply hwall
    exact ⟨hz.1.1, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩, Or.inr hz.1.2⟩
  have hlowOpen : IsOpen ((fun p : Schoenflies.Plane × ℝ => (Q p).1) ''
      ((C₀ \ A₀) ×ˢ Ioo (ℓ + a) (ℓ + j))) :=
    Diffeomorph.isOpen_image_projection_reference_cylinder Q G.toEquiv ψ
      (by linarith [hj.2]) hbm hr hrsq hψ hψb hQfull hA₀
  have hlowInterior : (fun p : Schoenflies.Plane × ℝ => (Q p).1) ''
      ((C₀ \ A₀) ×ˢ Ioo (ℓ + a) (ℓ + j)) ⊆ interior Y :=
    interior_maximal (image_mono hlow) hlowOpen
  let j' := (τ / 2 + j) / 2
  have hj' : τ / 2 < j' ∧ j' < j := by dsimp only [j']; constructor <;> linarith [hj.1]
  have hhigh : (C₀ ×ˢ Icc (ℓ + j') b) ∪ Ucap ⊆ K := by
    rintro z (hz | hz)
    · by_cases hzt : ℓ + j ≤ z.2
      · exact Or.inr (Or.inl ⟨hz.1, hzt, hz.2.2⟩)
      · refine Or.inl ⟨(z.1, z.2 - ℓ), ?_, by ext <;> simp⟩
        apply hwall
        exact ⟨hz.1, ⟨by linarith [hz.2.1, hj'.1], by linarith [not_le.mp hzt]⟩,
          Or.inl (by linarith [hz.2.1, hj'.1])⟩
    · exact Or.inr (Or.inr hz)
  have hhighImage := Diffeomorph.image_reference_cylinder_union_cap Q G.toEquiv ψ hbm hr hrsq
    (j := ℓ + j') (by linarith [hj'.2, hj.2]) hψ hψb hQfull hQcap
  have hopenCap : IsOpen {y : Schoenflies.Plane | ψ (ℓ + j') < m - ‖y‖ ^ 2 / 2} :=
    isOpen_lt continuous_const (by fun_prop)
  have hcapInterior : {y : Schoenflies.Plane | ψ (ℓ + j') < m - ‖y‖ ^ 2 / 2} ⊆ interior Y := by
    apply interior_maximal _ hopenCap
    intro y hy
    obtain ⟨z, hz, heq⟩ := hhighImage.symm.subset
      (show (y, m - ‖y‖ ^ 2 / 2) ∈ {p : Schoenflies.Plane × ℝ |
        ψ (ℓ + j') ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2} from ⟨hy.le, rfl⟩)
    exact ⟨z, hhigh hz, congrArg Prod.fst heq⟩
  have hcapPoint (z : Schoenflies.Plane × ℝ)
      (hz : z ∈ C₀ ×ˢ Icc (ℓ + j) b ∪ Ucap) : (Q z).1 ∈ interior Y := by
    have himage := Diffeomorph.image_reference_cylinder_union_cap Q G.toEquiv ψ hbm hr hrsq
      (j := ℓ + j) (by linarith [hj.2]) hψ hψb hQfull hQcap
    have hp := himage.subset (mem_image_of_mem Q hz)
    apply hcapInterior
    change ψ (ℓ + j') < m - ‖(Q z).1‖ ^ 2 / 2
    rw [← hp.2]
    exact (hψ (by linarith [hj'.2])).trans_le hp.1
  have hseam (z : ℝ × ℝ) (hz : z ∈ R) (hf : |z.1| = k ∨ q z = j) :
      (J z).1 = saddleBandLevelCurve s τ σ z.1 := by
    have he := (hJ z hz).2.2.2
    have hzκ : κ (J z).1.1 * A (q z) = 0 := by
      rcases hf with hw | ht
      · rw [hκ _ (by rw [(hJ z hz).1, hw]; exact hk.le), zero_mul]
      · rw [ht, hAj, mul_zero]
    rw [hzκ, add_zero] at he
    have hroot := eq_saddleBandLevelCurve_of_height_eq_of_lower_bound hs hσ hv₀ hv₀τ
      (hJ z hz).2.2.1 (by linarith only [he])
    simpa only [(hJ z hz).1] using hroot
  have hseamCircle (z : ℝ × ℝ) (hz : z ∈ R) (hf : |z.1| = k ∨ q z = j) :
      B (J z).1 ∈ C₀ := by
    rw [hseam z hz hf]
    exact hcurve z.1 (abs_lt.mp (hz.1.trans_lt hkh))
  have hseamInterior (z : ℝ × ℝ) (hz : z ∈ R) (hf : |z.1| = k ∨ q z = j)
      (hza : a < q z) : P z ∈ interior Y := by
    by_cases ht : q z = j
    · apply hcapPoint (B (J z).1, ℓ + (J z).2)
      exact Or.inl ⟨hseamCircle z hz hf, by rw [(hJ z hz).2.1, ht], by
        rw [(hJ z hz).2.1, ht]; linarith [hj.2]⟩
    · have hw : |z.1| = k := hf.resolve_right ht
      apply hlowInterior
      refine ⟨(B (J z).1, ℓ + (J z).2), ⟨⟨hseamCircle z hz hf, ?_⟩, ?_⟩, rfl⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
        have heu := congrArg Prod.fst (B.injective heq)
        change u = (J z).1.1 at heu
        rw [(hJ z hz).1] at heu
        have habs : |z.1| ≤ h / 2 := by rw [← heu]; exact abs_le.mpr hu
        rw [hw] at habs
        exact (not_le_of_gt hk) habs
      · rw [(hJ z hz).2.1]
        exact ⟨by linarith, by linarith [lt_of_le_of_ne hz.2.2.2 ht]⟩
  have hYclosed : IsClosed Y := (hK.image (Q.continuous.fst)).isClosed
  intro y hy
  have hyK : y ∈ Y := hYclosed.closure_eq ▸ frontier_subset_closure hy
  have hyn : y ∉ interior Y := hy.2
  obtain ⟨z, hz, rfl⟩ := hyK
  rcases hz with ⟨w, hw, rfl⟩ | hz
  · rcases hw with ⟨_, ⟨v, hv, rfl⟩, rfl⟩ | hw
    · change P v ∈ _
      by_cases hvi : v ∈ interior R
      · exact (hyn (hinner (mem_image_of_mem P hvi))).elim
      have hf := saddle_half_band_boundary_faces hv hvi
      rcases hf with hw | hn | ha' | hj'
      · by_cases hqa : q v = a
        · exact Or.inl ⟨v, ⟨hv, Or.inl hqa⟩, rfl⟩
        · exact (hyn (hseamInterior v hv (Or.inl hw) (lt_of_le_of_ne hv.2.2.1 (fun heq => hqa heq.symm)))).elim
      · exact Or.inl ⟨v, ⟨hv, Or.inr hn⟩, rfl⟩
      · exact Or.inl ⟨v, ⟨hv, Or.inl ha'⟩, rfl⟩
      · exact (hyn (hseamInterior v hv (Or.inr hj') (by change q v = j at hj'; rw [hj']; linarith [hj.1]))).elim
    · by_cases hwa : w.2 = a
      · exact Or.inr ⟨w.1, hw.1, by dsimp only; rw [hwa]⟩
      · by_cases hwj : w.2 = j
        · exact (hyn (hcapPoint (w.1, ℓ + w.2)
            (Or.inl ⟨hw.1.1, by rw [hwj], by rw [hwj]; linarith [hj.2]⟩))).elim
        · apply False.elim
          apply hyn
          apply hlowInterior
          exact ⟨(w.1, ℓ + w.2), ⟨hCsub hw.1, by
            constructor <;> linarith [lt_of_le_of_ne hw.2.1 (fun heq => hwa heq.symm), lt_of_le_of_ne hw.2.2 hwj]⟩, rfl⟩
  · exact (hyn (hcapPoint z hz)).elim

private theorem saddle_half_band_lower_faces_eq
    {s a j σ k v₀ v₁ u₀ : ℝ} (hs : 0 < s) (ha : a < 0) (hσ : σ ^ 2 = 1)
    (hk : 0 ≤ k) (hk1 : k < 1) (hv₁ : 0 ≤ v₁) (hu₀ : 0 ≤ u₀)
    (hv₀₁ : v₀ ≤ v₁) (hv₀j : v₀ ^ 2 / 2 ≤ j) (haj : a ≤ j) (hu₀k : u₀ ≤ k)
    (hv₁sq : v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2))
    (hu₀sq : u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s)) :
    let R := {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧
      a ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    {z ∈ R | σ * z.2 = -v₀} = (fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀ ∧
      {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = a} =
        (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁) ∪
          (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁) := by
  intro R
  constructor
  · ext z
    constructor
    · intro hz
      exact (saddle_half_band_lower_faces hs ha hσ hv₁ hu₀ hv₁sq hu₀sq hk hk1 hz.1).2 hz.2
    · rintro ⟨u, hu, rfl⟩
      refine ⟨negative_edge_mem_half_band hs hσ hv₀j hu₀k hu₀sq hu, ?_⟩
      change σ * -(σ * v₀) = -v₀
      rw [mul_neg, ← mul_assoc, ← pow_two, hσ, one_mul]
  · ext z
    constructor
    · intro hz
      exact (saddle_half_band_lower_faces hs ha hσ hv₁ hu₀ hv₁sq hu₀sq hk hk1 hz.1).1 hz.2
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨lowerSaddleArm_mem_half_band hs ha (by norm_num) hσ hk hk1 hv₀₁ hv₁sq haj hv,
          ((lowerSaddleArm_properties hs ha (by norm_num) hσ).2.2 v).2.2⟩
      · exact ⟨lowerSaddleArm_mem_half_band hs ha (by norm_num) hσ hk hk1 hv₀₁ hv₁sq haj hv,
          ((lowerSaddleArm_properties hs ha (by norm_num) hσ).2.2 v).2.2⟩

private theorem eq_lowerSaddleArm_of_level
    {s a ξ σ : ℝ} (hs : 0 < s) (hξ : ξ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    {z : ℝ × ℝ} (hsgn : 0 < ξ * z.1)
    (hq : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = a) :
    z = lowerSaddleArm s a ξ σ (σ * z.2) := by
  have hden : 0 < z.2 ^ 2 + 2 * s := by positivity
  have hratio : ((σ * z.2) ^ 2 - 2 * a) / ((σ * z.2) ^ 2 + 2 * s) = z.1 ^ 2 := by
    rw [mul_pow, hσ, one_mul]
    apply (div_eq_iff hden.ne').mpr
    nlinarith only [hq]
  have hξabs : |ξ| = 1 := by rcases sq_eq_one_iff.mp hξ with rfl | rfl <;> norm_num
  have hξu : ξ * |z.1| = z.1 := by
    have habs : |ξ * z.1| = ξ * z.1 := abs_of_pos hsgn
    rw [abs_mul, hξabs, one_mul] at habs
    rw [habs, ← mul_assoc, ← pow_two, hξ, one_mul]
  apply Prod.ext
  · simp only [lowerSaddleArm, hratio, Real.sqrt_sq_eq_abs, hξu]
  · simp only [lowerSaddleArm, ← mul_assoc, ← pow_two, hσ, one_mul]

private theorem saddle_bottom_arm_projection_has_smooth_left_inverse
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (A : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    (ψ : ℝ → ℝ) (hA : ∀ p, (A p).2 = ψ p.2)
    {s a ξ σ ell : ℝ} (hs : 0 < s) (ha : a < 0) (hξ : ξ ^ 2 = 1)
    (hσ : σ ^ 2 = 1) :
    let α : ℝ → F := fun v => (A (B (lowerSaddleArm s a ξ σ v), ell + a)).1
    let R : F → ℝ := fun y => σ * (B.symm (A.symm (y, ψ (ell + a))).1).2
    ContDiff ℝ ∞ α ∧ ContDiff ℝ ∞ R ∧ Function.LeftInverse R α ∧
      ∀ v, deriv α v ≠ 0 := by
  intro α R
  have ha₀ := (lowerSaddleArm_properties hs ha hξ hσ).1
  have hα : ContDiff ℝ ∞ α :=
    contDiff_fst.comp (A.contMDiff.contDiff.comp
      ((B.contMDiff.contDiff.comp ha₀).prodMk contDiff_const))
  have hR : ContDiff ℝ ∞ R := by
    exact contDiff_const.mul (contDiff_snd.comp (B.symm.contMDiff.contDiff.comp
      (contDiff_fst.comp (A.symm.contMDiff.contDiff.comp
        (contDiff_id.prodMk contDiff_const)))))
  have hleft : Function.LeftInverse R α := by
    intro v
    have he : (α v, ψ (ell + a)) = A (B (lowerSaddleArm s a ξ σ v), ell + a) :=
      Prod.ext rfl (hA (B (lowerSaddleArm s a ξ σ v), ell + a)).symm
    dsimp only [R]
    rw [he, A.symm_apply_apply, B.symm_apply_apply]
    exact ((lowerSaddleArm_properties hs ha hξ hσ).2.2 v).2.1
  refine ⟨hα, hR, hleft, ?_⟩
  intro v hv
  have hd := ((hR.differentiable (by simp)) (α v)).hasFDerivAt.comp_hasDerivAt v
    ((hα.differentiable (by simp)) v).hasDerivAt
  have hid : HasDerivAt (fun t => R (α t)) 1 v := by
    have he : (fun t => R (α t)) = id := funext hleft
    rw [he]
    exact hasDerivAt_id v
  have he := hd.unique hid
  rw [hv, map_zero] at he
  exact zero_ne_one he

private theorem saddle_bottom_reference_arc_seam_germ
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (ψ : ℝ → ℝ) (hQ : ∀ p, (Q p).2 = ψ p.2)
    {s a τ ξ σ ell r u₀ x₀ : ℝ}
    (hs : 0 < s) (hτ : 0 < τ) (hξ : ξ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hr : 0 < r) (hu₀ : u₀ ∈ Ioo (-1 : ℝ) 1) (hξu : 0 < ξ * u₀)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hcurveV : saddleBandLevelCurve s τ σ u₀ ∈ V)
    (hside : ∀ z ∈ V, B z ∈ G '' Metric.closedBall 0 r ↔
      s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hseam : (a, u₀) ∈ O)
    (hOunit : ∀ p ∈ O, p.2 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < p.1 + s * p.2 ^ 2)
    (hmodel : ∀ p ∈ O, T (B (saddleBandLevelCurve s p.1 σ p.2), ell + p.1) =
      (B (saddleBandLevelCurve s τ σ p.2), ell + p.1))
    {f : ℝ → Schoenflies.Plane} (hf : Continuous f)
    (hf₀ : f x₀ = B (saddleBandLevelCurve s τ σ u₀))
    (hfC : ∀ x, f x ∈ G '' Metric.sphere 0 r) :
    let A := T.trans Q
    let α : ℝ → Schoenflies.Plane :=
      fun v => (A (B (lowerSaddleArm s a ξ σ v), ell + a)).1
    let R : Schoenflies.Plane → ℝ :=
      fun y => σ * (B.symm (A.symm (y, ψ (ell + a))).1).2
    let β : ℝ → Schoenflies.Plane := fun x => (Q (f x, ell + a)).1
    β =ᶠ[𝓝 x₀] fun x => α (R (β x)) := by
  intro A α R β
  let z : ℝ → ℝ × ℝ := fun x => B.symm (f x)
  have hz : Continuous z := B.symm.continuous.comp hf
  have hz₀ : z x₀ = saddleBandLevelCurve s τ σ u₀ := by
    dsimp only [z]
    rw [hf₀, B.symm_apply_apply]
  have hvpos : 0 < σ * (z x₀).2 := by
    rw [hz₀]
    change 0 < σ * (σ * Real.sqrt (2 * (τ + s * u₀ ^ 2) / (1 - u₀ ^ 2)))
    rw [← mul_assoc, ← pow_two, hσ, one_mul]
    apply Real.sqrt_pos.mpr
    exact div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hτ (by positivity)))
      (by nlinarith only [hu₀.1, hu₀.2])
  have hzV : ∀ᶠ x in 𝓝 x₀, z x ∈ V := hz.continuousAt.preimage_mem_nhds
    (hV.mem_nhds (hz₀.symm ▸ hcurveV))
  have hzO : ∀ᶠ x in 𝓝 x₀, (a, (z x).1) ∈ O :=
    (continuous_const.prodMk hz.fst).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simpa only [hz₀, saddleBandLevelCurve] using hseam))
  have hzξ : ∀ᶠ x in 𝓝 x₀, 0 < ξ * (z x).1 :=
    (continuous_const.mul hz.fst).continuousAt.eventually (Ioi_mem_nhds
      (by simpa only [Pi.mul_apply, hz₀, saddleBandLevelCurve] using hξu))
  have hzσ : ∀ᶠ x in 𝓝 x₀, 0 < σ * (z x).2 :=
    (continuous_const.mul hz.snd).continuousAt.eventually (Ioi_mem_nhds hvpos)
  filter_upwards [hzV, hzO, hzξ, hzσ] with x hxV hxO hxξ hxσ
  have hu := hOunit (a, (z x).1) hxO
  have hc : B (z x) ∈ G '' Metric.sphere 0 r := by
    simpa only [z, B.apply_symm_apply] using hfC x
  have hq := PlanarJordan.cap_circle_height_eq_on_side_neighborhood
    B.toHomeomorph G.toHomeomorph hr hV hside hxV hc
  have hzcurve : z x = saddleBandLevelCurve s τ σ (z x).1 :=
    eq_saddleBandLevelCurve_of_height_eq_of_lower_bound hs.le hσ
      (v₀ := 0) le_rfl (by nlinarith only [hτ]) (by simpa only [neg_zero] using hxσ.le) hq
  let w := saddleBandLevelCurve s a σ (z x).1
  have hwq : (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2 - s = a := by
    have he := saddleBandLevelCurve_height_of_nonneg hu.2.le hσ hu.1 (0 : ℝ)
    change (1 - w.1 ^ 2) * (w.2 ^ 2 + 2 * s) / 2 - s = a
    linarith only [he]
  have hwarm : w = lowerSaddleArm s a ξ σ (σ * w.2) :=
    eq_lowerSaddleArm_of_level hs hξ hσ hxξ hwq
  have hTw : T (B w, ell + a) = (f x, ell + a) := by
    have he := hmodel (a, (z x).1) hxO
    change T (B w, ell + a) = (B (saddleBandLevelCurve s τ σ (z x).1), ell + a) at he
    rw [← hzcurve] at he
    simpa only [z, B.apply_symm_apply] using he
  have hQa : (β x, ψ (ell + a)) = Q (f x, ell + a) :=
    Prod.ext rfl (hQ (f x, ell + a)).symm
  have hAw : A (B w, ell + a) = (β x, ψ (ell + a)) := by
    change Q (T (B w, ell + a)) = _
    rw [hTw, hQa]
  have hRw : R (β x) = σ * w.2 := by
    dsimp only [R]
    rw [← hAw, A.symm_apply_apply, B.symm_apply_apply]
  dsimp only [α]
  rw [hRw, ← hwarm, hAw]

private theorem exists_smooth_parameter_saddle_bottom_boundary
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (ψ : ℝ → ℝ) (hT : ∀ p, (T p).2 = p.2) (hQ : ∀ p, (Q p).2 = ψ p.2)
    {s a τ σ ell r k v₀ v₁ : ℝ}
    (hs : 0 < s) (ha : a < 0) (hτ : 0 < τ) (hσ : σ ^ 2 = 1)
    (hr : 0 < r) (hk : 0 < k) (hk1 : k < 1) (hv₀₁ : -v₀ < v₁)
    {C : Set Schoenflies.Plane}
    (hC : Schoenflies.IsArcBetween C (B (saddleBandLevelCurve s τ σ (-k)))
      (B (saddleBandLevelCurve s τ σ k))) (hCC : C ⊆ G '' Metric.sphere 0 r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hcurveV : ∀ ξ ∈ ({-1, 1} : Set ℝ), saddleBandLevelCurve s τ σ (ξ * k) ∈ V)
    (hside : ∀ z ∈ V, B z ∈ G '' Metric.closedBall 0 r ↔
      s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hseam : ∀ ξ ∈ ({-1, 1} : Set ℝ), (a, ξ * k) ∈ O)
    (hOunit : ∀ p ∈ O, p.2 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < p.1 + s * p.2 ^ 2)
    (hmodel : ∀ p ∈ O, T (B (saddleBandLevelCurve s p.1 σ p.2), ell + p.1) =
      (B (saddleBandLevelCurve s τ σ p.2), ell + p.1)) :
    let A := T.trans Q
    let α : ℝ → ℝ → Schoenflies.Plane :=
      fun ξ v => (A (B (lowerSaddleArm s a ξ σ v), ell + a)).1
    let H : Schoenflies.Plane → Schoenflies.Plane := fun y => (Q (y, ell + a)).1
    (∀ ξ ∈ ({-1, 1} : Set ℝ), H (B (saddleBandLevelCurve s τ σ (ξ * k))) = α ξ v₁) →
    (∀ ξ ∈ ({-1, 1} : Set ℝ), ∀ v ∈ Icc (-v₀) v₁, α ξ v ∈ H '' C → v = v₁) →
    ∃ g : ℝ → Schoenflies.Plane, ∃ u v : ℝ,
      u < 0 ∧ 1 < v ∧ ContDiff ℝ ∞ g ∧ (∀ t, deriv g t ≠ 0) ∧
      InjOn g (Icc u v) ∧ g u = α (-1) (-v₀) ∧ g v = α 1 (-v₀) ∧
      g '' Icc u v = α (-1) '' Icc (-v₀) v₁ ∪ H '' C ∪ α 1 '' Icc (-v₀) v₁ ∧
      (∃ D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ, StrictMono D₀ ∧ StrictAnti D₁ ∧
        D₀ u = -v₀ ∧ D₁ v = -v₀ ∧
        g =ᶠ[𝓝 u] (fun t => α (-1) (D₀ t)) ∧
        g =ᶠ[𝓝 v] (fun t => α 1 (D₁ t))) := by
  intro A α H hend hcontact
  let R : Schoenflies.Plane → ℝ := fun y =>
    σ * (B.symm (A.symm (y, ψ (ell + a))).1).2
  have hA : ∀ p, (A p).2 = ψ p.2 := by
    intro p
    change (Q (T p)).2 = ψ p.2
    rw [hQ, hT]
  have hαL := saddle_bottom_arm_projection_has_smooth_left_inverse B A ψ hA
    hs ha (by norm_num : (-1 : ℝ) ^ 2 = 1) hσ (ell := ell)
  have hαR := saddle_bottom_arm_projection_has_smooth_left_inverse B A ψ hA
    hs ha (by norm_num : (1 : ℝ) ^ 2 = 1) hσ (ell := ell)
  change ContDiff ℝ ∞ (α (-1)) ∧ ContDiff ℝ ∞ R ∧ Function.LeftInverse R (α (-1)) ∧
    (∀ v, deriv (α (-1)) v ≠ 0) at hαL
  change ContDiff ℝ ∞ (α 1) ∧ ContDiff ℝ ∞ R ∧ Function.LeftInverse R (α 1) ∧
    (∀ v, deriv (α 1) v ≠ 0) at hαR
  obtain ⟨γ, hγ, hγrange⟩ := exists_isSmoothEmbedding_addCircle_range_eq_sphere
    (E := Schoenflies.Plane) (by simp) 0 hr
  have hGγ := hγ.diffeomorph_comp G
  have hGγrange : range (G ∘ γ) = G '' Metric.sphere 0 r := by rw [range_comp, hγrange]
  obtain ⟨f, hf, hdf, hfC, hfinj, hf₀, hf₁, hfimage⟩ :=
    PlanarJordan.exists_smooth_parameter_of_arc_subset_circle hGγ hC (hGγrange.symm ▸ hCC)
  have hfC' : ∀ t, f t ∈ G '' Metric.sphere 0 r := fun t => hGγrange ▸ hfC t
  let β : ℝ → Schoenflies.Plane := H ∘ f
  have hH : ContDiff ℝ ∞ H := contDiff_fst.comp
    (Q.contMDiff.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hβ : ContDiff ℝ ∞ β := hH.comp hf
  let I : Schoenflies.Plane → Schoenflies.Plane := fun y => (Q.symm (y, ψ (ell + a))).1
  have hI : ContDiff ℝ ∞ I := contDiff_fst.comp
    (Q.symm.contMDiff.contDiff.comp (contDiff_id.prodMk contDiff_const))
  have hIH : Function.LeftInverse I H := by
    intro y
    have he : (H y, ψ (ell + a)) = Q (y, ell + a) := Prod.ext rfl (hQ (y, ell + a)).symm
    dsimp only [I]
    rw [he, Q.symm_apply_apply]
  have hβder (t : ℝ) : deriv β t ≠ 0 := by
    intro hzero
    have hd := ((hI.differentiable (by simp)) (β t)).hasFDerivAt.comp_hasDerivAt t
      ((hβ.differentiable (by simp)) t).hasDerivAt
    have he : I ∘ β = f := funext (fun t => hIH (f t))
    rw [he, hzero, map_zero] at hd
    exact hdf t hd.deriv
  have hβinj : InjOn β (Icc 0 1) := by
    intro t ht u hu he
    exact hfinj ht hu (hIH.injective he)
  have hβ₀ : β 0 = α (-1) v₁ := by
    change H (f 0) = _
    rw [hf₀]
    simpa only [neg_one_mul] using hend (-1) (by simp)
  have hβ₁ : β 1 = α 1 v₁ := by
    change H (f 1) = _
    rw [hf₁]
    simpa only [one_mul] using hend 1 (by simp)
  have hβimage : β '' Icc 0 1 = H '' C := by rw [image_comp, hfimage]
  have hgerm₀ : β =ᶠ[𝓝 0] fun t => α (-1) (R (β t)) := by
    exact saddle_bottom_reference_arc_seam_germ B G T Q ψ hQ hs hτ (by norm_num) hσ hr
      (u₀ := -k) ⟨by linarith only [hk1], by linarith only [hk]⟩
      (by simpa using hk) hV (by simpa using hcurveV (-1) (by simp)) hside hO
      (by simpa using hseam (-1) (by simp)) hOunit hmodel hf.continuous hf₀ hfC'
  have hgerm₁ : β =ᶠ[𝓝 1] fun t => α 1 (R (β t)) := by
    exact saddle_bottom_reference_arc_seam_germ B G T Q ψ hQ hs hτ (by norm_num) hσ hr
      (u₀ := k) ⟨by linarith only [hk], hk1⟩ (by simpa using hk) hV
      (by simpa using hcurveV 1 (by simp)) hside hO
      (by simpa using hseam 1 (by simp)) hOunit hmodel hf.continuous hf₁ hfC'
  have hmeet₀ : ∀ v ∈ Icc (-v₀) v₁, ∀ t ∈ Icc (0 : ℝ) 1,
      α (-1) v = β t → t = 0 := by
    intro v hv t ht heq
    have hv₁ := hcontact (-1) (by simp) v hv (heq.symm ▸ (hβimage ▸ mem_image_of_mem β ht))
    apply hβinj ht (by constructor <;> norm_num)
    rw [← heq, hv₁, hβ₀]
  have hmeet₁ : ∀ v ∈ Icc (-v₀) v₁, ∀ t ∈ Icc (0 : ℝ) 1,
      α 1 v = β t → t = 1 := by
    intro v hv t ht heq
    have hv₁ := hcontact 1 (by simp) v hv (heq.symm ▸ (hβimage ▸ mem_image_of_mem β ht))
    apply hβinj ht (by constructor <;> norm_num)
    rw [← heq, hv₁, hβ₁]
  have hdisjoint : ∀ v ∈ Icc (-v₀) v₁, ∀ w ∈ Icc (-v₀) v₁, α (-1) v ≠ α 1 w := by
    intro v _ w _ heq
    have heA : A (B (lowerSaddleArm s a (-1) σ v), ell + a) =
        A (B (lowerSaddleArm s a 1 σ w), ell + a) := by
      apply Prod.ext heq
      rw [hA, hA]
    have he := congrArg Prod.fst (B.injective (congrArg Prod.fst (A.injective heA)))
    change -1 * Real.sqrt _ = 1 * Real.sqrt _ at he
    have hpos : 0 < Real.sqrt ((v ^ 2 - 2 * a) / (v ^ 2 + 2 * s)) :=
      Real.sqrt_pos.mpr (div_pos (by nlinarith [sq_nonneg v]) (by positivity))
    have hn := Real.sqrt_nonneg ((w ^ 2 - 2 * a) / (w ^ 2 + 2 * s))
    nlinarith only [he, hpos, hn]
  obtain ⟨g, u, v, hu, hv, hg, hdg, hinj, hgu, hgv, himage, hgerm⟩ :=
    exists_smooth_arc_attaching_ends hv₀₁ hβ hβder hβinj hαL.1 hαR.1 hαL.2.1 hαR.2.1
      hαL.2.2.1 hαR.2.2.1 hβ₀ hβ₁ hgerm₀ hgerm₁ hmeet₀ hmeet₁ hdisjoint
  exact ⟨g, u, v, hu, hv, hg, hdg, hinj, hgu, hgv, hβimage ▸ himage, hgerm⟩

private theorem saddle_cutoff_outer_level_germ
    {F : Type*} (B : (ℝ × ℝ) → F) (T : F × ℝ → F × ℝ)
    {c s h ε d τ σ : ℝ} (hs : 0 ≤ s) (hh1 : h < 1) (hτ : 0 ≤ τ)
    (hσ : σ ^ 2 = 1) {θ : ℝ × ℝ → ℝ}
    (hθ : ∀ t u, h / 2 ≤ |u| → θ (t, u) = 1)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (τ - q.1))), c + s + q.1)) :
    let O : Set (ℝ × ℝ) := {p | -ε < p.1 ∧ p.1 < d ∧ h / 2 < |p.2| ∧
      |p.2| < h ∧ 0 < p.1 + s * p.2 ^ 2}
    IsOpen O ∧ ∀ p ∈ O,
      T (B (saddleBandLevelCurve s p.1 σ p.2), c + s + p.1) =
        (B (saddleBandLevelCurve s τ σ p.2), c + s + p.1) := by
  intro O
  have hO : IsOpen O :=
    (isOpen_lt (continuous_const (y := -ε)) continuous_fst).inter
      ((isOpen_lt continuous_fst (continuous_const (y := d))).inter
        ((isOpen_lt (continuous_const (y := h / 2)) continuous_snd.abs).inter
          ((isOpen_lt continuous_snd.abs (continuous_const (y := h))).inter
            (isOpen_lt (continuous_const (y := (0 : ℝ)))
              (show Continuous (fun p : ℝ × ℝ => p.1 + s * p.2 ^ 2) by fun_prop)))))
  refine ⟨hO, ?_⟩
  rintro ⟨t, u⟩ ⟨htlo, hthi, huouter, huwidth, hrad⟩
  have hu : u ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (huwidth.trans hh1)
  have hlevel : (1 - (saddleBandLevelCurve s t σ u).1 ^ 2) *
      ((saddleBandLevelCurve s t σ u).2 ^ 2 + 2 * s) / 2 = s + t := by
    simpa only [zero_add] using saddleBandLevelCurve_height_of_nonneg hrad.le hσ hu (0 : ℝ)
  have hzV : (t, saddleBandLevelCurve s t σ u) ∈ V := hKV ⟨⟨htlo.le, hthi.le⟩, huwidth.le, hlevel⟩
  have heq := hTmodel (t, saddleBandLevelCurve s t σ u) hzV
  change T (B (saddleBandLevelCurve s t σ u), c + s + t) =
    (B (saddleBandCurve (saddleBandLevelCurve s t σ u) (θ (t, u) * (τ - t))), c + s + t) at heq
  rw [hθ t u huouter.le, one_mul,
    saddleBandCurve_saddleBandLevelCurve hrad (add_nonneg hτ (mul_nonneg hs (sq_nonneg u))) hσ hu] at heq
  exact heq

private theorem exists_smooth_saddle_cutoff_bottom_arc
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (θ : ℝ × ℝ → ℝ) (ψ : ℝ → ℝ)
    (hT : ∀ p, (T p).2 = p.2) (hQ : ∀ p, (Q p).2 = ψ p.2)
    {s a j ℓ t₀ δ σ h k ρ r v₀ ε d : ℝ}
    (hs : 0 < s) (ha : a < 0) (ht₀ : 0 < t₀) (ht₀δ : t₀ < δ)
    (hσ : σ ^ 2 = 1) (hk : 0 < k) (hhalfk : h / 2 < k) (hkh : k < h) (hh1 : h < 1)
    (hεa : -ε < a) (had : a < d)
    (hak : 0 < a + s * k ^ 2) (hr : 0 < r) (hv₀ : 0 < v₀)
    (hv₀j : v₀ ^ 2 / 2 < j) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hθ : ∀ t u, h / 2 ≤ |u| → θ (t, u) = 1)
    (hcurve : B '' (saddleBandLevelCurve s t₀ σ '' Icc (-k) k) ⊆ G '' sphere 0 r)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ b < t₀, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + b}) ⊆
          (G '' closedBall 0 r)ᶜ)
    {Vside : Set (ℝ × ℝ)} (hVside : IsOpen Vside)
    (hcurveVside : ∀ ξ ∈ ({-1, 1} : Set ℝ), saddleBandLevelCurve s t₀ σ (ξ * k) ∈ Vside)
    (hcapSide : ∀ z ∈ Vside, B z ∈ G '' closedBall 0 r ↔
      s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {Vraw : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ Vraw)
    (hTraw : ∀ q ∈ Vraw, T (B q.2, ℓ + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), ℓ + q.1)) :
    let q : (ℝ × ℝ) → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-k) k)
    let S := ((fun z => ((T (B z, ℓ + q z)).1, q z)) '' R) ∪ C ×ˢ Icc a j
    let P : (ℝ × ℝ) → Schoenflies.Plane := fun z => (Q (T (B z, ℓ + q z))).1
    let v₁ := Real.sqrt (2 * (a + s * k ^ 2) / (1 - k ^ 2))
    let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (∀ z ∈ R, |z.1| = k → 0 < σ * z.2) →
    (∀ z ∈ R, T (B z, ℓ + q z) =
      (B (saddleBandCurve z (θ (q z, z.1) * (t₀ - q z))), ℓ + q z)) →
    (∀ z ∈ R, -v₀ ≤ σ * (B.symm (T (B z, ℓ + q z)).1).2) →
    (∀ z ∈ R, (1 - (B.symm (T (B z, ℓ + q z)).1).1 ^ 2) *
      ((B.symm (T (B z, ℓ + q z)).1).2 ^ 2 + 2 * s) / 2 ≤ s + t₀) →
    InjOn (fun p : Schoenflies.Plane × ℝ => (Q (p.1, ℓ + p.2)).1) S →
    let Bottom := ((P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁)) ∪
          ((fun y => (Q (y, ℓ + a)).1) '' C) ∪
          (P '' (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁)))
    ∃ g : ℝ → Schoenflies.Plane, ∃ u v : ℝ,
      u < 0 ∧ 1 < v ∧ ContDiff ℝ ∞ g ∧ (∀ t, deriv g t ≠ 0) ∧
      InjOn g (Icc u v) ∧ g u = P (-u₀, -(σ * v₀)) ∧
      g v = P (u₀, -(σ * v₀)) ∧ g '' Icc u v = Bottom ∧
      (∃ D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ, StrictMono D₀ ∧ StrictAnti D₁ ∧
        D₀ u = -v₀ ∧ D₁ v = -v₀ ∧
        g =ᶠ[𝓝 u] (fun t => P (lowerSaddleArm s a (-1) σ (D₀ t))) ∧
        g =ᶠ[𝓝 v] (fun t => P (lowerSaddleArm s a 1 σ (D₁ t)))) := by
  intro q R C S P v₁ u₀ hside hmodel hbottom henergy hproj
  let O : Set (ℝ × ℝ) := {p | -ε < p.1 ∧ p.1 < d ∧ h / 2 < |p.2| ∧
    |p.2| < h ∧ 0 < p.1 + s * p.2 ^ 2}
  have hTraw' : ∀ q ∈ Vraw, T (B q.2, (ℓ - s) + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), (ℓ - s) + s + q.1) := by
    simpa only [sub_add_cancel] using hTraw
  obtain ⟨hO, hOmodel'⟩ := saddle_cutoff_outer_level_germ B T hs.le hh1 ht₀.le hσ hθ hKV hTraw'
  change IsOpen O at hO
  have hOmodel : ∀ p ∈ O, T (B (saddleBandLevelCurve s p.1 σ p.2), ℓ + p.1) =
      (B (saddleBandLevelCurve s t₀ σ p.2), ℓ + p.1) := by
    simpa only [sub_add_cancel] using hOmodel'
  have hOunit : ∀ p ∈ O, p.2 ∈ Ioo (-1 : ℝ) 1 ∧ 0 < p.1 + s * p.2 ^ 2 := by
    intro p hp
    exact ⟨abs_lt.mp (hp.2.2.2.1.trans hh1), hp.2.2.2.2⟩
  have hseam : ∀ ξ ∈ ({-1, 1} : Set ℝ), (a, ξ * k) ∈ O := by
    intro ξ hξ
    have hξsq : ξ ^ 2 = 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hξ
      rcases hξ with rfl | rfl <;> norm_num
    have hξabs : |ξ| = 1 := by rcases sq_eq_one_iff.mp hξsq with rfl | rfl <;> norm_num
    have habs : |ξ * k| = k := by rw [abs_mul, hξabs, one_mul, abs_of_pos hk]
    refine ⟨hεa, had, ?_, ?_, ?_⟩
    · rwa [habs]
    · rwa [habs]
    · simpa only [mul_pow, hξsq, one_mul] using hak
  have hθk : ∀ t u, k ≤ |u| → θ (t, u) = 1 := fun t u hu => hθ t u (hhalfk.le.trans hu)
  have hk1 : k < 1 := hkh.trans hh1
  have haj : a ≤ j := by nlinarith [sq_nonneg v₀]
  have hparams := lower_saddle_boundary_parameters hs ha hσ hk hk1 hak hv₀ hv₀j
    (fun z hz hv ha hj heq => hside z ⟨hz, hv, ha, hj⟩ heq)
  change 0 < v₁ ∧ v₀ < v₁ ∧ 0 < u₀ ∧ u₀ < k ∧
    v₁ ^ 2 = 2 * (a + s * k ^ 2) / (1 - k ^ 2) ∧
      u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s) at hparams
  obtain ⟨hv₁, hv₀₁, hu₀, hu₀k, hv₁sq, hu₀sq⟩ := hparams
  let f : (ℝ × ℝ) → Schoenflies.Plane × ℝ := fun z => ((T (B z, ℓ + q z)).1, q z)
  let H : Schoenflies.Plane → Schoenflies.Plane := fun y => (Q (y, ℓ + a)).1
  have hfS {z : ℝ × ℝ} (hz : z ∈ R) : f z ∈ S := Or.inl ⟨z, hz, rfl⟩
  have hcS {y : Schoenflies.Plane} (hy : y ∈ C) : (y, a) ∈ S :=
    Or.inr ⟨hy, le_rfl, haj⟩
  have hheight {z : ℝ × ℝ} (hz : z ∈ R) : (T (B z, ℓ + q z)).2 = ℓ + q z := by
    rw [hmodel z hz]
  have hP {z : ℝ × ℝ} (hz : z ∈ R) : P z = (Q ((f z).1, ℓ + (f z).2)).1 := by
    apply congrArg (fun p : Schoenflies.Plane × ℝ => (Q p).1)
    exact Prod.ext rfl (hheight hz)
  have hinj : InjOn P R := by
    intro z hz w hw heq
    have hf := hproj (hfS hz) (hfS hw) ((hP hz).symm.trans (heq.trans (hP hw)))
    have ht : T (B z, ℓ + q z) = T (B w, ℓ + q w) := by
      apply Prod.ext
      · change (f z).1 = (f w).1
        exact congrArg Prod.fst hf
      · rw [hheight hz, hheight hw]
        exact congrArg (fun x : ℝ => ℓ + x) (congrArg Prod.snd hf)
    exact B.injective (congrArg Prod.fst (T.injective ht))
  have hHinj : InjOn H C := by
    intro y hy z hz heq
    exact congrArg Prod.fst (hproj (hcS hy) (hcS hz) heq)
  have hH : Continuous H := (Q.continuous.comp (continuous_id.prodMk continuous_const)).fst
  have hC := isArcBetween_reference_circle_compl_selected B G hs.le ht₀ hk hk1 hr hcurve
  have hHC := hC.image_of_injOn Subset.rfl hH.continuousOn hHinj
  have hend (τ : ℝ) (hτ : τ = -1 ∨ τ = 1) :
      H (B (saddleBandLevelCurve s t₀ σ (τ * k))) = P (τ * k, σ * v₁) := by
    have hτsq : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have habsτ : |τ| = 1 := by rcases hτ with rfl | rfl <;> norm_num
    have htop := lowerSaddleArm_right_endpoint (τ := τ) (σ := σ) hs hk.le hk1 hv₁sq
    have hz : (τ * k, σ * v₁) ∈ R := by
      rw [← htop]
      exact lowerSaddleArm_mem_half_band hs ha hτsq hσ hk.le hk1 hv₀₁.le hv₁sq haj
        ⟨by linarith, le_rfl⟩
    have hqa : q (τ * k, σ * v₁) = a := by
      rw [← htop]
      exact (lowerSaddleArm_properties hs ha hτsq hσ).2.2 v₁ |>.2.2
    have hunit : τ * k ∈ Ioo (-1 : ℝ) 1 := by
      rcases hτ with rfl | rfl <;> constructor <;> simp only [neg_one_mul, one_mul] <;> linarith
    have hcur : saddleBandLevelCurve s a σ (τ * k) = (τ * k, σ * v₁) := by
      simp only [saddleBandLevelCurve, mul_pow, hτsq, one_mul]
      rfl
    have hrad : 0 < a + s * (τ * k) ^ 2 := by simpa only [mul_pow, hτsq, one_mul] using hak
    have hshift := saddleBandCurve_saddleBandLevelCurve hrad
      (add_pos_of_pos_of_nonneg ht₀ (mul_nonneg hs.le (sq_nonneg (τ * k)))).le hσ hunit
    rw [hcur] at hshift
    dsimp only [P, H]
    rw [hmodel _ hz, hqa, hθk a (τ * k) (by simp only [abs_mul, habsτ, one_mul, abs_of_pos hk, le_refl]),
      one_mul, hshift]
  have hCactual : Schoenflies.IsArcBetween (H '' C) (P (-k, σ * v₁)) (P (k, σ * v₁)) := by
    have hl := hend (-1) (Or.inl rfl)
    have hr := hend 1 (Or.inr rfl)
    simp only [neg_one_mul, one_mul] at hl hr
    simpa only [hl, hr] using hHC
  let E : Set (ℝ × ℝ) := (fun z => B.symm (T (B z, ℓ + q z)).1) '' R
  have hcoord (z : ℝ × ℝ) (hz : z ∈ R) :
      (B.symm (T (B z, ℓ + q z)).1).1 = z.1 := by
    rw [hmodel z hz, B.symm_apply_apply]
    rfl
  have hcapInter := saddle_lower_band_inter_cap_circle_subset B G hs.le ht₀ ht₀δ hσ hh1 hkh
    hv₀.le hv₀t hupper hclear (K := E)
    (by rintro z ⟨w, hw, rfl⟩; rw [hcoord w hw]; exact hw.1)
    (by rintro z ⟨w, hw, rfl⟩; exact hbottom w hw)
    (by rintro z ⟨w, hw, rfl⟩; exact henergy w hw)
  have hcontact : ∀ z : ℝ × ℝ, |z.1| ≤ k → -v₀ ≤ σ * z.2 →
      a ≤ q z → q z ≤ j → P z ∈ H '' C →
        z = (-k, σ * v₁) ∨ z = (k, σ * v₁) := by
    intro z hzwidth hzbottom hzlower hzupper hzC
    have hz : z ∈ R := ⟨hzwidth, hzbottom, hzlower, hzupper⟩
    obtain ⟨y, hy, heq⟩ := hzC
    have hfeq := hproj (hfS hz) (hcS hy) ((hP hz).symm.trans heq.symm)
    have hfy : (T (B z, ℓ + q z)).1 = y := congrArg Prod.fst hfeq
    have hqa : q z = a := congrArg Prod.snd hfeq
    have hyE : y ∈ B '' E := by
      refine ⟨B.symm y, ?_, B.apply_symm_apply y⟩
      exact ⟨z, hz, congrArg B.symm hfy⟩
    obtain ⟨w, ⟨u, hu, huw⟩, hwy⟩ := hcapInter ⟨hyE, hy.1⟩
    have huy : B (saddleBandLevelCurve s t₀ σ u) = y := by rw [huw]; exact hwy
    have hzu : z.1 = u := by
      have he : B.symm y = saddleBandLevelCurve s t₀ σ u := by rw [← huy, B.symm_apply_apply]
      have hc := hcoord z hz
      rw [hfy, he] at hc
      exact hc.symm
    have hn : u ∉ Ioo (-k) k := by
      intro huopen
      exact hy.2 ⟨_, ⟨u, huopen, rfl⟩, huy⟩
    have huend : u = -k ∨ u = k := by
      by_cases hl : u = -k
      · exact Or.inl hl
      · right
        by_contra hr
        exact hn ⟨lt_of_le_of_ne hu.1 (Ne.symm hl), lt_of_le_of_ne hu.2 hr⟩
    have hwidth : |z.1| = k := by
      rw [hzu]
      rcases huend with rfl | rfl <;> simp only [abs_neg, abs_of_pos hk]
    have hpos := hside z hz hwidth
    have hunit : z.1 ∈ Ioo (-1 : ℝ) 1 := by
      have hh := abs_le.mp hzwidth
      constructor <;> linarith [hh.1, hh.2]
    have hden : 1 - z.1 ^ 2 ≠ 0 := by nlinarith [hunit.1, hunit.2]
    have hcur := saddleBandCurve_eq_saddleBandLevelCurve (s := s) (t := 0) hσ hden hpos (by simp)
    simp only [saddleBandCurve_zero, add_zero] at hcur
    change z = saddleBandLevelCurve s (q z) σ z.1 at hcur
    rw [hqa, hzu] at hcur
    rcases huend with rfl | rfl
    · left
      simpa only [saddleBandLevelCurve, neg_sq] using hcur
    · right
      exact hcur
  let A := T.trans Q
  let α : ℝ → ℝ → Schoenflies.Plane :=
    fun ξ v => (A (B (lowerSaddleArm s a ξ σ v), ℓ + a)).1
  have hαP (ξ : ℝ) (hξ : ξ ∈ ({-1, 1} : Set ℝ)) (v : ℝ) :
      α ξ v = P (lowerSaddleArm s a ξ σ v) := by
    have hξsq : ξ ^ 2 = 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hξ
      rcases hξ with rfl | rfl <;> norm_num
    have he := ((lowerSaddleArm_properties hs ha hξsq hσ).2.2 v).2.2
    change q (lowerSaddleArm s a ξ σ v) = a at he
    dsimp only [α, A, P]
    rw [he]
    rfl
  have hends : ∀ ξ ∈ ({-1, 1} : Set ℝ),
      H (B (saddleBandLevelCurve s t₀ σ (ξ * k))) = α ξ v₁ := by
    intro ξ hξ
    rw [hαP ξ hξ, lowerSaddleArm_right_endpoint (τ := ξ) (σ := σ) hs hk.le hk1 hv₁sq]
    exact hend ξ (by simpa only [mem_insert_iff, mem_singleton_iff] using hξ)
  have hcontactarm : ∀ ξ ∈ ({-1, 1} : Set ℝ), ∀ v ∈ Icc (-v₀) v₁,
      α ξ v ∈ H '' C → v = v₁ := by
    intro ξ hξ v hv hmem
    have hξsq : ξ ^ 2 = 1 := by
      simp only [mem_insert_iff, mem_singleton_iff] at hξ
      rcases hξ with rfl | rfl <;> norm_num
    have hz := lowerSaddleArm_mem_half_band hs ha hξsq hσ hk.le hk1 hv₀₁.le hv₁sq haj hv
    change lowerSaddleArm s a ξ σ v ∈ R at hz
    rw [hαP ξ hξ] at hmem
    have hc := hcontact _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2 hmem
    have hread := ((lowerSaddleArm_properties hs ha hξsq hσ).2.2 v).2.1
    rcases hc with hc | hc <;>
      have he := congrArg (fun z : ℝ × ℝ => σ * z.2) hc <;>
      simpa only [hread, ← mul_assoc, ← pow_two, hσ, one_mul] using he
  obtain ⟨g, u, v, hu, hv, hg, hdg, hinj, hgu, hgv, himage, D₀, D₁,
      hm₀, hm₁, hDu, hDv, hgerm₀, hgerm₁⟩ :=
    exists_smooth_parameter_saddle_bottom_boundary B G T Q ψ hT hQ hs ha ht₀ hσ hr hk hk1
      (by linarith only [hv₀, hv₀₁]) hC (fun _ hy => hy.1)
      hVside hcurveVside hcapSide hO hseam hOunit hOmodel hends hcontactarm
  have hleft : α (-1) (-v₀) = P (-u₀, -(σ * v₀)) := by
    rw [hαP (-1) (by simp)]
    congr 1
    simp only [lowerSaddleArm, neg_sq, neg_one_mul, mul_neg, u₀]
  have hright : α 1 (-v₀) = P (u₀, -(σ * v₀)) := by
    rw [hαP 1 (by simp)]
    congr 1
    simp only [lowerSaddleArm, neg_sq, one_mul, mul_neg, u₀]
  have hαL : (α (-1) : ℝ → Schoenflies.Plane) = P ∘ lowerSaddleArm s a (-1) σ :=
    funext (hαP (-1) (by simp))
  have hαR : (α 1 : ℝ → Schoenflies.Plane) = P ∘ lowerSaddleArm s a 1 σ :=
    funext (hαP 1 (by simp))
  refine ⟨g, u, v, hu, hv, hg, hdg, hinj, hgu.trans hleft, hgv.trans hright, ?_,
    D₀, D₁, hm₀, hm₁, hDu, hDv, ?_, ?_⟩
  · change g '' Icc u v = α (-1) '' Icc (-v₀) v₁ ∪ H '' C ∪ α 1 '' Icc (-v₀) v₁ at himage
    simpa only [hαL, hαR, image_comp] using himage
  · change g =ᶠ[𝓝 u] (fun t => α (-1) (D₀ t)) at hgerm₀
    simpa only [hαL, Function.comp_def] using hgerm₀
  · change g =ᶠ[𝓝 v] (fun t => α 1 (D₁ t)) at hgerm₁
    simpa only [hαR, Function.comp_def] using hgerm₁
private theorem hasDerivAt_negative_saddle_level_second
    {s a u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) (hrad : 0 < a + s * u ^ 2) :
    HasDerivAt (fun x => -Real.sqrt (2 * (a + s * x ^ 2) / (1 - x ^ 2)))
      (-(4 * u * (s + a) / (1 - u ^ 2) ^ 2) /
        (2 * Real.sqrt (2 * (a + s * u ^ 2) / (1 - u ^ 2)))) u := by
  have hden : 0 < 1 - u ^ 2 := by nlinarith only [hu.1, hu.2]
  have hr : 0 < 2 * (a + s * u ^ 2) / (1 - u ^ 2) :=
    div_pos (mul_pos (by norm_num) hrad) hden
  have hn : HasDerivAt (fun x : ℝ => 2 * (a + s * x ^ 2)) (4 * s * u) u := by
    exact ((((hasDerivAt_id u).pow 2).const_mul s).const_add a |>.const_mul 2).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, mul_one]; ring)
  have hd : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * u) u := by
    exact (((hasDerivAt_id u).pow 2).const_sub 1).congr_deriv
      (by simp only [id_eq, Nat.cast_ofNat, mul_one]; ring)
  have hdiv : HasDerivAt (fun x : ℝ => 2 * (a + s * x ^ 2) / (1 - x ^ 2))
      (4 * u * (s + a) / (1 - u ^ 2) ^ 2) u :=
    (hn.div hd hden.ne').congr_deriv (by congr 1; ring)
  exact ((hdiv.sqrt hr.ne').neg).congr_deriv (by rw [neg_div])

private theorem negative_saddle_level_second_endpoint_data
    {s a v₀ u₀ : ℝ} (hs : 0 < s) (hv₀ : 0 < v₀)
    (hu₀ : 0 < u₀) (hu₀1 : u₀ < 1)
    (hlevel : (1 - u₀ ^ 2) * (v₀ ^ 2 + 2 * s) / 2 - s = a) :
    let V : Set ℝ := {u | u ∈ Ioo (-1 : ℝ) 1 ∧ 0 < a + s * u ^ 2}
    let f : ℝ → ℝ := fun u => -Real.sqrt (2 * (a + s * u ^ 2) / (1 - u ^ 2))
    IsOpen V ∧ -u₀ ∈ V ∧ u₀ ∈ V ∧ ContDiffOn ℝ ∞ f V ∧
      f (-u₀) = -v₀ ∧ f u₀ = -v₀ ∧
      0 < deriv f (-u₀) ∧ deriv f u₀ < 0 := by
  intro V f
  have hden : 0 < 1 - u₀ ^ 2 := by nlinarith only [hu₀, hu₀1]
  have hsa : 0 < s + a := by nlinarith only [hlevel, mul_pos hden (by positivity : 0 < v₀ ^ 2 + 2 * s)]
  have hrad : 0 < a + s * u₀ ^ 2 := by
    have hp := mul_pos hden (sq_pos_of_pos hv₀)
    nlinarith only [hlevel, hp]
  have huunit : u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [hu₀], hu₀1⟩
  have hnegunit : -u₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [hu₀1], by linarith only [hu₀]⟩
  have hneg : -u₀ ∈ V := ⟨hnegunit, by simpa only [neg_sq] using hrad⟩
  have hpos : u₀ ∈ V := ⟨huunit, hrad⟩
  have hV : IsOpen V := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ)))
      (show Continuous (fun u : ℝ => a + s * u ^ 2) by fun_prop))
  have hdenV : ∀ u ∈ V, 0 < 1 - u ^ 2 := by
    intro u hu
    nlinarith only [hu.1.1, hu.1.2]
  have hradV : ∀ u ∈ V, 0 < 2 * (a + s * u ^ 2) / (1 - u ^ 2) :=
    fun u hu => div_pos (mul_pos (by norm_num) hu.2) (hdenV u hu)
  have hf : ContDiffOn ℝ ∞ f V := by
    apply ContDiffOn.neg
    apply ContDiffOn.sqrt
    · exact (contDiffOn_const.mul (contDiffOn_const.add
        (contDiffOn_const.mul (contDiffOn_id.pow 2)))).div
        (contDiffOn_const.sub (contDiffOn_id.pow 2)) (fun u hu => (hdenV u hu).ne')
    · exact fun u hu => (hradV u hu).ne'
  have hratio : 2 * (a + s * u₀ ^ 2) / (1 - u₀ ^ 2) = v₀ ^ 2 := by
    apply (div_eq_iff hden.ne').mpr
    nlinarith only [hlevel]
  have hfpos : f u₀ = -v₀ := by
    dsimp only [f]
    rw [hratio, Real.sqrt_sq hv₀.le]
  have hfneg : f (-u₀) = -v₀ := by simpa only [f, neg_sq] using hfpos
  have hdl := hasDerivAt_negative_saddle_level_second hnegunit hneg.2
  have hdr := hasDerivAt_negative_saddle_level_second huunit hrad
  refine ⟨hV, hneg, hpos, hf, hfneg, hfpos, ?_, ?_⟩
  · rw [hdl.deriv]
    have hn : 4 * (-u₀) * (s + a) / (1 - (-u₀) ^ 2) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [hu₀]) hsa)
        (sq_pos_of_ne_zero (hdenV _ hneg).ne')
    exact div_pos (neg_pos.mpr hn) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hradV _ hneg)))
  · rw [hdr.deriv]
    have hn : 0 < 4 * u₀ * (s + a) / (1 - u₀ ^ 2) ^ 2 :=
      div_pos (mul_pos (by positivity) hsa) (sq_pos_of_ne_zero hden.ne')
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hn)
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr (hradV _ hpos)))
private theorem negative_saddle_level_eq_bottom_arm
    {s a ξ σ u : ℝ} (hs : 0 < s) (hξ : ξ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hrad : 0 < a + s * u ^ 2) (hsgn : 0 < ξ * u) :
    saddleBandLevelCurve s a (-σ) u = lowerSaddleArm s a ξ σ
      (-Real.sqrt (2 * (a + s * u ^ 2) / (1 - u ^ 2))) := by
  have hσneg : (-σ) ^ 2 = 1 := by simpa only [neg_sq] using hσ
  have hlevel := saddleBandLevelCurve_height_of_nonneg hrad.le hσneg hu (0 : ℝ)
  simp only [zero_add] at hlevel
  have he := eq_lowerSaddleArm_of_level (a := a) hs hξ hσ
    (z := saddleBandLevelCurve s a (-σ) u) hsgn (by linarith only [hlevel])
  have hsecond : σ * (saddleBandLevelCurve s a (-σ) u).2 =
      -Real.sqrt (2 * (a + s * u ^ 2) / (1 - u ^ 2)) := by
    simp only [saddleBandLevelCurve, mul_neg, ← mul_assoc, ← pow_two, hσ, neg_one_mul]
  rw [hsecond] at he
  exact he

private theorem exists_smooth_bottom_arc_eq_negative_level
    {P : (ℝ × ℝ) → Schoenflies.Plane} {g : ℝ → Schoenflies.Plane}
    {s a σ v₀ u₀ u v : ℝ} (hs : 0 < s) (hσ : σ ^ 2 = 1)
    (hv₀ : 0 < v₀) (hu₀ : 0 < u₀) (hu₀1 : u₀ < 1)
    (hlevel : (1 - u₀ ^ 2) * (v₀ ^ 2 + 2 * s) / 2 - s = a)
    (huv : u < v) (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, deriv g t ≠ 0)
    (hginj : InjOn g (Icc u v))
    (D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ) (hm₀ : StrictMono D₀) (hm₁ : StrictAnti D₁)
    (hD₀ : D₀ u = -v₀) (hD₁ : D₁ v = -v₀)
    (hg₀ : g =ᶠ[𝓝 u] (fun t => P (lowerSaddleArm s a (-1) σ (D₀ t))))
    (hg₁ : g =ᶠ[𝓝 v] (fun t => P (lowerSaddleArm s a 1 σ (D₁ t)))) :
    ∃ β : ℝ → Schoenflies.Plane, ContDiff ℝ ∞ β ∧ (∀ t, deriv β t ≠ 0) ∧
      InjOn β (Icc (-u₀) u₀) ∧ β '' Icc (-u₀) u₀ = g '' Icc u v ∧
      β =ᶠ[𝓝 (-u₀)] (fun x => P (saddleBandLevelCurve s a (-σ) x)) ∧
      β =ᶠ[𝓝 u₀] (fun x => P (saddleBandLevelCurve s a (-σ) x)) := by
  obtain ⟨hV, haV, hbV, hf, hfa, hfb, hd₀, hd₁⟩ :=
    negative_saddle_level_second_endpoint_data hs hv₀ hu₀ hu₀1 hlevel
  obtain ⟨β, hβ, hβd, hβinj, hβimage, hβa, hβb⟩ :=
    DifferentialGeometry.Topology.exists_smooth_arc_eq_endpoint_parameters
      (α₀ := fun t => P (lowerSaddleArm s a (-1) σ t))
      (α₁ := fun t => P (lowerSaddleArm s a 1 σ t))
      (show -u₀ < u₀ by linarith only [hu₀]) huv hg hgd hginj D₀ D₁ hm₀ hm₁
      hV haV hbV hf (hfa.trans hD₀.symm) (hfb.trans hD₁.symm) hd₀ hd₁ hg₀ hg₁
  refine ⟨β, hβ, hβd, hβinj, hβimage, ?_, ?_⟩
  · filter_upwards [hβa, hV.mem_nhds haV,
      (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (show -u₀ < (0 : ℝ) by linarith only [hu₀])))] with x hx hVx hneg
    exact hx.trans (congrArg P (negative_saddle_level_eq_bottom_arm hs (by norm_num)
      hσ hVx.1 hVx.2 (by simpa only [neg_one_mul, neg_pos, mem_Iio] using hneg)).symm)
  · filter_upwards [hβb, hV.mem_nhds hbV,
      (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hu₀))] with x hx hVx hpos
    exact hx.trans (congrArg P (negative_saddle_level_eq_bottom_arm hs (by norm_num)
      hσ hVx.1 hVx.2 (by simpa only [one_mul, mem_Ioi] using hpos)).symm)
private theorem actual_saddle_cutoff_bottom_collar
    {P : (ℝ × ℝ) → Schoenflies.Plane} {g : ℝ → Schoenflies.Plane}
    (Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (ψ : ℝ ≃ₘ[ℝ] ℝ) {K : Set (Schoenflies.Plane × ℝ)} (hK : IsCompact K)
    {Cboundary : Set Schoenflies.Plane}
    (hfrontier : frontier ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) = Cboundary)
    {OQ : Set Schoenflies.Plane} (hOQ : IsOpen OQ) {gQ : Schoenflies.Plane → ℝ}
    (hgQ : ContDiffOn ℝ ∞ gQ OQ) {WQ : Set (Schoenflies.Plane × ℝ)}
    (hKW : Q '' K ⊆ WQ) (hWQO : WQ ⊆ {p | p.1 ∈ OQ})
    {s a σ v₀ ell k j u v : ℝ} (hs : 0 < s) (ha : a < 0) (hσ : σ ^ 2 = 1)
    (hv₀ : 0 < v₀) (hk : 0 < k) (hk1 : k < 1) (hak : 0 < a + s * k ^ 2)
    (hv₀j : v₀ ^ 2 / 2 < j) (huv : u < v)
    (hg : ContDiff ℝ ∞ g) (hgd : ∀ t, deriv g t ≠ 0) (hginj : InjOn g (Icc u v))
    (hgC : g '' Icc u v ⊆ Cboundary)
    (hbottom : ∀ x ∈ g '' Icc u v, gQ x = ψ (ell + a) ∧ fderiv ℝ gQ x ≠ 0)
    (D₀ D₁ : ℝ ≃ₘ[ℝ] ℝ) (hm₀ : StrictMono D₀) (hm₁ : StrictAnti D₁)
    (hD₀ : D₀ u = -v₀) (hD₁ : D₁ v = -v₀)
    (hg₀ : g =ᶠ[𝓝 u] (fun t => P (lowerSaddleArm s a (-1) σ (D₀ t))))
    (hg₁ : g =ᶠ[𝓝 v] (fun t => P (lowerSaddleArm s a 1 σ (D₁ t)))) :
    let q : (ℝ × ℝ) → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (∀ z ∈ R, |z.1| = k → 0 < σ * z.2) →
    ∀ χ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Schoenflies.Plane)
        (ℝ × ℝ) Schoenflies.Plane ∞,
    (fun z : ℝ × ℝ => (q z, z.1)) '' {z ∈ R | σ * z.2 = -v₀} ⊆ χ.source →
    (χ : (ℝ × ℝ) → Schoenflies.Plane) =
      (fun p => P (saddleBandLevelCurve s p.1 (-σ) p.2)) →
    (∀ p ∈ χ.source, gQ (χ p) = ψ (ell + p.1)) →
    ∃ β : ℝ → Schoenflies.Plane,
      ContDiff ℝ ∞ β ∧ (∀ t, deriv β t ≠ 0) ∧ InjOn β (Icc (-u₀) u₀) ∧
      β '' Icc (-u₀) u₀ = g '' Icc u v ∧
      ∃ D : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Schoenflies.Plane)
          (ℝ × ℝ) Schoenflies.Plane ∞,
        {a} ×ˢ Icc (-u₀) u₀ ⊆ D.source ∧ D.target ⊆ OQ ∧
        (∀ x ∈ Icc (-u₀) u₀, D (a, x) = β x) ∧
        (∀ p ∈ D.source, gQ (D p) = ψ (ell + p.1)) ∧
        ∀ x ∈ ({-u₀, u₀} : Set ℝ), (D : (ℝ × ℝ) → Schoenflies.Plane) =ᶠ[𝓝 (a, x)] χ := by
  intro q R u₀ hside χ hχsource hχformula hχheight
  obtain ⟨_, _, hu₀, hu₀k, _, hu₀sq⟩ := lower_saddle_boundary_parameters hs ha hσ hk hk1 hak hv₀ hv₀j
    (fun z hz hv hl hj he => hside z ⟨hz, hv, hl, hj⟩ he)
  change 0 < u₀ at hu₀
  change u₀ < k at hu₀k
  change u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s) at hu₀sq
  have hden : 0 < v₀ ^ 2 + 2 * s := by positivity
  have hlevel : (1 - u₀ ^ 2) * (v₀ ^ 2 + 2 * s) / 2 - s = a := by
    have hm := (eq_div_iff hden.ne').mp hu₀sq
    nlinarith only [hm]
  obtain ⟨β, hβ, hβd, hβinj, hβimage, hβleft, hβright⟩ :=
    exists_smooth_bottom_arc_eq_negative_level hs hσ hv₀ hu₀ (hu₀k.trans hk1)
      hlevel huv hg hgd hginj D₀ D₁ hm₀ hm₁ hD₀ hD₁ hg₀ hg₁
  have hYclosed : IsClosed ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) :=
    (hK.image (Q.continuous.fst)).isClosed
  have hβO (x : ℝ) (hx : x ∈ Icc (-u₀) u₀) : β x ∈ OQ := by
    have hxg : β x ∈ g '' Icc u v := hβimage ▸ mem_image_of_mem β hx
    have hxf : β x ∈ frontier ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) :=
      hfrontier.symm ▸ hgC hxg
    have hxY : β x ∈ (fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K :=
      hYclosed.closure_eq ▸ frontier_subset_closure hxf
    obtain ⟨p, hp, hpx⟩ := hxY
    rw [← hpx]
    exact hWQO (hKW (mem_image_of_mem Q hp))
  have hβbottom (x : ℝ) (hx : x ∈ Icc (-u₀) u₀) :
      gQ (β x) = ψ (ell + a) ∧ fderiv ℝ gQ (β x) ≠ 0 :=
    hbottom (β x) (hβimage ▸ mem_image_of_mem β hx)
  have hcorners (x : ℝ) (hx : x ∈ ({-u₀, u₀} : Set ℝ)) :
      (a, x) ∈ χ.source ∧ β =ᶠ[𝓝 x] (fun y => χ (a, y)) := by
    have hxabs : |x| = u₀ := by
      rcases mem_insert_iff.mp hx with rfl | hh
      · exact abs_of_neg (neg_neg_of_pos hu₀) |>.trans (neg_neg u₀)
      · have hh' : x = u₀ := hh; subst x; exact abs_of_pos hu₀
    have hxsq : x ^ 2 = u₀ ^ 2 := by
      rw [← sq_abs x, hxabs]
    have hσv : σ * (-(σ * v₀)) = -v₀ := by
      rw [mul_neg, ← mul_assoc, ← pow_two, hσ, one_mul]
    have hq : q (x, -(σ * v₀)) = a := by
      simp only [q, hxsq, neg_sq, mul_pow, hσ, one_mul, hlevel]
    have hzin : (x, -(σ * v₀)) ∈ R := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change |x| ≤ k; rw [hxabs]; exact hu₀k.le
      · change -v₀ ≤ σ * (-(σ * v₀)); rw [hσv]
      · exact hq.ge
      · rw [hq]; nlinarith only [ha, hv₀j, sq_nonneg v₀]
    refine ⟨hχsource ⟨(x, -(σ * v₀)), ⟨hzin, hσv⟩, Prod.ext hq rfl⟩, ?_⟩
    have hgerm : β =ᶠ[𝓝 x] (fun y => P (saddleBandLevelCurve s a (-σ) y)) := by
      rcases mem_insert_iff.mp hx with rfl | hh
      · exact hβleft
      · have hh' : x = u₀ := hh; subst x; exact hβright
    simpa only [hχformula] using hgerm
  obtain ⟨D, hDs, hDt, hDb, hDh, hDχ⟩ := exists_partialDiffeomorph_height_arc_eq_corner_chart
    (by simp [Schoenflies.Plane]) ψ hOQ hgQ (show -u₀ < u₀ by linarith only [hu₀])
    hβ (fun x _ => hβd x) hβinj hβO hβbottom χ hχheight hcorners
  exact ⟨β, hβ, hβd, hβinj, hβimage, D, hDs, hDt, hDb, hDh, hDχ⟩


theorem projection_saddle_cutoff_region_eq_closure_inside
    {M : Type*} (e : M → Schoenflies.Plane × ℝ)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ)) (ψ : ℝ ≃ ℝ)
    (θ : ℝ × ℝ → ℝ) (κ : ContDiffBump (0 : ℝ))
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {V : Set (ℝ × (ℝ × ℝ))} {c s h ε d τ δ j σ ρ r v₀ b m : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hh1 : h < 1) (hε : 0 < ε)
    (hεh : ε < s * h ^ 2 / 16) (hτ : 0 < τ) (hτδ : τ < δ) (hτd : τ < d)
    (hj : j ∈ Ioo (τ / 2) τ) (hσ : σ ^ 2 = 1) (hr : 0 < r)
    (hv₀ : 0 < v₀) (hv₀τ : v₀ ^ 2 / 2 < τ / 4) (hκout : κ.rOut = h / 2)
    (hgraph : ∀ z ∈ U, e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hTheight : ∀ q, (T q).2 = q.2)
    (hθ01 : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1)
    (hθ1 : ∀ t u, τ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1)
    (hcurve : ∀ u ∈ Ioo (-h) h, B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ a < τ, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆ (G '' closedBall 0 r)ᶜ)
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hVreg : ∀ q ∈ V, θ (q.1, q.2.1) * (τ - q.1) = 0 ∨
      (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (τ - q.1)) / q.2.2 ^ 2))
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (τ - q.1))), c + s + q.1))
    (hbaseb : c + s + τ < b) (hbm : b < m) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    {Ucap : Set (Schoenflies.Plane × ℝ)}
    (hQcap : Q '' Ucap = {z : Schoenflies.Plane × ℝ | b ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2})
    {OQ : Set Schoenflies.Plane} (hOQ : IsOpen OQ)
    {gQ : Schoenflies.Plane → ℝ} (hgQ : ContDiffOn ℝ ∞ gQ OQ)
    {WQ : Set (Schoenflies.Plane × ℝ)} (hWQ : IsOpen WQ)
    (hWQO : WQ ⊆ {q | q.1 ∈ OQ})
    (hWQeq : WQ ∩ Q '' range (T ∘ e) = WQ ∩ {q | q.2 = gQ q.1}) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))
    let S := ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ C ×ˢ Icc (-ε / 2) j
    let K := ((fun p : Schoenflies.Plane × ℝ => (p.1, c + s + p.2)) '' S) ∪
      ((G '' sphere 0 r) ×ˢ Icc (c + s + j) b ∪ Ucap)
    let P := fun z : ℝ × ℝ => (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
    let Cboundary := P '' {z ∈ R | σ * z.2 = -v₀ ∨
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
      (fun y => (Q (y, c + s + (-ε / 2))).1) '' C
    IsCompact K → R ⊆ U →
    (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) →
    (∀ p ∈ J '' R, -v₀ ≤ σ * p.1.2 ∧
      (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - τ +
        κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - τ / 4) / (τ / 4))) * (τ - p.2)) = 0) →
    InjOn (fun q : Schoenflies.Plane × ℝ => (Q (q.1, c + s + q.2)).1) S →
    Q '' K ⊆ WQ →
    Schoenflies.IsJordanCurve Cboundary ∧
      (fun q : Schoenflies.Plane × ℝ => (Q q).1) '' K = closure (Schoenflies.inside Cboundary) ∧
      frontier ((fun q : Schoenflies.Plane × ℝ => (Q q).1) '' K) = Cboundary ∧
      let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * (-ε / 2)) / (v₀ ^ 2 + 2 * s))
      Schoenflies.IsCutPair Cboundary (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀)))
        (P '' {z ∈ R | σ * z.2 = -v₀})
        (P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
          (fun y => (Q (y, c + s + (-ε / 2))).1) '' C) := by
  intro R J C S K P Cboundary hK hRU hside hpoints hproj hKW
  have hzeroR : (0, 0) ∈ interior R := by
    apply saddle_half_band_strict_subset_interior
    norm_num
    exact ⟨by positivity, hv₀, by linarith only [hε], (half_pos hτ).trans hj.1⟩
  have hcoord (z : ℝ × ℝ) (hz : z ∈ R) : (J z).1.1 = z.1 :=
    (saddle_cutoff_half_band_coordinates_and_height B T hh.le hε.le
      (hj.2.trans hτd).le hj.2.le (fun q => (hθ01 q).2) hKV hVreg hTmodel z hz).1
  let v₁ := Real.sqrt (2 * (-ε / 2 + s * (5 * h / 8) ^ 2) / (1 - (5 * h / 8) ^ 2))
  let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * (-ε / 2)) / (v₀ ^ 2 + 2 * s))
  let Cexplicit := (P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀)) ∪
      ((P '' (lowerSaddleArm s (-ε / 2) (-1) σ '' Icc (-v₀) v₁)) ∪
        ((fun y => (Q (y, c + s + (-ε / 2))).1) '' C) ∪
        (P '' (lowerSaddleArm s (-ε / 2) 1 σ '' Icc (-v₀) v₁)))
  have hcut := actual_lower_boundary_application B G T Q θ hs hh hh1 hε hεh hτ hτδ hτd hj hσ hr hv₀ hv₀τ
    hθ01 (fun t u hu => hθ1 t u (Or.inr hu)) hcurve hupper hclear hKV hVreg hTmodel hside
    (fun p hp => (hpoints p hp).1) hproj
  change Schoenflies.IsCutPair Cexplicit (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀))) _ _ at hcut
  have hJord : Schoenflies.IsJordanCurve Cexplicit := by
    rw [← hcut.union_eq]
    exact Schoenflies.isJordanCurve_union hcut.fst hcut.snd (fun x hx hy => by
      have hm := hcut.inter_eq.subset ⟨hx, hy⟩
      simpa only [mem_insert_iff, mem_singleton_iff] using hm)
  have hwall := actual_reference_cylinder_application B T hs.le hh hh1 hτ hv₀.le hσ hε hεh
    (hj.2.trans hτd).le hθ1 hKV hTmodel (C := G '' sphere 0 r)
  have hinner := actual_source_projection_interior e B T Q hU hgraph hTheight hRU hzeroR
    hOQ hgQ hWQ hWQO hWQeq (C := C) (a := -ε / 2) (j := j)
    (Ucap := (G '' sphere 0 r) ×ˢ Icc (c + s + j) b ∪ Ucap) hKW
  change P '' interior R ⊆ interior (Prod.fst '' (Q '' K)) ∧
    (interior (Prod.fst '' (Q '' K))).Nonempty at hinner
  rw [image_image] at hinner
  change P '' interior R ⊆ interior ((fun q : Schoenflies.Plane × ℝ => (Q q).1) '' K) ∧
    (interior ((fun q : Schoenflies.Plane × ℝ => (Q q).1) '' K)).Nonempty at hinner
  have hP (z : ℝ × ℝ) : (Q (B (J z).1, c + s + (J z).2)).1 = P z := by
    apply congrArg (fun w : Schoenflies.Plane × ℝ => (Q w).1)
    apply Prod.ext
    · exact B.apply_symm_apply _
    · rw [hTheight]
      dsimp only [J]
      ring
  let A : ℝ → ℝ := fun t => (1 - Real.smoothTransition ((t - τ / 4) / (τ / 4))) * (τ - t)
  have hAj : A j = 0 := by
    change (1 - Real.smoothTransition ((j - τ / 4) / (τ / 4))) * (τ - j) = 0
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < τ / 4)).mpr (by linarith [hj.1])), sub_self, zero_mul]
  have hκzero (u : ℝ) (hu : h / 2 ≤ |u|) : κ u = 0 := by
    apply κ.zero_of_le_dist
    simpa only [hκout, dist_zero_right, Real.norm_eq_abs] using hu
  have hfront := frontier_projection_saddle_patch_subset B G Q ψ hs.le hτ hσ hh1
    (k := 5 * h / 8) (a := -ε / 2) (ℓ := c + s) (by linarith) (by linarith)
    (by linarith) hj hv₀.le (by nlinarith) hbaseb hbm hr.le hrsq hψ hψb hQfull hQcap hcurve hκzero hAj
    (J := J) hK
    (fun z hz => ⟨hcoord z hz, rfl, (hpoints (J z) ⟨z, hz, rfl⟩).1,
      (hpoints (J z) ⟨z, hz, rfl⟩).2⟩) hwall
    (by simpa only [hP] using hinner.1)
  have hparams := lower_saddle_boundary_parameters hs (by linarith : -ε / 2 < 0) hσ
    (k := 5 * h / 8) (by positivity) (by linarith) (by nlinarith [mul_pos hs (sq_pos_of_pos hh)])
    hv₀ (by linarith [hj.1]) (fun z hz hv ha hj heq => hside z ⟨hz, hv, ha, hj⟩ heq)
  change 0 < v₁ ∧ v₀ < v₁ ∧ 0 < u₀ ∧ u₀ < 5 * h / 8 ∧
    v₁ ^ 2 = 2 * (-ε / 2 + s * (5 * h / 8) ^ 2) / (1 - (5 * h / 8) ^ 2) ∧
    u₀ ^ 2 = (v₀ ^ 2 - 2 * (-ε / 2)) / (v₀ ^ 2 + 2 * s) at hparams
  have hboundary : frontier ((fun q : Schoenflies.Plane × ℝ => (Q q).1) '' K) ⊆ Cexplicit := by
    intro y hy
    rcases hfront hy with ⟨z, ⟨hz, hface⟩, rfl⟩ | hc
    · dsimp only
      rw [hP]
      have hf := saddle_half_band_lower_faces hs (by linarith : -ε / 2 < 0) hσ
        hparams.1.le hparams.2.2.1.le hparams.2.2.2.2.1 hparams.2.2.2.2.2
        (by positivity : 0 ≤ 5 * h / 8) (by linarith : 5 * h / 8 < 1) hz
      have hfaces' := hface.elim (fun h => Or.inr (hf.1 h)) (fun h => Or.inl (hf.2 h))
      rcases hfaces' with hf | hf | hf
      · exact Or.inl (mem_image_of_mem P hf)
      · exact Or.inr (Or.inl (Or.inl (mem_image_of_mem P hf)))
      · exact Or.inr (Or.inr (mem_image_of_mem P hf))
    · exact Or.inr (Or.inl (Or.inr hc))
  have hne : (interior ((fun q : Schoenflies.Plane × ℝ => (Q q).1) '' K)).Nonempty := by
    exact hinner.2
  have heq := PlanarJordan.eq_closure_inside_of_isCompact_of_frontier_subset
    (hK.image Q.continuous.fst) hJord hne hboundary
  have hfaces := saddle_half_band_lower_faces_eq (j := j) hs (by linarith : -ε / 2 < 0) hσ
    (by positivity : 0 ≤ 5 * h / 8) (by linarith : 5 * h / 8 < 1)
    hparams.1.le hparams.2.2.1.le hparams.2.1.le (by linarith [hj.1])
    (by linarith [hj.1]) hparams.2.2.2.1.le hparams.2.2.2.2.1 hparams.2.2.2.2.2
  have hnegativeEq : P '' {z ∈ R | σ * z.2 = -v₀} =
      P '' ((fun u : ℝ => (u, -(σ * v₀))) '' Icc (-u₀) u₀) := congrArg (P '' ·) hfaces.1
  have hbottomEq :
      P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
        (fun y => (Q (y, c + s + (-ε / 2))).1) '' C =
      (P '' (lowerSaddleArm s (-ε / 2) (-1) σ '' Icc (-v₀) v₁)) ∪
        ((fun y => (Q (y, c + s + (-ε / 2))).1) '' C) ∪
        (P '' (lowerSaddleArm s (-ε / 2) 1 σ '' Icc (-v₀) v₁)) := by
    rw [hfaces.2, image_union]
    exact union_right_comm _ _ _
  have hboundaryEq : Cexplicit = Cboundary := by
    have hsplit : {z ∈ R | σ * z.2 = -v₀ ∨
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} =
        {z ∈ R | σ * z.2 = -v₀} ∪
          {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} := by
      ext z
      simp only [mem_ofPred_eq, mem_union]
      tauto
    dsimp only [Cboundary]
    rw [hsplit, image_union, union_assoc, hnegativeEq, hbottomEq]
  rw [hboundaryEq] at hJord heq hcut
  refine ⟨hJord, heq, by rw [heq]; exact (Schoenflies.jordan_curve_theorem hJord).frontier_closure_inside, ?_⟩
  dsimp only
  rw [hnegativeEq, hbottomEq]
  exact hcut

theorem exists_partialDiffeomorph_saddle_cutoff_boundary
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    (T Q : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] (Schoenflies.Plane × ℝ))
    (θ : ℝ × ℝ → ℝ) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (hT : ∀ p, (T p).2 = p.2) (hQ : ∀ p, (Q p).2 = ψ p.2)
    {s a j ℓ t₀ δ σ h k ρ r v₀ ε d : ℝ}
    (hs : 0 < s) (ha : a < 0) (ht₀ : 0 < t₀) (ht₀δ : t₀ < δ)
    (hσ : σ ^ 2 = 1) (hk : 0 < k) (hhalfk : h / 2 < k) (hkh : k < h) (hh1 : h < 1)
    (hεa : -ε < a) (had : a < d)
    (hak : 0 < a + s * k ^ 2) (hr : 0 < r) (hv₀ : 0 < v₀)
    (hv₀j : v₀ ^ 2 / 2 < j) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hθ : ∀ t u, h / 2 ≤ |u| → θ (t, u) = 1)
    (hcurve : B '' (saddleBandLevelCurve s t₀ σ '' Icc (-k) k) ⊆ G '' sphere 0 r)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ b < t₀, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + b}) ⊆
          (G '' closedBall 0 r)ᶜ)
    {Vside : Set (ℝ × ℝ)} (hVside : IsOpen Vside)
    (hcurveVside : ∀ ξ ∈ ({-1, 1} : Set ℝ), saddleBandLevelCurve s t₀ σ (ξ * k) ∈ Vside)
    (hcapSide : ∀ z ∈ Vside, B z ∈ G '' closedBall 0 r ↔
      s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    {Vraw : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ Vraw)
    (hTraw : ∀ q ∈ Vraw, T (B q.2, ℓ + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), ℓ + q.1))
    {K : Set (Schoenflies.Plane × ℝ)} (hK : IsCompact K)
    {OQ : Set Schoenflies.Plane} (hOQ : IsOpen OQ) {gQ : Schoenflies.Plane → ℝ}
    (hgQ : ContDiffOn ℝ ∞ gQ OQ) {WQ : Set (Schoenflies.Plane × ℝ)}
    (hKW : Q '' K ⊆ WQ) (hWQO : WQ ⊆ {p | p.1 ∈ OQ})
    (hKgraph : ∀ p ∈ K, (Q p).2 = gQ (Q p).1)
    (hKheight : ∀ p ∈ K, ℓ + a ≤ p.2) :
    let q : (ℝ × ℝ) → ℝ := fun z => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-k) k)
    let S := ((fun z => ((T (B z, ℓ + q z)).1, q z)) '' R) ∪ C ×ˢ Icc a j
    let P : (ℝ × ℝ) → Schoenflies.Plane := fun z => (Q (T (B z, ℓ + q z))).1
    let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s))
    (∀ z ∈ R, |z.1| = k → 0 < σ * z.2) →
    (∀ z ∈ R, T (B z, ℓ + q z) =
      (B (saddleBandCurve z (θ (q z, z.1) * (t₀ - q z))), ℓ + q z)) →
    (∀ z ∈ R, -v₀ ≤ σ * (B.symm (T (B z, ℓ + q z)).1).2) →
    (∀ z ∈ R, (1 - (B.symm (T (B z, ℓ + q z)).1).1 ^ 2) *
      ((B.symm (T (B z, ℓ + q z)).1).2 ^ 2 + 2 * s) / 2 ≤ s + t₀) →
    InjOn (fun p : Schoenflies.Plane × ℝ => (Q (p.1, ℓ + p.2)).1) S →
    let Bottom := P '' {z ∈ R | q z = a} ∪ (fun y => (Q (y, ℓ + a)).1) '' C
    let N := P '' {z ∈ R | σ * z.2 = -v₀}
    let Cboundary := N ∪ Bottom
    (fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K =
      closure (Schoenflies.inside Cboundary) →
    Schoenflies.IsCutPair Cboundary (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀))) N Bottom →
    (∀ x ∈ Bottom, gQ x = ψ (ℓ + a) ∧ fderiv ℝ gQ x ≠ 0) →
    ∀ χ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Schoenflies.Plane)
        (ℝ × ℝ) Schoenflies.Plane ∞,
    (fun z : ℝ × ℝ => (q z, z.1)) '' {z ∈ R | σ * z.2 = -v₀} ⊆ χ.source →
    (χ : (ℝ × ℝ) → Schoenflies.Plane) =
      (fun p => P (saddleBandLevelCurve s p.1 (-σ) p.2)) →
    (∀ p ∈ χ.source, gQ (χ p) = ψ (ℓ + p.1)) →
    χ.toOpenPartialHomeomorph.IsImage
      {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2}
      ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) →
    ∃ β : ℝ → Schoenflies.Plane,
      ContDiff ℝ ∞ β ∧ (∀ t, deriv β t ≠ 0) ∧ InjOn β (Icc (-u₀) u₀) ∧
      β '' Icc (-u₀) u₀ = Bottom ∧
      β (-u₀) = P (-u₀, -(σ * v₀)) ∧ β u₀ = P (u₀, -(σ * v₀)) ∧
      ∃ D : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Schoenflies.Plane)
          (ℝ × ℝ) Schoenflies.Plane ∞,
        {a} ×ˢ Icc (-u₀) u₀ ⊆ D.source ∧ D.target ⊆ OQ ∧
        (∀ x ∈ Icc (-u₀) u₀, D (a, x) = β x) ∧
        (∀ p ∈ D.source, gQ (D p) = ψ (ℓ + p.1)) ∧
        D.toOpenPartialHomeomorph.IsImage
          {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2}
          ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) ∧
        (∀ x ∈ ({-u₀, u₀} : Set ℝ), (D : (ℝ × ℝ) → Schoenflies.Plane) =ᶠ[𝓝 (a, x)] χ) ∧
        ∃ η : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Schoenflies.Plane)
            (ℝ × ℝ) Schoenflies.Plane ∞,
          let K₀ := (fun u : ℝ => (v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * u ^ 2, u)) '' Icc (-u₀) u₀
          let K₁ := {a} ×ˢ Icc (-u₀) u₀
          K₀ ∪ K₁ ⊆ η.source ∧ η '' (K₀ ∪ K₁) = Cboundary ∧
          η.toOpenPartialHomeomorph.IsImage
            {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2}
            ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) ∧
          (∀ p ∈ η.source, gQ (η p) = ψ (ℓ + p.1)) ∧
          (∀ p ∈ K₀, (η : (ℝ × ℝ) → Schoenflies.Plane) =ᶠ[𝓝 p] χ) ∧
          (∀ p ∈ K₁, (η : (ℝ × ℝ) → Schoenflies.Plane) =ᶠ[𝓝 p] D) := by
  intro q R C S P u₀ hside hmodel hbottom henergy hproj Bottom N Cboundary
    hregion hcut hreg χ hχsource hχformula hχheight hχimage
  let v₁ := Real.sqrt (2 * (a + s * k ^ 2) / (1 - k ^ 2))
  have hk1 : k < 1 := hkh.trans hh1
  obtain ⟨hv₁, hv₀₁, hu₀, hu₀k, hv₁sq, hu₀sq⟩ :=
    lower_saddle_boundary_parameters hs ha hσ hk hk1 hak hv₀ hv₀j
      (fun z hz hv hl hj he => hside z ⟨hz, hv, hl, hj⟩ he)
  change 0 < u₀ at hu₀
  change u₀ < k at hu₀k
  change u₀ ^ 2 = (v₀ ^ 2 - 2 * a) / (v₀ ^ 2 + 2 * s) at hu₀sq
  have hfaces := saddle_half_band_lower_faces_eq hs ha hσ hk.le hk1 hv₁.le hu₀.le
    hv₀₁.le hv₀j.le (by nlinarith only [ha, hv₀j, sq_nonneg v₀]) hu₀k.le hv₁sq hu₀sq
  have hBottom : Bottom =
      (P '' (lowerSaddleArm s a (-1) σ '' Icc (-v₀) v₁)) ∪
        ((fun y => (Q (y, ℓ + a)).1) '' C) ∪
        (P '' (lowerSaddleArm s a 1 σ '' Icc (-v₀) v₁)) := by
    change P '' {z ∈ R | q z = a} ∪ _ = _
    rw [hfaces.2, image_union]
    exact union_right_comm _ _ _
  obtain ⟨g, u, v, hu, hv, hg, hgd, hginj, _, _, hgimage,
      D₀, D₁, hm₀, hm₁, hD₀, hD₁, hg₀, hg₁⟩ :=
    exists_smooth_saddle_cutoff_bottom_arc B G T Q θ ψ hT hQ hs ha ht₀ ht₀δ hσ
      hk hhalfk hkh hh1 hεa had hak hr hv₀ hv₀j hv₀t hθ hcurve hupper hclear
      hVside hcurveVside hcapSide hKV hTraw hside hmodel hbottom henergy hproj
  change g '' Icc u v = _ at hgimage
  have hgBottom : g '' Icc u v = Bottom := hgimage.trans hBottom.symm
  have hJord : Schoenflies.IsJordanCurve Cboundary := by
    rw [← hcut.union_eq]
    exact Schoenflies.isJordanCurve_union hcut.fst hcut.snd (fun x hx hy => by
      have hm := hcut.inter_eq.subset ⟨hx, hy⟩
      simpa only [mem_insert_iff, mem_singleton_iff] using hm)
  have hfrontier : frontier ((fun p : Schoenflies.Plane × ℝ => (Q p).1) '' K) = Cboundary := by
    rw [hregion]
    exact (Schoenflies.jordan_curve_theorem hJord).frontier_closure_inside
  obtain ⟨β, hβ, hβd, hβinj, hβimage, D, hDs, hDt, hDb, hDh, hDχ⟩ :=
    actual_saddle_cutoff_bottom_collar Q ψ hK hfrontier hOQ hgQ hKW hWQO
      hs ha hσ hv₀ hk hk1 hak hv₀j (by linarith only [hu, hv]) hg hgd hginj
      (hgBottom.symm ▸ hcut.snd_subset) (hgBottom.symm ▸ hreg)
      D₀ D₁ hm₀ hm₁ hD₀ hD₁ hg₀ hg₁ hside χ hχsource hχformula hχheight
  have hβBottom : β '' Icc (-u₀) u₀ = Bottom := hβimage.trans hgBottom
  have hden : 0 < v₀ ^ 2 + 2 * s := by positivity
  have hlevel : (1 - u₀ ^ 2) * (v₀ ^ 2 + 2 * s) / 2 - s = a := by
    have hm := (eq_div_iff hden.ne').mp hu₀sq
    nlinarith only [hm]
  have hcorners (x : ℝ) (hx : x ∈ ({-u₀, u₀} : Set ℝ)) :
      (a, x) ∈ χ.source ∧ β x = P (x, -(σ * v₀)) := by
    have hxabs : |x| = u₀ := by
      rcases hx with rfl | hx
      · simp only [abs_neg, abs_of_pos hu₀]
      · have he : x = u₀ := hx; subst x; exact abs_of_pos hu₀
    have hxsq : x ^ 2 = u₀ ^ 2 := by rw [← sq_abs x, hxabs]
    have hxI : x ∈ Icc (-u₀) u₀ := abs_le.mp hxabs.le
    have hσv : σ * (-(σ * v₀)) = -v₀ := by
      rw [mul_neg, ← mul_assoc, ← pow_two, hσ, one_mul]
    have hq : q (x, -(σ * v₀)) = a := by
      simp only [q, hxsq, neg_sq, mul_pow, hσ, one_mul, hlevel]
    have hz : (x, -(σ * v₀)) ∈ R := negative_edge_mem_half_band hs hσ hv₀j.le
      hu₀k.le hu₀sq hxI
    refine ⟨hχsource ⟨(x, -(σ * v₀)), ⟨hz, hσv⟩, Prod.ext hq rfl⟩, ?_⟩
    rw [← hDb x hxI, (hDχ x hx).self_of_nhds, hχformula]
    have hdenx : 0 < 1 - x ^ 2 := by nlinarith only [hxsq, hu₀, hu₀k.trans hk1]
    have hratio : 2 * (a + s * x ^ 2) / (1 - x ^ 2) = v₀ ^ 2 := by
      rw [hxsq] at hdenx ⊢
      apply (div_eq_iff hdenx.ne').mpr
      nlinarith only [hlevel]
    simp only [saddleBandLevelCurve, hratio, Real.sqrt_sq hv₀.le, neg_mul]
  let f : Schoenflies.Plane → ℝ := fun x => ψ.symm (gQ x) - ℓ
  have hf : ContDiffOn ℝ ∞ f OQ := (ψ.symm.contDiff.comp_contDiffOn hgQ).sub contDiffOn_const
  have hDf (p) (hp : p ∈ D.source) : f (D p) = p.1 := by
    simp only [f, hDh p hp, ψ.symm_apply_apply, add_sub_cancel_left]
  have hfreg (u) (hu : u ∈ Icc (-u₀) u₀) : fderiv ℝ f (β u) ≠ 0 := by
    have hO : β u ∈ OQ := hDb u hu ▸ hDt (D.map_source (hDs ⟨rfl, hu⟩))
    have hfd := (hf.contDiffAt (hOQ.mem_nhds hO)).differentiableAt (by simp)
    have hd := (ψ.contDiff.differentiable (by simp) (f (β u) + ℓ)).hasFDerivAt.comp (β u)
      (hfd.hasFDerivAt.add_const ℓ)
    have he : (fun y => ψ (f y + ℓ)) = gQ := by
      funext y; simp only [f, sub_add_cancel, ψ.apply_symm_apply]
    intro hz
    apply (hreg (β u) (hβBottom ▸ mem_image_of_mem β hu)).2
    change HasFDerivAt (fun y => ψ (f y + ℓ))
      ((fderiv ℝ ψ (f (β u) + ℓ)).comp (fderiv ℝ f (β u))) (β u) at hd
    rw [he] at hd
    rw [hd.fderiv, hz, ContinuousLinearMap.comp_zero]
  have hsideHeight (x) (hx : x ∈ Schoenflies.inside Cboundary) : a ≤ f x := by
    obtain ⟨p, hp, rfl⟩ := hregion.symm ▸ subset_closure hx
    simp only [f, ← hKgraph p hp, hQ, ψ.symm_apply_apply]
    linarith only [hKheight p hp]
  have hβcut : Schoenflies.IsCutPair Cboundary (β (-u₀)) (β u₀) N (β '' Icc (-u₀) u₀) := by
    rw [hβBottom, (hcorners (-u₀) (by simp)).2, (hcorners u₀ (by simp)).2]
    exact hcut
  obtain ⟨E, hEs, hEsD, hEtD, hED, hEimage⟩ :=
    PlanarJordan.exists_partialDiffeomorph_isImage_level_arc D χ
      (H := fun u => v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * u ^ 2)
      (by fun_prop) (by linarith only [hu₀]) (fun u hu => by
        have hsq : u ^ 2 < u₀ ^ 2 := by nlinarith only [hu.1, hu.2]
        have hp := mul_pos (sub_pos.mpr hsq) (show 0 < s + v₀ ^ 2 / 2 by positivity)
        nlinarith only [hp, hlevel])
      (Schoenflies.jordan_curve_theorem hJord) hβcut hβinj hDs hDb hDt hf hDf hfreg hsideHeight
      (hregion ▸ hχimage) (fun u hu => ⟨(hcorners u hu).1, hDχ u hu⟩)
  let H : ℝ → ℝ := fun u => v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * u ^ 2
  let K₀ : Set (ℝ × ℝ) := (fun u => (H u, u)) '' Icc (-u₀) u₀
  let K₁ : Set (ℝ × ℝ) := {a} ×ˢ Icc (-u₀) u₀
  have hHends : H (-u₀) = a ∧ H u₀ = a := by
    dsimp only [H]
    constructor <;> nlinarith only [hlevel]
  have hqH (u : ℝ) : q (u, -(σ * v₀)) = H u := by
    simp only [q, H, neg_sq, mul_pow, hσ, one_mul]
    ring
  have hχtop (u : ℝ) (hu : u ∈ Icc (-u₀) u₀) : χ (H u, u) = P (u, -(σ * v₀)) := by
    rw [hχformula]
    have hdenu : 0 < 1 - u ^ 2 := by nlinarith only [hu.1, hu.2, hu₀, hu₀k.trans hk1]
    have hratio : 2 * (H u + s * u ^ 2) / (1 - u ^ 2) = v₀ ^ 2 := by
      apply (div_eq_iff hdenu.ne').mpr
      dsimp only [H]
      ring
    simp only [saddleBandLevelCurve, hratio, Real.sqrt_sq hv₀.le, neg_mul]
  have hχtopSource : K₀ ⊆ χ.source := by
    rintro _ ⟨u, hu, rfl⟩
    have hz := negative_edge_mem_half_band hs hσ hv₀j.le hu₀k.le hu₀sq hu
    have hσv : σ * (-(σ * v₀)) = -v₀ := by
      rw [mul_neg, ← mul_assoc, ← pow_two, hσ, one_mul]
    exact hχsource ⟨(u, -(σ * v₀)), ⟨hz, hσv⟩, Prod.ext (hqH u) rfl⟩
  have hχN : χ '' K₀ = N := by
    dsimp only [N, K₀]
    rw [hfaces.1, image_image, image_image]
    exact image_congr hχtop
  have hEBottom : E '' K₁ = Bottom := by
    rw [← hβBottom]
    ext y
    constructor
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, he⟩
      have heq : t = a := ht
      subst t
      rw [hED, hDb u hu] at he
      exact ⟨u, hu, he⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(a, u), ⟨rfl, hu⟩, by rw [hED, hDb u hu]⟩
  have hχcut : Schoenflies.IsCutPair Cboundary (χ (a, -u₀)) (χ (a, u₀)) N Bottom := by
    rw [← hHends.1, hχtop (-u₀) ⟨le_rfl, by linarith only [hu₀]⟩,
      hHends.1, ← hHends.2, hχtop u₀ ⟨by linarith only [hu₀], le_rfl⟩]
    exact hcut
  obtain ⟨η, hηsource, hηboundary, hηimage, hηf, hηχ, hηE⟩ :=
    PlanarJordan.exists_partialDiffeomorph_of_band_boundary_collars χ E
      (by linarith only [hu₀]) (show Continuous H by fun_prop) hHends.1 hHends.2
      (fun u hu => by
        have hsq : u ^ 2 < u₀ ^ 2 := by nlinarith only [hu.1, hu.2]
        have hp := mul_pos (sub_pos.mpr hsq) (show 0 < s + v₀ ^ 2 / 2 by positivity)
        dsimp only [H]
        nlinarith only [hp, hlevel])
      hχcut hχtopSource hEs hχN hEBottom hχimage (hregion.symm ▸ hEimage)
      (f := f) (fun p hp => by simp only [f, hχheight p hp, ψ.symm_apply_apply, add_sub_cancel_left])
      (fun p hp => by rw [hED]; exact hDf p (hEsD hp))
      (fun x hx => hED ▸ hDχ x hx)
  have hηheight (p) (hp : p ∈ η.source) : gQ (η p) = ψ (ℓ + p.1) := by
    have he := hηf p hp
    change ψ.symm (gQ (η p)) - ℓ = p.1 at he
    have he' : ψ.symm (gQ (η p)) = ℓ + p.1 := by linarith only [he]
    rw [← he', ψ.apply_symm_apply]
  exact ⟨β, hβ, hβd, hβinj, hβBottom, (hcorners (-u₀) (by simp)).2,
    (hcorners u₀ (by simp)).2, E, hEs, hEtD.trans hDt,
    (fun x hx => by rw [hED]; exact hDb x hx),
    (fun p hp => by rw [hED]; exact hDh p (hEsD hp)), hregion.symm ▸ hEimage,
    (fun x hx => hED ▸ hDχ x hx), η, hηsource, hηboundary, hηimage, hηheight, hηχ, hηE⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SaddleCutoffRegion.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/SaddleCutoffCollar.lean ======
section


open Set Metric
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE (saddleBandCurve quadraticRadialCurve)

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem disjoint_negative_saddle_projection_reference_cylinder_and_cap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (G : F ≃ₘ[ℝ] F)
    (T Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ))
    {ψ : ℝ → ℝ} (hψ : StrictMono ψ) {s τ δ σ h k ρ r v₀ ℓ b : ℝ}
    (hs : 0 ≤ s) (hτ : 0 < τ) (hτδ : τ < δ) (hσ : σ ^ 2 = 1)
    (hh1 : h < 1) (hkh : k < h) (hv₀ : 0 ≤ v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hbaseb : ℓ + τ < b) (hψb : ψ b = b) (hQheight : ∀ z, (Q z).2 = ψ z.2)
    {Ucap : Set (F × ℝ)} (hcap : ∀ z ∈ Ucap, b ≤ (Q z).2)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ a < τ, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆ (G '' closedBall 0 r)ᶜ)
    {R : Set (ℝ × ℝ)} {θ : ℝ × ℝ → ℝ}
    (hwidth : ∀ z ∈ R, |z.1| ≤ k) (hbottom : ∀ z ∈ R, -v₀ ≤ σ * z.2)
    (hmodel : ∀ z ∈ R,
      T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) =
        (B (saddleBandCurve z (θ (((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s), z.1) *
          (τ - ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))),
          ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))
    (htransBottom : ∀ z ∈ R,
      -v₀ ≤ σ * (B.symm (T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1).2)
    (htransEnergy : ∀ z ∈ R,
      (1 - (B.symm (T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1).1 ^ 2) *
      ((B.symm (T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1).2 ^ 2 + 2 * s) / 2 ≤ s + τ)
    {K : Set (F × ℝ)}
    (hRK : (fun z : ℝ × ℝ => T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))) '' R ⊆ K)
    (hproj : InjOn (fun q : F × ℝ => (Q q).1) K) :
    Disjoint
      ((fun z : ℝ × ℝ => (Q (T (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))).1) ''
        {z ∈ R | σ * z.2 ≤ 0})
      ((fun q : F × ℝ => (Q q).1) ''
        (K ∩ (((G '' sphere 0 r) ×ˢ univ) ∪ Ucap))) := by
  let q := fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
  let f := fun z : ℝ × ℝ => T (B z, ℓ + q z)
  let g := fun z : ℝ × ℝ => B.symm (f z).1
  have hg (z : ℝ × ℝ) (hz : z ∈ R) :
      g z = saddleBandCurve z (θ (q z, z.1) * (τ - q z)) := by
    dsimp only [g, f]
    rw [hmodel z hz]
    exact B.symm_apply_apply _
  have hgwidth (z : ℝ × ℝ) (hz : z ∈ R) : (g z).1 = z.1 := by rw [hg z hz]; rfl
  have hcontact := saddle_lower_band_inter_cap_circle_subset B G hs hτ hτδ hσ hh1 hkh hv₀ hv₀τ
    hupper hclear (K := g '' R)
    (by rintro _ ⟨z, hz, rfl⟩; rw [hgwidth z hz]; exact hwidth z hz)
    (by rintro _ ⟨z, hz, rfl⟩; exact htransBottom z hz)
    (by rintro _ ⟨z, hz, rfl⟩; exact htransEnergy z hz)
  apply disjoint_left.mpr
  rintro y ⟨z, ⟨hz, hzneg⟩, rfl⟩ ⟨w, ⟨hwK, hw⟩, heq⟩
  have hwf : w = f z := hproj hwK (hRK (mem_image_of_mem _ hz)) heq
  subst w
  have htime : (f z).2 = ℓ + q z := by dsimp only [f]; rw [hmodel z hz]
  have hnegative : σ * (g z).2 ≤ 0 := by
    rw [hg z hz]
    change σ * (Real.sqrt _ * z.2) ≤ 0
    rw [mul_left_comm]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hzneg
  rcases hw with hw | hw
  · have hgc : B (g z) ∈ G '' sphere 0 r := by
      simpa only [g, B.apply_symm_apply] using hw.1
    obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hcontact ⟨⟨g z, ⟨z, hz, rfl⟩, rfl⟩, hgc⟩
    have hgu := B.injective heq
    have hunit : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hrad : 0 < 2 * (τ + s * u ^ 2) / (1 - u ^ 2) :=
      div_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hτ (mul_nonneg hs (sq_nonneg u))))
        (by nlinarith [hunit.1, hunit.2])
    rw [← hgu] at hnegative
    change σ * (σ * Real.sqrt _) ≤ 0 at hnegative
    rw [← mul_assoc, ← pow_two, hσ, one_mul] at hnegative
    exact (not_le_of_gt (Real.sqrt_pos.mpr hrad)) hnegative
  · have hsq : z.2 ^ 2 ≤ v₀ ^ 2 := by
      have hsquare : (σ * z.2) ^ 2 = z.2 ^ 2 := by rw [mul_pow, hσ, one_mul]
      have hlo := hbottom z hz
      nlinarith
    have hp := mul_nonneg (sq_nonneg z.1)
      (add_nonneg (sq_nonneg z.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs))
    have hq : q z < τ := by dsimp only [q]; nlinarith
    have hfb : (f z).2 < b := by rw [htime]; linarith
    have hbψ := hcap (f z) hw
    rw [hQheight, ← hψb] at hbψ
    exact (hψ hfb).not_ge hbψ

private theorem exists_isImage_negative_saddle_lens
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : _root_.PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) (ℝ × ℝ) F ∞)
    {s σ a j k v₀ : ℝ} (hs : 0 ≤ s) (hσ : σ ^ 2 = 1) (hk1 : k < 1)
    (hv₀ : 0 < v₀) (hv₀j : v₀ ^ 2 / 2 < j) {N : Set F} (hN : IsClosed N) :
    let q := fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R := {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let Y := χ '' R ∪ N
    R ⊆ χ.source →
    (∀ z ∈ R, |z.1| = k → 0 < σ * z.2) →
    Disjoint (χ '' {z ∈ R | σ * z.2 ≤ 0}) N →
    ∃ c : _root_.PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) (ℝ × ℝ) F ∞,
      (fun z : ℝ × ℝ => (q z, z.1)) '' {z ∈ R | σ * z.2 = -v₀} ⊆ c.source ∧
      χ '' {z ∈ R | σ * z.2 = -v₀} ⊆ c.target ∧
      (c : (ℝ × ℝ) → F) = (fun p => χ (Morse.saddleBandLevelCurve s p.1 (-σ) p.2)) ∧
      (c.symm : F → ℝ × ℝ) = (fun y => (q (χ.symm y), (χ.symm y).1)) ∧
      c.target ⊆ χ.target ∧
      c.toOpenPartialHomeomorph.IsImage
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2} Y := by
  intro q R Y hR hside hsep
  obtain ⟨n, hnsource, hntarget, hn, hni⟩ :=
    Morse.exists_partialDiffeomorph_saddle_band_negative_half_strip (s := s) hσ
  have hnleft (p : ℝ × ℝ) (hp : p ∈ n.source) : n.symm (n p) = p := n.left_inv hp
  have hnright (z : ℝ × ℝ) (hz : z ∈ n.target) : n (n.symm z) = z := n.right_inv hz
  let Φ := n.trans χ
  let U := (Φ.source ∩ Φ ⁻¹' Nᶜ) ∩ {p : ℝ × ℝ | |p.2| < k ∧ p.1 < j}
  have hU : IsOpen U :=
    (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hN.isOpen_compl).inter
      ((isOpen_lt continuous_snd.abs continuous_const).inter (isOpen_lt continuous_fst continuous_const))
  let c := DifferentialGeometry.Topology.PartialDiffeomorph.restrict Φ U hU
  have hcfun : (c : (ℝ × ℝ) → F) = fun p => χ (Morse.saddleBandLevelCurve s p.1 (-σ) p.2) := by
    change (fun p => χ (n p)) = _
    rw [hn]
  have hcfull (p : ℝ × ℝ) : c p = χ (n p) := rfl
  have hcinv : (c.symm : F → ℝ × ℝ) = fun y => (q (χ.symm y), (χ.symm y).1) := by
    change (fun y => n.symm (χ.symm y)) = _
    rw [hni]
  have hncoords (p : ℝ × ℝ) (hp : p ∈ n.source) : q (n p) = p.1 ∧ (n p).1 = p.2 := by
    have he := hnleft p hp
    rw [hni] at he
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hedge (z : ℝ × ℝ) (hz : z ∈ R) (hzedge : σ * z.2 = -v₀) :
      (q z, z.1) ∈ c.source := by
    have hw : |z.1| < k := lt_of_le_of_ne hz.1 (by
      intro he
      have hp := hside z hz he
      rw [hzedge] at hp
      linarith)
    have hznt : z ∈ n.target := by
      rw [hntarget]
      exact ⟨abs_lt.mp (hw.trans hk1), by rw [hzedge]; linarith⟩
    have hnp : n.symm z ∈ n.source := n.map_target hznt
    have hnpχ : n (n.symm z) ∈ χ.source := by rw [hnright z hznt]; exact hR hz
    have hpΦ : n.symm z ∈ Φ.source := ⟨hnp, hnpχ⟩
    have hnot : Φ (n.symm z) ∉ N := by
      change χ (n (n.symm z)) ∉ N
      rw [hnright z hznt]
      exact fun hnN => disjoint_left.mp hsep ⟨z, ⟨hz, by rw [hzedge]; linarith⟩, rfl⟩ hnN
    have hqj : q z < j := by
      have hsquare : z.2 ^ 2 = v₀ ^ 2 := by
        have he := congrArg (fun x : ℝ => x ^ 2) hzedge
        simpa only [mul_pow, hσ, one_mul, neg_sq] using he
      have hp := mul_nonneg (sq_nonneg z.1)
        (add_nonneg (sq_nonneg z.2) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hs))
      dsimp only [q]
      nlinarith
    have hpU : n.symm z ∈ U := by
      refine ⟨⟨hpΦ, hnot⟩, ?_⟩
      rw [hni]
      exact ⟨hw, hqj⟩
    have hpC : n.symm z ∈ c.source := ⟨hpΦ, hpU⟩
    simpa only [hni] using hpC
  refine ⟨c, ?_, ?_, hcfun, hcinv, ?_, ?_⟩
  · rintro _ ⟨z, ⟨hz, he⟩, rfl⟩
    exact hedge z hz he
  · rintro _ ⟨z, ⟨hz, he⟩, rfl⟩
    have hc := c.map_source (hedge z hz he)
    have hznt : z ∈ n.target := by
      rw [hntarget]
      exact ⟨abs_lt.mp (hz.1.trans_lt hk1), by rw [he]; linarith⟩
    have hcval : c (q z, z.1) = χ z := by
      rw [hcfull, ← show n.symm z = (q z, z.1) by rw [hni], hnright z hznt]
    rwa [hcval] at hc
  · exact fun y hy => hy.1.1
  · intro p hp
    change c p ∈ Y ↔ a ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2
    have hpΦ : p ∈ Φ.source := hp.1
    have hpU : p ∈ U := hp.2
    have hpn : p ∈ n.source := hpΦ.1
    have hpχ : n p ∈ χ.source := hpΦ.2
    have hznegative : σ * (n p).2 < 0 := by
      have ht := n.map_source hpn
      rw [hntarget] at ht
      exact ht.2
    have hzunit : (n p).1 ∈ Ioo (-1 : ℝ) 1 := by
      have ht := n.map_source hpn
      rw [hntarget] at ht
      exact ht.1
    have hcoords := hncoords p hpn
    have hmem : c p ∈ Y ↔ n p ∈ R := by
      rw [hcfull]
      constructor
      · rintro (⟨z, hz, heq⟩ | hnN)
        · exact χ.toPartialEquiv.injOn (hR hz) hpχ heq ▸ hz
        · exact (hpU.1.2 hnN).elim
      · intro hz
        exact Or.inl ⟨n p, hz, rfl⟩
    rw [hmem]
    change (|((n p).1)| ≤ k ∧ -v₀ ≤ σ * (n p).2 ∧ a ≤ q (n p) ∧ q (n p) ≤ j) ↔ _
    rw [Morse.saddle_band_negative_side_iff_height_le (s := s) hσ hzunit hznegative hv₀.le]
    change (|(n p).1| ≤ k ∧ q (n p) ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * (n p).1 ^ 2 ∧
      a ≤ q (n p) ∧ q (n p) ≤ j) ↔ _
    rw [hcoords.1, hcoords.2]
    exact ⟨fun h => ⟨h.2.2.1, h.2.1⟩,
      fun h => ⟨hpU.2.1.le, h.2, h.1, hpU.2.2.le⟩⟩

private theorem exists_isImage_actual_negative_saddle_lens
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : M → F × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    (T Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ)) {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    {s τ δ σ h k ρ r v₀ ℓ a j b m : ℝ}
    (hs : 0 ≤ s) (hτ : 0 < τ) (hτδ : τ < δ) (hσ : σ ^ 2 = 1)
    (hh1 : h < 1) (hkh : k < h) (hv₀ : 0 < v₀) (hv₀τ : v₀ ^ 2 < 2 * τ)
    (hv₀j : v₀ ^ 2 / 2 < j) (hbaseb : ℓ + τ < b)
    (hTheight : ∀ z, (T z).2 = z.2) (hψb : ψ b = b) (hQheight : ∀ z, (Q z).2 = ψ z.2)
    {Ucap : Set (F × ℝ)}
    (hQcap : Q '' Ucap = {z : F × ℝ | b ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2})
    {C : Set F} (hC : C ⊆ G '' sphere 0 r)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ t < τ, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + t}) ⊆ (G '' closedBall 0 r)ᶜ)
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hgraph : ∀ z ∈ U, e (β z) =
      (B z, ℓ + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)))
    {θ : ℝ × ℝ → ℝ}
    {OQ : Set F} (hOQ : IsOpen OQ) {gQ : F → ℝ} (hgQ : ContDiffOn ℝ ∞ gQ OQ)
    {WQ : Set (F × ℝ)} (hWQ : IsOpen WQ) (hWQO : WQ ⊆ {p | p.1 ∈ OQ})
    (hWQeq : WQ ∩ Q '' range (T ∘ e) = WQ ∩ {p | p.2 = gQ p.1}) :
    let q := fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
    let R := {z : ℝ × ℝ | |z.1| ≤ k ∧ -v₀ ≤ σ * z.2 ∧ a ≤ q z ∧ q z ≤ j}
    let f := fun z : ℝ × ℝ => T (B z, ℓ + q z)
    let K := f '' R ∪ ((C ×ˢ Icc (ℓ + a) (ℓ + j)) ∪ ((G '' sphere 0 r) ×ˢ Icc (ℓ + j) b) ∪ Ucap)
    let P := fun z => (Q (f z)).1
    let Y := (fun p : F × ℝ => (Q p).1) '' K
    IsCompact K → R ⊆ U → Q '' K ⊆ WQ →
    InjOn (fun p : F × ℝ => (Q p).1) K →
    (∀ z ∈ R, |z.1| = k → 0 < σ * z.2) →
    (∀ z ∈ R, f z = (B (saddleBandCurve z (θ (q z, z.1) * (τ - q z))), ℓ + q z)) →
    (∀ z ∈ R, -v₀ ≤ σ * (B.symm (f z).1).2) →
    (∀ z ∈ R, (1 - (B.symm (f z).1).1 ^ 2) * ((B.symm (f z).1).2 ^ 2 + 2 * s) / 2 ≤ s + τ) →
    ∃ c : _root_.PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) (ℝ × ℝ) F ∞,
      (fun z : ℝ × ℝ => (q z, z.1)) '' {z ∈ R | σ * z.2 = -v₀} ⊆ c.source ∧
      P '' {z ∈ R | σ * z.2 = -v₀} ⊆ c.target ∧
      (c : (ℝ × ℝ) → F) = (fun p => P (saddleBandLevelCurve s p.1 (-σ) p.2)) ∧
      (∀ p ∈ c.source, gQ (c p) = ψ (ℓ + p.1)) ∧
      c.toOpenPartialHomeomorph.IsImage
        {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2} Y := by
  intro q R f K P Y hK hRU hKW hproj hside hmodel hbottom henergy
  have hraw (z : ℝ × ℝ) (hz : z ∈ U) : f z ∈ range (T ∘ e) := by
    refine ⟨β z, ?_⟩
    change T (e (β z)) = f z
    rw [hgraph z hz]
  have hq : ContDiff ℝ ∞ (fun z : ℝ × ℝ => ℓ + q z) := by dsimp only [q]; fun_prop
  have hrawgraph (z : ℝ × ℝ) (hz : z ∈ U) (hzw : Q (f z) ∈ WQ) :
      (Q (f z)).2 = gQ (Q (f z)).1 :=
    (hWQeq.subset ⟨hzw, mem_image_of_mem Q (hraw z hz)⟩).2
  obtain ⟨χ, hχsource, hχ, hχinv⟩ :=
    DifferentialGeometry.Topology.exists_partialDiffeomorph_projection_of_graph_neighborhood B (T.trans Q) hq hU hOQ hgQ hWQ hWQO hrawgraph
  have hχP : (χ : (ℝ × ℝ) → F) = P := by
    funext z
    rw [hχ]
    rfl
  have hRχ : R ⊆ χ.source := by
    rw [hχsource]
    exact fun z hz => ⟨hRU hz, hKW (mem_image_of_mem Q (Or.inl (mem_image_of_mem f hz)))⟩
  let N₀ : Set (F × ℝ) := K ∩ (((G '' sphere 0 r) ×ˢ univ) ∪ Ucap)
  let N := (fun p : F × ℝ => (Q p).1) '' N₀
  have hcapClosed : IsClosed Ucap := by
    have hc : IsClosed {z : F × ℝ | b ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2} :=
      (isClosed_le continuous_const continuous_snd).inter
        (isClosed_eq continuous_snd (by fun_prop))
    rw [← hQcap] at hc
    have hp := hc.preimage Q.continuous
    have hQi : Function.Injective (Q : F × ℝ → F × ℝ) := Q.injective
    rwa [preimage_image_eq Ucap hQi] at hp
  have hN : IsClosed N :=
    ((hK.inter_right (((G.toHomeomorph.isClosedMap _ isClosed_sphere).prod isClosed_univ).union hcapClosed)).image
      Q.continuous.fst).isClosed
  have hsepP := disjoint_negative_saddle_projection_reference_cylinder_and_cap (R := R)
    B G T Q hψ hs hτ hτδ hσ
    hh1 hkh hv₀.le hv₀τ hbaseb hψb hQheight
    (fun z hz => (hQcap.subset (mem_image_of_mem Q hz)).1) hupper hclear
    (fun z hz => hz.1) (fun z hz => hz.2.1) hmodel hbottom henergy
    (show f '' R ⊆ K from subset_union_left) hproj
  have hsep : Disjoint (χ '' {z ∈ R | σ * z.2 ≤ 0}) N := by
    simpa only [hχP, N, N₀, P, f, q] using hsepP
  have hY : χ '' R ∪ N = Y := by
    apply subset_antisymm
    · rintro y (⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨f z, Or.inl (mem_image_of_mem f hz), (congrFun hχP z).symm⟩
      · exact ⟨w, hw.1, rfl⟩
    · rintro y ⟨w, hw, rfl⟩
      rcases hw with ⟨z, hz, rfl⟩ | hw
      · exact Or.inl ⟨z, hz, congrFun hχP z⟩
      · apply Or.inr
        refine ⟨w, ⟨Or.inr hw, ?_⟩, rfl⟩
        rcases hw with (hw | hw) | hw
        · exact Or.inl ⟨hC hw.1, mem_univ _⟩
        · exact Or.inl ⟨hw.1, mem_univ _⟩
        · exact Or.inr hw
  obtain ⟨c, hsource, htarget, hc, hci, hctarget, hImage⟩ :=
    exists_isImage_negative_saddle_lens χ hs hσ (hkh.trans hh1) hv₀ hv₀j hN hRχ hside hsep
  refine ⟨c, hsource, ?_, ?_, ?_, hY ▸ hImage⟩
  · simpa only [hχP] using htarget
  · simpa only [hχP] using hc
  · intro p hp
    have hcp : c p ∈ χ.target := hctarget (c.map_source hp)
    have hzp : χ.symm (c p) ∈ χ.source := χ.map_target hcp
    have hzin := hzp
    rw [hχsource] at hzin
    have hright : χ (χ.symm (c p)) = c p := χ.right_inv hcp
    have hrightP : P (χ.symm (c p)) = c p := by rwa [hχP] at hright
    have hleft : c.symm (c p) = p := c.left_inv hp
    rw [hci] at hleft
    have htime : q (χ.symm (c p)) = p.1 := congrArg Prod.fst hleft
    have hg := hrawgraph (χ.symm (c p)) hzin.1 hzin.2
    change (Q (f (χ.symm (c p)))).2 = gQ (P (χ.symm (c p))) at hg
    rw [hrightP, hQheight] at hg
    dsimp only [f] at hg
    rw [hTheight, htime] at hg
    exact hg.symm

theorem exists_partialDiffeomorph_saddle_cutoff_negative_edge
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : M → F × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] F) (G : F ≃ₘ[ℝ] F)
    (T Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ)) {ψ : ℝ → ℝ} (hψ : StrictMono ψ)
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {θ : ℝ × ℝ → ℝ} {V : Set (ℝ × (ℝ × ℝ))}
    {c s h ε d τ δ j σ ρ r v₀ b m : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h < 1) (hε : 0 ≤ ε)
    (hτ : 0 < τ) (hτδ : τ < δ) (hτd : τ < d) (hj : j ∈ Ioo (τ / 2) τ)
    (hσ : σ ^ 2 = 1) (hv₀ : 0 < v₀) (hv₀τ : v₀ ^ 2 / 2 < τ / 4)
    (hgraph : ∀ z ∈ U, e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hTheight : ∀ q, (T q).2 = q.2) (hθle : ∀ q, θ q ≤ 1)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hclear : ∀ a < τ, ∃ η > 0, cthickening η
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆ (G '' closedBall 0 r)ᶜ)
    (hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hVreg : ∀ q ∈ V, θ (q.1, q.2.1) * (τ - q.1) = 0 ∨
      (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (τ - q.1)) / q.2.2 ^ 2))
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (τ - q.1))), c + s + q.1))
    (hbaseb : c + s + τ < b) (hψb : ψ b = b) (hQheight : ∀ z, (Q z).2 = ψ z.2)
    {Ucap : Set (F × ℝ)}
    (hQcap : Q '' Ucap = {z : F × ℝ | b ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2})
    {OQ : Set F} (hOQ : IsOpen OQ) {gQ : F → ℝ} (hgQ : ContDiffOn ℝ ∞ gQ OQ)
    {WQ : Set (F × ℝ)} (hWQ : IsOpen WQ) (hWQO : WQ ⊆ {p | p.1 ∈ OQ})
    (hWQeq : WQ ∩ Q '' range (T ∘ e) = WQ ∩ {p | p.2 = gQ p.1}) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let C := G '' sphere 0 r \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))
    let S := ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ C ×ˢ Icc (-ε / 2) j
    let K := ((fun p : F × ℝ => (p.1, c + s + p.2)) '' S) ∪
      ((G '' sphere 0 r) ×ˢ Icc (c + s + j) b ∪ Ucap)
    let P := fun z : ℝ × ℝ => (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
    IsCompact K → R ⊆ U → Q '' K ⊆ WQ →
    InjOn (fun p : F × ℝ => (Q p).1) K →
    (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) →
    (∀ p ∈ J '' R, -v₀ ≤ σ * p.1.2) →
    ∃ χ : _root_.PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, F) (ℝ × ℝ) F ∞,
      (fun z : ℝ × ℝ => ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s, z.1)) ''
        {z ∈ R | σ * z.2 = -v₀} ⊆ χ.source ∧
      P '' {z ∈ R | σ * z.2 = -v₀} ⊆ χ.target ∧
      (χ : (ℝ × ℝ) → F) = (fun p => P (saddleBandLevelCurve s p.1 (-σ) p.2)) ∧
      (∀ p ∈ χ.source, gQ (χ p) = ψ (c + s + p.1)) ∧
      χ.toOpenPartialHomeomorph.IsImage
        {p : ℝ × ℝ | -ε / 2 ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2}
        ((fun p : F × ℝ => (Q p).1) '' K) := by
  intro R J C S K P hK hRU hKW hproj hside hpoints
  let q := fun z : ℝ × ℝ => (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s
  let f := fun z : ℝ × ℝ => T (B z, c + s + q z)
  have htime (z : ℝ × ℝ) : c + s + q z = c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := by
    dsimp only [q]
    ring
  have hJf (z : ℝ × ℝ) : (B (J z).1, c + s + (J z).2) = f z := by
    dsimp only [f]
    rw [htime]
    apply Prod.ext
    · exact B.apply_symm_apply _
    · rw [hTheight]
  have hKraw : K = f '' R ∪ ((C ×ˢ Icc (c + s + (-ε / 2)) (c + s + j)) ∪
      ((G '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪ Ucap) := by
    have hshiftRaw : (fun p : F × ℝ => (p.1, c + s + p.2)) ''
        ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) = f '' R := by
      rw [image_image, image_image]
      congr 1
      funext z
      exact hJf z
    have hshiftWall : (fun p : F × ℝ => (p.1, c + s + p.2)) ''
        (C ×ˢ Icc (-ε / 2) j) = C ×ˢ Icc (c + s + (-ε / 2)) (c + s + j) := by
      ext p
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz.1, by dsimp only; linarith only [hz.2.1], by dsimp only; linarith only [hz.2.2]⟩
      · intro hp
        refine ⟨(p.1, p.2 - (c + s)), ⟨hp.1, ?_, ?_⟩, ?_⟩
        · linarith only [hp.2.1]
        · linarith only [hp.2.2]
        · apply Prod.ext
          · rfl
          · dsimp only
            ring
    dsimp only [K, S]
    rw [image_union, hshiftRaw, hshiftWall]
    ext p
    simp only [mem_union]
    tauto
  have hgraph' (z : ℝ × ℝ) (hz : z ∈ U) : e (β z) = (B z, c + s + q z) := by
    rw [htime]
    exact hgraph z hz
  have hmodel (z : ℝ × ℝ) (hz : z ∈ R) :
      f z = (B (saddleBandCurve z (θ (q z, z.1) * (τ - q z))), c + s + q z) := by
    exact hTmodel (q z, z) (hKV ⟨⟨by dsimp only [q]; linarith only [hz.2.2.1, hε],
      hz.2.2.2.trans (hj.2.trans hτd).le⟩, hz.1.trans (by linarith only [hh]), by dsimp only [q]; ring⟩)
  have hcertificate := saddle_cutoff_half_band_coordinates_and_height B T hh.le hε
    (hj.2.trans hτd).le hj.2.le hθle hKV hVreg hTmodel (v₀ := v₀) (σ := σ)
  have hbottom (z : ℝ × ℝ) (hz : z ∈ R) : -v₀ ≤ σ * (B.symm (f z).1).2 := by
    dsimp only [f]
    rw [htime]
    exact hpoints (J z) ⟨z, hz, rfl⟩
  have henergy (z : ℝ × ℝ) (hz : z ∈ R) :
      (1 - (B.symm (f z).1).1 ^ 2) * ((B.symm (f z).1).2 ^ 2 + 2 * s) / 2 ≤ s + τ := by
    dsimp only [f]
    rw [htime]
    exact (hcertificate z hz).2
  have hlens := exists_isImage_actual_negative_saddle_lens e B G T Q hψ hs hτ hτδ hσ hh1
    (k := 5 * h / 8) (by linarith only [hh]) hv₀ (by nlinarith only [hv₀τ, hτ])
    (by linarith only [hv₀τ, hj.1, hτ]) hbaseb hTheight hψb hQheight hQcap
    (C := C) sdiff_subset hupper hclear hU hgraph' hOQ hgQ hWQ hWQO hWQeq
    (hKraw ▸ hK) hRU (hKraw ▸ hKW) (hKraw ▸ hproj) hside hmodel hbottom henergy
  rw [hKraw]
  simpa only [P, R, f, htime, q] using hlens

private theorem fderiv_ne_zero_on_negative_saddle_source_graph
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : M → F × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (T Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hTheight : ∀ q, (T q).2 = q.2) (hQheight : ∀ q, (Q q).2 = ψ q.2)
    (hψ : ∀ t, 0 < deriv ψ t)
    {O : Set F} (hO : IsOpen O) {g : F → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {W : Set (F × ℝ)} (hW : IsOpen W) (hWO : W ⊆ {p | p.1 ∈ O})
    (hWeq : W ∩ Q '' range (T ∘ e) = W ∩ {p | p.2 = g p.1})
    {z : ℝ × ℝ} (hzU : z ∈ U)
    (hzW : Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)) ∈ W)
    (hzlevel : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s < 0) :
    fderiv ℝ g (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1 ≠ 0 := by
  let γ : ℝ → F × ℝ := fun u => Q (T (B (u, z.2), c + (1 - u ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
  have hγz : γ z.1 = Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)) := rfl
  have hγ : ContDiff ℝ ∞ γ := by
    dsimp only [γ]
    apply Q.contDiff.comp
    apply T.contDiff.comp
    exact (B.contDiff.comp (contDiff_id.prodMk contDiff_const)).prodMk (by fun_prop)
  have hγW : ∀ᶠ u in 𝓝 z.1, γ u ∈ W :=
    hγ.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hzW)
  have hrawU : ∀ᶠ u in 𝓝 z.1, (u, z.2) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hzU)
  have heq : ∀ᶠ u in 𝓝 z.1, (γ u).2 = g (γ u).1 := by
    filter_upwards [hγW, hrawU] with u huW huU
    apply (hWeq.subset ⟨huW, ?_⟩).2
    refine ⟨T (e (β (u, z.2))), ⟨β (u, z.2), rfl⟩, ?_⟩
    dsimp only [γ]
    rw [hgraph (u, z.2) huU]
  have htime : (fun u => (γ u).2) =
      (fun u => ψ (c + (1 - u ^ 2) * (z.2 ^ 2 + 2 * s) / 2)) := by
    funext u
    dsimp only [γ]
    rw [hQheight, hTheight]
  have hdu : HasDerivAt (fun u : ℝ => c + (1 - u ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
      (-z.1 * (z.2 ^ 2 + 2 * s)) z.1 := by
    convert (((((hasDerivAt_id z.1).pow 2).const_sub 1).mul_const
      (z.2 ^ 2 + 2 * s)).div_const 2).const_add c using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hderiv := (ψ.contDiff.differentiable (by simp) _).hasDerivAt.comp z.1 hdu
  have hneg : z.1 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num), sub_zero, one_mul] at hzlevel
    nlinarith [sq_nonneg z.2]
  have hv : deriv (fun u => (γ u).2) z.1 ≠ 0 := by
    rw [htime]
    exact hderiv.deriv ▸ mul_ne_zero (hψ _).ne' (mul_ne_zero (neg_ne_zero.mpr hneg) (by positivity))
  intro hzero
  have hgd := hg.differentiableOn (by simp) _ (hWO hzW) |>.differentiableAt (hO.mem_nhds (hWO hzW))
  have hd := hgd.hasFDerivAt.comp_hasDerivAt z.1
    (hγ.differentiable (by simp) z.1).fst.hasDerivAt
  rw [hzero, zero_apply] at hd
  exact hv ((hd.congr_of_eventuallyEq heq).deriv)

private theorem fderiv_ne_zero_on_reference_wall_graph
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (hQheight : ∀ q, (Q q).2 = ψ q.2) (hψ : ∀ t, 0 < deriv ψ t)
    {S : Set (F × ℝ)} {C : Set F} {a d : ℝ} (hwall : C ×ˢ Ioo a d ⊆ S)
    {O : Set F} (hO : IsOpen O) {g : F → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {W : Set (F × ℝ)} (hW : IsOpen W) (hWO : W ⊆ {p | p.1 ∈ O})
    (hWeq : W ∩ Q '' S = W ∩ {p | p.2 = g p.1})
    {y : F} (hy : y ∈ C) {t : ℝ} (ht : t ∈ Ioo a d) (hyt : Q (y, t) ∈ W) :
    fderiv ℝ g (Q (y, t)).1 ≠ 0 := by
  let γ : ℝ → F × ℝ := fun u => Q (y, u)
  have hγ : ContDiff ℝ ∞ γ := Q.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hγW : ∀ᶠ u in 𝓝 t, γ u ∈ W :=
    hγ.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hyt)
  have heq : ∀ᶠ u in 𝓝 t, (γ u).2 = g (γ u).1 := by
    filter_upwards [hγW, isOpen_Ioo.mem_nhds ht] with u huW hu
    exact (hWeq.subset ⟨huW, mem_image_of_mem Q (hwall ⟨hy, hu⟩)⟩).2
  have htime : (fun u => (γ u).2) = ψ := by funext u; exact hQheight (y, u)
  intro hzero
  have hgd := hg.differentiableOn (by simp) _ (hWO hyt) |>.differentiableAt (hO.mem_nhds (hWO hyt))
  have hd := hgd.hasFDerivAt.comp_hasDerivAt t (hγ.differentiable (by simp) t).fst.hasDerivAt
  rw [hzero, zero_apply] at hd
  have hv := (hd.congr_of_eventuallyEq heq).deriv
  rw [htime] at hv
  exact (hψ t).ne' hv


theorem fderiv_ne_zero_on_saddle_cutoff_bottom_boundary
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : M → F × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] F)
    (T Q : (F × ℝ) ≃ₘ[ℝ] (F × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {c s h ε d τ j σ v₀ : ℝ}
    (hs : 0 < s) (hh : 0 ≤ h) (hε : 0 < ε) (hd : 0 ≤ d) (haj : -ε / 2 ≤ j)
    (hgraph : ∀ z ∈ U, e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hTheight : ∀ q, (T q).2 = q.2) (hQheight : ∀ q, (Q q).2 = ψ q.2)
    (hψ : ∀ t, 0 < deriv ψ t)
    {Cref : Set F}
    (hwall : (Cref \ B '' (Morse.saddleBandLevelCurve s τ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ
      Icc (c + s - ε) (c + s + d) ⊆ range (T ∘ e))
    {O : Set F} (hO : IsOpen O) {g : F → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    {W : Set (F × ℝ)} (hW : IsOpen W) (hWO : W ⊆ {p | p.1 ∈ O})
    (hWeq : W ∩ Q '' range (T ∘ e) = W ∩ {p | p.2 = g p.1})
    (Ucap : Set (F × ℝ)) :
    let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
      -ε / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
    let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
      (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
    let C := Cref \ B '' (Morse.saddleBandLevelCurve s τ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))
    let S := ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪ C ×ˢ Icc (-ε / 2) j
    let K := ((fun p : F × ℝ => (p.1, c + s + p.2)) '' S) ∪ Ucap
    let P := fun z : ℝ × ℝ => (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
    let Bottom := P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
      (fun y => (Q (y, c + s + (-ε / 2))).1) '' C
    R ⊆ U → Q '' K ⊆ W →
    ∀ x ∈ Bottom, g x = ψ (c + s + (-ε / 2)) ∧ fderiv ℝ g x ≠ 0 := by
  intro R J C S K P Bottom hRU hKW
  have hCsub : C ⊆ Cref \ B '' (Morse.saddleBandLevelCurve s τ σ '' Ioo (-(h / 2)) (h / 2)) := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
    exact hy.2 ⟨_, ⟨u, ⟨by linarith only [hu.1, hh], by linarith only [hu.2, hh]⟩, rfl⟩, heq⟩
  have hwallOpen : C ×ˢ Ioo (c + s - ε) (c + s + d) ⊆ range (T ∘ e) :=
    fun _ hz => hwall ⟨hCsub hz.1, hz.2.1.le, hz.2.2.le⟩
  have hbottomtime : c + s + (-ε / 2) ∈ Ioo (c + s - ε) (c + s + d) := by
    constructor <;> linarith only [hε, hd]
  rintro x (⟨z, ⟨hz, hza⟩, rfl⟩ | ⟨y, hy, rfl⟩)
  · have hpK : T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∈ K := by
      refine Or.inl ⟨(B (J z).1, (J z).2), Or.inl ⟨J z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
      apply Prod.ext
      · exact B.apply_symm_apply _
      · rw [hTheight]
        dsimp only [J]
        ring
    have hpW := hKW (mem_image_of_mem Q hpK)
    have hprange : T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∈ range (T ∘ e) := by
      refine ⟨β z, ?_⟩
      change T (e (β z)) = _
      rw [hgraph z (hRU hz)]
    constructor
    · have heq := (hWeq.subset ⟨hpW, mem_image_of_mem Q hprange⟩).2
      change _ = g (P z) at heq
      rw [hQheight, hTheight] at heq
      rw [← heq]
      congr 1
      linarith only [hza]
    · exact fderiv_ne_zero_on_negative_saddle_source_graph e B T Q ψ hU hs hgraph
        hTheight hQheight hψ hO hg hW hWO hWeq (hRU hz) hpW (by linarith only [hza, hε])
  · have hpK : (y, c + s + (-ε / 2)) ∈ K :=
      Or.inl ⟨(y, -ε / 2), Or.inr ⟨hy, le_rfl, haj⟩, rfl⟩
    have hpW := hKW (mem_image_of_mem Q hpK)
    constructor
    · have heq := (hWeq.subset ⟨hpW, mem_image_of_mem Q (hwallOpen ⟨hy, hbottomtime⟩)⟩).2
      change (Q (y, c + s + (-ε / 2))).2 = g (Q (y, c + s + (-ε / 2))).1 at heq
      rw [hQheight] at heq
      exact heq.symm
    · exact fderiv_ne_zero_on_reference_wall_graph Q ψ hQheight hψ hwallOpen
        hO hg hW hWO hWeq hy hbottomtime hpW

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/SaddleCutoffCollar.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OneSaddleCutoffStraightening.lean ======
section


open Set Metric Manifold
open Schoenflies (Plane IsCutPair)
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE (saddleBandCurve saddleBandCurve_zero quadraticLevelScaling)

namespace DifferentialGeometry.Topology.SphereSeparation

private theorem exists_regular_lower_graph_of_parabolic_lens
    (F : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (hψ : StrictMono ψ) {a A B ℓ : ℝ} (ha : a < A) (hB : 0 < B)
    {g : Schoenflies.Plane → ℝ} {O : Set Schoenflies.Plane} (hg : ContDiffOn ℝ ∞ g O)
    (hFO : F '' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2} ⊆ O)
    (hcompact : IsCompact (F '' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2}))
    (hpos : ∀ p ∈ interior {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2},
      ψ (ℓ + a) < g (F p))
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hFV : frontier {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2} ⊆ V)
    (hboundary : ∀ p ∈ V, g (F p) = ψ (ℓ + p.1)) :
    ∃ k : Schoenflies.Plane → ℝ, ContDiff ℝ ∞ k ∧ (∀ y, fderiv ℝ k y ≠ 0) ∧
      (∀ y ∈ F '' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2},
        ψ (ℓ + a) ≤ k y ∧ k y ≤ g y) ∧
      ∃ C : Set Schoenflies.Plane, IsCompact C ∧
        C ⊆ interior (F '' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2}) ∧
        EqOn k g ((F '' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2}) \ C) ∧
        ∃ U : Set Schoenflies.Plane, IsOpen U ∧
          frontier (F '' {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2}) ⊆ U ∧ EqOn k g U := by
  let X : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ A - B * p.2 ^ 2}
  have hX : IsCompact X := by
    have hh := hcompact.image F.symm.continuous
    have he : F.symm '' (F '' X) = X := by
      ext p
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; simpa only [F.symm_apply_apply] using hq
      · intro hp; exact ⟨F p, mem_image_of_mem F hp, F.symm_apply_apply p⟩
    exact he ▸ hh
  have hK : IsCompact (X \ V) := hX.diff hV
  have hKin : X \ V ⊆ interior X := by
    intro p hp
    by_contra hn
    exact hp.2 (hFV ⟨subset_closure hp.1, hn⟩)
  let f : (ℝ × ℝ) → ℝ := fun p => ψ.symm (g (F p)) - ℓ
  have hf : ContinuousOn f (X \ V) :=
    (ψ.symm.continuous.comp_continuousOn (hg.continuousOn.comp (s := X \ V) F.continuous.continuousOn
      (fun p hp => hFO (mem_image_of_mem F hp.1)))).sub continuousOn_const
  have hfp : ∀ p ∈ X \ V, a < f p := by
    intro p hp
    have hh : ℓ + a < ψ.symm (g (F p)) := hψ.lt_iff_lt.mp (by
      rw [ψ.apply_symm_apply]
      exact hpos p (hKin hp))
    dsimp [f]
    linarith
  have hfeq {p : ℝ × ℝ} (hp : p ∈ V) : f p = p.1 := by
    dsimp [f]
    rw [hboundary p hp, ψ.symm_apply_apply, add_sub_cancel_left]
  obtain ⟨H, hH, hHd, hHle, hHa, hHf, L, hL, hLin, hHfix⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_parabolic_compression_below_on_isCompact ha hB hK
      (by intro p hp; exact (PlanarJordan.interior_parabolic_lens ha hB).subset (hKin hp)) hf hfp
  have hLinterior : L ⊆ interior X := by
    simpa only [X, PlanarJordan.interior_parabolic_lens ha hB] using hLin
  have hHfX {p : ℝ × ℝ} (hp : p ∈ X) : H p ≤ f p := by
    by_cases hpV : p ∈ V
    · rw [hfeq hpV]; exact hHle p
    · exact (hHf p ⟨hp, hpV⟩).le
  let k : Schoenflies.Plane → ℝ := fun y => ψ (ℓ + H (F.symm y))
  have hk : ContDiff ℝ ∞ k := ψ.contDiff.comp (contDiff_const.add (hH.comp F.symm.contDiff))
  have hkeq {p : ℝ × ℝ} (hp : p ∈ V \ L) : k (F p) = g (F p) := by
    dsimp [k]
    rw [F.symm_apply_apply, hHfix hp.2, hboundary p hp.1]
  have hC : IsCompact (F '' ((X \ V) ∪ L)) := (hK.union hL).image F.continuous
  have hCin : F '' ((X \ V) ∪ L) ⊆ interior (F '' X) := by
    have he : F '' interior X = interior (F '' X) := F.toHomeomorph.image_interior X
    rw [← he]
    exact image_mono (union_subset hKin hLinterior)
  refine ⟨k, hk, ?_, ?_, F '' ((X \ V) ∪ L), hC, hCin, ?_,
    F '' (V \ L), F.toHomeomorph.isOpenMap _ (hV.sdiff hL.isClosed), ?_, ?_⟩
  · intro y hy
    let p := F.symm y
    have hidentity : (fun q => ψ.symm (k (F q)) - ℓ) = H := by
      funext q
      simp only [k, F.symm_apply_apply, ψ.symm_apply_apply, add_sub_cancel_left]
    have hzero : HasFDerivAt k (0 : Schoenflies.Plane →L[ℝ] ℝ) (F p) := by
      simpa only [p, F.apply_symm_apply, hy] using (hk.differentiable (by simp) y).hasFDerivAt
    have hc := ((ψ.symm.contDiff.differentiable (by simp) (k (F p))).hasFDerivAt.comp p
      (hzero.comp p (F.contDiff.differentiable (by simp) p).hasFDerivAt)).sub_const ℓ
    have hz : fderiv ℝ H p = 0 := by
      simpa only [Function.comp_def, hidentity, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] using hc.fderiv
    have hh := hHd p
    rw [hz, zero_apply] at hh
    exact (lt_irrefl 0) hh
  · rintro y ⟨p, hp, rfl⟩
    change ψ (ℓ + a) ≤ ψ (ℓ + H (F.symm (F p))) ∧ _
    rw [F.symm_apply_apply]
    refine ⟨hψ.monotone (add_le_add le_rfl (hHa p hp.1)), ?_⟩
    have hh := hψ.monotone (add_le_add (le_refl ℓ) (hHfX hp))
    simpa only [k, F.symm_apply_apply, f, add_sub_cancel, ψ.apply_symm_apply] using hh
  · rintro y ⟨⟨p, hp, rfl⟩, hn⟩
    apply hkeq
    exact ⟨by by_contra hpV; exact hn (mem_image_of_mem F (Or.inl ⟨hp, hpV⟩)),
      fun hpL => hn (mem_image_of_mem F (Or.inr hpL))⟩
  · have he : F '' frontier X = frontier (F '' X) := F.toHomeomorph.image_frontier X
    change frontier (F '' X) ⊆ _
    rw [← he]
    apply image_mono
    intro p hp
    exact ⟨hFV hp, fun hpL => disjoint_left.mp disjoint_interior_frontier (hLinterior hpL) hp⟩
  · rintro y ⟨p, hp, rfl⟩
    exact hkeq hp

private theorem exists_isOpen_graph_upper_saddle_cap {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (D T A Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ))
    (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (G : ℝ → Plane ≃ₘ[ℝ] Plane)
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)}
    {c s h t₀ δ d ε σ r b m : ℝ}
    (hs : 0 < s) (hh1 : h < 1) (ht₀ : 0 < t₀)
    (ht₀d : t₀ < d) (hdδ : d < δ) (hε : 0 < ε)
    (hσ : σ ^ 2 = 1) (ht₀b : c + s + t₀ ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m ((G (c + s + t₀)).symm y) (ψ t), ψ t))
    (hQcap : Q '' ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}) =
      {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})
    (Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (η : unitInterval → SphereTwo)
    (hslices : ∀ t ∈ Icc (-δ) δ, ∀ u, e (Φ (t - δ / 2) (η u)) 2 = c + s + t)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {θ : ℝ × ℝ → ℝ}
    (hθ1 : ∀ t u, t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1))
    (hrawU : ∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U) :
    let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
    let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - δ / 2) (η q.2)))).1
    (∀ t ∈ Icc (-d) d, ∀ u, T (γ (t, u), c + s + t) = (γ (t₀, u), c + s + t)) →
    G (c + s + t₀) '' Metric.sphere 0 r =
      B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪ range (fun u => γ (t₀, u)) →
    ((G (c + s + t₀) '' Metric.closedBall 0 r) ×ˢ Icc (c + s + t₀) b) ∩
      range (T ∘ L ∘ e) =
        (G (c + s + t₀) '' Metric.sphere 0 r) ×ˢ Icc (c + s + t₀) b →
    heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∩ range (L ∘ e) =
      D '' {q | c + s + t₀ ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} →
    ∀ j ∈ Ioo (t₀ / 2) t₀, ∃ W : Set (Plane × ℝ), IsOpen W ∧
      Q '' (((G (c + s + t₀) '' Metric.sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
        ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})) ⊆ W ∧
      W ∩ range (Q ∘ T ∘ L ∘ e) = W ∩ {q : Plane × ℝ | q.2 = m - ‖q.1‖ ^ 2 / 2} := by
  intro L γ hTarc hcircleRef hwhole hinter
  let Ucap : ℝ → Set (Plane × ℝ) := fun j =>
    ((G (c + s + t₀) '' Metric.sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
      ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})
  have hupperRange (j : ℝ) (hj : j ∈ Ioo (t₀ / 2) t₀) : Ucap j ⊆ range (T ∘ L ∘ e) := by
    have hsubraw : Icc j t₀ ⊆ Icc (-ε) d := by
      intro t ht
      exact ⟨by linarith [hj.1, ht.1], ht.2.trans ht₀d.le⟩
    have hsubδ : Icc j t₀ ⊆ Icc (-δ) δ := by
      intro t ht
      exact ⟨by linarith [hj.1, ht.1], ht.2.trans (ht₀d.trans hdδ).le⟩
    have hsubd : Icc j t₀ ⊆ Icc (-d) d := by
      intro t ht
      exact ⟨by linarith [hj.1, ht.1], ht.2.trans ht₀d.le⟩
    have hfullWall :
        (G (c + s + t₀) '' Metric.sphere 0 r) ×ˢ
          Icc (c + s + j) (c + s + t₀) ⊆ range (T ∘ L ∘ e) := by
      rw [range_comp]
      apply reference_cylinder_subset_image_of_saddle_band B T hs.le hh1
        (by linarith [hj.1] : 0 < j) hσ _ _ _ _ hcircleRef
      · intro t ht z hzwidth hzlevel
        refine ⟨β z, ?_⟩
        change L (e (β z)) = _
        rw [hgraph z (hrawU t (hsubraw ht) z hzwidth hzlevel), hzlevel]
        congr 1
        ring
      · intro t ht z hzwidth hzlevel
        have h := hTmodel (t, z) (hKV ⟨hsubraw ht, hzwidth, hzlevel⟩)
        change T (B z, c + s + t) =
          (B (saddleBandCurve z (θ (t, z.1) * (t₀ - t))), c + s + t) at h
        rw [hθ1 t z.1 (Or.inl (hj.1.le.trans ht.1)), one_mul] at h
        exact h
      · intro t ht u
        exact ⟨Φ (t - δ / 2) (η u), Prod.ext rfl (hslices t (hsubδ ht) u)⟩
      · intro t ht u
        exact hTarc t (hsubd ht) u
    intro q hq
    rcases hq with ⟨hqC, hqt⟩ | ⟨z, hz, rfl⟩
    · by_cases ht : q.2 ≤ c + s + t₀
      · exact hfullWall ⟨hqC, hqt.1, ht⟩
      · exact (hwhole.symm.subset ⟨hqC, (not_le.mp ht).le, hqt.2⟩).2
    · have hDz : D z ∈ range (L ∘ e) :=
        (hinter.symm.subset ⟨z, ⟨ht₀b.trans hz.1, hz.2⟩, rfl⟩).2
      obtain ⟨x, hx⟩ := hDz
      exact ⟨x, congrArg T hx⟩
  have himage (j : ℝ) (hj : c + s + j ≤ b) :
      Q '' Ucap j = {q : Plane × ℝ | ψ (c + s + j) ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} :=
    Diffeomorph.image_reference_cylinder_union_cap Q (G (c + s + t₀)).toEquiv ψ.toEquiv
      hbm hr hrsq hj hψ hψb hQfull hQcap
  have heQT : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞ (Q ∘ T ∘ L ∘ e) :=
    ((he.continuousLinearEquiv_comp L).diffeomorph_comp T).diffeomorph_comp Q
  intro j hj
  let j' := (t₀ / 2 + j) / 2
  have hj' : j' ∈ Ioo (t₀ / 2) t₀ := by
    dsimp only [j']
    constructor <;> linarith [hj.1, hj.2]
  have hj'j : j' < j := by dsimp only [j']; linarith [hj.1]
  let q : Plane → ℝ := fun y => m - ‖y‖ ^ 2 / 2
  let O : Set Plane := {y | ψ (c + s + j') < q y}
  have hq : ContDiff ℝ ∞ q := contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  have hO : IsOpen O := isOpen_lt continuous_const hq.continuous
  have hgraphO : (fun y => (y, q y)) '' O ⊆ range (Q ∘ T ∘ L ∘ e) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyimage := (himage j' (by linarith [hj'.2])).symm.subset
      (show (y, q y) ∈ {p : Plane × ℝ | ψ (c + s + j') ≤ p.2 ∧ p.2 = m - ‖p.1‖ ^ 2 / 2}
        from ⟨hy.le, rfl⟩)
    obtain ⟨z, hz, hQz⟩ := hyimage
    obtain ⟨x, hx⟩ := hupperRange j' hj' hz
    exact ⟨x, (congrArg Q hx).trans hQz⟩
  obtain ⟨W, hW, hgraphW, _, hWeq⟩ := heQT.exists_isOpen_inter_range_eq_graph
    hO hq.contDiffOn (by simp) hgraphO
  refine ⟨W, hW, ?_, hWeq⟩
  intro z hz
  have hzcap := (himage j (by linarith [hj.2])).subset hz
  apply hgraphW
  refine ⟨z.1, ?_, Prod.ext rfl hzcap.2.symm⟩
  change ψ (c + s + j') < m - ‖z.1‖ ^ 2 / 2
  rw [← hzcap.2]
  exact (hψ (by linarith)).trans_le hzcap.1


private theorem isCompact_reference_circle_compl_selected_arc
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s τ σ h k r : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hσ : σ ^ 2 = 1)
    (hh1 : h < 1) (hk : k ≤ h) (hr : 0 < r)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hcurveV : saddleBandLevelCurve s τ σ '' Ioo (-h) h ⊆ V)
    (hcurve : ∀ u ∈ Ioo (-h) h, B (saddleBandLevelCurve s τ σ u) ∈ G '' sphere 0 r)
    (hside : ∀ z ∈ V, B z ∈ G '' closedBall 0 r ↔
      s + τ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) :
    IsCompact (G '' sphere 0 r \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-k) k)) := by
  let O : Set (ℝ × ℝ) := V ∩ {z | z.1 ∈ Ioo (-k) k ∧ 0 < σ * z.2}
  have hO : IsOpen O := hV.inter (((isOpen_Ioo (a := -k) (b := k)).preimage continuous_fst).inter
    (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_const (y := σ)).mul continuous_snd)))
  have hEq : (G '' sphere 0 r) ∩ (B '' O) = B '' (saddleBandLevelCurve s τ σ '' Ioo (-k) k) := by
    apply Subset.antisymm
    · rintro _ ⟨hzC, z, hzO, rfl⟩
      have heq := PlanarJordan.cap_circle_height_eq_on_side_neighborhood B.toHomeomorph G.toHomeomorph hr hV hside hzO.1 hzC
      have hu : z.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [hzO.2.1.1, hk, hh1],
        hzO.2.1.2.trans_le hk |>.trans hh1⟩
      have hden : 1 - z.1 ^ 2 ≠ 0 := by nlinarith only [hu.1, hu.2]
      have hzcurve := saddleBandCurve_eq_saddleBandLevelCurve (s := s) (t := 0)
        hσ hden hzO.2.2 (by simp)
      rw [saddleBandCurve_zero, heq, show s + τ - s + 0 = τ by ring] at hzcurve
      exact ⟨z, ⟨z.1, hzO.2.1, hzcurve.symm⟩, rfl⟩
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have huh : u ∈ Ioo (-h) h := ⟨by linarith only [hu.1, hk], hu.2.trans_le hk⟩
      have hu1 : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [huh.1, hh1], huh.2.trans hh1⟩
      refine ⟨hcurve u huh, saddleBandLevelCurve s τ σ u, ⟨hcurveV ⟨u, huh, rfl⟩, hu, ?_⟩, rfl⟩
      change 0 < σ * (σ * Real.sqrt _)
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
      exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num)
        (add_pos_of_pos_of_nonneg hτ (mul_nonneg hs (sq_nonneg u))))
        (by nlinarith only [hu1.1, hu1.2]))
  rw [← hEq, sdiff_self_inter]
  exact ((isCompact_sphere 0 r).image G.continuous).diff (B.toHomeomorph.isOpenMap _ hO)


private theorem exists_exp_projection_eq_imp_mem_reference_wall
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s t₀ δ σ h R r v₀ a b : ℝ} (hs : 0 ≤ s) (ht₀ : 0 < t₀)
    (ht₀δ : t₀ < δ) (hσ : σ ^ 2 = 1) (hh : 0 < h) (hh1 : h < 1)
    (hr : 0 < r) (hv₀ : 0 ≤ v₀) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-R) R)
    (hclear : ∀ a < t₀, ∃ ρ > 0, cthickening ρ
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (G '' closedBall 0 r)ᶜ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, |p.1.1| ≤ 5 * h / 8)
    (hbottom : ∀ p ∈ K, -v₀ ≤ σ * p.1.2)
    (henergy : ∀ p ∈ K, (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 ≤ s + t₀)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hcurveV : saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ V)
    (hside : ∀ z ∈ V, B z ∈ G '' closedBall 0 r ↔
      s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) :
    ∃ ρ > 0, ∀ μ ∈ Ioo (0 : ℝ) ρ, ∀ p ∈ K,
      ∀ q ∈ (G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc a b,
        Real.exp (-μ * p.2) • G.symm (B p.1) = Real.exp (-μ * q.2) • G.symm q.1 →
        (B.symm q.1, q.2) ∈ (fun w : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ w.1, w.2)) ''
          {w | |w.1| ≤ 7 * h / 8 ∧ h / 2 ≤ |w.1| ∧ w.2 ∈ Icc a b} := by
  let Oraw : Set (ℝ × ℝ) := V ∩ {z | |z.1| < 7 * h / 8 ∧ 0 < σ * z.2}
  let O : Set Schoenflies.Plane := B '' Oraw
  have hOraw : IsOpen Oraw := hV.inter
    ((isOpen_lt continuous_fst.abs (continuous_const (y := 7 * h / 8))).inter
      (isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_const (y := σ)).mul continuous_snd)))
  have hO : IsOpen O := B.toHomeomorph.isOpenMap _ hOraw
  let Kphys : Set (Schoenflies.Plane × ℝ) := (fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' K
  have hKphys : IsCompact Kphys := hK.image ((B.continuous.comp continuous_fst).prodMk continuous_snd)
  have hcontact : (B '' (Prod.fst '' K)) ∩ (G '' sphere 0 r) ⊆
      B '' (saddleBandLevelCurve s t₀ σ '' Icc (-(5 * h / 8)) (5 * h / 8)) :=
    saddle_lower_band_inter_cap_circle_subset B G hs ht₀ ht₀δ hσ hh1
      (by linarith) hv₀ hv₀t hupper hclear
      (by rintro z ⟨p, hp, rfl⟩; exact hwidth p hp)
      (by rintro z ⟨p, hp, rfl⟩; exact hbottom p hp)
      (by rintro z ⟨p, hp, rfl⟩; exact henergy p hp)
  have hKO : (Prod.fst '' Kphys) ∩ (G '' sphere 0 r) ⊆ O := by
    rintro y ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hyC⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hcontact ⟨⟨p.1, mem_image_of_mem _ hp, rfl⟩, hyC⟩
    have hui : u ∈ Ioo (-h) h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have huunit : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hui.1], hui.2.trans hh1⟩
    refine ⟨saddleBandLevelCurve s t₀ σ u, ⟨hcurveV ⟨u, hui, rfl⟩, ?_⟩, heq⟩
    refine ⟨?_, ?_⟩
    · change |u| < 7 * h / 8
      exact (abs_le.mpr hu).trans_lt (by linarith)
    · change 0 < σ * (σ * Real.sqrt _)
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
      exact Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num)
        (add_pos_of_pos_of_nonneg ht₀ (mul_nonneg hs (sq_nonneg u))))
        (by nlinarith [huunit.1, huunit.2]))
  obtain ⟨ρ, hρ, hlocal⟩ := DifferentialGeometry.Analysis.exists_exp_smul_eq_imp_mem_of_isCompact
    G.symm.continuous G.symm.injective hKphys ((isCompact_sphere 0 r).image G.continuous)
    (isCompact_Icc (a := a) (b := b)) hO hKO
  refine ⟨ρ, hρ, ?_⟩
  intro μ hμ p hp q hq heq
  have hqO := hlocal μ hμ (B p.1, p.2) (mem_image_of_mem _ hp) q ⟨hq.1.1, hq.2⟩ heq
  obtain ⟨z, hz, hzq⟩ := hqO
  have hzC : B z ∈ G '' sphere 0 r := hzq ▸ hq.1.1
  have hlevel := PlanarJordan.cap_circle_height_eq_on_side_neighborhood B.toHomeomorph G.toHomeomorph hr hV hside hz.1 hzC
  have huunit : z.1 ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hz.2.1.trans (by linarith))
  have hden : 1 - z.1 ^ 2 ≠ 0 := by nlinarith [huunit.1, huunit.2]
  have hzcurve := saddleBandCurve_eq_saddleBandLevelCurve (s := s) (t := 0) hσ hden hz.2.2 (by simp)
  rw [saddleBandCurve_zero, hlevel] at hzcurve
  have ht : s + t₀ - s + 0 = t₀ := by ring
  rw [ht] at hzcurve
  have hwidthlo : h / 2 ≤ |z.1| := by
    by_contra hn
    have hsmall : |z.1| < 5 * h / 8 := (lt_of_not_ge hn).trans (by linarith)
    apply hq.1.2
    exact ⟨z, ⟨z.1, abs_lt.mp hsmall, hzcurve.symm⟩, hzq⟩
  refine ⟨(z.1, q.2), ⟨hz.2.1.le, hwidthlo, hq.2⟩, ?_⟩
  change (saddleBandLevelCurve s t₀ σ z.1, q.2) = (B.symm q.1, q.2)
  refine Prod.ext ?_ rfl
  rw [← hzcurve, ← hzq, B.symm_apply_apply]

private theorem exists_injOn_exp_projection_union_reference_cylinder
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s t₀ δ σ h R r v₀ a b δproj : ℝ} (hs : 0 ≤ s) (ht₀ : 0 < t₀)
    (ht₀δ : t₀ < δ) (hσ : σ ^ 2 = 1) (hh : 0 < h) (hh1 : h < 1)
    (hr : 0 < r) (hv₀ : 0 ≤ v₀) (hv₀t : v₀ ^ 2 < 2 * t₀)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-R) R)
    (hclear : ∀ a < t₀, ∃ ρ > 0, cthickening ρ
      (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (G '' closedBall 0 r)ᶜ)
    {K : Set ((ℝ × ℝ) × ℝ)} (hK : IsCompact K)
    (hwidth : ∀ p ∈ K, |p.1.1| ≤ 5 * h / 8)
    (hbottom : ∀ p ∈ K, -v₀ ≤ σ * p.1.2)
    (henergy : ∀ p ∈ K, (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 ≤ s + t₀)
    {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hcurveV : saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ V)
    (hside : ∀ z ∈ V, B z ∈ G '' closedBall 0 r ↔
      s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    (hδproj : 0 < δproj)
    (hproj : ∀ μ ∈ Ioo (0 : ℝ) δproj,
      InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) • G.symm (B p.1))
        (K ∪ (fun w : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ w.1, w.2)) ''
          {w | |w.1| ≤ 7 * h / 8 ∧ h / 2 ≤ |w.1| ∧ w.2 ∈ Icc a b})) :
    ∃ δ > 0, δ ≤ δproj ∧ ∀ μ ∈ Ioo (0 : ℝ) δ,
      InjOn (fun q : Schoenflies.Plane × ℝ => Real.exp (-μ * q.2) • G.symm q.1)
        (((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' K) ∪
          ((G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc a b)) := by
  obtain ⟨ρ, hρ, hlocal⟩ := exists_exp_projection_eq_imp_mem_reference_wall B G
    hs ht₀ ht₀δ hσ hh hh1 hr hv₀ hv₀t hupper hclear hK hwidth hbottom henergy hV hcurveV hside
  refine ⟨min δproj ρ, lt_min hδproj hρ, min_le_left _ _, ?_⟩
  intro μ hμ
  have hμproj : μ ∈ Ioo (0 : ℝ) δproj := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμlocal : μ ∈ Ioo (0 : ℝ) ρ := ⟨hμ.1, hμ.2.trans_le (min_le_right _ _)⟩
  have hcross (p : (ℝ × ℝ) × ℝ) (hp : p ∈ K) (q : Schoenflies.Plane × ℝ)
      (hq : q ∈ (G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc a b)
      (heq : Real.exp (-μ * p.2) • G.symm (B p.1) = Real.exp (-μ * q.2) • G.symm q.1) :
      (B p.1, p.2) = q := by
    have htail := hlocal μ hμlocal p hp q hq heq
    have hmodel : p = (B.symm q.1, q.2) := by
      apply hproj μ hμproj (Or.inl hp) (Or.inr htail)
      simpa only [B.apply_symm_apply] using heq
    apply Prod.ext
    · have hy := congrArg (fun p : (ℝ × ℝ) × ℝ => B p.1) hmodel
      simpa only [B.apply_symm_apply] using hy
    · exact congrArg (fun p : (ℝ × ℝ) × ℝ => p.2) hmodel
  intro q hq w hw heq
  rcases hq with ⟨p, hp, rfl⟩ | hq
  · rcases hw with ⟨p', hp', rfl⟩ | hw
    · have he := hproj μ hμproj (Or.inl hp) (Or.inl hp') heq
      exact congrArg (fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) he
    · exact hcross p hp w hw heq
  · rcases hw with ⟨p, hp, rfl⟩ | hw
    · exact (hcross p hp q hq heq.symm).symm
    · exact DifferentialGeometry.Analysis.injOn_exp_smul_sphere_prod G.toHomeomorph hr.ne'
        hμ.1.ne' ⟨hq.1.1, mem_univ _⟩ ⟨hw.1.1, mem_univ _⟩ heq

open DifferentialGeometry.Topology.PlanarJordan in
private theorem exists_reference_cap_side
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Schoenflies.Plane)
    (G : Schoenflies.Plane ≃ₘ[ℝ] Schoenflies.Plane)
    {s t δ σ h R r : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (htδ : t < δ) (hσ : σ ^ 2 = 1) (hh : h < 1) (hr : 0 < r)
    {Γ S : Set Schoenflies.Plane}
    (hcircle : G '' sphere 0 r =
      B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) ∪ Γ)
    (hΓ : Γ ∩ B '' (Icc (-h) h ×ˢ Icc (-R) R) ⊆
      {B (saddleBandLevelCurve s t σ (-h)), B (saddleBandLevelCurve s t σ h)})
    (hcontact : (G '' closedBall 0 r) ∩ S = G '' sphere 0 r)
    (hopposite : B '' (saddleBandLevelCurve s t (-σ) '' Icc (-h) h) ⊆ S)
    (hrectangle : saddleBandLevelCurve s t (-σ) '' Icc (-h) h ⊆
      Icc (-h) h ×ˢ Icc (-R) R)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-R) R) :
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧
      saddleBandLevelCurve s t σ '' Ioo (-h) h ⊆ V ∧
      V ⊆ Ioo (-h) h ×ˢ Ioo (-R) R ∧
      ∀ z ∈ V, B z ∈ G '' closedBall 0 r ↔
        s + t ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := by
  let C := G '' sphere 0 r
  have hC : Schoenflies.IsSeparating C :=
    Schoenflies.jordan_curve_theorem (isJordanCurve_image_sphere G.toHomeomorph 0 hr)
  have hdisk : G '' closedBall 0 r = closure (Schoenflies.inside C) :=
    image_closedBall_eq_closure_inside_image_sphere G.toHomeomorph 0 hr
  have hbound (u : ℝ) (hu : u ∈ Ioo (-h) h) :
      |(saddleBandLevelCurve s t σ u).2| < R := by
    have hui : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans hh⟩
    have hden : 0 < 1 - u ^ 2 := by nlinarith [hui.1, hui.2]
    have hlo := saddleBandLevelCurve_height hs ht hσ hui (0 : ℝ)
    have hhi := saddleBandLevelCurve_height hs (ht.trans htδ) hσ hui (0 : ℝ)
    simp only [zero_add, saddleBandLevelCurve] at hlo hhi
    have hsq : (saddleBandLevelCurve s t σ u).2 ^ 2 <
        (saddleBandLevelCurve s δ σ u).2 ^ 2 := by
      by_contra hn
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hn) hden.le
      dsimp only [saddleBandLevelCurve] at hm
      nlinarith
    have hv := (hupper u ⟨hu.1.le, hu.2.le⟩).2
    have hR : 0 ≤ R := by linarith [hv.1, hv.2]
    have hsqR : (saddleBandLevelCurve s δ σ u).2 ^ 2 ≤ R ^ 2 := by nlinarith [hv.1, hv.2]
    apply abs_lt.mpr
    constructor <;> nlinarith
  have hselected (u : ℝ) (hu : u ∈ Ioo (-h) h) :
      B (saddleBandLevelCurve s t σ u) ∈ C :=
    hcircle.symm.subset (Or.inl ⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, rfl⟩)
  have hout (u : ℝ) (hu : u ∈ Ioo (-h) h) :
      B (saddleBandLevelCurve s t (-σ) u) ∉ closure (Schoenflies.inside C) := by
    rw [← hdisk]
    apply not_mem_image_closedBall_of_lt_saddleBandLevelCurve B.toHomeomorph G.toHomeomorph
      hs ht hσ hh hcircle hΓ hcontact hopposite hrectangle
      (hrectangle ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩)
    have hui : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2.trans hh⟩
    have hpos : 0 < σ * (σ * Real.sqrt (2 * (t + s * u ^ 2) / (1 - u ^ 2))) := by
      rw [← mul_assoc, ← pow_two, hσ, one_mul]
      exact Real.sqrt_pos.mpr (div_pos
        (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg ht (mul_nonneg hs (sq_nonneg u))))
        (by nlinarith [hui.1, hui.2]))
    change σ * (-σ * Real.sqrt (2 * (t + s * u ^ 2) / (1 - u ^ 2))) <
      σ * (σ * Real.sqrt (2 * (t + s * u ^ 2) / (1 - u ^ 2)))
    rw [neg_mul, mul_neg]
    linarith
  have hlevel (z : ℝ × ℝ) (hz : z ∈ Icc (-h) h ×ˢ Icc (-R) R) (hzC : B z ∈ C) :
      (0 : ℝ) + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = 0 + s + t := by
    have hsel : B z ∈ B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) := by
      rcases hcircle.subset hzC with hsel | hother
      · exact hsel
      · rcases hΓ ⟨hother, mem_image_of_mem B hz⟩ with heq | heq
        · exact ⟨_, ⟨-h, ⟨le_rfl, hz.1.1.trans hz.1.2⟩, rfl⟩, heq.symm⟩
        · exact ⟨_, ⟨h, ⟨hz.1.1.trans hz.1.2, le_rfl⟩, rfl⟩,
            (mem_singleton_iff.mp heq).symm⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, heq⟩ := hsel
    have hzEq := B.injective heq
    rw [← hzEq]
    exact saddleBandLevelCurve_height hs ht hσ
      ⟨by linarith [hu.1], hu.2.trans_lt hh⟩ 0
  obtain ⟨V, hV, hcurve, hVsub, _, hVside⟩ :=
    exists_open_side_neighborhood_of_saddleBandLevelCurve hC B hs ht hσ hh
      hbound hselected hout hlevel
  refine ⟨V, hV, hcurve, hVsub, ?_⟩
  intro z hz
  rw [hdisk]
  simpa only [zero_add] using hVside z hz

private theorem exists_isOpen_inter_range_eq_circle_strip
    {e : SphereTwo → Plane × ℝ} (he : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞ e)
    (G : Plane ≃ₘ[ℝ] Plane) {r : ℝ} (hr : 0 < r)
    {A : Set Plane} (hA : IsClosed A) {J : Set ℝ} (hJ : IsOpen J)
    (hwall : (G '' sphere 0 r \ A) ×ˢ J ⊆ range e) :
    ∃ W : Set (Plane × ℝ), IsOpen W ∧
      W ∩ range e = (G '' sphere 0 r \ A) ×ˢ J := by
  obtain ⟨γ, hγ, hγrange⟩ := exists_isSmoothEmbedding_addCircle_range_eq_sphere
    (E := Plane) (by simp) 0 hr
  let q : AddCircle (1 : ℝ) → Plane := G ∘ γ
  have hq : IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, Plane) ∞ q := hγ.diffeomorph_comp G
  have hqrange : range q = G '' sphere 0 r := by
    change range (G ∘ γ) = _
    rw [range_comp, hγrange]
  let O : TopologicalSpace.Opens (AddCircle (1 : ℝ)) := ⟨q ⁻¹' Aᶜ, hA.isOpen_compl.preimage hq.contMDiff.continuous⟩
  let I : TopologicalSpace.Opens ℝ := ⟨J, hJ⟩
  let w : O × I → Plane × ℝ := fun p => (q p.1.val, p.2.val)
  have hw : IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane × ℝ) ∞ w := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (hq.comp (IsSmoothEmbedding.of_opens O) (by simp)).prodMap
      (IsSmoothEmbedding.of_opens I)
  have hwset : range w = (G '' sphere 0 r \ A) ×ˢ J := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨hqrange.subset (mem_range_self p.1.val), p.1.property⟩, p.2.property⟩
    · rintro ⟨⟨hz, hzA⟩, hzt⟩
      obtain ⟨x, hx⟩ := hqrange.symm.subset hz
      exact ⟨(⟨x, by change q x ∉ A; rwa [hx]⟩, ⟨z.2, hzt⟩), Prod.ext hx rfl⟩
  have hwrange : range w ⊆ range e := hwset ▸ hwall
  let f := he.lift w hwrange
  have hf : IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 2) ∞ f :=
    he.isSmoothEmbedding_lift hw (by simp) hwrange
  have hfo : IsOpen (range f) :=
    Manifold.isOpen_range_of_isSmoothEmbedding (by simp [Module.finrank_prod]) hf
  obtain ⟨W, hW, hpre⟩ := he.isEmbedding.isInducing.isOpen_iff.mp hfo
  refine ⟨W, hW, ?_⟩
  rw [← hwset]
  ext z
  constructor
  · rintro ⟨hzW, x, rfl⟩
    have hx : x ∈ range f := by rw [← hpre]; exact hzW
    obtain ⟨p, rfl⟩ := hx
    exact ⟨p, (he.comp_lift hwrange p).symm⟩
  · rintro ⟨p, rfl⟩
    have hpW : e (f p) ∈ W := by change f p ∈ e ⁻¹' W; rw [hpre]; exact mem_range_self p
    rw [he.comp_lift hwrange] at hpW
    exact ⟨hpW, f p, he.comp_lift hwrange p⟩

private theorem exists_isOpen_boundary_collar_disjoint_cap_interior
    (B : (ℝ × ℝ) ≃ₜ Schoenflies.Plane) (G : Schoenflies.Plane ≃ₜ Schoenflies.Plane)
    {s t₀ δ ε d h ρ ell r σ : ℝ} (hs : 0 < s) (ht₀ : 0 < t₀)
    (ht₀δ : t₀ < δ) (ht₀d : t₀ < d) (hε : 0 < ε) (hεh : ε < s * h ^ 2 / 16)
    (hh : 0 < h) (hh1 : h < 1) (hσ : σ ^ 2 = 1)
    {θ : ℝ × ℝ → ℝ} (hθ01 : ∀ q, θ q ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0)
    (hθ1 : ∀ t u, t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1)
    {Γ S : Set Schoenflies.Plane}
    (hcircle : G '' sphere 0 r =
      B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪ Γ)
    (hΓ : Γ ∩ B '' (Icc (-h) h ×ˢ Icc (-ρ) ρ) ⊆
      {B (saddleBandLevelCurve s t₀ σ (-h)), B (saddleBandLevelCurve s t₀ σ h)})
    (hcontact : (G '' closedBall 0 r) ∩ S = G '' sphere 0 r)
    (hopposite : B '' (saddleBandLevelCurve s t₀ (-σ) '' Icc (-h) h) ⊆ S)
    (hrectangle : saddleBandLevelCurve s t₀ (-σ) '' Icc (-h) h ⊆
      Icc (-h) h ×ˢ Icc (-ρ) ρ)
    (hupper : ∀ u ∈ Icc (-h) h,
      saddleBandLevelCurve s δ σ u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
    {S₃ Z W : Set (Schoenflies.Plane × ℝ)} (hZ : IsOpen Z) (hW : IsOpen W)
    (hWeq : W ∩ S₃ =
      (G '' sphere 0 r \ B '' (saddleBandLevelCurve s t₀ σ '' Icc (-(3 * h / 4)) (3 * h / 4))) ×ˢ
        Ioo (ell - ε) (ell + d))
    (hfilled : (fun q : ℝ × (ℝ × ℝ) =>
        (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), ell + q.1)) ''
      {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
        s + q.1 ≤ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ∧
        (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤
          s + q.1 + (1 - θ (q.1, q.2.1)) * (t₀ - q.1)} ⊆ Z)
    (hZeq : Z ∩ S₃ = Z ∩ {q |
      (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
        s + (q.2 - ell) + θ (q.2 - ell, (B.symm q.1).1) * (t₀ - (q.2 - ell))}) :
    ∃ N : Set (Schoenflies.Plane × ℝ), IsOpen N ∧
      frontier (G '' closedBall 0 r) ×ˢ Icc (ell - ε / 2) (ell + t₀) ⊆ N ∧
      N ∩ S₃ ⊆ {q | q.1 ∉ interior (G '' closedBall 0 r)} := by
  let Q : Set (ℝ × ℝ) := Ioo (-h) h ×ˢ Ioo (-ρ) ρ
  let N : Set (Schoenflies.Plane × ℝ) := W ∪ (Z ∩ (fun q => B.symm q.1) ⁻¹' Q)
  have hQ : IsOpen Q := isOpen_Ioo.prod isOpen_Ioo
  have hN : IsOpen N := hW.union (hZ.inter (hQ.preimage (B.symm.continuous.comp continuous_fst)))
  have hstrict (u : ℝ) (hu : u ∈ Icc (-(3 * h / 4)) (3 * h / 4)) :
      saddleBandLevelCurve s t₀ σ u ∈ Q := by
    have hufull : u ∈ Icc (-h) h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hui : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hden : 0 < 1 - u ^ 2 := by nlinarith [hui.1, hui.2]
    have hlow := saddleBandLevelCurve_height hs.le ht₀ hσ hui (0 : ℝ)
    have hhigh := saddleBandLevelCurve_height hs.le (ht₀.trans ht₀δ) hσ hui (0 : ℝ)
    simp only [zero_add, saddleBandLevelCurve] at hlow hhigh
    have hsq : (saddleBandLevelCurve s t₀ σ u).2 ^ 2 <
        (saddleBandLevelCurve s δ σ u).2 ^ 2 := by
      by_contra hnot
      have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) hden.le
      change (1 - u ^ 2) * (saddleBandLevelCurve s δ σ u).2 ^ 2 ≤
        (1 - u ^ 2) * (saddleBandLevelCurve s t₀ σ u).2 ^ 2 at hm
      dsimp only [saddleBandLevelCurve] at hm
      nlinarith
    have hvupper := (hupper u hufull).2
    refine ⟨⟨by change -h < u; linarith [hu.1], by change u < h; linarith [hu.2]⟩, ?_⟩
    have hρ : 0 ≤ ρ := by linarith [hvupper.1, hvupper.2]
    have hhighsq : (saddleBandLevelCurve s δ σ u).2 ^ 2 ≤ ρ ^ 2 := by
      nlinarith [hvupper.1, hvupper.2]
    constructor <;> nlinarith
  have hwallZ (u : ℝ) (hu : u ∈ Icc (-h) h) (v : ℝ)
      (hv : v ∈ Icc (ell - ε / 2) (ell + t₀)) :
      (B (saddleBandLevelCurve s t₀ σ u), v) ∈ Z := by
    have ht : v - ell ∈ Icc (-ε) t₀ := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    obtain ⟨z, hz, hzimage⟩ := saddleBandLevelCurve_mem_image_cutoff_region
      hs hh1 ht₀ hεh hθ01 hθ0 ht (abs_le.mpr hu) hσ
    apply hfilled
    refine ⟨(v - ell, z), ⟨⟨ht.1, ht.2.trans ht₀d.le⟩, hz⟩, ?_⟩
    exact Prod.ext (congrArg B hzimage) (by simp)
  refine ⟨N, hN, ?_, ?_⟩
  · rintro ⟨y, v⟩ ⟨hy, hv⟩
    have hycircle : y ∈ G '' sphere 0 r := by
      simpa only [← G.image_frontier, frontier_closedBall'] using hy
    by_cases hyinner : y ∈ B '' (saddleBandLevelCurve s t₀ σ '' Icc (-(3 * h / 4)) (3 * h / 4))
    · obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hyinner
      right
      refine ⟨hwallZ u ⟨by linarith [hu.1], by linarith [hu.2]⟩ v hv, ?_⟩
      change B.symm (B (saddleBandLevelCurve s t₀ σ u)) ∈ Q
      rw [B.symm_apply_apply]
      exact hstrict u hu
    · left
      exact (hWeq.symm.subset ⟨⟨hycircle, hyinner⟩, ⟨by linarith [hv.1], by linarith [hv.2]⟩⟩).1
  · rintro q ⟨hq, hqS₃⟩
    rcases hq with hqW | ⟨hqZ, hqQ⟩
    · have hcircleq := (hWeq.subset ⟨hqW, hqS₃⟩).1.1
      have hfront : q.1 ∈ frontier (G '' closedBall 0 r) := by
        simpa only [← G.image_frontier, frontier_closedBall'] using hcircleq
      exact fun hi => disjoint_left.mp disjoint_interior_frontier hi hfront
    · let z := B.symm q.1
      have hzQ : z ∈ Q := hqQ
      have hmodel := (hZeq.subset ⟨hqZ, hqS₃⟩).2
      have henergy : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + t₀ := by
        change (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 =
          s + (q.2 - ell) + θ (q.2 - ell, z.1) * (t₀ - (q.2 - ell)) at hmodel
        rw [hmodel]
        by_cases ht : t₀ / 2 ≤ q.2 - ell
        · rw [hθ1 _ _ (Or.inl ht)]
          linarith
        · have hmul := mul_nonneg (sub_nonneg.mpr (hθ01 (q.2 - ell, z.1)).2)
            (show 0 ≤ t₀ - (q.2 - ell) by linarith)
          nlinarith
      have hzclosed : z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ :=
        ⟨⟨hzQ.1.1.le, hzQ.1.2.le⟩, ⟨hzQ.2.1.le, hzQ.2.2.le⟩⟩
      have hzside : σ * z.2 ≤ σ * (saddleBandLevelCurve s t₀ σ z.1).2 := by
        have hu : z.1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hzQ.1.1], by linarith [hzQ.1.2]⟩
        have hden : 0 < 1 - z.1 ^ 2 := by nlinarith [hu.1, hu.2]
        let v := (saddleBandLevelCurve s t₀ σ z.1).2
        have hheight : (1 - z.1 ^ 2) * (v ^ 2 + 2 * s) / 2 = s + t₀ := by
          simpa only [zero_add, saddleBandLevelCurve, v] using saddleBandLevelCurve_height hs.le ht₀ hσ hu 0
        have hsq : z.2 ^ 2 ≤ v ^ 2 := by
          by_contra hn
          have hm := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hden
          nlinarith
        have hv : 0 < σ * v := by
          change 0 < σ * (σ * Real.sqrt (2 * (t₀ + s * z.1 ^ 2) / (1 - z.1 ^ 2)))
          rw [← mul_assoc, ← pow_two, hσ, one_mul]
          exact Real.sqrt_pos.mpr (div_pos
            (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg ht₀ (mul_nonneg hs.le (sq_nonneg z.1)))) hden)
        have hsquare (w : ℝ) : (σ * w) ^ 2 = w ^ 2 := by rw [mul_pow, hσ, one_mul]
        have hsq' : (σ * z.2) ^ 2 ≤ (σ * v) ^ 2 := by simpa only [hsquare] using hsq
        change σ * z.2 ≤ σ * v
        nlinarith
      have hout := PlanarJordan.not_mem_interior_image_closedBall_of_le_saddleBandLevelCurve
        B G hs.le ht₀ hσ hh1 hcircle hΓ hcontact hopposite hrectangle hzclosed hzside
      change q.1 ∉ interior (G '' closedBall 0 r)
      simpa only [z, B.apply_symm_apply] using hout

private theorem exists_inverse_fiber_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : (ℝ × E) ≃ₘ[ℝ] (ℝ × E))
    (hF : ∀ p, (F p).1 = p.1) {t₀ : ℝ}
    (hF₀ : ∀ x, F (t₀, x) = (t₀, x)) :
    ∃ P : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun p : ℝ × E => P p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (P p.1).symm p.2) ∧
      (∀ t y, P t y = (F.symm (t, y)).2) ∧
      (∀ t y, (P t).symm y = (F (t, y)).2) ∧
      P t₀ = Diffeomorph.refl 𝓘(ℝ, E) E ∞ := by
  let F' : (ℝ × E) ≃ₘ⟮(𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E),
      (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E)⟯ (ℝ × E) :=
    { toEquiv := F.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact F.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact F.symm.contMDiff }
  let C := Diffeomorph.prodComm 𝓘(ℝ, E) 𝓘(ℝ, ℝ) E ℝ ∞
  let G := (C.trans F'.symm).trans C.symm
  have hFi (p : ℝ × E) : (F.symm p).1 = p.1 :=
    (hF (F.symm p)).symm.trans (congrArg Prod.fst (F.apply_symm_apply p))
  have hG (p : E × ℝ) : (G p).2 = p.2 := hFi (p.2, p.1)
  let P : ℝ → E ≃ₘ[ℝ] E := G.restrictFiber hG
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun p : ℝ × E => (F.symm p).2)
    exact F.symm.contDiff.snd
  · change ContDiff ℝ ∞ (fun p : ℝ × E => (F p).2)
    exact F.contDiff.snd
  · intro t y
    rfl
  · intro t y
    rfl
  · apply Diffeomorph.ext
    intro y
    change (F.symm (t₀, y)).2 = y
    have h := congrArg F.symm (hF₀ y)
    rw [F.symm_apply_apply] at h
    exact (congrArg Prod.snd h).symm

private theorem exists_height_preserving_diffeomorph_saddle_cutoff_model_and_cap_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ η : unitInterval → SphereTwo, ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - τ) (η q.2)))).1
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ γ ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => γ (t, u)) ∧
          ∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => γ (t, u)))) ∧
      ∃ r : ℝ, 0 < r ∧
      let m := e p 2
      let b := m - r ^ 2 / 2
      c + s + τ < b ∧
      ∃ A : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ z, (A z).2 = z.2) ∧
        (L ∘ e) '' connectedComponentIn {x | b ≤ e x 2} p =
          (fun y => A (y, m + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
      ∃ G : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => G z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (G z.1).symm z.2) ∧
        (∀ t ∈ Icc τ (b - (c + s)), C t = G (c + s + t) '' sphere 0 r) ∧
        (∀ t ∈ Icc (c + s + τ) b,
          (G t '' closedBall 0 r) ∩ ((fun x => (L (e x)).1) '' {x | e x 2 = t}) =
            G t '' sphere 0 r) ∧
      ∃ t₀ : ℝ, τ < t₀ ∧ t₀ < δ ∧ c + s + t₀ < b ∧
      ∃ d : ℝ, t₀ < d ∧ d < δ ∧
      ∃ ε > 0, ε < t₀ / 4 ∧ ε < s * h ^ 2 / 16 ∧
      ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q, θ q ∈ Icc (0 : ℝ) 1) ∧
        (∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0) ∧
        (∀ t u, t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1) ∧
        (∀ t u, t < t₀ / 4 → |u| < h / 4 → (t, u) ∉ tsupport θ) ∧
      ∃ κ : ContDiffBump (0 : ℝ), κ.rIn = h / 4 ∧ κ.rOut = h / 2 ∧
        (∀ t u, θ (t, u) =
          1 - (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * κ u) ∧
      ∃ ν > 0, Ioo (t₀ - ν) (t₀ + ν) ⊆ Ioo τ (min δ (b - (c + s))) ∧
      ∃ H : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => H z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (H z.1).symm z.2) ∧
        H (c + s + t₀) = G (c + s + t₀) ∧
        (∀ t, c + s + t₀ - ν < t → H t '' closedBall 0 r = G t '' closedBall 0 r) ∧
      ∃ D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ z, (D z).2 = z.2) ∧
        (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b m x t, t) = (H t x, t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : Plane) ρ, D (x, t) = A (x, t)) ∧
        D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 ≤ m - ‖z.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∧
        heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∩ range (L ∘ e) =
          D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2} ∧
      ∃ T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
        (∀ z, T z = (G (c + s + t₀) ((H z.2).symm z.1), z.2)) ∧
        (∀ z, (T z).2 = z.2) ∧
        (∀ y, T (y, c + s + t₀) = (y, c + s + t₀)) ∧
        (∀ t ∈ Icc (-d) d, ∀ u,
          T (γ (t, u), c + s + t) = (γ (t₀, u), c + s + t)) ∧
        ((G (c + s + t₀) '' closedBall 0 r) ×ˢ Icc (c + s + t₀) b) ∩
            range (T ∘ L ∘ e) =
          (G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + t₀) b ∧
      ∃ V : Set (ℝ × (ℝ × ℝ)), IsOpen V ∧
        {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
          (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V ∧
        (∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
          (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
            0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) /
              q.2.2 ^ 2)) ∧
        (∀ q ∈ V, T (B q.2, c + s + q.1) =
          (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) ∧
        (∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U) ∧
      let K : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
        (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}
      ∃ Z : Set (Plane × ℝ), IsOpen Z ∧
        Z ⊆ T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' V) ∧
        Z ∩ range (T ∘ L ∘ e) =
          Z ∩ {q | (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
            s + (q.2 - (c + s)) +
              θ (q.2 - (c + s), (B.symm q.1).1) * (t₀ - (q.2 - (c + s)))} ∧
        ∃ ρ > 0, cthickening ρ
          (T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' K)) ⊆ Z ∧
        cthickening ρ (T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) ''
          {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
            s + q.1 ≤ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ∧
              (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤
                s + q.1 + (1 - θ (q.1, q.2.1)) * (t₀ - q.1)})) ⊆ Z ∧
      ∃ R > 0, Icc (-h) h ×ˢ Icc (-R) R ⊆ U ∧
        (∀ t ∈ Icc (-δ) δ, ∀ σ' : ℝ, σ' ^ 2 = 1 → ∀ u ∈ Icc (-h) h,
          saddleBandLevelCurve s t σ' u ∈ Icc (-h) h ×ˢ Icc (-R) R) ∧
        (∀ a < t₀, ∃ ρ > 0, cthickening ρ
          (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
            (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (G (c + s + t₀) '' closedBall 0 r)ᶜ) ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ∃ g : (ℝ × ℝ) → ℝ,
        ContDiffOn ℝ ∞ g O ∧ (∀ z ∈ O, g z ∈ Ioo (-ε) (t₀ / 2)) ∧
        ∃ W : Set (Plane × ℝ), IsOpen W ∧ W ⊆ Z ∧
          W ⊆ {q | B.symm q.1 ∈ O ∧ q.2 - (c + s) ∈ Ioo (-ε) (t₀ / 2)} ∧
          T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) ''
            {q | q.1 ∈ Ioo (-ε) (t₀ / 2) ∧ |q.2.1| < h / 2 ∧
              (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}) ⊆ W ∧
          W ∩ range (T ∘ L ∘ e) = W ∩ {q | q.2 = c + s + g (B.symm q.1)} ∧
          (∀ t ∈ Icc (-δ) δ, ∀ u,
            B.symm (γ (t, u)) ∈ Icc (-h) h ×ˢ Icc (-R) R →
              B.symm (γ (t, u)) = saddleBandLevelCurve s t σ (-h) ∨
                B.symm (γ (t, u)) = saddleBandLevelCurve s t σ h) := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      r, hr, hab, A, hA, hnormal, hcap, Ψ, hΨ, hΨi, hΨa,
      G, hGformula, hG, hGi, hCcap, hcontact, hcapgerm,
      γ₀, η, hγ₀, hη, hηeq, hγ₀0, hγ₀1, hγrange, hηrange,
      Φ, hΦ, hΦi, hΦ0, T, hT, hδT, hTsh, ρ, hρ, N, hN, hηN, hheight, hNcircle,
      hsourcefamily, hplanefamily, hslices, hendpoints, hcoverage, hambient,
      hcompact, V, hV, hVe, htraceV, hcontactRect, hmodelRect, hrectangle, hrectangleLevel⟩ :=
    exists_closing_arc_family_and_height_cap_inter_rectangle_of_one_saddle he hnd hinj hone hconn
      B hU hzero hβ hs hgraph hβcrit hβindex
  obtain ⟨ε, hε, hεhalf, hendpoint⟩ := hendpoints
  let W : Set unitInterval := {u | (u : ℝ) < ε ∨ 1 - ε < (u : ℝ)}
  have hW : IsOpen W := (isOpen_lt continuous_subtype_val continuous_const).union
    (isOpen_lt continuous_const continuous_subtype_val)
  have hW0 : (0 : unitInterval) ∈ W := Or.inl (by simpa using hε)
  have hW1 : (1 : unitInterval) ∈ W := Or.inr (by change 1 - ε < 1; linarith)
  have hσsq : σ ^ 2 = 1 := by
    rcases hσ with hσ | hσ
    · rw [hσ]; norm_num
    · rw [mem_singleton_iff.mp hσ]; norm_num
  obtain ⟨R₀, τcap, hrR₀, hτcap, hrτcap, hnormal⟩ := hnormal
  obtain ⟨δcap, hδcap, R, hrR, hmodel⟩ := hcapgerm
  have hnormal' :
      (closedBall 0 R₀ ×ˢ closedBall (e p 2) τcap) ∩
        range (A.symm ∘ (EuclideanSpace.equivProdLast 2 ∘ e)) =
        (fun y => (y, e p 2 - ‖y‖ ^ 2 / 2)) '' closedBall 0 R₀ := by
    simpa only [Function.comp_def, neg_div, one_div_mul_eq_div, neg_mul,
      sub_eq_add_neg] using hnormal
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let γ : ℝ × unitInterval → Plane := fun q => (L (e (Φ (q.1 - δ / 2) (η q.2)))).1
  have hclear (t₀ : ℝ)
      (ht₀ : t₀ ∈ Ioo (δ / 2) (min δ (e p 2 - r ^ 2 / 2 - (c + s))))
      (a : ℝ) (ha : a < t₀) :
      ∃ ε > 0, cthickening ε
        (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
        (G (c + s + t₀) '' closedBall 0 r)ᶜ := by
    have ht₀pos : 0 < t₀ := (half_pos hδ).trans ht₀.1
    have ht₀δ : t₀ ≤ δ := (ht₀.2.trans_le (min_le_left _ _)).le
    have ht₀I : t₀ ∈ Icc (-δ) δ := ⟨by linarith, ht₀δ⟩
    have ht₀cap : t₀ ∈ Icc (δ / 2) (e p 2 - r ^ 2 / 2 - (c + s)) :=
      ⟨ht₀.1.le, (ht₀.2.trans_le (min_le_right _ _)).le⟩
    have hcircle : G (c + s + t₀) '' sphere 0 r =
        B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪
          range (fun u => γ (t₀, u)) :=
      (hCcap t₀ ht₀cap).symm.trans (hcoverage t₀ ⟨ht₀pos, ht₀δ⟩).union_eq.symm
    have hclosing : range (fun u => γ (t₀, u)) ∩
        B '' (Icc (-h) h ×ˢ Icc (-ρ) ρ) ⊆
        {B (saddleBandLevelCurve s t₀ σ (-h)), B (saddleBandLevelCurve s t₀ σ h)} := by
      rintro y ⟨⟨u, rfl⟩, z, hz, heq⟩
      change B z = γ (t₀, u) at heq
      have hmem : B.symm (γ (t₀, u)) ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ := by
        rw [← heq, B.symm_apply_apply]
        exact hz
      rcases hcontactRect t₀ ht₀I u hmem with hleft | hright
      · exact Or.inl (by simpa only [B.apply_symm_apply] using congrArg B hleft)
      · exact Or.inr (mem_singleton_iff.mpr
          (by simpa only [B.apply_symm_apply] using congrArg B hright))
    have hopposite : B '' (saddleBandLevelCurve s t₀ (-σ) '' Icc (-h) h) ⊆
        (fun x => (L (e x)).1) '' {x | e x 2 = c + s + t₀} := by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have hnegσ : (-σ) ^ 2 = 1 := by simpa only [neg_sq] using hσsq
      have hzu := hrectangle (hmodelRect t₀ ht₀I (-σ) hnegσ u hu)
      have huone : u ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hpoint := hgraph _ hzu
      rw [saddleBandLevelCurve_height hs.le ht₀pos hnegσ huone c] at hpoint
      exact ⟨β (saddleBandLevelCurve s t₀ (-σ) u), congrArg Prod.snd hpoint,
        congrArg Prod.fst hpoint⟩
    exact PlanarJordan.exists_cthickening_saddle_band_sublevel_disjoint_image_closedBall
      B.toHomeomorph (G (c + s + t₀)).toHomeomorph hs.le ht₀pos hσsq hh1 hcircle
      hclosing (hcontact (c + s + t₀) ⟨by linarith [ht₀cap.1], by linarith [ht₀cap.2]⟩)
      hopposite (by
        rintro _ ⟨u, hu, rfl⟩
        exact hmodelRect t₀ ht₀I (-σ) (by simpa only [neg_sq] using hσsq) u hu) ha
  have hgap : δ / 2 < min δ (e p 2 - r ^ 2 / 2 - (c + s)) :=
    lt_min (half_lt_self hδ) (by linarith)
  obtain ⟨t₀, hτt₀, ht₀⟩ := exists_between hgap
  have ht₀pos : 0 < t₀ := (half_pos hδ).trans hτt₀
  have ht₀δ : t₀ < δ := ht₀.trans_le (min_le_left _ _)
  have ht₀b : c + s + t₀ < e p 2 - r ^ 2 / 2 := by
    linarith [ht₀.trans_le (min_le_right _ _)]
  let d₀ := (t₀ + δ) / 2
  have ht₀d₀ : t₀ < d₀ := by dsimp [d₀]; linarith
  have hd₀δ : d₀ < δ := by dsimp [d₀]; linarith
  have hd₀pos : 0 < d₀ := ht₀pos.trans ht₀d₀
  have hJ : Icc (-d₀) d₀ ⊆ Ioo (-δ) δ := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨εcut, hεcut, hεcutd, hεcutt, hεcuth, θ, hθ, hθ01, hθ0, hθ1, hθzero,
      κ, hκin, hκout, hθformula, Ξ, hΞ, hΞi, hΞ0, hΞheight, hΞbase, hΞarc,
      ⟨Vcut, hVcut, hKcut, hΞcut, hVregular⟩, S, hS, hΞS⟩ :=
    PlanarJordan.exists_ambient_isotopy_closing_arc_eqOn_saddle_cutoff_region
      hplanefamily.contMDiffOn B hs hσsq hh hh1 (hδT.trans hTsh)
      (neg_neg_of_pos hd₀pos) ⟨ht₀pos, ht₀d₀⟩ hJ
      (fun t ht => (hslices t ht).1) hW hW0 hW1
      (v := fun u => (B.symm (γ₀ u)).1)
      (fun u hu => ⟨(hendpoint u hu).1, fun t ht => ((hendpoint u hu).2.2 t ht).2⟩)
      (fun t ht => ⟨(hslices t ht).2.2.1, (hslices t ht).2.2.2.1⟩)
      hcontactRect (fun t ht u hu => hmodelRect t ht 1 (by norm_num) u hu)
  have hrawU (t : ℝ) (ht : t ∈ Icc (-εcut) d₀) (z : ℝ × ℝ)
      (hz : |z.1| ≤ h) (hgraphz : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t) : z ∈ U := by
    apply hrectangle
    exact mem_rectangle_of_saddle_band_height_le (abs_lt.mp (hz.trans_lt hh1))
      (by rw [hgraphz]; linarith [ht.2])
      (hmodelRect d₀ ⟨by linarith, hd₀δ.le⟩ 1 (by norm_num) z.1 (abs_le.mp hz))
  obtain ⟨P, hP, hPi, hPformula, hPiformula, hP₀⟩ :=
    exists_inverse_fiber_family (Ξ 1) (hΞheight 1) (hΞbase 1)
  have hParc (t : ℝ) (ht : t ∈ Icc (-d₀) d₀) (u : unitInterval) :
      (P t).symm (γ (t, u)) = γ (t₀, u) := by
    rw [hPiformula]
    have hcur := congrArg Prod.snd (hΞarc 1 ⟨by norm_num, le_rfl⟩ t ht u)
    simpa only [sub_self, zero_mul, one_mul, zero_add] using hcur
  let ε₀ := min (t₀ / 4) ((d₀ - t₀) / 2)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (half_pos (sub_pos.mpr ht₀d₀))
  have hε₀t : ε₀ ≤ t₀ / 4 := min_le_left _ _
  have hε₀d : ε₀ ≤ (d₀ - t₀) / 2 := min_le_right _ _
  have hPC (t : ℝ) (ht : t ∈ Icc (t₀ - ε₀) (t₀ + ε₀)) :
      P t '' ((fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t₀ ≤ e x 2} p ∩ {x | e x 2 = c + s + t₀})) =
      (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t}) := by
    have htpos : 0 < t := by linarith [ht.1]
    have htJ : t ∈ Icc (-d₀) d₀ := by constructor <;> linarith [ht.1, ht.2]
    have htδ : t ≤ δ := htJ.2.trans hd₀δ.le
    apply PlanarJordan.image_circle_eq_of_closing_arc_and_saddle_band_time_change
      (P t).toEquiv B hs.le ht₀pos.le htpos hσsq hh1
      (hcoverage t ⟨htpos, htδ⟩) (hcoverage t₀ ⟨ht₀pos, ht₀δ.le⟩)
      (θ := fun u => θ (t, u))
      (fun u _ => hθ1 t u (Or.inl (by linarith [ht.1])))
      (hParc t htJ)
    intro z hz hgraphz
    change (P t).symm (B z) = _
    rw [hPiformula]
    have hzV : (t, z) ∈ Vcut := by
      apply hKcut
      refine ⟨⟨by linarith, htJ.2⟩, hz, hgraphz.ge, ?_⟩
      simp only [hgraphz, hθ1 t z.1 (Or.inl (by linarith [ht.1])), sub_self, zero_mul,
        add_zero, le_refl]
    have hmodel := congrArg Prod.snd (hΞcut 1 ⟨by norm_num, le_rfl⟩ (t, z) hzV)
    simpa only [one_mul] using hmodel
  let djoin := min ε₀ (min ((t₀ - δ / 2) / 2)
    ((min δ (e p 2 - r ^ 2 / 2 - (c + s)) - t₀) / 2))
  have hdjoin : 0 < djoin := lt_min hε₀
    (lt_min (half_pos (sub_pos.mpr hτt₀)) (half_pos (sub_pos.mpr ht₀)))
  have hdjoinε : djoin ≤ ε₀ := min_le_left _ _
  have hdjoinl : djoin ≤ (t₀ - δ / 2) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdjoinr : djoin ≤ (min δ (e p 2 - r ^ 2 / 2 - (c + s)) - t₀) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  let Q (t : ℝ) := P (t - (c + s))
  have hQ : ContDiff ℝ ∞ (fun z : ℝ × Plane => Q z.1 z.2) :=
    hP.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hQi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (Q z.1).symm z.2) :=
    hPi.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have hQ₀ : Q (c + s + t₀) = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞ := by
    simpa only [Q, add_sub_cancel_left] using hP₀
  have hcircle (t : ℝ) (ht : t ∈ Ioo (c + s + t₀ - djoin) (c + s + t₀ + djoin)) :
      Q t '' (G (c + s + t₀) '' sphere 0 r) = G t '' sphere 0 r := by
    have htime : t - (c + s) ∈ Icc (t₀ - ε₀) (t₀ + ε₀) := by
      constructor <;> linarith [ht.1, ht.2]
    have href : t₀ ∈ Icc (δ / 2) (e p 2 - r ^ 2 / 2 - (c + s)) :=
      ⟨hτt₀.le, by linarith⟩
    have htarget : t - (c + s) ∈ Icc (δ / 2) (e p 2 - r ^ 2 / 2 - (c + s)) := by
      constructor <;> linarith [ht.1, ht.2,
        min_le_right δ (e p 2 - r ^ 2 / 2 - (c + s))]
    have hh := hPC (t - (c + s)) htime
    dsimp only at hCcap
    rw [hCcap t₀ href, hCcap (t - (c + s)) htarget,
      show c + s + (t - (c + s)) = t by ring] at hh
    exact hh
  obtain ⟨εjoin, hεjoin, hεjoinle, _, F, hF, hFi, hFQ, _, hFdisk,
      D₀, hD₀, _, _, _, _, H, hH, hHi, hH₀, hHlo, hHhi,
      D, hD, _, hDlo, hDhi, hregion, hinter, hDlower⟩ :=
    exists_diffeomorph_heightCapRegion_lower_family_of_image_sphere_eq
      (L ∘ e) G Q hG hGi hQ hQi A hA
      (by linarith : c + s + δ / 2 ≤ c + s + t₀ - djoin)
      (by linarith [min_le_right δ (e p 2 - r ^ 2 / 2 - (c + s))] :
        c + s + t₀ + djoin < e p 2 - r ^ 2 / 2)
      hdjoin rfl hr hrR hrR₀.le hrτcap.le hδcap hmodel hnormal' hcontact hQ₀ hcircle
  have hεsub : Ioo (t₀ - εjoin) (t₀ + εjoin) ⊆
      Ioo (δ / 2) (min δ (e p 2 - r ^ 2 / 2 - (c + s))) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hHdisk (t : ℝ) (ht : c + s + t₀ - εjoin < t) :
      H t '' closedBall 0 r = G t '' closedBall 0 r := by
    rw [hHhi t ht, hFdisk]
  have hHsphere (t : ℝ) (ht : c + s + t₀ - εjoin < t) :
      H t '' sphere 0 r = G t '' sphere 0 r := by
    have hfrontH := (H t).toHomeomorph.image_frontier (closedBall (0 : Plane) r)
    have hfrontG := (G t).toHomeomorph.image_frontier (closedBall (0 : Plane) r)
    change H t '' frontier (closedBall (0 : Plane) r) = frontier (H t '' closedBall 0 r) at hfrontH
    change G t '' frontier (closedBall (0 : Plane) r) = frontier (G t '' closedBall 0 r) at hfrontG
    rw [frontier_closedBall (0 : Plane) hr.ne'] at hfrontH hfrontG
    exact hfrontH.trans ((congrArg frontier (hHdisk t ht)).trans hfrontG.symm)
  obtain ⟨T, hT, hTi, hTheight, hTbase, hTtrack, hTsets, hTwhole⟩ :=
    Diffeomorph.exists_diffeomorph_straightening_family H hH hHi (c + s + t₀)
  rw [hH₀] at hT hTi hTtrack hTsets hTwhole
  have hwhole :
      ((G (c + s + t₀) '' closedBall 0 r) ×ˢ Icc (c + s + t₀) (e p 2 - r ^ 2 / 2)) ∩
          range (T ∘ L ∘ e) =
        (G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + t₀) (e p 2 - r ^ 2 / 2) := by
    apply hTwhole (L ∘ e) (closedBall 0 r) (sphere 0 r)
    intro t ht
    have htime : c + s + t₀ - εjoin < t := by linarith [ht.1]
    rw [hHdisk t htime, hHsphere t htime]
    exact hcontact t ⟨by linarith [ht.1], ht.2⟩
  let d := min d₀ (t₀ + εjoin / 2)
  have ht₀d : t₀ < d := lt_min ht₀d₀ (by linarith)
  have hdd₀ : d ≤ d₀ := min_le_left _ _
  have hdδ : d < δ := hdd₀.trans_lt hd₀δ
  have hdjoin : d < t₀ + εjoin := (min_le_right _ _).trans_lt (by linarith)
  have hdsub : Icc (-d) d ⊆ Icc (-d₀) d₀ := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hTlower (t : ℝ) (ht : t < t₀ + εjoin) (y : Plane) :
      T (y, c + s + t) = ((Ξ 1 (t, y)).2, c + s + t) := by
    have htrack := hTtrack (c + s + t) ((G (c + s + t₀)).symm ((P t).symm y))
    rw [hHlo (c + s + t) (by linarith)] at htrack
    change T (P (c + s + t - (c + s))
      (G (c + s + t₀) ((G (c + s + t₀)).symm ((P t).symm y))), c + s + t) =
      (G (c + s + t₀) ((G (c + s + t₀)).symm ((P t).symm y)), c + s + t) at htrack
    simp only [add_sub_cancel_left, (G (c + s + t₀)).apply_symm_apply,
      (P t).apply_symm_apply] at htrack
    rwa [hPiformula] at htrack
  have hTarc (t : ℝ) (ht : t ∈ Icc (-d) d) (u : unitInterval) :
      T (γ (t, u), c + s + t) = (γ (t₀, u), c + s + t) := by
    rw [hTlower t (ht.2.trans_lt hdjoin), ← hPiformula, hParc t (hdsub ht)]
  let V := Vcut ∩ {q : ℝ × (ℝ × ℝ) | q.1 < t₀ + εjoin}
  have hV : IsOpen V := hVcut.inter (isOpen_lt continuous_fst continuous_const)
  let Kfilled : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧
    s + q.1 ≤ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤
        s + q.1 + (1 - θ (q.1, q.2.1)) * (t₀ - q.1)}
  have hKfilledV : Kfilled ⊆ V := by
    intro q hq
    exact ⟨hKcut ⟨⟨hq.1.1, hq.1.2.trans hdd₀⟩, hq.2⟩, hq.1.2.trans_lt hdjoin⟩
  have hrawFilled : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ Kfilled := by
    intro q hq
    refine ⟨hq.1, hq.2.1, hq.2.2.ge, ?_⟩
    rw [hq.2.2]
    by_cases ht : q.1 ≤ t₀
    · exact le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr (hθ01 _).2) (sub_nonneg.mpr ht))
    · rw [hθ1 q.1 q.2.1 (Or.inl (by linarith))]
      simp
  have hKV : {q : ℝ × (ℝ × ℝ) | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V :=
    hrawFilled.trans hKfilledV
  have hVreg (q : ℝ × (ℝ × ℝ)) (hq : q ∈ V) :
      θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
        (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
          0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) /
            q.2.2 ^ 2) := by
    simpa only [one_mul] using hVregular 1 ⟨by norm_num, le_rfl⟩ q hq.1
  have hTmodel (q : ℝ × (ℝ × ℝ)) (hq : q ∈ V) :
      T (B q.2, c + s + q.1) =
        (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1) := by
    rw [hTlower q.1 hq.2, hΞcut 1 ⟨by norm_num, le_rfl⟩ q hq.1, one_mul]
  let K : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧
    (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}
  have hKU : Prod.snd '' K ⊆ U := by
    rintro z ⟨q, hq, rfl⟩
    exact hrawU q.1 ⟨hq.1.1, hq.1.2.trans hdd₀⟩ q.2 hq.2.1 hq.2.2
  have hfilledRect (q : ℝ × (ℝ × ℝ)) (hq : q ∈ Kfilled) :
      q.2 ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ := by
    have henergy : (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤ s + d := by
      have hfirst := mul_nonneg (hθ01 (q.1, q.2.1)).1 (sub_nonneg.mpr hq.1.2)
      have hsecond := mul_nonneg (sub_nonneg.mpr (hθ01 (q.1, q.2.1)).2)
        (sub_nonneg.mpr ht₀d.le)
      nlinarith only [hfirst, hsecond, hq.2.2.2]
    exact mem_rectangle_of_saddle_band_height_le (abs_lt.mp (hq.2.1.trans_lt hh1))
      henergy (hmodelRect d ⟨by linarith, hdδ.le⟩ 1 (by norm_num) q.2.1
        (abs_le.mp hq.2.1))
  have henergyContinuous : Continuous (fun q : ℝ × (ℝ × ℝ) =>
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2) := by fun_prop
  have hupperContinuous : Continuous (fun q : ℝ × (ℝ × ℝ) =>
      s + q.1 + (1 - θ (q.1, q.2.1)) * (t₀ - q.1)) := by fun_prop
  have hfilledClosed : IsClosed Kfilled :=
    (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (continuous_snd.fst.abs) continuous_const).inter
        ((isClosed_le (continuous_const.add continuous_fst) henergyContinuous).inter
          (isClosed_le henergyContinuous hupperContinuous)))
  have hfilledCompact : IsCompact Kfilled := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset
      hfilledClosed (show Kfilled ⊆ Icc (-εcut) d ×ˢ (Icc (-h) h ×ˢ Icc (-ρ) ρ) from ?_)
    exact fun q hq => ⟨hq.1, hfilledRect q hq⟩
  let Vphys : Set (Plane × ℝ) := {p | (p.2 - (c + s), B.symm p.1) ∈ V}
  have hVphys : IsOpen Vphys := hV.preimage
    ((continuous_snd.sub continuous_const).prodMk (B.symm.continuous.comp continuous_fst))
  have hVphysEq : Vphys =
      (fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' V := by
    ext y
    constructor
    · intro hy
      refine ⟨(y.2 - (c + s), B.symm y.1), hy, ?_⟩
      simp only [B.apply_symm_apply]
      congr 1
      ring
    · rintro ⟨q, hq, rfl⟩
      simpa only [Vphys, mem_ofPred_eq, add_sub_cancel_left, B.symm_apply_apply] using hq
  let Wbox : Set (Plane × ℝ) := {p |
    (B.symm p.1).1 ∈ Ioo (-(2 * h)) (2 * h) ∧
      (B.symm p.1).2 ∈ Ioo (-(2 * ρ)) (2 * ρ) ∧
        p.2 - (c + s) ∈ Ioo (-(2 * δ)) (2 * δ)}
  have hWbox : IsOpen Wbox :=
    (isOpen_Ioo.preimage (B.symm.continuous.comp continuous_fst).fst).inter
      ((isOpen_Ioo.preimage (B.symm.continuous.comp continuous_fst).snd).inter
        (isOpen_Ioo.preimage (continuous_snd.sub continuous_const)))
  have hWboxGraph : Wbox ∩ range (L ∘ e) = Wbox ∩ {p |
      (1 - (B.symm p.1).1 ^ 2) * ((B.symm p.1).2 ^ 2 + 2 * s) / 2 =
        s + (p.2 - (c + s))} := by
    ext y
    have heq (hy : y ∈ Wbox) : y ∈ range (L ∘ e) ↔
        (1 - (B.symm y.1).1 ^ 2) * ((B.symm y.1).2 ^ 2 + 2 * s) / 2 =
          s + (y.2 - (c + s)) := by
      have hx := hrectangleLevel (B.symm y.1)
        ⟨⟨hy.1.1.le, hy.1.2.le⟩, ⟨hy.2.1.1.le, hy.2.1.2.le⟩⟩
        (y.2 - (c + s)) ⟨hy.2.2.1.le, hy.2.2.2.le⟩
      rwa [B.apply_symm_apply, show c + s + (y.2 - (c + s)) = y.2 by ring] at hx
    exact and_congr_right heq
  have hfilledPhysV :
      (fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' Kfilled ⊆ Vphys := by
    rw [hVphysEq]
    exact image_mono hKfilledV
  have hfilledPhysW :
      (fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' Kfilled ⊆ Wbox := by
    rintro _ ⟨q, hq, rfl⟩
    have hrect := hfilledRect q hq
    change (B.symm (B q.2)).1 ∈ Ioo (-(2 * h)) (2 * h) ∧
      (B.symm (B q.2)).2 ∈ Ioo (-(2 * ρ)) (2 * ρ) ∧
        c + s + q.1 - (c + s) ∈ Ioo (-(2 * δ)) (2 * δ)
    rw [B.symm_apply_apply, add_sub_cancel_left]
    exact ⟨⟨by linarith [hrect.1.1], by linarith [hrect.1.2]⟩,
      ⟨by linarith [hrect.2.1], by linarith [hrect.2.2]⟩,
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩⟩
  have hTmodelPhys (y : Plane × ℝ) (hy : y ∈ Vphys) :
      T y = (B (saddleBandCurve (B.symm y.1)
        (θ (y.2 - (c + s), (B.symm y.1).1) * (t₀ - (y.2 - (c + s))))), y.2) := by
    have hx := hTmodel (y.2 - (c + s), B.symm y.1) hy
    simpa only [B.apply_symm_apply,
      show c + s + (y.2 - (c + s)) = y.2 by ring] using hx
  obtain ⟨Z, _, hZ, hZTphys, _, hZeq, ρclear, hρclear, hρfilledZ⟩ :=
    DifferentialGeometry.Topology.Morse.exists_cthickening_inter_range_comp_eq_saddle_band_time_change
      B.toEquiv T.toHomeomorph hVphys hWbox hWboxGraph hTmodelPhys
      (ψ := fun q => θ q * (t₀ - q.1))
      (fun y hy => by
        rcases hVreg (y.2 - (c + s), B.symm y.1) hy with hz | hr
        · exact Or.inl hz
        · exact Or.inr ⟨hr.1, hr.2.1, hr.2.2.le⟩)
      (hfilledCompact.image (by fun_prop)) hfilledPhysV hfilledPhysW
  have hZT : Z ⊆ T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' V) := by
    rwa [hVphysEq] at hZTphys
  have hρZ : cthickening ρclear
      (T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' K)) ⊆ Z :=
    (cthickening_subset_of_subset _ (image_mono (image_mono hrawFilled))).trans hρfilledZ
  obtain ⟨O, hO, g, hg, hgt, Wgraph, hWgraph, hWZ, hWO, hgraphcover, hgrapheq⟩ :=
    exists_isOpen_inter_eq_graph_of_saddle_band_cutoff B.toHomeomorph κ.contDiff
      ht₀pos (show -εcut < t₀ / 2 by linarith) hθformula hZ hZeq
  have hactive : T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) ''
      {q | q.1 ∈ Ioo (-εcut) (t₀ / 2) ∧ |q.2.1| < h / 2 ∧
        (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}) ⊆ Wgraph := by
    rintro y ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have hqK : q ∈ K :=
      ⟨⟨hq.1.1.le, by linarith [hq.1.2]⟩, by linarith [hq.2.1], hq.2.2⟩
    have hqZ : T (B q.2, c + s + q.1) ∈ Z :=
      hρZ (self_subset_cthickening _ ⟨_, ⟨q, hqK, rfl⟩, rfl⟩)
    have hsourceq : L (e (β q.2)) = (B q.2, c + s + q.1) := by
      rw [hgraph q.2 (hKU ⟨q, hqK, rfl⟩), hq.2.2]
      congr 1
      ring
    apply hgraphcover
    refine ⟨⟨hqZ, β q.2, congrArg T hsourceq⟩, ?_, ?_⟩
    · change 0 < κ (B.symm (T (B q.2, c + s + q.1)).1).1
      rw [hTmodel q (hKV hqK), B.symm_apply_apply]
      change 0 < κ q.2.1
      apply κ.pos_of_mem_ball
      simpa only [mem_ball, Real.dist_eq, sub_zero, hκout] using hq.2.1
    · rw [hTheight]
      simpa only [add_sub_cancel_left] using hq.1
  exact ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
    η, hη, Φ, hΦ, hΦi, hΦ0, hplanefamily,
    (fun t ht => ⟨(hslices t ht).1, (hslices t ht).2.1⟩), hcoverage,
    r, hr, hab, A, hA, hcap, G, hG, hGi, hCcap, hcontact,
    t₀, hτt₀, ht₀δ, ht₀b, d, ht₀d, hdδ, εcut, hεcut, hεcutt, hεcuth,
    θ, hθ, hθ01, hθ0, hθ1, hθzero, κ, hκin, hκout, hθformula, εjoin, hεjoin, hεsub,
    H, hH, hHi, hH₀, hHdisk, D, hD, hDlo, hDhi, hregion, hinter,
    T, hT, hTheight, hTbase, hTarc, hwhole, V, hV, hKV, hVreg, hTmodel,
    (fun t ht => hrawU t ⟨ht.1, ht.2.trans hdd₀⟩), Z, hZ, hZT, hZeq,
    ρclear, hρclear, hρZ, hρfilledZ, ρ, hρ, hrectangle, hmodelRect, hclear t₀ ⟨hτt₀, ht₀⟩,
    O, hO, g, hg, hgt, Wgraph, hWgraph, hWZ, hWO, hactive, hgrapheq, hcontactRect⟩

private theorem isCompact_paraboloid_above (a m : ℝ) :
    IsCompact {z : Plane × ℝ | a ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2} := by
  have hc : Continuous (fun y : Plane => m - ‖y‖ ^ 2 / 2) :=
    continuous_const.sub ((continuous_norm.pow 2).div_const 2)
  have hclosed : IsClosed {z : Plane × ℝ | a ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2} :=
    (isClosed_le continuous_const continuous_snd).inter
      (isClosed_eq continuous_snd (hc.comp continuous_fst))
  apply IsCompact.of_isClosed_subset
    ((isCompact_closedBall (0 : Plane) (Real.sqrt (2 * (m - a)))).prod
      (isCompact_Icc (a := a) (b := m))) hclosed
  intro z hz
  exact ⟨mem_closedBall_zero_iff.mpr
    (Real.le_sqrt_of_sq_le (by linarith only [hz.1, hz.2])), hz.1,
    by linarith only [hz.2, sq_nonneg ‖z.1‖]⟩

private theorem exists_isOpen_graph_of_source_neck_and_cap
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) {ℓ a m : ℝ}
    {X : Set ((ℝ × ℝ) × ℝ)} {N U S Z : Set (Plane × ℝ)}
    (hcompact : IsCompact (((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X) ∪ N))
    (hactual : (fun q : Plane × ℝ => (q.1, ℓ + q.2)) ''
      (((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X) ∪ N) ⊆ S)
    (hcap : Q '' U = {q : Plane × ℝ | a ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})
    (hproj : InjOn (fun q : Plane × ℝ => (Q q).1)
      (((fun q : Plane × ℝ => (q.1, ℓ + q.2)) ''
        (((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X) ∪ N)) ∪ U))
    (hsource : ∃ O : Set Plane, IsOpen O ∧ ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g O ∧
      ∃ W : Set (Plane × ℝ), IsOpen W ∧
        Q '' ((fun q : (ℝ × ℝ) × ℝ => (B q.1, ℓ + q.2)) '' X) ⊆ W ∧
          W ⊆ Q '' Z ∧ W ⊆ {q | q.1 ∈ O} ∧
          W ∩ Q '' S = W ∩ {q | q.2 = g q.1})
    (hneck : ∃ W : Set (Plane × ℝ), IsOpen W ∧
      Q '' ((fun q : Plane × ℝ => (q.1, ℓ + q.2)) '' N) ⊆ W ∧
      W ∩ Q '' S = W ∩ {q | q.2 = m - ‖q.1‖ ^ 2 / 2})
    (hupper : ∃ W : Set (Plane × ℝ), IsOpen W ∧ Q '' U ⊆ W ∧
      W ∩ Q '' S = W ∩ {q | q.2 = m - ‖q.1‖ ^ 2 / 2}) :
    IsCompact (((fun q : Plane × ℝ => (q.1, ℓ + q.2)) ''
      (((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X) ∪ N)) ∪ U) ∧
    ∃ O : Set Plane, IsOpen O ∧ ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g O ∧
      ∃ W : Set (Plane × ℝ), IsOpen W ∧
        Q '' (((fun q : Plane × ℝ => (q.1, ℓ + q.2)) ''
          (((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X) ∪ N)) ∪ U) ⊆ W ∩ Q '' S ∧
        W ⊆ {q | q.1 ∈ O} ∧ W ∩ Q '' S = W ∩ {q | q.2 = g q.1} := by
  obtain ⟨Osrc, hOsrc, gsrc, hgsrc, Wsrc, hWsrc, hsourceX, _, hWsrcO, hsourceEq⟩ := hsource
  obtain ⟨Wneck, hWneck, hneckW, hneckEq⟩ := hneck
  obtain ⟨Wcap, hWcap, hcapW, hcapEq⟩ := hupper
  let A := (fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X
  have hsourceW : Q '' ((fun q : Plane × ℝ => (q.1, ℓ + q.2)) '' A) ⊆ Wsrc := by
    rintro _ ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
    exact hsourceX ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  let K := ((fun q : Plane × ℝ => (q.1, ℓ + q.2)) '' (A ∪ N)) ∪ U
  have hKcompact : IsCompact (Q '' K) := by
    rw [show K = _ ∪ U from rfl, image_union]
    exact ((hcompact.image (continuous_fst.prodMk
      (continuous_const.add continuous_snd))).image Q.continuous).union
        (hcap.symm ▸ isCompact_paraboloid_above a m)
  have hKrange : Q '' K ⊆ Q '' S := by
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with hz | hz
    · exact mem_image_of_mem Q (hactual hz)
    · exact (hcapEq.symm.subset ⟨hcapW (mem_image_of_mem Q hz),
        (hcap.subset (mem_image_of_mem Q hz)).2⟩).2
  have hKinj : InjOn (Prod.fst : Plane × ℝ → Plane) (Q '' K) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ heq
    exact congrArg Q (hproj hz hw heq)
  have hqpar : ContDiff ℝ ∞ (fun y : Plane => m - ‖y‖ ^ 2 / 2) :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).div_const 2)
  have hlocal (z : Plane × ℝ) (hz : z ∈ Q '' K) :
      ∃ O : Set Plane, IsOpen O ∧ ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∃ W : Set (Plane × ℝ), IsOpen W ∧ z ∈ W ∧ W ⊆ O ×ˢ univ ∧
          W ∩ Q '' S = W ∩ {q | q.2 = g q.1} := by
    obtain ⟨w, hw, rfl⟩ := hz
    rcases hw with ⟨w, hw, rfl⟩ | hw
    · rcases hw with hw | hw
      · exact ⟨Osrc, hOsrc, gsrc, hgsrc, Wsrc, hWsrc,
          hsourceW ⟨_, ⟨w, hw, rfl⟩, rfl⟩, fun p hp => ⟨hWsrcO hp, mem_univ _⟩, hsourceEq⟩
      · exact ⟨univ, isOpen_univ, _, hqpar.contDiffOn, Wneck, hWneck,
          hneckW ⟨_, ⟨w, hw, rfl⟩, rfl⟩, fun p _ => ⟨mem_univ _, mem_univ _⟩, hneckEq⟩
    · exact ⟨univ, isOpen_univ, _, hqpar.contDiffOn, Wcap, hWcap,
        hcapW (mem_image_of_mem Q hw), fun p _ => ⟨mem_univ _, mem_univ _⟩, hcapEq⟩
  obtain ⟨O, hO, g, hg, W, hW, hKW, hWO, hWeq⟩ :=
    exists_isOpen_contDiffOn_graph_of_isCompact hKcompact hKrange hKinj hlocal
  exact ⟨Q.toHomeomorph.isCompact_image.mp hKcompact,
    O, hO, g, hg, W, hW, fun z hz => ⟨hKW hz, hKrange hz⟩,
    fun z hz => (hWO hz).1, hWeq⟩

private theorem disjoint_cylinder_and_quadratic_cap_interior
    (D T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (G : Plane ≃ₘ[ℝ] Plane)
    {a τ b m r : ℝ} {S R : Set (Plane × ℝ)}
    (hτb : τ ≤ b) (hr : 0 < r)
    (hregion : D '' {z : Plane × ℝ | τ ≤ z.2 ∧ z.2 ≤ m - ‖z.1‖ ^ 2 / 2} = R)
    (hinter : R ∩ S = D '' {z : Plane × ℝ | τ ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2})
    (hwhole : ((G '' closedBall 0 r) ×ˢ Icc τ b) ∩ T '' S =
      (G '' sphere 0 r) ×ˢ Icc τ b)
    (hlower : Disjoint (T '' S) (interior (G '' closedBall 0 r) ×ˢ Icc a τ)) :
    Disjoint (T '' S) (interior (G '' closedBall 0 r) ×ˢ Icc a b) ∧
      Disjoint (T '' S)
        ((D.trans T) '' {z : Plane × ℝ | b ≤ z.2 ∧ z.2 < m - ‖z.1‖ ^ 2 / 2}) := by
  constructor
  · apply disjoint_left.mpr
    rintro q hqS ⟨hqD, hqt⟩
    by_cases ht : q.2 ≤ τ
    · exact disjoint_left.mp hlower hqS ⟨hqD, hqt.1, ht⟩
    · have hqC : q.1 ∈ G '' sphere 0 r :=
        (hwhole.subset ⟨⟨interior_subset hqD, (lt_of_not_ge ht).le, hqt.2⟩, hqS⟩).1
      have hfront : q.1 ∈ frontier (G '' closedBall 0 r) := by
        change q.1 ∈ frontier (G.toHomeomorph '' closedBall 0 r)
        rw [← G.toHomeomorph.image_frontier, frontier_closedBall (0 : Plane) hr.ne']
        exact hqC
      exact disjoint_left.mp disjoint_interior_frontier hqD hfront
  · apply disjoint_left.mpr
    rintro _ hqS ⟨z, hz, rfl⟩
    obtain ⟨y, hy, heq⟩ := hqS
    have hyz : y = D z := T.injective heq
    rw [hyz] at hy
    have hzR : D z ∈ R := hregion.subset ⟨z, ⟨hτb.trans hz.1, hz.2.le⟩, rfl⟩
    obtain ⟨w, hw, heq⟩ := hinter.subset ⟨hzR, hy⟩
    have hwz := D.injective heq
    subst w
    exact hz.2.ne hw.2

private theorem disjoint_vertical_trace_of_source_neck_cap
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (G : Plane ≃ₘ[ℝ] Plane)
    (Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ)
    {ℓ ε j τ b m r α μ : ℝ} {X : Set ((ℝ × ℝ) × ℝ)}
    {N : Set Plane} {U S : Set (Plane × ℝ)}
    (hjτ : j ≤ τ) (hτb : ℓ + τ ≤ b)
    (htime : ∀ p ∈ X, p.2 ≤ j) (hN : N ⊆ G '' sphere 0 r)
    (hQlow : ∀ t ≤ ℓ + τ, ∀ y, Q (y, t) =
      ((α * Real.exp (-μ * t)) • G.symm y, ψ t))
    (hQcylinder : Q '' ((G '' sphere 0 r) ×ˢ Iic b) ⊆
      {q : Plane × ℝ | q.2 = m - ‖q.1‖ ^ 2 / 2})
    (hQU : Q '' U ⊆ {q : Plane × ℝ | q.2 = m - ‖q.1‖ ^ 2 / 2})
    (hsource : ∀ p ∈ X, ∀ t ∈ Ico (-ε / 2) p.2,
      (G (Real.exp (μ * (t - p.2)) • G.symm (B p.1)), ℓ + t) ∉ S)
    (hcap : ∀ q : Plane × ℝ, (Q q).2 = m - ‖(Q q).1‖ ^ 2 / 2 →
      ∀ t ∈ Ico (ℓ - ε / 2) q.2, Q.symm ((Q q).1, ψ t) ∉ S) :
    ∀ q ∈ ((fun p : Plane × ℝ => (p.1, ℓ + p.2)) ''
      (((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' X) ∪ (N ×ˢ Icc (-ε / 2) j))) ∪ U,
      ∀ t ∈ Ico (ℓ - ε / 2) q.2, Q.symm ((Q q).1, ψ t) ∉ S := by
  intro q hq t ht
  rcases hq with ⟨v, hv, rfl⟩ | hq
  · rcases hv with ⟨w, hw, rfl⟩ | ⟨hvN, hvt⟩
    · rw [Diffeomorph.symm_apply_fst_height_of_exponential_formula G Q ψ hQlow
        (s := ℓ + w.2) (by linarith only [htime w hw, hjτ])
        (t := t) (by dsimp only at ht; linarith only [ht.2, htime w hw, hjτ]) (B w.1)]
      have hrawt : t - ℓ ∈ Ico (-ε / 2) w.2 := by
        constructor <;> dsimp only at ht <;> linarith only [ht.1, ht.2]
      have hnot := hsource w hw (t - ℓ) hrawt
      rw [show t - ℓ - w.2 = t - (ℓ + w.2) by ring,
        show ℓ + (t - ℓ) = t by ring] at hnot
      exact hnot
    · apply hcap _ _ t ht
      exact hQcylinder ⟨(v.1, ℓ + v.2), ⟨hN hvN,
        by change ℓ + v.2 ≤ b; linarith only [hvt.2, hjτ, hτb]⟩, rfl⟩
  · exact hcap q (hQU (mem_image_of_mem Q hq)) t ht

private theorem exists_isOpen_graph_reference_neck
    {e : SphereTwo → Plane × ℝ} (he : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (G : Plane ≃ₘ[ℝ] Plane)
    (Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (ψ : ℝ ≃ ℝ)
    {s h ε τ σ ℓ d j b m r : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h < 1) (hε : 0 < ε) (hτ : 0 < τ)
    (hτd : τ ≤ d) (hj : j < τ) (hbaseb : ℓ + τ ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m (G.symm y) (ψ t), ψ t))
    (hwall : (G '' sphere 0 r \ B ''
      (saddleBandLevelCurve s τ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ
        Icc (ℓ - ε) (ℓ + d) ⊆ range e) :
    ∃ W : Set (Plane × ℝ), IsOpen W ∧
      Q '' ((fun q : Plane × ℝ => (q.1, ℓ + q.2)) ''
        ((G '' sphere 0 r \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ
          Icc (-ε / 2) j)) ⊆ W ∧
      W ∩ Q '' range e = W ∩ {q | q.2 = m - ‖q.1‖ ^ 2 / 2} := by
  let Ainner : Set Plane := B '' (saddleBandLevelCurve s τ σ '' Icc (-(h / 2)) (h / 2))
  have hAinner : IsClosed Ainner := by
    apply IsCompact.isClosed
    apply IsCompact.image _ B.continuous
    apply isCompact_Icc.image_of_continuousOn
    apply (contDiffOn_saddleBandLevelCurve hs hτ σ).continuousOn.mono
    intro u hu
    exact ⟨by linarith only [hu.1, hh1], by linarith only [hu.2, hh1]⟩
  have hneckRange : (G '' sphere 0 r \ Ainner) ×ˢ Ioo (ℓ - ε) (ℓ + τ) ⊆ range e := by
    rintro ⟨y, t⟩ ⟨⟨hy, hyA⟩, ht⟩
    apply hwall
    refine ⟨⟨hy, ?_⟩, ht.1.le, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      exact hyA ⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, heq⟩
    · linarith only [ht.2, hτd]
  obtain ⟨W, hW, hneckW, hneckEq⟩ :=
    exists_isOpen_inter_range_eq_paraboloid_of_cylinder he (by simp) Q G.toEquiv ψ
      (a := ℓ - ε) (d := ℓ + τ) (b := b) (m := m)
      hbaseb hbm hr hrsq hψ hψb hQfull hAinner hneckRange
  refine ⟨W, hW, ?_, by simpa only [range_comp] using hneckEq⟩
  rintro _ ⟨_, ⟨w, ⟨⟨hwC, hwA⟩, hwt⟩, rfl⟩, rfl⟩
  apply hneckW
  refine ⟨(w.1, ℓ + w.2), ⟨⟨hwC, ?_⟩, ?_, ?_⟩, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
    exact hwA ⟨_, ⟨u, ⟨by linarith only [hu.1, hh],
      by linarith only [hu.2, hh]⟩, rfl⟩, heq⟩
  · dsimp only
    linarith only [hwt.1, hε]
  · dsimp only
    linarith only [hwt.2, hj]

private theorem exists_isOpen_graph_cutoff_source_neck_cap {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (D T A Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ))
    (ψ : ℝ ≃ₘ[ℝ] ℝ)
    (G : ℝ → Plane ≃ₘ[ℝ] Plane)
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)}
    {c s h t₀ δ d ε σ r b m : ℝ}
    (hs : 0 < s) (hh : 0 < h) (hh1 : h < 1) (ht₀ : 0 < t₀)
    (ht₀d : t₀ < d) (hdδ : d < δ) (hε : 0 < ε)
    (hσ : σ ^ 2 = 1) (ht₀b : c + s + t₀ ≤ b)
    (hbm : b < m) (hr : 0 ≤ r) (hrsq : r ^ 2 = 2 * (m - b))
    (hψ : StrictMono ψ) (hψb : ψ b = b)
    (hQfull : ∀ t ≤ b, ∀ y, Q (y, t) =
      (quadraticLevelScaling b m ((G (c + s + t₀)).symm y) (ψ t), ψ t))
    (hQcap : Q '' ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}) =
      {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})
    (Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo) (η : unitInterval → SphereTwo)
    (hslices : ∀ t ∈ Icc (-δ) δ, ∀ u, e (Φ (t - δ / 2) (η u)) 2 = c + s + t)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {θ : ℝ × ℝ → ℝ}
    (hθ1 : ∀ t u, t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1))
    (hrawU : ∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U) :
    let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
    let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - δ / 2) (η q.2)))).1
    (∀ t ∈ Icc (-d) d, ∀ u, T (γ (t, u), c + s + t) = (γ (t₀, u), c + s + t)) →
    G (c + s + t₀) '' Metric.sphere 0 r =
      B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪ range (fun u => γ (t₀, u)) →
    ((G (c + s + t₀) '' Metric.closedBall 0 r) ×ˢ Icc (c + s + t₀) b) ∩
      range (T ∘ L ∘ e) =
        (G (c + s + t₀) '' Metric.sphere 0 r) ×ˢ Icc (c + s + t₀) b →
    heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∩ range (L ∘ e) =
      D '' {q | c + s + t₀ ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} →
    ∀ j ∈ Ioo (t₀ / 2) t₀,
      ∀ (X : Set ((ℝ × ℝ) × ℝ)) (Z : Set (Plane × ℝ)),
      let C := G (c + s + t₀) '' sphere 0 r \ B ''
        (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))
      let S := ((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' X) ∪ C ×ˢ Icc (-ε / 2) j
      let Ucap := ((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
        ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})
      let K := ((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪ Ucap
      IsCompact S → ((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S ⊆ range (T ∘ L ∘ e)) →
      (∃ O : Set Plane, IsOpen O ∧ ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∃ W : Set (Plane × ℝ), IsOpen W ∧
          Q '' ((fun q : (ℝ × ℝ) × ℝ => (B q.1, c + s + q.2)) '' X) ⊆ W ∧
          W ⊆ Q '' Z ∧ W ⊆ {q | q.1 ∈ O} ∧
          W ∩ Q '' range (T ∘ L ∘ e) = W ∩ {q | q.2 = g q.1}) →
      ((G (c + s + t₀) '' sphere 0 r \ B ''
        (saddleBandLevelCurve s t₀ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ
        Icc (c + s - ε) (c + s + d) ⊆ range (T ∘ L ∘ e)) →
      InjOn (fun q : Plane × ℝ => (Q q).1) K →
      IsCompact K ∧ ∃ O : Set Plane, IsOpen O ∧ ∃ g : Plane → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∃ W : Set (Plane × ℝ), IsOpen W ∧
          Q '' K ⊆ W ∩ Q '' range (T ∘ L ∘ e) ∧ W ⊆ {q | q.1 ∈ O} ∧
          W ∩ Q '' range (T ∘ L ∘ e) = W ∩ {q | q.2 = g q.1} := by
  intro L γ hTarc hcircleRef hwhole hinter j hj X Z C S Ucap K hcompact hactual hsource hwall hproj
  have heT := (he.continuousLinearEquiv_comp L).diffeomorph_comp T
  have hjb : c + s + j ≤ b := by linarith only [hj.2, ht₀b]
  have hcap : Q '' Ucap = {q : Plane × ℝ | ψ (c + s + j) ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} :=
    Diffeomorph.image_reference_cylinder_union_cap Q (G (c + s + t₀)).toEquiv ψ.toEquiv
      hbm hr hrsq hjb hψ hψb hQfull hQcap
  apply exists_isOpen_graph_of_source_neck_and_cap B Q hcompact hactual hcap hproj hsource
    (exists_isOpen_graph_reference_neck heT B (G (c + s + t₀)) Q ψ.toEquiv
      hs.le hh hh1 hε ht₀ ht₀d.le hj.2 ht₀b hbm hr hrsq hψ hψb hQfull hwall)
  simpa only [range_comp] using
    exists_isOpen_graph_upper_saddle_cap he B D T A Q ψ G
      hs hh1 ht₀ ht₀d hdδ hε hσ ht₀b hbm hr hrsq hψ hψb hQfull hQcap
      Φ η hslices hgraph hθ1 hKV hTmodel hrawU hTarc hcircleRef hwhole hinter j hj

private theorem saddle_cutoff_wedge_mem_and_not_mem
    {F : Type*} (B : (ℝ × ℝ) ≃ F) {s h τ ε d ℓ : ℝ} {θ : ℝ × ℝ → ℝ}
    (hs : 0 < s) (hh : h < 1) (hτ : 0 < τ) (hτd : τ ≤ d)
    (hε : ε < s * h ^ 2 / 16) (hθ01 : ∀ q, θ q ∈ Icc (0 : ℝ) 1)
    (hθ0 : ∀ t u, t ≤ τ / 4 → |u| ≤ h / 4 → θ (t, u) = 0)
    {Z S : Set (F × ℝ)}
    (hfilled : (fun q : ℝ × (ℝ × ℝ) =>
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (τ - q.1))), ℓ + q.1)) ''
      {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
        s + q.1 ≤ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ∧
          (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤
            s + q.1 + (1 - θ (q.1, q.2.1)) * (τ - q.1)} ⊆ Z)
    (hZeq : Z ∩ S = Z ∩ {q | (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
      s + (q.2 - ℓ) + θ (q.2 - ℓ, (B.symm q.1).1) * (τ - (q.2 - ℓ))}) :
    ∀ t ∈ Icc (-ε) τ, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      s + t + θ (t, z.1) * (τ - t) ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + τ →
      (B z, ℓ + t) ∈ Z ∧
        (s + t + θ (t, z.1) * (τ - t) < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
          (B z, ℓ + t) ∉ S) := by
  intro t ht z hz hlower hupper
  have hzin := (Set.ext_iff.mp
    (image_saddle_band_cutoff_region hs hh hτ hε hθ01 hθ0 ht) z).mpr
      ⟨hz, hlower, hupper⟩
  obtain ⟨w, hw, hforward⟩ := hzin
  have hmem : (B z, ℓ + t) ∈ Z := by
    apply hfilled
    exact ⟨(t, w), ⟨⟨ht.1, ht.2.trans hτd⟩, hw⟩, Prod.ext (congrArg B hforward) rfl⟩
  refine ⟨hmem, ?_⟩
  intro hstrict hS
  have heq := (hZeq.subset ⟨hmem, hS⟩).2
  change (1 - (B.symm (B z)).1 ^ 2) * ((B.symm (B z)).2 ^ 2 + 2 * s) / 2 =
    s + (ℓ + t - ℓ) + θ (ℓ + t - ℓ, (B.symm (B z)).1) * (τ - (ℓ + t - ℓ)) at heq
  simp only [B.symm_apply_apply, add_sub_cancel_left] at heq
  exact (ne_of_gt hstrict) heq

private theorem reference_cylinder_subset_range_of_cutoff_graph
    {M ι : Type*} (e : M → Plane × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    (T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ))
    (β : (ℝ × ℝ) → M) (γ : ℝ × ι → M) {U : Set (ℝ × ℝ)}
    {c s h τ ε d δ σ : ℝ} {θ : ℝ × ℝ → ℝ} {C : Set Plane}
    (hs : 0 ≤ s) (hh : 0 ≤ h) (hh1 : h < 1) (hτ : 0 ≤ τ)
    (hεh : ε < s * h ^ 2 / 16) (hεδ : ε ≤ δ) (hεd : ε ≤ d) (hdδ : d ≤ δ)
    (hσ : σ ^ 2 = 1)
    (hθ : ∀ t u, h / 2 ≤ |u| → θ (t, u) = 1)
    (hgraph : ∀ z ∈ U, e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hrawU : ∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U)
    {V : Set (ℝ × (ℝ × ℝ))}
    (hKV : {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
    (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) =
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (τ - q.1))), c + s + q.1))
    (hheight : ∀ t ∈ Icc (-δ) δ, ∀ u, (e (γ (t, u))).2 = c + s + t)
    (hTarc : ∀ t ∈ Icc (-d) d, ∀ u,
      T ((e (γ (t, u))).1, c + s + t) = ((e (γ (τ, u))).1, c + s + t))
    (hcircle : C = B '' (saddleBandLevelCurve s τ σ '' Icc (-h) h) ∪
      range (fun u => (e (γ (τ, u))).1)) :
    (C \ B '' (saddleBandLevelCurve s τ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ
      Icc (c + s - ε) (c + s + d) ⊆ range (T ∘ e) := by
  rw [range_comp]
  apply reference_cylinder_subset_image_of_saddle_cutoff B T hs hh hh1 hτ hεh hσ hθ
    (γ := fun q : ℝ × ι => (e (γ q)).1) _ _ _ _ hcircle
  · intro t ht z hzwidth hzlevel
    refine ⟨β z, ?_⟩
    rw [hgraph z (hrawU t ht z hzwidth hzlevel), hzlevel]
    congr 1
    ring
  · intro t ht z hzwidth hzlevel
    exact hTmodel (t, z) (hKV ⟨ht, hzwidth, hzlevel⟩)
  · intro t ht u
    exact ⟨γ (t, u), Prod.ext rfl (hheight t ⟨(neg_le_neg hεδ).trans ht.1, ht.2.trans hdδ⟩ u)⟩
  · intro t ht u
    exact hTarc t ⟨(neg_le_neg hεd).trans ht.1, ht.2⟩ u

private theorem exists_isOpen_inter_range_eq_reference_outer_strip
    {e : SphereTwo → Plane × ℝ} (he : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (G : Plane ≃ₘ[ℝ] Plane)
    {s h τ σ r a b : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h < 1) (hτ : 0 < τ)
    (hr : 0 < r)
    (hwall : (G '' sphere 0 r \ B ''
      (saddleBandLevelCurve s τ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ Icc a b ⊆ range e) :
    ∃ W : Set (Plane × ℝ), IsOpen W ∧
      W ∩ range e = (G '' sphere 0 r \ B ''
        (saddleBandLevelCurve s τ σ '' Icc (-(3 * h / 4)) (3 * h / 4))) ×ˢ Ioo a b := by
  have houterWall :
      (G '' sphere 0 r \ B ''
        (saddleBandLevelCurve s τ σ '' Icc (-(3 * h / 4)) (3 * h / 4))) ×ˢ Ioo a b ⊆ range e := by
    rintro ⟨y, t⟩ ⟨⟨hy, hyA⟩, ht⟩
    apply hwall
    refine ⟨⟨hy, ?_⟩, ⟨ht.1.le, ht.2.le⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact hyA ⟨_, ⟨u, ⟨by linarith only [hu.1, hh], by linarith only [hu.2, hh]⟩, rfl⟩, rfl⟩
  have hinner : IsClosed
      (B '' (saddleBandLevelCurve s τ σ '' Icc (-(3 * h / 4)) (3 * h / 4))) := by
    apply IsCompact.isClosed
    apply IsCompact.image _ B.continuous
    apply isCompact_Icc.image_of_continuousOn
    apply (contDiffOn_saddleBandLevelCurve hs hτ σ).continuousOn.mono
    intro u hu
    exact ⟨by linarith only [hu.1, hh, hh1], by linarith only [hu.2, hh, hh1]⟩
  obtain ⟨W, hW, hWeq⟩ := exists_isOpen_inter_range_eq_circle_strip he G hr hinner isOpen_Ioo houterWall
  exact ⟨W, hW, hWeq⟩

private theorem disjoint_cap_interior_below_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    {p : SphereTwo} (hpmax : IsLocalMax (fun x => e x 2) p)
    (hpnotmax : ¬ IsMaxOn (fun x => e x 2) univ p)
    (T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (G : Plane ≃ₘ[ℝ] Plane)
    {r a b d : ℝ} (hbd : b ≤ d) (hbp : b < e p 2)
    (hTheight : ∀ q, (T q).2 = q.2)
    (hwhole : ((G '' closedBall 0 r) ×ˢ Icc b d) ∩
      range (T ∘ (EuclideanSpace.equivProdLast 2) ∘ e) =
        (G '' sphere 0 r) ×ˢ Icc b d)
    {N : Set (Plane × ℝ)} (hN : IsOpen N)
    (hboundary : frontier (G '' closedBall 0 r) ×ˢ Icc a b ⊆ N)
    (hcollar : N ∩ range (T ∘ (EuclideanSpace.equivProdLast 2) ∘ e) ⊆
      (interior (G '' closedBall 0 r))ᶜ ×ˢ univ) :
    Disjoint (range (T ∘ (EuclideanSpace.equivProdLast 2) ∘ e))
      (interior (G '' closedBall 0 r) ×ˢ Icc a b) := by
  let L : EuclideanThree ≃L[ℝ] (Plane × ℝ) := EuclideanSpace.equivProdLast 2
  have heT : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞ (T ∘ L ∘ e) :=
    (he.continuousLinearEquiv_comp L).diffeomorph_comp T
  have htop : Disjoint (range (T ∘ L ∘ e)) (interior (G '' closedBall 0 r) ×ˢ {b}) := by
    apply disjoint_left.mpr
    rintro q hq ⟨hqint, hqt⟩
    have hc := hwhole.subset ⟨⟨interior_subset hqint,
      by rw [mem_singleton_iff.mp hqt]; exact ⟨le_rfl, hbd⟩⟩, hq⟩
    have hfront : q.1 ∈ frontier (G '' closedBall 0 r) := by
      change q.1 ∈ frontier (G.toHomeomorph '' closedBall 0 r)
      rw [← G.toHomeomorph.image_frontier, frontier_closedBall']
      exact hc.1
    exact disjoint_left.mp disjoint_interior_frontier hqint hfront
  have hheight : (fun x => ((T ∘ L ∘ e) x).2) = (fun x => e x 2) := by
    funext x
    exact hTheight (L (e x))
  apply heT.contMDiff.continuous.disjoint_range_interior_prod_Icc_of_boundary_collar
    (isCompact_range heT.contMDiff.continuous).isClosed
    ((isCompact_closedBall 0 r).image G.continuous) htop
    (fun x _ hx => ?_) hN hboundary hcollar
  have hxheight : e x 2 ∈ Ico a b := by rwa [congrFun hheight x] at hx
  have hsmooth : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  rw [hheight]
  exact not_isLocalMax_of_lt_of_one_saddle hsmooth hnd hinj hone hpmax hpnotmax
    (hxheight.2.trans hbp)

private theorem closing_arc_inter_saddle_rectangle_subset_endpoints
    {ι : Type*} (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (γ : ι → Plane)
    {s t σ h ρ : ℝ}
    (hcontact : ∀ u, B.symm (γ u) ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ →
      B.symm (γ u) = saddleBandLevelCurve s t σ (-h) ∨
        B.symm (γ u) = saddleBandLevelCurve s t σ h) :
    range γ ∩ B '' (Icc (-h) h ×ˢ Icc (-ρ) ρ) ⊆
      {B (saddleBandLevelCurve s t σ (-h)), B (saddleBandLevelCurve s t σ h)} := by
  rintro y ⟨⟨u, rfl⟩, z, hz, heq⟩
  have hmem : B.symm (γ u) ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ := by
    rw [← heq, B.symm_apply_apply]
    exact hz
  rcases hcontact u hmem with hleft | hright
  · exact Or.inl (by simpa only [B.apply_symm_apply] using congrArg B hleft)
  · exact Or.inr (mem_singleton_iff.mpr
      (by simpa only [B.apply_symm_apply] using congrArg B hright))

private theorem saddleBandLevelCurve_subset_height_projection_of_graph
    {M : Type*} (e : M → Plane × ℝ) (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    {β : (ℝ × ℝ) → M} {U : Set (ℝ × ℝ)} {c s t σ h : ℝ}
    (hs : 0 ≤ s) (ht : 0 < t) (hh : h < 1) (hσ : σ ^ 2 = 1)
    (hgraph : ∀ z ∈ U, e (β z) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hU : ∀ u ∈ Icc (-h) h, saddleBandLevelCurve s t σ u ∈ U) :
    B '' (saddleBandLevelCurve s t σ '' Icc (-h) h) ⊆
      (fun x => (e x).1) '' {x | (e x).2 = c + s + t} := by
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  have huone : u ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith only [hu.1, hh], by linarith only [hu.2, hh]⟩
  have hpoint := hgraph _ (hU u hu)
  rw [saddleBandLevelCurve_height hs ht hσ huone c] at hpoint
  exact ⟨β (saddleBandLevelCurve s t σ u), congrArg Prod.snd hpoint,
    congrArg Prod.fst hpoint⟩

private abbrev saddleCutoffHalfBand (s h v₀ σ εcut j : ℝ) : Set (ℝ × ℝ) :=
  ({z : ℝ × ℝ | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
  -εcut / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
  (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j})

private noncomputable abbrev saddleCutoffModelMap (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    (T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (c s : ℝ) : (ℝ × ℝ) → (ℝ × ℝ) × ℝ :=
  (fun z : ℝ × ℝ =>
  (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))

private noncomputable abbrev saddleCutoffSource (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    (T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (G : ℝ → Plane ≃ₘ[ℝ] Plane)
    (c s t₀ r h v₀ σ εcut j : ℝ) : Set (Plane × ℝ) :=
  (((fun q : (ℝ × ℝ) × ℝ => (B q.1, q.2)) '' ((saddleCutoffModelMap B T c s) '' (saddleCutoffHalfBand s h v₀ σ εcut j))) ∪
  (G (c + s + t₀) '' sphere 0 r \ B ''
    (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc (-εcut / 2) j)

private noncomputable abbrev saddleCutoffUpperCap (D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ))
    (T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (G : ℝ → Plane ≃ₘ[ℝ] Plane)
    (c s t₀ r j b m : ℝ) : Set (Plane × ℝ) :=
  ((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b ∪
  (D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})

private noncomputable abbrev saddleCutoffSurfacePatch (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane)
    (D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ))
    (G : ℝ → Plane ≃ₘ[ℝ] Plane) (c s t₀ r h v₀ σ εcut j b m : ℝ) : Set (Plane × ℝ) :=
  ((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' (saddleCutoffSource B T G c s t₀ r h v₀ σ εcut j) ∪ (saddleCutoffUpperCap D T G c s t₀ r j b m))

private theorem lt_graph_on_interior_saddle_cutoff_region
    (B : (ℝ × ℝ) ≃ₘ[ℝ] Plane) (D T Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ))
    (G : ℝ → Plane ≃ₘ[ℝ] Plane) (ψ : ℝ ≃ ℝ)
    {c s t₀ r h v₀ σ εcut j b m : ℝ}
    (haj : -εcut / 2 < j) (hab : c + s + (-εcut / 2) < b)
    (hD : ∀ q, (D q).2 = q.2) (hT : ∀ q, (T q).2 = q.2)
    (hQ : ∀ q, (Q q).2 = ψ q.2) (hψ : StrictMono ψ)
    (g : Plane → ℝ)
    (hgraph : ∀ q ∈ saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j b m,
      g (Q q).1 = (Q q).2)
    (hlower : ∀ q ∈ saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j b m,
      c + s + (-εcut / 2) ≤ q.2)
    (hfrontier : frontier ((fun q : Plane × ℝ => (Q q).1) ''
        saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j b m) =
      (fun z : ℝ × ℝ => (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1) ''
        {z ∈ saddleCutoffHalfBand s h v₀ σ εcut j | σ * z.2 = -v₀ ∨
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
      (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
        (G (c + s + t₀) '' sphere 0 r \ B ''
          (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))) :
    ∀ x ∈ interior ((fun q : Plane × ℝ => (Q q).1) ''
      saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j b m),
      ψ (c + s + (-εcut / 2)) < g x := by
  let K := saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j b m
  let Y := (fun q : Plane × ℝ => (Q q).1) '' K
  have hbottom : ∀ q ∈ K, q.2 = c + s + (-εcut / 2) → (Q q).1 ∈ frontier Y := by
    intro q hq htime
    rw [hfrontier]
    rcases hq with ⟨w, hw, rfl⟩ | hq | ⟨w, hw, rfl⟩
    · rcases hw with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | hw
      · have ht : (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2 := by
          change c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) = _ at htime
          linarith only [htime]
        refine Or.inl ⟨z, ⟨hz, Or.inr ht⟩, ?_⟩
        apply congrArg (fun q : Plane × ℝ => (Q q).1)
        apply Prod.ext
        · exact (B.apply_symm_apply _).symm
        · rw [hT]
          change c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 =
            c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
          ring
      · have ht : w.2 = -εcut / 2 := by
          change c + s + w.2 = _ at htime
          linarith only [htime]
        exact Or.inr ⟨w.1, hw.1, by simp only [ht]⟩
    · have ht := hq.2.1
      linarith only [ht, htime, haj]
    · change (T (D w)).2 = c + s + (-εcut / 2) at htime
      rw [hT, hD] at htime
      linarith only [hw.1, htime, hab]
  intro x hx
  obtain ⟨q, hq, rfl⟩ := interior_subset hx
  rw [hgraph q hq, hQ]
  apply hψ
  apply lt_of_le_of_ne (hlower q hq)
  intro he
  exact disjoint_left.mp disjoint_interior_frontier hx (hbottom q hq he.symm)


section CutoffGraphBoundary

variable {e : ↑SphereTwo → EuclideanThree}
  (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2)) {β : ℝ × ℝ → ↑SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {c s : ℝ}
  (hs : 0 < s)
  (hgraph : ∀ z ∈ U, (EuclideanSpace.equivProdLast 2) (e (β z)) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
  (pmax : ↑SphereTwo) (σ h : ℝ) (hh : 0 < h) (hh1 : h < 1) (δ : ℝ) (hδ : 0 < δ) (r : ℝ) (hr : 0 < r)
  (G : ℝ → Plane ≃ₘ[ℝ] Plane) (t₀ : ℝ) (ht₀δ : t₀ < δ) (d : ℝ) (ht₀d : t₀ < d) (εcut : ℝ) (hεcut : εcut > 0)
  (hεcuth : εcut < s * h ^ 2 / 16) (θ : ℝ × ℝ → ℝ) (hθ01 : ∀ (q : ℝ × ℝ), θ q ∈ Icc 0 1)
  (hθ1 : ∀ (t u : ℝ), t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1) (κ : ContDiffBump (0 : ℝ)) (hκout : κ.rOut = h / 2)
  (D : (Plane × ℝ) ≃ₘ[ℝ] Plane × ℝ) (hD : ∀ (z : Plane × ℝ), (D z).2 = z.2) (T : (Plane × ℝ) ≃ₘ[ℝ] Plane × ℝ)
  (hTheight : ∀ (z : Plane × ℝ), (T z).2 = z.2) (V : Set (ℝ × ℝ × ℝ))
  (hKV : {q | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
  (hVreg :
    ∀ q ∈ V,
      θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
        1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧ 0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) / q.2.2 ^ 2)
  (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) = (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1))
  (ρ : ℝ)
  (hmodelRect :
    ∀ t ∈ Icc (-δ) δ,
      ∀ (σ' : ℝ), σ' ^ 2 = 1 → ∀ u ∈ Icc (-h) h, saddleBandLevelCurve s t σ' u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
  (hclear :
    ∀ a < t₀,
      ∃ ρ_1 > 0,
        cthickening ρ_1 (⇑B '' {z | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (⇑(G (c + s + t₀)) '' closedBall 0 r)ᶜ)
  (ht₀pos : 0 < t₀) (hσsq : σ ^ 2 = 1)
  (hreferenceWall :
    (⇑(G (c + s + t₀)) '' sphere 0 r \ ⇑B '' saddleBandLevelCurve s t₀ σ '' Ioo (-(h / 2)) (h / 2)) ×ˢ
        Icc (c + s - εcut) (c + s + d) ⊆
      range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast 2) ∘ e))
  (Vside : Set (ℝ × ℝ)) (hVside : IsOpen Vside) (hcurveVside : saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ Vside)
  (hside : ∀ z ∈ Vside, B z ∈ ⇑(G (c + s + t₀)) '' closedBall 0 r ↔ s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
  (hcurveRef : ∀ u ∈ Ioo (-h) h, B (saddleBandLevelCurve s t₀ σ u) ∈ ⇑(G (c + s + t₀)) '' sphere 0 r)
  (v₀ : ℝ) (hv₀ : v₀ > 0) (hv₀t : v₀ ^ 2 / 2 < t₀ / 4)

variable (j : ℝ) (hj : j ∈ Ioo (t₀ / 2) t₀)

variable (hzeroR : (0, 0) ∈ interior (saddleCutoffHalfBand s h v₀ σ εcut j)) (hRU : (saddleCutoffHalfBand s h v₀ σ εcut j) ⊆ U)
      (hpoints : ∀ p ∈ (saddleCutoffModelMap B T c s) '' (saddleCutoffHalfBand s h v₀ σ εcut j), p.1.1 ∈ Ioo (-h) h ∧ -v₀ ≤ σ * p.1.2 ∧
        p.2 ∈ Icc (-εcut / 2) j ∧
        (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
          κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) * (t₀ - p.2)) = 0)
      (hsidepos : ∀ z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j), |z.1| = 5 * h / 8 → 0 < σ * z.2)
      (hJenergy : ∀ z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j), (1 - ((saddleCutoffModelMap B T c s) z).1.1 ^ 2) * (((saddleCutoffModelMap B T c s) z).1.2 ^ 2 + 2 * s) / 2 ≤ s + t₀)
      (hbm : (e pmax 2 - r ^ 2 / 2) < (e pmax 2)) (hbaseb : c + s + t₀ < (e pmax 2 - r ^ 2 / 2)) (hrsq : r ^ 2 = 2 * ((e pmax 2) - (e pmax 2 - r ^ 2 / 2))) (Q : (Plane × ℝ) ≃ₘ[ℝ] Plane × ℝ)
      (ψ : ℝ ≃ₘ[ℝ] ℝ) (hψd : ∀ (t : ℝ), 0 < deriv (⇑ψ) t) (hQheight : ∀ (p : Plane × ℝ), (Q p).2 = ψ p.2)
      (hQcap : ⇑Q '' ⇑(D.trans T) '' {p | (e pmax 2 - r ^ 2 / 2) ≤ p.2 ∧ p.2 = (e pmax 2) - ‖p.1‖ ^ 2 / 2} = {p | (e pmax 2 - r ^ 2 / 2) ≤ p.2 ∧ p.2 = (e pmax 2) - ‖p.1‖ ^ 2 / 2})
      (hQwhole : ∀ t ≤ (e pmax 2 - r ^ 2 / 2), ∀ (y : Plane), Q (y, t) = (quadraticLevelScaling (e pmax 2 - r ^ 2 / 2) (e pmax 2) ((G (c + s + t₀)).symm y) (ψ t), ψ t))
      (hψmono : StrictMono ⇑ψ) (hψb : ψ (e pmax 2 - r ^ 2 / 2) = (e pmax 2 - r ^ 2 / 2)) (hStime : ∀ q ∈ (saddleCutoffSource B T G c s t₀ r h v₀ σ εcut j), q.2 ∈ Icc (-εcut / 2) j)
      (hQprojS : InjOn (fun q => (Q (q.1, c + s + q.2)).1) (saddleCutoffSource B T G c s t₀ r h v₀ σ εcut j))

variable (hQprojWhole : InjOn (fun q => (Q q).1) (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2))) (hKcompact : IsCompact (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2))) (OQ : Set Plane) (hOQ : IsOpen OQ)
        (gQ : Plane → ℝ) (hgQ : ContDiffOn ℝ ∞ gQ OQ) (WQ : Set (Plane × ℝ)) (hWQ : IsOpen WQ)
        (hKWQ : ⇑Q '' (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)) ⊆ WQ ∩ ⇑Q '' range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e)) (hWQO : WQ ⊆ {q | q.1 ∈ OQ})
        (hWQeq : WQ ∩ ⇑Q '' range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) = WQ ∩ {q | q.2 = gQ q.1})

variable (hclosed : IsClosed (Q '' range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e)))
  (hwholeTrace : ∀ q ∈ (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)),
    ∀ t ∈ Ico (c + s - εcut / 2) q.2,
      Q.symm ((Q q).1, ψ t) ∉ range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e))

include e B β U hU c s hs hgraph pmax σ h
  hh hh1 δ hδ r hr G t₀ ht₀δ d ht₀d εcut
  hεcut hεcuth θ hθ01 hθ1 κ hκout D hD T hTheight V
  hKV hVreg hTmodel ρ hmodelRect hclear ht₀pos hσsq hreferenceWall Vside hVside hcurveVside
  hside hcurveRef v₀ hv₀ hv₀t j hj hzeroR hRU hpoints hsidepos
  hJenergy hbm hbaseb hrsq Q ψ hψd hQheight hQcap hQwhole hψmono hψb
  hStime hQprojS hQprojWhole hKcompact OQ hOQ gQ hgQ WQ hWQ hKWQ hWQO
  hWQeq hclosed hwholeTrace in
private theorem exists_saddle_cutoff_graph_boundary_collars
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
            (∃ OQ : Set Plane, IsOpen OQ ∧ ∃ gQ : Plane → ℝ, ContDiffOn ℝ ∞ gQ OQ ∧
              ∃ WQ : Set (Plane × ℝ), IsOpen WQ ∧
                Q '' (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' (saddleCutoffSource B T G c s t₀ r h v₀ σ εcut j)) ∪
                  (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) (e pmax 2 - r ^ 2 / 2)) ∪
                    ((D.trans T) '' {q : Plane × ℝ | (e pmax 2 - r ^ 2 / 2) ≤ q.2 ∧ q.2 = (e pmax 2) - ‖q.1‖ ^ 2 / 2}))) ⊆
                      WQ ∩ Q '' range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) ∧
                WQ ⊆ {q | q.1 ∈ OQ} ∧
                WQ ∩ Q '' range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) = WQ ∩ {q | q.2 = gQ q.1} ∧
                let P := fun z : ℝ × ℝ =>
                  (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
                (∀ x ∈ P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
                    (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
                      (G (c + s + t₀) '' sphere 0 r \ B ''
                        (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))),
                    gQ x = ψ (c + s + (-εcut / 2)) ∧ fderiv ℝ gQ x ≠ 0) ∧
                let Y := (fun q : Plane × ℝ => (Q q).1) '' (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2))
                ∃ k : Plane → ℝ, ContDiff ℝ ∞ k ∧ (∀ y, fderiv ℝ k y ≠ 0) ∧
                  (∀ y ∈ Y, ψ (c + s + (-εcut / 2)) ≤ k y ∧ k y ≤ gQ y) ∧
                  ∃ Acut : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
                    (∀ q, (Acut q).1 = q.1) ∧ (∀ y ∈ Y, Acut (y, gQ y) = (y, k y)) ∧
                    (∀ q ∈ Q '' range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e),
                      q ∉ WQ ∩ {q | q.1 ∈ interior Y} →
                      (Acut : (Plane × ℝ) → Plane × ℝ) =ᶠ[𝓝 q] id) ∧
                    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => (Acut (Q (T ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) (e y))))).2) x →
                      x ≠ β (0, 0) ∧
                        (fun y => (Acut (Q (T ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) (e y))))).2) =ᶠ[𝓝 x] (fun y => ψ (e y 2)))) ∧
                let P := fun z : ℝ × ℝ =>
                  (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
                let Cboundary := P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | σ * z.2 = -v₀ ∨
                    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
                  (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
                    (G (c + s + t₀) '' sphere 0 r \ B ''
                      (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))
                IsCompact (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)) ∧ Schoenflies.IsJordanCurve Cboundary ∧
                  (fun q : Plane × ℝ => (Q q).1) '' (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)) = closure (Schoenflies.inside Cboundary) ∧
                  frontier ((fun q : Plane × ℝ => (Q q).1) '' (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2))) = Cboundary ∧
                  let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * (-εcut / 2)) / (v₀ ^ 2 + 2 * s))
                  Schoenflies.IsCutPair Cboundary (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀)))
                    (P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | σ * z.2 = -v₀})
                    (P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
                      (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
                        (G (c + s + t₀) '' sphere 0 r \ B ''
                          (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))) := by
  have hregionFacts := projection_saddle_cutoff_region_eq_closure_inside ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) B (G (c + s + t₀)) T Q
      ψ.toEquiv θ κ hU hs hh hh1 hεcut hεcuth ht₀pos ht₀δ ht₀d hj hσsq hr hv₀ hv₀t hκout
      hgraph hTheight hθ01 hθ1 hcurveRef
      (fun u hu => hmodelRect δ ⟨neg_le_self hδ.le, le_rfl⟩ σ hσsq u hu) hclear hKV hVreg hTmodel
      hbaseb hbm hrsq hψmono hψb
      hQwhole hQcap hOQ hgQ hWQ hWQO hWQeq hKcompact hRU hsidepos
      (fun p hp => ⟨(hpoints p hp).2.1, (hpoints p hp).2.2.2⟩) hQprojS
      (fun q hq => (hKWQ hq).1)
  have hbottomReg := fderiv_ne_zero_on_saddle_cutoff_bottom_boundary ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) B T Q ψ hU hs hh.le hεcut
        (ht₀pos.le.trans ht₀d.le) (by linarith only [hεcut, hj.1, ht₀pos])
        hgraph hTheight hQheight hψd hreferenceWall hOQ hgQ hWQ hWQO hWQeq
        (saddleCutoffUpperCap D T G c s t₀ r j (e pmax 2 - r ^ 2 / 2) (e pmax 2)) hRU (fun q hq => (hKWQ hq).1)
  obtain ⟨χ, hχsource, hχtarget, hχformula, hχheight, hχimage⟩ :=
    exists_partialDiffeomorph_saddle_cutoff_negative_edge ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) B (G (c + s + t₀)) T Q
        hψmono hU hs.le hh hh1 hεcut.le ht₀pos ht₀δ ht₀d hj hσsq hv₀ hv₀t
        hgraph hTheight (fun q => (hθ01 q).2)
        (fun u hu => hmodelRect δ ⟨neg_le_self hδ.le, le_rfl⟩ σ hσsq u hu)
        hclear hKV hVreg hTmodel hbaseb hψb
        hQheight hQcap hOQ hgQ hWQ hWQO hWQeq hKcompact hRU (fun q hq => (hKWQ hq).1)
        hQprojWhole hsidepos (fun p hp => (hpoints p hp).2.1)
  have hsplit : {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | σ * z.2 = -v₀ ∨
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} =
      {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | σ * z.2 = -v₀} ∪
        {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} := by
    ext z
    simp only [mem_ofPred_eq, mem_union]
    exact and_or_left
  have hboundarySplit (P : (ℝ × ℝ) → Plane) :
      P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | σ * z.2 = -v₀ ∨
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
        (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
          (G (c + s + t₀) '' sphere 0 r \ B ''
            (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) =
      P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | σ * z.2 = -v₀} ∪
        (P '' {z ∈ (saddleCutoffHalfBand s h v₀ σ εcut j) | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
          (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
            (G (c + s + t₀) '' sphere 0 r \ B ''
              (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))) := by
    rw [hsplit, image_union, union_assoc]
  have hregionBottom := hregionFacts
  simp only [hboundarySplit] at hregionBottom
  have hc (z : ℝ × ℝ) :
      c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s) =
        c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 := by ring
  have hcs (x : ℝ) : c + s + (x - s) = c + x := by ring
  have hSmodel :
      ((fun z : ℝ × ℝ =>
        ((T (B z, c + s + ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s))).1,
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)) '' (saddleCutoffHalfBand s h v₀ σ εcut j)) ∪
        (G (c + s + t₀) '' sphere 0 r \ B ''
          (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc (-εcut / 2) j =
        (saddleCutoffSource B T G c s t₀ r h v₀ σ εcut j) := by
    simp only [saddleCutoffSource, image_image, saddleCutoffModelMap,
      B.apply_symm_apply, hc]
  have hKheight : ∀ p ∈ (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)), c + s + (-εcut / 2) ≤ p.2 := by
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩ | hp | ⟨q, hq, rfl⟩
    · dsimp only
      linarith only [(hStime q hq).1]
    · have ht : c + s + j ≤ p.2 := hp.2.1
      linarith only [ht, hεcut, hj.1, ht₀pos]
    · change c + s + (-εcut / 2) ≤ (T (D q)).2
      rw [hTheight, hD]
      linarith only [hq.1, hbaseb, ht₀pos, hεcut]
  have hbottomCollar := exists_partialDiffeomorph_saddle_cutoff_boundary
    B (G (c + s + t₀)) T Q θ ψ hTheight hQheight
    (s := s) (a := -εcut / 2) (j := j) (ℓ := c + s) (k := 5 * h / 8)
    hs (by linarith only [hεcut]) ht₀pos ht₀δ hσsq
    (by positivity) (by linarith only [hh]) (by linarith only [hh]) hh1
    (by linarith only [hεcut]) (by linarith only [hεcut, ht₀pos, ht₀d])
    (by nlinarith only [hεcuth, mul_pos hs (sq_pos_of_pos hh)]) hr hv₀
    (by linarith only [hv₀t, hj.1, ht₀pos]) (by nlinarith only [hv₀t, ht₀pos])
    (fun t u hu => hθ1 t u (Or.inr hu))
    (by rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact hcurveRef u ⟨by linarith only [hu.1, hh], by linarith only [hu.2, hh]⟩)
    (fun u hu => hmodelRect δ ⟨neg_le_self hδ.le, le_rfl⟩ σ hσsq u hu)
    hclear hVside (fun ξ hξ => hcurveVside ⟨ξ * (5 * h / 8), by
      rcases hξ with rfl | hξ
      · constructor <;> simp only [neg_one_mul] <;> linarith only [hh]
      · have he : ξ = 1 := hξ; subst ξ
        constructor <;> simp only [one_mul] <;> linarith only [hh], rfl⟩)
    hside hKV hTmodel hKcompact hOQ hgQ (fun p hp => (hKWQ hp).1) hWQO
    (fun p hp => (hWQeq.subset (hKWQ (mem_image_of_mem Q hp))).2) hKheight
    hsidepos
    (fun z hz => hTmodel ((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s, z) (hKV ⟨⟨by linarith only [hz.2.2.1, hεcut],
      hz.2.2.2.trans (hj.2.trans ht₀d).le⟩, hz.1.trans (by linarith only [hh]), by ring⟩))
    (fun z hz => by simpa only [hc, hcs] using (hpoints ((saddleCutoffModelMap B T c s) z) ⟨z, hz, rfl⟩).2.1)
    (fun z hz => by simpa only [hc, hcs] using hJenergy z hz)
    (hSmodel ▸ hQprojS)
    (by simpa only [hc, hcs] using hregionBottom.2.1)
    (by simpa only [hc, hcs] using hregionBottom.2.2.2)
    (by simpa only [hc, hcs] using hbottomReg) χ hχsource
    (by simpa only [hc, hcs] using hχformula) hχheight hχimage
  rcases hbottomCollar with ⟨γ, hγ, hγd, hγinj, hγimage, hγleft, hγright,
    E, hEsource, hEtarget, hEbase, hEheight, hEimage, hEχ,
    η, hηsource, hηboundary, hηimage, hηheight, hηχ, hηE⟩
  have ha : -εcut / 2 < v₀ ^ 2 / 2 := by nlinarith only [hεcut, sq_nonneg v₀]
  have hB : 0 < s + v₀ ^ 2 / 2 := by nlinarith only [hs, sq_nonneg v₀]
  have hu : Real.sqrt ((v₀ ^ 2 / 2 - (-εcut / 2)) / (s + v₀ ^ 2 / 2)) =
      Real.sqrt ((v₀ ^ 2 - 2 * (-εcut / 2)) / (v₀ ^ 2 + 2 * s)) := by
    congr 1
    apply (div_eq_div_iff hB.ne' (by nlinarith only [hB] : v₀ ^ 2 + 2 * s ≠ 0)).mpr
    ring
  have hfr := PlanarJordan.frontier_parabolic_lens ha hB
  rw [hu] at hfr
  obtain ⟨F, _, hFregion, V, hV, hFV, hVs, hFη⟩ :=
    PlanarJordan.exists_diffeomorph_eqOn_neighborhood_of_parabolic_lens ha hB η
      hregionFacts.1 (by rw [hfr]; exact hηsource)
      (by rw [← hregionFacts.2.1]; exact hηimage)
  have hstrict : ∀ p ∈ interior {p : ℝ × ℝ | -εcut / 2 ≤ p.1 ∧
      p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2},
      ψ (c + s + (-εcut / 2)) < gQ (F p) := by
    have hstrict := lt_graph_on_interior_saddle_cutoff_region B D T Q G ψ.toEquiv
      (by linarith only [hεcut, hj.1, ht₀pos]) (by linarith only [hbaseb, hεcut, ht₀pos])
      hD hTheight hQheight hψmono gQ
      (fun q hq => (hWQeq.subset (hKWQ (mem_image_of_mem Q hq))).2.symm)
      hKheight hregionFacts.2.2.1
    intro p hp
    apply hstrict
    have hh := F.toHomeomorph.image_interior
      {p : ℝ × ℝ | -εcut / 2 ≤ p.1 ∧ p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2}
    change F '' interior _ = interior (F '' _) at hh
    rw [hFregion, ← hregionFacts.2.1] at hh
    exact hh.subset (mem_image_of_mem F hp)
  have hheight : ∀ p ∈ V, gQ (F p) = ψ (c + s + p.1) := by
    intro p hp
    rw [hFη hp]
    exact hηheight p (hVs hp)
  have hFY : F '' {p : ℝ × ℝ | -εcut / 2 ≤ p.1 ∧
      p.1 ≤ v₀ ^ 2 / 2 - (s + v₀ ^ 2 / 2) * p.2 ^ 2} =
      (fun q : Plane × ℝ => (Q q).1) '' (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)) :=
    hFregion.trans hregionFacts.2.1.symm
  have hminorant := exists_regular_lower_graph_of_parabolic_lens F ψ hψmono ha hB hgQ
    (by rw [hFY]; rintro _ ⟨q, hq, rfl⟩; exact hWQO (hKWQ (mem_image_of_mem Q hq)).1)
    (by rw [hFY]; exact hKcompact.image (continuous_fst.comp Q.continuous))
    hstrict hV hFV hheight
  rw [hFY] at hminorant
  rcases hminorant with ⟨k, hk, hkd, hbound, C, hC, hCY, hmatch, _, _, _, _⟩
  have hgraphQ : ∀ q ∈ (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)), (Q q).2 = gQ (Q q).1 := by
    intro q hq
    exact (hWQeq.subset (hKWQ (mem_image_of_mem Q hq))).2
  let R := saddleCutoffHalfBand s h v₀ σ εcut j
  let f : (ℝ × ℝ) → ℝ := fun z => c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hqK (z : ℝ × ℝ) (hz : z ∈ R) :
      T (B z, f z) ∈ saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j
        (e pmax 2 - r ^ 2 / 2) (e pmax 2) := by
    apply Or.inl
    refine ⟨(B (saddleCutoffModelMap B T c s z).1, (saddleCutoffModelMap B T c s z).2),
      Or.inl ⟨saddleCutoffModelMap B T c s z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
    dsimp only [saddleCutoffModelMap]
    rw [B.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · rfl
    · rw [hTheight]
      dsimp [f]
      ring
  obtain ⟨χ₀, hχ₀source, hχ₀, _⟩ :=
    exists_partialDiffeomorph_projection_of_graph_neighborhood B (T.trans Q) hf hU hOQ hgQ
      hWQ hWQO (by
        intro z hz hw
        have heq : (T.trans Q) (B z, f z) = Q (T ((EuclideanSpace.equivProdLast 2) (e (β z)))) := by
          rw [hgraph z hz]; rfl
        apply (hWQeq.subset ⟨hw, ?_⟩).2
        exact ⟨T ((EuclideanSpace.equivProdLast 2) (e (β z))), ⟨β z, rfl⟩, heq.symm⟩)
  have hRχ₀ : R ⊆ χ₀.source := by
    intro z hz
    rw [hχ₀source]
    exact ⟨hRU hz, (hKWQ (mem_image_of_mem Q (hqK z hz))).1⟩
  have hPint : (χ₀ (0, 0)) ∈ interior ((fun q : Plane × ℝ => (Q q).1) ''
      saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j
        (e pmax 2 - r ^ 2 / 2) (e pmax 2)) := by
    apply interior_mono (s := χ₀ '' interior R) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨T (B z, f z), hqK z (interior_subset hz), by rw [hχ₀]; rfl⟩
    · have ho : IsOpen (χ₀ '' interior R) :=
        χ₀.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hRχ₀)
      rw [ho.interior_eq]
      exact mem_image_of_mem χ₀ hzeroR
  have hcenter : Q (T ((EuclideanSpace.equivProdLast 2) (e (β (0, 0))))) ∈
      WQ ∩ {q | q.1 ∈ interior ((fun q : Plane × ℝ => (Q q).1) ''
        saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j
          (e pmax 2 - r ^ 2 / 2) (e pmax 2))} := by
    rw [hgraph (0, 0) (hRU (interior_subset hzeroR))]
    refine ⟨(hKWQ (mem_image_of_mem Q (hqK (0, 0) (interior_subset hzeroR)))).1, ?_⟩
    rw [hχ₀] at hPint
    exact hPint
  have hclearQ : ∀ y ∈ (fun q : Plane × ℝ => (Q q).1) '' (saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ εcut j (e pmax 2 - r ^ 2 / 2) (e pmax 2)),
      ∀ t ∈ Ico (ψ (c + s + (-εcut / 2))) (gQ y),
        (y, t) ∉ Q '' range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) := by
    rintro _ ⟨q, hq, rfl⟩ t ht ⟨w, hw, heq⟩
    have htlo : c + s - εcut / 2 ≤ ψ.symm t := hψmono.le_iff_le.mp (by
      rw [ψ.apply_symm_apply]
      simpa only [sub_eq_add_neg, neg_div] using ht.1)
    have htup : ψ.symm t < q.2 := hψmono.lt_iff_lt.mp (by
      rw [ψ.apply_symm_apply, ← hQheight q, hgraphQ q hq]
      exact ht.2)
    have hn := hwholeTrace q hq (ψ.symm t) ⟨htlo, htup⟩
    rw [ψ.apply_symm_apply, ← heq, Q.symm_apply_apply] at hn
    exact hn hw
  obtain ⟨Acut, hAcutfst, hAcutgraph, hAcutfixed⟩ :=
    Diffeomorph.exists_diffeomorph_graph_replacement_below hclosed hWQ
      (hKcompact.image (continuous_fst.comp Q.continuous)) hOQ
      (by rintro _ ⟨q, hq, rfl⟩; exact hWQO (hKWQ (mem_image_of_mem Q hq)).1)
      hgQ hk (by
        rintro _ ⟨q, hq, rfl⟩
        simpa only [Function.comp_def, ← hgraphQ q hq, Prod.eta] using hKWQ (mem_image_of_mem Q hq))
      hbound hclearQ hC hCY hmatch
  have heQT : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞
      (Q ∘ T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e) :=
    ((he.continuousLinearEquiv_comp (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2)).diffeomorph_comp T).diffeomorph_comp Q
  refine ⟨⟨OQ, hOQ, gQ, hgQ, WQ, hWQ, hKWQ, hWQO, hWQeq,
    hbottomReg, k, hk, hkd, hbound, Acut, hAcutfst, hAcutgraph, hAcutfixed, ?_⟩,
    hKcompact, hregionFacts⟩
  intro x hx
  have hh := eventuallyEq_of_isCriticalPointAt_regular_graph_replacement heQT hWQ
    (fun y hy => (hWQeq.subset ⟨hy, ⟨_, ⟨y, rfl⟩, rfl⟩⟩).2) hk hkd Acut hAcutfst hAcutgraph
    (by simpa only [← range_comp] using hAcutfixed) hx
  refine ⟨fun heq => hh.1 (heq ▸ hcenter), ?_⟩
  filter_upwards [hh.2] with y hy
  have hy' := congrArg Prod.snd hy
  change (Acut (Q (T ((EuclideanSpace.equivProdLast 2) (e y))))).2 =
    (Q (T ((EuclideanSpace.equivProdLast 2) (e y)))).2 at hy'
  rw [hQheight, hTheight] at hy'
  exact hy'



end CutoffGraphBoundary


private theorem exists_cutoff_projection_graph_and_boundary_collars {e : ↑SphereTwo → EuclideanThree}
  (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2)) {β : ℝ × ℝ → ↑SphereTwo}
  {U : Set (ℝ × ℝ)} (hU : IsOpen U) {c s : ℝ} (hs : 0 < s)
  (hgraph : ∀ z ∈ U, (EuclideanSpace.equivProdLast 2) (e (β z)) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
  (p : ↑SphereTwo) (σ h : ℝ) (hh : 0 < h) (hh1 : h < 1) (δ : ℝ) (hδ : 0 < δ) (η : ↑unitInterval → ↑SphereTwo)
  (Φ : ℝ → ↑SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ ↑SphereTwo)
  (hslices :
    ∀ t ∈ Icc (-δ) δ,
      (IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ fun u =>
          (fun q => ((EuclideanSpace.equivProdLast 2) (e ((Φ (q.1 - δ / 2)) (η q.2)))).1) (t, u)) ∧
        ∀ (u : ↑unitInterval), (e ((Φ (t - δ / 2)) (η u))).ofLp 2 = c + s + t)
  (r : ℝ) (hr : 0 < r) (A : (Plane × ℝ) ≃ₘ[ℝ] Plane × ℝ) (G : ℝ → Plane ≃ₘ[ℝ] Plane) (t₀ : ℝ) (ht₀δ : t₀ < δ)
  (ht₀b : c + s + t₀ < (e p).ofLp 2 - r ^ 2 / 2) (d : ℝ) (ht₀d : t₀ < d) (hdδ : d < δ) (εcut : ℝ) (hεcut : εcut > 0)
  (hεcuth : εcut < s * h ^ 2 / 16) (θ : ℝ × ℝ → ℝ) (hθ01 : ∀ (q : ℝ × ℝ), θ q ∈ Icc 0 1)
  (hθ1 : ∀ (t u : ℝ), t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1) (κ : ContDiffBump (0 : ℝ)) (hκout : κ.rOut = h / 2)
  (hθformula : ∀ (t u : ℝ), θ (t, u) = 1 - (1 - ((t - t₀ / 4) / (t₀ / 4)).smoothTransition) * κ u)
  (H : ℝ → Plane ≃ₘ[ℝ] Plane) (D : (Plane × ℝ) ≃ₘ[ℝ] Plane × ℝ) (hD : ∀ (z : Plane × ℝ), (D z).2 = z.2)
  (hDlo :
    ∀ t ≤ (e p).ofLp 2 - r ^ 2 / 2,
      ∀ (x : Plane), D (quadraticLevelScaling ((e p).ofLp 2 - r ^ 2 / 2) ((e p).ofLp 2) x t, t) = ((H t) x, t))
  (hregion :
    ⇑D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 ≤ (e p).ofLp 2 - ‖z.1‖ ^ 2 / 2} =
      heightCapRegion (fun t => ⇑(G t)) (⇑A) (c + s + t₀) ((e p).ofLp 2 - r ^ 2 / 2) ((e p).ofLp 2) r)
  (hinter :
    heightCapRegion (fun t => ⇑(G t)) (⇑A) (c + s + t₀) ((e p).ofLp 2 - r ^ 2 / 2) ((e p).ofLp 2) r ∩
        range (⇑(EuclideanSpace.equivProdLast 2) ∘ e) =
      ⇑D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 = (e p).ofLp 2 - ‖z.1‖ ^ 2 / 2})
  (T : (Plane × ℝ) ≃ₘ[ℝ] Plane × ℝ) (hT : ∀ (z : Plane × ℝ), T z = ((G (c + s + t₀)) ((H z.2).symm z.1), z.2))
  (hTheight : ∀ (z : Plane × ℝ), (T z).2 = z.2)
  (hTarc :
    ∀ t ∈ Icc (-d) d,
      ∀ (u : ↑unitInterval),
        T ((fun q => ((EuclideanSpace.equivProdLast 2) (e ((Φ (q.1 - δ / 2)) (η q.2)))).1) (t, u), c + s + t) =
          ((fun q => ((EuclideanSpace.equivProdLast 2) (e ((Φ (q.1 - δ / 2)) (η q.2)))).1) (t₀, u), c + s + t))
  (hwhole :
    (⇑(G (c + s + t₀)) '' closedBall 0 r) ×ˢ Icc (c + s + t₀) ((e p).ofLp 2 - r ^ 2 / 2) ∩
        range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast 2) ∘ e) =
      (⇑(G (c + s + t₀)) '' sphere 0 r) ×ˢ Icc (c + s + t₀) ((e p).ofLp 2 - r ^ 2 / 2))
  (V : Set (ℝ × ℝ × ℝ))
  (hKV : {q | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V)
  (hVreg :
    ∀ q ∈ V,
      θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
        1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧ 0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) / q.2.2 ^ 2)
  (hTmodel : ∀ q ∈ V, T (B q.2, c + s + q.1) = (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1))
  (hrawU : ∀ t ∈ Icc (-εcut) d, ∀ (z : ℝ × ℝ), |z.1| ≤ h → (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U)
  (Z : Set (Plane × ℝ)) (hZ : IsOpen Z)
  (hZeq :
    Z ∩ range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast 2) ∘ e) =
      Z ∩
        {q |
          (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
            s + (q.2 - (c + s)) + θ (q.2 - (c + s), (B.symm q.1).1) * (t₀ - (q.2 - (c + s)))})
  (ρclear : ℝ)
  (hρZ :
    cthickening ρclear
        (⇑T ''
          (fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) ''
            {q | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}) ⊆
      Z)
  (ρ : ℝ)
  (hmodelRect :
    ∀ t ∈ Icc (-δ) δ,
      ∀ (σ' : ℝ), σ' ^ 2 = 1 → ∀ u ∈ Icc (-h) h, saddleBandLevelCurve s t σ' u ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ)
  (hclear :
    ∀ a < t₀,
      ∃ ρ_1 > 0,
        cthickening ρ_1 (⇑B '' {z | z ∈ Icc (-h) h ×ˢ Icc (-ρ) ρ ∧ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (⇑(G (c + s + t₀)) '' closedBall 0 r)ᶜ)
  (ht₀pos : 0 < t₀) (hσsq : σ ^ 2 = 1)
    (hreferenceWall :
      (G (c + s + t₀) '' sphere 0 r \ B ''
        (saddleBandLevelCurve s t₀ σ '' Ioo (-(h / 2)) (h / 2))) ×ˢ
          Icc (c + s - εcut) (c + s + d) ⊆ range (T ∘ (EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e))
    (hcircleRef :
      ⇑(G (c + s + t₀)) '' sphere 0 r = ⇑B '' saddleBandLevelCurve s t₀ σ '' Icc (-h) h ∪ range fun u => (fun q : ℝ × unitInterval => ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) (e (Φ (q.1 - δ / 2) (η q.2)))).1) (t₀, u))
    (Vside : Set (ℝ × ℝ)) (hVside : IsOpen Vside) (hcurveVside : saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ Vside)
    (hside : ∀ z ∈ Vside, B z ∈ ⇑(G (c + s + t₀)) '' closedBall 0 r ↔ s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)
    (hlowerClearance :
      Disjoint (range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast 2) ∘ e))
        (interior (⇑(G (c + s + t₀)) '' closedBall 0 r) ×ˢ Icc (c + s - εcut / 2) (c + s + t₀)))
    (hwedge :
      ∀ t ∈ Icc (-εcut) t₀,
        ∀ (z : ℝ × ℝ),
          |z.1| ≤ h →
            s + t + θ (t, z.1) * (t₀ - t) ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
              (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + t₀ →
                (B z, c + s + t) ∈ Z ∧
                  (s + t + θ (t, z.1) * (t₀ - t) < (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
                    (B z, c + s + t) ∉ range (⇑T ∘ ⇑(EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) ∘ e)))
    (hcurveRef : ∀ u ∈ Ioo (-h) h, B (saddleBandLevelCurve s t₀ σ u) ∈ ⇑(G (c + s + t₀)) '' sphere 0 r)
    (v₀ : ℝ) (hv₀ : v₀ > 0) (hv₀t : v₀ ^ 2 / 2 < t₀ / 4)
    (hwide :
      ∀ j ∈ Ioo (t₀ / 2) t₀,
        let R : Set (ℝ × ℝ) :=
          {z |
            |z.1| ≤ 5 * h / 8 ∧
              -v₀ ≤ σ * z.2 ∧
                -εcut / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j};
        let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
          (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1, (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s);
        let C : Set ((ℝ × ℝ) × ℝ) :=
          (fun q : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ q.1, q.2)) ''
            {q | |q.1| ≤ 7 * h / 8 ∧ h / 2 ≤ |q.1| ∧ q.2 ∈ Icc (-εcut / 2) j};
        IsCompact R ∧
          (0, 0) ∈ interior R ∧
            R ⊆ U ∧
              IsCompact (J '' R) ∧
                IsCompact C ∧
                  (∀ z ∈ R, (B (J z).1, c + s + (J z).2) = T ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) (e (β z)))) ∧
                    (∀ p ∈ J '' R,
                        p.1.1 ∈ Ioo (-h) h ∧
                          -v₀ ≤ σ * p.1.2 ∧
                            p.2 ∈ Icc (-εcut / 2) j ∧
                              (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
                                  κ p.1.1 * ((1 - ((p.2 - t₀ / 4) / (t₀ / 4)).smoothTransition) * (t₀ - p.2)) =
                                0) ∧
                      (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) ∧
                        ∃ δ > 0,
                          ∀ μ ∈ Ioo 0 δ,
                            InjOn (fun z => Real.exp (-μ * (J z).2) • (G (c + s + t₀)).symm (T ((EuclideanSpace.equivProdLast (𝕜 := ℝ) 2) (e (β z)))).1) R ∧
                              InjOn (fun p => Real.exp (-μ * p.2) • (G (c + s + t₀)).symm (B p.1)) (J '' R ∪ C)) :
    let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
    let m := e p 2
    let b := m - r ^ 2 / 2
      ∀ j ∈ Ioo (t₀ / 2) t₀,
      let R : Set (ℝ × ℝ) := {z | |z.1| ≤ 5 * h / 8 ∧ -v₀ ≤ σ * z.2 ∧
        -εcut / 2 ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ∧
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s ≤ j}
      let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := fun z =>
        (B.symm (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2)).1,
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s)
      let C : Set ((ℝ × ℝ) × ℝ) :=
        (fun q : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ q.1, q.2)) ''
          {q | |q.1| ≤ 7 * h / 8 ∧ h / 2 ≤ |q.1| ∧ q.2 ∈ Icc (-εcut / 2) j}
      let S : Set (Plane × ℝ) :=
        ((fun p : (ℝ × ℝ) × ℝ => (B p.1, p.2)) '' (J '' R)) ∪
          ((G (c + s + t₀) '' sphere 0 r \ B ''
            (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))) ×ˢ Icc (-εcut / 2) j)
      IsCompact R ∧ (0, 0) ∈ interior R ∧ R ⊆ U ∧
        IsCompact (J '' R) ∧ IsCompact C ∧ IsCompact S ∧
        (∀ z ∈ R, (B (J z).1, c + s + (J z).2) =
          T (L (e (β z)))) ∧
        (∀ p ∈ J '' R, p.1.1 ∈ Ioo (-h) h ∧ -v₀ ≤ σ * p.1.2 ∧ p.2 ∈ Icc (-εcut / 2) j ∧
          (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
            κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) *
              (t₀ - p.2)) = 0) ∧
        (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) ∧
        (∀ z ∈ R, (J z).1.1 = z.1) ∧
        (fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S ⊆ range (T ∘ L ∘ e) ∧
        ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
          InjOn (fun z => Real.exp (-μ * (J z).2) •
            (G (c + s + t₀)).symm ((T (L (e (β z)))).1)) R ∧
          InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) •
            (G (c + s + t₀)).symm (B p.1)) ((J '' R) ∪ C) ∧
          InjOn (fun q : Plane × ℝ => Real.exp (-μ * q.2) •
            (G (c + s + t₀)).symm q.1) S ∧
          ∃ (Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ) (α : ℝ),
            0 < α ∧ (∀ t, 0 < deriv ψ t) ∧
            (∀ t, (c + s + t₀ + b) / 2 ≤ t → ψ t = t) ∧
            (∀ q, (Q q).2 = ψ q.2) ∧
            (∀ t ≤ c + s + t₀, ∀ y, Q (y, t) =
              ((α * Real.exp (-μ * t)) • (G (c + s + t₀)).symm y, ψ t)) ∧
            (∀ q, (c + s + t₀ + b) / 2 ≤ q.2 → Q q = (D.trans T).symm q) ∧
            Q '' ((G (c + s + t₀) '' sphere 0 r) ×ˢ Iic b) ⊆
              {q : Plane × ℝ | q.2 = m - ‖q.1‖ ^ 2 / 2} ∧
            Q '' ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}) =
              {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} ∧
            (∀ t ≤ b, ∀ y, Q (y, t) =
              (quadraticLevelScaling b m ((G (c + s + t₀)).symm y) (ψ t), ψ t)) ∧
            Q '' (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
              ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})) =
                {q : Plane × ℝ | ψ (c + s + j) ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} ∧
            InjOn (fun q : (ℝ × ℝ) × ℝ => (Q (B q.1, c + s + q.2)).1) ((J '' R) ∪ C) ∧
            InjOn (fun q : Plane × ℝ => (Q (q.1, c + s + q.2)).1) S ∧
            InjOn (fun q : Plane × ℝ => (Q q).1)
              (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                  ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))) ∧
            (∀ q ∈ (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                  ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))),
              ∀ t ∈ Ico (c + s - εcut / 2) q.2,
                Q.symm ((Q q).1, ψ t) ∉ range (T ∘ L ∘ e)) ∧
            (∃ OQ : Set Plane, IsOpen OQ ∧ ∃ gQ : Plane → ℝ, ContDiffOn ℝ ∞ gQ OQ ∧
              ∃ WQ : Set (Plane × ℝ), IsOpen WQ ∧
                Q '' (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                  (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                    ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))) ⊆
                      WQ ∩ Q '' range (T ∘ L ∘ e) ∧
                WQ ⊆ {q | q.1 ∈ OQ} ∧
                WQ ∩ Q '' range (T ∘ L ∘ e) = WQ ∩ {q | q.2 = gQ q.1} ∧
                let K := ((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                  (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                    ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))
                let P := fun z : ℝ × ℝ =>
                  (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
                (∀ x ∈ P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
                    (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
                      (G (c + s + t₀) '' sphere 0 r \ B ''
                        (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))),
                    gQ x = ψ (c + s + (-εcut / 2)) ∧ fderiv ℝ gQ x ≠ 0) ∧
                let Y := (fun q : Plane × ℝ => (Q q).1) '' K
                ∃ k : Plane → ℝ, ContDiff ℝ ∞ k ∧ (∀ y, fderiv ℝ k y ≠ 0) ∧
                  (∀ y ∈ Y, ψ (c + s + (-εcut / 2)) ≤ k y ∧ k y ≤ gQ y) ∧
                  ∃ Acut : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
                    (∀ q, (Acut q).1 = q.1) ∧ (∀ y ∈ Y, Acut (y, gQ y) = (y, k y)) ∧
                    (∀ q ∈ Q '' range (T ∘ L ∘ e),
                      q ∉ WQ ∩ {q | q.1 ∈ interior Y} →
                      (Acut : (Plane × ℝ) → Plane × ℝ) =ᶠ[𝓝 q] id) ∧
                    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => (Acut (Q (T (L (e y))))).2) x →
                      x ≠ β (0, 0) ∧
                        (fun y => (Acut (Q (T (L (e y))))).2) =ᶠ[𝓝 x] (fun y => ψ (e y 2)))) ∧
                let K := ((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                  (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                    ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))
                let P := fun z : ℝ × ℝ =>
                  (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
                let Cboundary := P '' {z ∈ R | σ * z.2 = -v₀ ∨
                    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
                  (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
                    (G (c + s + t₀) '' sphere 0 r \ B ''
                      (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))
                IsCompact K ∧ Schoenflies.IsJordanCurve Cboundary ∧
                  (fun q : Plane × ℝ => (Q q).1) '' K = closure (Schoenflies.inside Cboundary) ∧
                  frontier ((fun q : Plane × ℝ => (Q q).1) '' K) = Cboundary ∧
                  let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * (-εcut / 2)) / (v₀ ^ 2 + 2 * s))
                  Schoenflies.IsCutPair Cboundary (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀)))
                    (P '' {z ∈ R | σ * z.2 = -v₀})
                    (P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -εcut / 2} ∪
                      (fun y => (Q (y, c + s + (-εcut / 2))).1) ''
                        (G (c + s + t₀) '' sphere 0 r \ B ''
                          (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))) := by
  intro L m b j hj Rwide J Cwall Sfull
  obtain ⟨hRwide, hzeroR, hRU, hJcompact, hCcompact, hJactual, hpoints, hsidepos,
    δproj, hδproj, hprojections⟩ := hwide j hj
  have hScircle := isCompact_reference_circle_compl_selected_arc B (G (c + s + t₀))
    hs.le ht₀pos hσsq hh1 (k := 5 * h / 8) (by linarith only [hh]) hr
    hVside hcurveVside hcurveRef hside
  have hScompact : IsCompact Sfull :=
    (hJcompact.image ((B.continuous.comp continuous_fst).prodMk continuous_snd)).union
      (hScircle.prod isCompact_Icc)
  have hcertificate := saddle_cutoff_half_band_coordinates_and_height B T hh.le hεcut.le
    (hj.2.trans ht₀d).le hj.2.le (fun q => (hθ01 q).2) hKV hVreg hTmodel
    (v₀ := v₀) (σ := σ)
  have hJcoord (z : ℝ × ℝ) (hz : z ∈ Rwide) : (J z).1.1 = z.1 := (hcertificate z hz).1
  have hJenergy (z : ℝ × ℝ) (hz : z ∈ Rwide) :
      (1 - (J z).1.1 ^ 2) * ((J z).1.2 ^ 2 + 2 * s) / 2 ≤ s + t₀ := (hcertificate z hz).2
  obtain ⟨δall, hδall, hδle, hwholeProjection⟩ := exists_injOn_exp_projection_union_reference_cylinder
    B (G (c + s + t₀)) hs.le ht₀pos ht₀δ hσsq hh hh1 hr hv₀.le (by nlinarith only [hv₀t])
    (fun u hu => hmodelRect δ ⟨neg_le_self hδ.le, le_rfl⟩ σ hσsq u hu) hclear hJcompact
    (by rintro _ ⟨z, hz, rfl⟩; rw [hJcoord z hz]; exact hz.1)
    (fun q hq => (hpoints q hq).2.1)
    (by rintro _ ⟨z, hz, rfl⟩; exact hJenergy z hz)
    hVside hcurveVside hside hδproj (fun μ hμ => (hprojections μ hμ).2)
  have hSactual : (fun q : Plane × ℝ => (q.1, c + s + q.2)) '' Sfull ⊆
      range (T ∘ L ∘ e) := by
    rintro _ ⟨q, hq, rfl⟩
    rcases hq with ⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨⟨hqC, hqA⟩, hqt⟩
    · exact ⟨β z, (hJactual z hz).symm⟩
    · apply hreferenceWall
      refine ⟨⟨hqC, ?_⟩, ⟨by linarith only [hqt.1, hεcut], by linarith only [hqt.2, hj.2, ht₀d]⟩⟩
      rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      exact hqA ⟨_, ⟨u, ⟨by linarith only [hu.1, hh, hh1], by linarith only [hu.2, hh, hh1]⟩, rfl⟩, heq⟩
  have hJZ : (fun q : (ℝ × ℝ) × ℝ => (B q.1, c + s + q.2)) '' (J '' Rwide) ⊆ Z := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change (B (J z).1, c + s + (J z).2) ∈ Z
    rw [hJactual z hz, hgraph z (hRU hz)]
    apply hρZ
    apply self_subset_cthickening
    refine ⟨_, ⟨((1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s, z), ?_, ?_⟩, rfl⟩
    · exact ⟨⟨by linarith only [hz.2.2.1, hεcut], hz.2.2.2.trans (hj.2.trans ht₀d).le⟩,
        hz.1.trans (by linarith only [hh]), by ring⟩
    · refine Prod.ext rfl ?_
      dsimp only
      ring
  obtain ⟨δgraph, hδgraph, hgraphs⟩ := exists_isOpen_graph_image_saddle_cutoff_of_isCompact
    B (G (c + s + t₀)) κ.contDiff (fun u => κ.nonneg) hs.le ht₀pos hσsq hh1 hr
    (v₀ := 2 * v₀) (by positivity) (by nlinarith only [hv₀t]) hcurveRef hVside hcurveVside
    (fun z hz hq => (hside z hz).mpr hq) hJcompact
    (fun q hq => (hpoints q hq).1)
    (fun q hq => by linarith only [(hpoints q hq).2.1, hv₀])
    (fun q hq => (hpoints q hq).2.2.2) hθformula hZ hZeq hJZ
    (fun q hq => (hpoints q hq).2.2.1.2.trans_lt hj.2)
  obtain ⟨δtrace, hδtrace, htrace⟩ := exists_disjoint_exp_smul_saddle_cutoff_trace
    B (G (c + s + t₀)) κ.contDiff (fun u => κ.nonneg) hs.le ht₀pos hσsq hh1 hr
    (v₀ := 2 * v₀) (a := -εcut / 2) (b := j) (ℓ := c + s)
    (by positivity) (by nlinarith only [hv₀t]) hcurveRef hVside hcurveVside
    (fun z hz hq => (hside z hz).mpr hq) hJcompact
    (fun q hq => (hpoints q hq).1)
    (fun q hq => by linarith only [(hpoints q hq).2.1, hv₀])
    (fun q hq => (hpoints q hq).2.2.2)
    (fun q hq => (hpoints q hq).2.2.1)
    (by rintro _ ⟨z, hz, rfl⟩; exact hJenergy z hz)
    hθformula (S := range (T ∘ L ∘ e)) (hlowerClearance.mono_right (by
      rintro q ⟨hy, ht⟩
      refine ⟨hy, ?_, ?_⟩
      · linarith only [ht.1]
      · linarith only [ht.2, hj.2]))
    (fun t ht z hz hlt hle => (hwedge t
      ⟨by linarith only [ht.1, hεcut], ht.2.trans hj.2.le⟩ z hz hlt.le hle).2 hlt)
  refine ⟨hRwide, hzeroR, hRU, hJcompact, hCcompact, hScompact, hJactual, hpoints, hsidepos, hJcoord, hSactual,
    min (min δall δgraph) δtrace, lt_min (lt_min hδall hδgraph) hδtrace, fun μ hμ => ?_⟩
  have hμold : μ ∈ Ioo (0 : ℝ) (min δall δgraph) := ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  have hμall : μ ∈ Ioo (0 : ℝ) δall := ⟨hμ.1, hμold.2.trans_le (min_le_left _ _)⟩
  have hμgraph : μ ∈ Ioo (0 : ℝ) δgraph := ⟨hμ.1, hμold.2.trans_le (min_le_right _ _)⟩
  have hμtrace : μ ∈ Ioo (0 : ℝ) δtrace := ⟨hμ.1, hμ.2.trans_le (min_le_right _ _)⟩
  have hμproj : μ ∈ Ioo (0 : ℝ) δproj := ⟨hμ.1, hμall.2.trans_le hδle⟩
  have hbm : b < m := by dsimp [b]; nlinarith only [sq_pos_of_pos hr]
  have hbaseb : c + s + t₀ < b := ht₀b
  have hrsq : r ^ 2 = 2 * (m - b) := by dsimp [b]; ring
  obtain ⟨Q, ψ, α, hα, hψd, hψhi, hQheight, hQlow, hQhi, hQcylinder, hQcap, hQwhole⟩ :=
    Diffeomorph.exists_exp_projection_quadratic_cylinder D T (G (c + s + t₀)) H
      (a := c + s + t₀) (d := (c + s + t₀ + b) / 2) (b := b) (m := m) (r := r)
      (by linarith only [hbaseb]) (by linarith only [hbaseb]) hbm hμ.1
      hrsq hD hDlo hT
  have hψmono : StrictMono ψ := strictMono_of_deriv_pos hψd
  have hψb : ψ b = b := hψhi b (by linarith only [hbaseb])
  have hQcapall := Diffeomorph.image_reference_cylinder_union_cap
    Q (G (c + s + t₀)).toEquiv ψ.toEquiv hbm hr.le hrsq
    (j := c + s + j) (by linarith only [hj.2, hbaseb])
    hψmono hψb hQwhole hQcap
  have hStime (q : Plane × ℝ) (hq : q ∈ Sfull) : q.2 ∈ Icc (-εcut / 2) j := by
    rcases hq with ⟨p, hp, rfl⟩ | hq
    · exact (hpoints p hp).2.2.1
    · exact hq.2
  have hQprojS : InjOn (fun q : Plane × ℝ => (Q (q.1, c + s + q.2)).1) Sfull :=
    Diffeomorph.injOn_fst_of_exponential_formula (G (c + s + t₀)) Q ψ id hα.ne' hQlow
      (fun q hq => (hStime q hq).2.trans hj.2.le) (hwholeProjection μ hμall)
  let Ucap : Set (Plane × ℝ) :=
    ((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
      ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})
  let K : Set (Plane × ℝ) :=
    ((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' Sfull) ∪ Ucap
  have hQprojWhole : InjOn (fun q : Plane × ℝ => (Q q).1) K := by
    apply Diffeomorph.injOn_projection_union_quadratic_cap_of_disjoint_interior Q Q.injective
      (G (c + s + t₀)) hbm hr.le hrsq
      (a := c + s - εcut / 2) (j := c + s + j) (by linarith only [hj.2, hbaseb])
      hψmono.monotone
      hψb hQwhole ?_ ?_ ?_ hQcapall.subset
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨by dsimp only; linarith only [(hStime q hq).1],
        by dsimp only; linarith only [(hStime q hq).2]⟩
    · exact hlowerClearance.mono hSactual
        (prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith only [hj.2])))
    · rintro _ ⟨q, hq, rfl⟩ _ ⟨w, hw, rfl⟩ heq
      exact congrArg (fun q : Plane × ℝ => (q.1, c + s + q.2)) (hQprojS hq hw heq)
  have hclearBoth := disjoint_cylinder_and_quadratic_cap_interior D T (G (c + s + t₀))
    hbaseb.le hr hregion hinter (by simpa only [range_comp] using hwhole)
    (by simpa only [range_comp] using hlowerClearance)
  have hlowerWhole : Disjoint (range (T ∘ L ∘ e))
      (interior (G (c + s + t₀) '' closedBall 0 r) ×ˢ Icc (c + s - εcut / 2) b) := by
    simpa only [range_comp] using hclearBoth.1
  have hupperClear : Disjoint (range (T ∘ L ∘ e))
      ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 < m - ‖q.1‖ ^ 2 / 2}) := by
    simpa only [range_comp] using hclearBoth.2
  have hcapTrace := Diffeomorph.disjoint_vertical_trace_of_quadratic_cap
    (D.trans T) Q (G (c + s + t₀)) ψ hbm hr hrsq
    hψmono hψb hQheight hQwhole
    (fun z hz => hQhi z (by linarith only [hz, hbaseb])) hlowerWhole hupperClear
  have hwholeTrace : ∀ q ∈ K, ∀ t ∈ Ico (c + s - εcut / 2) q.2,
      Q.symm ((Q q).1, ψ t) ∉ range (T ∘ L ∘ e) :=
    disjoint_vertical_trace_of_source_neck_cap B (G (c + s + t₀)) Q ψ hj.2.le hbaseb.le
      (fun w hw => (hpoints w hw).2.2.1.2) sdiff_subset hQlow hQcylinder
      (fun q hq => (hQcapall.subset hq).2) (htrace μ hμtrace) hcapTrace
  refine ⟨(hprojections μ hμproj).1, (hprojections μ hμproj).2, hwholeProjection μ hμall,
    Q, ψ, α, hα, hψd, hψhi, hQheight, hQlow, hQhi, hQcylinder, hQcap, hQwhole, hQcapall, ?_, hQprojS, hQprojWhole, hwholeTrace, ?_⟩
  · apply Diffeomorph.injOn_fst_of_exponential_formula
      (G (c + s + t₀)) Q ψ B hα.ne' hQlow ?_ (hprojections μ hμproj).2
    intro q hq
    rcases hq with hq | ⟨w, hw, rfl⟩
    · exact (hpoints q hq).2.2.1.2.trans hj.2.le
    · exact hw.2.2.2.trans hj.2.le
  · have hwholeGraph : IsCompact K ∧ ∃ OQ : Set Plane, IsOpen OQ ∧ ∃ gQ : Plane → ℝ,
        ContDiffOn ℝ ∞ gQ OQ ∧ ∃ WQ : Set (Plane × ℝ), IsOpen WQ ∧
          Q '' K ⊆ WQ ∩ Q '' range (T ∘ L ∘ e) ∧ WQ ⊆ {q | q.1 ∈ OQ} ∧
          WQ ∩ Q '' range (T ∘ L ∘ e) = WQ ∩ {q | q.2 = gQ q.1} := by
      exact exists_isOpen_graph_cutoff_source_neck_cap he B D T A Q ψ G
        hs hh hh1 ht₀pos ht₀d hdδ hεcut hσsq hbaseb.le hbm hr.le hrsq hψmono hψb
        hQwhole hQcap Φ η (fun t ht u => (hslices t ht).2 u)
        hgraph hθ1 hKV hTmodel hrawU hTarc hcircleRef hwhole hinter j hj
        (J '' Rwide) Z hScompact hSactual (hgraphs μ hμgraph Q ψ α hα hQlow)
        hreferenceWall hQprojWhole
    rcases hwholeGraph with ⟨hKcompact, OQ, hOQ, gQ, hgQ, WQ, hWQ, hKWQ, hWQO, hWQeq⟩
    exact @exists_saddle_cutoff_graph_boundary_collars e B β U hU c s hs hgraph p σ h
      hh hh1 δ hδ r hr G t₀ ht₀δ d ht₀d εcut
      hεcut hεcuth θ hθ01 hθ1 κ hκout D hD T hTheight V
      hKV hVreg hTmodel ρ hmodelRect hclear ht₀pos hσsq hreferenceWall Vside hVside hcurveVside
      hside hcurveRef v₀ hv₀ hv₀t j hj hzeroR hRU hpoints hsidepos
      hJenergy hbm hbaseb hrsq Q ψ hψd hQheight hQcap hQwhole hψmono hψb
      hStime hQprojS hQprojWhole hKcompact OQ hOQ gQ hgQ WQ hWQ hKWQ hWQO
      hWQeq
      (by
        have hc := (isCompact_range
          (Q.continuous.comp (T.continuous.comp (L.continuous.comp he.contMDiff.continuous)))).isClosed
        simpa only [← range_comp, Function.comp_def] using hc)
      hwholeTrace he


theorem exists_height_preserving_diffeomorph_saddle_cutoff_graph_and_cap_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ η : unitInterval → SphereTwo, ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - τ) (η q.2)))).1
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ γ ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => γ (t, u)) ∧
          ∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => γ (t, u)))) ∧
      ∃ r : ℝ, 0 < r ∧
      let m := e p 2
      let b := m - r ^ 2 / 2
      c + s + τ < b ∧
      ∃ A : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ z, (A z).2 = z.2) ∧
        (L ∘ e) '' connectedComponentIn {x | b ≤ e x 2} p =
          (fun y => A (y, m + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
      ∃ G : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => G z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (G z.1).symm z.2) ∧
        (∀ t ∈ Icc τ (b - (c + s)), C t = G (c + s + t) '' sphere 0 r) ∧
        (∀ t ∈ Icc (c + s + τ) b,
          (G t '' closedBall 0 r) ∩ ((fun x => (L (e x)).1) '' {x | e x 2 = t}) =
            G t '' sphere 0 r) ∧
      ∃ t₀ : ℝ, τ < t₀ ∧ t₀ < δ ∧ c + s + t₀ < b ∧
      ∃ d : ℝ, t₀ < d ∧ d < δ ∧
      ∃ ε > 0, ε < t₀ / 4 ∧ ε < s * h ^ 2 / 16 ∧
      ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q, θ q ∈ Icc (0 : ℝ) 1) ∧
        (∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0) ∧
        (∀ t u, t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1) ∧
        (∀ t u, t < t₀ / 4 → |u| < h / 4 → (t, u) ∉ tsupport θ) ∧
      ∃ κ : ContDiffBump (0 : ℝ), κ.rIn = h / 4 ∧ κ.rOut = h / 2 ∧
        (∀ t u, θ (t, u) =
          1 - (1 - Real.smoothTransition ((t - t₀ / 4) / (t₀ / 4))) * κ u) ∧
      ∃ ν > 0, Ioo (t₀ - ν) (t₀ + ν) ⊆ Ioo τ (min δ (b - (c + s))) ∧
      ∃ H : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => H z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (H z.1).symm z.2) ∧
        H (c + s + t₀) = G (c + s + t₀) ∧
        (∀ t, c + s + t₀ - ν < t → H t '' closedBall 0 r = G t '' closedBall 0 r) ∧
      ∃ D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ z, (D z).2 = z.2) ∧
        (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b m x t, t) = (H t x, t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : Plane) ρ, D (x, t) = A (x, t)) ∧
        D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 ≤ m - ‖z.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∧
        heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∩ range (L ∘ e) =
          D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2} ∧
      ∃ T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
        (∀ z, T z = (G (c + s + t₀) ((H z.2).symm z.1), z.2)) ∧
        (∀ z, (T z).2 = z.2) ∧
        (∀ y, T (y, c + s + t₀) = (y, c + s + t₀)) ∧
        (∀ t ∈ Icc (-d) d, ∀ u,
          T (γ (t, u), c + s + t) = (γ (t₀, u), c + s + t)) ∧
        ((G (c + s + t₀) '' closedBall 0 r) ×ˢ Icc (c + s + t₀) b) ∩
            range (T ∘ L ∘ e) =
          (G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + t₀) b ∧
      ∃ V : Set (ℝ × (ℝ × ℝ)), IsOpen V ∧
        {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
          (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V ∧
        (∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
          (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
            0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) /
              q.2.2 ^ 2)) ∧
        (∀ q ∈ V, T (B q.2, c + s + q.1) =
          (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) ∧
        (∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U) ∧
      let K : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
        (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}
      ∃ Z : Set (Plane × ℝ), IsOpen Z ∧
        Z ⊆ T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' V) ∧
        Z ∩ range (T ∘ L ∘ e) =
          Z ∩ {q | (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
            s + (q.2 - (c + s)) +
              θ (q.2 - (c + s), (B.symm q.1).1) * (t₀ - (q.2 - (c + s)))} ∧
        ∃ ρ > 0, cthickening ρ
          (T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' K)) ⊆ Z ∧
        cthickening ρ (T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) ''
          {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
            s + q.1 ≤ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ∧
              (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤
                s + q.1 + (1 - θ (q.1, q.2.1)) * (t₀ - q.1)})) ⊆ Z ∧
      ∃ R > 0, Icc (-h) h ×ˢ Icc (-R) R ⊆ U ∧
        (∀ t ∈ Icc (-δ) δ, ∀ σ' : ℝ, σ' ^ 2 = 1 → ∀ u ∈ Icc (-h) h,
          saddleBandLevelCurve s t σ' u ∈ Icc (-h) h ×ˢ Icc (-R) R) ∧
        (∀ a < t₀, ∃ ρ > 0, cthickening ρ
          (B '' {z : ℝ × ℝ | z ∈ Icc (-h) h ×ˢ Icc (-R) R ∧
            (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + a}) ⊆
          (G (c + s + t₀) '' closedBall 0 r)ᶜ) ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ∃ g : (ℝ × ℝ) → ℝ,
        ContDiffOn ℝ ∞ g O ∧ (∀ z ∈ O, g z ∈ Ioo (-ε) (t₀ / 2)) ∧
        ∃ W : Set (Plane × ℝ), IsOpen W ∧ W ⊆ Z ∧
          W ⊆ {q | B.symm q.1 ∈ O ∧ q.2 - (c + s) ∈ Ioo (-ε) (t₀ / 2)} ∧
          T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) ''
            {q | q.1 ∈ Ioo (-ε) (t₀ / 2) ∧ |q.2.1| < h / 2 ∧
              (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}) ⊆ W ∧
          W ∩ range (T ∘ L ∘ e) = W ∩ {q | q.2 = c + s + g (B.symm q.1)} ∧
      ∃ N : Set (Plane × ℝ), IsOpen N ∧
        frontier (G (c + s + t₀) '' closedBall 0 r) ×ˢ
          Icc (c + s - ε / 2) (c + s + t₀) ⊆ N ∧
        N ∩ range (T ∘ L ∘ e) ⊆
          (interior (G (c + s + t₀) '' closedBall 0 r))ᶜ ×ˢ univ ∧
        Disjoint (range (T ∘ L ∘ e))
          (interior (G (c + s + t₀) '' closedBall 0 r) ×ˢ
            Icc (c + s - ε / 2) (c + s + t₀)) ∧
        (∀ t ∈ Icc (-ε) t₀, ∀ z : ℝ × ℝ, |z.1| ≤ h →
          s + t + θ (t, z.1) * (t₀ - t) ≤
            (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + t₀ →
          (B z, c + s + t) ∈ Z ∧
            (s + t + θ (t, z.1) * (t₀ - t) <
              (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
              (B z, c + s + t) ∉ range (T ∘ L ∘ e))) ∧
      ∃ Vside : Set (ℝ × ℝ), IsOpen Vside ∧
        saddleBandLevelCurve s t₀ σ '' Ioo (-h) h ⊆ Vside ∧
        Vside ⊆ Ioo (-h) h ×ˢ Ioo (-R) R ∧
        (∀ z ∈ Vside, B z ∈ G (c + s + t₀) '' closedBall 0 r ↔
          s + t₀ ≤ (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) ∧
    ∃ v₀ > 0, v₀ ^ 2 / 2 < t₀ / 4 ∧
      ∀ j ∈ Ioo (t₀ / 2) t₀,
      let R : Set (ℝ × ℝ) := saddleCutoffHalfBand s h v₀ σ ε j
      let J : (ℝ × ℝ) → (ℝ × ℝ) × ℝ := saddleCutoffModelMap B T c s
      let C : Set ((ℝ × ℝ) × ℝ) :=
        (fun q : ℝ × ℝ => (saddleBandLevelCurve s t₀ σ q.1, q.2)) ''
          {q | |q.1| ≤ 7 * h / 8 ∧ h / 2 ≤ |q.1| ∧ q.2 ∈ Icc (-ε / 2) j}
      let S : Set (Plane × ℝ) := saddleCutoffSource B T G c s t₀ r h v₀ σ ε j
      IsCompact R ∧ (0, 0) ∈ interior R ∧ R ⊆ U ∧
        IsCompact (J '' R) ∧ IsCompact C ∧ IsCompact S ∧
        (∀ z ∈ R, (B (J z).1, c + s + (J z).2) =
          T (L (e (β z)))) ∧
        (∀ p ∈ J '' R, p.1.1 ∈ Ioo (-h) h ∧ -v₀ ≤ σ * p.1.2 ∧ p.2 ∈ Icc (-ε / 2) j ∧
          (1 - p.1.1 ^ 2) * (p.1.2 ^ 2 + 2 * s) / 2 - s - t₀ +
            κ p.1.1 * ((1 - Real.smoothTransition ((p.2 - t₀ / 4) / (t₀ / 4))) *
              (t₀ - p.2)) = 0) ∧
        (∀ z ∈ R, |z.1| = 5 * h / 8 → 0 < σ * z.2) ∧
        (∀ z ∈ R, (J z).1.1 = z.1) ∧
        (fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S ⊆ range (T ∘ L ∘ e) ∧
        ∃ δ > 0, ∀ μ ∈ Ioo (0 : ℝ) δ,
          InjOn (fun z => Real.exp (-μ * (J z).2) •
            (G (c + s + t₀)).symm ((T (L (e (β z)))).1)) R ∧
          InjOn (fun p : (ℝ × ℝ) × ℝ => Real.exp (-μ * p.2) •
            (G (c + s + t₀)).symm (B p.1)) ((J '' R) ∪ C) ∧
          InjOn (fun q : Plane × ℝ => Real.exp (-μ * q.2) •
            (G (c + s + t₀)).symm q.1) S ∧
          ∃ (Q : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (ψ : ℝ ≃ₘ[ℝ] ℝ) (α : ℝ),
            0 < α ∧ (∀ t, 0 < deriv ψ t) ∧
            (∀ t, (c + s + t₀ + b) / 2 ≤ t → ψ t = t) ∧
            (∀ q, (Q q).2 = ψ q.2) ∧
            (∀ t ≤ c + s + t₀, ∀ y, Q (y, t) =
              ((α * Real.exp (-μ * t)) • (G (c + s + t₀)).symm y, ψ t)) ∧
            (∀ q, (c + s + t₀ + b) / 2 ≤ q.2 → Q q = (D.trans T).symm q) ∧
            Q '' ((G (c + s + t₀) '' sphere 0 r) ×ˢ Iic b) ⊆
              {q : Plane × ℝ | q.2 = m - ‖q.1‖ ^ 2 / 2} ∧
            Q '' ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}) =
              {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} ∧
            (∀ t ≤ b, ∀ y, Q (y, t) =
              (quadraticLevelScaling b m ((G (c + s + t₀)).symm y) (ψ t), ψ t)) ∧
            Q '' (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
              ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2})) =
                {q : Plane × ℝ | ψ (c + s + j) ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2} ∧
            InjOn (fun q : (ℝ × ℝ) × ℝ => (Q (B q.1, c + s + q.2)).1) ((J '' R) ∪ C) ∧
            InjOn (fun q : Plane × ℝ => (Q (q.1, c + s + q.2)).1) S ∧
            InjOn (fun q : Plane × ℝ => (Q q).1)
              (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                  ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))) ∧
            (∀ q ∈ (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                  ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))),
              ∀ t ∈ Ico (c + s - ε / 2) q.2,
                Q.symm ((Q q).1, ψ t) ∉ range (T ∘ L ∘ e)) ∧
            (∃ OQ : Set Plane, IsOpen OQ ∧ ∃ gQ : Plane → ℝ, ContDiffOn ℝ ∞ gQ OQ ∧
              ∃ WQ : Set (Plane × ℝ), IsOpen WQ ∧
                Q '' (((fun q : Plane × ℝ => (q.1, c + s + q.2)) '' S) ∪
                  (((G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + j) b) ∪
                    ((D.trans T) '' {q : Plane × ℝ | b ≤ q.2 ∧ q.2 = m - ‖q.1‖ ^ 2 / 2}))) ⊆
                      WQ ∩ Q '' range (T ∘ L ∘ e) ∧
                WQ ⊆ {q | q.1 ∈ OQ} ∧
                WQ ∩ Q '' range (T ∘ L ∘ e) = WQ ∩ {q | q.2 = gQ q.1} ∧
                let K := saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ ε j b m
                let P := fun z : ℝ × ℝ =>
                  (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
                (∀ x ∈ P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
                    (fun y => (Q (y, c + s + (-ε / 2))).1) ''
                      (G (c + s + t₀) '' sphere 0 r \ B ''
                        (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8))),
                    gQ x = ψ (c + s + (-ε / 2)) ∧ fderiv ℝ gQ x ≠ 0) ∧
                let Y := (fun q : Plane × ℝ => (Q q).1) '' K
                ∃ k : Plane → ℝ, ContDiff ℝ ∞ k ∧ (∀ y, fderiv ℝ k y ≠ 0) ∧
                  (∀ y ∈ Y, ψ (c + s + (-ε / 2)) ≤ k y ∧ k y ≤ gQ y) ∧
                  ∃ Acut : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
                    (∀ q, (Acut q).1 = q.1) ∧ (∀ y ∈ Y, Acut (y, gQ y) = (y, k y)) ∧
                    (∀ q ∈ Q '' range (T ∘ L ∘ e),
                      q ∉ WQ ∩ {q | q.1 ∈ interior Y} →
                      (Acut : (Plane × ℝ) → Plane × ℝ) =ᶠ[𝓝 q] id) ∧
                    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => (Acut (Q (T (L (e y))))).2) x →
                      x ≠ β (0, 0) ∧
                        (fun y => (Acut (Q (T (L (e y))))).2) =ᶠ[𝓝 x] (fun y => ψ (e y 2)))) ∧
                let K := saddleCutoffSurfacePatch B D T G c s t₀ r h v₀ σ ε j b m
                let P := fun z : ℝ × ℝ =>
                  (Q (T (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))).1
                let Cboundary := P '' {z ∈ R | σ * z.2 = -v₀ ∨
                    (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
                  (fun y => (Q (y, c + s + (-ε / 2))).1) ''
                    (G (c + s + t₀) '' sphere 0 r \ B ''
                      (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))
                IsCompact K ∧ Schoenflies.IsJordanCurve Cboundary ∧
                  (fun q : Plane × ℝ => (Q q).1) '' K = closure (Schoenflies.inside Cboundary) ∧
                  frontier ((fun q : Plane × ℝ => (Q q).1) '' K) = Cboundary ∧
                  let u₀ := Real.sqrt ((v₀ ^ 2 - 2 * (-ε / 2)) / (v₀ ^ 2 + 2 * s))
                  Schoenflies.IsCutPair Cboundary (P (-u₀, -(σ * v₀))) (P (u₀, -(σ * v₀)))
                    (P '' {z ∈ R | σ * z.2 = -v₀})
                    (P '' {z ∈ R | (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 - s = -ε / 2} ∪
                      (fun y => (Q (y, c + s + (-ε / 2))).1) ''
                        (G (c + s + t₀) '' sphere 0 r \ B ''
                          (saddleBandLevelCurve s t₀ σ '' Ioo (-(5 * h / 8)) (5 * h / 8)))) := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      η, hη, Φ, hΦ, hΦi, hΦ0, hγ, hslices, hcoverage,
      r, hr, hab, A, hA, hcap, G, hG, hGi, hCcap, hcontact,
      t₀, hτt₀, ht₀δ, ht₀b, d, ht₀d, hdδ, εcut, hεcut, hεcutt, hεcuth,
      θ, hθ, hθ01, hθ0, hθ1, hθzero, κ, hκin, hκout, hθformula, ν, hν, hνsub,
      H, hH, hHi, hH₀, hHdisk, D, hD, hDlo, hDhi, hregion, hinter,
      T, hT, hTheight, hTbase, hTarc, hwhole, V, hV, hKV, hVreg, hTmodel,
      hrawU, Z, hZ, hZT, hZeq, ρclear, hρclear, hρZ, hρfilledZ,
      ρ, hρ, hrectangle, hmodelRect, hclear, O, hO, g, hg, hgt,
      Wgraph, hWgraph, hWZ, hWO, hactive, hgrapheq, hcontactRect⟩ :=
    exists_height_preserving_diffeomorph_saddle_cutoff_model_and_cap_of_one_saddle he hnd hinj hone hconn
      B hU hzero hβ hs hgraph hβcrit hβindex
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - δ / 2) (η q.2)))).1
  have ht₀pos : 0 < t₀ := (half_pos hδ).trans hτt₀
  have hσsq : σ ^ 2 = 1 := by
    rcases hσ with hσ | hσ
    · rw [hσ]; norm_num
    · rw [mem_singleton_iff.mp hσ]; norm_num
  let Kfilled : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc (-εcut) d ∧ |q.2.1| ≤ h ∧
    s + q.1 ≤ (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ∧
      (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 ≤
        s + q.1 + (1 - θ (q.1, q.2.1)) * (t₀ - q.1)}
  have hKfilledV : Kfilled ⊆ V := by
    intro q hq
    have hqZ := hρfilledZ (self_subset_cthickening _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
    obtain ⟨_, ⟨q', hq'V, rfl⟩, hTeq⟩ := hZT hqZ
    have hphys := T.injective hTeq
    have hspace := B.injective (congrArg Prod.fst hphys)
    have htime := congrArg Prod.snd hphys
    have hqeq : q' = q := Prod.ext (add_left_cancel htime) hspace
    rwa [hqeq] at hq'V
  have hcutRef := hcoverage t₀ ⟨ht₀pos, ht₀δ.le⟩
  have hcircleCapRef := hCcap t₀ ⟨hτt₀.le, by linarith only [ht₀b]⟩
  have heT : IsSmoothEmbedding (𝓡 2) 𝓘(ℝ, Plane × ℝ) ∞ (T ∘ L ∘ e) :=
    (he.continuousLinearEquiv_comp L).diffeomorph_comp T
  have hcircleRef : G (c + s + t₀) '' sphere 0 r =
      B '' (saddleBandLevelCurve s t₀ σ '' Icc (-h) h) ∪ range (fun u => γ (t₀, u)) :=
    hcircleCapRef.symm.trans hcutRef.union_eq.symm
  have hreferenceWall := reference_cylinder_subset_range_of_cutoff_graph (L ∘ e) B T β
    (fun q : ℝ × unitInterval => Φ (q.1 - δ / 2) (η q.2)) hs.le hh.le hh1 ht₀pos.le hεcuth
    (by linarith only [hεcutt, ht₀d, hdδ, ht₀pos])
    (by linarith only [hεcutt, ht₀d, ht₀pos]) hdδ.le hσsq
    (fun t u hu => hθ1 t u (Or.inr hu)) hgraph hrawU hKV hTmodel
    (fun t ht u => (hslices t ht).2 u) hTarc hcircleRef
  obtain ⟨Wouter, hWouter, hWouterEq⟩ := exists_isOpen_inter_range_eq_reference_outer_strip
    heT B (G (c + s + t₀)) hs.le hh hh1 ht₀pos hr hreferenceWall
  have hclosingRef := closing_arc_inter_saddle_rectangle_subset_endpoints B (fun u => γ (t₀, u))
    (fun u => hcontactRect t₀ ⟨(neg_nonpos.mpr hδ.le).trans ht₀pos.le, ht₀δ.le⟩ u)
  have hoppositeRef := saddleBandLevelCurve_subset_height_projection_of_graph (L ∘ e) B
    hs.le ht₀pos hh1 (by simpa only [neg_sq] using hσsq : (-σ) ^ 2 = 1) hgraph
    (fun u hu => hrectangle (hmodelRect t₀
      ⟨(neg_nonpos.mpr hδ.le).trans ht₀pos.le, ht₀δ.le⟩ (-σ)
      (by simpa only [neg_sq] using hσsq) u hu))
  obtain ⟨Vside, hVside, hcurveVside, hVsideRect, hside⟩ :=
    exists_reference_cap_side B (G (c + s + t₀)) hs.le ht₀pos ht₀δ hσsq hh1 hr
      hcircleRef hclosingRef (hcontact (c + s + t₀) ⟨add_le_add le_rfl hτt₀.le, ht₀b.le⟩)
      hoppositeRef (by
        rintro _ ⟨u, hu, rfl⟩
        exact hmodelRect t₀ ⟨(neg_nonpos.mpr hδ.le).trans ht₀pos.le, ht₀δ.le⟩ (-σ)
          (by simpa only [neg_sq] using hσsq) u hu)
      (fun u hu => hmodelRect δ ⟨neg_le_self hδ.le, le_rfl⟩ σ hσsq u hu)
  have hfilledModelZ : (fun q : ℝ × (ℝ × ℝ) =>
      (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) '' Kfilled ⊆ Z := by
    rintro _ ⟨q, hq, rfl⟩
    change (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1) ∈ Z
    rw [← hTmodel q (hKfilledV hq)]
    exact hρfilledZ (self_subset_cthickening _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩)
  obtain ⟨Ncollar, hNcollar, hboundaryCollar, hcollar⟩ :=
    exists_isOpen_boundary_collar_disjoint_cap_interior B.toHomeomorph
      (G (c + s + t₀)).toHomeomorph hs ht₀pos ht₀δ ht₀d hεcut hεcuth hh hh1 hσsq
      hθ01 hθ0 hθ1 hcircleRef hclosingRef
      (hcontact (c + s + t₀) ⟨add_le_add le_rfl hτt₀.le, ht₀b.le⟩) hoppositeRef
      (by
        rintro _ ⟨u, hu, rfl⟩
        exact hmodelRect t₀ ⟨(neg_nonpos.mpr hδ.le).trans ht₀pos.le, ht₀δ.le⟩ (-σ)
          (by simpa only [neg_sq] using hσsq) u hu)
      (fun u hu => hmodelRect δ ⟨neg_le_self hδ.le, le_rfl⟩ σ hσsq u hu)
      hZ hWouter hWouterEq hfilledModelZ hZeq
  have hcollarProd : Ncollar ∩ range (T ∘ L ∘ e) ⊆
      (interior (G (c + s + t₀) '' closedBall 0 r))ᶜ ×ˢ univ :=
    fun q hq => ⟨hcollar hq, mem_univ _⟩
  have hlowerClearance := disjoint_cap_interior_below_of_one_saddle he hnd hinj hone
    hpmax hpnotmax T (G (c + s + t₀)) (r := r) (a := c + s - εcut / 2)
    (b := c + s + t₀) (d := e p 2 - r ^ 2 / 2) ht₀b.le
    (by have hsq := sq_nonneg r; linarith only [ht₀b, hsq])
    hTheight hwhole hNcollar hboundaryCollar hcollarProd
  have hwedge : ∀ t ∈ Icc (-εcut) t₀, ∀ z : ℝ × ℝ, |z.1| ≤ h →
      s + t + θ (t, z.1) * (t₀ - t) ≤
        (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
      (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 ≤ s + t₀ →
      (B z, c + s + t) ∈ Z ∧
        (s + t + θ (t, z.1) * (t₀ - t) <
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 →
          (B z, c + s + t) ∉ range (T ∘ L ∘ e)) :=
    saddle_cutoff_wedge_mem_and_not_mem B.toEquiv hs hh1 ht₀pos ht₀d.le hεcuth hθ01 hθ0
      hfilledModelZ hZeq
  have hcurveRef (u : ℝ) (hu : u ∈ Ioo (-h) h) :
      B (saddleBandLevelCurve s t₀ σ u) ∈ G (c + s + t₀) '' sphere 0 r :=
    hcircleCapRef.subset (hcutRef.fst_subset ⟨_, ⟨u, ⟨hu.1.le, hu.2.le⟩, rfl⟩, rfl⟩)
  obtain ⟨v₀, hv₀, hv₀t, hwide⟩ := exists_injOn_exp_smul_saddle_band_cutoff_on_half_band
    B (G (c + s + t₀)) T hs hh hh1 hεcut hεcuth ht₀pos ht₀d hσsq hr
    κ hκout hθ0 hθformula hKV hVreg hTmodel hrawU hTheight
    hcurveRef hVside hcurveVside (fun z hz hq => (hside z hz).mpr hq)
    (fun z => L (e (β z))) hgraph
  refine ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
    η, hη, Φ, hΦ, hΦi, hΦ0, hγ, hslices, hcoverage,
    r, hr, hab, A, hA, hcap, G, hG, hGi, hCcap, hcontact,
    t₀, hτt₀, ht₀δ, ht₀b, d, ht₀d, hdδ, εcut, hεcut, hεcutt, hεcuth,
    θ, hθ, hθ01, hθ0, hθ1, hθzero, κ, hκin, hκout, hθformula, ν, hν, hνsub,
    H, hH, hHi, hH₀, hHdisk, D, hD, hDlo, hDhi, hregion, hinter,
    T, hT, hTheight, hTbase, hTarc, hwhole, V, hV, hKV, hVreg, hTmodel,
    hrawU, Z, hZ, hZT, hZeq, ρclear, hρclear, hρZ, hρfilledZ,
    ρ, hρ, hrectangle, hmodelRect, hclear, O, hO, g, hg, hgt,
    Wgraph, hWgraph, hWZ, hWO, hactive, hgrapheq,
    Ncollar, hNcollar, hboundaryCollar, hcollarProd, hlowerClearance, hwedge,
    Vside, hVside, hcurveVside, hVsideRect, hside, v₀, hv₀, hv₀t, ?_⟩
  exact @exists_cutoff_projection_graph_and_boundary_collars e he B β U hU c s hs hgraph p σ
    h hh hh1 δ hδ η Φ hslices r hr A G
    t₀ ht₀δ ht₀b d ht₀d hdδ εcut hεcut hεcuth θ hθ01 hθ1
    κ hκout hθformula H D hD hDlo hregion hinter T hT hTheight
    hTarc hwhole V hKV hVreg hTmodel hrawU Z hZ hZeq ρclear hρZ
    ρ hmodelRect hclear ht₀pos hσsq hreferenceWall hcircleRef Vside hVside hcurveVside hside hlowerClearance hwedge
    hcurveRef v₀ hv₀ hv₀t hwide


theorem exists_height_preserving_diffeomorph_saddle_cutoff_and_cap_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ p : SphereTwo, IsLocalMax (fun x => e x 2) p ∧
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧
      ¬ IsMaxOn (fun x => e x 2) univ p ∧
      ∃ σ ∈ ({-1, 1} : Set ℝ), ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∃ δ : ℝ, 0 < δ ∧
      let τ := δ / 2
      let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
      let C := fun t => (fun x => (L (e x)).1) ''
        (connectedComponentIn {x | c + s + t ≤ e x 2} p ∩ {x | e x 2 = c + s + t})
      ∃ η : unitInterval → SphereTwo, ContMDiff (𝓡∂ 1) (𝓡 2) ∞ η ∧
      ∃ Φ : ℝ → SphereTwo ≃ₘ⟮𝓡 2, 𝓡 2⟯ SphereTwo,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => Φ q.1 q.2) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun q : ℝ × SphereTwo => (Φ q.1).symm q.2) ∧
        Φ 0 = Diffeomorph.refl (𝓡 2) SphereTwo ∞ ∧
      let γ := fun q : ℝ × unitInterval => (L (e (Φ (q.1 - τ) (η q.2)))).1
      ContMDiff (𝓘(ℝ).prod (𝓡∂ 1)) 𝓘(ℝ, Plane) ∞ γ ∧
        (∀ t ∈ Icc (-δ) δ,
          IsSmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, Plane) ∞ (fun u => γ (t, u)) ∧
          ∀ u, e (Φ (t - τ) (η u)) 2 = c + s + t) ∧
        (∀ t ∈ Ioc (0 : ℝ) δ,
          IsCutPair (C t) (B (saddleBandLevelCurve s t σ (-h)))
            (B (saddleBandLevelCurve s t σ h))
            (B '' (saddleBandLevelCurve s t σ '' Icc (-h) h))
            (range (fun u => γ (t, u)))) ∧
      ∃ r : ℝ, 0 < r ∧
      let m := e p 2
      let b := m - r ^ 2 / 2
      c + s + τ < b ∧
      ∃ A : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ z, (A z).2 = z.2) ∧
        (L ∘ e) '' connectedComponentIn {x | b ≤ e x 2} p =
          (fun y => A (y, m + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
      ∃ G : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => G z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (G z.1).symm z.2) ∧
        (∀ t ∈ Icc τ (b - (c + s)), C t = G (c + s + t) '' sphere 0 r) ∧
        (∀ t ∈ Icc (c + s + τ) b,
          (G t '' closedBall 0 r) ∩ ((fun x => (L (e x)).1) '' {x | e x 2 = t}) =
            G t '' sphere 0 r) ∧
      ∃ t₀ : ℝ, τ < t₀ ∧ t₀ < δ ∧ c + s + t₀ < b ∧
      ∃ d : ℝ, t₀ < d ∧ d < δ ∧
      ∃ ε > 0, ε < t₀ / 4 ∧ ε < s * h ^ 2 / 16 ∧
      ∃ θ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ q, θ q ∈ Icc (0 : ℝ) 1) ∧
        (∀ t u, t ≤ t₀ / 4 → |u| ≤ h / 4 → θ (t, u) = 0) ∧
        (∀ t u, t₀ / 2 ≤ t ∨ h / 2 ≤ |u| → θ (t, u) = 1) ∧
        (∀ t u, t < t₀ / 4 → |u| < h / 4 → (t, u) ∉ tsupport θ) ∧
      ∃ ν > 0, Ioo (t₀ - ν) (t₀ + ν) ⊆ Ioo τ (min δ (b - (c + s))) ∧
      ∃ H : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => H z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (H z.1).symm z.2) ∧
        H (c + s + t₀) = G (c + s + t₀) ∧
        (∀ t, c + s + t₀ - ν < t → H t '' closedBall 0 r = G t '' closedBall 0 r) ∧
      ∃ D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ z, (D z).2 = z.2) ∧
        (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b m x t, t) = (H t x, t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : Plane) ρ, D (x, t) = A (x, t)) ∧
        D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 ≤ m - ‖z.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∧
        heightCapRegion (fun t => G t) A (c + s + t₀) b m r ∩ range (L ∘ e) =
          D '' {z | c + s + t₀ ≤ z.2 ∧ z.2 = m - ‖z.1‖ ^ 2 / 2} ∧
      ∃ T : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ),
        (∀ z, T z = (G (c + s + t₀) ((H z.2).symm z.1), z.2)) ∧
        (∀ z, (T z).2 = z.2) ∧
        (∀ y, T (y, c + s + t₀) = (y, c + s + t₀)) ∧
        (∀ t ∈ Icc (-d) d, ∀ u,
          T (γ (t, u), c + s + t) = (γ (t₀, u), c + s + t)) ∧
        ((G (c + s + t₀) '' closedBall 0 r) ×ˢ Icc (c + s + t₀) b) ∩
            range (T ∘ L ∘ e) =
          (G (c + s + t₀) '' sphere 0 r) ×ˢ Icc (c + s + t₀) b ∧
      ∃ V : Set (ℝ × (ℝ × ℝ)), IsOpen V ∧
        {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
          (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1} ⊆ V ∧
        (∀ q ∈ V, θ (q.1, q.2.1) * (t₀ - q.1) = 0 ∨
          (1 - q.2.1 ^ 2 ≠ 0 ∧ q.2.2 ≠ 0 ∧
            0 < 1 + 2 * (1 - q.2.1 ^ 2)⁻¹ * (θ (q.1, q.2.1) * (t₀ - q.1)) /
              q.2.2 ^ 2)) ∧
        (∀ q ∈ V, T (B q.2, c + s + q.1) =
          (B (saddleBandCurve q.2 (θ (q.1, q.2.1) * (t₀ - q.1))), c + s + q.1)) ∧
        (∀ t ∈ Icc (-ε) d, ∀ z : ℝ × ℝ, |z.1| ≤ h →
          (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = s + t → z ∈ U) ∧
      let K : Set (ℝ × (ℝ × ℝ)) := {q | q.1 ∈ Icc (-ε) d ∧ |q.2.1| ≤ h ∧
        (1 - q.2.1 ^ 2) * (q.2.2 ^ 2 + 2 * s) / 2 = s + q.1}
      ∃ Z : Set (Plane × ℝ), IsOpen Z ∧
        Z ⊆ T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' V) ∧
        Z ∩ range (T ∘ L ∘ e) =
          Z ∩ {q | (1 - (B.symm q.1).1 ^ 2) * ((B.symm q.1).2 ^ 2 + 2 * s) / 2 =
            s + (q.2 - (c + s)) +
              θ (q.2 - (c + s), (B.symm q.1).1) * (t₀ - (q.2 - (c + s)))} ∧
        ∃ ρ > 0, cthickening ρ
          (T '' ((fun q : ℝ × (ℝ × ℝ) => (B q.2, c + s + q.1)) '' K)) ⊆ Z := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
      η, hη, Φ, hΦ, hΦi, hΦ0, hγ, hslices, hcoverage,
      r, hr, hab, A, hA, hcap, G, hG, hGi, hCcap, hcontact,
      t₀, hτt₀, ht₀δ, ht₀b, d, ht₀d, hdδ, ε, hε, hεt, hεh,
      θ, hθ, hθ01, hθ0, hθ1, hθzero, _, _, _, _, ν, hν, hνsub,
      H, hH, hHi, hH₀, hHdisk, D, hD, hDlo, hDhi, hregion, hinter,
      T, hT, hTheight, hTbase, hTarc, hwhole, V, hV, hKV, hVreg, hTmodel,
      hrawU, Z, hZ, hZT, hZeq, ρ, hρ, hρZ, _, _⟩ :=
    exists_height_preserving_diffeomorph_saddle_cutoff_graph_and_cap_of_one_saddle
      he hnd hinj hone hconn B hU hzero hβ hs hgraph hβcrit hβindex
  exact ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
    η, hη, Φ, hΦ, hΦi, hΦ0, hγ, hslices, hcoverage,
    r, hr, hab, A, hA, hcap, G, hG, hGi, hCcap, hcontact,
    t₀, hτt₀, ht₀δ, ht₀b, d, ht₀d, hdδ, ε, hε, hεt, hεh,
    θ, hθ, hθ01, hθ0, hθ1, hθzero, ν, hν, hνsub,
    H, hH, hHi, hH₀, hHdisk, D, hD, hDlo, hDhi, hregion, hinter,
    T, hT, hTheight, hTbase, hTarc, hwhole, V, hV, hKV, hVreg, hTmodel,
    hrawU, Z, hZ, hZT, hZeq, ρ, hρ, hρZ⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OneSaddleCutoffStraightening.lean ======
