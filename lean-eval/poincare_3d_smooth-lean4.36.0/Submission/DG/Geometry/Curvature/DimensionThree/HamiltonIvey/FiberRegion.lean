-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Convex/MovingSetDistance.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/RegionDistance.lean, DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/FiberRegion.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Submission.DG.Geometry.Curvature.DimensionThree.HamiltonIvey.Reaction
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperatorBasis

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Convex/MovingSetDistance.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.Convex

open Filter Set Metric
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem continuousWithinAt_infDist_of_seqClosedGraph_of_approx
    [FiniteDimensional ℝ F]
    {a b : ℝ} (C : ℝ → Set F)
    (hCne : ∀ τ : ℝ, τ ∈ Set.Icc a b → (C τ).Nonempty)
    (hgraph : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, ∀ (τn : ℕ → ℝ) (qn : ℕ → F),
      Tendsto τn atTop (𝓝 τ₀) → Tendsto qn atTop (𝓝 q) →
        (∀ᶠ n in atTop, τn n ∈ Set.Icc a b ∧ qn n ∈ C (τn n)) → q ∈ C τ₀)
    (happrox : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, q ∈ C τ₀ → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, τ ∈ Set.Icc a b → |τ - τ₀| < δ →
        ∃ q' : F, q' ∈ C τ ∧ dist q' q < ε)
    (x₀ : ℝ × F) (hx₀ : x₀ ∈ Set.Icc a b ×ˢ (Set.univ : Set F)) :
    ContinuousWithinAt (fun q : ℝ × F => Metric.infDist q.2 (C q.1))
      (Set.Icc a b ×ˢ (Set.univ : Set F)) x₀ := by
  classical
  let τ₀ : ℝ := x₀.1
  let p₀ : F := x₀.2
  let d₀ : ℝ := Metric.infDist p₀ (C τ₀)
  have hτ₀ : τ₀ ∈ Set.Icc a b := by
    simpa [τ₀] using hx₀.1
  change Tendsto (fun q : ℝ × F => Metric.infDist q.2 (C q.1))
    (𝓝[Set.Icc a b ×ˢ (Set.univ : Set F)] x₀) (𝓝 (Metric.infDist x₀.2 (C x₀.1)))
  refine (Filter.tendsto_iff_seq_tendsto
    (k := 𝓝[Set.Icc a b ×ˢ (Set.univ : Set F)] x₀)
    (l := 𝓝 (Metric.infDist x₀.2 (C x₀.1)))).2 ?_
  intro u hu
  let τn : ℕ → ℝ := fun n => (u n).1
  let pn : ℕ → F := fun n => (u n).2
  have huamb : Tendsto u atTop (𝓝 x₀) :=
    hu.mono_right (nhdsWithin_le_nhds (a := x₀) (s := Set.Icc a b ×ˢ (Set.univ : Set F)))
  have hτn : Tendsto τn atTop (𝓝 τ₀) := by
    have hfst := (continuousAt_fst (p := x₀)).tendsto.comp huamb
    simpa [τn, τ₀] using! hfst
  have hpn : Tendsto pn atTop (𝓝 p₀) := by
    have hsnd := (continuousAt_snd (p := x₀)).tendsto.comp huamb
    simpa [pn, p₀] using! hsnd
  have hmem : ∀ᶠ n in atTop, τn n ∈ Set.Icc a b := by
    have h := hu (U := Set.Icc a b ×ˢ (Set.univ : Set F)) self_mem_nhdsWithin
    filter_upwards [h] with n hn
    exact hn.1
  have hd₀ : d₀ = Metric.infDist x₀.2 (C x₀.1) := by
    simp [d₀, τ₀, p₀]
  change Tendsto (fun n : ℕ => Metric.infDist (pn n) (C (τn n))) atTop (𝓝 d₀)
  rw [hd₀]
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hε2 : 0 < ε / 2 := by positivity
  have hε6 : 0 < ε / 6 := by positivity
  have hlt₀ : Metric.infDist p₀ (C τ₀) < d₀ + ε / 3 := by
    rw [show d₀ = Metric.infDist p₀ (C τ₀) from rfl]
    exact lt_add_of_pos_right _ hε3
  rcases (Metric.infDist_lt_iff (s := C τ₀) (x := p₀) (r := d₀ + ε / 3)
      (hCne τ₀ hτ₀)).mp hlt₀ with ⟨q₀, hq₀C, hq₀dist⟩
  rcases happrox τ₀ hτ₀ q₀ hq₀C (ε / 3) hε3 with ⟨δ₁, hδ₁pos, hδ₁⟩
  have hτnear₁ : ∀ᶠ n in atTop, |τn n - τ₀| < δ₁ := by
    have h := (Metric.tendsto_atTop.mp hτn) δ₁ hδ₁pos
    have hev : ∀ᶠ n in atTop, dist (τn n) τ₀ < δ₁ := eventually_atTop.mpr h
    filter_upwards [hev] with n hn
    simpa [Real.dist_eq] using hn
  have hpnear₁ : ∀ᶠ n in atTop, dist (pn n) p₀ < ε / 3 := by
    have := (Metric.tendsto_atTop.mp hpn) (ε / 3) hε3
    exact eventually_atTop.mpr this
  have happ₁ : ∀ᶠ n in atTop, ∃ q' : F, q' ∈ C (τn n) ∧ dist q' q₀ < ε / 3 := by
    filter_upwards [hmem, hτnear₁] with n hni hτi
    exact hδ₁ (τn n) hni (by simpa [abs_sub_comm] using hτi)
  let qn₁ : ℕ → F := fun n => if hn : ∃ q' : F, q' ∈ C (τn n) ∧ dist q' q₀ < ε / 3 then
    Classical.choose hn else 0
  have hqn₁ : ∀ᶠ n in atTop, qn₁ n ∈ C (τn n) ∧ dist (qn₁ n) q₀ < ε / 3 := by
    filter_upwards [happ₁] with n hn
    dsimp [qn₁]
    rw [dite_eq_left hn]
    exact Classical.choose_spec hn
  have husc : ∀ᶠ n in atTop, Metric.infDist (pn n) (C (τn n)) < d₀ + ε := by
    filter_upwards [hpnear₁, hqn₁] with n hpn₁ hqni
    have h₁ : Metric.infDist (pn n) (C (τn n)) ≤ dist (pn n) (qn₁ n) :=
      Metric.infDist_le_dist_of_mem (x := pn n) hqni.1
    have h₂ : dist (pn n) (qn₁ n) ≤ dist (pn n) p₀ + dist p₀ q₀ + dist q₀ (qn₁ n) :=
      dist_triangle4 (pn n) p₀ q₀ (qn₁ n)
    have h₃ : dist (pn n) p₀ + dist p₀ q₀ + dist q₀ (qn₁ n) < ε / 3 + (d₀ + ε / 3) + ε / 3 := by
      have h3 : dist q₀ (qn₁ n) < ε / 3 := by simpa [dist_comm] using hqni.2
      nlinarith
    linarith
  have hlsc : ∀ᶠ n in atTop, d₀ < Metric.infDist (pn n) (C (τn n)) + ε := by
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, Metric.infDist (pn n) (C (τn n)) + ε ≤ d₀ := by
      exact (Filter.not_eventually.mp hnot).mono (fun n hn => le_of_not_gt hn)
    obtain ⟨ns, hns, hnsProp⟩ := exists_seq_forall_of_frequently hfreq
    have hτsub : Tendsto (fun m : ℕ => τn (ns m)) atTop (𝓝 τ₀) := hτn.comp hns
    have hpsub : Tendsto (fun m : ℕ => pn (ns m)) atTop (𝓝 p₀) := hpn.comp hns
    have hmemSub : ∀ᶠ m in atTop, τn (ns m) ∈ Set.Icc a b := hns.eventually hmem
    have hdsub : ∀ m : ℕ, Metric.infDist (pn (ns m)) (C (τn (ns m))) ≤ d₀ - ε := by
      intro m
      linarith [hnsProp m]
    have hq₀' : ∀ m : ℕ, Metric.infDist (pn (ns m)) (C (τn (ns m))) <
        Metric.infDist (pn (ns m)) (C (τn (ns m))) + ε / 2 := by
      intro m
      exact lt_add_of_pos_right _ hε2
    let qn : ℕ → F := fun m => if hm : τn (ns m) ∈ Set.Icc a b then
      Classical.choose ((Metric.infDist_lt_iff (s := C (τn (ns m))) (x := pn (ns m))
        (r := Metric.infDist (pn (ns m)) (C (τn (ns m))) + ε / 2)
        (hCne (τn (ns m)) hm)).mp (hq₀' m)) else 0
    have hqnC : ∀ᶠ m in atTop, qn m ∈ C (τn (ns m)) := by
      filter_upwards [hmemSub] with m hm
      dsimp [qn]
      rw [dite_eq_left hm]
      exact (Classical.choose_spec ((Metric.infDist_lt_iff
        (s := C (τn (ns m))) (x := pn (ns m))
        (r := Metric.infDist (pn (ns m)) (C (τn (ns m))) + ε / 2)
        (hCne (τn (ns m)) hm)).mp (hq₀' m))).1
    have hqndist : ∀ᶠ m in atTop, dist (pn (ns m)) (qn m) < d₀ - ε / 2 := by
      filter_upwards [hmemSub] with m hm
      have hqn_eq : qn m = Classical.choose ((Metric.infDist_lt_iff
          (s := C (τn (ns m))) (x := pn (ns m))
          (r := Metric.infDist (pn (ns m)) (C (τn (ns m))) + ε / 2)
          (hCne (τn (ns m)) hm)).mp (hq₀' m)) := by
        dsimp [qn]
        rw [dite_eq_left hm]
      have hspec := Classical.choose_spec ((Metric.infDist_lt_iff
        (s := C (τn (ns m))) (x := pn (ns m))
        (r := Metric.infDist (pn (ns m)) (C (τn (ns m))) + ε / 2)
        (hCne (τn (ns m)) hm)).mp (hq₀' m))
      have h₁ : dist (pn (ns m)) (qn m) <
          Metric.infDist (pn (ns m)) (C (τn (ns m))) + ε / 2 := by
        rw [hqn_eq]
        exact hspec.2
      have h₂ : Metric.infDist (pn (ns m)) (C (τn (ns m))) ≤ d₀ - ε := hdsub m
      linarith
    have hbounded : ∃ᶠ m in atTop, qn m ∈ closedBall (0 : F) (d₀ + ‖p₀‖ + 1) := by
      have hnormp : ∀ᶠ m in atTop, ‖pn (ns m)‖ ≤ ‖p₀‖ + 1 := by
        have hlim : Tendsto (fun m : ℕ => ‖pn (ns m)‖) atTop (𝓝 ‖p₀‖) := hpsub.norm
        have := (Metric.tendsto_atTop.mp hlim) 1 (by norm_num)
        have hev : ∀ᶠ m in atTop, dist ‖pn (ns m)‖ ‖p₀‖ < 1 := eventually_atTop.mpr this
        filter_upwards [hev] with m hm
        have hnorm : ‖pn (ns m)‖ ≤ ‖p₀‖ + dist ‖pn (ns m)‖ ‖p₀‖ := by
          have h := norm_le_norm_add_norm_sub (‖p₀‖ : ℝ) (‖pn (ns m)‖ : ℝ)
          simpa [Real.norm_eq_abs, Real.dist_eq, abs_sub_comm] using h
        nlinarith
      have hev : ∀ᶠ m in atTop, qn m ∈ closedBall (0 : F) (d₀ + ‖p₀‖ + 1) := by
        filter_upwards [hqndist, hnormp] with m hd hnp
        rw [mem_closedBall]
        simp only [dist_eq_norm, sub_zero]
        have h₁ : ‖qn m‖ ≤ dist (pn (ns m)) (qn m) + ‖pn (ns m)‖ := by
          have hle : ‖qn m‖ ≤ ‖pn (ns m)‖ + ‖pn (ns m) - qn m‖ :=
            norm_le_norm_add_norm_sub (pn (ns m)) (qn m)
          rw [show ‖pn (ns m) - qn m‖ = dist (pn (ns m)) (qn m) by rw [dist_eq_norm]] at hle
          linarith
        linarith
      exact hev.frequently
    have hsc : IsSeqCompact (closedBall (0 : F) (d₀ + ‖p₀‖ + 1)) := by
      have hc : IsCompact (closedBall (0 : F) (d₀ + ‖p₀‖ + 1)) :=
        isCompact_closedBall (α := F) 0 (d₀ + ‖p₀‖ + 1)
      exact hc.isSeqCompact
    have hsubseq := hsc.subseq_of_frequently_in (x := qn) hbounded
    rcases hsubseq with ⟨qbar, hqbar, φ, hφ, hφq⟩
    have hτsub' : Tendsto (fun m : ℕ => τn (ns (φ m))) atTop (𝓝 τ₀) :=
      hτsub.comp hφ.tendsto_atTop
    have hmemSub' : ∀ᶠ m in atTop, τn (ns (φ m)) ∈ Set.Icc a b :=
      hφ.tendsto_atTop.eventually hmemSub
    have hqnC' : ∀ᶠ m in atTop, qn (φ m) ∈ C (τn (ns (φ m))) :=
      hφ.tendsto_atTop.eventually hqnC
    have hmemAll : ∀ᶠ m in atTop, τn (ns (φ m)) ∈ Set.Icc a b ∧
        qn (φ m) ∈ C (τn (ns (φ m))) := by
      exact hmemSub'.and hqnC'
    have hqbarC : qbar ∈ C τ₀ := hgraph τ₀ hτ₀ qbar (fun m => τn (ns (φ m))) (fun m => qn (φ m))
      hτsub' hφq hmemAll
    have hdistTendsto : Tendsto (fun m : ℕ => dist (pn (ns (φ m))) (qn (φ m))) atTop
        (𝓝 (dist p₀ qbar)) := by
      have hpsub' : Tendsto (fun m : ℕ => pn (ns (φ m))) atTop (𝓝 p₀) :=
        hpsub.comp hφ.tendsto_atTop
      have hpair' : Tendsto (fun m : ℕ => (pn (ns (φ m)), qn (φ m))) atTop (𝓝 (p₀, qbar)) :=
        by
          have h := Tendsto.prodMk hpsub' hφq
          simpa [nhds_prod_eq] using h
      simpa using! continuous_dist.continuousAt.tendsto.comp hpair'
    have hdistLe : ∀ᶠ m in atTop, dist (pn (ns (φ m))) (qn (φ m)) ≤ d₀ - ε / 2 := by
      filter_upwards [hφ.tendsto_atTop.eventually hqndist] with m hm
      exact le_of_lt hm
    have hlimLe : dist p₀ qbar ≤ d₀ - ε / 2 :=
      le_of_tendsto hdistTendsto hdistLe
    have hcontr : d₀ ≤ dist p₀ qbar :=
      Metric.infDist_le_dist_of_mem (x := p₀) hqbarC
    linarith
  have hmain : ∀ᶠ n in atTop, |Metric.infDist (pn n) (C (τn n)) - d₀| < ε := by
    filter_upwards [husc, hlsc] with n h₁ h₂
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hN : ∃ N : ℕ, ∀ n ≥ N, dist (Metric.infDist (pn n) (C (τn n))) d₀ < ε := by
    exact eventually_atTop.mp (by
      filter_upwards [hmain] with n hn
      simpa [Real.dist_eq] using hn)
  exact hN

theorem continuousOn_infDist_of_seqClosedGraph_of_approx
    [FiniteDimensional ℝ F]
    {a b : ℝ} (C : ℝ → Set F)
    (hCne : ∀ τ : ℝ, τ ∈ Set.Icc a b → (C τ).Nonempty)
    (hgraph : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, ∀ (τn : ℕ → ℝ) (qn : ℕ → F),
      Tendsto τn atTop (𝓝 τ₀) → Tendsto qn atTop (𝓝 q) →
        (∀ᶠ n in atTop, τn n ∈ Set.Icc a b ∧ qn n ∈ C (τn n)) → q ∈ C τ₀)
    (happrox : ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc a b → ∀ q : F, q ∈ C τ₀ → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, τ ∈ Set.Icc a b → |τ - τ₀| < δ →
        ∃ q' : F, q' ∈ C τ ∧ dist q' q < ε) :
    ContinuousOn (fun q : ℝ × F => Metric.infDist q.2 (C q.1))
      (Set.Icc a b ×ˢ (Set.univ : Set F)) := by
  intro x₀ hx₀
  exact continuousWithinAt_infDist_of_seqClosedGraph_of_approx (C := C)
    hCne hgraph happrox x₀ hx₀

end DifferentialGeometry.Analysis.Convex

end
end
-- ====== end DifferentialGeometry/Analysis/Convex/MovingSetDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/RegionDistance.lean ======
section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle Filter Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open scoped Topology RealInnerProductSpace BigOperators
open scoped Matrix.Norms.Frobenius

theorem hamiltonIveyRegion_seqClosedGraph
    {K T : ℝ} (hK : 0 < K) :
    ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc 0 T → ∀ q : EuclideanSpace ℝ (Fin 3 × Fin 3),
      ∀ (τn : ℕ → ℝ) (qn : ℕ → EuclideanSpace ℝ (Fin 3 × Fin 3)),
        Tendsto τn atTop (𝓝 τ₀) →
        Tendsto qn atTop (𝓝 q) →
          (∀ᶠ n in atTop, τn n ∈ Set.Icc 0 T ∧
            qn n ∈ hamiltonIveyConvexMatrixRegionEuclidean K (τn n)) → q ∈
            hamiltonIveyConvexMatrixRegionEuclidean K τ₀ := by
  classical
  intro τ₀ hτ₀ q τn qn hτn hqn hmem
  refine (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le hK hτ₀.1 q).mpr ?_
  intro ν hν
  rcases (mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ₀.1 ν).mp hν with hneg | hzero
  · have hsupp : ContinuousOn
        (fun τ : ℝ => hamiltonIveyConvexMatrixRegionSupportEuclidean K τ ν) (Set.Icc 0 T) :=
      hamiltonIveyConvexMatrixRegionSupportEuclidean_continuousOn (K := K) (T := T) hK ν hneg
    have hτwithin : Tendsto τn atTop (𝓝[Set.Icc 0 T] τ₀) :=
      (tendsto_nhdsWithin_iff.mpr ⟨hτn, hmem.mono (fun n hn => hn.1)⟩)
    have hsuppT : Tendsto (fun n : ℕ =>
        hamiltonIveyConvexMatrixRegionSupportEuclidean K (τn n) ν)
        atTop (𝓝 (hamiltonIveyConvexMatrixRegionSupportEuclidean K τ₀ ν)) :=
      (hsupp.continuousWithinAt hτ₀).tendsto.comp hτwithin
    have hinnerT : Tendsto (fun n : ℕ => inner ℝ ν (qn n)) atTop (𝓝 (inner ℝ ν q)) := by
      have hc : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin 3 × Fin 3) => inner ℝ ν x) q :=
        (continuous_const.inner continuous_id).continuousAt
      rw [show (fun n : ℕ => inner ℝ ν (qn n)) =
          (fun x : EuclideanSpace ℝ (Fin 3 × Fin 3) => inner ℝ ν x) ∘ qn by
        funext n
        rfl]
      exact hc.tendsto.comp hqn
    have hle : ∀ᶠ n in atTop,
        inner ℝ ν (qn n) ≤ hamiltonIveyConvexMatrixRegionSupportEuclidean K (τn n) ν := by
      filter_upwards [hmem] with n hn
      have hfs : ν ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K (τn n)) := by
        rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hn.1.1]
        exact Or.inl hneg
      exact (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le
        hK hn.1.1 (qn n)).mp hn.2 ν hfs
    have hlim : Tendsto (fun n : ℕ =>
        hamiltonIveyConvexMatrixRegionSupportEuclidean K (τn n) ν - inner ℝ ν (qn n))
        atTop (𝓝 (hamiltonIveyConvexMatrixRegionSupportEuclidean K τ₀ ν - inner ℝ ν q)) :=
      hsuppT.sub hinnerT
    have hnonneg : ∀ᶠ n in atTop,
        (0 : ℝ) ≤ hamiltonIveyConvexMatrixRegionSupportEuclidean K (τn n) ν - inner ℝ ν (qn n) := by
      filter_upwards [hle] with n hn
      linarith
    have hge : (0 : ℝ) ≤ hamiltonIveyConvexMatrixRegionSupportEuclidean K τ₀ ν - inner ℝ ν q :=
      ge_of_tendsto hlim hnonneg
    linarith
  · have hsupp0 : ∀ τ : ℝ, hamiltonIveyConvexMatrixRegionSupportEuclidean K τ ν = 0 := by
      intro τ
      unfold hamiltonIveyConvexMatrixRegionSupportEuclidean
      have hν₁ : (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues₀ 0 = 0 := by
        have hze : (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues = 0 := by
          exact (Matrix.IsHermitian.eigenvalues_eq_zero_iff
            (hA := euclideanMatrixSymmetrization_isHermitian ν)).mpr hzero
        let e : Fin 3 ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin 3)
        have h0 : (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues (e 0) = 0 := congrFun hze (e 0)
        have hrel : (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues (e 0) =
            (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues₀ 0 := by
          change (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues₀
              ((Fintype.equivOfCardEq (Fintype.card_fin 3)).symm (e 0)) =
              (euclideanMatrixSymmetrization_isHermitian ν).eigenvalues₀ 0
          congr
          exact Equiv.symm_apply_apply e 0
        rwa [hrel] at h0
      rw [hν₁]
      simp
    have hinnerT : Tendsto (fun n : ℕ => inner ℝ ν (qn n)) atTop (𝓝 (inner ℝ ν q)) := by
      have hc : ContinuousAt
          (fun x : EuclideanSpace ℝ (Fin 3 × Fin 3) => inner ℝ ν x) q :=
        (continuous_const.inner continuous_id).continuousAt
      rw [show (fun n : ℕ => inner ℝ ν (qn n)) =
          (fun x : EuclideanSpace ℝ (Fin 3 × Fin 3) => inner ℝ ν x) ∘ qn by
        funext n
        rfl]
      exact hc.tendsto.comp hqn
    have hle : ∀ᶠ n in atTop, inner ℝ ν (qn n) ≤ 0 := by
      filter_upwards [hmem] with n hn
      have hfs : ν ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K (τn n)) := by
        rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hn.1.1]
        exact Or.inr hzero
      have hqnle := (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le
        hK hn.1.1 (qn n)).mp hn.2 ν hfs
      rwa [hsupp0 (τn n)] at hqnle
    have hlim : Tendsto (fun n : ℕ => -inner ℝ ν (qn n)) atTop (𝓝 (-inner ℝ ν q)) :=
      hinnerT.neg
    have hnonneg : ∀ᶠ n in atTop, (0 : ℝ) ≤ -inner ℝ ν (qn n) := by
      filter_upwards [hle] with n hn
      linarith
    have hge : (0 : ℝ) ≤ -inner ℝ ν q := ge_of_tendsto hlim hnonneg
    have hle0 : inner ℝ ν q ≤ 0 := by linarith
    rw [hsupp0 τ₀]
    exact hle0

theorem hamiltonIveyRegion_approx
    {K T : ℝ} (hK : 0 < K) :
    ∀ τ₀ : ℝ, τ₀ ∈ Set.Icc 0 T → ∀ q : EuclideanSpace ℝ (Fin 3 × Fin 3),
      q ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ₀ → ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ τ : ℝ, τ ∈ Set.Icc 0 T → |τ - τ₀| < δ →
          ∃ q' : EuclideanSpace ℝ (Fin 3 × Fin 3),
            q' ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ ∧ dist q' q < ε := by
  classical
  intro τ₀ hτ₀ q hqC ε hε
  let A : Matrix (Fin 3) (Fin 3) ℝ := euclideanToMatrix q
  have hA : A.IsHermitian := by
    have hmem : A ∈ hamiltonIveyConvexMatrixRegion K τ₀ := by
      rwa [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff] at hqC
    rw [hamiltonIveyConvexMatrixRegion] at hmem
    exact hmem.1
  let X : ℝ := max (-(hA.eigenvalues₀ 2)) 0
  let s : ℝ := A.trace
  have hXge : 0 ≤ X := by
    dsimp [X]
    exact le_max_right _ _
  have hbar : hamiltonIveyConvexBarrier K τ₀ X ≤ s := by
    have hmem : A ∈ hamiltonIveyConvexMatrixRegion K τ₀ := by
      rwa [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff] at hqC
    rw [hamiltonIveyConvexMatrixRegion] at hmem
    have hX' : max (-minimumRayleighQuotient3 A) 0 = X := by
      rw [minimumRayleighQuotient3_eq_min_eigenvalue hA]
    have hb := hmem.2
    rw [hX'] at hb
    simpa [s] using hb
  have hBslice : ContinuousOn (fun τ : ℝ => hamiltonIveyConvexBarrier K τ X) (Set.Icc 0 T) := by
    have hfull := continuousOn_hamiltonIveyConvexBarrier_time_nonneg (K := K) (T := T) hK
    have hmap : ContinuousOn (fun τ : ℝ => (τ, X)) (Set.Icc 0 T) := by fun_prop
    have hsub : Set.MapsTo (fun τ : ℝ => (τ, X)) (Set.Icc 0 T)
        (Set.Icc 0 T ×ˢ Set.Ici 0) := by
      intro τ hτ
      exact ⟨hτ, hXge⟩
    exact (hfull.comp hmap hsub :)
  let C₀ : ℝ := 9
  have hεC : 0 < ε / C₀ := by positivity
  have hc0 := hBslice.continuousWithinAt hτ₀
  rw [Metric.continuousWithinAt_iff] at hc0
  rcases hc0 (ε / C₀) hεC with ⟨δ₀, hδ₀pos, hδ₀⟩
  refine ⟨δ₀, hδ₀pos, ?_⟩
  intro τ hτ hτδ
  rcases hermitian_orthogonal_diagonalization hA with ⟨O, hO₁, hO₂⟩
  have hOtO : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hO₁
  let lam : Fin 3 → ℝ := hA.eigenvalues₀
  have hlamanti : Antitone lam := by
    dsimp [lam]
    exact hA.eigenvalues₀_antitone
  let c : ℝ := max (hamiltonIveyConvexBarrier K τ X - s) 0
  let d : Fin 3 → ℝ := ![lam 0 + c, lam 1 + c, lam 2]
  let A' : Matrix (Fin 3) (Fin 3) ℝ := O * Matrix.diagonal d * O.transpose
  let q' : EuclideanSpace ℝ (Fin 3 × Fin 3) := matrixToEuclidean A'
  have hcge : 0 ≤ c := by
    dsimp [c]
    exact le_max_right _ _
  have hdanti : Antitone d := by
    intro i j hij
    dsimp [d]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · have h₁ := hlamanti (by decide : (0 : Fin 3) ≤ 1)
      linarith
    · have h₁ := hlamanti (by decide : (0 : Fin 3) ≤ 2)
      linarith
    · have h₁ := hlamanti (by decide : (1 : Fin 3) ≤ 2)
      linarith
  have hBle : hamiltonIveyConvexBarrier K τ X ≤ s + 2 * c := by
    have h1 : hamiltonIveyConvexBarrier K τ X - s ≤ c := by
      dsimp [c]
      exact le_max_left _ _
    have h1' : hamiltonIveyConvexBarrier K τ X ≤ s + c := by
      have h := sub_le_iff_le_add.mp h1
      simpa [add_comm] using h
    calc
      hamiltonIveyConvexBarrier K τ X ≤ s + c := h1'
      _ ≤ s + 2 * c := by
            have hc2 : c ≤ 2 * c := by
              calc c = 1 * c := (one_mul c).symm
              _ ≤ 2 * c := mul_le_mul_of_nonneg_right (by norm_num) hcge
            exact add_le_add le_rfl hc2
  have hD : Matrix.diagonal d ∈ hamiltonIveyConvexMatrixRegion K τ := by
    rw [hamiltonIveyConvexMatrixRegion]
    refine ⟨Matrix.isHermitian_diagonal d, ?_⟩
    · have hd_eig : (Matrix.isHermitian_diagonal d).eigenvalues₀ = d :=
        diagonal_eigenvalues₀_eq_of_antitone d hdanti
      have hd_min : minimumRayleighQuotient3 (Matrix.diagonal d) = d 2 := by
        rw [minimumRayleighQuotient3_eq_min_eigenvalue (Matrix.isHermitian_diagonal d), hd_eig]
        rfl
      have hX' : max (-(d 2)) 0 = X := by
        have hd2 : d 2 = lam 2 := by
          dsimp [d]
        rw [hd2]
        rfl
      rw [hd_min, hX']
      have ht : (Matrix.diagonal d).trace = s + 2 * c := by
        have htr : A.trace = lam 0 + lam 1 + lam 2 := by
          have htrace : A.trace = ∑ i : Fin 3, hA.eigenvalues i :=
            Matrix.IsHermitian.trace_eq_sum_eigenvalues hA
          have hperm : (∑ i : Fin 3, hA.eigenvalues i) = ∑ j : Fin 3, lam j := by
            let e : Fin 3 ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin 3)
            have hstep : (∑ i : Fin 3, hA.eigenvalues i) =
                ∑ i : Fin 3, lam (e.symm i) := by
              simp [Matrix.IsHermitian.eigenvalues, e, lam]
              rfl
            rw [hstep]
            refine Finset.sum_bij (fun i _hi => e.symm i) (fun a ha => by simp) ?inj ?surj ?h
            · intro a₁ ha₁ a₂ ha₂ h
              exact e.symm.injective h
            · intro b hb
              refine ⟨e b, by simp, ?_⟩
              simp
            · intro a ha
              rfl
          rw [htrace, hperm]
          rw [Fin.sum_univ_three]
        rw [Matrix.trace_diagonal]
        dsimp [d, s, lam]
        have htr' : A.trace = lam 0 + lam 1 + lam 2 := htr
        have hsum : (∑ i : Fin 3, (![lam 0 + c, lam 1 + c, lam 2] : Fin 3 → ℝ) i) =
            (lam 0 + lam 1 + lam 2) + 2 * c := by
          simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          ring
        rw [htr']
        simpa using hsum
      rw [ht]
      exact hBle
  have hQtA'Q : O.transpose * A' * O = Matrix.diagonal d := by
    dsimp [A']
    rw [show O.transpose * (O * Matrix.diagonal d * O.transpose) * O =
        (O.transpose * O) * Matrix.diagonal d * (O.transpose * O) by
      repeat rw [Matrix.mul_assoc]]
    rw [hOtO]
    simp
  have hA' : A' ∈ hamiltonIveyConvexMatrixRegion K τ := by
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj (Q := O) hOtO hO₁).2 (by
      rwa [hQtA'Q])
  have hq'C : q' ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ := by
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    simpa [q', A'] using hA'
  have hAeq : A = O * Matrix.diagonal lam * O.transpose := by
    calc
      A = O * (O.transpose * A * O) * O.transpose := by
            rw [show O * (O.transpose * A * O) * O.transpose =
                (O * O.transpose) * A * (O * O.transpose) by
              repeat rw [Matrix.mul_assoc]]
            rw [hO₁]
            simp
      _ = O * Matrix.diagonal lam * O.transpose := by
            rw [hO₂]
            rfl
  have hsub : A' - A = O * (Matrix.diagonal d - Matrix.diagonal lam) * O.transpose := by
    rw [hAeq]
    dsimp [A']
    rw [← Matrix.sub_mul (O * Matrix.diagonal d) (O * Matrix.diagonal lam) O.transpose]
    rw [← Matrix.mul_sub O (Matrix.diagonal d) (Matrix.diagonal lam)]
  have hO₂sq : ‖O‖ ^ 2 = (3 : ℝ) := by
    rw [Matrix.frobenius_norm_def, sq]
    rw [← Real.sqrt_eq_rpow]
    have hS : 0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, ‖O i j‖ ^ (2 : ℝ)) := by
      exact Finset.sum_nonneg (fun i hi => by positivity)
    rw [← sq]
    rw [Real.sq_sqrt hS]
    have hsum : (∑ i : Fin 3, ∑ j : Fin 3, ‖O i j‖ ^ (2 : ℝ)) =
        (∑ i : Fin 3, (O * O.transpose) i i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      calc
        (∑ j : Fin 3, ‖O i j‖ ^ (2 : ℝ)) = ∑ j : Fin 3, O i j * O i j := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [Real.norm_eq_abs, pow_two]
        _ = ∑ j : Fin 3, O i j * (O.transpose j i) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              rfl
        _ = (O * O.transpose) i i := (Matrix.mul_apply (M := O) (N := O.transpose)
              (k := i) (i := i)).symm
    have ht : (∑ i : Fin 3, (O * O.transpose) i i) = (3 : ℝ) := by
      rw [hO₁]
      simp
    rw [hsum, ht]
  have hOle : ‖O‖ ≤ 2 := by
    nlinarith [hO₂sq, norm_nonneg O]
  have hOtle : ‖O.transpose‖ ≤ 2 := by
    rw [Matrix.frobenius_norm_transpose]
    exact hOle
  have hd_norm : ‖Matrix.diagonal d - Matrix.diagonal lam‖ ≤ 2 * c := by
    rw [Matrix.diagonal_sub]
    have hD : d - lam = ![c, c, 0] := by
      funext i
      fin_cases i <;> simp [d]
    change ‖Matrix.diagonal (d - lam)‖ ≤ 2 * c
    rw [hD]
    have hf := Matrix.frobenius_norm_diagonal (v := (![c, c, 0] : Fin 3 → ℝ))
    rw [hf]
    have hsum : (∑ i : Fin 3, ‖(![c, c, 0] : Fin 3 → ℝ) i‖ ^ 2) = 2 * c ^ 2 := by
      rw [Fin.sum_univ_three]
      simp [sq_abs, Real.norm_eq_abs]
      ring
    have hnorm : ‖WithLp.toLp 2 (![c, c, 0] : Fin 3 → ℝ)‖ =
        Real.sqrt (2 * c ^ 2) := by
      rw [PiLp.norm_eq_of_L2]
      rw [show (∑ i : Fin 3, ‖(WithLp.toLp 2 (![c, c, 0] : Fin 3 → ℝ)).ofLp i‖ ^ 2) =
          (∑ i : Fin 3, ‖(![c, c, 0] : Fin 3 → ℝ) i‖ ^ 2) by
        simp]
      rw [hsum, Real.sqrt_eq_rpow]
    rw [hnorm]
    have h₁ : Real.sqrt (2 * c ^ 2) ≤ Real.sqrt ((2 * c) ^ 2) :=
      (Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ (2 * c) ^ 2)).2 (by nlinarith)
    rwa [Real.sqrt_sq (by positivity : 0 ≤ 2 * c)] at h₁
  have hnorm : ‖A' - A‖ ≤ 9 * c := by
    rw [hsub]
    calc
      ‖O * (Matrix.diagonal d - Matrix.diagonal lam) * O.transpose‖
          ≤ ‖O * (Matrix.diagonal d - Matrix.diagonal lam)‖ * ‖O.transpose‖ :=
            Matrix.frobenius_norm_mul (O * (Matrix.diagonal d - Matrix.diagonal lam)) O.transpose
      _ ≤ (‖O‖ * ‖Matrix.diagonal d - Matrix.diagonal lam‖) * ‖O.transpose‖ := by
            exact mul_le_mul_of_nonneg_right
              (Matrix.frobenius_norm_mul O (Matrix.diagonal d - Matrix.diagonal lam)) (norm_nonneg _)
      _ ≤ (2 * (2 * c)) * 2 := by
            exact mul_le_mul (mul_le_mul hOle hd_norm (norm_nonneg _) (by positivity))
              hOtle (by positivity) (by positivity)
      _ ≤ 9 * c := by nlinarith
  have hdist : dist q' q ≤ 9 * c := by
    rw [dist_eq_norm]
    have hqA : q = matrixToEuclidean A := by
      dsimp [A]
      exact (matrixToEuclidean_euclideanToMatrix q).symm
    have hq' : q' - q = matrixToEuclidean (A' - A) := by
      rw [hqA]
      dsimp [q']
      rw [matrixToEuclidean_sub]
    rw [hq']
    rw [matrixToEuclidean_norm]
    exact hnorm
  have hc_le : c ≤ |hamiltonIveyConvexBarrier K τ X - hamiltonIveyConvexBarrier K τ₀ X| := by
    dsimp [c]
    by_cases h : hamiltonIveyConvexBarrier K τ X ≤ s
    · have h' : hamiltonIveyConvexBarrier K τ X - s ≤ 0 := by linarith
      rw [max_eq_right h']
      exact abs_nonneg _
    · have h' : s < hamiltonIveyConvexBarrier K τ X := lt_of_not_ge h
      have h'' : 0 ≤ hamiltonIveyConvexBarrier K τ X - s := by linarith
      have hmax : max (hamiltonIveyConvexBarrier K τ X - s) 0 =
          hamiltonIveyConvexBarrier K τ X - s := max_eq_left h''
      rw [hmax]
      have h₁ : hamiltonIveyConvexBarrier K τ X - s ≤
          hamiltonIveyConvexBarrier K τ X - hamiltonIveyConvexBarrier K τ₀ X := by linarith
      exact le_trans h₁ (le_abs_self _)
  have hδ : |hamiltonIveyConvexBarrier K τ X - hamiltonIveyConvexBarrier K τ₀ X| < ε / C₀ := by
    have hd := hδ₀ (x := τ) hτ (by simpa [Real.dist_eq, abs_sub_comm] using hτδ)
    simpa [Real.dist_eq, abs_sub_comm] using hd
  have hclt : c < ε / C₀ := lt_of_le_of_lt hc_le hδ
  have hdlt : dist q' q < ε := by
    have h₁ : dist q' q ≤ 9 * c := hdist
    have h₂ : 9 * c < ε := by
      have hc' : c < ε / 9 := by simpa [C₀] using hclt
      nlinarith
    exact lt_of_le_of_lt h₁ h₂
  exact ⟨q', hq'C, hdlt⟩

theorem continuousOn_infDist_hamiltonIveyRegion
    {K T : ℝ} (hK : 0 < K) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3 × Fin 3) =>
      Metric.infDist q.2 (hamiltonIveyConvexMatrixRegionEuclidean K q.1))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)))) :=
  continuousOn_infDist_of_seqClosedGraph_of_approx (a := 0) (b := T)
    (C := fun τ => hamiltonIveyConvexMatrixRegionEuclidean K τ)
    (hCne := fun _ hτ => nonempty_hamiltonIveyConvexMatrixRegionEuclidean hK hτ.1)
    (hgraph := hamiltonIveyRegion_seqClosedGraph hK)
    (happrox := hamiltonIveyRegion_approx hK)

theorem continuousOn_infDist_hamiltonIveyRegion_comp_shift
    {M : Type*} [TopologicalSpace M]
    {t0 T K : ℝ} (hK : 0 < K)
    (A : ℝ → M → EuclideanSpace ℝ (Fin 3 × Fin 3))
    (hjoint : ContinuousOn
      (fun q : Real × M => A q.1 q.2)
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M))) :
    ContinuousOn
      (fun q : Real × M => Metric.infDist (A q.1 q.2)
        (hamiltonIveyConvexMatrixRegionEuclidean K (q.1 - t0)))
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M)) := by
  have hg : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 3 × Fin 3) =>
      Metric.infDist q.2 (hamiltonIveyConvexMatrixRegionEuclidean K q.1))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)))) :=
    continuousOn_infDist_hamiltonIveyRegion hK
  have hh : ContinuousOn
      (fun q : ℝ × M => (q.1 - t0, A q.1 q.2))
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M)) := by
    have hfst : ContinuousOn (fun q : ℝ × M => q.1 - t0)
        (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M)) := by fun_prop
    exact hfst.prodMk hjoint
  have hmaps : Set.MapsTo
      (fun q : ℝ × M => (q.1 - t0, A q.1 q.2))
      (Set.Icc t0 (t0 + T) ×ˢ (Set.univ : Set M))
      (Set.Icc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)))) := by
    intro q hq
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, trivial⟩
  refine (hg.comp hh hmaps).congr ?_
  intro q hq
  rfl

theorem infDist_matrixToEuclidean_orthogonal_conj
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ)
    (A O : Matrix (Fin 3) (Fin 3) ℝ) (hOorth : O * O.transpose = 1) :
    Metric.infDist (matrixToEuclidean A) (hamiltonIveyConvexMatrixRegionEuclidean K τ) =
    Metric.infDist (matrixToEuclidean (O.transpose * A * O)) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let T : EuclideanSpace ℝ (Fin 3 × Fin 3) → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun v => matrixToEuclidean (O.transpose * euclideanToMatrix v * O)
  let U : EuclideanSpace ℝ (Fin 3 × Fin 3) → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun v => matrixToEuclidean (O * euclideanToMatrix v * O.transpose)
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) := hamiltonIveyConvexMatrixRegionEuclidean K τ
  have hOorth2 : O.transpose * O = 1 := matrixTransposeMul_orthogonal O hOorth
  have hT_inner : ∀ v w, inner ℝ (T v) (T w) = inner ℝ v w := by
    intro v w
    have h := inner_matrixToEuclidean_orthogonal_conj (euclideanToMatrix v) (euclideanToMatrix w) O hOorth
    simpa [T, matrixToEuclidean_euclideanToMatrix] using h.symm
  have hU_inner : ∀ v w, inner ℝ (U v) (U w) = inner ℝ v w := by
    intro v w
    have h := inner_matrixToEuclidean_orthogonal_conj (euclideanToMatrix v) (euclideanToMatrix w) O.transpose hOorth2
    simpa [U, matrixToEuclidean_euclideanToMatrix] using h.symm
  have hT_sub : ∀ v, v ∈ S → T v ∈ S := by
    intro v hv
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    change euclideanToMatrix (matrixToEuclidean (O.transpose * euclideanToMatrix v * O)) ∈
      hamiltonIveyConvexMatrixRegion K τ
    rw [euclideanToMatrix_matrixToEuclidean]
    have hvmat : euclideanToMatrix v ∈ hamiltonIveyConvexMatrixRegion K τ :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ v).1 hv
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj (K := K) (τ := τ)
      (A := euclideanToMatrix v) (Q := O) hOorth2 hOorth).1 hvmat
  have hU_sub : ∀ v, v ∈ S → U v ∈ S := by
    intro v hv
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
    change euclideanToMatrix (matrixToEuclidean (O * euclideanToMatrix v * O.transpose)) ∈
      hamiltonIveyConvexMatrixRegion K τ
    rw [euclideanToMatrix_matrixToEuclidean]
    have hvmat : euclideanToMatrix v ∈ hamiltonIveyConvexMatrixRegion K τ :=
      (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ v).1 hv
    exact (hamiltonIveyConvexMatrixRegion_orthogonal_conj (K := K) (τ := τ)
      (A := euclideanToMatrix v) (Q := O.transpose) hOorth hOorth2).1 hvmat
  have hTU : ∀ v, T (U v) = v := by
    intro v
    dsimp [T, U]
    rw [euclideanToMatrix_matrixToEuclidean]
    have hmm : O.transpose * (O * euclideanToMatrix v * O.transpose) * O = euclideanToMatrix v := by
      rw [show O.transpose * (O * euclideanToMatrix v * O.transpose) * O =
          (O.transpose * O) * euclideanToMatrix v * (O.transpose * O) by
        repeat rw [Matrix.mul_assoc]]
      rw [hOorth2]
      simp
    rw [hmm]
    exact matrixToEuclidean_euclideanToMatrix v
  have hnormT : ∀ u, ‖T u‖ = ‖u‖ := by
    intro u
    have hsq : ‖T u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) (T u), norm_sq_eq_re_inner (𝕜 := ℝ) u]
      simpa using (hT_inner u u)
    have h := (sq_eq_sq_iff_abs_eq_abs (‖T u‖) (‖u‖)).mp hsq
    rw [abs_of_nonneg (norm_nonneg (T u)), abs_of_nonneg (norm_nonneg u)] at h
    exact h
  have hdistT : ∀ v w, dist (T v) (T w) = dist v w := by
    intro v w
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖T v - T w‖ ^ 2 = ‖v - w‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℝ) (T v - T w), norm_sq_eq_re_inner (𝕜 := ℝ) (v - w)]
      calc
        inner ℝ (T v - T w) (T v - T w)
            = inner ℝ (T v) (T v) - inner ℝ (T v) (T w) - inner ℝ (T w) (T v) + inner ℝ (T w) (T w) := by
              rw [inner_sub_left (T v) (T w) (T v - T w)]
              rw [inner_sub_right (T v) (T v) (T w)]
              rw [inner_sub_right (T w) (T v) (T w)]
              ring
        _ = inner ℝ v v - inner ℝ v w - inner ℝ w v + inner ℝ w w := by
              rw [hT_inner v v, hT_inner v w, hT_inner w v, hT_inner w w]
        _ = inner ℝ (v - w) (v - w) := by
              rw [inner_sub_left v w (v - w)]
              rw [inner_sub_right v v w]
              rw [inner_sub_right w v w]
              ring
    have h := (sq_eq_sq_iff_abs_eq_abs (‖T v - T w‖) (‖v - w‖)).mp hsq
    rw [abs_of_nonneg (norm_nonneg (T v - T w)), abs_of_nonneg (norm_nonneg (v - w))] at h
    exact h
  have hne : S.Nonempty := nonempty_hamiltonIveyConvexMatrixRegionEuclidean hK hτ
  have hle1 : Metric.infDist (T (matrixToEuclidean A)) S ≤ Metric.infDist (matrixToEuclidean A) S := by
    apply (Metric.le_infDist hne).mpr
    intro y hy
    have hyT : T y ∈ S := hT_sub y hy
    have h1 : Metric.infDist (T (matrixToEuclidean A)) S ≤ dist (T (matrixToEuclidean A)) (T y) :=
      Metric.infDist_le_dist_of_mem hyT
    calc
      Metric.infDist (T (matrixToEuclidean A)) S ≤ dist (T (matrixToEuclidean A)) (T y) := h1
      _ = dist (matrixToEuclidean A) y := hdistT (matrixToEuclidean A) y
  have hle2 : Metric.infDist (matrixToEuclidean A) S ≤ Metric.infDist (T (matrixToEuclidean A)) S := by
    apply (Metric.le_infDist hne).mpr
    intro y hy
    have hyU : U y ∈ S := hU_sub y hy
    have h1 : Metric.infDist (matrixToEuclidean A) S ≤ dist (matrixToEuclidean A) (U y) :=
      Metric.infDist_le_dist_of_mem hyU
    have h2 : dist (matrixToEuclidean A) (U y) = dist (T (matrixToEuclidean A)) y := by
      have hd := hdistT (matrixToEuclidean A) (U y)
      rw [hTU y] at hd
      exact hd.symm
    calc
      Metric.infDist (matrixToEuclidean A) S ≤ dist (matrixToEuclidean A) (U y) := h1
      _ = dist (T (matrixToEuclidean A)) y := h2
  simpa [T, S, euclideanToMatrix_matrixToEuclidean] using le_antisymm hle2 hle1

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/RegionDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/FiberRegion.lean ======
section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open Bundle Set
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.Analysis.InnerProductSpace
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]

def fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {A | ∃ h : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
    curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, h⟩ ∈ hamiltonIveyConvexMatrixRegion K τ}

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem mem_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (A : Tensor04At (I := I) (M := M) x) :
    A ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∃ h : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
        curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, h⟩ ∈
          hamiltonIveyConvexMatrixRegion K τ := by
  rfl

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_eq_inter_preimage_euclidean
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) :
    fiberHamiltonIveyRegion basisAt K τ x =
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x :
          Set (Tensor04At (I := I) (M := M) x)) ∩
        (fun A : Tensor04At (I := I) (M := M) x =>
          matrixToEuclidean
            (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)) ⁻¹'
          hamiltonIveyConvexMatrixRegionEuclidean K τ := by
  ext A
  rw [Set.mem_inter_iff, Set.mem_preimage, mem_fiberHamiltonIveyRegion]
  constructor
  · rintro ⟨hA, hmat⟩
    refine ⟨hA, ?_⟩
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff,
      euclideanToMatrix_matrixToEuclidean,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
        (I := I) (basisAt x)
          (⟨A, hA⟩ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)]
    exact hmat
  · rintro ⟨hA, hmat⟩
    refine ⟨hA, ?_⟩
    rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff,
      euclideanToMatrix_matrixToEuclidean,
      tensor04CurvatureOperatorMatrixAt_eq_curvatureOperatorMatrixAt
        (I := I) (basisAt x)
          (⟨A, hA⟩ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)] at hmat
    exact hmat

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem convex_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    Convex ℝ (fiberHamiltonIveyRegion basisAt K τ x) := by
  let f : Tensor04At (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A =>
        matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)
      map_add' := by
        intro A B
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt]
      map_smul' := by
        intro c A
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt] }
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  exact (Submodule.convex
    (algebraicCurvatureTensorSubmodule (I := I) (M := M) x)).inter
      (Convex.linear_preimage
        (convex_hamiltonIveyConvexMatrixRegionEuclidean hK hτ) f)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem zero_mem_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    (0 : Tensor04At (I := I) (M := M) x) ∈
      fiberHamiltonIveyRegion basisAt K τ x := by
  refine (mem_fiberHamiltonIveyRegion basisAt K τ x 0).2 ⟨by simp, ?_⟩
  change curvatureOperatorMatrixAt (I := I) x (basisAt x)
      (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
    hamiltonIveyConvexMatrixRegion K τ
  have hzero : curvatureOperatorMatrixAt (I := I) x (basisAt x)
      (0 : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) = 0 := by
    ext i j
    change (0 : Tensor04At (I := I) (M := M) x) _ = 0
    exact Tensor0SSpace.zero_apply 4 x _
  rw [hzero]
  exact zero_mem_hamiltonIveyConvexMatrixRegion hK hτ

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem nonempty_fiberHamiltonIveyRegion
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M) :
    (fiberHamiltonIveyRegion basisAt K τ x).Nonempty := by
  exact ⟨0, zero_mem_fiberHamiltonIveyRegion basisAt hK hτ x⟩

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem isClosed_fiberHamiltonIveyRegion
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (x : M) :
    @IsClosed (Tensor04At (I := I) (M := M) x)
      (@InnerProductSpace.Core.toNormedAddCommGroup ℝ
        (Tensor04At (I := I) (M := M) x) _ _ _
          (tensor0SMetricData (I := I) g x 4).toCore).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fiberHamiltonIveyRegion basisAt K τ x) := by
  let metricNorm : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ
      (Tensor04At (I := I) (M := M) x) _ _ _
        (tensor0SMetricData (I := I) g x 4).toCore
  let metricTopology : TopologicalSpace (Tensor04At (I := I) (M := M) x) :=
    metricNorm.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let L : Tensor04At (I := I) (M := M) x →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    { toFun := fun A =>
        matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A)
      map_add' := by
        intro A B
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt]
      map_smul' := by
        intro c A
        ext ij
        simp [matrixToEuclidean, tensor04CurvatureOperatorMatrixAt] }
  have hAlgebraic : @IsClosed (Tensor04At (I := I) (M := M) x) metricTopology
      (algebraicCurvatureTensorSubmodule (I := I) (M := M) x :
        Set (Tensor04At (I := I) (M := M) x)) := by
    let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) := metricNorm
    let _ : NormedSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      InnerProductSpace.Core.toNormedSpace
    let _ : IsBoundedSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    let _ : ContinuousSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    exact @Submodule.closed_of_finiteDimensional ℝ
      (Tensor04At (I := I) (M := M) x) inferInstance inferInstance inferInstance
        metricTopology inferInstance inferInstance inferInstance inferInstance
          (algebraicCurvatureTensorSubmodule (I := I) (M := M) x) inferInstance
  have hL : @Continuous (Tensor04At (I := I) (M := M) x)
      (EuclideanSpace ℝ (Fin 3 × Fin 3)) metricTopology inferInstance L := by
    let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) := metricNorm
    let _ : NormedSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      InnerProductSpace.Core.toNormedSpace
    let _ : IsBoundedSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    let _ : ContinuousSMul ℝ (Tensor04At (I := I) (M := M) x) := inferInstance
    exact @LinearMap.continuous_of_finiteDimensional ℝ inferInstance
      (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance metricTopology inferInstance inferInstance
      (EuclideanSpace ℝ (Fin 3 × Fin 3))
      inferInstance inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance L
  rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
  exact hAlgebraic.inter
    ((isClosed_hamiltonIveyConvexMatrixRegionEuclidean hK).preimage hL)

def fiberHamiltonIveyNormalDirections
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (x : M) : Set (Tensor04At (I := I) (M := M) x) :=
  {ν | ∃ h : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
    (euclideanMatrixSymmetrization_isHermitian (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩))).eigenvalues₀ 0 < 0 ∨
      euclideanMatrixSymmetrization (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩)) = 0}

noncomputable def fiberHamiltonIveySupport
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) (ν : Tensor04At (I := I) (M := M) x) : ℝ := by
  classical
  exact if h : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x then
    4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
      (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩))
  else 0

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner0S_algebraic_eq_four_inner_matrixToEuclidean
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    (A B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    inner0S (I := I) g x 4 (A : Tensor04At (I := I) (M := M) x)
        (B : Tensor04At (I := I) (M := M) x) =
      4 * inner ℝ (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis B))
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis A)) := by
  have h4 := inner0S_algebraic_eq_four_mul_operatorInner g x basis horth A B
  rw [h4]
  congr 1
  rw [inner_matrixToEuclidean]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p hp
  apply Finset.sum_congr rfl; intro q hq
  change curvatureOperatorMatrixAt (I := I) x basis A p q * curvatureOperatorMatrixAt (I := I) x basis B p q =
    curvatureOperatorMatrixAt (I := I) x basis B p q * curvatureOperatorMatrixAt (I := I) x basis A p q
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanMatrixSymmetrization_isSymm (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    (euclideanMatrixSymmetrization v).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  simp [euclideanMatrixSymmetrization, Matrix.transpose_apply]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma isSymm_of_isHermitian_real {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  have h := congrFun (congrFun hA i) j
  simpa [Matrix.conjTranspose, Matrix.transpose_apply] using h

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanToMatrix_isHermitian_of_mem_hamiltonIveyConvexMatrixRegionEuclidean
    {K τ : ℝ} {c : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hc : c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ) :
    (euclideanToMatrix c).IsHermitian := by
  have hcm : euclideanToMatrix c ∈ hamiltonIveyConvexMatrixRegion K τ :=
    (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ c).mp hc
  rw [hamiltonIveyConvexMatrixRegion] at hcm
  exact hcm.1

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean
    {K τ : ℝ} {c : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hc : c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ) :
    (euclideanToMatrix c).IsSymm :=
  isSymm_of_isHermitian_real (euclideanToMatrix_isHermitian_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean
    {K τ : ℝ} {w : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (c : EuclideanSpace ℝ (Fin 3 × Fin 3))
    (hc : c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ) :
    inner ℝ w c = inner ℝ (matrixToEuclidean (euclideanMatrixSymmetrization w)) c := by
  have hcherm := euclideanToMatrix_isHermitian_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc
  have h := inner_matrixToEuclidean_symm w (euclideanToMatrix c) hcherm
  simpa [matrixToEuclidean_euclideanToMatrix] using h

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma euclideanMatrixSymmetrization_euclideanMatrixSymmetrization_matrixToEuclidean
    (v : EuclideanSpace ℝ (Fin 3 × Fin 3)) :
    euclideanMatrixSymmetrization (matrixToEuclidean (euclideanMatrixSymmetrization v)) = euclideanMatrixSymmetrization v := by
  unfold euclideanMatrixSymmetrization
  rw [euclideanToMatrix_matrixToEuclidean]
  ext i j
  simp [Matrix.transpose_apply]
  ring

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma finiteSupportDirections_of_euclideanMatrixSymmetrization_eq
    {K τ : ℝ} {v w : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hv : v ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ))
    (h : euclideanMatrixSymmetrization v = euclideanMatrixSymmetrization w) :
    w ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  unfold finiteSupportDirections
  rcases hv with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro x ⟨c, hc, rfl⟩
  calc
    inner ℝ w c = inner ℝ v c := by
      rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := w) c hc]
      rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := v) c hc]
      rw [← h]
    _ ≤ B := hB ⟨c, hc, rfl⟩

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_of_euclideanMatrixSymmetrization_eq
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ)
    {v w : EuclideanSpace ℝ (Fin 3 × Fin 3)}
    (hv : v ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ))
    (h : euclideanMatrixSymmetrization v = euclideanMatrixSymmetrization w) :
    hamiltonIveyConvexMatrixRegionSupportEuclidean K τ v =
      hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w := by
  have hw : w ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) :=
    finiteSupportDirections_of_euclideanMatrixSymmetrization_eq hv h
  have h1 := hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction_of_finiteSupportDirections
    hK hτ v hv
  have h2 := hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction_of_finiteSupportDirections
    hK hτ w hw
  rw [h1, h2]
  unfold supportFunction
  apply congrArg sSup
  ext x
  constructor <;> rintro ⟨c, hc, rfl⟩ <;> refine ⟨c, hc, ?_⟩
  · rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := v) c hc]
    rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := w) c hc]
    rw [h]
  · rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := w) c hc]
    rw [inner_eq_symm_inner_of_mem_hamiltonIveyConvexMatrixRegionEuclidean (w := v) c hc]
    rw [← h]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma fiberHamiltonIveySupport_eq
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (K τ : ℝ) (x : M) {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    fiberHamiltonIveySupport basisAt K τ x ν =
      4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) := by
  unfold fiberHamiltonIveySupport
  rw [dite_eq_left hν]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma fiberOperatorTensor_curvatureOperatorMatrix
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ i j : Fin 3, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    {Rmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rmat.IsSymm) :
    curvatureOperatorMatrixAt (I := I) x basis
        ⟨fiberOperatorTensor g basis Rmat, fiberOperatorTensor_mem_algebraic g basis hR⟩ = Rmat := by
  ext i j
  exact fiberOperatorTensor_apply_basis g basis horth Rmat i j

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner0S_fiberOperatorTensor_eq
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : OrthonormalBasisAt (I := I) g x basis)
    {A : Tensor04At (I := I) (M := M) x}
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {Rmat : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rmat.IsSymm) :
    inner0S (I := I) g x 4 A (fiberOperatorTensor g basis Rmat) =
      4 * inner ℝ (matrixToEuclidean Rmat)
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x basis ⟨A, hA⟩)) := by
  have h4 := inner0S_algebraic_eq_four_inner_matrixToEuclidean g x basis horth
    ⟨A, hA⟩ ⟨fiberOperatorTensor g basis Rmat, fiberOperatorTensor_mem_algebraic g basis hR⟩
  rw [h4]
  congr 1
  congr 1
  congr 1
  exact fiberOperatorTensor_curvatureOperatorMatrix g basis
    (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth i j) hR

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma sSup_mul_image
    {s : Set ℝ} (hs : BddAbove s) (hsne : s.Nonempty) :
    sSup {x : ℝ | ∃ y ∈ s, x = 4 * y} = 4 * sSup s := by
  have hLUB : IsLUB s (sSup s) := isLUB_csSup hsne hs
  have hLUB' : IsLUB {x : ℝ | ∃ y ∈ s, x = 4 * y} (4 * sSup s) := by
    constructor
    · rintro x ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (hLUB.1 hy) (by norm_num)
    · intro u hu
      have hdiv : ∀ y ∈ s, y ≤ u / 4 := by
        intro y hy
        have hy' : 4 * y ≤ u := hu ⟨y, hy, rfl⟩
        exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr hy'
      have hsup_le : sSup s ≤ u / 4 := hLUB.2 hdiv
      exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp hsup_le
  exact hLUB'.csSup_eq (by
    rcases hsne with ⟨y, hy⟩
    exact ⟨4 * y, ⟨y, hy, rfl⟩⟩)

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
private lemma inner0S_sub_right
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B C : Tensor04At (I := I) (M := M) x) :
    inner0S (I := I) g x 4 A (B - C) = inner0S (I := I) g x 4 A B - inner0S (I := I) g x 4 A C := by
  unfold inner0S MetricFiberData.inner
  exact map_sub ((tensor0SMetricData (I := I) g x 4).flat A) B C

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_mem_iff_forall_support_le
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    (A : Tensor04At (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    A ∈ fiberHamiltonIveyRegion basisAt K τ x ↔
      ∀ ν : Tensor04At (I := I) (M := M) x,
        ν ∈ fiberHamiltonIveyNormalDirections basisAt x →
          inner0S (I := I) g x 4 A ν ≤ fiberHamiltonIveySupport basisAt K τ x ν := by
  constructor
  · intro hAregion ν hν
    rcases hAregion with ⟨hAlg, hmat⟩
    rcases hν with ⟨hν, hcond⟩
    let matA := curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hAlg⟩
    let matν := curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩
    have hν' : matrixToEuclidean matν ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
      rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
      exact hcond
    have hmatA' : matrixToEuclidean matA ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
      simpa [matA, euclideanToMatrix_matrixToEuclidean] using hmat
    have hmain := (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le hK hτ (matrixToEuclidean matA)).mp
      hmatA' (matrixToEuclidean matν) hν'
    have hinner : inner0S (I := I) g x 4 A ν =
        4 * inner ℝ (matrixToEuclidean matν) (matrixToEuclidean matA) :=
      inner0S_algebraic_eq_four_inner_matrixToEuclidean g x (basisAt x) (horth0 x) ⟨A, hAlg⟩ ⟨ν, hν⟩
    have hsup : fiberHamiltonIveySupport basisAt K τ x ν =
        4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (matrixToEuclidean matν) :=
      fiberHamiltonIveySupport_eq basisAt K τ x hν
    calc
      inner0S (I := I) g x 4 A ν = 4 * inner ℝ (matrixToEuclidean matν) (matrixToEuclidean matA) := hinner
      _ ≤ 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ (matrixToEuclidean matν) := by
        nlinarith [hmain]
      _ = fiberHamiltonIveySupport basisAt K τ x ν := hsup.symm
  · intro hle
    have hmatAherm : (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩).IsHermitian :=
      curvatureOperatorMatrixAt_isHermitian x (basisAt x) ⟨A, hA⟩
    have hmatA' : matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩) ∈
        hamiltonIveyConvexMatrixRegionEuclidean K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
      refine (hamiltonIveyConvexMatrixRegionEuclidean_mem_iff_forall_support_le hK hτ
        (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩))).mpr ?_
      intro w hw
      let w' : EuclideanSpace ℝ (Fin 3 × Fin 3) := matrixToEuclidean (euclideanMatrixSymmetrization w)
      have hsymm : euclideanMatrixSymmetrization w = euclideanMatrixSymmetrization w' := by
        change euclideanMatrixSymmetrization w = euclideanMatrixSymmetrization (matrixToEuclidean (euclideanMatrixSymmetrization w))
        exact (euclideanMatrixSymmetrization_euclideanMatrixSymmetrization_matrixToEuclidean w).symm
      have hw' : w' ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) :=
        finiteSupportDirections_of_euclideanMatrixSymmetrization_eq hw hsymm
      let νT : Tensor04At (I := I) (M := M) x := fiberOperatorTensor g (basisAt x) (euclideanMatrixSymmetrization w)
      have hνTalg : νT ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        fiberOperatorTensor_mem_algebraic g (basisAt x) (euclideanMatrixSymmetrization_isSymm w)
      have hνTN : νT ∈ fiberHamiltonIveyNormalDirections basisAt x := by
        unfold fiberHamiltonIveyNormalDirections
        refine ⟨hνTalg, ?_⟩
        have hfs' : matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨νT, hνTalg⟩) ∈
            finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
          rw [show matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨νT, hνTalg⟩) = w' by
            dsimp [νT]
            rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
              (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j) (euclideanMatrixSymmetrization_isSymm w)]]
          exact hw'
        exact (mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ
          (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨νT, hνTalg⟩))).mp hfs'
      have hieq : inner0S (I := I) g x 4 A νT =
          4 * inner ℝ w' (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) := by
        have h4 := inner0S_fiberOperatorTensor_eq g (basisAt x) (horth0 x) hA (euclideanMatrixSymmetrization_isSymm w)
        rw [h4]
      have hsup' : fiberHamiltonIveySupport basisAt K τ x νT =
          4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w' := by
        rw [fiberHamiltonIveySupport_eq basisAt K τ x hνTalg]
        refine congrArg _ ?_
        rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
          (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j) (euclideanMatrixSymmetrization_isSymm w)]
      have hmain := hle νT hνTN
      rw [hieq, hsup'] at hmain
      have hwle : inner ℝ w' (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) ≤
          hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w' := by
        nlinarith
      have hsupEq : hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w' =
          hamiltonIveyConvexMatrixRegionSupportEuclidean K τ w :=
        (hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_of_euclideanMatrixSymmetrization_eq hK hτ (v := w) (w := w') hw hsymm).symm
      have hinnerEq : inner ℝ w (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) =
          inner ℝ w' (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩)) := by
        rw [inner_matrixToEuclidean_symm w (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩) hmatAherm]
      rw [hinnerEq]
      rwa [← hsupEq]
    exact ⟨hA, by
      simpa [euclideanToMatrix_matrixToEuclidean] using
        (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ
          (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨A, hA⟩))).mp hmatA'⟩

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveySupport_eq_sSup
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ fiberHamiltonIveyNormalDirections basisAt x) :
    fiberHamiltonIveySupport basisAt K τ x ν =
      sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
        q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} := by
  rcases hν with ⟨hνalg, hcond⟩
  let matν := curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hνalg⟩
  let ν' : EuclideanSpace ℝ (Fin 3 × Fin 3) := matrixToEuclidean matν
  have hν' : ν' ∈ finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
    rw [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
    exact hcond
  have hsup : fiberHamiltonIveySupport basisAt K τ x ν =
      4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ ν' := by
    rw [fiberHamiltonIveySupport_eq basisAt K τ x hνalg]
  have hEq := hamiltonIveyConvexMatrixRegionSupportEuclidean_eq_supportFunction_of_finiteSupportDirections
    hK hτ ν' hν'
  unfold supportFunction at hEq
  have hset : {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
        q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} =
      {x : ℝ | ∃ c : EuclideanSpace ℝ (Fin 3 × Fin 3),
        c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ ∧ x = 4 * inner ℝ ν' c} := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨hqalg, hqmat⟩
      let c : EuclideanSpace ℝ (Fin 3 × Fin 3) :=
        matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨q, hqalg⟩)
      refine ⟨c, ?_, ?_⟩
      · rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff]
        simpa [c, euclideanToMatrix_matrixToEuclidean] using hqmat
      · have h4 := inner0S_algebraic_eq_four_inner_matrixToEuclidean g x (basisAt x) (horth0 x)
          ⟨q, hqalg⟩ ⟨ν, hνalg⟩
        simpa [ν', c] using h4
    · rintro ⟨c, hc, rfl⟩
      let q := fiberOperatorTensor g (basisAt x) (euclideanToMatrix c)
      have hqalg : q ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        fiberOperatorTensor_mem_algebraic g (basisAt x)
          (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)
      refine ⟨q, ⟨hqalg, ?_⟩, ?_⟩
      · rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
          (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j)
          (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)]
        exact (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ c).mp hc
      · have h4 := inner0S_algebraic_eq_four_inner_matrixToEuclidean g x (basisAt x) (horth0 x)
          ⟨q, hqalg⟩ ⟨ν, hνalg⟩
        rw [h4]
        congr 1
        rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
          (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j)
          (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)]
        rw [matrixToEuclidean_euclideanToMatrix]
  calc
    fiberHamiltonIveySupport basisAt K τ x ν = 4 * hamiltonIveyConvexMatrixRegionSupportEuclidean K τ ν' := hsup
    _ = 4 * sSup {x : ℝ | ∃ c : EuclideanSpace ℝ (Fin 3 × Fin 3),
          c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ ∧ x = inner ℝ ν' c} := by
      rw [hEq]
    _ = sSup {x : ℝ | ∃ c : EuclideanSpace ℝ (Fin 3 × Fin 3),
          c ∈ hamiltonIveyConvexMatrixRegionEuclidean K τ ∧ x = 4 * inner ℝ ν' c} := by
      rw [← sSup_mul_image hν' (⟨(0 : ℝ), ⟨(0 : EuclideanSpace ℝ (Fin 3 × Fin 3)),
        ⟨zero_mem_hamiltonIveyConvexMatrixRegionEuclidean hK hτ, by simp⟩⟩⟩)]
      apply congrArg sSup
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rcases hy with ⟨c, hc, rfl⟩
        exact ⟨c, hc, rfl⟩
      · rintro ⟨c, hc, rfl⟩
        refine ⟨inner ℝ ν' c, ?_⟩
        constructor
        · exact ⟨c, hc, rfl⟩
        · rfl
    _ = sSup {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
          q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 q ν} := by
      rw [hset]

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem mem_fiberHamiltonIveyNormalDirections_iff
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {ν : Tensor04At (I := I) (M := M) x} :
    ν ∈ fiberHamiltonIveyNormalDirections basisAt x ↔
      ∃ h : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x,
        matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, h⟩) ∈
          finiteSupportDirections (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  unfold fiberHamiltonIveyNormalDirections
  constructor <;> rintro ⟨hν, hc⟩ <;> refine ⟨hν, ?_⟩
  · rwa [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
  · rwa [mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ] at hc

omit [CompleteSpace E] [IsManifold I 2 M]
  [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_normal
    (g : SmoothRiemannianMetric I M)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth0 : ∀ x : M, OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) (x : M)
    {p : Tensor04At (I := I) (M := M) x}
    {ν : Tensor04At (I := I) (M := M) x}
    (hν : ν ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hnormal : ∀ q : Tensor04At (I := I) (M := M) x,
      q ∈ fiberHamiltonIveyRegion basisAt K τ x → inner0S (I := I) g x 4 ν (q - p) ≤ 0) :
    ν ∈ fiberHamiltonIveyNormalDirections basisAt x := by
  unfold fiberHamiltonIveyNormalDirections
  refine ⟨hν, ?_⟩
  rw [← mem_finiteSupportDirections_hamiltonIvey_region_iff hK hτ]
  have hbdd : BddAbove {r : ℝ | ∃ q : Tensor04At (I := I) (M := M) x,
      q ∈ fiberHamiltonIveyRegion basisAt K τ x ∧ r = inner0S (I := I) g x 4 ν q} := by
    refine ⟨inner0S (I := I) g x 4 ν p, ?_⟩
    rintro x ⟨q, hq, rfl⟩
    have hqle : inner0S (I := I) g x 4 ν q - inner0S (I := I) g x 4 ν p ≤ 0 := by
      have h := hnormal q hq
      rw [inner0S_sub_right g x ν q p] at h
      linarith
    linarith
  unfold finiteSupportDirections
  refine ⟨inner0S (I := I) g x 4 ν p / 4, ?_⟩
  rintro x ⟨c, hc, rfl⟩
  let q := fiberOperatorTensor g (basisAt x) (euclideanToMatrix c)
  have hqalg : q ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
    fiberOperatorTensor_mem_algebraic g (basisAt x)
      (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)
  have hqregion : q ∈ fiberHamiltonIveyRegion basisAt K τ x := by
    refine ⟨hqalg, ?_⟩
    rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
      (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j)
      (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)]
    exact (mem_hamiltonIveyConvexMatrixRegionEuclidean_iff K τ c).mp hc
  have hle : inner0S (I := I) g x 4 ν q ≤ inner0S (I := I) g x 4 ν p := by
    have hqle : inner0S (I := I) g x 4 ν q - inner0S (I := I) g x 4 ν p ≤ 0 := by
      have h := hnormal q hqregion
      rw [inner0S_sub_right g x ν q p] at h
      linarith
    linarith
  have h4 : 4 * inner ℝ (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) c =
      inner0S (I := I) g x 4 ν q := by
    have h4' := inner0S_algebraic_eq_four_inner_matrixToEuclidean g x (basisAt x) (horth0 x)
      ⟨ν, hν⟩ ⟨q, hqalg⟩
    rw [h4']
    congr 1
    rw [fiberOperatorTensor_curvatureOperatorMatrix g (basisAt x)
      (fun i j => by simpa [OrthonormalBasisAt, delta3] using horth0 x i j)
      (euclideanToMatrix_isSymm_of_mem_hamiltonIveyConvexMatrixRegionEuclidean hc)]
    rw [matrixToEuclidean_euclideanToMatrix]
    rw [real_inner_comm]
  have hle4 : 4 * inner ℝ (matrixToEuclidean (curvatureOperatorMatrixAt (I := I) x (basisAt x) ⟨ν, hν⟩)) c ≤
      inner0S (I := I) g x 4 ν p := by
    rw [h4]
    exact hle
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mpr hle4

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ y : M, Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    (K τ : ℝ) :
    (fun A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
      matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x)
        (A : Tensor04At (I := I) (M := M) x))) ''
      ((fun A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        (A : Tensor04At (I := I) (M := M) x)) ⁻¹'
        fiberHamiltonIveyRegion (I := I) basisAt K τ x)
    = hamiltonIveyConvexMatrixRegionEuclidean K τ := by
  classical
  ext q
  constructor
  · rintro ⟨A, hA, rfl⟩
    rw [Set.mem_preimage] at hA
    rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean] at hA
    exact hA.2
  · intro hq
    have hmat_mem : euclideanToMatrix q ∈ hamiltonIveyConvexMatrixRegion K τ := by
      rw [mem_hamiltonIveyConvexMatrixRegionEuclidean_iff] at hq
      simpa [euclideanToMatrix_matrixToEuclidean] using hq
    have hherm : (euclideanToMatrix q).IsHermitian := by
      rw [hamiltonIveyConvexMatrixRegion] at hmat_mem
      exact hmat_mem.1
    have hsymm : (euclideanToMatrix q).IsSymm := by
      rw [Matrix.IsSymm]
      ext i j
      have h := congrFun (congrFun hherm i) j
      simpa [Matrix.conjTranspose, Matrix.transpose_apply, star_trivial] using h
    let A₀ : Tensor04At (I := I) (M := M) x :=
      fiberOperatorTensor (I := I) g (basisAt x) (euclideanToMatrix q)
    have hA₀ : A₀ ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
      fiberOperatorTensor_mem_algebraic (I := I) g (basisAt x) hsymm
    have hmat : tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀ =
        euclideanToMatrix q := by
      exact tensor04CurvatureOperatorMatrixAt_fiberOperatorTensor
        (I := I) g (basisAt x) horth (euclideanToMatrix q)
    refine ⟨⟨A₀, hA₀⟩, ?_, ?_⟩
    · rw [Set.mem_preimage]
      rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean]
      constructor
      · exact hA₀
      · change matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀) ∈
            hamiltonIveyConvexMatrixRegionEuclidean K τ
        rw [hmat]
        rw [matrixToEuclidean_euclideanToMatrix]
        exact hq
    · change matrixToEuclidean
          (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A₀) = q
      rw [hmat]
      exact matrixToEuclidean_euclideanToMatrix q

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M] [T2Space M] in
theorem infDist_fiberHamiltonIveyRegion_eq_two_mul_matrixInfDist_of_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basisAt : ∀ y : M, Module.Basis (Fin 3) ℝ (TangentSpace I y))
    (horth : OrthonormalBasisAt (I := I) g x (basisAt x))
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ)
    (A : Tensor04At (I := I) (M := M) x)
    (hA : A ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
    letI : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
      (tensor0SMetricData (I := I) g x 4).toCore
    letI : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
    letI : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
      @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
        inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
    Metric.infDist A (fiberHamiltonIveyRegion (I := I) basisAt K τ x) =
      2 * Metric.infDist
        (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) A))
        (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let _ : InnerProductSpace.Core ℝ (Tensor04At (I := I) (M := M) x) :=
    (tensor0SMetricData (I := I) g x 4).toCore
  let _ : NormedAddCommGroup (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore
  let _ : InnerProductSpace ℝ (Tensor04At (I := I) (M := M) x) :=
    @InnerProductSpace.ofCore ℝ (Tensor04At (I := I) (M := M) x)
      inferInstance inferInstance inferInstance (tensor0SMetricData (I := I) g x 4).toCore.toCore
  let C : Set (Tensor04At (I := I) (M := M) x) :=
    fiberHamiltonIveyRegion (I := I) basisAt K τ x
  let S : Set (EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
    hamiltonIveyConvexMatrixRegionEuclidean K τ
  let m : Tensor04At (I := I) (M := M) x → EuclideanSpace ℝ (Fin 3 × Fin 3) :=
    fun B => matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) (basisAt x) B)
  have himg : (fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        m (B : Tensor04At (I := I) (M := M) x)) ''
      ((fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
        (B : Tensor04At (I := I) (M := M) x)) ⁻¹' C) = S := by
    simpa [C, S, m] using fiberHamiltonIveyRegion_matrixImage_eq_regionEuclidean_of_orthonormal
      (I := I) g x basisAt horth K τ
  have hdist : ∀ (B : Tensor04At (I := I) (M := M) x),
      B ∈ C → dist A B = 2 * dist (m A) (m B) := by
    intro B hB
    have hBmem := hB
    change B ∈ fiberHamiltonIveyRegion (I := I) basisAt K τ x at hBmem
    rw [fiberHamiltonIveyRegion_eq_inter_preimage_euclidean] at hBmem
    have hB' : B ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x := hBmem.1
    have hd := dist_algebraicCurvatureTensor_eq_two_mul_matrixDist_of_orthonormal (I := I) (M := M)
      g x (basisAt x) horth ⟨A, hA⟩ ⟨B, hB'⟩
    simpa [m] using hd
  have hS_ne : S.Nonempty := nonempty_hamiltonIveyConvexMatrixRegionEuclidean hK hτ
  have hC_ne : C.Nonempty := by
    exact nonempty_fiberHamiltonIveyRegion (I := I) basisAt hK hτ x
  apply le_antisymm
  · have hle : ∀ q : EuclideanSpace ℝ (Fin 3 × Fin 3), q ∈ S →
        Metric.infDist A C ≤ 2 * dist (m A) q := by
      intro q hq
      have hq' : q ∈ (fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
            m (B : Tensor04At (I := I) (M := M) x)) ''
          ((fun B : algebraicCurvatureTensorSubmodule (I := I) (M := M) x =>
            (B : Tensor04At (I := I) (M := M) x)) ⁻¹' C) := by
        rwa [← himg] at hq
      rcases hq' with ⟨B, hBpre, hBq⟩
      have hBmem : (B : Tensor04At (I := I) (M := M) x) ∈ C := Set.mem_preimage.mp hBpre
      have hd := hdist (B : Tensor04At (I := I) (M := M) x) hBmem
      have hd' : dist A (B : Tensor04At (I := I) (M := M) x) = 2 * dist (m A) q := by
        simpa [hBq] using hd
      have h1 : Metric.infDist A C ≤ dist A (B : Tensor04At (I := I) (M := M) x) :=
        Metric.infDist_le_dist_of_mem hBmem
      have h1' : Metric.infDist A C ≤ 2 * dist (m A) q := by
        simpa [hd'] using h1
      exact h1'
    have h2 : (Metric.infDist A C) / 2 ≤ Metric.infDist (m A) S := by
      exact (Metric.le_infDist hS_ne).mpr (by
        intro q hq
        have hle' := hle q hq
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by simpa [mul_comm] using hle'))
    nlinarith
  · have hle : ∀ (B : Tensor04At (I := I) (M := M) x), B ∈ C →
        2 * Metric.infDist (m A) S ≤ dist A B := by
      intro B hB
      have hBsub : B ∈ algebraicCurvatureTensorSubmodule (I := I) (M := M) x :=
        (mem_fiberHamiltonIveyRegion (I := I) basisAt K τ x B).mp hB |>.1
      have hBm : m B ∈ S := by
        exact (mem_fiberHamiltonIveyRegion (I := I) basisAt K τ x B).mp hB |>.2
      have hd := hdist B hB
      have h1 : Metric.infDist (m A) S ≤ dist (m A) (m B) :=
        Metric.infDist_le_dist_of_mem hBm
      nlinarith
    exact (Metric.le_infDist hC_ne).mpr hle

omit [CompleteSpace E] [IsManifold I 1 M] [IsManifold I 2 M]
    [SigmaCompactSpace M] [T2Space M] in
theorem curvatureOperatorMatrixEuclidean_infDist_eq_of_orthonormal_bases
    (g : SmoothRiemannianMetric I M) (x : M)
    (b b' : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (hb : OrthonormalBasisAt (I := I) g x b)
    (hb' : OrthonormalBasisAt (I := I) g x b')
    (A : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    {K τ : ℝ} (hK : 0 < K) (hτ : 0 ≤ τ) :
    Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)))
      (hamiltonIveyConvexMatrixRegionEuclidean K τ) =
    Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x)))
      (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
  classical
  let Mat : Matrix (Fin 3) (Fin 3) ℝ := tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)
  let O : Matrix (Fin 3) (Fin 3) ℝ := bivectorFrameChangeMatrix (I := I) g b b'
  have hconj : tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x) = O.transpose * Mat * O := by
    simpa [Mat, O] using tensor04CurvatureOperatorMatrixAt_conj_of_orthonormal (I := I) (M := M) g b b' hb A
  have hOorth : O * O.transpose = 1 := by
    simpa [O] using bivectorFrameChangeMatrix_mul_transpose_of_orthonormal (I := I) (M := M) g b b' hb hb'
  calc
    Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b (A : Tensor04At x)))
        (hamiltonIveyConvexMatrixRegionEuclidean K τ)
        = Metric.infDist (matrixToEuclidean Mat) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by rfl
    _ = Metric.infDist (matrixToEuclidean (O.transpose * Mat * O)) (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by
          exact infDist_matrixToEuclidean_orthogonal_conj hK hτ Mat O hOorth
    _ = Metric.infDist (matrixToEuclidean (tensor04CurvatureOperatorMatrixAt (I := I) b' (A : Tensor04At x)))
          (hamiltonIveyConvexMatrixRegionEuclidean K τ) := by rw [hconj]
end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/HamiltonIvey/FiberRegion.lean ======
