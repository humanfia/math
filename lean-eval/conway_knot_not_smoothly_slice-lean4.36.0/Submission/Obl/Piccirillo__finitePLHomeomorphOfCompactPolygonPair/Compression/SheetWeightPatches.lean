-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SheetWeightPatches.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.WeightConvolution

/-! Canonical Euclidean smoothing on sheets of a local homeomorphism.
Two inverse branches meeting at the center of a ball agree throughout the
ball, so their bump averages agree with every smaller sampling radius. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Filter Metric Topology MeasureTheory ContinuousLinearMap LeanEval.KnotTheory
open scoped ContDiff Convolution

variable {Y : Type*} [TopologicalSpace Y] {q : Y → R3} {w : C(Y,ℝ)}

/-- The inner ball is where averages are evaluated. The outer closed ball
supports a continuous Euclidean extension of the given sheet height. -/
structure SheetWeightPatch (q : Y → R3) (w : C(Y,ℝ)) where
  chart : OpenPartialHomeomorph Y R3
  reads : (chart : Y → R3) = q
  center : Y
  inChart : center ∈ chart.source
  radius : ℝ
  positive : 0 < radius
  margin : closedBall (q center) (3*radius) ⊆ chart.target
  formula : C(R3,ℝ)
  represents : ∀ y ∈ closedBall (q center) (3*radius), formula y = w (chart.symm y)

namespace SheetWeightPatch
variable (P : SheetWeightPatch q w)

def inner : Set Y := P.chart.source ∩ q ⁻¹' ball (q P.center) P.radius

theorem inner_open (hq : IsLocalHomeomorph q) : IsOpen P.inner :=
  P.chart.open_source.inter (isOpen_ball.preimage hq.continuous)

theorem center_mem : P.center ∈ P.inner := ⟨P.inChart,show q P.center ∈ _ from mem_ball_self P.positive⟩

theorem exists_at (q : Y → R3) (hq : IsLocalHomeomorph q) (w : C(Y,ℝ)) (x : Y) :
    ∃ P : SheetWeightPatch q w, P.center = x := by
  obtain ⟨e,inside,read⟩ := hq x
  have target : q x ∈ e.target := read.symm ▸ e.map_source inside
  obtain ⟨a,ha,sub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds target)
  let r := a/4
  have pos : 0 < r := by positivity
  let D := closedBall (q x) (3*r)
  have margin : D ⊆ e.target := (closedBall_subset_ball (by dsimp [r]; linarith)).trans sub
  let f : C(D,ℝ) := ⟨fun y => w (e.symm y.val),
    continuousOn_iff_continuous_domRestrict.mp (w.continuous.comp_continuousOn (e.continuousOn_symm.mono margin))⟩
  obtain ⟨H,equal⟩ := f.exists_restrict_eq isClosed_closedBall
  exact ⟨⟨e,read.symm,x,inside,r,pos,margin,H,fun y hy => congrArg (fun g : C(D,ℝ) => g ⟨y,hy⟩) equal⟩,rfl⟩

theorem near_in_margin {y : Y} (hi : y ∈ P.inner) {r : ℝ} (small : r ≤ P.radius) :
    ball (q y) r ⊆ closedBall (q P.center) (3*P.radius) := by
  intro p hp
  apply mem_closedBall.mpr
  apply (dist_triangle p (q y) (q P.center)).trans
  linarith [mem_ball.mp hp, mem_ball.mp (show q y ∈ ball (q P.center) P.radius from hi.2), P.positive]

theorem inverse_at {y : Y} (hy : y ∈ P.inner) : P.chart.symm (q y) = y := by
  exact (congrArg P.chart.symm (congrFun P.reads y).symm).trans (P.chart.left_inv hy.1)

theorem represents_at {y : Y} (hy : y ∈ P.inner) : P.formula (q y) = w y := by
  rw [P.represents _ (P.near_in_margin hy le_rfl (mem_ball_self P.positive)),P.inverse_at hy]

theorem formulas_agree [T2Space Y] (hq : IsLocalHomeomorph q) (Q : SheetWeightPatch q w)
    {y : Y} (yp : y ∈ P.inner) (yq : y ∈ Q.inner) {r : ℝ}
    (hr : 0 < r) (hp : r ≤ P.radius) (hq' : r ≤ Q.radius) :
    EqOn P.formula Q.formula (ball (q y) r) := by
  let D := ball (q y) r
  let := isPreconnected_iff_preconnectedSpace.mp (convex_ball (q y) r).isPreconnected
  have make (F : SheetWeightPatch q w) (inside : y ∈ F.inner) (small : r ≤ F.radius) :
      ∃ f : C(D,Y), (∀ z : D, q (f z) = z.val) ∧ f ⟨q y,mem_ball_self hr⟩ = y ∧
        ∀ z : D, F.formula z.val = w (f z) := by
    have sub := F.near_in_margin inside small
    let f : C(D,Y) := ⟨fun p => F.chart.symm p.val,
      continuousOn_iff_continuous_domRestrict.mp (F.chart.continuousOn_symm.mono (sub.trans F.margin))⟩
    refine ⟨f,fun z => ?_,F.inverse_at inside,fun z => F.represents _ (sub z.property)⟩
    exact F.reads ▸ F.chart.right_inv (F.margin (sub z.property))
  obtain ⟨f,pf,fy,rf⟩ := make P yp hp
  obtain ⟨g,pg,gy,rg⟩ := make Q yq hq'
  have eq := (T2Space.isSeparatedMap q).eq_of_comp_eq hq.isLocallyInjective f.continuous g.continuous
    (funext (fun z => (pf z).trans (pg z).symm)) ⟨q y,mem_ball_self hr⟩ (fy.trans gy.symm)
  intro z hz
  exact (rf ⟨z,hz⟩).trans ((congrArg w (congrFun eq ⟨z,hz⟩)).trans (rg ⟨z,hz⟩).symm)

theorem averages_agree [T2Space Y] (hq : IsLocalHomeomorph q) (Q : SheetWeightPatch q w)
    {y : Y} (yp : y ∈ P.inner) (yq : y ∈ Q.inner) (b : ContDiffBump (0:R3))
    (bp : b.rOut ≤ P.radius) (bq : b.rOut ≤ Q.radius) :
    smoothWeight b P.formula (q y) = smoothWeight b Q.formula (q y) := by
  apply integral_congr_ae
  filter_upwards with z
  change b.normed volume z * P.formula (q y-z) = b.normed volume z * Q.formula (q y-z)
  by_cases zero : b.normed volume z = 0
  · simp [zero]
  · have pos : z ∈ ball (0:R3) b.rOut := by rwa [← b.support_normed_eq (μ := volume)]
    have sub : q y-z ∈ ball (q y) b.rOut := by
      rw [mem_ball,show dist (q y-z) (q y) = dist z 0 by simp]
      exact mem_ball.mp pos
    rw [P.formulas_agree hq Q yp yq b.rOut_pos bp bq sub]

end SheetWeightPatch
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
