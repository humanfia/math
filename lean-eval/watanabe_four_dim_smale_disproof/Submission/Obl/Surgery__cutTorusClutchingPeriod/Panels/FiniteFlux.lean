import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.ClosedFace
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PairCalculus
import Submission.Lib.SectorCutoffIntegration
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FiniteFlux

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, FiniteFlux.lean. -/

/-!
# Vanishing cutoff flux in a bounded four-point sector

The six chord lengths have monomial radial factors. The four inverse
vertex radii are smooth positive functions on each closed finite box.
The resulting ten-factor cutoff has vanishing error integral on the
injective image of the sector.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.CubicalGraphStokes
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration
open Set Filter Topology MeasureTheory Function
open scoped ContDiff

noncomputable section

variable (s : CylinderSector (Coord 19))
variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

export Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (inverseVertexRadius smooth_log_inverseVertexRadius reindexed_pull integralCutoffError)

/-- Express convergence of the weighted derivative integral in the sector notation. -/
theorem tendsto_integralCutoffError {n : ℕ} (D : Set (Coord (n+1)))
    (G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (χ : ℕ → Coord (n+1) → ℝ)
    (h : Tendsto (fun m ↦ ∫ y in D, |extDeriv (fun z ↦ χ m z • G z) y coordinateFrame|)
      atTop (𝓝 0)) :
    Tendsto (integralCutoffError D G χ) atTop (𝓝 0) := h

/-- The log-cutoff estimate stated using the integral of a field on the image. -/
theorem integralCutoffError_on_image {n : ℕ} {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (S : ι → Finset (Fin (n+1))) {a b : Coord (n+1)}
    (ha : ∀ j ∈ T, ∀ i ∈ S j, a i = 0) (g : ι → Coord (n+1) → ℝ)
    (hg : ∀ j ∈ T, ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (g j) x)
    (Φ : Coord (n+1) → Coord (n+1)) (hΦ : ∀ x ∈ openBox a b, ContDiffAt ℝ ∞ Φ x)
    (hinj : InjOn Φ (openBox a b)) {A B : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ}
    (hA : ∀ x ∈ openBox a b, DifferentiableAt ℝ A (Φ x) ∧ extDeriv A (Φ x) = 0)
    (hB : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 B x) (heB : EqOn B (pullForm Φ A) (openBox a b))
    (hface : ∀ j ∈ T, ∀ i ∈ S j, ∀ x ∈ Icc a b, x i = 0 → normalCoefficients B i x = 0)
    (χ : ℕ → Coord (n+1) → ℝ) (hχ : ∀ m x, x ∈ openBox a b → DifferentiableAt ℝ (χ m) (Φ x))
    (heχ : ∀ m, EqOn (fun y ↦ ∏ j ∈ T, logCut m (S j) (g j) y) (χ m ∘ Φ) (openBox a b)) :
    Tendsto (integralCutoffError (Φ '' openBox a b) A χ) atTop (𝓝 0) :=
  tendsto_integralCutoffError _ A χ
    (cutoff_error_on_image T S ha g hg Φ hΦ hinj hA hB heB hface χ hχ heχ)

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (reindexed_pull_of_eq cylinderPull_edges)

private theorem numberedGraph_edges (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) :
    s.numberedGraph A x = numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun e ↦ s.edge A (endpoints_distinct e) x) :=
  congrArg (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18))
    (show s.graph A x = edgeWedge (fun e ↦ s.edge A (endpoints_distinct e) x) from rfl)

/-- Pullback identity for a cylinder chart whose edge maps are the six
ordered pairs of its reconstructed vertices. -/
theorem numberedGraph_eq_pull_of_form (A : ThreeForm (ℝ × PolarChart)) (f : Fin 6 → Coord 19 → ℝ × PairChart)
    {Φ : Coord 19 → Coord 19} {x : Coord 19} (hΦ : DifferentiableAt ℝ Φ x)
    (hf : ∀ e, DifferentiableAt ℝ (f e) (Φ x)) (hx : s.valid x) (hpos : ∀ l, 0 < s.ratios x l)
    (hpair : ∀ e, f e ∘ Φ = s.pair (firstVertex e) (lastVertex e)) :
    s.numberedGraph A x = pullForm Φ (cylinderGraphForm A f) x := by
  let F (e : Fin 6) := pull (f e) (pairForm A) (Φ x)
  have he (e) : s.edge A (endpoints_distinct e) x = (F e).compContinuousLinearMap (fderiv ℝ Φ x) := by
    rw [s.edge_eq_pair _ (endpoints_distinct e) hx (s.points_separated (endpoints_distinct e) hx hpos),← hpair e]
    exact (pull_comp_at (pairForm A) hΦ (hf e)).symm
  exact (numberedGraph_edges s A x).trans
    ((reindexed_pull_of_eq (fun e ↦ s.edge A (endpoints_distinct e) x) F (fderiv ℝ Φ x) he).trans
      (cylinderPull_edges A f Φ x).symm)

/-- The regularity and traces used on finite four-vertex sectors. -/
structure FiniteSectorConditions (A : ThreeForm (ℝ × PolarChart)) : Prop where
  regular : PolarFormSmooth A
  closed : PairFormClosed A
  symmetric : PairFormSymmetric A
  total : ∀ s : CylinderSector (Coord 19), s.TotalFaceVanishes A

theorem finiteSectorConditions_of_extension (w : Extension H u v) : FiniteSectorConditions w.form :=
  ⟨w.smooth,w.closed,w.symmetric,fun s _ _ hg hv hf hp ↦ s.graph_trace_total w hg hv hf hp⟩

private theorem at_log_slot (slots : Fin 3 ↪ Fin 19) (P : Fin 19 → Prop)
    (hp : ∀ k, P (slots k)) {j : Fin 10} {i : Fin 19} (hi : i ∈ s.logSlots slots j) : P i := by
  obtain ⟨k,rfl⟩ := s.logSlots_radial slots hi
  exact hp k

private theorem graph_closed_on_sector {A : ThreeForm (ℝ × PolarChart)}
    (hA : FiniteSectorConditions A) (f : Fin 6 → Coord 19 → ℝ × PairChart) {x y : Coord 19}
    (hf : ∀ e, ContDiffAt ℝ ∞ (f e) y) (hpair : ∀ e, f e y = s.pair (firstVertex e) (lastVertex e) x)
    (hx : s.valid x) (hp : ∀ l, 0 < s.ratios x l) :
    DifferentiableAt ℝ (cylinderGraphForm A f) y ∧ extDeriv (cylinderGraphForm A f) y = 0 := by
  apply graphForm_closed_of_regular hA.regular hA.closed f hf
  intro e
  rw [hpair e]
  exact ⟨hx.1,hx.2.1,s.points_separated (endpoints_distinct e) hx hp⟩


private theorem normal_on_log_slot {A : ThreeForm (ℝ × PolarChart)} (hA : FiniteSectorConditions A)
    (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19}
    (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k)) (hdom : ∀ x ∈ Icc a b, s.valid x)
    {j : Fin 10} {i : Fin 19} (hi : i ∈ s.logSlots slots j) :
    ∀ x ∈ Icc a b, x i = 0 → normalCoefficients (s.numberedGraph A) i x = 0 :=
  s.at_log_slot slots (fun l ↦ ∀ x ∈ Icc a b, x l = 0 → normalCoefficients (s.numberedGraph A) l x = 0)
    (fun k _ hx hz ↦ s.normalCoefficient_zero_of_traces hA.regular hA.symmetric (hA.total s)
      slots hr ha hb hdom k hx hz) hi

private theorem sector_pull_on {A : ThreeForm (ℝ × PolarChart)} (f : Fin 6 → Coord 19 → ℝ × PairChart)
    {D : Set (Coord 19)} (Φ : Coord 19 → Coord 19) (hΦ : ∀ x ∈ D, ContDiffAt ℝ ∞ Φ x)
    (hf : ∀ e x, ContDiffAt ℝ ∞ (f e) x) (hpair : ∀ e, f e ∘ Φ = s.pair (firstVertex e) (lastVertex e))
    (hdom : ∀ x ∈ D, s.valid x) (hpos : ∀ x ∈ D, ∀ l, 0 < s.ratios x l) :
    EqOn (s.numberedGraph A) (pullForm Φ (cylinderGraphForm A f)) D :=
  fun x hx ↦ s.numberedGraph_eq_pull_of_form A f ((hΦ x hx).differentiableAt (by simp))
    (fun e ↦ (hf e _).differentiableAt (by simp)) (hdom x hx) (hpos x hx) hpair

private theorem smooth_numberedGraph_on {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    {D : Set (Coord 19)} (hdom : ∀ x ∈ D, s.valid x) :
    ∀ x ∈ D, ContDiffAt ℝ 1 (s.numberedGraph A) x :=
  fun x hx ↦ (s.smoothAt_numberedGraph_of_regular hA (hdom x hx)).of_le (by simp)

/-- The ten-factor global cutoff error on a finite sector image tends to
zero. The only chart data required are its coordinate assignment and its
smooth reconstruction of the ordinary configuration. -/
theorem bounded_cutoff_error_of_traces {A : ThreeForm (ℝ × PolarChart)} (hA : FiniteSectorConditions A) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19}
    (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k)) (hdom : ∀ x ∈ Icc a b, s.valid x)
    (Φ : Coord 19 → Coord 19) (hΦ : ∀ x ∈ openBox a b, ContDiffAt ℝ ∞ Φ x) (hinj : InjOn Φ (openBox a b))
    (f : Fin 6 → Coord 19 → ℝ × PairChart) (hf : ∀ e x, ContDiffAt ℝ ∞ (f e) x)
    (hpair : ∀ e, f e ∘ Φ = s.pair (firstVertex e) (lastVertex e))
    (χ : ℕ → Coord 19 → ℝ) (hχ : ∀ m x, x ∈ openBox a b → DifferentiableAt ℝ (χ m) (Φ x))
    (hcut : ∀ m x, x ∈ openBox a b → χ m (Φ x) =
      ∏ j, Real.smoothTransition (m + Real.log (s.globalScale j x))) :
    Tendsto (integralCutoffError (n := 18) (Φ '' openBox a b) (cylinderGraphForm A f) χ) atTop (𝓝 0) := by
  have hsub : openBox a b ⊆ Icc a b := fun _ hx ↦ ⟨fun l ↦ (hx l trivial).1.le,fun l ↦ (hx l trivial).2.le⟩
  have hpos {x : Coord 19} (hx : x ∈ openBox a b) (l) : 0 < s.ratios x l := by
    rw [hr,← ha l]
    exact (hx _ trivial).1
  have hlow : ∀ j ∈ (Finset.univ : Finset (Fin 10)), ∀ i ∈ s.logSlots slots j, a i = 0 := by
    exact fun _ _ _ hi ↦ s.at_log_slot slots (fun i ↦ a i = 0) ha hi
  have hunit : ∀ j ∈ (Finset.univ : Finset (Fin 10)), ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (s.logUnit j) x := by
    intro j _ x hx
    exact (s.smoothAt_logUnit j (hdom x hx)).of_le (by simp)
  have hclosed : ∀ x ∈ openBox a b, DifferentiableAt ℝ (cylinderGraphForm A f) (Φ x) ∧ extDeriv (cylinderGraphForm A f) (Φ x) = 0 :=
    fun x hx ↦ s.graph_closed_on_sector hA f (fun e ↦ hf e _) (fun e ↦ congrFun (hpair e) x)
      (hdom x (hsub hx)) (hpos hx)
  have hext := s.smooth_numberedGraph_on hA.regular hdom
  have heq := s.sector_pull_on (A := A) f Φ hΦ hf hpair (fun x hx ↦ hdom x (hsub hx)) (fun _ hx ↦ hpos hx)
  have hface : ∀ j ∈ (Finset.univ : Finset (Fin 10)), ∀ i ∈ s.logSlots slots j, ∀ x ∈ Icc a b, x i = 0 → normalCoefficients (s.numberedGraph A) i x = 0 :=
    fun _ _ _ hi ↦ s.normal_on_log_slot hA slots hr ha hb hdom hi

  have hecut : ∀ m, EqOn (fun y ↦ ∏ j ∈ (Finset.univ : Finset (Fin 10)), logCut m (s.logSlots slots j) (s.logUnit j) y) (χ m ∘ Φ) (openBox a b) := by
    intro m x hx
    simp only [Function.comp_apply,hcut m x hx,logCut]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun y ↦ Real.smoothTransition (m + y)) (s.globalScale_log slots hr (hpos hx) j)
  exact integralCutoffError_on_image (n := 18) (ι := Fin 10) Finset.univ (s.logSlots slots)
    (a := a) (b := b) hlow (s.logUnit) hunit Φ hΦ hinj
    (A := cylinderGraphForm A f) (B := s.numberedGraph A) hclosed hext heq hface χ hχ hecut

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderSector
