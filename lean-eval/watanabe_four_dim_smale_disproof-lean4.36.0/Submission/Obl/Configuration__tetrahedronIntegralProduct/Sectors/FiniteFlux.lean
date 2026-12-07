-- Adapted from o003/x0008, 2f9d54e, Submission/Obl/Disk__nontrivialFundamentalGroup/FiniteFlux.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ClosedFace
import Submission.Lib.SectorCutoffIntegration

/-!
# Vanishing cutoff flux in a bounded four-point sector

The six chord lengths have monomial radial factors. The four inverse
vertex radii are smooth positive functions on each closed finite box.
The resulting ten-factor cutoff has vanishing error integral on the
injective image of the sector.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.CubicalGraphStokes
open Submission.Lib.DiskGraphForms Submission.Lib.DiskGraphCalculus
open Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration
open Set Filter Topology MeasureTheory Function
open scoped ContDiff

noncomputable section

variable (s : CylinderSector (Coord 19))
variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

def inverseVertexRadius (y : E) : ℝ := (Real.sqrt (1 + ‖y‖ ^ 2))⁻¹

theorem smooth_log_inverseVertexRadius : ContDiff ℝ ∞ (fun y : E ↦ Real.log (inverseVertexRadius y)) := by
  have h0 (y : E) : 0 < 1 + ‖y‖ ^ 2 := by positivity
  have hf : ContDiff ℝ ∞ (fun y : E ↦ 1 + ‖y‖ ^ 2) := contDiff_const.add (contDiff_norm_sq ℝ)
  have hs := hf.sqrt (fun y ↦ (h0 y).ne')
  have hp (y : E) := Real.sqrt_pos.mpr (h0 y)
  exact (hs.inv (fun y ↦ (hp y).ne')).log (fun y ↦ (inv_pos.mpr (hp y)).ne')

/-- Scales in the original coordinates, evaluated on the sector. -/
def globalScale (z : Fin 10) (x : Coord 19) : ℝ :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ ‖s.point (lastVertex e) x - s.point (firstVertex e) x‖)
    (fun j ↦ inverseVertexRadius (s.point j x)) z

def logSlots (slots : Fin 3 ↪ Fin 19) (z : Fin 10) : Finset (Fin 19) :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ (scaleIndices s.ranks
    (chordGap s.ranks (s.order.symm.injective.ne (endpoints_distinct e)))).map slots) (fun _ ↦ ∅) z

def logUnit (z : Fin 10) (x : Coord 19) : ℝ :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ Real.log ‖s.vector (endpoints_distinct e) x‖)
    (fun j ↦ Real.log (inverseVertexRadius (s.point j x))) z

theorem smoothAt_logUnit (z : Fin 10) {x : Coord 19} (hx : s.valid x) : ContDiffAt ℝ ∞ (s.logUnit z) x := by
  refine Fin.addCases (m := 6) (n := 4) (fun e ↦ ?_) (fun j ↦ ?_) z
  · have hv := s.vector_ne (endpoints_distinct e) hx
    have hfun : s.logUnit (Fin.castAdd 4 e) = fun y ↦ Real.log ‖s.vector (endpoints_distinct e) y‖ := by
      funext y
      simp only [logUnit,Fin.addCases_left]
    rw [hfun]
    exact (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hv)).comp x
      ((contDiffAt_norm ℝ hv).comp x (s.smooth_vector _).contDiffAt)
  · have hfun : s.logUnit (Fin.natAdd 6 j) = fun y ↦ Real.log (inverseVertexRadius (s.point j y)) := by
      funext y
      simp only [logUnit,Fin.addCases_right]
    rw [hfun]
    exact (smooth_log_inverseVertexRadius.comp (s.smooth_point _)).contDiffAt

theorem logSlots_radial (slots : Fin 3 ↪ Fin 19) {z : Fin 10} {i : Fin 19} (h : i ∈ s.logSlots slots z) :
    ∃ k, slots k = i := by
  induction z using Fin.addCases (m := 6) (n := 4) with
  | left e =>
    simp only [logSlots,Fin.addCases_left, Finset.mem_map] at h
    obtain ⟨k,_,he⟩ := h
    exact ⟨k,he⟩
  | right j => simp [logSlots] at h

theorem globalScale_log (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l)) {x : Coord 19}
    (hpos : ∀ l, 0 < s.ratios x l) (z : Fin 10) :
    sectorLog (s.logSlots slots z) (s.logUnit z) x = Real.log (s.globalScale z x) := by
  refine Fin.addCases (m := 6) (n := 4) (fun e ↦ ?_) (fun j ↦ ?_) z
  · simp only [sectorLog,logUnit,logSlots,globalScale,Fin.addCases_left,Finset.sum_map,← hr]
    exact (chord_log_decomposition s.projection s.ranks (s.center x) hpos (s.coords x)
      (s.order.symm.injective.ne (endpoints_distinct e))).symm
  · simp [sectorLog,logSlots,logUnit,globalScale]

theorem points_separated {i j : Fin 4} (h : i ≠ j) {x : Coord 19}
    (hx : s.valid x) (hr : ∀ l, 0 < s.ratios x l) : s.point i x ≠ s.point j x := by
  intro he
  have hch := s.chord h x
  rw [he,sub_self] at hch
  exact (smul_ne_zero (sectorScale_pos _ hr _).ne' (s.vector_ne h hx)) hch.symm

private theorem reindex_comp {X Y ι κ : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (e : ι ≃ κ) (A : Y [⋀^ι]→L[ℝ] ℝ) (L : X →L[ℝ] Y) :
    reindexSlots e (A.compContinuousLinearMap L) = (reindexSlots e A).compContinuousLinearMap L := by
  ext v
  rfl

theorem reindexed_pull {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (F : Fin 6 → Y [⋀^Fin 3]→L[ℝ] ℝ) (L : X →L[ℝ] Y) :
    numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) (fun e ↦ (F e).compContinuousLinearMap L) =
      (numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) F).compContinuousLinearMap L := by
  unfold numberedEdgeWedge
  rw [edgeWedge_pullback]
  exact reindex_comp _ (edgeWedge F) L

theorem reindexed_pull_of_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (G : Fin 6 → X [⋀^Fin 3]→L[ℝ] ℝ)
    (F : Fin 6 → Y [⋀^Fin 3]→L[ℝ] ℝ) (L : X →L[ℝ] Y)
    (he : ∀ i, G i = (F i).compContinuousLinearMap L) :
    numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) G =
      (numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18) F).compContinuousLinearMap L :=
  (congrArg (numberedEdgeWedge (P := X) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)) (funext he)).trans
    (reindexed_pull F L)

private theorem numberedGraph_edges (A : ThreeForm (ℝ × PolarChart)) (x : Coord 19) :
    s.numberedGraph A x = numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun e ↦ s.edge A (endpoints_distinct e) x) := by
  exact congrArg (reindexSlots (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18))
    (show s.graph A x = edgeWedge (fun e ↦ s.edge A (endpoints_distinct e) x) from rfl)

theorem cylinderPull_edges (A : ThreeForm (ℝ × PolarChart)) (f : Fin 6 → Coord 19 → ℝ × PairChart)
    (Φ : Coord 19 → Coord 19) (x : Coord 19) :
    pullForm Φ (cylinderGraphForm A f) x =
      (numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
        (fun e ↦ pull (f e) (pairForm A) (Φ x))).compContinuousLinearMap (fderiv ℝ Φ x) :=
  congrArg (fun B : Coord 19 [⋀^Fin 18]→L[ℝ] ℝ ↦ B.compContinuousLinearMap (fderiv ℝ Φ x))
    (show cylinderGraphForm A f (Φ x) = numberedEdgeWedge (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)
      (fun e ↦ pull (f e) (pairForm A) (Φ x)) from rfl)

/-- Pullback identity for a cylinder chart whose edge maps are the six
ordered pairs of its reconstructed vertices. -/
theorem numberedGraph_eq_pull (w : Extension H u v) (f : Fin 6 → Coord 19 → ℝ × PairChart)
    {Φ : Coord 19 → Coord 19} {x : Coord 19} (hΦ : DifferentiableAt ℝ Φ x)
    (hf : ∀ e, DifferentiableAt ℝ (f e) (Φ x)) (hx : s.valid x) (hpos : ∀ l, 0 < s.ratios x l)
    (hpair : ∀ e, f e ∘ Φ = s.pair (firstVertex e) (lastVertex e)) :
    s.numberedGraph w.form x = pullForm Φ (cylinderGraphForm w.form f) x := by
  let F (e : Fin 6) := pull (f e) (pairForm w.form) (Φ x)
  have he (e) : s.edge w.form (endpoints_distinct e) x = (F e).compContinuousLinearMap (fderiv ℝ Φ x) := by
    rw [s.edge_eq_pair _ (endpoints_distinct e) hx (s.points_separated (endpoints_distinct e) hx hpos),← hpair e]
    exact (pull_comp_at (pairForm w.form) hΦ (hf e)).symm
  exact (s.numberedGraph_edges w.form x).trans
    ((reindexed_pull_of_eq (fun e ↦ s.edge w.form (endpoints_distinct e) x) F (fderiv ℝ Φ x) he).trans
      (cylinderPull_edges w.form f Φ x).symm)

/-- Absolute error integral for differentiating the cutoff times a cylinder form. -/
def integralCutoffError {n : ℕ} (D : Set (Coord (n+1)))
    (A : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (χ : ℕ → Coord (n+1) → ℝ) (m : ℕ) : ℝ :=
  ∫ y in D, |extDeriv (fun z ↦ χ m z • A z) y coordinateFrame|

/-- The ten-factor global cutoff error on a finite sector image tends to
zero. The only chart data required are its coordinate assignment and its
smooth reconstruction of the ordinary configuration. -/
theorem bounded_cutoff_error (w : Extension H u v) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {a b : Coord 19}
    (ha : ∀ k, a (slots k) = 0) (hb : ∀ k, 0 < b (slots k)) (hdom : ∀ x ∈ Icc a b, s.valid x)
    (Φ : Coord 19 → Coord 19) (hΦ : ∀ x ∈ openBox a b, ContDiffAt ℝ ∞ Φ x) (hinj : InjOn Φ (openBox a b))
    (f : Fin 6 → Coord 19 → ℝ × PairChart) (hf : ∀ e x, ContDiffAt ℝ ∞ (f e) x)
    (hpair : ∀ e, f e ∘ Φ = s.pair (firstVertex e) (lastVertex e))
    (χ : ℕ → Coord 19 → ℝ) (hχ : ∀ m x, x ∈ openBox a b → DifferentiableAt ℝ (χ m) (Φ x))
    (hcut : ∀ m x, x ∈ openBox a b → χ m (Φ x) =
      ∏ j, Real.smoothTransition (m + Real.log (s.globalScale j x))) :
    Tendsto (integralCutoffError (n := 18) (Φ '' openBox a b) (cylinderGraphForm w.form f) χ) atTop (𝓝 0) := by
  have hsub : openBox a b ⊆ Icc a b := fun _ hx ↦ ⟨fun l ↦ (hx l trivial).1.le,fun l ↦ (hx l trivial).2.le⟩
  have hpos {x : Coord 19} (hx : x ∈ openBox a b) (l) : 0 < s.ratios x l := by
    rw [hr,← ha l]
    exact (hx _ trivial).1
  have hlow : ∀ j ∈ (Finset.univ : Finset (Fin 10)), ∀ i ∈ s.logSlots slots j, a i = 0 := by
    intro j _ i hi
    obtain ⟨k,rfl⟩ := s.logSlots_radial slots hi
    exact ha k
  have hunit : ∀ j ∈ (Finset.univ : Finset (Fin 10)), ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (s.logUnit j) x := by
    intro j _ x hx
    exact (s.smoothAt_logUnit j (hdom x hx)).of_le (by simp)
  have hclosed : ∀ x ∈ openBox a b, DifferentiableAt ℝ (cylinderGraphForm w.form f) (Φ x) ∧ extDeriv (cylinderGraphForm w.form f) (Φ x) = 0 := by
    intro x hx
    apply cylinderGraphForm_closed w f (fun e ↦ hf e _)
    intro e
    have he := congrFun (hpair e) x
    change f e (Φ x) = _ at he
    rw [he]
    have hd := hdom x (hsub hx)
    exact ⟨hd.1,hd.2.1,s.points_separated (endpoints_distinct e) hd (hpos hx)⟩
  have hext : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 (s.numberedGraph w.form) x := by
    intro x hx
    exact (s.smoothAt_numberedGraph w (hdom _ hx)).of_le (by simp)
  have heq : EqOn (s.numberedGraph w.form) (pullForm Φ (cylinderGraphForm w.form f)) (openBox a b) :=
    fun x hx ↦ s.numberedGraph_eq_pull w f ((hΦ x hx).differentiableAt (by simp))
      (fun e ↦ (hf e _).differentiableAt (by simp)) (hdom x (hsub hx)) (hpos hx) hpair
  have hface : ∀ j ∈ (Finset.univ : Finset (Fin 10)), ∀ i ∈ s.logSlots slots j, ∀ x ∈ Icc a b, x i = 0 → normalCoefficients (s.numberedGraph w.form) i x = 0 := by
    intro j _ i hi x hx hz
    obtain ⟨k,rfl⟩ := s.logSlots_radial slots hi
    exact s.normalCoefficient_zero w slots hr ha hb hdom k hx hz

  have hecut : ∀ m, EqOn (fun y ↦ ∏ j ∈ (Finset.univ : Finset (Fin 10)), logCut m (s.logSlots slots j) (s.logUnit j) y) (χ m ∘ Φ) (openBox a b) := by
    intro m x hx
    simp only [Function.comp_apply,hcut m x hx,logCut]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun y ↦ Real.smoothTransition (m + y)) (s.globalScale_log slots hr (hpos hx) j)
  have hlimit := cutoff_error_on_image (n := 18) (ι := Fin 10) Finset.univ (s.logSlots slots)
    (a := a) (b := b) hlow (s.logUnit) hunit Φ hΦ hinj
    (A := cylinderGraphForm w.form f) (B := s.numberedGraph w.form) hclosed hext heq hface χ hχ hecut
  exact hlimit

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector
