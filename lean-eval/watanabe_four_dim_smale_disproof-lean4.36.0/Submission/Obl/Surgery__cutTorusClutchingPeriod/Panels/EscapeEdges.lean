import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeGeometry

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeEdges.lean. -/

/-!
# The cylinder propagator on a chart with one escaping vertex

On a long edge the exterior formula gives the angular form of the smooth
residual vector U − rX. All incident edges use the same orientation by the
symmetry axiom of the propagator.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.DiskAngular
open Set Filter Topology
open scoped ContDiff

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderSector (pair)

noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

def familyPosition (H : SmoothFamily p q) (τ : ℝ) (b : Base) (y : E) : E :=
  y + b.1 • ((H.slice τ).motion (b.2,y) - y)

theorem smooth_familyPosition (H : SmoothFamily p q) {τ : P → ℝ} {b : P → Base} {v : P → E}
    (hτ : ContDiff ℝ ∞ τ) (hb : ContDiff ℝ ∞ b) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x ↦ familyPosition H (τ x) (b x) (v x)) :=
  hv.add (hb.fst.smul ((H.smooth_motion.comp (hτ.prodMk (hb.snd.prodMk hv))).sub hv))

theorem smooth_familyDifference (H : SmoothFamily p q) :
    ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ exteriorDifference (H.slice z.1) z.2) :=
  (smooth_familyPosition H contDiff_fst (contDiff_fst.comp contDiff_snd)
    (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.2.2))).sub
  (smooth_familyPosition H contDiff_fst (contDiff_fst.comp contDiff_snd)
    (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × PairChart ↦ z.2.2.1)))

def cylinderExterior (w : Extension H u v) (R : ℝ) : Prop :=
  ∀ z : ℝ × PairChart, z.1 ∈ Icc 0 1 → z.2.1 ∈ square → z.2.2.1 ≠ z.2.2.2 →
    R < max ‖z.2.2.1‖ ‖z.2.2.2‖ → pairForm w.form z =
      pull (fun y : ℝ × PairChart ↦ exteriorDifference (H.slice y.1) y.2) normalizedAngular z

theorem pull_symmetric_pair {A : ThreeForm (ℝ × PolarChart)} (hsym : PairFormSymmetric A) {t : P → ℝ} {b : P → Base} {v₁ v₂ : P → E} {x : P}
    (ht : DifferentiableAt ℝ t x) (hb : DifferentiableAt ℝ b x) (h₁ : DifferentiableAt ℝ v₁ x)
    (h₂ : DifferentiableAt ℝ v₂ x) (hunit : t x ∈ Icc 0 1) (hbase : b x ∈ square) (hne : v₁ x ≠ v₂ x) :
    pull (fun y ↦ (t y,b y,v₁ y,v₂ y)) (pairForm A) x = pull (fun y ↦ (t y,b y,v₂ y,v₁ y)) (pairForm A) x := by
  let f (y : P) : ℝ × PairChart := (t y,b y,v₁ y,v₂ y)
  let swap (z : ℝ × PairChart) : ℝ × PairChart := (z.1,z.2.1,z.2.2.swap)
  have hs : DifferentiableAt ℝ swap (f x) := by dsimp [swap,Prod.swap]; fun_prop
  have he := hsym (f x) hunit hbase hne
  change (pairForm A (f x)).compContinuousLinearMap (fderiv ℝ f x) = _
  rw [← he]
  exact pull_comp_at _ (ht.prodMk (hb.prodMk (h₁.prodMk h₂))) hs

theorem pull_cylinder_symmetric (w : Extension H u v) {t : P → ℝ} {b : P → Base} {v₁ v₂ : P → E} {x : P}
    (ht : DifferentiableAt ℝ t x) (hb : DifferentiableAt ℝ b x) (h₁ : DifferentiableAt ℝ v₁ x)
    (h₂ : DifferentiableAt ℝ v₂ x) (hunit : t x ∈ Icc 0 1) (hbase : b x ∈ square) (hne : v₁ x ≠ v₂ x) :
    pull (fun y ↦ (t y,b y,v₁ y,v₂ y)) (pairForm w.form) x = pull (fun y ↦ (t y,b y,v₂ y,v₁ y)) (pairForm w.form) x :=
  pull_symmetric_pair w.symmetric ht hb h₁ h₂ hunit hbase hne

namespace CylinderSector

variable (s : CylinderSector P) {a f : Fin 4} (af : a ≠ f)

def longEdge (H : SmoothFamily p q) (i : Fin 4) : ThreeForm P :=
  infinityEdge (s.scale af) (s.escapeDirection af) (s.movedPoint H i)

def escapeEdge (H : SmoothFamily p q) (A : ThreeForm (ℝ × PolarChart)) {i j : Fin 4} (h : i ≠ j) : ThreeForm P :=
  if i = f then s.longEdge af H j else if j = f then s.longEdge af H i else s.edge A h

def openedPair (i j : Fin 4) (x : P) : ℝ × PairChart :=
  (s.time x,s.base x,s.openedPoint af i x,s.openedPoint af j x)

theorem openedPair_far_first {j : Fin 4} (hj : j ≠ f) : s.openedPair af f j =
    fun x ↦ (s.time x,s.base x,s.escapePoint af x,s.point j x) := by
  funext x
  simp [openedPair,openedPoint,hj]

theorem openedPair_far_last {i : Fin 4} (hi : i ≠ f) : s.openedPair af i f =
    fun x ↦ (s.time x,s.base x,s.point i x,s.escapePoint af x) := by
  funext x
  simp [openedPair,openedPoint,hi]

theorem openedPair_near {i j : Fin 4} (hi : i ≠ f) (hj : j ≠ f) : s.openedPair af i j = s.pair i j := by
  funext x
  simp [openedPair,openedPoint,pair,hi,hj]

theorem smoothAt_longEdge {R : ℝ} {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) (i : Fin 4) :
    ContDiffAt ℝ ∞ (s.longEdge af H i) x :=
  smoothAt_infinityEdge (s.smooth_scale af).contDiffAt (s.smoothAt_escapeDirection af hx)
    (s.smooth_movedPoint H i).contDiffAt (s.escape_residual_ne af H hx hg i)

theorem smoothAt_escapeEdge (w : Extension H u v) {R : ℝ} {x : P} (hx : s.valid x)
    (hg : s.escapeGood af H R x) {i j : Fin 4} (h : i ≠ j) : ContDiffAt ℝ ∞ (s.escapeEdge af H w.form h) x := by
  unfold escapeEdge
  split
  · exact s.smoothAt_longEdge af hx hg _
  split
  · exact s.smoothAt_longEdge af hx hg _
  · exact s.smoothAt_edge w _ hx

theorem escapePoint_near_ne {R : ℝ} {x : P} (hr : 0 < s.scale af x) (hg : s.escapeGood af H R x) (i : Fin 4) :
    s.point i x ≠ s.escapePoint af x := by
  intro he
  have hh := s.escapePoint_far_from af H hr hg i
  rw [he,sub_self,norm_zero] at hh
  exact (Real.exp_pos 1).not_gt hh

theorem escapeChord_germ {R : ℝ} (hR : 1 < R) {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x)
    (hr : 0 < s.scale af x) (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) (i : Fin 4) :
    (fun y ↦ exteriorDifference (H.slice (s.time y)) (s.base y,s.point i y,s.escapePoint af y)) =ᶠ[𝓝 x]
      (fun y ↦ s.escapePoint af y - s.movedPoint H i y) := by
  have hlarge := s.escapePoint_large af H hr hg
  have hY := (s.smoothAt_escapePoint af hx hr).continuousAt
  filter_upwards [hb,hY.norm.eventually_const_lt (hR.trans hlarge)] with y hy hY'
  obtain ⟨r,hr',hcollar⟩ := (H.slice (s.time y)).collar
  have hm := (hcollar (s.base y) hy (s.escapePoint af y) (hr'.trans hY')).1
  change s.escapePoint af y + (s.base y).1 • (_ - s.escapePoint af y) - s.movedPoint H i y = _
  rw [hm,sub_self,smul_zero,add_zero]

theorem longEdge_eq_pair (w : Extension H u v) {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) (hr : 0 < s.scale af x)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) (i : Fin 4) :
    s.longEdge af H i x = pull (fun y ↦ (s.time y,s.base y,s.point i y,s.escapePoint af y)) (pairForm w.form) x := by
  let F (y : P) : ℝ × PairChart := (s.time y,s.base y,s.point i y,s.escapePoint af y)
  let D (z : ℝ × PairChart) := exteriorDifference (H.slice z.1) z.2
  have hY := (s.smoothAt_escapePoint af hx hr).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F x := (s.smooth_time.differentiable (by simp) x).prodMk
    ((s.smooth_base.differentiable (by simp) x).prodMk ((s.smooth_point i).differentiable (by simp) x |>.prodMk hY))
  have hlarge := s.escapePoint_large af H hr hg
  have hne := s.escapePoint_near_ne af hr hg i
  have he : D ∘ F =ᶠ[𝓝 x] (fun y ↦ s.escapePoint af y - s.movedPoint H i y) :=
    s.escapeChord_germ af hR hx hg hr hb i
  change infinityEdge _ _ _ x = (pairForm w.form (F x)).compContinuousLinearMap (fderiv ℝ F x)
  rw [hext (F x) hx.1 hx.2.1 hne (lt_max_of_lt_right hlarge)]
  change infinityEdge _ _ _ x = pull F (pull D normalizedAngular) x
  rw [pull_comp_at _ hF ((smooth_familyDifference H).differentiable (by simp) _),pull_congr_nhds normalizedAngular he]
  exact infinityEdge_eq_longChord ((s.smooth_scale af).differentiable (by simp) _)
    ((s.smoothAt_escapeDirection af hx).differentiableAt (by simp))
    ((s.smooth_movedPoint H i).differentiable (by simp) _) hr (s.escape_residual_ne af H hx hg i)

theorem escapeEdge_eq_pair (w : Extension H u v) {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R)
    {x : P} (hx : s.valid x) (hg : s.escapeGood af H R x) (hpos : ∀ l, 0 < s.ratios x l)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) {i j : Fin 4} (h : i ≠ j) :
    s.escapeEdge af H w.form h x = pull (s.openedPair af i j) (pairForm w.form) x := by
  have hr : 0 < s.scale af x := sectorScale_pos _ hpos _
  by_cases hi : i = f
  · subst i
    have hj := h.symm
    rw [s.openedPair_far_first af hj]
    simp [escapeEdge]
    apply (s.longEdge_eq_pair af w hR hext hx hg hr hb j).trans
    apply pull_cylinder_symmetric w (s.smooth_time.differentiable (by simp) _) (s.smooth_base.differentiable (by simp) _)
      ((s.smooth_point j).differentiable (by simp) _) ((s.smoothAt_escapePoint af hx hr).differentiableAt (by simp)) hx.1 hx.2.1
    intro he
    have hlt := s.escapePoint_far_from af H hr hg j
    rw [he,sub_self,norm_zero] at hlt
    exact (Real.exp_pos 1).not_gt hlt
  by_cases hj : j = f
  · subst j
    rw [s.openedPair_far_last af hi]
    simpa [escapeEdge,hi] using s.longEdge_eq_pair af w hR hext hx hg hr hb i
  · rw [s.openedPair_near af hi hj]
    simpa [escapeEdge,hi,hj] using
      s.edge_eq_pair w.form h hx (s.points_separated h hx hpos)

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
