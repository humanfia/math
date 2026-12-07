import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeScales
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderCover

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeFlux.lean. -/

/-!
# Vanishing of the cutoff error on a one-point end

The chart is written in the original cylinder coordinates. A rectangular
box on which the escaping point satisfies the exterior inequalities has
a smooth extended graph form and zero coefficient on every cutoff face.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder Submission.Lib.DiskGraphCalculus
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux Submission.Lib.SectorCutoffIntegration
open Function Set Filter Topology
open scoped ContDiff

noncomputable section

theorem smooth_packConfiguration : ContDiff ℝ ∞ (fun d : Base × (Fin 4 → E) ↦ packConfiguration d.1 d.2) := by
  apply (contDiff_piLp 2).mpr
  intro i
  refine Fin.addCases (m := 2) (n := 16) (fun j ↦ ?_) (fun k ↦ ?_) i
  · fin_cases j <;> dsimp [packConfiguration,Fin.addCases] <;> fun_prop
  · simp only [packConfiguration,WithLp.ofLp_toLp,Fin.addCases_right]
    fun_prop

namespace CylinderSector

variable (s : CylinderSector (Coord 19)) {a f : Fin 4} (af : a ≠ f)
variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

def openedChart (x : Coord 19) : Coord 19 :=
  cylinderPack (s.time x) (packConfiguration (s.base x) (fun i ↦ s.openedPoint af i x))

theorem openedPair_chart (e : Fin 6) : cylinderEdge e ∘ s.openedChart af = s.openedPair af (firstVertex e) (lastVertex e) := by
  funext x
  simp only [comp_apply,cylinderEdge,openedChart,cylinderPack_time,cylinderSpace_pack,edgeProjection,
    parameter_packConfiguration,vertex_packConfiguration]
  rfl

theorem openedScale_chart (k : Fin 10) (x : Coord 19) : cylinderScale k (s.openedChart af x) = s.openedScale af k x := by
  simp only [cylinderScale,openedChart,cylinderSpace_pack,vertex_packConfiguration,openedScale]

theorem smoothAt_openedChart {x : Coord 19} (hx : s.valid x) (hr : 0 < s.scale af x) :
    ContDiffAt ℝ ∞ (s.openedChart af) x := by
  have hp (i : Fin 4) : ContDiffAt ℝ ∞ (s.openedPoint af i) x := by
    by_cases hi : i = f
    · simpa only [show s.openedPoint af i = s.escapePoint af by funext y; simp [openedPoint,hi]] using s.smoothAt_escapePoint af hx hr
    · simpa only [show s.openedPoint af i = s.point i by funext y; simp [openedPoint,hi]] using (s.smooth_point i).contDiffAt (x := x)
  exact smooth_cylinderPack.contDiffAt.comp x (s.smooth_time.contDiffAt.prodMk
    (smooth_packConfiguration.contDiffAt.comp x (s.smooth_base.contDiffAt.prodMk (contDiffAt_pi.mpr hp))))

theorem opened_injective {R : ℝ} {x : Coord 19} (hx : s.valid x) (hg : s.escapeGood af H R x)
    (hp : ∀ l, 0 < s.ratios x l) : Injective (fun i ↦ s.openedPoint af i x) := by
  have hr : 0 < s.scale af x := sectorScale_pos _ hp _
  have hne (i : Fin 4) : s.escapePoint af x ≠ s.point i x := by
    intro he
    have hh := s.escapePoint_far_from af H hr hg i
    rw [he,sub_self,norm_zero] at hh
    exact (Real.exp_pos 1).not_gt hh
  intro i j he
  by_contra hn
  by_cases hi : i = f
  · have hj : j ≠ f := fun hj ↦ hn (hi.trans hj.symm)
    exact hne j (by simpa only [openedPoint,ite_eq_left hi,ite_eq_right hj] using he)
  by_cases hj : j = f
  · exact hne i (by simpa only [openedPoint,ite_eq_right hi,ite_eq_left hj] using he.symm)
  · exact s.points_separated hn hx hp (by simpa only [openedPoint,ite_eq_right hi,ite_eq_right hj] using he)

theorem openedChart_mem {R : ℝ} {x : Coord 19} (hx : s.valid x) (hg : s.escapeGood af H R x)
    (hp : ∀ l, 0 < s.ratios x l) (ht : s.time x ∈ Ioo 0 1) (hb : s.base x ∈ openSquare) : s.openedChart af x ∈ openCylinder := by
  refine ⟨ht,?_,?_⟩
  · simpa only [openedChart,cylinderSpace_pack,parameter_packConfiguration] using hb
  · intro i j he
    apply s.opened_injective af hx hg hp
    simpa only [openedChart,cylinderSpace_pack,vertex_packConfiguration] using he

theorem numberedEscapeGraph_eq_pull (w : Extension H u v) {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R)
    {x : Coord 19} (hx : s.valid x) (hg : s.escapeGood af H R x) (hp : ∀ l, 0 < s.ratios x l)
    (hb : ∀ᶠ y in 𝓝 x, s.base y ∈ square) :
    s.numberedEscapeGraph af H w.form x = pullForm (s.openedChart af) (cylinderGraphForm w.form cylinderEdge) x := by
  let F (e : Fin 6) := pull (cylinderEdge e) (pairForm w.form) (s.openedChart af x)
  have hΦ := (s.smoothAt_openedChart af hx (sectorScale_pos _ hp _)).differentiableAt (by simp)
  have he (e) : s.escapeEdge af H w.form (endpoints_distinct e) x =
      (F e).compContinuousLinearMap (fderiv ℝ (s.openedChart af) x) := by
    rw [s.escapeEdge_eq_pair af w hR hext hx hg hp hb,← s.openedPair_chart af e]
    exact (pull_comp_at (pairForm w.form) hΦ ((smooth_cylinderEdge e).differentiable (by simp) _)).symm
  change numberedEdgeWedge finProdFinEquiv _ = (numberedEdgeWedge finProdFinEquiv F).compContinuousLinearMap (fderiv ℝ (s.openedChart af) x)
  apply (congrArg (numberedEdgeWedge (P := Coord 19) (finProdFinEquiv : Fin 6 × Fin 3 ≃ Fin 18)) (funext he)).trans
  exact reindexed_pull _ _

/-- A smooth extension of the physical graph across one opened end,
with vanishing normal coefficient on every face used by its cutoffs. -/
structure EscapeExtension (H : SmoothFamily p q) (A : ThreeForm (ℝ × PolarChart)) (R : ℝ) where
  form : Coord 19 → Coord 19 [⋀^Fin 18]→L[ℝ] ℝ
  smooth : ∀ {x}, s.valid x → s.escapeGood af H R x → ContDiffAt ℝ ∞ form x
  pull_eq : ∀ {x}, s.valid x → s.escapeGood af H R x → (∀ l, 0 < s.ratios x l) →
    (∀ᶠ y in 𝓝 x, s.base y ∈ square) →
    form x = pullForm (s.openedChart af) (cylinderGraphForm A cylinderEdge) x
  face : ∀ slots : Fin 3 ↪ Fin 19, (∀ x l, s.ratios x l = x (slots l)) →
    ∀ {k : Fin 3} {x : Coord 19}, s.valid x → x (slots k) = 0 →
    (k ∈ s.radialIndices af ∨ ∃ (i j : Fin 4) (h : i ≠ j), i ≠ f ∧ j ≠ f ∧ k ∈ s.radialIndices h) →
    normalCoefficients form (slots k) x = 0

def genuineEscapeExtension (w : Extension H u v) {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R) :
    s.EscapeExtension af H w.form R where
  form := s.numberedEscapeGraph af H w.form
  smooth := s.smoothAt_numberedEscapeGraph af w
  pull_eq := s.numberedEscapeGraph_eq_pull af w hR hext
  face := s.escape_normalCoefficient_zero af w.form

def HasEscapeExtensions (H : SmoothFamily p q) (A : ThreeForm (ℝ × PolarChart)) (R : ℝ) : Prop :=
  ∀ (s : CylinderSector (Coord 19)) {a f : Fin 4} (af : a ≠ f), Nonempty (s.EscapeExtension af H A R)

theorem hasEscapeExtensions_of_extension (w : Extension H u v) {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R) :
    HasEscapeExtensions H w.form R := fun s _ _ af ↦ ⟨s.genuineEscapeExtension af w hR hext⟩

private theorem openCylinder_graph_closed {A : ThreeForm (ℝ × PolarChart)}
    (hA : PolarFormSmooth A) (hc : PairFormClosed A) {y : Coord 19} (hy : y ∈ openCylinder) :
    DifferentiableAt ℝ (cylinderGraphForm A cylinderEdge) y ∧
      extDeriv (cylinderGraphForm A cylinderEdge) y = 0 :=
  graphForm_closed_of_regular hA hc cylinderEdge (fun e ↦ (smooth_cylinderEdge e).contDiffAt)
    (fun e ↦ ⟨⟨hy.1.1.le, hy.1.2.le⟩, closed_base_of_open hy.2.1, hy.2.2.ne (endpoints_distinct e)⟩)

private theorem EscapeExtension.pull_on_open_base {A : ThreeForm (ℝ × PolarChart)} {R : ℝ}
    (B : s.EscapeExtension af H A R) {x : Coord 19} (hx : s.valid x ∧ s.escapeGood af H R x)
    (hp : ∀ l, 0 < s.ratios x l) (hb : s.base x ∈ openSquare) :
    B.form x = pullForm (s.openedChart af) (cylinderGraphForm A cylinderEdge) x := by
  have ho : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  exact B.pull_eq hx.1 hx.2 hp
    (((s.smooth_base.continuous.continuousAt).eventually (ho.mem_nhds hb)).mono fun _ ↦ closed_base_of_open)

private theorem at_escape_slot (slots : Fin 3 ↪ Fin 19) (P : Fin 19 → Prop)
    (hp : ∀ k, (k ∈ s.radialIndices af ∨
      ∃ (i j : Fin 4) (h : i ≠ j), i ≠ f ∧ j ≠ f ∧ k ∈ s.radialIndices h) → P (slots k))
    {j : Fin 10} {i : Fin 19} (hi : i ∈ s.escapeSlots af slots j) : P i := by
  obtain ⟨k, rfl, hk⟩ := s.escapeSlots_radial af slots hi
  exact hp k hk

private theorem EscapeExtension.normal_on_slot {A : ThreeForm (ℝ × PolarChart)} {R : ℝ}
    (B : s.EscapeExtension af H A R) (slots : Fin 3 ↪ Fin 19)
    (hr : ∀ x l, s.ratios x l = x (slots l)) {j : Fin 10} {i : Fin 19}
    (hi : i ∈ s.escapeSlots af slots j) {x : Coord 19} (hx : s.valid x) (hz : x i = 0) :
    normalCoefficients B.form i x = 0 :=
  s.at_escape_slot af slots (fun l ↦ x l = 0 → normalCoefficients B.form l x = 0)
    (fun _ hk hzero ↦ B.face slots hr hx hzero hk) hi hz

/-- The absolute global cutoff error on an injective one-point-end box
tends to zero, including its intersections with all finite collision strata. -/
theorem escape_cutoff_error_of_extension {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A) (hc : PairFormClosed A)
    {R : ℝ} (endForm : s.EscapeExtension af H A R)
    (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l)) {lo hi : Coord 19}
    (hlo : ∀ k, lo (slots k) = 0) (hK : ∀ x ∈ Icc lo hi, s.valid x ∧ s.escapeGood af H R x)
    (hparam : ∀ x ∈ openBox lo hi, s.time x ∈ Ioo 0 1 ∧ s.base x ∈ openSquare)
    (hinj : InjOn (s.openedChart af) (openBox lo hi))
    (χ : ℕ → Coord 19 → ℝ) (hχ : ∀ m x, x ∈ openCylinder → DifferentiableAt ℝ (χ m) x)
    (hcut : ∀ m x, x ∈ openCylinder → χ m x = ∏ j, Real.smoothTransition (m + Real.log (cylinderScale j x))) :
    Tendsto (integralCutoffError (n := 18) (s.openedChart af '' openBox lo hi) (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0) := by
  have hsub : openBox lo hi ⊆ Icc lo hi := fun _ hx ↦ ⟨fun i ↦ (hx i trivial).1.le,fun i ↦ (hx i trivial).2.le⟩
  have hp {x : Coord 19} (hx : x ∈ openBox lo hi) (l) : 0 < s.ratios x l := hr x l ▸ (hlo l ▸ (hx _ trivial).1)
  have hopen {x : Coord 19} (hx : x ∈ openBox lo hi) : s.openedChart af x ∈ openCylinder :=
    s.openedChart_mem af (hK x (hsub hx)).1 (hK x (hsub hx)).2 (hp hx) (hparam x hx).1 (hparam x hx).2
  have hs (j) (_ : j ∈ (Finset.univ : Finset (Fin 10))) (i) (hi' : i ∈ s.escapeSlots af slots j) : lo i = 0 :=
    s.at_escape_slot af slots (fun l ↦ lo l = 0) (fun k _ ↦ hlo k) hi'
  have hecut (m : ℕ) : EqOn (fun y ↦ ∏ j ∈ (Finset.univ : Finset (Fin 10)), logCut m (s.escapeSlots af slots j) (s.escapeLogUnit af j) y)
      (χ m ∘ s.openedChart af) (openBox lo hi) := by
    intro x hx
    simp only [Function.comp_apply,hcut _ _ (hopen hx),openedScale_chart]
    exact Finset.prod_congr rfl fun j _ ↦ s.escape_logCut af slots hr (hK x (hsub hx)).1 (hK x (hsub hx)).2 (hp hx) m j
  exact integralCutoffError_on_image (n := 18) (ι := Fin 10) Finset.univ (s.escapeSlots af slots) (a := lo) (b := hi) hs
    (s.escapeLogUnit af) (fun j _ x hx ↦ (s.smoothAt_escapeLogUnit af j (hK x hx).1).of_le (by simp))
    (s.openedChart af) (fun x hx ↦ s.smoothAt_openedChart af (hK x (hsub hx)).1 (sectorScale_pos _ (hp hx) _))
    hinj (A := cylinderGraphForm A cylinderEdge) (B := endForm.form) (fun _ hx ↦ openCylinder_graph_closed hA hc (hopen hx))
    (fun x hx ↦ (endForm.smooth (hK x hx).1 (hK x hx).2).of_le (by simp))
    (fun x hx ↦ EscapeExtension.pull_on_open_base s af endForm (hK x (hsub hx)) (hp hx) (hparam x hx).2)
    (fun _ _ _ hi x hx hz ↦ EscapeExtension.normal_on_slot s af endForm slots hr hi (hK x hx).1 hz)
    χ (fun m _ hx ↦ hχ m _ (hopen hx)) hecut

theorem escape_cutoff_error_on_box (w : Extension H u v) {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R)
    (slots : Fin 3 ↪ Fin 19) (hr : ∀ x l, s.ratios x l = x (slots l)) {lo hi : Coord 19}
    (hlo : ∀ k, lo (slots k) = 0) (hK : ∀ x ∈ Icc lo hi, s.valid x ∧ s.escapeGood af H R x)
    (hparam : ∀ x ∈ openBox lo hi, s.time x ∈ Ioo 0 1 ∧ s.base x ∈ openSquare)
    (hinj : InjOn (s.openedChart af) (openBox lo hi))
    (χ : ℕ → Coord 19 → ℝ) (hχ : ∀ m x, x ∈ openCylinder → DifferentiableAt ℝ (χ m) x)
    (hcut : ∀ m x, x ∈ openCylinder → χ m x = ∏ j, Real.smoothTransition (m + Real.log (cylinderScale j x))) :
    Tendsto (integralCutoffError (n := 18) (s.openedChart af '' openBox lo hi) (cylinderGraphForm w.form cylinderEdge) χ) atTop (𝓝 0) :=
  s.escape_cutoff_error_of_extension af w.smooth w.closed (s.genuineEscapeExtension af w hR hext)
    slots hr hlo hK hparam hinj χ hχ hcut

end CylinderSector

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
