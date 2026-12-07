import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, PowerCorrection.lean. -/

/-!
# Correcting the edge form of a powered direction map

The angular pullback plus the exterior derivative of the extended primitive
has degree times the usual angular form on each prescribed face. Pullbacks
to ordinary pairs use the same polar chart as the configuration integral.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PowerCorrection

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison
open Set Filter Topology NormedSpace
open Submission.Lib Submission.Lib.TetrahedronIntegral
open Submission.Lib.TetrahedronDegree (poweredDirection DirectionMap)
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PoweredPrimitive (alpha Primitive)
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p : SmoothLoop} (G : DirectionMap p) (b : Primitive G.degree)

def direction := G.toFun ∘ CanonicalPolar.normalizePolar

theorem smooth_direction {z : PolarChart} (hz : CanonicalPolar.Valid z) : ContDiffAt ℝ ∞ (direction G) z :=
  (G.smooth (CanonicalPolar.normalizePolar z) hz.1 hz.2.1 (norm_normalize hz.2.2)).comp z (CanonicalPolar.smooth_normalizePolar hz.2.2)

theorem direction_ne {z : PolarChart} (hz : CanonicalPolar.Valid z) : direction G z ≠ 0 := by
  have hn : ‖direction G z‖ = 1 := G.unit _ hz.1 hz.2.1 (norm_normalize hz.2.2)
  intro he
  simp [he] at hn

theorem direction_pair : direction G ∘ LocalPropagator.polarCoords = TetrahedronDegree.onPair G.toFun := by
  funext z
  simp [direction,CanonicalPolar.normalizePolar,LocalPropagator.polarCoords,TetrahedronDegree.onPair]

def raw := Prism.pull (direction G) alpha

theorem raw_regular {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    FamilyInterpolation.Regular (raw G) z :=
  FamilyInterpolation.regular_angular (smooth_direction G hz) (direction_ne G hz)

theorem valid_coords {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    CanonicalPolar.Valid (LocalPropagator.polarCoords z) :=
  ⟨hq,norm_nonneg _,(normalize_eq_zero_iff _).not.mpr (sub_ne_zero.mpr hd.symm)⟩

theorem raw_pair {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    interior (raw G) z = interior (pull G.toFun alpha) z := by
  have hz := valid_coords hq hd
  change Prism.pull LocalPropagator.polarCoords (raw G) z = Prism.pull LocalPropagator.polarCoords (Prism.pull G.toFun alpha) z
  unfold raw
  rw [Prism.pull_comp _ ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))
    ((smooth_direction G hz).differentiableAt (by simp)),direction_pair,
    Prism.pull_comp _ ((LocalPropagator.smooth_polarCoords hd).differentiableAt (by simp))
      ((G.smooth (LocalPropagator.polarCoords z) hq (norm_nonneg _) (norm_normalize (sub_ne_zero.mpr hd.symm))).differentiableAt (by simp))]
  rfl

def adjusted : ThreeForm PolarChart := raw G + extDeriv (RayExtension.lift p b.form)

theorem regular_adjusted {z : PolarChart} (hz : CanonicalPolar.Valid z) :
    FamilyInterpolation.Regular (adjusted G b) z := by
  have hs := RayExtension.regular p b.smooth hz.1 hz.2.2
  exact (raw_regular G hz).sum ⟨IntervalPrimitive.smooth_d hs,extDeriv_extDeriv_apply hs (by simp)⟩

theorem test {f : X → PolarChart} {x : X} (hf : ContDiffAt ℝ ∞ f x) (hz : CanonicalPolar.Valid (f x)) :
    Prism.pull f (adjusted G b) x =
      Prism.pull (direction G ∘ f) alpha x + extDeriv (Prism.pull f (RayExtension.lift p b.form)) x := by
  rw [adjusted,RayForms.pull_add,Pi.add_apply,raw,Prism.pull_comp _ (hf.differentiableAt (by simp))
      ((smooth_direction G hz).differentiableAt (by simp)),Prism.extDeriv_pull hf (RayExtension.regular p b.smooth hz.1 hz.2.2)]

theorem boundary {f : X → PolarChart} {v : X → E} {S : Set X} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hz : CanonicalPolar.Valid (f x)) (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0)
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (hg : EqOn (direction G ∘ f) (poweredDirection G.degree ∘ v) S)
    (hl : EqOn (Prism.pull f (RayExtension.lift p b.form)) (RayForms.ray b.form v) S) :
    Prism.pull f (adjusted G b) x = (G.degree:ℝ) • Prism.pull v alpha x := by
  rw [test G b hf hz,RayForms.pull_eqOn alpha (((smooth_direction G hz).comp x hf).differentiableAt (by simp))
    (((PoweredPrimitive.smooth_power G.degree hn).comp x hv).differentiableAt (by simp)) hs hx hg,
    IntervalPrimitive.extDeriv_congr hx hs (Prism.smooth_pull hf (RayExtension.regular p b.smooth hz.1 hz.2.2))
      (RayForms.regular_ray b.smooth hv hn) hl,PoweredPrimitive.on_ray b G.degree_even hv hn]
  abel

def distinct : Set (E × E) := {w | w.1 ≠ w.2}

theorem open_distinct : IsOpen distinct := isOpen_ne_fun continuous_fst continuous_snd

theorem unique_square : UniqueDiffOn ℝ square := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one

theorem test_congr {f g : X → PolarChart} {S : Set X} {x : X}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (hv : CanonicalPolar.Valid (f x)) (hw : CanonicalPolar.Valid (g x))
    (hs : UniqueDiffWithinAt ℝ S x) (hx : x ∈ S)
    (hm : EqOn (direction G ∘ f) (direction G ∘ g) S)
    (hl : EqOn (Prism.pull f (RayExtension.lift p b.form)) (Prism.pull g (RayExtension.lift p b.form)) S) :
    Prism.pull f (adjusted G b) x = Prism.pull g (adjusted G b) x := by
  have hd := RayForms.pull_eqOn alpha (((smooth_direction G hv).comp x hf).differentiableAt (by simp))
    (((smooth_direction G hw).comp x hg).differentiableAt (by simp)) hs hx hm
  have he := IntervalPrimitive.extDeriv_congr hx hs
    (Prism.smooth_pull hf (RayExtension.regular p b.smooth hv.1 hv.2.2))
    (Prism.smooth_pull hg (RayExtension.regular p b.smooth hw.1 hw.2.2)) hl
  exact (test G b hf hv).trans ((congrArg₂ (· + ·) hd he).trans (test G b hg hw).symm)

theorem symmetric {z : PairChart} (hq : z.1 ∈ square) (hd : z.2.1 ≠ z.2.2) :
    Prism.pull ExteriorModel.swap (interior (adjusted G b)) z = interior (adjusted G b) z := by
  let c := LocalPropagator.polarCoords
  let s := ExteriorModel.swap
  have hj := ExteriorModel.smooth_swap.contDiffAt (x := z)
  have hc := LocalPropagator.smooth_polarCoords (z := z) hd
  have hc' := LocalPropagator.smooth_polarCoords (z := s z) hd.symm
  have hz : z ∈ square ×ˢ distinct := ⟨hq,hd⟩
  refine (Prism.pull_comp (f := s) (g := c) (adjusted G b) (hj.differentiableAt (by simp))
    (hc'.differentiableAt (by simp))).trans ?_
  apply test_congr G b (f := c ∘ s) (g := c) (hc'.comp z hj) hc (valid_coords (z := s z) hq hd.symm)
    (valid_coords hq hd) ((unique_square.prod open_distinct.uniqueDiffOn) z hz) hz
  · intro y hy
    exact (congrFun (direction_pair G) (s y)).trans ((G.symmetric y hy.1 hy.2).trans (congrFun (direction_pair G) y).symm)
  · intro y hy
    have he := RayExtension.symmetric p b.form (z := y) hy.1 hy.2
    exact (Prism.pull_comp (f := s) (g := c) (RayExtension.lift p b.form) (ExteriorModel.smooth_swap.differentiable (by simp) y)
      ((LocalPropagator.smooth_polarCoords (z := s y) (Ne.symm hy.2)).differentiableAt (by simp))).symm.trans he

theorem collision_value {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    direction G (FamilyCollision.normalizedCollision z) = poweredDirection G.degree (RayExtension.framed p z) := by
  change G.toFun (z.1,z.2.1,0,normalize (normalize z.2.2)) = _
  rw [normalize_normalize,G.collision z.1 hq z.2.1 _ (norm_normalize hu)]
  simp only [TetrahedronDegree.poweredDirection,RayExtension.framed,LocalPropagator.normalize_apply_normalize]

theorem collision {z : PairChart} (hq : z.1 ∈ square) (hu : z.2.2 ≠ 0) :
    Prism.pull FamilyCollision.normalizedCollision (adjusted G b) z =
      (G.degree:ℝ) • Prism.pull (RayExtension.framed p) alpha z := by
  let U : Set (E × E) := {w | w.2 ≠ 0}
  have hopen : IsOpen U := isOpen_ne_fun continuous_snd continuous_const
  have hz : z ∈ square ×ˢ U := ⟨hq,hu⟩
  apply boundary G b (FamilyCollision.smooth_normalizedCollision hu)
    ⟨hq,le_rfl,(normalize_eq_zero_iff _).not.mpr hu⟩ (RayExtension.smooth_framed p).contDiffAt (RayExtension.ne_framed p hq hu)
    ((unique_square.prod hopen.uniqueDiffOn) z hz) hz
  · exact fun _ hy ↦ collision_value G hy.1 hy.2
  · exact fun _ hy ↦ RayExtension.collision p b.form hy.1 hy.2

theorem given_side (i : Fin 4) :
    TetrahedronDegree.SideValue G.degree G.toFun (ExteriorModel.sideCurve i) (ExteriorModel.sideMotion p i) := by
  fin_cases i
  · exact G.bottom
  · exact G.top
  · exact G.left
  · exact G.right

theorem side_value (i : Fin 4) {z : ℝ × E × E} (ht : z.1 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    direction G (LocalPropagator.polarCoords (PairFormRegion.side i z)) =
      poweredDirection G.degree (RayExtension.seam p i z) := by
  rw [show direction G (LocalPropagator.polarCoords (PairFormRegion.side i z)) =
    TetrahedronDegree.onPair G.toFun (PairFormRegion.side i z) from congrFun (direction_pair G) _]
  unfold RayExtension.seam
  rw [ExteriorModel.exterior_side]
  exact given_side G i z.1 ht _ _ hd

theorem side (i : Fin 4) {z : ℝ × E × E} (ht : z.1 ∈ Icc 0 1) (hd : z.2.1 ≠ z.2.2) :
    Prism.pull (PairFormRegion.side i) (interior (adjusted G b)) z =
      (G.degree:ℝ) • Prism.pull (RayExtension.seam p i) alpha z := by
  let j := PairFormRegion.side i
  have hj := (PairPrimitives.smooth_side i).contDiffAt (x := z)
  have hc := LocalPropagator.smooth_polarCoords (z := j z) hd
  have hz : z ∈ Icc 0 1 ×ˢ distinct := ⟨ht,hd⟩
  change Prism.pull j (Prism.pull LocalPropagator.polarCoords (adjusted G b)) z = _
  rw [Prism.pull_comp _ (hj.differentiableAt (by simp)) (hc.differentiableAt (by simp))]
  apply boundary G b (hc.comp z hj) (valid_coords (z := j z) (CanonicalPolar.side_mem i ht) hd)
    (RayExtension.smooth_seam p i).contDiffAt (RayExtension.ne_seam p i ht hd)
    ((uniqueDiffOn_Icc_zero_one.prod open_distinct.uniqueDiffOn) z hz) hz
  · exact fun _ hy ↦ side_value G i hy.1 hy.2
  · intro y hy
    exact (Prism.pull_comp _ ((PairPrimitives.smooth_side i).differentiable (by simp) y)
      ((LocalPropagator.smooth_polarCoords (z := j y) hy.2).differentiableAt (by simp))).symm.trans (RayExtension.side p b.form i hy.1 hy.2)

theorem exterior : ∃ R > (1:ℝ), ∀ z : PairChart, z.1 ∈ square → z.2.1 ≠ z.2.2 →
    R < ExteriorModel.extent z → interior (adjusted G b) z = (G.degree:ℝ) • Prism.pull (exteriorDifference p) alpha z := by
  obtain ⟨r,hr,he⟩ := G.exterior
  let R := max 14 r
  refine ⟨R,hr.trans_le (le_max_right ..),?_⟩
  intro z hq hd hf
  let U : Set (E × E) := distinct ∩ {w | R < max ‖w.1‖ ‖w.2‖}
  have ho : IsOpen U := open_distinct.inter (isOpen_lt continuous_const (by fun_prop))
  have hz : z ∈ square ×ˢ U := ⟨hq,hd,hf⟩
  apply boundary G b (LocalPropagator.smooth_polarCoords hd) (valid_coords hq hd)
    (ExteriorModel.smooth_exteriorDifference p).contDiffAt (RayExtension.ne_exterior p hq hd ((le_max_left ..).trans_lt hf))
    ((unique_square.prod ho.uniqueDiffOn) z hz) hz
  · intro y hy
    exact (congrFun (direction_pair G) y).trans (he y hy.1 hy.2.1 ((le_max_right ..).trans_lt hy.2.2))
  · exact fun y hy ↦ RayExtension.exterior p b.form hy.1 hy.2.1 ((le_max_left ..).trans_lt hy.2.2)

theorem degree_ne : (G.degree:ℝ) ≠ 0 := by exact_mod_cast G.degree_pos.ne'

def normalized : ThreeForm PolarChart := (G.degree:ℝ)⁻¹ • adjusted G b

theorem normalized_pair : interior (normalized G b) = (G.degree:ℝ)⁻¹ • interior (adjusted G b) :=
  RayForms.pull_scalar LocalPropagator.polarCoords _ _

theorem normalized_side (i : Fin 4) :
    SideTrace (normalized G b) (ExteriorModel.sideCurve i) (ExteriorModel.sideMotion p i) := by
  intro z ht hd
  change Prism.pull (PairFormRegion.side i) (interior (normalized G b)) z = _
  rw [normalized_pair,RayForms.pull_scalar,Pi.smul_apply,side G b i ht hd,inv_smul_smul₀ (degree_ne G)]
  unfold RayExtension.seam
  rw [ExteriorModel.exterior_side]
  rfl

/-- Dividing the corrected form by the positive boundary degree yields an
ordinary normalized propagator for the same loop. -/
def propagator : Propagator p where
  form := normalized G b
  smooth z hq hr hu := contDiffAt_const.smul (regular_adjusted G b
    (z := z) ⟨hq,hr,norm_ne_zero_iff.mp (hu ▸ one_ne_zero)⟩).1
  closed z hq hd := by
    have h := (regular_adjusted G b (valid_coords hq hd)).pullback (LocalPropagator.smooth_polarCoords hd)
    rw [normalized_pair,extDeriv_smul]
    change _ • extDeriv (pull LocalPropagator.polarCoords (adjusted G b)) z = 0
    rw [h.2,smul_zero]
  symmetric z hq hd := by
    change Prism.pull ExteriorModel.swap (interior (normalized G b)) z = _
    rw [normalized_pair,RayForms.pull_scalar,Pi.smul_apply,symmetric G b hq hd]
    rfl
  collision z hq hu := by
    change Prism.pull FamilyCollision.normalizedCollision ((G.degree:ℝ)⁻¹ • adjusted G b) z = _
    rw [RayForms.pull_scalar,Pi.smul_apply,collision G b hq hu,inv_smul_smul₀ (degree_ne G)]
    rfl
  exterior := by
    obtain ⟨R,hR,he⟩ := exterior G b
    refine ⟨R,hR,?_⟩
    intro z hq hd hf
    rw [normalized_pair,Pi.smul_apply,he z hq hd hf,inv_smul_smul₀ (degree_ne G)]
    rfl
  bottom := normalized_side G b 0
  top := normalized_side G b 1
  left := normalized_side G b 2
  right := normalized_side G b 3

theorem adjusted_eq : adjusted G b = (G.degree:ℝ) • (propagator G b).form :=
  (smul_inv_smul₀ (degree_ne G) (adjusted G b)).symm

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.PowerCorrection
