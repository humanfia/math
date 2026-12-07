-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/FramedShell.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FramedEvaluation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.AnnularWindow

/-! Compatible square and smooth coordinates for the full family of concentric
tori about a smooth knot. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus
open Submission.Lib.MeridianModels (Tube)
open Submission.Lib.KnotTrace (radius IsZeroFraming)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (radius_zero radius_eq_zero radius_nonneg circle_compact)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
open Submission.Lib.RoundTubeGeometry (squareRound squareRound_source squareRound_image normal_squareRound mem_tube)
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tube_continuousOn tubeDomain)
open Submission.Obl.Piccirillo__placeDrillOnMeridianFiber (radiusDisk_compact)

theorem tubeShell_image_level {D : Set R3} (e : Chart D) (r : unitInterval) :
    range (tubeShell e r) = e.coord '' {x ∈ tube | depth x = (r:ℝ)} := by
  ext y
  constructor
  · rintro ⟨a,rfl⟩
    let x := coordinates.symm (radial (r,a))
    refine ⟨x.val,⟨x.property,?_⟩,rfl⟩
    rw [← coordinates_depth x,show coordinates x = radial (r,a) from coordinates.apply_symm_apply _,norm_radial]
  · rintro ⟨x,⟨ht,hx⟩,rfl⟩
    let z : tube := ⟨x,ht⟩
    obtain ⟨⟨s,a⟩,es⟩ := radial_surjective (coordinates z)
    have sr : s = r := Subtype.ext ((norm_radial (s,a)).symm.trans
      ((congrArg (fun p : Square × Disk => ‖p.2.val‖) es).trans ((coordinates_depth z).trans hx)))
    subst s
    exact ⟨a,congrArg (fun w : tube => e.coord w.val) (coordinates.symm_apply_eq.mpr es)⟩

def framedSolid (t : Tube) (r : ℝ) : Set R3 := t '' (circle1 ×ˢ {v | radius v ≤ r})

theorem framedSolid_mono (t : Tube) {a b : ℝ} (h : a ≤ b) :
    framedSolid t a ⊆ framedSolid t b :=
  image_mono fun _ hx => ⟨hx.1, le_trans hx.2 h⟩

theorem framedEval_mem_solid (t : Tube) {p : ℂ × ℂ} {a : ℝ} (unit : ‖p.1‖ = 1)
    (rad : ‖p.2‖ ≤ a) (h2 : a < 2) : framedEval t p ∈ framedSolid t a := by
  rw [framedEval_eq t unit]
  refine ⟨complexParameters p, ⟨(framed_parameter_domain unit (rad.trans_lt h2)).1, ?_⟩, rfl⟩
  change radius (Complex.equivRealProdCLM p.2) ≤ a
  rwa [Submission.Obl.Piccirillo__normalSectionOfZeroFraming.radius_norm,
    Complex.equivRealProdCLM.symm_apply_apply]

/-- Shrink a zero-framed tube inside any open neighborhood of its core. -/
theorem framedSolid_small {J : Knot} {t : Tube} (ht : IsZeroFraming J t) {U : Set R3}
    (openU : IsOpen U) (coreU : range J.curve ⊆ U) :
    ∃ k : ℝ, 0 < k ∧ k < 1 ∧ framedSolid t k ⊆ U := by
  let B := {v : Plane | radius v ≤ 1}
  let o : B := ⟨0,by change radius 0 ≤ 1; rw [radius_zero]; norm_num⟩
  let f (p : circle1 × B) := t (p.1.val,p.2.val)
  have cf : Continuous f := (tube_continuousOn ht).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
    (fun p => ⟨p.1.property,lt_of_le_of_lt p.2.property (by norm_num : (1:ℝ)<2)⟩)
  let := isCompact_iff_compactSpace.mp circle_compact
  have atCore : (univ : Set circle1) ×ˢ ({o} : Set B) ⊆ f ⁻¹' U := by
    rintro ⟨u,v⟩ ⟨_,hv⟩
    obtain rfl : v = o := hv
    exact coreU (ht.2.2.2.1 ▸ mem_image_of_mem (fun a => t (a,0)) u.property)
  obtain ⟨V,W,_,hw,allV,ow,sub⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (openU.preimage cf) atCore
  obtain ⟨ε,hε,hW⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (ow (mem_singleton o)))
  let k := min (ε/2) (1/2)
  have hk : 0 < k := lt_min (half_pos hε) (by norm_num)
  have hk1 : k < 1 := (min_le_right ..).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨k,hk,hk1,?_⟩
  rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
  let w : B := ⟨v,le_trans hv hk1.le⟩
  apply sub (a := (⟨u,hu⟩,w))
  refine ⟨allV (mem_univ _),hW ?_⟩
  change dist v 0 < ε
  rw [dist_zero_right]
  exact ((Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.norm_le_radius v).trans
    (le_trans hv (min_le_left ..))).trans_lt (half_lt_self hε)

private theorem square_chart_on_disk (u : Square × Disk) :
    Submission.Lib.SquareTubeGeometry.squareChart.symm (coordinates.symm u).val = (u.1,u.2.val) := by
  let sc := Submission.Lib.SquareTubeGeometry.squareChart
  have forward : sc (u.1,u.2.val) = (coordinates.symm u).val := by
    ext i
    fin_cases i <;> rfl
  exact (congrArg sc.symm forward).symm.trans (sc.left_inv (disk_radius_pos u.2))

private theorem framedRead_on_shell {k : ℝ} (hk : 0 < k) (hk1 : k < 1)
    (r : unitInterval) (p : Rim) : ∃ w : ℂ, ‖w‖ = k * (r:ℝ) ∧
      complexParameters ((Submission.Lib.RoundTubeGeometry.squareAngle p.1:ℂ),w) =
        framedRead (squareRound hk (coordinates.symm (radial (r,p))).val) := by
  let u := radial (r,p)
  let x := coordinates.symm u
  let b := framedRead (squareRound hk x.val)
  let w := Complex.equivRealProdCLM.symm b.2
  have xc : coordinates x = u := coordinates.apply_symm_apply u
  have xd : depth x.val = (r:ℝ) := (coordinates_depth x).symm.trans
    ((congrArg (fun z : Square × Disk => ‖z.2.val‖) xc).trans (norm_radial (r,p)))
  have normW : ‖w‖ = k * (r:ℝ) :=
    (Submission.Obl.Piccirillo__normalSectionOfZeroFraming.radius_norm b.2).symm.trans
      ((framedRead_radius _).trans ((normal_squareRound hk hk1 x.property).trans (congrArg (k * ·) xd)))
  have coord : Submission.Lib.SquareTubeGeometry.squareChart.symm x.val = (u.1,u.2.val) := square_chart_on_disk u
  have eq : (Submission.Lib.SquareTubeGeometry.squareChart.symm x.val).1 = p.1 :=
    congrArg (fun z : Square × (ℝ × ℝ) => z.1) coord
  have ang := (squareRound_read_angle hk hk1 x.property).trans
    (congrArg (fun z : Square => Complex.equivRealProdCLM (Submission.Lib.RoundTubeGeometry.squareAngle z:ℂ)) eq)
  exact ⟨w,normW,Prod.ext ang.symm (Complex.equivRealProdCLM.apply_symm_apply b.2)⟩

/-- The chart has the given knot as its mark. Its angular shells are precisely
the physical round normal levels throughout the tube. -/
theorem chart_of_framed_tube_coordinates {J : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    ∃ e : Chart univ, e.mark = range J.curve ∧ e.carrier = framedSolid t k ∧
      (∀ r : unitInterval, range (tubeShell e r) = framedLevel t (k * (r:ℝ))) ∧
      ∀ (r : unitInterval) (p : Rim), ∃ w : ℂ, ‖w‖ = k * (r:ℝ) ∧
        tubeShell e r p = framedEval t ((Submission.Lib.RoundTubeGeometry.squareAngle p.1:ℂ),w) := by
  obtain ⟨c,source,agree⟩ := framed_round_chart ht
  let sq := squareRound hk
  have readRadius {x : R3} (hx : x ∈ tube) : radius (framedRead (sq x)).2 = k * depth x :=
    (framedRead_radius _).trans (normal_squareRound hk hk1 hx)
  have bound {x : R3} (hx : x ∈ tube) : k * depth x ≤ k := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show depth x ≤ 1 from hx) hk.le
  have inC {x : R3} (hx : x ∈ tube) : sq x ∈ framedRoundDomain :=
    (normal_squareRound hk hk1 hx).trans_lt ((bound hx).trans_lt hk1)
  let T := sq.trans c
  have src : tube ⊆ T.source := fun x hx => ⟨squareRound_source hk hk1 hx,source.symm ▸ inC hx⟩
  let e : Chart univ := ⟨T,src,by simp⟩
  have formula {x : R3} (hx : x ∈ tube) : e.coord x = t (framedRead (sq x)) := agree (inC hx)
  have realize {u v : Plane} (hu : u ∈ circle1) (hv : radius v ≤ k) :
      ∃ x ∈ tube, framedRead (sq x) = (u,v) := by
    obtain ⟨y,eq,ny⟩ := framedRead_realizes hu (hv.trans_lt hk1)
    have hit : y ∈ squareRound hk '' tube := by
      rw [squareRound_image hk hk1]
      exact (mem_tube hk.le).mpr (ny.trans_le hv)
    obtain ⟨x,hx,ex⟩ := hit
    exact ⟨x,hx,(congrArg framedRead ex).trans eq⟩
  refine ⟨e,?_,?_,?_,?_⟩
  · rw [← ht.2.2.2.1]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have xT : x ∈ tube := (show depth x = 0 from hx).le.trans zero_le_one
      have zero : (framedRead (sq x)).2 = 0 := radius_eq_zero.mp (by rw [readRadius xT,show depth x = 0 from hx,mul_zero])
      have fix : ((framedRead (sq x)).1,(0:Plane)) = framedRead (sq x) := Prod.ext rfl zero.symm
      exact ⟨(framedRead (sq x)).1,framedRead_angle _,(congrArg t fix).trans (formula xT).symm⟩
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,hx,eq⟩ := realize hu (radius_zero.le.trans hk.le)
      have eq0 : k * depth x = 0 := (readRadius hx).symm.trans
        ((congrArg (fun p : Plane × Plane => radius p.2) eq).trans radius_zero)
      exact ⟨x,(mul_eq_zero.mp eq0).resolve_left hk.ne',(formula hx).trans (congrArg t eq)⟩
  · ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,⟨framedRead_angle _,(readRadius hx).trans_le (bound hx)⟩,(formula hx).symm⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      obtain ⟨x,hx,eq⟩ := realize hu hv
      exact ⟨x,hx,(formula hx).trans (congrArg t eq)⟩
  · intro r
    rw [tubeShell_image_level]
    ext z
    constructor
    · rintro ⟨x,⟨hx,hr⟩,rfl⟩
      exact ⟨_,⟨framedRead_angle _,(readRadius hx).trans (congrArg (k * ·) hr)⟩,(formula hx).symm⟩
    · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
      change radius v = k * (r:ℝ) at hv
      have limit : radius v ≤ k := hv.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left r.property.2 hk.le)
      obtain ⟨x,hx,eq⟩ := realize hu limit
      have radEq := (readRadius hx).symm.trans ((congrArg (fun p : Plane × Plane => radius p.2) eq).trans hv)
      exact ⟨x,⟨hx,mul_left_cancel₀ hk.ne' radEq⟩,(formula hx).trans (congrArg t eq)⟩
  · intro r p
    obtain ⟨w,normW,enc⟩ := framedRead_on_shell hk hk1 r p
    have eval := (framedEval_eq t (p := ((Submission.Lib.RoundTubeGeometry.squareAngle p.1:ℂ),w))
      (Circle.norm_coe _)).trans (congrArg t enc)
    exact ⟨w,normW,(formula (coordinates.symm (radial (r,p))).property).trans eval.symm⟩

theorem chart_of_framed_tube {J : Knot} {t : Tube} (ht : IsZeroFraming J t)
    {k : ℝ} (hk : 0 < k) (hk1 : k < 1) :
    ∃ e : Chart univ, e.mark = range J.curve ∧ e.carrier = framedSolid t k ∧
      ∀ r : unitInterval, range (tubeShell e r) = framedLevel t (k * (r:ℝ)) := by
  obtain ⟨e,core,solid,level,_⟩ := chart_of_framed_tube_coordinates ht hk hk1
  exact ⟨e,core,solid,level⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
