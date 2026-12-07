import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Comparison
import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Lift
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube
import Submission.Obl.Piccirillo__bidiskFillingOfZeroFraming

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Filter Topology Quaternion LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Obl.Piccirillo__existsZeroFraming
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (period period_pos)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (tubeDomain tube_coordinates attach_unit)
open scoped Topology ContinuousMap ContDiff Real unitInterval

noncomputable section

abbrev Clock := AddCircle period

local instance : Fact (0 < period) := ⟨period_pos⟩

def descend {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    (F : X × ℝ → E) (hc : Continuous F) (per : ∀ x, Periodic (fun t => F (x,t)) period) :
    C(X × Clock,E) where
  toFun z := (per z.1).lift z.2
  continuous_toFun := by
    have h : IsOpenQuotientMap (Prod.map (id : X → X) ((↑) : ℝ → Clock)) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    apply h.continuous_comp_iff.mp
    exact hc

def core (J : Knot) : C(Clock,R3) where
  toFun := (show Periodic J.curve period from J.periodic).lift
  continuous_toFun := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp J.smooth.continuous

theorem core_coe (J : Knot) (s : ℝ) : core J s = J.curve s := rfl

def coreVelocity (J : Knot) : C(Clock,R3) where
  toFun := (Submission.Obl.Piccirillo__inscribedPolygonRoundings.deriv_periodic J.periodic).lift
  continuous_toFun := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    (J.smooth.continuous_deriv (by simp))

def clockUnit : C(Clock,Plane) where
  toFun := unit_periodic.lift
  continuous_toFun := QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff.mp
    (show Continuous unitVec by unfold unitVec; fun_prop)

theorem clockUnit_mem (x : Clock) : clockUnit x ∈ circle1 := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact mem_circle.mpr (radius_unit s)

theorem angle_mem (s : I) : π*s.val ∈ Icc 0 π :=
  ⟨mul_nonneg Real.pi_pos.le s.2.1, mul_le_of_le_one_right Real.pi_pos.le s.2.2⟩

def clockChord (J : Knot) (e : ℝ) : C(I × Clock, ℍ) :=
  descend (fun z : I × ℝ => chord J e (π*z.1.val,z.2)) (by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ((chord_strip J e).smooth _ (angle_mem z.1) z.2).continuousAt.comp
      (f := fun z : I × ℝ => (π*z.1.val,z.2))
      ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd).continuousAt)
    (fun (s : I) => (chord_strip J e).periodic (π*s.val))

theorem clockChord_ne (J : Knot) {e : ℝ} (he : |e| = 1) (p : I × Clock) :
    clockChord J e p ≠ 0 := by
  obtain ⟨r,x⟩ := p
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact chord_ne J he (angle_mem r) s

def normalize {X : Type*} [TopologicalSpace X] (V : C(X,ℍ)) (hn : ∀ x, V x ≠ 0) : C(X,ℍ) :=
  ⟨unitQ ∘ V,(continuous_iff_continuousAt.mpr (fun x => (unitQ_smooth (hn x)).continuousAt.comp
    V.continuous.continuousAt))⟩

def knotSecants (J : Knot) : Secants Clock where
  plus := normalize (clockChord J 1) (clockChord_ne J (e := 1) (by norm_num))
  minus := normalize (clockChord J (-1)) (clockChord_ne J (e := -1) (by norm_num))
  plus_sq := by
    rintro ⟨r,x⟩
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact secDir_square J (e := 1) (by norm_num) (angle_mem r) t
  minus_sq := by
    rintro ⟨r,x⟩
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact secDir_square J (e := -1) (by norm_num) (angle_mem r) t
  near := by
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    change secDir J (-1) (π*0,t) = -secDir J 1 (π*0,t)
    rw [mul_zero,secDir_opposite]
  far := by
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk_surjective x
    change secDir J (-1) (π*1,t) = secDir J 1 (π*1,t)
    rw [mul_one,secDir_finish]

theorem clockChord_start (J : Knot) (e : ℝ) (x : Clock) :
    clockChord J e (0,x) = e • quatOf (coreVelocity J x) := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  change chord J e (π*0,s) = e • quatOf (deriv J.curve s)
  rw [mul_zero,chord_start]

theorem clockChord_secant (J : Knot) (e : ℝ) (r : I) (x : Clock) :
    (π*r.val) • clockChord J e (r,x) =
      quatOf (core J (x + (e*(π*r.val) : ℝ)) - core J x) := by
  obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact chord_secant J e _ s

theorem knot_tan (J : Knot) (x : Clock) : (knotSecants J).tan x = unitQ (quatOf (coreVelocity J x)) := by
  change unitQ (clockChord J 1 (0,x)) = _
  rw [clockChord_start,one_smul]

/-- Spatial inverse coordinates and the secant of the first tube fiber,
in a common clock for the two knot cores. -/
structure TubeData (J : Knot) (t : Tube) where
  q : R3 → Plane × Plane
  q_smooth : ∀ x ∈ t '' tubeDomain, ContDiffAt ℝ ∞ q x
  left_inv : LeftInvOn q t tubeDomain
  clock : C(Clock,Plane)
  clock_mem : ∀ x, clock x ∈ circle1
  mark : ∀ x, t (clock x,0) = core J x
  W : C(ℝ × Clock,R3)
  first : ∀ x, (W (0,x), (0:ℝ)) = fderiv ℝ (fun w => attach t (clock x,w)) 0 (1,0)
  parallel : ∀ a ∈ Icc (0:ℝ) 1, ∀ x, a • W (a,x) = t (clock x,(a,0)) - core J x

theorem tubeData_exists {J : Knot} {t : Tube} (hz : IsZeroFraming J t) : Nonempty (TubeData J t) := by
  obtain ⟨_,q,sq,iq⟩ := tube_coordinates hz
  have core_mem (x : Clock) : core J x ∈ (fun u => t (u,0)) '' circle1 := by
    rw [hz.2.2.2.1]
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact mem_range_self a
  have qmark (x : Clock) : ∃ u ∈ circle1, t (u,0) = core J x ∧ q (core J x) = (u,0) := by
    obtain ⟨u,hu,eq⟩ := core_mem x
    exact ⟨u,hu,eq,eq ▸ iq (show (u,0) ∈ tubeDomain from ⟨hu,by change radius 0 < 2; rw [radius_zero]; norm_num⟩)⟩
  let v (x : Clock) := (q (core J x)).1
  have facts (x : Clock) : v x ∈ circle1 ∧ t (v x,0) = core J x := by
    obtain ⟨u,hu,he,hq⟩ := qmark x
    simpa [v,hq] using And.intro hu he
  have cv : Continuous v := continuous_iff_continuousAt.mpr (fun x =>
    ((sq _ ⟨(v x,0),⟨(facts x).1, by change radius 0 < 2; rw [radius_zero]; norm_num⟩,(facts x).2⟩).continuousAt.comp
      (core J).continuous.continuousAt).fst)
  obtain ⟨N,hN,eN⟩ := Submission.Obl.Piccirillo__bidiskFillingOfZeroFraming.parallel_field hz
  exact ⟨⟨q,sq,iq,⟨v,cv⟩,fun x => (facts x).1, fun x => (facts x).2,
    N.comp ⟨fun z => (z.1,v z.2),continuous_fst.prodMk (cv.comp continuous_snd)⟩,
    fun x => hN _ (facts x).1,fun a ha x => by change a • N (a,v x) = t (v x,(a,0)) - core J x; simpa only [(facts x).2] using eN _ (facts x).1 a ha⟩⟩

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
