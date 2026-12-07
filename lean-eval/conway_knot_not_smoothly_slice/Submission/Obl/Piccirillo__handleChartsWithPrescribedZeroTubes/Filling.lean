import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.Blowup

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Function Set Quaternion LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Obl.Piccirillo__existsZeroFraming
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology ContinuousMap ContDiff Real unitInterval

noncomputable section
local instance : Fact (0 < (2:ℝ)*π) := ⟨by positivity⟩

private theorem disk_chord (a b : Plane) (ha : a ∈ circle1) (hb : b ∈ circle1) (t : I) :
    (1-t.val) • a + t.val • b ∈ disk2 := by
  change a.1^2+a.2^2=1 at ha
  change b.1^2+b.2^2=1 at hb
  change ((1-t.val)*a.1+t.val*b.1)^2 + ((1-t.val)*a.2+t.val*b.2)^2 ≤ 1
  have h := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  nlinarith only [mul_nonneg h (sq_nonneg (a.1-b.1)),mul_nonneg h (sq_nonneg (a.2-b.2)),
    congrArg (t.val * ·) hb,congrArg ((1-t.val) * ·) ha]

namespace TubeData

variable {J : Knot} {t : Tube} (d : TubeData J t)

/-- The straight segment in the filling disk joins the two displaced secants
and collapses whenever the endpoints of the segment agree. -/
theorem cap_bridge (hz : IsZeroFraming J t) :
    ∃ b : Bridge (fun z : I × Clock => unitQ (d.difference (-1) (σ z.1) (1/2) z.2))
      (fun z => unitQ (d.difference 1 (σ z.1) (1/2) z.2)),
      ∀ x, b.val (0,x) = 1 ∧ b.val (1,x) = 1 := by
  obtain ⟨g,cg,ng,eg⟩ := hz.2.2.2.2
  let endpoint (e : ℝ) (z : I × Clock) := d.clock (dshift e (σ z.1) z.2)
  have ce (e) : Continuous (endpoint e) := d.clock.continuous.comp ((shift_cont e).comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))
  let seg (p : I × I × Clock) := (1-p.1.val) • endpoint (-1) p.2 + p.1.val • endpoint 1 p.2
  let point (p : I × I × Clock) := (seg p,d.clock p.2.2)
  have cp : Continuous point := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    ((ce _).comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul
      ((ce _).comp continuous_snd))).prodMk (d.clock.continuous.comp (continuous_snd.comp continuous_snd))
  have pm p : point p ∈ disk2 ×ˢ circle1 := ⟨disk_chord _ _ (d.clock_mem _) (d.clock_mem _) _,d.clock_mem _⟩
  let G : C(I × I × Clock,ℍ) := ⟨quatOf ∘ g ∘ point,quatOf.continuous.comp (cg.comp_continuous cp pm)⟩
  have gn (p) : G p ≠ 0 := quat_ne_zero (ng _ (pm p))
  let V := normalize G gn
  obtain ⟨P,hP,-,hconst⟩ := rotor_transport V (fun z => unitQ_sq (by rfl) (gn z))
  have boundary (e : ℝ) (z : I × Clock) : quatOf (g (endpoint e z,d.clock z.2)) =
      d.difference e (σ z.1) (1/2) z.2 := by
    rw [eg _ (d.clock_mem _) _ (d.clock_mem _)]
    unfold difference
    rw [d.mark,d.parallel _ (by norm_num),sub_sub_sub_cancel_right]
  have v0 (z) : V (0,z) = unitQ (d.difference (-1) (σ z.1) (1/2) z.2) := by
    change unitQ (quatOf (g ((1-(0:ℝ)) • endpoint (-1) z + (0:ℝ) • endpoint 1 z,d.clock z.2))) = _
    simp only [sub_zero,one_smul,zero_smul,add_zero,boundary]
  have v1 (z) : V (1,z) = unitQ (d.difference 1 (σ z.1) (1/2) z.2) := by
    change unitQ (quatOf (g ((1-(1:ℝ)) • endpoint (-1) z + (1:ℝ) • endpoint 1 z,d.clock z.2))) = _
    simp only [sub_self,zero_smul,one_smul,zero_add,boundary]
  refine ⟨⟨P,fun z => (hP z).1,fun z => (v0 z) ▸ (v1 z) ▸ (hP z).2⟩, fun x => ?_⟩
  have flat (h : I) (eh : endpoint (-1) (h,x) = endpoint 1 (h,x)) : P (h,x) = 1 := by
    apply hconst
    intro s
    change unitQ (quatOf (g (seg (s,h,x),_))) = unitQ (quatOf (g (seg (0,h,x),_)))
    simp only [seg,eh,← add_smul,sub_add_cancel]
  exact ⟨flat 0 (by simp [endpoint,shift_far]), flat 1 (by simp [endpoint,dshift])⟩

set_option maxHeartbeats 600000 in
/-- Shift the width at the outside edge of the blowup square from the
half-width of the given filling to the required angle-dependent width. -/
theorem outer_bridge (hz : IsZeroFraming J t) :
    ∃ b : Bridge (fun z : I × Clock => d.resolved hz (-1) (by norm_num) (1,z))
      (fun z => d.resolved hz 1 (by norm_num) (1,z)),
      ∀ x, b.val (0,x) = 1 ∧ b.val (1,x) = 1 := by
  let width (s h : I) := (1-s.val*(1-h.val))/2
  have wm (s h : I) : width s h ∈ Icc (0:ℝ) 1 := by
    have h₁ := mul_le_mul_of_nonneg_left (sub_le_self 1 h.2.1) s.2.1
    have h₂ := mul_nonneg s.2.1 (sub_nonneg.mpr h.2.2)
    constructor <;> dsimp [width] <;> linarith [s.2.2]
  let Q (e : ℝ) (p : I × I × Clock) := d.difference e (σ p.2.1) (width p.1 p.2.1) p.2.2
  have cq (e) : Continuous (Q e) := (d.difference_cont e).comp
    (f := fun p : I × I × Clock => (σ p.2.1,width p.1 p.2.1,p.2.2)) (by dsimp [width]; fun_prop)
  have nq {e} (he : |e| = 1) (p) : Q e p ≠ 0 := by
    apply d.difference_ne he _ (wm ..)
    by_cases h : p.2.1 = 1
    · right
      simp [width,h]
    · exact Or.inl (fun eq => h (unitInterval.symm_inj.mp (eq.trans unitInterval.symm_one.symm)))
  let V (e : ℝ) (he : |e| = 1) := normalize ⟨Q e,cq e⟩ (nq he)
  have sq (e : ℝ) (he : |e| = 1) (p : I × I × Clock) : V e he p * V e he p = -1 := unitQ_sq (by rfl) (nq he p)
  obtain ⟨b,hb⟩ := d.cap_bridge hz
  have zero (e : ℝ) (he : |e| = 1) (z : I × Clock) : V e he (0,z) = unitQ (d.difference e (σ z.1) (1/2) z.2) := by
    change unitQ (d.difference e _ ((1-0*(1-z.1.val))/2) _) = _
    simp only [zero_mul,sub_zero]
  have one (e : ℝ) (he : |e| = 1) (z : I × Clock) : V e he (1,z) = d.resolved hz e he (1,z) := by
    have h := d.radial_times e 1 z.1 z.2
    simp only [show ((1:I):ℝ) = 1 from rfl,one_smul,one_mul] at h
    change unitQ (d.difference e _ ((1-1*(1-z.1.val))/2) _) = unitQ _
    rw [one_mul,sub_sub_cancel,← h]
    rfl
  let start : Bridge (fun z => V (-1) (by norm_num) (0,z)) (fun z => V 1 (by norm_num) (0,z)) :=
    ⟨b.val,b.ne,fun z => by rw [zero (-1) (by norm_num),zero 1 (by norm_num)]; exact b.acts _⟩
  obtain ⟨B,hB⟩ := Bridge.propagate (V (-1) (by norm_num)) (V 1 (by norm_num))
    (sq (-1) (by norm_num)) (sq 1 (by norm_num)) start
  refine ⟨⟨B.val,B.ne,fun z => by rw [← one (-1) (by norm_num),← one 1 (by norm_num)]; exact B.acts z⟩,fun x => ⟨?_,?_⟩⟩
  · exact hB _ (fun s => by simp [V,normalize,Q,difference,shift_far]) (hb x).1
  · exact hB _ (fun s => by simp [V,normalize,Q,difference,dshift]) (hb x).2

/-- The resolved difference maps, together with the relative bridge obtained
from the supplied zero-framing filling. -/
theorem resolution_exists (hz : IsZeroFraming J t) :
    ∃ a : Resolution (knotSecants J),
      ∀ x, a.U (0,1,x) = unitQ (-((1/2:ℝ) • quatOf (d.W (0,x)))) := by
  let U := d.resolved hz 1 (by norm_num)
  let V := d.resolved hz (-1) (by norm_num)
  let path (p : I × I × I × Clock) := (σ (p.1 * σ p.2.1),p.2.2)
  have cp : Continuous path := by unfold path; fun_prop
  let i : C(I × I × I × Clock,I × I × Clock) := ⟨path,cp⟩
  obtain ⟨b,hb⟩ := d.outer_bridge hz
  let start : Bridge (fun z => (V.comp i) (0,z)) (fun z => (U.comp i) (0,z)) :=
    ⟨⟨fun z => b.val z.2,b.val.continuous.comp continuous_snd⟩,fun z => b.ne _,
      fun z => by simp only [i,path,ContinuousMap.comp_apply, ContinuousMap.coe_mk,zero_mul,unitInterval.symm_zero]; exact b.acts _⟩
  obtain ⟨B,hB⟩ := Bridge.propagate (V.comp i) (U.comp i)
    (fun z => d.resolved_square hz (-1) (by norm_num) (i z))
    (fun z => d.resolved_square hz 1 (by norm_num) (i z)) start
  let join : Bridge (⇑V) (⇑U) := ⟨B.val,B.ne,fun z => by
    simpa only [i,path, ContinuousMap.comp_apply,ContinuousMap.coe_mk,one_mul, unitInterval.symm_symm,Prod.mk.eta]
      using B.acts z⟩
  have bottom (e he r x) : d.resolved hz e he (r,0,x) = unitQ (clockChord J e (r,x)) := by
    change unitQ (d.radial e r 0 x) = _
    rw [d.radial_bottom,unitQ_smul_pos Real.pi_pos]
  have side (e he r x) : d.resolved hz e he (r,1,x) = unitQ (-((1/2:ℝ) • quatOf (d.W (r.val/2,x)))) :=
    congrArg unitQ (d.radial_side e r x)
  refine ⟨⟨U,V,d.resolved_square hz _ _,d.resolved_square hz _ _,bottom 1 (by norm_num),bottom (-1) (by norm_num),
    fun x => (side (-1) (by norm_num) 0 x).trans (side 1 (by norm_num) 0 x).symm,join,?_,?_,
    d.resolved_not_opposite hz 1 _,?_⟩,fun x => by simpa only [show ((0:I):ℝ) = 0 from rfl,zero_div] using side 1 (by norm_num) 0 x⟩
  · intro x
    apply hB _ _ (hb x).1
    intro s
    change V (σ (s * σ 1),0,x) = U (σ (s * σ 1),0,x)
    rw [unitInterval.symm_one,mul_zero,unitInterval.symm_zero]
    exact ((bottom (-1) _ 1 x).trans ((knotSecants J).far x)).trans (bottom 1 _ 1 x).symm
  · intro x
    apply hB _ _ (hb x).2
    intro s
    exact (side (-1) (by norm_num) _ x).trans (side 1 (by norm_num) _ x).symm
  · intro h x
    have e := d.resolved_not_opposite hz (-1) (by norm_num) h x
    have hv := (knotSecants J).near x
    change unitQ (clockChord J (-1) (0,x)) = -(knotSecants J).tan x at hv
    rwa [hv,neg_neg] at e

end TubeData
end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
