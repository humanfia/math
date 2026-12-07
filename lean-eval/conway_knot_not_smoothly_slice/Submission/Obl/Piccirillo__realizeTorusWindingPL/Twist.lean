import Submission.Obl.Piccirillo__realizeTorusWindingPL.Marking

/-! A meridian twist in the product chart. On a fiber of radius r the
displacement, measured in units of its perimeter, goes from 0 to 1
as the unwrapped longitude goes from 0 to r. -/

noncomputable section
namespace Submission.Obl.Piccirillo__realizeTorusWindingPL

open Set Metric Function Topology Filter
open Submission.Lib.SolidTorusSlopes

def unitAngle (u : ℤˣ) : Angle ≃ₜ Angle where
  toFun a := (u:ℤ) • a
  invFun a := (u:ℤ) • a
  left_inv a := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  right_inv a := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def triangular (e d : ℤˣ) (k : ℤ) : Torus ≃ₜ Torus where
  toFun z := (unitAngle e z.1, k • z.1 + unitAngle d z.2)
  invFun z := ((unitAngle e).symm z.1,(unitAngle d).symm (z.2 - k • (unitAngle e).symm z.1))
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def diskRadius (v : Disk) : unitInterval := ⟨‖v.val‖, norm_nonneg _,mem_closedBall_zero_iff.mp v.2⟩

theorem diskRadius_polar (r : unitInterval) (t : Angle) : diskRadius (polarPoint r t) = r :=
  Subtype.ext (polar_norm r t)

theorem polar_zero (t : Angle) : polarPoint 0 t = diskZero := by
  apply Subtype.ext; simp [polarPoint,diskZero]

theorem polar_inj {r : unitInterval} (hr : (r:ℝ) ≠ 0) : Injective (polarPoint r) := by
  intro a b h
  apply perimeter.injective
  apply Subtype.ext
  exact smul_right_injective Plane hr (congrArg Subtype.val h)

theorem polar_covers (v : Disk) : ∃ t : Angle, polarPoint (diskRadius v) t = v := by
  by_cases h : v.val = 0
  · refine ⟨0,Subtype.ext ?_⟩
    simp [polarPoint,diskRadius,h]
  · let u : Square := ⟨‖v.val‖⁻¹ • v.val,mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)])⟩
    refine ⟨perimeter.symm u,Subtype.ext ?_⟩
    change ‖v.val‖ • (perimeter (perimeter.symm u)).val = v.val
    rw [perimeter.apply_symm_apply]; exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _

def argument (v : Disk) : Angle := (polar_covers v).choose

theorem argument_spec (v : Disk) : polarPoint (diskRadius v) (argument v) = v :=
  (polar_covers v).choose_spec

/-- The fraction of a full turn. The endpoints of the longitudinal interval
represent the same element of the circle. -/
def phase (a : Angle) (r : unitInterval) : Angle :=
  AddCircle.liftIco 1 0 (fun s : ℝ => ((min (s / (r:ℝ)) 1 : ℝ) : Angle)) a

theorem phase_rep {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (r : unitInterval) :
    phase (s : Angle) r = ((min (s / (r:ℝ)) 1 : ℝ) : Angle) := by
  rcases lt_or_eq_of_le hs.2 with hl | rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨hs.1,hl⟩
  · rw [AddCircle.coe_period]
    have h₀ : phase (0:Angle) r = 0 := by
      simpa [phase] using (AddCircle.liftIco_zero_coe_apply (p := (1:ℝ))
        (f := fun s : ℝ => ((min (s/(r:ℝ)) 1 : ℝ) : Angle)) (x := 0) ⟨le_rfl,zero_lt_one⟩)
    rw [h₀]
    by_cases hr : (r:ℝ) = 0
    · simp [hr]
    · rw [min_eq_right ((one_le_div (lt_of_le_of_ne r.2.1 (Ne.symm hr))).mpr r.2.2),AddCircle.coe_period]

theorem phase_one (a : Angle) : phase a 1 = a := by
  obtain ⟨s,hs,rfl⟩ := angle_rep a
  rw [phase_rep (Ico_subset_Icc_self hs)]
  simp [min_eq_left hs.2.le]

def twistMap (e d : ℤˣ) (k : ℤ) (p : ProductTube) : ProductTube :=
  (unitAngle e p.1, polarPoint (diskRadius p.2)
    (k • phase p.1 (diskRadius p.2) + unitAngle d (argument p.2)))

theorem twist_polar (e d : ℤˣ) (k : ℤ) (a : Angle) (r : unitInterval) (t : Angle) :
    twistMap e d k (a,polarPoint r t) =
      (unitAngle e a, polarPoint r (k • phase a r + unitAngle d t)) := by
  unfold twistMap
  simp only [diskRadius_polar]
  by_cases hr : (r:ℝ) = 0
  · have h : r = 0 := Subtype.ext hr
    simp [h,polar_zero]
  · have harg := argument_spec (polarPoint r t)
    rw [diskRadius_polar] at harg
    rw [polar_inj hr harg]

theorem twist_bijective (e d : ℤˣ) (k : ℤ) : Bijective (twistMap e d k) := by
  constructor
  · rintro ⟨a,v⟩ ⟨b,w⟩ h
    obtain ⟨t,ht⟩ := polar_covers v
    obtain ⟨u,hu⟩ := polar_covers w
    have H := h
    rw [← ht,← hu,twist_polar,twist_polar] at H
    have hab := (unitAngle e).injective (congrArg Prod.fst H)
    subst b
    have hrad := congrArg (fun p : ProductTube => diskRadius p.2) H
    simp only [diskRadius_polar] at hrad
    have hw := congrArg Prod.snd H
    dsimp only at hw
    rw [hrad] at hw ht
    by_cases hr : (diskRadius w : ℝ) = 0
    · have h0 : diskRadius w = 0 := Subtype.ext hr
      rw [h0,polar_zero] at ht hu
      rw [← ht,← hu]
    · have htu := (unitAngle d).injective (add_left_cancel (polar_inj hr hw))
      rw [htu,hu] at ht
      rw [ht]
  · rintro ⟨a,v⟩
    obtain ⟨t,ht⟩ := polar_covers v
    let b := (unitAngle e).symm a
    refine ⟨(b,polarPoint (diskRadius v) ((unitAngle d).symm (t-k • phase b (diskRadius v)))),?_⟩
    simp [twist_polar,b,ht]

private abbrev Parameters := unitInterval × unitInterval × Angle

private def coneMap : C(Parameters, ProductTube) :=
  ⟨fun p => (((p.1:ℝ):Angle),polarPoint p.2.1 p.2.2),
    ((AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (polar_continuous.comp continuous_snd)⟩

private theorem cone_surjective : Surjective coneMap := by
  rintro ⟨a,v⟩
  obtain ⟨s,hs,rfl⟩ := angle_rep a
  obtain ⟨t,ht⟩ := polar_covers v
  exact ⟨(⟨s,Ico_subset_Icc_self hs⟩, diskRadius v,t),Prod.ext rfl ht⟩

theorem twist_continuous (e d : ℤˣ) (k : ℤ) : Continuous (twistMap e d k) := by
  apply (IsQuotientMap.of_surjective_continuous cone_surjective coneMap.continuous).continuous_iff.mpr
  let spin (p : Parameters) : Angle :=
    k • (((min ((p.1:ℝ)/(p.2.1:ℝ)) 1 : ℝ)) : Angle) + unitAngle d p.2.2
  have he : twistMap e d k ∘ coneMap = fun p =>
      (unitAngle e ((p.1:ℝ):Angle),polarPoint p.2.1 (spin p)) := by
    funext p
    change twistMap e d k (_,polarPoint p.2.1 p.2.2) = _
    rw [twist_polar,phase_rep p.1.2]
  rw [he]
  refine ((unitAngle e).continuous.comp coneMap.continuous.fst).prodMk ?_
  apply Continuous.subtype_mk
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hr : (x.2.1:ℝ) = 0
  · change Tendsto (fun p : Parameters => (p.2.1:ℝ) • (perimeter (spin p)).val)
      (𝓝 x) (𝓝 ((x.2.1:ℝ) • _))
    rw [hr,zero_smul,tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (unitInterval.nonneg _),
      mem_sphere_zero_iff_norm.mp (perimeter _).property,mul_one]
    exact hr ▸ (continuous_subtype_val.comp continuous_snd.fst).continuousAt
  · have hspin : ContinuousAt spin x := by
      unfold spin
      fun_prop (disch := assumption)
    exact ((continuous_subtype_val.comp continuous_snd.fst).continuousAt).smul
      (continuous_subtype_val.continuousAt.comp (perimeter.continuous.continuousAt.comp hspin))

def twist (e d : ℤˣ) (k : ℤ) : ProductTube ≃ₜ ProductTube :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (twist_bijective e d k))
    (twist_continuous e d k)

theorem twist_rim (e d : ℤˣ) (k : ℤ) (z : Torus) :
    twist e d k (z.1,polarPoint 1 z.2) =
      ((triangular e d k z).1,polarPoint 1 (triangular e d k z).2) := by
  change twistMap e d k _ = _
  rw [twist_polar,phase_one]; rfl

theorem twist_radius (e d : ℤˣ) (k : ℤ) (p : ProductTube) :
    diskRadius (twist e d k p).2 = diskRadius p.2 := diskRadius_polar ..

end Submission.Obl.Piccirillo__realizeTorusWindingPL
