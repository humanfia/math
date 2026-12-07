-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/StripOrientation.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/StripOrientation.lean.
-- Adapted from o030/x0078, OrientedBandEdges.lean at 9dc922d.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.DualIncidence
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimParameters
import Submission.Obl.Piccirillo__planarRamificationCount.Linear
import Submission.Lib.BandedUnlink

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open LeanEval.KnotTheory Set Function Metric Filter
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink Submission.Lib.RibbonBoundary
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
open scoped ContDiff Topology Real

noncomputable section

private def cc {d : ℕ} : Option (Fin d) → Plane
  | none => 0
  | some j => center j
private def rad {d : ℕ} : Option (Fin d) → ℝ
  | none => 1
  | some _ => 4*unitLen d
private def dir {d : ℕ} : Option (Fin d) → ℝ
  | none => 1
  | some _ => -1

private def margin {d : ℕ} (k : Option (Fin d)) (x : Plane) :=
  dir k * ((rad k)^2 - ((x.1-(cc k).1)^2 + (x.2-(cc k).2)^2))

private theorem margin_smooth {d : ℕ} (k : Option (Fin d)) : ContDiff ℝ ∞ (margin k) := by
  unfold margin
  fun_prop

private theorem margin_nonneg {d : ℕ} (k : Option (Fin d)) {x : Plane} (hx : x ∈ domain d) :
    0 ≤ margin k x := by
  cases k with
  | none =>
    have u := hx.1
    change x.1 ^ 2 + x.2 ^ 2 ≤ 1 at u
    simpa [margin,dir,rad,cc] using sub_nonneg.mpr u
  | some i =>
    have h := (domain_iff.mp hx).2 i
    have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num) (unitLen_pos d).le) h 2
    rw [planeDist_sq] at sq
    simpa [margin,dir,rad,cc,capSquaredDist] using sq

private theorem param_formula {d : ℕ} (k : Option (Fin d)) (t : ℝ) :
    rimParameter k t = cc k + rad k • unitCircle (dir k * t) := by
  cases k with
  | none => simp [rimParameter,cc,rad,dir]
  | some i => simp [rimParameter,hole_affine,cc,rad,dir]

private theorem margin_param {d : ℕ} (k : Option (Fin d)) (t : ℝ) :
    margin k (rimParameter k t) = 0 := by
  rw [param_formula]
  simp only [margin,Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,smul_eq_mul,add_sub_cancel_left,
    unitCircle,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,sub_self,mul_zero]

private def area (v w : Plane) := v.1*w.2-v.2*w.1

theorem param_derivative {d : ℕ} (k : Option (Fin d)) (t : ℝ) :
    HasDerivAt (rimParameter k)
      ((2*π*dir k) • (-(rimParameter k t - cc k).2,(rimParameter k t - cc k).1)) t := by
  have e : rimParameter k = fun s => cc k + rad k • unitCircle (dir k * s) := funext (param_formula k)
  rw [e]
  have du := (hasDerivAt_id t).const_mul (dir k)
  have da := du.const_mul (2*π)
  have dv := ((Real.hasDerivAt_cos _).comp t da).prodMk ((Real.hasDerivAt_sin _).comp t da)
  convert (dv.const_smul (rad k)).const_add (cc k) using 1
  · rfl
  · ext <;> simp [unitCircle] <;> ring

theorem tangent_ne {d : ℕ} (k : Option (Fin d)) (t : ℝ) : deriv (rimParameter k) t ≠ 0 := by
  rw [(param_derivative k t).deriv,param_formula]
  have hr : rad k ≠ 0 := by cases k <;> simp [rad,(unitLen_pos d).ne']
  have ds : dir k ≠ 0 := by cases k <;> simp [dir]
  apply smul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ds)
  intro eq
  have ex := congrArg Prod.fst eq
  have ey := congrArg Prod.snd eq
  simp [unitCircle,hr] at ex ey
  nlinarith [Real.cos_sq_add_sin_sq (2*π*(dir k*t))]

/-- With the frozen outer and inner boundary orientations, the signed area
against a test vector is pi times the inward defining differential. -/
private theorem tangent_inward {d : ℕ} (k : Option (Fin d)) (t : ℝ) (v : Plane) :
    area (deriv (rimParameter k) t) v = π * fderiv ℝ (margin k) (rimParameter k t) v := by
  let x := rimParameter k t
  have da := ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const (cc k).1).pow 2
  have db := ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const (cc k).2).pow 2
  have dm := ((da.add db).const_sub ((rad k)^2)).const_mul (dir k)
  rw [(param_derivative k t).deriv,show fderiv ℝ (margin k) x = _ from dm.fderiv]
  simp [area,x]
  ring

private theorem locally_same_rim {d : ℕ} (k : Option (Fin d)) (t : ℝ) :
    ∀ᶠ x in 𝓝 (rimParameter k t), x ∈ rim d → x ∈ range (rimParameter k) := by
  let others := ⋃ j : {j : Option (Fin d) // j ≠ k}, range (rimParameter j.val)
  have cl (j : Option (Fin d)) : IsClosed (range (rimParameter j)) := by
    rw [← (rimParameter_periodic j).image_Icc zero_lt_one 0]
    exact (isCompact_Icc.image (rimParameter_continuous j)).isClosed
  have co : IsClosed others := isClosed_iUnion_of_finite fun j => cl j.val
  have away : rimParameter k t ∉ others := by
    intro h
    obtain ⟨j,s,e⟩ := mem_iUnion.mp h
    exact j.2 (rimParameter_index e)
  filter_upwards [co.isOpen_compl.mem_nhds away] with y hy h
  obtain ⟨j,s,rfl⟩ := exists_rimParameter h
  by_cases eq : j = k
  · subst j; exact mem_range_self _
  · exact (hy (mem_iUnion_of_mem ⟨j,eq⟩ (mem_range_self s))).elim

private def bandJac {d : ℕ} (B : Presentation d) (i : Fin B.bands) (p : Plane) :=
  let A := fderiv ℝ (B.band i) p
  area (A (1,0)) (A (0,1))

private theorem bandJac_ne {d : ℕ} (B : Presentation d) (i : Fin B.bands) {p : Plane} (hp : p ∈ strip) :
    bandJac B i p ≠ 0 := by
  let E := Complex.equivRealProdCLM
  let A := fderiv ℝ (B.band i) p
  let L := E.symm.toContinuousLinearMap.comp (A.comp E.toContinuousLinearMap)
  have li : Injective L := E.symm.injective.comp ((B.bandRegular i p hp).comp E.injective)
  have bij : Bijective L := ⟨li,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp li⟩
  have eq : bandJac B i p = Piccirillo__planarRamificationCount.jac L := by
    change (A (1,0)).1*(A (0,1)).2 - (A (1,0)).2*(A (0,1)).1 =
      (A (1,0)).1*(A (0,1)).2 - (A (0,1)).1*(A (1,0)).2
    ring
  exact eq ▸ Piccirillo__planarRamificationCount.jac_ne_of_bijective bij

private theorem bandJac_sign {d : ℕ} (B : Presentation d) (i : Fin B.bands) {p : Plane}
    (hp : p ∈ strip) : 0 < bandJac B i 0 ↔ 0 < bandJac B i p := by
  have hz : (0:Plane) ∈ strip := ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩
  have con : IsPreconnected strip := isPreconnected_Icc.prod isPreconnected_Icc
  have df := (B.bandSmooth i).continuous_fderiv (by decide)
  have lap : Continuous (bandJac B i) :=
    ((df.clm_apply continuous_const).fst.mul (df.clm_apply continuous_const).snd).sub
      ((df.clm_apply continuous_const).snd.mul (df.clm_apply continuous_const).fst)
  have pos (x y : Plane) (hx : x ∈ strip) (hy : y ∈ strip)
      (h : 0 < bandJac B i x) : 0 < bandJac B i y := by
    by_contra! hn
    obtain ⟨v,hv,e⟩ := con.intermediate_value hy hx lap.continuousOn ⟨hn,h.le⟩
    exact bandJac_ne B i hv e
  exact ⟨pos _ _ hz hp,pos _ _ hp hz⟩

def sideLevel (top : Bool) : ℝ := if top then 1 else 0
def sideDir (top : Bool) : ℝ := if top then -1 else 1

/-- Choose the saddle page direction from the orientation of the strip chart. -/
def reverseBandWindow {d : ℕ} (B : Presentation d) (i : Fin B.bands) : Bool :=
  decide (bandJac B i 0 < 0)

private theorem right_nonneg {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a 0)
    (low : ∀ᶠ r in 𝓝[>] (0:ℝ), f 0 ≤ f r) : 0 ≤ a := by
  apply ge_of_tendsto (h.tendsto_slope.mono_left (nhdsWithin_mono 0
    (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ hr => ne_of_gt hr)))
  filter_upwards [low,self_mem_nhdsWithin] with r h hr
  rw [slope_def_field,sub_zero]
  exact div_nonneg (sub_nonneg.mpr h) hr.le

private theorem cramer (T U V : Plane) (zero : area T U = 0) (reg : area U V ≠ 0) :
    T = (area T V / area U V) • U := by
  have id : area U V • T = area T V • U - area T U • V := by ext <;> simp [area] <;> ring
  rw [zero,zero_smul,sub_zero] at id
  apply smul_right_injective _ reg
  change area U V • T = area U V • _
  rw [id,smul_smul]
  congr 1
  field_simp

theorem edge_tangent {d : ℕ} (B : Presentation d) (i : Fin B.bands)
    (k : Option (Fin d)) (t u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (top : Bool)
    (touch : B.band i (u,sideLevel top) = rimParameter k t) :
    ∃ a : ℝ, deriv (rimParameter k) t = a • fderiv ℝ (B.band i) (u,sideLevel top) (1,0) ∧
      0 < a * sideDir top * (if reverseBandWindow B i then -1 else 1) := by
  let y := sideLevel top
  let D := fderiv ℝ (B.band i) (u,y)
  let U := D (1,0)
  let V := D (0,1)
  let T := deriv (rimParameter k) t
  have hy : y ∈ Icc (0:ℝ) 1 := by cases top <;> simp [y,sideLevel]
  have dB := ((B.bandSmooth i).differentiable (by decide) (u,y)).hasFDerivAt
  have dM := ((margin_smooth k).differentiable (by decide) (rimParameter k t)).hasFDerivAt
  have dMu : HasFDerivAt (margin k) (fderiv ℝ (margin k) (rimParameter k t)) (B.band i (u,y)) := touch ▸ dM
  let edge (s : ℝ) := B.band i (s,y)
  have de : HasDerivAt edge U u :=
    dB.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u y))
  have deM := dMu.comp_hasDerivAt u de
  have above : Tendsto edge (𝓝[Icc (0:ℝ) 1] u) (𝓝 (rimParameter k t)) :=
    touch ▸ de.continuousAt.continuousWithinAt
  have van : margin k ∘ edge =ᶠ[𝓝[Icc (0:ℝ) 1] u] fun _ => 0 := by
    filter_upwards [above.eventually (locally_same_rim k t),self_mem_nhdsWithin] with s haveClock hs
    have loc := (B.bandLocation i (s,y) ⟨hs,hy⟩).2.mpr (by cases top <;> simp [y,sideLevel])
    obtain ⟨q,hq⟩ := haveClock loc
    change margin k (edge s) = 0
    rw [← hq,margin_param]
  have T0 : area T U = 0 := by
    rw [tangent_inward k t U]
    have zer : HasDerivWithinAt (margin k ∘ edge) 0 (Icc (0:ℝ) 1) u :=
      (hasDerivWithinAt_const u _ 0).congr_of_eventuallyEq_of_mem van hu
    have eq := deM.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one _ hu)
    rw [zer.derivWithin (uniqueDiffOn_Icc_zero_one _ hu)] at eq
    rw [← eq,mul_zero]
  let inside (r : ℝ) := (u,y + sideDir top * r)
  have din : HasDerivAt inside ((sideDir top) • ((0,1) : Plane)) 0 := by
    convert (hasDerivAt_const 0 u).prodMk (((hasDerivAt_id (0:ℝ)).const_mul (sideDir top)).const_add y) using 1
    · rfl
    · ext <;> simp
  have root : inside 0 = (u,y) := by simp [inside]
  have dMu0 : HasFDerivAt (margin k) (fderiv ℝ (margin k) (rimParameter k t)) ((B.band i ∘ inside) 0) := by
    simpa only [comp_apply,root] using dMu
  have dInt := dMu0.comp_hasDerivAt 0 ((root ▸ dB : HasFDerivAt (B.band i) D (inside 0)).comp_hasDerivAt 0 din)
  have nonneg : 0 ≤ fderiv ℝ (margin k) (rimParameter k t) (D (sideDir top • ((0,1) : Plane))) := by
    apply right_nonneg dInt
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr h1
    change margin k (B.band i (inside 0)) ≤ margin k (B.band i (inside r))
    rw [root,touch,margin_param]
    apply margin_nonneg k (B.bandLocation i (inside r) ⟨hu,?_⟩).1
    have hh : 0 < r := hr
    have h' : r < 1 := h1
    cases top <;> simp [inside,y,sideLevel,sideDir] <;> constructor <;> linarith
  rw [map_smul,map_smul,smul_eq_mul] at nonneg
  have weak : 0 ≤ sideDir top * area T V := by
    rw [tangent_inward k t V,mul_left_comm]
    exact mul_nonneg Real.pi_pos.le nonneg
  have hj : area U V ≠ 0 := bandJac_ne B i (show (u,y) ∈ strip from ⟨hu,hy⟩)
  have decomposition := cramer T U V T0 hj
  have transverse : area T V ≠ 0 := by
    intro e
    rw [e,zero_div,zero_smul] at decomposition
    exact tangent_ne k t decomposition
  have strict := lt_of_le_of_ne weak (mul_ne_zero (by cases top <;> simp [sideDir]) transverse).symm
  refine ⟨_,decomposition,?_⟩
  have signs := bandJac_sign B i (show (u,y) ∈ strip from ⟨hu,hy⟩)
  change (0 < bandJac B i 0 ↔ 0 < area U V) at signs
  by_cases pos : 0 < area U V
  · have hf : reverseBandWindow B i = false := by simp [reverseBandWindow,not_lt_of_ge (signs.mpr pos).le]
    rw [hf]
    simpa [div_mul_eq_mul_div,mul_comm (area T V)] using div_pos strict pos
  · have neg := lt_of_le_of_ne (le_of_not_gt pos) hj
    have z := bandJac_ne B i (show (0:Plane) ∈ strip from ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,zero_le_one⟩⟩)
    have hn : bandJac B i 0 < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => pos (signs.mp h))) z
    have ht : reverseBandWindow B i = true := by simp [reverseBandWindow,hn]
    rw [ht]
    have h := div_neg_of_pos_of_neg strict neg
    simpa [div_mul_eq_mul_div,mul_comm (area T V)] using h

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
