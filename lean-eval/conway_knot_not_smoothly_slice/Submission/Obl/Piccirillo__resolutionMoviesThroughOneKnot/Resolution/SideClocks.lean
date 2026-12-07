-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/SideClocks.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/SideClocks.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.StripOrientation
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PolygonClock

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass
open scoped unitInterval ContDiff

noncomputable section

/-- Lift a path on a fixed boundary rim to its real oriented clock. -/
theorem lift_rim_path {d : ℕ} (k : Option (Fin d)) (p : C(I, Plane))
    (hp : ∀ u, p u ∈ range (rimParameter k)) :
    ∃ θ : C(I,ℝ), ∀ u, rimParameter k (θ u) = p u := by
  let C := range (rimParameter k)
  let g : C(ℝ, C) := ⟨fun t => ⟨rimParameter k t,mem_range_self t⟩, (rimParameter_continuous k).subtype_mk _⟩
  let E : C(ℝ, Circle) := ⟨phaseCircle,phaseCircle_continuous⟩
  have sur : Surjective E := by
    intro z
    obtain ⟨u,eq⟩ := phaseCircle_surjective z
    exact ⟨u,eq⟩
  have quotient : IsQuotientMap E := covering_phaseCircle.isOpenMap.isQuotientMap phaseCircle_continuous sur
  have factor : FactorsThrough g E := fun _ _ h => Subtype.ext ((rimParameter_eq_iff k ..).mpr (phaseCircle_eq.mp h))
  let f := quotient.lift g factor
  have eval (t : ℝ) : f (E t) = g t := DFunLike.congr_fun (quotient.lift_comp g factor) t
  have fi : Injective f := by
    intro x y he
    obtain ⟨s,rfl⟩ := sur x
    obtain ⟨t,rfl⟩ := sur y
    rw [eval,eval] at he
    exact phaseCircle_eq.mpr ((rimParameter_eq_iff k ..).mp (congrArg Subtype.val he))
  have fs : Surjective f := by
    rintro ⟨_,t,rfl⟩
    exact ⟨E t,eval t⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi,fs⟩) f.continuous
  let q : C(I,Circle) := ⟨fun u => e.symm ⟨p u,hp u⟩,e.symm.continuous.comp (p.continuous.subtype_mk _)⟩
  obtain ⟨t,ht⟩ := sur (q 0)
  obtain ⟨θ,hθ,_⟩ := covering_phaseCircle.exists_path_lifts q t ht.symm
  refine ⟨θ,fun u => ?_⟩
  apply congrArg Subtype.val (show g (θ u) = ⟨p u,hp u⟩ from ?_)
  rw [← eval]
  change e (phaseCircle (θ u)) = _
  rw [show phaseCircle (θ u) = q u from congrFun hθ u]
  exact e.apply_symm_apply _

variable {d : ℕ} (B : Presentation d)

/-- The orientation on opposite long edges is opposite in their common
strip coordinate. -/
def backward (j : Fin B.bands) (s : Bool) : Bool := xor s (reverseBandWindow B j)

def orientedParam (b : Bool) (u : ℝ) := if b then 1-u else u

theorem orientedParam_mem (b : Bool) {u : ℝ} (h : u ∈ Icc 0 1) : orientedParam b u ∈ Icc 0 1 := by
  cases b
  · exact h
  · change 0 ≤ 1-u ∧ 1-u ≤ 1
    constructor <;> linarith [h.1,h.2]

def sidePath (j : Fin B.bands) (s : Bool) (u : ℝ) : Plane :=
  B.band j (orientedParam (backward B j s) u,sideLevel s)

theorem sidePath_mem (j : Fin B.bands) (s : Bool) {t : ℝ} (ht : t ∈ Icc 0 1) :
    sidePath B j s t ∈ longSide B j s := ⟨_,orientedParam_mem _ ht,rfl⟩

theorem orientedParam_deriv (b : Bool) (u : ℝ) :
    HasDerivAt (orientedParam b) (if b then -1 else 1) u := by
  cases b
  · exact hasDerivAt_id u
  · exact (hasDerivAt_id u).const_sub 1

private theorem side_derivative (j : Fin B.bands) (s : Bool) (u : ℝ) :
    HasDerivAt (sidePath B j s)
      ((if backward B j s then (-1 : ℝ) else 1) •
       fderiv ℝ (B.band j) (orientedParam (backward B j s) u,sideLevel s) (1,0)) u := by
  let b := backward B j s
  have dy := (orientedParam_deriv b u).prodMk (hasDerivAt_const u (sideLevel s))
  have dz := ((B.bandSmooth j).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt u dy
  change HasDerivAt (B.band j ∘ _) _ u
  convert dz using 1
  rw [← map_smul]
  congr 1
  cases h : backward B j s <;> simp [b,h]

private theorem side_positive_speed (j : Fin B.bands) (s : Bool) (u t : ℝ) (hu : u ∈ Icc 0 1)
    (ht : rimParameter (sideRim B j s) t = sidePath B j s u) :
    ∃ c > (0:ℝ), HasDerivAt (sidePath B j s) (c • deriv (rimParameter (sideRim B j s)) t) u := by
  obtain ⟨a,da,sign⟩ := edge_tangent B j _ t _ (orientedParam_mem _ hu) s ht.symm
  let v : ℝ := if backward B j s then -1 else 1
  have sg : 0 < a*v := by
    cases s <;> cases h : reverseBandWindow B j <;> simpa [v,backward,h,sideDir] using sign
  have na : a ≠ 0 := fun h => by simp [h] at sg
  refine ⟨v/a, div_pos_iff.mpr (Or.elim (mul_pos_iff.mp sg)
    (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)), ?_⟩
  rw [da, smul_smul, div_mul_cancel₀ _ na]
  exact side_derivative B j s u


theorem sidePath_injective (j : Fin B.bands) (s : Bool) :
    InjOn (sidePath B j s) (Icc 0 1) := by
  intro u hu v hv h
  let b := backward B j s
  have mem (x) (hx : x ∈ Icc 0 1) : (orientedParam b x,sideLevel s) ∈ strip :=
    ⟨orientedParam_mem b hx,by cases s <;> simp [sideLevel]⟩
  have eq := band_injective B (a₁ := (j,⟨_,mem u hu⟩)) (a₂ := (j,⟨_,mem v hv⟩)) h
  have eh := congrArg (fun z : Fin B.bands × ↥strip => z.2.val.1) eq
  change orientedParam b u = orientedParam b v at eh
  cases hb : b <;> simpa [orientedParam,hb] using eh

/-- In the boundary orientation each long side occupies one strictly
increasing rim interval, lying strictly short of a full turn. -/
theorem exists_side_clock (j : Fin B.bands) (s : Bool) :
    ∃ θ : C(ℝ,ℝ), θ 0 ∈ Ico 0 1 ∧ θ 1 < θ 0 + 1 ∧
      StrictMonoOn θ (Icc 0 1) ∧ ∀ u ∈ Icc 0 1, rimParameter (sideRim B j s) (θ u) = sidePath B j s u := by
  let k := sideRim B j s
  let γ := rimParameter k
  let p := sidePath B j s
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun u => (side_derivative B j s u).continuousAt
  obtain ⟨f,ef⟩ := lift_rim_path k ⟨fun u => p u.val,cp.comp continuous_subtype_val⟩
    (fun u => side_subset_rim B j s (sidePath_mem B j s u.2))
  let F := ContinuousMap.IccExtend zero_le_one f
  have he (u : ℝ) (hu : u ∈ Icc 0 1) : γ (F u) = p u := by
    change rimParameter k (IccExtend zero_le_one f u) = _
    rw [IccExtend_of_mem _ _ hu]
    exact ef ⟨u,hu⟩
  have inc : StrictMonoOn F (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) F.continuous.continuousOn
    intro u hu
    have inside := interior_subset hu
    obtain ⟨c,hc,dc⟩ := side_positive_speed B j s u (F u) inside (he u inside)
    let T := deriv γ (F u)
    let L := ContinuousLinearMap.toSpanSingleton ℝ T
    have L_inj : Injective L := smul_left_injective ℝ (tangent_ne k (F u))
    obtain ⟨M,left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional L_inj
    have dγ : HasFDerivAt γ L (F u) := (param_derivative k (F u)).differentiableAt.hasDerivAt.hasFDerivAt
    have same : γ ∘ F =ᶠ[𝓝 u] p := (show ∀ᶠ x in 𝓝 u, x ∈ Icc 0 1 from mem_interior_iff_mem_nhds.mp hu).mono he
    have der := HasFDerivAt.of_comp_of_leftInverse F.continuous.continuousAt dγ dc.hasFDerivAt same left
    have exactSpeed : deriv F u = c := by
      rw [der.hasDerivAt.deriv]
      change M ((1:ℝ) • (c • T)) = c
      rw [one_smul]
      exact left c
    rwa [exactSpeed]
  have short : F 1 < F 0+1 := by
    by_contra! bad
    obtain ⟨u,hu,hit⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (right_mem_Icc.mpr zero_le_one)
      F.continuous.continuousOn (show F 0+1 ∈ Icc (F 0) (F 1) from ⟨by linarith,bad⟩)
    have same : p u = p 0 := by rw [← he u hu,← he 0 (by simp),hit]; exact rimParameter_periodic k (F 0)
    have eq := sidePath_injective B j s hu (by simp) same
    rw [eq] at hit
    linarith
  let θ : C(ℝ,ℝ) := ⟨fun t => F t - ⌊F 0⌋,F.continuous.sub continuous_const⟩
  refine ⟨θ,⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_,fun _ hu _ hv lt => sub_lt_sub_right (inc hu hv lt) _,?_⟩
  · change F 1 - _ < F 0 - _ + 1
    linarith
  · intro u hu
    change γ (θ u) = p u
    rw [← he u hu]
    exact (rimParameter_eq_iff k ..).mpr ⟨-⌊F 0⌋,by change F u - _ = F u + _; simp [sub_eq_add_neg]⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
