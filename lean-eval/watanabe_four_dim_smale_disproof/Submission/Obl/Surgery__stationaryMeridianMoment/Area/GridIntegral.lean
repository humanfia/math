-- Adapted from o050/x0157, eeb84c5, Submission/Lib/StationaryMeridianArea/GridIntegral.lean.
-- Adapted from: here:o050
import Submission.Obl.Surgery__stationaryMeridianMoment.Area.TurnGrid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The line integral along a lifted grid loop

On each vertical the grid function has local lift k b. On the interior
of a horizontal edge both its value and the second coordinate are locally
constant. This gives the derivative even at the grid vertices. -/

namespace Submission.Obl.Surgery__stationaryMeridianMoment.Area.GridIntegral

open TurnGrid TunnelTurns Set Filter Topology MeasureTheory
open scoped unitInterval
noncomputable section

private theorem within_to_germ {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    {p : ℝ → Prop} (h : ∀ᶠ t : I in 𝓝 ⟨x,hx.1.le,hx.2.le⟩, p t) : ∀ᶠ t in 𝓝 x, p t := by
  have hm := map_nhds_subtype_val (s := Icc (0:ℝ) 1) ⟨x,hx.1.le,hx.2.le⟩
  change map Subtype.val _ = 𝓝[Icc 0 1] x at hm
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx.1 hx.2)] at hm
  rwa [← hm]

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- The integer computed on the grid equals the actual boundary integral
with its orientation. Only the second coordinate needs a derivative. -/
theorem integral_eq_winding (P : Path TurnGrid.zero TurnGrid.zero) (a b v : ℝ → ℝ)
    (hP : ∀ t : I, (P t).val = (a t,b t))
    (hb : ContinuousOn b (Icc 0 1))
    (hv : ∀ x ∈ Ioo 0 1, HasDerivAt b (v x) x)
    (hi : IntervalIntegrable (fun t ↦ a t * v t) volume 0 1) :
    (∫ t in (0:ℝ)..1, a t * v t) = (winding P : ℝ) := by
  let cov := AddCircle.isCoveringMap_coe (1:ℝ)
  let γ := P.map read.continuous
  have h0 : γ 0 = ((0:ℝ):C₁) := γ.source.trans (by simp)
  let G : C(I,ℝ) := cov.liftPath γ.toContinuousMap 0 h0
  have hG (t : I) : (G t : C₁) = value (P t) :=
    congrFun (cov.liftPath_lifts γ.toContinuousMap 0 h0) t
  let g := IccExtend (zero_le_one : (0:ℝ) ≤ 1) G
  have hg (s : I) : g s = G s := IccExtend_of_mem _ _ s.prop
  have hc : Continuous g := continuous_IccExtend_iff.mpr G.continuous
  have hbI : Continuous (fun t : I ↦ b t) := continuousOn_iff_continuous_domRestrict.mp hb
  have d (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt g (a x * v x) x := by
    let s : I := ⟨x,hx.1.le,hx.2.le⟩
    by_cases ha : ((a x : ℝ) : C₁) = 0
    · obtain ⟨k,hk⟩ := integral_iff.mp ha
      have hk' : (P s).val.1 = k := (congrArg Prod.fst (hP s)).trans hk.symm
      have he := (value_vertical hk').comp_tendsto P.continuous.continuousAt
      have hGk : (fun t : I ↦ (G t : C₁)) =ᶠ[𝓝 s] fun t ↦ ((k * b t : ℝ) : C₁) := by
        filter_upwards [he] with t ht
        change value (P t) = k • ((P t).val.2 : C₁) at ht
        rw [hG,ht,hP]
        exact (AddCircle.coe_zsmul (1:ℝ) (n := k) (x := b t)).symm.trans
          (congrArg (fun v : ℝ ↦ (v:C₁)) (zsmul_eq_mul _ _))
      let c := G s - k * b s
      have heq : g =ᶠ[𝓝 x] fun t ↦ k*b t+c := by
        apply within_to_germ hx
        filter_upwards [lift_germ G.continuous.continuousAt
          (continuousAt_const.mul hbI.continuousAt) hGk] with t ht
        exact (hg t).trans ht
      rw [← hk]
      exact (((hv x hx).const_mul (k:ℝ)).add_const c).congr_of_eventuallyEq heq
    · have hk' : ((P s).val.1 : C₁) ≠ 0 := by
        rw [hP]; exact ha
      have he := (value_horizontal hk').comp_tendsto P.continuous.continuousAt
      have hGk : (fun t : I ↦ (G t : C₁)) =ᶠ[𝓝 s] fun _ ↦ ((0:ℝ) : C₁) := by
        filter_upwards [he] with t ht
        exact (hG t).trans ht
      have eqg : g =ᶠ[𝓝 x] fun _ ↦ G s := by
        apply within_to_germ hx
        filter_upwards [lift_germ G.continuous.continuousAt continuousAt_const hGk] with t ht
        simpa only [sub_zero,zero_add] using (hg t).trans ht
      have hproj : Continuous (fun t : I ↦ ((P t).val.1 : C₁)) :=
        (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_subtype_val.comp P.continuous).fst)
      have hB : (fun t : I ↦ (b t : C₁)) =ᶠ[𝓝 s] fun _ ↦ ((0:ℝ) : C₁) := by
        filter_upwards [hproj.continuousAt.eventually_ne hk'] with t ht
        exact (congrArg (fun z : ℝ × ℝ ↦ (z.2 : C₁)) (hP t)).symm.trans ((P t).prop.resolve_left ht)
      have eqb : b =ᶠ[𝓝 x] fun _ ↦ b x := by
        apply within_to_germ hx
        change (fun t : I ↦ b t) =ᶠ[𝓝 s] fun _ ↦ b s
        simpa only [sub_zero,zero_add] using lift_germ hbI.continuousAt continuousAt_const hB
      have db : v x = 0 := (hv x hx).unique ((hasDerivAt_const x (b x)).congr_of_eventuallyEq eqb)
      rw [db,mul_zero]
      exact (hasDerivAt_const x (G s)).congr_of_eventuallyEq eqg
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hc.continuousOn
    (fun x hx ↦ (d x hx).hasDerivWithinAt) hi]
  have hw := AddCircle.windingNumber_eq_div (p := (1:ℝ)) γ G (funext hG)
  change (winding P : ℝ) = (G 1-G 0)/1 at hw
  simpa only [div_one,show g 1 = G 1 from hg 1,show g 0 = G 0 from hg 0] using hw.symm

end
end Submission.Obl.Surgery__stationaryMeridianMoment.Area.GridIntegral
