-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ArcParameter.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.FreeArc
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PlanePush

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

/-- Extend the parameter change on a segment by the identity along both rays. -/
private theorem clock_on_line {f : ℝ → ℝ} (cf : Continuous f) (F : Formulas f)
    (inj : InjOn f (Icc 0 1)) (f₀ : f 0 = 0) (f₁ : f 1 = 1) :
    ∃ e : ℝ ≃ₜ ℝ, Formulas e ∧ EqOn e f (Icc 0 1) := by
  classical
  let clock := (Icc (0:ℝ) 1).piecewise f id
  have middle : EqOn clock f (Icc 0 1) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have off {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) : clock x = x := piecewise_eq_of_notMem _ _ _ hx
  have low : EqOn clock id (Iic 0) := by
    intro x hx
    rcases (show x ≤ 0 from hx).lt_or_eq with lt | rfl
    · exact off (fun h => lt.not_ge h.1)
    · exact (middle (left_mem_Icc.mpr zero_le_one)).trans f₀
  have high : EqOn clock id (Ici 1) := by
    intro x hx
    rcases (show 1 ≤ x from hx).eq_or_lt with h | lt
    · exact h ▸ (middle (right_mem_Icc.mpr zero_le_one)).trans f₁
    · exact off (fun h => lt.not_ge h.2)
  have mon : StrictMonoOn f (Icc 0 1) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [f₀,f₁]; norm_num)
      cf.continuousOn inj
  have mid : StrictMonoOn clock (Icc 0 1) := fun x hx y hy h => by
    rw [middle hx,middle hy]; exact mon hx hy h
  have left : StrictMonoOn clock (Iic 0) := fun x hx y hy lt => by rwa [low hx,low hy]
  have right : StrictMonoOn clock (Ici 1) := fun x hx y hy lt => by rwa [high hx,high hy]
  have total : StrictMono clock := left.Iic_union_Ici (by
    rw [← Icc_union_Ici_eq_Ici (zero_le_one : (0:ℝ) ≤ 1)]
    exact mid.union right (isGreatest_Icc zero_le_one) isLeast_Ici)
  have surj : Function.Surjective clock := by
    intro y
    by_cases inside : y ∈ Icc (0:ℝ) 1
    · obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one cf.continuousOn
        (show y ∈ Icc (f 0) (f 1) by simpa only [f₀,f₁] using inside)
      exact ⟨x,(middle hx).trans he⟩
    · exact ⟨y,off inside⟩
  refine ⟨(total.orderIsoOfSurjective clock surj).toHomeomorph,?_,middle⟩
  exact F.select Formulas.id (fun x => by
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · exact Or.inl (middle hx)
    · exact Or.inr (off hx))

private theorem lift_axis_clock (p q : R3) (L : R3 →ᵃ[ℝ] ℝ) (h₀ : L p = 0) (h₁ : L q = 1)
    (e : ℝ ≃ₜ ℝ) (Fe : Formulas e) :
    ∃ J : R3 ≃ₜ R3, AffineCharts J ∧
      ∀ t : ℝ, J (AffineMap.lineMap p q t) = AffineMap.lineMap p q (e t) := by
  let v := q-p
  let act (g : ℝ ≃ₜ ℝ) (x : R3) := x + (g (L x)-L x) • v
  have sv : L.linear v = 1 := by simpa [v,h₁,h₀] using L.linear_apply_vsub q p
  have coord (g : ℝ ≃ₜ ℝ) (x : R3) : L (act g x) = g (L x) := by
    rw [show act g x = ((g (L x)-L x) • v) +ᵥ x by dsimp [act]; exact add_comm ..,
      L.map_vadd,map_smul,sv]
    simp [vadd_eq_add,smul_eq_mul]
  have inv (g : ℝ ≃ₜ ℝ) (x : R3) : act g.symm (act g x) = x := by
    change act g x + (g.symm (L (act g x))-L (act g x)) • v = x
    rw [coord,g.symm_apply_apply]
    dsimp [act]
    module
  have cont (g : ℝ ≃ₜ ℝ) : Continuous (act g) := continuous_id.add
    (((g.continuous.comp L.continuous_of_finiteDimensional).sub L.continuous_of_finiteDimensional).smul continuous_const)
  let J : R3 ≃ₜ R3 := ⟨⟨act e,act e.symm,inv e,inv e.symm⟩,cont e,cont e.symm⟩
  let V := ContinuousLinearMap.toSpanSingleton ℝ v
  have sel : Formulas J := Formulas.id.add ((Formulas.affine V.toLinearMap.toAffineMap).comp
      ((Fe.comp (Formulas.affine L)).sub (Formulas.affine L)))
  refine ⟨J,charts_of_forward_selection J sel,fun t => ?_⟩
  have param : L (AffineMap.lineMap p q t) = t := by
    rw [AffineMap.apply_lineMap,h₀,h₁,AffineMap.lineMap_apply_ring]; ring
  change AffineMap.lineMap p q t + (e (L _)-L _) • v = _
  rw [param,AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module']
  dsimp [v]
  module

theorem affine_align_endpoints (a b p q : R3) (hab : a ≠ b) (hpq : p ≠ q) :
    ∃ A : R3 ≃ᵃ[ℝ] R3, A a = p ∧ A b = q := by
  let u := b-a
  let v := q-p
  have hu : 0 < ‖u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let d := ‖v‖/‖u‖
  have hd : 0 < d := div_pos hv hu
  have eq : ‖d • u‖ = ‖v‖ := by rw [norm_smul,Real.norm_of_nonneg hd.le,div_mul_cancel₀ _ hu.ne']
  let O := (ℝ ∙ (d • u - v))ᗮ.reflection
  have ov : O (d • u) = v := Submodule.reflection_sub eq
  let D := (LinearEquiv.smulOfNeZero ℝ R3 d hd.ne').trans O.toLinearEquiv
  let A := ((AffineEquiv.constVAdd ℝ R3 (-a)).trans D.toAffineEquiv).trans (AffineEquiv.constVAdd ℝ R3 p)
  have act (x : R3) : A x = p + O (d • (-a+x)) := rfl
  refine ⟨A,by simp [act],?_⟩
  rw [act,show -a+b = u by dsimp [u]; abel,ov]
  dsimp [v]; abel

/-- Extend a parametrized polygonal embedding of a segment to an ambient
piecewise affine homeomorphism, matching the given parametrization. -/
theorem extend_free_polygonal_arc (a b : R3) (hab : a ≠ b) (f : ℝ → R3)
    (cf : Continuous f) (F : Formulas f) (inj : InjOn f (Icc 0 1)) :
    ∃ P : R3 ≃ₜ R3, AffineCharts P ∧
      ∀ t ∈ Icc (0:ℝ) 1, P (AffineMap.lineMap a b t) = f t := by
  obtain ⟨q,G,neq,cG,Ga,Gb,Gset⟩ := straighten_free_polygonal_arc zero_lt_one cf F inj
  obtain ⟨L,L₀,L₁⟩ := Submission.Lib.EdgeCirclePolygon.exists_segment_coordinate neq
  let c := L ∘ G ∘ f
  let line := AffineMap.lineMap (k := ℝ) (f 0) q
  have param (t : ℝ) : L (line t) = t := by
    rw [AffineMap.apply_lineMap,L₀,L₁,AffineMap.lineMap_apply_ring]; ring
  have back (t : ℝ) (ht : t ∈ Icc 0 1) : line (c t) = G (f t) := by
    have mem : G (f t) ∈ segment ℝ (f 0) q := Gset ▸ mem_image_of_mem G (mem_image_of_mem f ht)
    rw [segment_eq_image_lineMap] at mem
    obtain ⟨u,_,eu⟩ := mem
    change line u = G (f t) at eu
    change line (L (G (f t))) = G (f t)
    rw [← eu,param]
  have ci : InjOn c (Icc 0 1) := fun x hx y hy h => inj hx hy
    (G.injective ((back x hx).symm.trans ((congrArg line h).trans (back y hy))))
  have cF : Formulas c := (Formulas.affine L).comp (cG.forward.comp F)
  obtain ⟨e,Fe,ec⟩ := clock_on_line (L.continuous_of_finiteDimensional.comp (G.continuous.comp cf))
    cF ci (by simp only [Function.comp_apply,Ga,L₀]) (by simp only [Function.comp_apply,Gb,L₁])
  obtain ⟨J,cJ,arr⟩ := lift_axis_clock (f 0) q L L₀ L₁ e Fe
  obtain ⟨A,Aa,Ab⟩ := affine_align_endpoints a b (f 0) q hab neq
  let B := A.toContinuousAffineEquiv.toHomeomorph
  have cB : AffineCharts B := ⟨Formulas.affine A.toAffineMap,Formulas.affine A.symm.toAffineMap⟩
  refine ⟨(B.trans J).trans G.symm,(cB.trans cJ).trans cG.symm,fun t ht => ?_⟩
  have send : A (AffineMap.lineMap a b t) = line t := by
    change A.toAffineMap _ = _
    rw [AffineMap.apply_lineMap]; exact congrArg₂ (fun x y : R3 => AffineMap.lineMap x y t) Aa Ab
  change G.symm (J (A _)) = _
  rw [send,arr,ec ht]
  exact G.symm_apply_eq.mpr (back t ht)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
