-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AffinePoleReduction.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PointModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.RayGerm

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

/-- Extend one marked germ of a chart fixing an interval. The full interval
is fixed by the extension and its germ at the other end is a single affine
equivalence fixing the line. -/
theorem one_pole_with_affine_other (a b : R3) (ne : a ≠ b) (h : R3 ≃ₜ R3)
    (fix : EqOn h id (segment ℝ a b)) (pl : PLAt h a) :
    ∃ (P : R3 ≃ₜ R3) (A : R3 ≃ᵃ[ℝ] R3), AffineCharts P ∧ EqOn P id (segment ℝ a b) ∧
      ⇑P =ᶠ[𝓝 a] h ∧ ⇑P =ᶠ[𝓝 b] A := by
  let v := b-a
  have nv : v ≠ 0 := sub_ne_zero.mpr ne.symm
  have ha : h a = a := fix (left_mem_segment ..)
  obtain ⟨g,cg,_,hom,near⟩ := conical_point_chart h a pl
  have sv (t : ℝ) (ht : t ∈ Icc 0 1) : t • v+a ∈ segment ℝ a b := by
    simpa only [AffineMap.lineMap_apply_module',v] using lineMap_mem_segment ℝ a b ht
  have tc : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => t • v) := by fun_prop
    simpa only [zero_smul] using c.tendsto 0
  have little : ∀ᶠ t : ℝ in 𝓝 0, t < 1 := Iio_mem_nhds zero_lt_one
  obtain ⟨t,tp,bound,gt⟩ := (little.and (near.comp_tendsto tc)).exists_gt
  have gv : g v = v := by
    apply smul_right_injective R3 tp.ne'
    change t • g v = t • v
    rw [← hom t tp.le]
    change g (t • v) = h (t • v+a)-h a at gt
    rw [gt,ha,fix (sv t ⟨tp.le,bound.le⟩),id_eq,add_sub_cancel_right]
  obtain ⟨Q,B,cQ,_,qray,q0,qv⟩ := flatten_on_ray g cg hom v nv gv
  let A := AffineEquiv.constVAdd ℝ R3 a
  let f := A.toContinuousAffineEquiv.toHomeomorph
  have cf : AffineCharts f := ⟨Formulas.affine A.toAffineMap,Formulas.affine A.symm.toAffineMap⟩
  have fa (x : R3) : f x = x+a := add_comm .. 
  have fsub (x : R3) : f.symm x = x-a := f.symm_apply_eq.mpr (by rw [fa,sub_add_cancel])
  have R0 : Tendsto f.symm (𝓝 a) (𝓝 0) := by simpa only [fsub,sub_self] using f.symm.continuous.tendsto a
  have Rv : Tendsto f.symm (𝓝 b) (𝓝 v) := by simpa only [fsub,v] using f.symm.continuous.tendsto b
  let P := (f.symm.trans Q).trans f
  let L := (A.symm.trans B.toAffineEquiv).trans A
  refine ⟨P,L,(cf.symm.trans cQ).trans cf,?_,?_,?_⟩
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨u,hu,rfl⟩
    change f (Q (f.symm (AffineMap.lineMap a b u))) = AffineMap.lineMap a b u
    rw [AffineMap.lineMap_apply_module',fsub,add_sub_cancel_right,qray u hu.1,fa]
  · filter_upwards [(q0.trans near).comp_tendsto R0] with x hx
    change Q (f.symm x) = h (f.symm x+a)-h a at hx
    change f (Q (f.symm x)) = h x
    rw [fa,hx,fsub,sub_add_cancel,ha,sub_add_cancel]
  · filter_upwards [qv.comp_tendsto Rv] with x hx
    exact congrArg f hx

/-- Matching both pole germs for a chart fixing an interval reduces to
matching two ordinary affine germs of another chart fixing the same interval. -/
theorem both_poles_of_affine_germs (a b : R3) (ne : a ≠ b)
    (affineMarks : ∀ (k : R3 ≃ₜ R3) (A : R3 ≃ᵃ[ℝ] R3),
      EqOn k id (segment ℝ a b) → ⇑k =ᶠ[𝓝 a] A → ⇑k =ᶠ[𝓝 b] id →
      ∃ P : R3 ≃ₜ R3, AffineCharts P ∧ EqOn P id (segment ℝ a b) ∧
        ⇑P =ᶠ[𝓝 a] k ∧ ⇑P =ᶠ[𝓝 b] k)
    (h : R3 ≃ₜ R3) (fix : EqOn h id (segment ℝ a b)) (pa : PLAt h a) (pb : PLAt h b) :
    ∃ P : R3 ≃ₜ R3, AffineCharts P ∧ EqOn P id (segment ℝ a b) ∧
      ⇑P =ᶠ[𝓝 a] h ∧ ⇑P =ᶠ[𝓝 b] h := by
  obtain ⟨S,_,cS,Sfix,Sa,_⟩ := one_pole_with_affine_other a b ne h fix pa
  let j := h.trans S.symm
  have fixed (x : R3) (hx : x ∈ segment ℝ a b) : j x = x :=
    S.symm_apply_eq.mpr ((fix hx).trans (Sfix hx).symm)
  have ja : ⇑j =ᶠ[𝓝 a] id := Sa.mono fun x hx => S.symm_apply_eq.mpr hx.symm
  obtain ⟨F,hF⟩ := cS.backward
  have plS : HasAffineFormulasAt S.symm (h b) := ⟨F,Eventually.of_forall hF⟩
  obtain ⟨T,A,cT,Tfix,Tb,Ta⟩ := one_pole_with_affine_other b a ne.symm j
    ((segment_symm ℝ a b) ▸ fixed) (plS.comp pb h.continuous.continuousAt)
  rw [segment_symm ℝ b a] at Tfix
  let k := j.trans T.symm
  have kfix : EqOn k id (segment ℝ a b) := fun x hx =>
    T.symm_apply_eq.mpr ((fixed x hx).trans (Tfix hx).symm)
  have Tb' : ⇑k =ᶠ[𝓝 b] id := Tb.mono fun x hx => T.symm_apply_eq.mpr hx.symm
  have ta0 : T a = a := Tfix (left_mem_segment ..)
  have inva : T.symm a = a := T.symm_apply_eq.mpr ta0.symm
  have tc : Tendsto T.symm (𝓝 a) (𝓝 a) := by simpa only [inva] using T.symm.continuous.tendsto a
  have ka : ⇑k =ᶠ[𝓝 a] A.symm := by
    filter_upwards [ja,Ta.comp_tendsto tc] with x jx tx
    change T.symm (j x) = A.symm x
    rw [show j x=x from jx]
    apply A.injective
    exact tx.symm.trans ((T.apply_symm_apply x).trans (A.apply_symm_apply x).symm)
  obtain ⟨P,cP,Pfix,Pa,Pb⟩ := affineMarks k A.symm kfix ka Tb'
  let Q := (P.trans T).trans S
  have e (x : R3) (hx : P x = k x) : Q x = h x := by
    change S (T (P x)) = h x
    rw [hx]
    change S (T (T.symm (S.symm (h x)))) = h x
    rw [T.apply_symm_apply,S.apply_symm_apply]
  refine ⟨Q,(cP.trans cT).trans cS,fun x hx => ?_,Pa.mono e,Pb.mono e⟩
  change S (T (P x)) = x
  rw [Pfix hx,id_eq,Tfix hx,id_eq,Sfix hx,id_eq]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
