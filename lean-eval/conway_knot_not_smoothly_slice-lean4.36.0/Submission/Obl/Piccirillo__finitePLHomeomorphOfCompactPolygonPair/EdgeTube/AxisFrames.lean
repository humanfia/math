-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AxisFrames.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.NormalFramePath

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory

/-- Join a positive linear automorphism fixing one vector to the identity
through linear automorphisms that fix the same vector. Its quotient by the
fixed line supplies the two-dimensional frame path. -/
theorem fixed_vector_frame_path (v : R3) (nv : v ≠ 0) (B : R3 ≃ₗ[ℝ] R3) (bv : B v = v)
    (positive : 0 < B.toLinearMap.det) :
    ∃ C : unitInterval → R3 ≃ₗ[ℝ] R3, Continuous (fun z : unitInterval × R3 => C z.1 z.2) ∧
      (∀ x, C 0 x = x) ∧ (∀ x, C 1 x = B x) ∧ ∀ t, C t v = v := by
  let W := ℝ ∙ v
  let : IsClosed (W : Set R3) := W.isClosed_of_finiteDimensional
  have fixed {x : R3} (hx : x ∈ W) : B x = x := by
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul,bv]
  have inv : W ≤ W.comap B.toLinearMap := by
    intro x hx
    change B x ∈ W
    rwa [fixed hx]
  let D := W.mapQ W B.toLinearMap inv
  have one : B.toLinearMap.restrict inv = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (fixed x.2)
  have dp : 0 < D.det := by
    simpa only [LinearMap.det_eq_det_mul_det W B.toLinearMap inv,one,LinearMap.det_id,one_mul] using positive
  let π := W.mkQ
  have πB (x : R3) : π (B x) = D (π x) := (W.mapQ_apply W B.toLinearMap x).symm
  obtain ⟨s,hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  have sec (y : R3 ⧸ W) : π (s y) = y := LinearMap.congr_fun hs y
  have inW (x : R3) : x-s (π x) ∈ W := by
    apply (Submodule.Quotient.mk_eq_zero W).mp
    change π (x-s (π x)) = 0
    rw [map_sub,sec,sub_self]
  have dim : Module.finrank ℝ (R3 ⧸ W) = 2 := by
    have hw : Module.finrank ℝ W = 1 := finrank_span_singleton nv
    have h := W.finrank_quotient_add_finrank
    rw [hw,show Module.finrank ℝ R3 = 3 by simp [R3]] at h
    omega
  obtain ⟨p,cp,p0,p1,pdet⟩ := normal_frame_path (Module.finBasisOfFinrankEq ℝ _ dim)
    D.toContinuousLinearMap dp
  let H := B.toLinearMap.comp s - s.comp D
  let L (t : unitInterval) : R3 →ₗ[ℝ] R3 :=
    LinearMap.id - s.comp π + (t:ℝ) • (H.comp π) + s.comp ((p t).toLinearMap.comp π)
  have act (t : unitInterval) (x : R3) :
      L t x = x-s (π x) + (t:ℝ) • (B (s (π x))-s (D (π x))) + s (p t (π x)) := rfl
  have reduce (t : unitInterval) (x : R3) : π (L t x) = p t (π x) := by
    rw [act,map_add,map_add,map_sub,map_smul,map_sub,πB,sec,sec,sec]
    simp
  have exactW (t : unitInterval) {x : R3} (hx : x ∈ W) : L t x = x := by
    have e : π x = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hx
    simp only [act,e,map_zero,sub_zero,smul_zero,add_zero]
  have inj (t : unitInterval) : Function.Injective (L t) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have pi : (p t) (π x) = 0 := (reduce t x).symm.trans (by rw [hx,map_zero])
    have ki : (p t).toLinearMap.ker = ⊥ := by
      by_contra hk
      exact (pdet t).ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)
    have pz : π x = 0 := (LinearMap.ker_eq_bot.mp ki) (pi.trans (map_zero (p t)).symm)
    exact (exactW t ((Submodule.Quotient.mk_eq_zero W).mp pz)).symm.trans hx
  let C (t : unitInterval) := LinearEquiv.ofBijective (L t) ⟨inj t,LinearMap.injective_iff_surjective.mp (inj t)⟩
  refine ⟨C,?_,?_,?_,fun t => exactW t (Submodule.mem_span_singleton_self v)⟩
  · change Continuous (fun z : unitInterval × R3 => L z.1 z.2)
    simp only [act]
    have cπ : Continuous (fun z : unitInterval × R3 => π z.2) := π.continuous_of_finiteDimensional.comp continuous_snd
    have cs := s.continuous_of_finiteDimensional
    have cD := D.continuous_of_finiteDimensional
    exact ((continuous_snd.sub (cs.comp cπ)).add ((continuous_subtype_val.comp continuous_fst).smul
      ((B.toContinuousLinearEquiv.continuous.comp (cs.comp cπ)).sub (cs.comp (cD.comp cπ))))).add
      (cs.comp ((cp.comp continuous_fst).clm_apply cπ))
  · intro x
    change L 0 x = x
    simp only [act,p0,show ((0:unitInterval):ℝ) = 0 from rfl,zero_smul,add_zero,ContinuousLinearMap.id_apply,sub_add_cancel]
  · intro x
    change L 1 x = B x
    rw [act,p1,show ((1:unitInterval):ℝ) = 1 from rfl,one_smul]
    change x-s (π x)+(B (s (π x))-s (D (π x)))+s (D (π x)) = B x
    have ex := fixed (inW x)
    rw [map_sub] at ex
    rw [← ex]
    abel

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
