import Submission.Obl.Piccirillo__realizeTorusWindingPL.Twist

/-! A common change of circle coordinate on the two factors commutes with
integer winding matrices up to ordinary homotopy. -/

noncomputable section
namespace Submission.Obl.Piccirillo__realizeTorusWindingPL

open Set Function
open Submission.Lib.SolidTorusSlopes

def multiplyAngle (n : ℤ) : C(Angle,Angle) := ⟨(n • ·), by fun_prop⟩

/-- Subtract the endpoint increment of a real lift over one period.
The remainder descends to a real-valued function on the circle. -/
theorem circle_homotopic (f : C(Angle,Angle)) :
    ∃ n : ℤ, f.Homotopic (multiplyAngle n) := by
  let q : C(ℝ,Angle) := ⟨((↑) : ℝ → Angle),AddCircle.continuous_mk' 1⟩
  obtain ⟨v,_,hv⟩ := angle_rep (f 0)
  obtain ⟨F,⟨_,hF⟩,_⟩ := (AddCircle.isCoveringMap_coe (1:ℝ)).existsUnique_continuousMap_lifts
    (f.comp q) 0 v (by exact hv)
  have h (s : ℝ) : ((F s : ℝ) : Angle) = f (s : Angle) := congrFun hF s
  have hd : ((F 1 - F 0 : ℝ) : Angle) = 0 := by
    rw [AddCircle.coe_sub,h,h,AddCircle.coe_period,AddCircle.coe_zero,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hd
  let g (s : ℝ) := F s - n • s
  let D := AddCircle.liftIco (1:ℝ) 0 g
  have hc : Continuous D := AddCircle.liftIco_zero_continuous (by
    change F 0 - n • (0:ℝ) = F 1 - n • (1:ℝ)
    rw [smul_zero,sub_zero,hn]; abel)
    (by unfold g; fun_prop)
  have he (a : Angle) : ((D a : ℝ) : Angle) + n • a = f a := by
    obtain ⟨s,hs,rfl⟩ := angle_rep a
    change ((AddCircle.liftIco 1 0 g (s:Angle) : ℝ) : Angle) + _ = _
    rw [AddCircle.liftIco_zero_coe_apply hs]
    change ((F s - n • s : ℝ) : Angle) + _ = _
    rw [AddCircle.coe_sub,AddCircle.coe_zsmul,sub_add_cancel,h]
  refine ⟨n,⟨{ toFun := fun p => ((((1-(p.1:ℝ))*D p.2 : ℝ)) : Angle) + n • p.2
               continuous_toFun := ?_,map_zero_left := ?_,map_one_left := ?_ }⟩⟩
  · exact ((AddCircle.continuous_mk' 1).comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (hc.comp continuous_snd))).add ((continuous_const_smul n).comp continuous_snd)
  · intro a; simpa using he a
  · intro a; simp [multiplyAngle]

def boundaryMap (e d : ℤˣ) (k : ℤ) : Torus ≃ₜ Torus :=
  (marking.symm.trans (triangular e d k)).trans marking

theorem boundary_homotopic (e d : ℤˣ) (k : ℤ) :
    (boundaryMap e d k : C(Torus,Torus)).Homotopic (slope e d k) := by
  obtain ⟨n,hn⟩ := circle_homotopic (reparam : C(Angle,Angle))
  let m := (multiplyAngle n).prodMap (multiplyAngle n)
  have hm : (marking : C(Torus,Torus)).Homotopic m := marking_homotopic.trans (hn.prodMap hn)
  let S := slope e d k
  have hor : m.comp S = S.comp m := by
    ext z : 1
    change (n • ((e:ℤ) • z.1), n • (k • z.1 + (d:ℤ) • z.2)) =
      ((e:ℤ) • (n • z.1), k • (n • z.1) + (d:ℤ) • (n • z.2))
    rw [smul_add,smul_comm n (e:ℤ),smul_comm n k,smul_comm n (d:ℤ)]
  have h₁ := hm.comp (ContinuousMap.Homotopic.refl S)
  rw [hor] at h₁
  have h₂ := h₁.trans ((ContinuousMap.Homotopic.refl S).comp hm.symm)
  have h₃ := h₂.comp (ContinuousMap.Homotopic.refl (marking.symm : C(Torus,Torus)))
  have he : (S.comp (marking : C(Torus,Torus))).comp (marking.symm : C(Torus,Torus)) = S := by
    ext z : 1
    simp
  rw [he] at h₃
  exact h₃

end Submission.Obl.Piccirillo__realizeTorusWindingPL
