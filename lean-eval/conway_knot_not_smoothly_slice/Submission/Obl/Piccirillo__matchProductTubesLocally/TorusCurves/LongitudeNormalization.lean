-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/LongitudeNormalization.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.AnnulusDescent

/-! Normalize a torus homeomorphism without changing the image of its marked longitude. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Topology
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

abbrev CircleTorus := Circle × Circle

def longitudeParam : C(Circle,CircleTorus) := (ContinuousMap.id _).prodMk (.const _ 1)

theorem range_longitudeParam : range longitudeParam = standardLongitude := by
  ext p
  exact ⟨fun ⟨_,eq⟩ => ⟨trivial,(congrArg Prod.snd eq).symm⟩,
    fun h => ⟨p.1,Prod.ext rfl (mem_singleton_iff.mp h.2).symm⟩⟩

private theorem linear_identity {a b c d : ℤ}
    (h : (linearMap a b c d).Homotopic (ContinuousMap.id _)) : linearMap a b c d = ContinuousMap.id _ := by
  have e : linearMap 1 0 0 1 = ContinuousMap.id CircleTorus :=
    ContinuousMap.ext (fun z => by simp [linearMap,character])
  rw [←e] at h
  obtain ⟨ha,hb⟩ := character_homotopic_injective ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp h)
  obtain ⟨hc,hd⟩ := character_homotopic_injective ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp h)
  rw [ha,hb,hc,hd]
  exact e

private theorem linear_representative (g : CircleTorus ≃ₜ CircleTorus) :
    ∃ a b c d : ℤ, ∃ e : CircleTorus ≃ₜ CircleTorus, (e : C(_, _)) = linearMap a b c d ∧
      (e : C(_, _)).Homotopic (g : C(CircleTorus,CircleTorus)) := by
  obtain ⟨_,⟨a,b,c,d,rfl⟩,ho⟩ := exists_linear_homotopic (g : C(CircleTorus,CircleTorus))
  obtain ⟨_,⟨i,j,k,l,rfl⟩,hi⟩ := exists_linear_homotopic (g.symm : C(CircleTorus,CircleTorus))
  have right : (linearMap a b c d).comp (linearMap i j k l) = ContinuousMap.id _ := by
    rw [linearMap_comp]
    apply linear_identity
    rw [←linearMap_comp,←show (g : C(CircleTorus,CircleTorus)).comp (g.symm : C(CircleTorus,CircleTorus)) =
      ContinuousMap.id _ from ContinuousMap.ext g.apply_symm_apply]
    exact ho.comp hi
  have left : (linearMap i j k l).comp (linearMap a b c d) = ContinuousMap.id _ := by
    rw [linearMap_comp]
    apply linear_identity
    rw [←linearMap_comp,←show (g.symm : C(CircleTorus,CircleTorus)).comp (g : C(CircleTorus,CircleTorus)) =
      ContinuousMap.id _ from ContinuousMap.ext g.symm_apply_apply]
    exact hi.comp ho
  let e : CircleTorus ≃ₜ CircleTorus :=
    { toFun := linearMap a b c d
      invFun := linearMap i j k l
      left_inv := DFunLike.congr_fun left
      right_inv := DFunLike.congr_fun right
      continuous_toFun := (linearMap a b c d).continuous
      continuous_invFun := (linearMap i j k l).continuous }
  exact ⟨a,b,c,d,e,rfl,ho⟩

private theorem power_surjective {n : ℤ} (hn : n ≠ 0) : Surjective (CircleDegree.power n) := by
  intro z
  obtain ⟨t,rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t/(n:ℝ)),?_⟩
  change Circle.exp (t/(n:ℝ)) ^ n = Circle.exp t
  rw [←Circle.exp_intCast_mul]
  apply congrArg Circle.exp
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp [nz]

/-- If the normal-angle coordinate of a marked longitude is nullhomotopic, the
linear part of the ambient torus homeomorphism preserves its standard source
longitude. Removing that linear part makes the map homotopic to the identity. -/
theorem normalize_longitude (g : CircleTorus ≃ₜ CircleTorus)
    (hn : (ContinuousMap.snd.comp ((g : C(CircleTorus,CircleTorus)).comp longitudeParam)).Nullhomotopic) :
    ∃ b : CircleTorus ≃ₜ CircleTorus, (ContinuousMap.id _).Homotopic (b : C(CircleTorus,CircleTorus)) ∧
      b '' standardLongitude = g '' standardLongitude := by
  obtain ⟨a,b,c,d,E,lin,hom⟩ := linear_representative g
  have es (z : Circle) : E (z,1) = (z^a,z^c) := by
    have h := DFunLike.congr_fun lin (z,1)
    simpa [linearMap,character] using h
  have angle : ContinuousMap.snd.comp ((E : C(CircleTorus,CircleTorus)).comp longitudeParam) =
      CircleDegree.power c := ContinuousMap.ext (fun z => congrArg Prod.snd (es z))
  obtain ⟨u,hu⟩ := hn
  have h := ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp (hom.comp (.refl longitudeParam))).trans hu
  have constant : (ContinuousMap.const Circle u).Homotopic (ContinuousMap.const Circle 1) :=
    ⟨(PathConnectedSpace.somePath u 1).toHomotopyConst⟩
  have zero : CircleDegree.power 0 = ContinuousMap.const Circle 1 := ContinuousMap.ext (by simp [CircleDegree.power])
  have cz : c = 0 := CircleDegree.power_unique (angle ▸ zero.symm ▸ h.trans constant)
  subst c
  have es' (z : Circle) : E (z,1) = (z^a,1) := by simpa using es z
  have an : a ≠ 0 := by
    rintro rfl
    exact Circle.exp_pi_ne_one (congrArg Prod.fst (E.injective
      (show E (Circle.exp Real.pi,1) = E (1,1) by simp [es'])))
  have keep : E '' standardLongitude = standardLongitude := by
    apply Subset.antisymm
    · rintro _ ⟨⟨x,y⟩,hs,rfl⟩
      have hy : y = 1 := hs.2
      rw [hy,es']
      exact ⟨trivial,rfl⟩
    · rintro ⟨x,y⟩ hy
      obtain ⟨z,hz⟩ := power_surjective an x
      exact ⟨(z,1),⟨trivial,rfl⟩,(es' z).trans (Prod.ext hz (mem_singleton_iff.mp hy.2).symm)⟩
  have keepinv : E.symm '' standardLongitude = standardLongitude := by
    calc
      E.symm '' standardLongitude = E.symm '' (E '' standardLongitude) := congrArg (image E.symm) keep.symm
      _ = standardLongitude := by rw [E.image_symm,E.preimage_image]
  have eq : (E : C(CircleTorus,CircleTorus)).comp (E.symm : C(CircleTorus,CircleTorus)) = ContinuousMap.id _ :=
    ContinuousMap.ext E.apply_symm_apply
  refine ⟨E.symm.trans g,eq ▸ hom.comp (.refl (E.symm : C(CircleTorus,CircleTorus))),?_⟩
  change (g ∘ E.symm) '' standardLongitude = _
  rw [image_comp,keepinv]

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
