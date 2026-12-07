-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/AnnulusSeam.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleCancellation
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleInterpolation
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Meridian

/-! Match the boundary parametrizations of a cyclic fundamental annulus before descent. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry
open Submission.Lib.RoundTubeGeometry (squareAngle)

theorem square_interpolation (r : Square ≃ₜ Square)
    (h : (ContinuousMap.id Square).Homotopic (r : C(Square,Square))) :
    ∃ m : MeridianAnnulus ≃ₜ MeridianAnnulus, (∀ p, (m p).1 = p.1) ∧
      (∀ z, m (0,z) = (0,z)) ∧ ∀ z, m (1,z) = (1,r z) := by
  let a := squareAngle
  let c := (a.symm.trans r).trans a
  have hom := (ContinuousMap.Homotopic.refl (a : C(Square,Circle))).comp
    (h.comp (.refl (a.symm : C(Circle,Square))))
  have hc : (ContinuousMap.id Circle).Homotopic (c : C(Circle,Circle)) := by
    convert hom using 1
    · ext1 z
      exact (a.apply_symm_apply z).symm
    · rfl
  obtain ⟨J,bij⟩ := CircleInterpolation.circle_isotopy_of_homotopic_id _ c.injective hc
  let F (p : MeridianAnnulus) := (p.1,a.symm (J (p.1,a p.2)))
  have cont : Continuous F := continuous_fst.prodMk (a.symm.continuous.comp
    (J.continuous.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd))))
  have inj : Injective F := by
    rintro ⟨t,z⟩ ⟨u,w⟩ eq
    change (t,a.symm (J (t,a z))) = (u,a.symm (J (u,a w))) at eq
    obtain ⟨rfl,ang⟩ := Prod.mk.inj eq
    exact Prod.ext rfl (a.injective ((bij t).1 (a.symm.injective ang)))
  have sur : Surjective F := by
    rintro ⟨t,z⟩
    obtain ⟨w,hw⟩ := (bij t).2 (a z)
    refine ⟨(t,a.symm w),Prod.ext rfl ?_⟩
    change a.symm (J (t,a (a.symm w))) = z
    change J (t,w) = a z at hw
    rw [a.apply_symm_apply,hw,a.symm_apply_apply]
  let m := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,sur⟩) cont
  refine ⟨m,fun _ => rfl,fun z => Prod.ext rfl ?_,fun z => Prod.ext rfl ?_⟩
  · change a.symm (J (0,a z)) = z
    exact (congrArg a.symm (J.map_zero_left (a z))).trans (a.symm_apply_apply z)
  · change a.symm (J (1,a z)) = r z
    have e : J (1,a z) = c (a z) := J.map_one_left _
    rw [e]
    change a.symm (a (r (a.symm (a z)))) = r z
    simp

theorem reparametrize_embedded_circle {K X : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [T2Space X] (p q : C(K,X)) (pi : Injective p) (qi : Injective q) (im : range p = range q) :
    ∃ r : K ≃ₜ K, ∀ z, q (r z) = p z := by
  let P := (p.continuous.isClosedEmbedding pi).isEmbedding.toHomeomorph
  let Q := (q.continuous.isClosedEmbedding qi).isEmbedding.toHomeomorph
  let r := (P.trans (Homeomorph.setCongr im)).trans Q.symm
  exact ⟨r,fun z => congrArg Subtype.val (Q.apply_symm_apply ((Homeomorph.setCongr im) (P z)))⟩

def annulusEnd {X : Type*} [TopologicalSpace X] (A : C(MeridianAnnulus,X)) (t : unitInterval) :
    C(Square,X) := ⟨fun z => A (t,z),A.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Nonzero angular degree on one end forces the seam mismatch to preserve
orientation. Correct it through an isotopy on the annulus. -/
theorem match_annulus_ends {X : Type*} [TopologicalSpace X] [T2Space X] (A : C(MeridianAnnulus,X))
    (i0 : Injective (annulusEnd A 0)) (i1 : Injective (annulusEnd A 1))
    (im : range (annulusEnd A 0) = range (annulusEnd A 1))
    (test : C(X,Circle)) (ess : ¬(test.comp (annulusEnd A 0)).Nullhomotopic) :
    ∃ m : MeridianAnnulus ≃ₜ MeridianAnnulus, (∀ p, (m p).1 = p.1) ∧
      (∀ z, m (0,z) = (0,z)) ∧ ∀ z, A (m (1,z)) = A (0,z) := by
  let f := test.comp (annulusEnd A 1)
  obtain ⟨r,hr⟩ := reparametrize_embedded_circle _ _ i0 i1 im
  have hcomp : f.comp (r : C(Square,Square)) = test.comp (annulusEnd A 0) :=
    ContinuousMap.ext (fun z => congrArg test (hr z))
  have hA : (annulusEnd A 0).Homotopic (annulusEnd A 1) := ⟨⟨A,fun _ => rfl,fun _ => rfl⟩⟩
  have e : ¬f.Nullhomotopic := fun h => ess (hcomp ▸ h.comp_left (r : C(Square,Square)))
  have rH := CircleDegree.cancel_square f r e (hcomp.symm ▸ (ContinuousMap.Homotopic.refl test).comp hA)
  obtain ⟨m,mt,m0,m1⟩ := square_interpolation r rH
  exact ⟨m,mt,m0,fun z => m1 z ▸ hr z⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
