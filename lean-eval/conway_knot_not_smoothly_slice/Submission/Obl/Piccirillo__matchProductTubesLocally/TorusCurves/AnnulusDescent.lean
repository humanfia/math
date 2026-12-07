-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/AnnulusDescent.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.AnnulusSeam
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CutBalls
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.FreeLoops

/-! Close a marked annulus to a torus homeomorphism carrying a standard longitude. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Function Topology Submission.Lib.SquareTubeGeometry
open Submission.Lib.RoundTubeGeometry (squareAngle)
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
  (phaseCircle phaseCircle_eq phaseCircle_continuous phaseCircle_surjective)

def closeAnnulus : C(MeridianAnnulus,Circle × Circle) :=
  ⟨fun p => (squareAngle p.2,phaseCircle p.1), (squareAngle.continuous.comp continuous_snd).prodMk
    (phaseCircle_continuous.comp (continuous_subtype_val.comp continuous_fst))⟩

private theorem phase_fibers (t u : unitInterval) (e : phaseCircle t = phaseCircle u) :
    t = u ∨ (t = 0 ∧ u = 1) ∨ (t = 1 ∧ u = 0) := by
  obtain ⟨k,hk⟩ := phaseCircle_eq.mp e
  have hkl : (-1:ℤ) ≤ k := by exact_mod_cast (show (-1:ℝ) ≤ k by linarith [t.2.1,u.2.2])
  have hku : k ≤ 1 := by exact_mod_cast (show (k:ℝ) ≤ 1 by linarith [t.2.2,u.2.1])
  interval_cases k <;> norm_num at hk
  · exact Or.inr (Or.inl ⟨Subtype.ext (by change t.val=0; linarith [t.2.1,u.2.2]),
      Subtype.ext (by change u.val=1; linarith [t.2.1,u.2.2])⟩)
  · exact Or.inl (Subtype.ext hk)
  · exact Or.inr (Or.inr ⟨Subtype.ext (by change t.val=1; linarith [t.2.2,u.2.1]),
      Subtype.ext (by change u.val=0; linarith [t.2.2,u.2.1])⟩)

theorem closeAnnulus_zero (z : Square) : closeAnnulus (0,z) = (squareAngle z,1) := by
  change (_,phaseCircle 0) = _
  simp [phaseCircle]

theorem closeAnnulus_one (z : Square) : closeAnnulus (1,z) = closeAnnulus (0,z) := by
  rw [closeAnnulus_zero]
  change (_,phaseCircle 1) = _
  simp [phaseCircle]

private theorem closeAnnulus_surjective : Surjective closeAnnulus := by
  rintro ⟨z,a⟩
  obtain ⟨t,ht⟩ := phaseCircle_surjective a
  exact ⟨(t,squareAngle.symm z),Prod.ext (squareAngle.apply_symm_apply _) ht⟩

def standardLongitude : Set (Circle × Circle) := univ ×ˢ {1}

theorem standardLongitude_eq : standardLongitude = range (fun z : Square => closeAnnulus (0,z)) := by
  ext p
  constructor
  · rintro ⟨_,h⟩
    exact ⟨squareAngle.symm p.1,(closeAnnulus_zero _).trans (Prod.ext (squareAngle.apply_symm_apply _) (mem_singleton_iff.mp h).symm)⟩
  · rintro ⟨z,rfl⟩
    change closeAnnulus (0,z) ∈ standardLongitude
    rw [closeAnnulus_zero]
    exact ⟨trivial,rfl⟩

theorem descend_matched_annulus {X : Type*} [TopologicalSpace X] [T2Space X] (A : C(MeridianAnnulus,X))
    (sur : Surjective A) (inj : Injective (annulusEnd A 0))
    (seam : ∀ z, A (1,z) = A (0,z))
    (fib : ∀ p q, A p = A q → p = q ∨ (p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) :
    ∃ b : (Circle × Circle) ≃ₜ X, ∀ p, b (closeAnnulus p) = A p := by
  apply @descend_cut_homeomorph MeridianAnnulus MeridianAnnulus _ _ _ _ _ _ closeAnnulus A
    (IsQuotientMap.of_surjective_continuous closeAnnulus_surjective closeAnnulus.continuous)
    (IsQuotientMap.of_surjective_continuous sur A.continuous) (Homeomorph.refl _)
  rintro ⟨t,z⟩ ⟨u,w⟩
  change closeAnnulus (t,z) = closeAnnulus (u,w) ↔ A (t,z) = A (u,w)
  constructor
  · intro h
    have hzw : z = w := squareAngle.injective (congrArg Prod.fst h)
    subst w
    rcases phase_fibers t u (congrArg Prod.snd h) with eq | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [eq]
    · exact (seam z).symm
    · exact seam z
  · intro h
    rcases fib (t,z) (u,w) h with r | lo | hi
    · exact congrArg closeAnnulus r
    · obtain ⟨ht,hu⟩ := lo
      change t=0 at ht
      change u=1 at hu
      subst t u
      have zw := inj (show annulusEnd A 0 z = annulusEnd A 0 w from h.trans (seam w))
      rw [zw,closeAnnulus_one]
    · obtain ⟨ht,hu⟩ := hi
      change t=1 at ht
      change u=0 at hu
      subst t u
      have zw := inj (show annulusEnd A 0 z = annulusEnd A 0 w from (seam z).symm.trans h)
      rw [zw,closeAnnulus_one]

/-- An annulus covering its torus with only cross-end identifications yields a
torus homeomorphism once the common boundary has nonzero angular degree. -/
theorem straighten_cut_annulus {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : C(Square,X)) (fi : Injective f) (test : C(X,Circle)) (ess : ¬(test.comp f).Nullhomotopic)
    (A : C(MeridianAnnulus,X)) (sur : Surjective A) (lo : range (annulusEnd A 0) = range f)
    (up : range (annulusEnd A 1) = range f)
    (fib : ∀ p q, A p = A q → p = q ∨ (p.1 = 1 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 1)) :
    ∃ b : (Circle × Circle) ≃ₜ X, b '' standardLongitude = range f := by
  have ei (c : unitInterval) : Injective (annulusEnd A c) := by
    intro z w h
    rcases fib (c,z) (c,w) h with same | eq | eq
    · exact congrArg Prod.snd same
    · exact False.elim (one_ne_zero (eq.1.symm.trans eq.2))
    · exact False.elim (zero_ne_one (eq.1.symm.trans eq.2))
  obtain ⟨r,hr⟩ := reparametrize_embedded_circle f _ fi (ei 0) lo.symm
  have test0 : ¬(test.comp (annulusEnd A 0)).Nullhomotopic := by
    intro h
    have eq : (test.comp (annulusEnd A 0)).comp (r : C(Square,Square)) = test.comp f :=
      ContinuousMap.ext (fun z => congrArg test (hr z))
    exact ess (eq ▸ h.comp_left (r : C(Square,Square)))
  obtain ⟨m,mt,m0,m1⟩ := match_annulus_ends A (ei 0) (ei 1) (lo.trans up.symm) test test0
  let F := A.comp (m : C(MeridianAnnulus,MeridianAnnulus))
  have start (z : Square) : F (0,z) = A (0,z) := congrArg A (m0 z)
  have inj : Injective (annulusEnd F 0) := fun z w eq => ei 0 ((start z).symm.trans (eq.trans (start w)))
  obtain ⟨b,hb⟩ := descend_matched_annulus F (sur.comp m.surjective) inj
    (fun z => (m1 z).trans (start z).symm) (fun p q eq => by
      rcases fib (m p) (m q) eq with same | first | last
      · exact Or.inl (m.injective same)
      · exact Or.inr (Or.inr ⟨(mt p).symm.trans first.1,(mt q).symm.trans first.2⟩)
      · exact Or.inr (Or.inl ⟨(mt p).symm.trans last.1,(mt q).symm.trans last.2⟩))
  refine ⟨b,?_⟩
  rw [standardLongitude_eq,←range_comp,←lo]
  exact congrArg range (funext fun z => (hb (0,z)).trans (start z))

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
