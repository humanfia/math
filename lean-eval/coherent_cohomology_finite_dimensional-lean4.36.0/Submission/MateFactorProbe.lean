import Submission.ProjectiveProjectionFormulaLocal
import Submission.ModuleBeckChevalley
import Mathlib.CategoryTheory.Adjunction.Mates

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.MateFactorProbe

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (j : Fin (N + 1))

private abbrev U := Submission.ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev f :
    (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j

noncomputable def a0 :
    (Scheme.Modules.restrictFunctor (U R N j).ι ⋙
      Scheme.Modules.pullback (f R N i j)) ⊣
    (Scheme.Modules.pushforward (f R N i j) ⋙
      Scheme.Modules.pushforward (U R N j).ι) :=
  (Scheme.Modules.restrictAdjunction (U R N j).ι).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j))

noncomputable def a1 :
    (Scheme.Modules.pullback (U R N j).ι ⋙
      Scheme.Modules.pullback (f R N i j)) ⊣
    (Scheme.Modules.pushforward (f R N i j) ⋙
      Scheme.Modules.pushforward (U R N j).ι) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (U R N j).ι).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j))

noncomputable def a2 :
    Scheme.Modules.pullback ((f R N i j) ≫ (U R N j).ι) ⊣
      Scheme.Modules.pushforward ((f R N i j) ≫ (U R N j).ι) :=
  Scheme.Modules.pullbackPushforwardAdjunction _

noncomputable def a3 :
    Scheme.Modules.pullback ((P R N i j).ι ≫ i) ⊣
      Scheme.Modules.pushforward ((P R N i j).ι ≫ i) :=
  Scheme.Modules.pullbackPushforwardAdjunction _

noncomputable def a4 :
    (Scheme.Modules.pullback i ⋙ Scheme.Modules.pullback (P R N i j).ι) ⊣
    (Scheme.Modules.pushforward (P R N i j).ι ⋙ Scheme.Modules.pushforward i) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (P R N i j).ι)

noncomputable def a5 :
    (Scheme.Modules.pullback i ⋙ Scheme.Modules.restrictFunctor (P R N i j).ι) ⊣
    (Scheme.Modules.pushforward (P R N i j).ι ⋙ Scheme.Modules.pushforward i) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).comp
    (Scheme.Modules.restrictAdjunction (P R N i j).ι)

noncomputable def t1 :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ⟶
      Scheme.Modules.pullback (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) :=
  Functor.whiskerRight
    (Scheme.Modules.restrictFunctorIsoPullback (U R N j).ι).hom
    (Scheme.Modules.pullback (f R N i j))

noncomputable def t2 :
    Scheme.Modules.pullback (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ⟶
      Scheme.Modules.pullback ((f R N i j) ≫ (U R N j).ι) :=
  (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).hom

noncomputable def t3 :
    Scheme.Modules.pullback ((f R N i j) ≫ (U R N j).ι) ⟶
      Scheme.Modules.pullback ((P R N i j).ι ≫ i) :=
  (Scheme.Modules.pullbackCongr
    (Submission.ProjectiveProjectionFormulaLocal.chartMap_ι R N i j)).hom

noncomputable def t4 :
    Scheme.Modules.pullback ((P R N i j).ι ≫ i) ⟶
      Scheme.Modules.pullback i ⋙
        Scheme.Modules.pullback (P R N i j).ι :=
  (Scheme.Modules.pullbackComp (P R N i j).ι i).inv

noncomputable def t5 :
    Scheme.Modules.pullback i ⋙
        Scheme.Modules.pullback (P R N i j).ι ⟶
      Scheme.Modules.pullback i ⋙
        Scheme.Modules.restrictFunctor (P R N i j).ι :=
  Functor.whiskerLeft (Scheme.Modules.pullback i)
    (Scheme.Modules.restrictFunctorIsoPullback (P R N i j).ι).inv

set_option maxRecDepth 4000 in
lemma mate_t1 :
    conjugateEquiv (a1 R N i j) (a0 R N i j) (t1 R N i j) = 𝟙 _ := by
  change
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        (Functor.whiskerRight
          (Scheme.Modules.restrictFunctorIsoPullback (U R N j).ι).hom
          (Scheme.Modules.pullback (f R N i j))) =
      𝟙 _
  rw [conjugateEquiv_whiskerRight]
  ext M
  simp [Scheme.Modules.restrictFunctorIsoPullback,
    Adjunction.leftAdjointUniq]

set_option maxRecDepth 4000 in
lemma mate_t2 :
    conjugateEquiv (a2 R N i j) (a1 R N i j) (t2 R N i j) =
      (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).inv := by
  change
    conjugateEquiv (a2 R N i j) (a1 R N i j)
        (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).hom =
      (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).inv
  have h :=
    Scheme.Modules.conjugateEquiv_pullbackComp_inv
      (f R N i j) (U R N j).ι
  have hcomp :=
    conjugateEquiv_comm (a1 R N i j) (a2 R N i j)
      (show
        (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).hom ≫
          (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).inv = 𝟙 _ by
        simp)
  change
    conjugateEquiv (a1 R N i j) (a2 R N i j)
        (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).inv ≫
      conjugateEquiv (a2 R N i j) (a1 R N i j)
        (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).hom =
      𝟙 _ at hcomp
  have h' :
      conjugateEquiv (a1 R N i j) (a2 R N i j)
          (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).inv =
        (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).hom := by
    change
      conjugateEquiv
          ((Scheme.Modules.pullbackPushforwardAdjunction (U R N j).ι).comp
            (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
          (Scheme.Modules.pullbackPushforwardAdjunction
            ((f R N i j) ≫ (U R N j).ι))
          (Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι).inv =
        (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).hom
    exact h
  rw [h'] at hcomp
  apply (cancel_epi
    (Scheme.Modules.pushforwardComp (f R N i j) (U R N j).ι).hom).1
  simpa using hcomp

set_option maxRecDepth 4000 in
lemma conjugateEquiv_pullbackCongr
    {Y Z : Scheme.{0}} {f g : Y ⟶ Z} (h : f = g) :
    conjugateEquiv
        (Scheme.Modules.pullbackPushforwardAdjunction g)
        (Scheme.Modules.pullbackPushforwardAdjunction f)
        (Scheme.Modules.pullbackCongr h).hom =
      (Scheme.Modules.pushforwardCongr h.symm).hom := by
  subst g
  ext M V x
  conv_lhs => simp [Scheme.Modules.pullbackCongr]
  change x =
    (((Scheme.Modules.pushforwardCongr (rfl : f = f)).hom.app M).app V) x
  simp
  rfl

set_option maxRecDepth 4000 in
lemma mate_t3 :
    conjugateEquiv (a3 R N i j) (a2 R N i j) (t3 R N i j) =
      (Scheme.Modules.pushforwardCongr
        (Submission.ProjectiveProjectionFormulaLocal.chartMap_ι R N i j).symm).hom := by
  exact conjugateEquiv_pullbackCongr
    (Submission.ProjectiveProjectionFormulaLocal.chartMap_ι R N i j)

set_option maxRecDepth 4000 in
lemma mate_t4 :
    conjugateEquiv (a4 R N i j) (a3 R N i j) (t4 R N i j) =
      (Scheme.Modules.pushforwardComp (P R N i j).ι i).hom := by
  exact Scheme.Modules.conjugateEquiv_pullbackComp_inv
    (P R N i j).ι i

set_option maxRecDepth 4000 in
lemma mate_t5 :
    conjugateEquiv (a5 R N i j) (a4 R N i j) (t5 R N i j) = 𝟙 _ := by
  change
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.restrictAdjunction (P R N i j).ι))
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (P R N i j).ι))
        (Functor.whiskerLeft (Scheme.Modules.pullback i)
          (Scheme.Modules.restrictFunctorIsoPullback (P R N i j).ι).inv) =
      𝟙 _
  rw [conjugateEquiv_whiskerLeft]
  ext M
  simp [Scheme.Modules.restrictFunctorIsoPullback,
    Adjunction.leftAdjointUniq]

noncomputable def s2 :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ⟶
      Scheme.Modules.pullback ((f R N i j) ≫ (U R N j).ι) :=
  t1 R N i j ≫ t2 R N i j

noncomputable def s3 :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ⟶
      Scheme.Modules.pullback ((P R N i j).ι ≫ i) :=
  s2 R N i j ≫ t3 R N i j

noncomputable def s4 :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ⟶
      Scheme.Modules.pullback i ⋙
        Scheme.Modules.pullback (P R N i j).ι :=
  s3 R N i j ≫ t4 R N i j

noncomputable def s5 :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
        Scheme.Modules.pullback (f R N i j) ⟶
      Scheme.Modules.pullback i ⋙
        Scheme.Modules.restrictFunctor (P R N i j).ι :=
  s4 R N i j ≫ t5 R N i j

lemma mate_s2 :
    conjugateEquiv (a2 R N i j) (a0 R N i j) (s2 R N i j) =
      conjugateEquiv (a2 R N i j) (a1 R N i j) (t2 R N i j) ≫
        conjugateEquiv (a1 R N i j) (a0 R N i j) (t1 R N i j) := by
  symm
  exact conjugateEquiv_comp
    (a2 R N i j) (a1 R N i j) (a0 R N i j)
    (t2 R N i j) (t1 R N i j)

lemma mate_s3 :
    conjugateEquiv (a3 R N i j) (a0 R N i j) (s3 R N i j) =
      conjugateEquiv (a3 R N i j) (a2 R N i j) (t3 R N i j) ≫
        conjugateEquiv (a2 R N i j) (a0 R N i j) (s2 R N i j) := by
  symm
  exact conjugateEquiv_comp
    (a3 R N i j) (a2 R N i j) (a0 R N i j)
    (t3 R N i j) (s2 R N i j)

lemma mate_s4 :
    conjugateEquiv (a4 R N i j) (a0 R N i j) (s4 R N i j) =
      conjugateEquiv (a4 R N i j) (a3 R N i j) (t4 R N i j) ≫
        conjugateEquiv (a3 R N i j) (a0 R N i j) (s3 R N i j) := by
  symm
  exact conjugateEquiv_comp
    (a4 R N i j) (a3 R N i j) (a0 R N i j)
    (t4 R N i j) (s3 R N i j)

lemma mate_s5 :
    conjugateEquiv (a5 R N i j) (a0 R N i j) (s5 R N i j) =
      conjugateEquiv (a5 R N i j) (a4 R N i j) (t5 R N i j) ≫
        conjugateEquiv (a4 R N i j) (a0 R N i j) (s4 R N i j) := by
  symm
  exact conjugateEquiv_comp
    (a5 R N i j) (a4 R N i j) (a0 R N i j)
    (t5 R N i j) (s4 R N i j)

lemma mate_s5_eq :
    conjugateEquiv (a5 R N i j) (a0 R N i j) (s5 R N i j) =
      (Scheme.Modules.pushforwardComp (P R N i j).ι i).hom ≫
        (Scheme.Modules.pushforwardCongr
          (Submission.ProjectiveProjectionFormulaLocal.chartMap_ι
            R N i j).symm).hom ≫
        (Scheme.Modules.pushforwardComp
          (f R N i j) (U R N j).ι).inv := by
  rw [mate_s5, mate_t5, Category.id_comp, mate_s4, mate_t4,
    mate_s3, mate_t3, mate_s2, mate_t2, mate_t1, Category.comp_id]

end

end Submission.MateFactorProbe
