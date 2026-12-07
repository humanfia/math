import Submission.Lib.KanPostnikovSection
import Submission.Lib.AnodynePointedClasses

/-! Lifting homotopies with prescribed sides and endpoints. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
open HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen
open Submission.Lib.KanPostnikovSection
open Submission.Lib.AnodynePointedClasses (ends)

namespace Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven

universe u
noncomputable section

theorem liftProduct {A X D T E B : SSet.{u}} (i : A ⟶ X) (j : D ⟶ T) (p : E ⟶ B)
    (s : (curriedTensor SSet).PushoutObjObj i j) [HasLiftingProperty s.ι p]
    (g : X ⊗ D ⟶ E) (h : A ⊗ T ⟶ E) (b : X ⊗ T ⟶ B)
    (w : i ▷ D ≫ g = A ◁ j ≫ h)
    (wg : g ≫ p = X ◁ j ≫ b) (wh : h ≫ p = i ▷ T ≫ b) :
    ∃ H : X ⊗ T ⟶ E, X ◁ j ≫ H = g ∧ i ▷ T ≫ H = h ∧ H ≫ p = b := by
  let t := s.isPushout.desc g h w
  have ht₁ : s.inl ≫ t = g := s.isPushout.inl_desc _ _ _
  have ht₂ : s.inr ≫ t = h := s.isPushout.inr_desc _ _ _
  have sq : CommSq t s.ι p b := ⟨s.hom_ext
    (by rw [← Category.assoc, ht₁, ← Category.assoc, s.inl_ι]; exact wg)
    (by rw [← Category.assoc, ht₂, ← Category.assoc, s.inr_ι]; exact wh)⟩
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · exact (s.inl_ι =≫ sq.lift).symm.trans (by rw [Category.assoc, sq.fac_left, ht₁])
  · exact (s.inr_ι =≫ sq.lift).symm.trans (by rw [Category.assoc, sq.fac_left, ht₂])

private theorem hornOne_whisker (X : SSet.{u}) (e : Fin 2) :
    X ◁ (horn 1 e).ι = fst _ _ ≫ cylinderEnd X e := by
  apply NatTrans.ext
  funext ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨a,t⟩
  change (a,t.val) = (a,_)
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.ext
  intro l
  obtain ⟨v, hv, h⟩ := (mem_horn_iff_notMem_range t.val e).mp t.property
  have : t.val l ≠ v := fun eq ↦ h ⟨l, eq⟩
  change t.val l = e
  omega

theorem extendHomotopy {A X E B : SSet.{u}} (i : A ⟶ X) [Mono i] (p : E ⟶ B)
    [Fibration p] (e : Fin 2) (g : X ⟶ E) (h : A ⊗ Δ[1] ⟶ E) (b : X ⊗ Δ[1] ⟶ B)
    (w : i ≫ g = cylinderEnd A e ≫ h)
    (wg : g ≫ p = cylinderEnd X e ≫ b) (wh : h ≫ p = i ▷ _ ≫ b) :
    ∃ H : X ⊗ Δ[1] ⟶ E, cylinderEnd X e ≫ H = g ∧ i ▷ _ ≫ H = h ∧ H ≫ p = b := by
  let j := (horn.{u} 1 e).ι
  let s := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i j
  have : HasLiftingProperty s.ι p := (anodyneExtensions_pushoutObjObjι s
    (anodyneExtensions.horn_ι e)) p ((HomotopicalAlgebra.fibration_iff p).mp inferInstance)
  obtain ⟨H, hg, hh, hp⟩ := liftProduct i j p s (fst _ _ ≫ g) h b (by
    rw [whiskerRight_fst_assoc, w, hornOne_whisker, Category.assoc])
    (by rw [Category.assoc, wg, hornOne_whisker, Category.assoc]) wh
  rw [hornOne_whisker, Category.assoc] at hg
  let sec : X ⟶ X ⊗ (horn 1 e).toSSet := lift (𝟙 _) (SSet.const (hornApex e))
  exact ⟨H, by simpa [sec] using sec ≫= hg, hh, hp⟩

def boundaryEnd (X : SSet.{u}) (e : Fin 2) : X ⟶ X ⊗ (boundary 1).toSSet :=
  lift (𝟙 _) (SSet.const ⟨stdSimplex.obj₀Equiv.symm e, by
    rw [mem_boundary_iff_notMem_range]
    obtain ⟨j, hj⟩ := exists_ne e
    exact ⟨j, fun ⟨_, h⟩ ↦ hj h.symm⟩⟩)

@[simp] theorem cylinderEnd_zero (X : SSet.{u}) : cylinderEnd X 0 = ι₀ := rfl
@[simp] theorem cylinderEnd_one (X : SSet.{u}) : cylinderEnd X 1 = ι₁ := rfl

@[reassoc] theorem boundaryEnd_comp (X : SSet.{u}) (e : Fin 2) :
    boundaryEnd X e ≫ X ◁ (boundary 1).ι = cylinderEnd X e := rfl

theorem ends_ext {X E : SSet.{u}} {f g : X ⊗ (boundary 1).toSSet ⟶ E}
    (h₀ : boundaryEnd X 0 ≫ f = boundaryEnd X 0 ≫ g)
    (h₁ : boundaryEnd X 1 ≫ f = boundaryEnd X 1 ≫ g) : f = g := by
  ext ⟨⟨m⟩⟩ : 3
  funext ⟨x,t⟩
  have he : (boundaryEnd X (t.val 0)).app _ x = (x,t) :=
    Prod.ext rfl (Subtype.ext (SSet.stdSimplex.ext _ _ fun j ↦ Submission.Lib.AnodynePointedClasses.intervalBoundary_eq t 0 j))
  rw [← he]
  have ht : t.val 0 = 0 ∨ t.val 0 = 1 := by generalize t.val 0 = v; fin_cases v <;> decide
  rcases ht with h|h <;> rw [h]
  · exact congr($(h₀).app _ x)
  · exact congr($(h₁).app _ x)

@[simp] theorem boundaryEnd_zero_pair {X E : SSet.{u}} (f g : X ⟶ E) :
    boundaryEnd X 0 ≫ ends f g = f := by
  ext ⟨⟨m⟩⟩ : 3
  rfl

@[simp] theorem boundaryEnd_one_pair {X E : SSet.{u}} (f g : X ⟶ E) :
    boundaryEnd X 1 ≫ ends f g = g := by
  ext ⟨⟨m⟩⟩ : 3
  rfl

@[reassoc] theorem boundaryEnd_natural {A X : SSet.{u}} (i : A ⟶ X) (e : Fin 2) :
    boundaryEnd A e ≫ i ▷ _ = i ≫ boundaryEnd X e := rfl

/-- Extend a homotopy of the restrictions of two maps, with both endpoints fixed. -/
theorem extendWithEnds {A X E : SSet.{u}} (i : A ⟶ X) (f g : X ⟶ E)
    (h : A ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = i ≫ f) (h₁ : ι₁ ≫ h = i ≫ g)
    (s : (curriedTensor SSet).PushoutObjObj i (boundary 1).ι)
    (hl : HasLiftingProperty s.ι (terminal.from E)) :
    ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ i ▷ _ ≫ H = h := by
  obtain ⟨H, he, hi, _⟩ := liftProduct i (boundary 1).ι (terminal.from E) s (ends f g)
    h (terminal.from _) (by
      apply ends_ext <;> rw [boundaryEnd_natural_assoc, boundaryEnd_comp_assoc]
      · simpa only [boundaryEnd_zero_pair, cylinderEnd_zero] using h₀.symm
      · simpa only [boundaryEnd_one_pair, cylinderEnd_one] using h₁.symm) (Subsingleton.elim ..) (Subsingleton.elim ..)
  refine ⟨H, ?_, ?_, hi⟩
  · change cylinderEnd X 0 ≫ H = f
    simpa only [boundaryEnd_comp_assoc, boundaryEnd_zero_pair] using boundaryEnd X 0 ≫= he
  · change cylinderEnd X 1 ≫ H = g
    simpa only [boundaryEnd_comp_assoc, boundaryEnd_one_pair] using boundaryEnd X 1 ≫= he

end
end Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven
