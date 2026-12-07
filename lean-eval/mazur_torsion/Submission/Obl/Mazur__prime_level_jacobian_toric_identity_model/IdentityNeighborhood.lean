import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.DivisorNeighborhood.WittChart
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.BalancedChart
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits Opposite MonoidalCategory IsLocalRing
open Submission.Lib.CurvePicard Submission.Lib.SplitToricReduction
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open NodalPicardFunctor IntegralTranslations DivisorNeighborhood
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
private def chartOfSubfunctor {S : Scheme.{u}} {F A : (Over S)ᵒᵖ ⥤ Type u} (j : F ⟶ A)
    (hj : ∀ T, Function.Injective (j.app T)) (H : OpenChart A) (v : F.obj (op H.space))
    (hv : j.app _ v = H.value) : OpenChart F where
  space := H.space
  value := v
  injective T x y h := H.injective T (by
    dsimp only at h ⊢
    rw [← hv,← j.naturality_apply,← j.naturality_apply,h])
  locus {T} a := H.locus (T := T) (j.app _ a)
  factors {T V} g a := by
    rw [← H.factors g (j.app _ a),← hv]
    apply exists_congr
    intro f
    rw [← j.naturality_apply,← j.naturality_apply,(hj _).eq_iff]
variable {S : Scheme.{u}} {C : Over S} (c : Over.mk (𝟙 S) ⟶ C) (D : FiberCondition C)
private theorem full_le (T : Over S) : classes c D T ≤ classes c (NodalDivisorChart.full C) T :=
  fun a ha ↦ (mem_classes c _ a).mpr ⟨((mem_classes c D a).mp ha).1,fun _ _ _ _ _ ↦ trivial⟩
private def inclusionValue (E : FiberCondition C) (h : ∀ T, classes c D T ≤ classes c E T) (T : Over S) :
    classes c D T → classes c E T :=
  fun x ↦ ⟨x.val,h T x.prop⟩
private theorem inclusion_val (E : FiberCondition C) (h : ∀ T, classes c D T ≤ classes c E T)
    (T : Over S) (x : classes c D T) : (inclusionValue c D E h T x).val = x.val := by
  unfold inclusionValue
  rfl
private theorem pulled_val {T V : Over S} (f : T ⟶ V) (x : classes c D V) :
    (pull c D f x).val = Picard.pull (C ◁ f).left x.val := rfl
private theorem inclusion_natural (E : FiberCondition C) (h : ∀ T, classes c D T ≤ classes c E T)
    {T V : Over S} (f : T ⟶ V) (a : classes c D V) :
    inclusionValue c D E h T (pull c D f a) = pull c E f (inclusionValue c D E h V a) := by
  apply Subtype.ext
  rw [inclusion_val,pulled_val,pulled_val,inclusion_val]
private def inclusionNat (E : FiberCondition C) (h : ∀ T, classes c D T ≤ classes c E T) :
    relFunctor c D ⟶ relFunctor c E where
  app T := TypeCat.ofHom (inclusionValue c D E h T.unop)
  naturality {_ _} f := ConcreteCategory.hom_ext _ _ (inclusion_natural c D E h f.unop)
private theorem inclusion_injective (E : FiberCondition C) (h : ∀ T, classes c D T ≤ classes c E T) (T : (Over S)ᵒᵖ) :
    Function.Injective ((inclusionNat c D E h).app T) := by
  change Function.Injective (inclusionValue c D E h T.unop)
  intro x y e
  exact Subtype.ext ((inclusion_val c D E h T.unop x).symm.trans
    ((congrArg (fun a : classes c E T.unop ↦ a.val) e).trans (inclusion_val c D E h T.unop y)))
/-- A chart of the full functor factors as an open chart of the prescribed
subfunctor whenever its universal line satisfies the fiber condition. -/
def chartOfCondition (H : OpenChart (relFunctor c (NodalDivisorChart.full C)))
    (h : H.value.val ∈ classes c D H.space) : OpenChart (relFunctor c D) :=
  chartOfSubfunctor (inclusionNat c D _ (full_le c D))
    (inclusion_injective c D _ (full_le c D)) H (⟨H.value.val,h⟩ : classes c D H.space)
    (Subtype.ext (inclusion_val c D _ (full_le c D) H.space ⟨H.value.val,h⟩))
variable (p : ℕ) [Fact p.Prime]
open Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticCurve
theorem balanced_chart_of_neighborhood (H : OpenChart (fullWittPicard p ⋙ forget _)) (sm : Smooth H.space.hom)
    (σ : base (Spec (.of (wittRing p))) ⟶ H.space) (hσ : (fullWittPicard p).map σ.op H.value = 1)
    (U : H.space.left.Opens) (hU : σ.left (closedPoint (wittRing p)) ∈ U)
    (hc : ∀ (E : Type) [Field E] [IsAlgClosed E] (t : Spec (.of E) ⟶ Spec (.of (wittRing p)))
      (x : Over.mk t ⟶ H.space), x.left (closedPoint E) ∈ U →
        Picard.pull (wittCurve p ◁ x).left H.value.val ∈ wittCondition p E t) :
    ∃ P : OpenChart (wittPicard p ⋙ forget _), Smooth P.space.hom ∧
      ∃ s : base (Spec (.of (wittRing p))) ⟶ P.space, (wittPicard p).map s.op P.value = 1 := by
  let R := wittRing p
  let T := H.space
  let J := H.subchart U
  let j : J.space ⟶ H.space := Over.homMk U.ι
  have he : J.value = (fullWittPicard p).map j.op H.value := rfl
  let c := sectionOver p R
  have hJ : J.value.val ∈ classes c (wittCondition p) J.space := by
    apply (mem_classes ..).mpr
    refine ⟨((mem_classes ..).mp J.value.prop).1,?_⟩
    intro E _ _ t x
    rw [he]
    change Picard.pull (wittCurve p ◁ x).left (Picard.pull (wittCurve p ◁ j).left H.value.val) ∈ _
    rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp]
    exact hc E t (x ≫ j) (show U.ι (x.left (closedPoint E)) ∈ U from (x.left (closedPoint E)).prop)
  let P := chartOfCondition c (wittCondition p) J hJ
  have hi : Set.range σ.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact (show z ∈ σ.left ⁻¹ᵁ U from (Scheme.preimage_eq_top_of_closedPoint_mem σ.left hU).symm ▸ trivial)
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  let s : base (Spec (.of R)) ⟶ J.space := PicardDescent.lift j σ hi
  refine ⟨P,inferInstanceAs (Smooth (U.ι ≫ T.hom)),s,?_⟩
  apply Subtype.ext
  change Picard.pull (wittCurve p ◁ s).left J.value.val = 1
  rw [he]
  change Picard.pull (wittCurve p ◁ s).left (Picard.pull (wittCurve p ◁ j).left H.value.val) = 1
  rw [← Picard.pull_comp_apply,← Over.comp_left,← whiskerLeft_comp,show s ≫ j = σ from PicardDescent.lift_fac ..]
  exact congrArg Subtype.val hσ
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
