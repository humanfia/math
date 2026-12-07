import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ConjugateCharts
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf
universe u
noncomputable section
variable {S B X Y : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {q : B ⟶ S}
    {G : Type*} [Group G] {A : DeckAction q G}
namespace EquivariantChart
variable (H : EquivariantChart (F := F) A)
theorem hom_base (g : G) : H.action.hom g ≫ H.chart.space.hom = H.chart.space.hom ≫ A.hom g :=
  congrArg Element.base (H.equivariant g)
theorem hom_forget (g : G) :
    restrict F (H.action.hom g) (forgetBase F q H.chart.universal) = forgetBase F q H.chart.universal :=
  (forget_restrict ..).symm.trans ((congrArg (forgetBase F q) (H.equivariant g)).trans (forget_twist ..))
variable (U : H.chart.space.left.Opens) (stable : ∀ g, H.action.hom g ⁻¹ᵁ U = U)
include stable in
theorem restrictHom_exists (g : G) : ∃ f : (U : Scheme) ⟶ U, f ≫ U.ι = U.ι ≫ H.action.hom g := by
  have h : Set.range (U.ι ≫ H.action.hom g) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    change z.val ∈ H.action.hom g ⁻¹ᵁ U
    rw [stable]; exact z.property
  exact ⟨_,IsOpenImmersion.lift_fac U.ι _ h⟩
def restrictChart : EquivariantChart (F := F) A :=
  let P := H.chart.subchart U
  let φ := fun g => (H.restrictHom_exists U stable g).choose
  have he (g : G) : φ g ≫ U.ι = U.ι ≫ H.action.hom g := (H.restrictHom_exists U stable g).choose_spec
  { chart := P
    action := {
      hom := φ
      one := (cancel_mono U.ι).mp <| by change φ 1 ≫ U.ι = 𝟙 (U : Scheme) ≫ U.ι; rw [he, H.action.one]; simp
      mul g k := (cancel_mono U.ι).mp <| by
        change φ (g*k) ≫ U.ι = (φ g ≫ φ k) ≫ U.ι
        rw [he, H.action.mul, Category.assoc, he, ← Category.assoc (φ g), he, Category.assoc]
      over g := by
        change φ g ≫ (U.ι ≫ H.chart.space.hom) ≫ q = _
        simp only [Category.assoc]
        rw [← Category.assoc, he, Category.assoc, H.action.over]
        exact (Category.assoc ..).symm }
    equivariant g := by
      change restrict (overFunctor F q) (φ g) (restrict _ U.ι H.chart.universal) = twist A g (restrict _ U.ι H.chart.universal)
      rw [restrict_comp, he, ← restrict_comp, H.equivariant, twist_restrict] }
end EquivariantChart
namespace OpenChart
variable (A) [Fintype G] (H : OpenChart (overFunctor F q))
    [IsAffine H.space.left] [Smooth H.space.hom]
/-- At any point of the simultaneous factorization locus, choose a smooth
affine equivariant chart containing the given field-valued family. -/
theorem exists_equivariant_affine {K : Type u} [Field K] (a : Element (overFunctor F q) (Spec (.of K)))
    (ha : ∀ g, IsLocalRing.closedPoint K ∈ H.locusOf (twist A g a)) :
    ∃ P : EquivariantChart (F := F) A, IsAffine P.chart.space.left ∧ Smooth P.chart.space.hom ∧
      ∃ f : Spec (.of K) ⟶ P.chart.space.left, restrict (overFunctor F q) f P.chart.universal = a := by
  let E := H.equivariantChart A
  let V := H.conjugateLocus (A := A) H.universal
  have h : Set.range (𝟙 (Spec (.of K))) ⊆ (E.chart.locus a.value).1 := by
    intro x _
    have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim .. 
    exact hx ▸ (H.mem_conjugateLocus a _).mpr ha
  obtain ⟨f,hf⟩ := (E.chart.restrict_factors _ a).mpr h
  rw [restrict_id] at hf
  let x := f (IsLocalRing.closedPoint K)
  let j : E.chart.space.left ⟶ H.space.left := V.ι
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion V.ι)
  obtain ⟨U,hx,hU,hg⟩ := E.action.exists_stable_affine j x
  let P := E.restrictChart U hg
  have : IsAffine (U : Scheme) := hU
  have hs : Smooth P.chart.space.hom := by
    have : Smooth E.chart.space.hom := inferInstanceAs (Smooth (V.ι ≫ H.space.hom))
    change Smooth (U.ι ≫ E.chart.space.hom)
    infer_instance
  have inc : Set.range f ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z,rfl⟩
    exact (Subsingleton.elim z (IsLocalRing.closedPoint K)) ▸ hx
  let k := IsOpenImmersion.lift U.ι f inc
  have hk : k ≫ U.ι = f := IsOpenImmersion.lift_fac ..
  refine ⟨P,hU,hs,k,?_⟩
  change restrict (overFunctor F q) _ (restrict _ U.ι E.chart.universal) = _
  rw [restrict_comp, hk, hf]
end OpenChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
