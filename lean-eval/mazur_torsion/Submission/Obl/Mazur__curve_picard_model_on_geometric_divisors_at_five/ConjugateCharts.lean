import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartBase
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartRestriction
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.AffineOrbits
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory Opposite Limits TotalPresheaf TopologicalSpace
universe u
noncomputable section
variable {S B X Y Z : Scheme.{u}} {F : (Over S)ᵒᵖ ⥤ Type u} {q : B ⟶ S}
    {G : Type*} [Group G] (A : DeckAction q G)
structure EquivariantChart where
  chart : OpenChart (overFunctor F q)
  action : DeckAction (chart.space.hom ≫ q) G
  equivariant (g : G) : restrict (overFunctor F q) (action.hom g) chart.universal = twist A g chart.universal
namespace OpenChart
def locusOf (H : OpenChart F) (a : Element F X) : X.Opens := H.locus a.value
theorem locusOf_restrict (H : OpenChart F) (f : Y ⟶ X) (a : Element F X) :
    H.locusOf (restrict F f a) = f ⁻¹ᵁ H.locusOf a := H.locus_restrict f a
variable {A} (H : OpenChart (overFunctor F q)) [Fintype G]
def conjugateLocus (a : Element (overFunctor F q) X) : X.Opens := ⨅ g : G, H.locusOf (twist A g a)
theorem mem_conjugateLocus (a : Element (overFunctor F q) X) (x : X) :
    x ∈ H.conjugateLocus (A := A) a ↔ ∀ g, x ∈ H.locusOf (twist A g a) := by
  let U : G → X.Opens := fun g => H.locusOf (twist A g a)
  change x ∈ (↑(iInf U) : Set X) ↔ _
  rw [Opens.coe_iInf, Set.mem_iInter]
  rfl
theorem conjugateLocus_restrict (f : Y ⟶ X) (a : Element (overFunctor F q) X) :
    H.conjugateLocus (A := A) (restrict (overFunctor F q) f a) = f ⁻¹ᵁ H.conjugateLocus (A := A) a := by
  ext y
  change y ∈ H.conjugateLocus (A := A) _ ↔ f y ∈ H.conjugateLocus (A := A) _
  simp only [mem_conjugateLocus, twist_restrict, locusOf_restrict]
  rfl
theorem conjugateLocus_twist (g : G) (a : Element (overFunctor F q) X) :
    H.conjugateLocus (A := A) (twist A g a) = H.conjugateLocus (A := A) a := by
  ext x
  change x ∈ H.conjugateLocus (A := A) (twist A g a) ↔ x ∈ H.conjugateLocus (A := A) a
  simp only [mem_conjugateLocus, twist_mul]
  constructor
  · intro h k
    simpa using h (g⁻¹ * k)
  · exact fun h k => h (g * k)
variable (A)
def conjugateChart : OpenChart (overFunctor F q) :=
  let U := H.conjugateLocus (A := A) H.universal
  ofElement (restrict (overFunctor F q) U.ι H.universal)
    (fun Z f h eq => (cancel_mono U.ι).mp <| H.restrict_injective Z <| by
      simpa only [← restrict_comp] using eq)
    (fun a => H.conjugateLocus (A := A) a)
    (fun {Y Z} f a => by
      have mem (k : Z ⟶ H.space.left) (hk : restrict (overFunctor F q) k H.universal = restrict (overFunctor F q) f a) :
          k ⁻¹ᵁ U = f ⁻¹ᵁ H.conjugateLocus (A := A) a := by
        rw [← conjugateLocus_restrict, hk, conjugateLocus_restrict]
      constructor
      · rintro ⟨k,hk⟩ _ ⟨z,rfl⟩
        rw [restrict_comp] at hk
        change z ∈ f ⁻¹ᵁ H.conjugateLocus (A := A) a
        rw [← mem _ hk]
        exact (k z).property
      · intro inc
        have i : Set.range f ⊆ (H.locus a.value).1 := fun x hx => by
          have h := (H.mem_conjugateLocus (A := A) a x).mp (inc hx) 1
          rwa [twist_one] at h
        obtain ⟨k,hk⟩ := (H.restrict_factors f a).mpr i
        have ki : Set.range k ⊆ Set.range U.ι := by
          rw [Scheme.Opens.range_ι]
          rintro _ ⟨z,rfl⟩
          exact (show z ∈ k ⁻¹ᵁ U from (mem k hk) ▸ inc ⟨z,rfl⟩)
        refine ⟨IsOpenImmersion.lift U.ι k ki,?_⟩
        rw [restrict_comp, IsOpenImmersion.lift_fac, hk])
variable {A}
theorem conjugateChart_hom_exists (g : G) :
    ∃ f : (H.conjugateChart A).space.left ⟶ (H.conjugateChart A).space.left,
      restrict (overFunctor F q) f (H.conjugateChart A).universal = twist A g (H.conjugateChart A).universal := by
  let P := H.conjugateChart A
  have full : Set.range (𝟙 P.space.left) ⊆ (P.locus P.value).1 :=
    (P.restrict_factors (𝟙 _) P.universal).mp ⟨_,rfl⟩
  have incl : Set.range (𝟙 P.space.left) ⊆ (P.locus (twist A g P.universal).value).1 := by
    change _ ⊆ (H.conjugateLocus (A := A) (twist A g P.universal)).1
    rw [conjugateLocus_twist]; exact full
  simpa only [restrict_id] using (P.restrict_factors (𝟙 _) (twist A g P.universal)).mpr incl
variable (A)
def equivariantChart : EquivariantChart (F := F) A :=
  let P := H.conjugateChart A
  let φ := fun g => (H.conjugateChart_hom_exists (A := A) g).choose
  have he (g : G) : restrict (overFunctor F q) (φ g) P.universal = twist A g P.universal :=
    (H.conjugateChart_hom_exists g).choose_spec
  { chart := P
    action := {
      hom := φ
      one := P.restrict_injective _ <| (he 1).trans ((twist_one ..).trans (restrict_id ..).symm)
      mul g k := P.restrict_injective _ <| by
        change restrict (overFunctor F q) (φ (g*k)) _ = restrict (overFunctor F q) (φ g ≫ φ k) _
        rw [← restrict_comp, he k, ← twist_restrict, he g, twist_mul, he]
      over g := by
        have w : φ g ≫ P.space.hom = P.space.hom ≫ A.hom g := congrArg Element.base (he g)
        rw [← Category.assoc, w, Category.assoc, A.over] }
    equivariant := he }
end OpenChart
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
