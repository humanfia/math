import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ToricPower
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.PicardDescent
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite IsLocalRing
open scoped CategoryTheory.Obj
open MonObj
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
/-- Every field-valued point of a discrete valuation trait factors over its
fraction field or its residue field. -/
theorem trait_field_factor (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {k : Type u} [Field k] (t : Spec (.of k) ⟶ Spec (.of R)) :
    Nonempty (Over.mk t ⟶ Over.mk (genericPointMap R K)) ∨
    Nonempty (Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (residue R)))) := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective t
  by_cases h : Function.Injective f.hom
  · left
    refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom (IsFractionRing.lift (K := K) h))) ?_⟩
    change Spec.map _ ≫ Spec.map _ = Spec.map f
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (IsFractionRing.lift_algebraMap h)))
  · right
    have eq : RingHom.ker f.hom = maximalIdeal R :=
      ((IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime R).mp inferInstance).2.unique
        ⟨fun e ↦ h ((RingHom.injective_iff_ker_eq_bot _).mpr e), RingHom.ker_isPrime _⟩
        ⟨IsDiscreteValuationRing.not_a_field R, (maximalIdeal.isMaximal R).isPrime⟩
    let g : ResidueField R →+* k := Ideal.Quotient.lift (maximalIdeal R) f.hom
      (fun a ha ↦ show a ∈ RingHom.ker f.hom from eq.ge ha)
    refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom g)) ?_⟩
    change Spec.map _ ≫ Spec.map _ = Spec.map f
    rw [← Spec.map_comp]
    rfl
/-- Bounded restriction of a represented group functor is equivalent to
bounded restriction of the points of the representing group scheme. -/
theorem section_bound_of_represented {S : Scheme.{u}} {G : Grp (Over S)}
    {F : (Over S)ᵒᵖ ⥤ GrpCat.{u}} (e : yonedaGrp.obj G ≅ F) {T U : Over S}
    (i : T ⟶ U) (n : ℕ) (h : ∀ a : F.obj (op T),
      ∃ b : F.obj (op U), F.map i.op b = a ^ n) :
    ∀ x : T ⟶ G.X, ∃ b : U ⟶ G.X, i ≫ b = x ^ n := by
  intro x
  let et := (e.app (op T)).groupIsoToMulEquiv
  let eu := (e.app (op U)).groupIsoToMulEquiv
  obtain ⟨b,hb⟩ := h (et x)
  refine ⟨eu.symm b, et.injective ?_⟩
  change e.hom.app (op T) (((yonedaGrp.obj G).map i.op) (eu.symm b)) = et (x ^ n)
  have he := GrpCat.ext_iff.mp (e.hom.naturality i.op) (eu.symm b)
  change _ = F.map i.op (eu (eu.symm b)) at he
  rw [eu.apply_symm_apply, hb, ← map_pow] at he
  exact he
private theorem fiber_pull {S : Scheme.{u}} (C : Over S) {T U : Over S} (g : T ⟶ U)
    (L : Picard.Group C.left) :
    Picard.pull (C ◁ g).left (Picard.pull (fst C U).left L) = Picard.pull (fst C T).left L := by
  rw [← Picard.pull_comp_apply, ← Over.comp_left, whiskerLeft_fst]
section
variable {C : Over (Spec (.of R))} (c : Over.mk (𝟙 _) ⟶ C)
variable (D : ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ Spec (.of R)),
  Subgroup (Picard.Group (C ⊗ Over.mk t).left))
/-- An ordinary extension of a generic Picard class with torsion specialization
provides a normalized integral lift satisfying all geometric fiber conditions,
provided the generic class satisfies them and the closed conditions contain
torsion. The torsion exponent of the specialization can depend on the class. -/
theorem rigidified_lift_of_torsion_specialization
    (L : Picard.Group C.left) (a : Picard.Group (C ⊗ Over.mk (genericPointMap R K)).left)
    (hg : Picard.pull (pullback.fst C.hom (genericPointMap R K)) L = a)
    (hgen : ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ Spec (.of R))
      (x : Over.mk t ⟶ Over.mk (genericPointMap R K)), Picard.pull (C ◁ x).left a ∈ D k t)
    (hs : IsOfFinOrder (Picard.pull (pullback.fst C.hom (Spec.map (CommRingCat.ofHom (residue R)))) L))
    (hcl : ∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ Spec (.of R))
      (_ : Over.mk t ⟶ Over.mk (Spec.map (CommRingCat.ofHom (residue R))))
      (b : Picard.Group (C ⊗ Over.mk t).left), IsOfFinOrder b → b ∈ D k t) :
    ∃ E : Picard.Group (C ⊗ 𝟙_ (Over (Spec (.of R)))).left,
      Picard.pull (RelativePicard.mark c _).left E = 1 ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (t : Spec (.of k) ⟶ Spec (.of R))
        (x : Over.mk t ⟶ 𝟙_ _), Picard.pull (C ◁ x).left E ∈ D k t) ∧
      Picard.pull (C ◁ toUnit (Over.mk (genericPointMap R K))).left E = a := by
  let U := 𝟙_ (Over (Spec (.of R)))
  let B := Picard.pull (fst C U).left L
  have rest {k : Type u} [Field k] {t : Spec (.of k) ⟶ Spec (.of R)} (x : Over.mk t ⟶ U) :
      Picard.pull (C ◁ x).left (PicardDescent.rigidify c B) = Picard.pull (pullback.fst C.hom t) L := by
    have : Subsingleton (Over.mk t).left := inferInstanceAs (Subsingleton (Spec (.of k)))
    rw [PicardDescent.rigidify_pull, PicardDescent.rigidify_eq c (Picard.eq_one_of_subsingleton _)]
    exact fiber_pull C x L
  refine ⟨PicardDescent.rigidify c B, PicardDescent.rigidify_mark c _, ?_, (rest _).trans hg⟩
  intro k _ _ t x
  rw [rest]
  rcases trait_field_factor K t with h | h
  · obtain ⟨v⟩ := h
    have hv := hgen k t v
    rw [← hg] at hv
    exact fiber_pull C v L ▸ hv
  · obtain ⟨v⟩ := h
    apply hcl k t v
    obtain ⟨m,hm,hpow⟩ := hs.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,?_⟩
    have eq := congrArg (fun z ↦ Picard.pull (C ◁ v).left z) hpow
    simp only [map_pow, map_one] at eq
    exact fiber_pull C v L ▸ eq
end
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model
