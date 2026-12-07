import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Kernel
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory MonObj TopologicalSpace
open Submission.Lib.PointedAlbanese Submission.Lib.CuspidalTorsion
noncomputable section
private abbrev AV := AbelianScheme (Spec (.of ℚ))
/-- A proper closed subset of an irreducible scheme has strictly smaller
image under a finite morphism. The generic point is isolated in its fiber. -/
theorem range_comp_ssubset {X Y Z : Scheme} [IrreducibleSpace Y]
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsProper f] [LocallyQuasiFinite g]
    (hn : ¬ Surjective f) : Set.range ⇑(f ≫ g) ⊂ Set.range ⇑g := by
  refine (show Set.range ⇑(f ≫ g) ⊆ Set.range g from by rintro _ ⟨x,rfl⟩; exact ⟨f x,rfl⟩).ssubset_of_ne ?_
  intro he
  obtain ⟨x, hx⟩ : g (genericPoint Y) ∈ Set.range ⇑(f ≫ g) := he.symm ▸ Set.mem_range_self _
  let F := g ⁻¹' {g (genericPoint Y)}
  have : DiscreteTopology F := isDiscrete_iff_discreteTopology.mp (g.isDiscrete_preimage_singleton _)
  let a : F := ⟨genericPoint Y, rfl⟩
  let b : F := ⟨f x, hx⟩
  have h : a ⤳ b := Topology.IsInducing.subtypeVal.specializes_iff.mp (genericPoint_specializes (f x))
  have hab : genericPoint Y = f x := congrArg Subtype.val (specializes_iff_eq.mp h)
  apply hn
  constructor
  intro y
  exact (genericPoint_specializes y).mem_closed f.isClosedMap.isClosed_range (hab ▸ Set.mem_range_self x)
private theorem id_ne_of_torsion (A : AV) {ℓ : ℕ} (hp : ℓ.Prime) (h : HasPointOfOrder A ℓ) :
    (𝟙 A.group.X : A.group.X ⟶ A.group.X) ≠ 1 := by
  let : Fact ℓ.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := h
  intro e
  apply (orderOf_eq_prime_iff.mp hP).2
  simpa only [Category.comp_id, comp_one] using congrArg (P ≫ ·) e
/-- A finite homomorphism from a positive-dimensional variety admits a
nonzero homomorphism in the opposite direction. This form of reciprocity
suffices for the torsion argument. -/
def FiniteHomReciprocity : Prop :=
  ∀ (D A : AV) (m : D.group ⟶ A.group), IsFinite m.hom.hom.left →
    (𝟙 D.group.X : D.group.X ⟶ D.group.X) ≠ 1 →
      ∃ r : A.group ⟶ D.group, r.hom.hom ≠ 1
/-- Descent through the Stein quotient or its kernel strictly decreases the
closed image inside the original abelian variety. -/
theorem simple_factor_of_reciprocity (rev : FiniteHomReciprocity) (J : AV) (ℓ : ℕ)
    (hp : ℓ.Prime) (hJ : HasPointOfOrder J ℓ) :
    ∃ (B : AV) (h : J.group ⟶ B.group), h.hom.hom ≠ 1 ∧ IsSimple B ∧ HasPointOfOrder B ℓ := by
  have := J.proper
  have := LocallyOfFiniteType.isLocallyNoetherian J.group.X.hom
  have := QuasiCompact.compactSpace_of_compactSpace J.group.X.hom
  have : AlgebraicGeometry.IsNoetherian J.group.X.left := {}
  let goal :=  ∃ (B : AV) (h : J.group ⟶ B.group), h.hom.hom ≠ 1 ∧ IsSimple B ∧ HasPointOfOrder B ℓ
  have H (Z : Closeds J.group.X.left) (A : AV) (i : A.group ⟶ J.group)
      (hi : IsFinite i.hom.hom.left) (him : Set.range i.hom.hom.left = Z)
      (hP : HasPointOfOrder A ℓ) : goal := by
    induction Z using (wellFounded_lt (α := Closeds J.group.X.left)).induction generalizing A with
    | h Z ih =>
      have hid := id_ne_of_torsion A hp hP
      by_cases hs : IsSimple A
      · obtain ⟨r,hr⟩ := rev A J i hi hid
        exact ⟨A,r,hr,hs,hP⟩
      obtain ⟨D, h, hn, hns⟩ : ∃ (D : AV) (h : D.group ⟶ A.group),
          h.hom.hom ≠ 1 ∧ ¬ Surjective h.hom.hom.left := by
        simpa [IsSimple, hid] using hs
      obtain ⟨C, q₀, m, _, hfac, hc₀, hm, _⟩ := Submission.Mazur.abelian_hom_connected_finite_factor D A h hn
      have hmn : ¬ Surjective m.hom.hom.left := by
        intro hm'
        apply hns
        rw [← hfac]
        exact ⟨hm'.surj.comp q₀.hom.hom.left.surjective⟩
      have hcid : (𝟙 C.group.X : C.group.X ⟶ C.group.X) ≠ 1 := by
        intro e
        apply hn
        rw [← hfac]
        change q₀.hom.hom ≫ m.hom.hom = 1
        calc
          _ = q₀.hom.hom ≫ (𝟙 _ : C.group.X ⟶ C.group.X) ≫ m.hom.hom := by simp
          _ = 1 := by rw [e, one_comp, comp_one]
      obtain ⟨r, hr⟩ := rev C A m hm hcid
      obtain ⟨V,q,n,_,hqr,hc,hnfin,_⟩ := Submission.Mazur.abelian_hom_connected_finite_factor A C r hr
      have hq : q.hom.hom ≠ 1 := by
        intro he
        apply hr
        rw [← hqr]
        change q.hom.hom ≫ n.hom.hom = 1
        rw [he, one_comp]
      have := Submission.Lib.AbelianRigidity.geometricallyIntegral_abelianScheme A
      have := GeometricallyIntegral.isIntegral_of_subsingleton A.group.X.hom
      have smaller (W : AV) (k : W.group ⟶ A.group) (hfin : IsFinite k.hom.hom.left)
          (hnonsurj : ¬ Surjective k.hom.hom.left) (hW : HasPointOfOrder W ℓ) : goal := by
        let z := (k ≫ i).hom.hom.left
        have hz : IsFinite z := inferInstanceAs (IsFinite (k.hom.hom.left ≫ i.hom.hom.left))
        let Y : Closeds J.group.X.left := ⟨Set.range z, z.isClosedMap.isClosed_range⟩
        apply ih Y _ W (k ≫ i) hz rfl hW
        change Set.range z ⊂ (Z : Set J.group.X.left)
        rw [← him]
        exact range_comp_ssubset k.hom.hom.left i.hom.hom.left hnonsurj
      obtain hV | ⟨U, j, hj, hnsj, hU⟩ := torsion_on_quotient_or_kernel q hq hp hP
      · apply smaller V (n ≫ m) (inferInstanceAs (IsFinite (n.hom.hom.left ≫ m.hom.hom.left))) _ hV
        exact fun e ↦ hmn ⟨Function.Surjective.of_comp (g := n.hom.hom.left) e.surj⟩
      · exact smaller U j inferInstance hnsj hU
  exact H ⊤ J (𝟙 _) (inferInstanceAs (IsFinite (𝟙 J.group.X.left))) (by change Set.range id = Set.univ; simp) hJ
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
