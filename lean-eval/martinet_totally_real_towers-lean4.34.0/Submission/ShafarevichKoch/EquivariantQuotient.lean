import Mathlib

/-!
# Equivariant quotient sequences

For a Galois-stable subgroup of a commutative group, this file constructs the
induced actions on the subgroup and quotient, packages inclusion and quotient
as morphisms of integral representations, and proves the resulting sequence
short exact. The construction is used for the ideal-class quotient and for
the arithmetic quotient sequences in the idèle descent.
-/

namespace Submission.ShafarevichKoch.EquivariantQuotient

open CategoryTheory

noncomputable section

attribute [local instance 10000] Rep.hV1 Rep.hV2

variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]

/-- The action induced on a stable subgroup. -/
@[reducible]
def subgroupAction (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    MulDistribMulAction G B where
  smul g x := ⟨g • (x : A), hstable g x x.2⟩
  one_smul x := by
    apply Subtype.ext
    exact one_smul G (x : A)
  mul_smul g h x := by
    apply Subtype.ext
    exact mul_smul g h (x : A)
  smul_one g := by
    apply Subtype.ext
    exact smul_one g
  smul_mul g x y := by
    apply Subtype.ext
    exact (MulDistribMulAction.toMonoidHom A g).map_mul (x : A) (y : A)

/-- The action induced on the quotient by a stable subgroup. -/
@[reducible]
def quotientAction (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    MulDistribMulAction G (A ⧸ B) where
  smul g q := QuotientGroup.map B B
    (MulDistribMulAction.toMonoidHom A g)
    (fun _ hx => hstable g _ hx) q
  one_smul q := by
    refine QuotientGroup.induction_on q ?_
    intro x
    change QuotientGroup.mk' B ((1 : G) • x) = QuotientGroup.mk' B x
    rw [one_smul]
  mul_smul g h q := by
    refine QuotientGroup.induction_on q ?_
    intro x
    change QuotientGroup.mk' B ((g * h) • x) =
      QuotientGroup.mk' B (g • h • x)
    rw [mul_smul]
  smul_one g := map_one (QuotientGroup.map B B
    (MulDistribMulAction.toMonoidHom A g)
    (fun _ hx => hstable g _ hx))
  smul_mul g q r := map_mul (QuotientGroup.map B B
    (MulDistribMulAction.toMonoidHom A g)
    (fun _ hx => hstable g _ hx)) q r

/-- The integral representation on the stable subgroup. -/
def subgroupRep (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    Rep ℤ G := by
  letI : MulDistribMulAction G B := subgroupAction B hstable
  exact Rep.ofMulDistribMulAction G B

/-- The integral representation on the ambient commutative group. -/
def ambientRep : Rep ℤ G :=
  Rep.ofMulDistribMulAction G A

/-- The integral representation on the stable quotient. -/
def quotientRep (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    Rep ℤ G := by
  letI : MulDistribMulAction G (A ⧸ B) := quotientAction B hstable
  exact Rep.ofMulDistribMulAction G (A ⧸ B)

/-- Inclusion of a stable subgroup, as a morphism of integral
representations. -/
def inclusion (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    subgroupRep B hstable ⟶ ambientRep (G := G) (A := A) := by
  letI : MulDistribMulAction G B := subgroupAction B hstable
  let f : Additive B →ₗ[ℤ] Additive A :=
    (MonoidHom.toAdditive B.subtype).toIntLinearMap
  exact Rep.ofHom
    (f.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl)

/-- Projection to a stable quotient, as a morphism of integral
representations. -/
def projection (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    ambientRep (G := G) (A := A) ⟶ quotientRep B hstable := by
  letI : MulDistribMulAction G (A ⧸ B) := quotientAction B hstable
  let f : Additive A →ₗ[ℤ] Additive (A ⧸ B) :=
    (MonoidHom.toAdditive (QuotientGroup.mk' B)).toIntLinearMap
  exact Rep.ofHom
    (f.intertwiningMap_of_isIntertwiningMap _ _ fun _ _ => rfl)

@[simp]
theorem inclusion_apply (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B)
    (x : Additive B) :
    inclusion B hstable x = Additive.ofMul ((x.toMul : B) : A) :=
  rfl

@[simp]
theorem projection_apply (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B)
    (x : ambientRep (G := G) (A := A)) :
    projection B hstable x =
      Additive.ofMul (QuotientGroup.mk' B x.toMul) :=
  rfl

/-- The canonical subgroup-to-group-to-quotient complex. -/
def shortComplex (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    ShortComplex (Rep ℤ G) :=
  ShortComplex.mk (inclusion B hstable) (projection B hstable) (by
    ext x
    change Additive B at x
    apply Additive.ext
    exact (QuotientGroup.eq_one_iff ((x.toMul : B) : A)).mpr x.toMul.2)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical equivariant quotient complex is short exact. -/
theorem shortExact (B : Subgroup A)
    (hstable : ∀ (g : G) (x : A), x ∈ B → g • x ∈ B) :
    (shortComplex B hstable).ShortExact := by
  refine
    { exact := ?_
      mono_f := (Rep.mono_iff_injective _).2 ?_
      epi_g := (Rep.epi_iff_surjective _).2 ?_ }
  · exact (forget₂ (Rep.{0} ℤ G) (ModuleCat.{0} ℤ)).reflects_exact_of_faithful _ <|
      (ShortComplex.moduleCat_exact_iff _).2 (by
        intro x hx
        change Additive A at x
        change QuotientGroup.mk' B x.toMul = 1 at hx
        exact ⟨Additive.ofMul
          ⟨x.toMul, (QuotientGroup.eq_one_iff x.toMul).mp hx⟩, rfl⟩)
  · change Function.Injective
      (MonoidHom.toAdditive B.subtype).toIntLinearMap
    intro x y hxy
    apply Additive.ext
    apply Subtype.ext
    exact congrArg Additive.toMul hxy
  · change Function.Surjective
      (MonoidHom.toAdditive (QuotientGroup.mk' B)).toIntLinearMap
    intro q
    refine QuotientGroup.induction_on q ?_
    intro x
    exact ⟨Additive.ofMul x, rfl⟩

end

end Submission.ShafarevichKoch.EquivariantQuotient
