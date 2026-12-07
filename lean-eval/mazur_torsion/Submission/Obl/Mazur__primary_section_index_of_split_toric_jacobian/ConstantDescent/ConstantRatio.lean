import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.PadicKummer
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent.FiberDescent
/-! Adapted from the merged o035 branch x0178, ConstantRatio.lean.
 Index comparison on rational and local points of a constant isogeny layer. -/
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Lib.HeckeChartTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme} (s : Spec (.of ℚ) ⟶ S) {A B : Grp (Over S)} (f : A ⟶ B)
variable [IsCommMonObj A.X] [IsCommMonObj B.X]
/-- Extension of the test field as a homomorphism on points. -/
def rationalToField (F : Type) [Field F] [CharZero F] (G : Over S) [MonObj G] :
    (Over.mk s ⟶ G) →* (geometricDomain s F ⟶ G) where
  toFun x := extensionMap s F ≫ x
  map_one' := comp_one _
  map_mul' := comp_mul _
theorem rationalToField_injective (F : Type) [Field F] [CharZero F] (G : Over S) [MonObj G] :
    Function.Injective (rationalToField s F G) := by
  have : Epi (extensionMap s F).left := field_base_epi ℚ F
  have : Epi (extensionMap s F) := Over.epi_of_epi_left _
  exact fun _ _ h => (cancel_epi (extensionMap s F)).mp h
omit [IsCommMonObj A.X] in
/-- A finite kernel with rational geometric points gains no new points
over any characteristic-zero field. -/
theorem constant_kernel_card [IsFinite f.hom.hom.left]
    (hgeo : pointKernel s f (AlgebraicClosure ℚ) ≤ (rationalToField s (AlgebraicClosure ℚ) A.X).range)
    (F : Type) [Field F] [CharZero F] :
    Nat.card (IsMonHom.monoidHom f.hom.hom (Over.mk s)).ker = Nat.card (pointKernel s f F) := by
  let κ := (IsMonHom.monoidHom f.hom.hom (Over.mk s)).ker
  let Ω := AlgebraicClosure ℚ
  let e := rationalToField s F A.X
  let k (x : κ) : pointKernel s f F := ⟨e x.val, by
    change (extensionMap s F ≫ x.val) ≫ f.hom.hom = 1
    rw [Category.assoc, show x.val ≫ f.hom.hom = 1 from x.prop, comp_one]⟩
  have inj : Function.Injective k := fun _ _ he =>
    Subtype.ext (rationalToField_injective s F A.X (congrArg Subtype.val he))
  have surj : Function.Surjective k := by
    intro u
    let b : Over.mk s ⟶ B.X := 1
    have hu : u.val.left ≫ f.hom.hom.left = (extensionMap s F).left ≫ b.left :=
      congrArg Over.Hom.left (show u.val ≫ f.hom.hom = extensionMap s F ≫ b from
        u.prop.trans (comp_one _).symm)
    obtain ⟨v,hv⟩ := descends_of_geometric_fiber f.hom.hom.left b.left (fun z hz => by
      let a : geometricDomain s Ω ⟶ A.X := Over.homMk z (by
        rw [← f.hom.hom.w, ← Category.assoc, hz, Category.assoc, b.w]
        rfl)
      have ha : a ∈ pointKernel s f Ω := by
        change a ≫ f.hom.hom = 1
        rw [← comp_one (extensionMap s Ω)]
        exact Over.OverMorphism.ext hz
      obtain ⟨v,hv⟩ := hgeo ha
      exact ⟨v.left, congrArg Over.Hom.left hv⟩) F u.val.left hu
    change (extensionMap s F).left ≫ v = u.val.left at hv
    have : Epi (extensionMap s F).left := field_base_epi ℚ F
    have hr : v ≫ A.X.hom = s := (cancel_epi (extensionMap s F).left).mp (by
      rw [← Category.assoc, hv, u.val.w]
      rfl)
    let a : Over.mk s ⟶ A.X := Over.homMk v hr
    have ha : e a = u.val := Over.OverMorphism.ext hv
    have hab : a ∈ κ := by
      apply rationalToField_injective s F B.X
      change extensionMap s F ≫ a ≫ f.hom.hom = extensionMap s F ≫ 1
      rw [← Category.assoc, show extensionMap s F ≫ a = u.val from ha, comp_one]
      exact u.prop
    exact ⟨⟨a,hab⟩, Subtype.ext ha⟩
  exact Nat.card_congr (Equiv.ofBijective k ⟨inj,surj⟩)
/-- A finite cyclic constant layer unramified away from p has rational
cokernel-to-kernel ratio at most its ratio on local field points. -/
theorem constant_layer_ratio [IsFinite f.hom.hom.left] (p : ℕ) [Fact p.Prime]
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (F : Type) [Field F] [CharZero F] [Algebra V F] [IsFractionRing V F] (hπ : Irreducible (p : V))
    (hu : ∀ q : ℕ, q.Prime → q ≠ p → HasUnramifiedLiftsAt f.hom.hom.left q)
    (t : Over.mk s ⟶ A.X)
    (hk : pointKernel s f (AlgebraicClosure ℚ) ≤ Subgroup.zpowers (extensionMap s (AlgebraicClosure ℚ) ≫ t))
    [(IsMonHom.monoidHom f.hom.hom (geometricDomain s F)).range.FiniteIndex] :
    let g := IsMonHom.monoidHom f.hom.hom (Over.mk s)
    let l := IsMonHom.monoidHom f.hom.hom (geometricDomain s F)
    g.range.FiniteIndex ∧ (g.range.index : ℚ) / Nat.card g.ker ≤ (l.range.index : ℚ) / Nat.card l.ker := by
  let g := IsMonHom.monoidHom f.hom.hom (Over.mk s)
  let l := IsMonHom.monoidHom f.hom.hom (geometricDomain s F)
  let q := (QuotientGroup.mk' l.range).comp (rationalToField s F B.X)
  have he : q.ker = g.range := by
    ext y
    change QuotientGroup.mk' l.range (extensionMap s F ≫ y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · rintro ⟨u, h⟩
      exact rational_lift_of_unramified_trait_lift p V hπ s f hu
        (kernel_fixed_of_rational_generator s f t hk) y u h
    · rintro ⟨a, rfl⟩
      exact ⟨extensionMap s F ≫ a, Category.assoc (extensionMap s F) a f.hom.hom⟩
  have := Subgroup.finiteIndex_iff_finite_quotient.mp (inferInstance : l.range.FiniteIndex)
  have idx : g.range.index = Nat.card q.range := he ▸ Subgroup.index_ker q
  have leidx : g.range.index ≤ l.range.index :=
    idx ▸ Nat.card_le_card_of_injective Subtype.val (Subtype.val_injective (p := (· ∈ q.range)))
  have hgeom := hk.trans (Subgroup.zpowers_le.mpr (show extensionMap s (AlgebraicClosure ℚ) ≫ t ∈
    (rationalToField s (AlgebraicClosure ℚ) A.X).range from ⟨t,rfl⟩))
  have hcard := constant_kernel_card s f hgeom F
  change Nat.card g.ker = Nat.card l.ker at hcard
  refine ⟨⟨idx.trans_ne Nat.card_pos.ne'⟩, ?_⟩
  change (g.range.index : ℚ) / Nat.card g.ker ≤ (l.range.index : ℚ) / Nat.card l.ker
  rw [hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast leidx) (Nat.cast_nonneg _)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ConstantDescent
