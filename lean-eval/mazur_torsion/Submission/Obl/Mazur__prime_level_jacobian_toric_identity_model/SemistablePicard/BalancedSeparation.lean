import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.PrimitiveSections
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.FrameGluing
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardFunctor
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.TraitSection
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedSeparation
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections
noncomputable section
universe u
/-- A torsion line bundle on a reduced scheme with scalar functions has either
no nonzero global section or a global section generating in every stalk. -/
theorem generates_of_torsion {k : Type u} [Field k] {Z : Scheme.{u}} [IsReduced Z]
    (r : Z ⟶ Spec (.of k)) [IsIso r.appTop] {e : Frames Z} {n : ℕ} (hn : 0 < n)
    (h : (QuotientGroup.mk e : Picard.Group Z)^n = 1) (s : sections e ⊤) (hs : s ≠ 0) :
    ∀ x : (⊤ : Z.Opens), IsUnit (s.val x) := by
  obtain ⟨b⟩ := FramePowers.exists_trivialization h
  have hp : s.val^n ∈ sections (e^n) ⊤ := by
    intro x
    have he : unitValues ⊤ ((e^n).val x.val)⁻¹ = (unitValues ⊤ (e.val x.val)⁻¹)^n := by
      funext y
      change (↑(((e.val x.val y.val)^n)⁻¹) : Z.presheaf.stalk y.val) = (↑((e.val x.val y.val)⁻¹) : Z.presheaf.stalk y.val)^n
      rw [← inv_pow, Units.val_pow_eq_pow_val]
    rw [he, ← mul_pow]
    exact (regularRing x).pow_mem (s.prop x) _
  obtain ⟨t, ht⟩ := (mem_sections_in_frame (e := e^n) (U := ⊤) (fun x ↦ b.regular x.val) _).mp hp
  have hnz : t ≠ 0 := by
    intro hz
    have hnil : IsNilpotent s.val := ⟨n,by simpa [hz] using ht⟩
    exact hs (Subtype.ext hnil.eq_zero)
  let φ := (Scheme.ΓSpecIso (.of k)).inv ≫ r.appTop
  obtain ⟨a,ha⟩ := (ConcreteCategory.bijective_of_isIso φ).surjective t
  have ha₀ : a ≠ 0 := fun h ↦ hnz (ha.symm.trans (h ▸ map_zero φ.hom))
  have hu : IsUnit t := ha ▸ (isUnit_iff_ne_zero.mpr ha₀).map φ.hom
  intro x
  have ht' : s.val x ^ n = (Z.presheaf.germ ⊤ x.val x.prop) t * (b.frame x.val).val := congrFun ht x
  exact (isUnit_pow_iff hn.ne').mp (ht'.symm ▸ (hu.map (Z.presheaf.germ ⊤ x.val x.prop).hom).mul (b.frame x.val).isUnit)
/-- Nonzero sections of a class generate everywhere, for every choice of frames. -/
def NonzeroGenerates {Z : Scheme.{u}} (L : Picard.Group Z) : Prop :=
  ∀ (e : Frames Z), (QuotientGroup.mk e : Picard.Group Z) = L → ∀ s : sections e ⊤,
    s ≠ 0 → ∀ x : (⊤ : Z.Opens), IsUnit (s.val x)
theorem NonzeroGenerates.of_torsion {k : Type u} [Field k] {Z : Scheme.{u}} [IsReduced Z]
    (r : Z ⟶ Spec (.of k)) [IsIso r.appTop] {L : Picard.Group Z} (hL : IsOfFinOrder L) :
    NonzeroGenerates L := by
  intro e he s hs
  obtain ⟨n,hn,hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hL
  exact generates_of_torsion r hn (he.symm ▸ hpow) s hs
private theorem nonzero_of_trivial {Y : Scheme.{u}} [Nonempty Y] {e : Frames Y}
    (he : (QuotientGroup.mk e : Picard.Group Y) = 1) : Nontrivial (sections e ⊤) := by
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff _).mp he
  exact (frameEquiv e ⊤ b (fun x ↦ hb x.val)).injective.nontrivial
private theorem unit_pull {S : Scheme.{u}} {C : Over S} (c : Over.mk (𝟙 _) ⟶ C)
    (D : NodalPicardFunctor.FiberCondition C) {T : Over S}
    (a : NodalPicardFunctor.classes c D (𝟙_ _)) :
    Picard.pull (pullback.fst C.hom T.hom) (Picard.pull (ρ_ C).inv.left a.val) =
      (NodalPicardFunctor.pull c D (toUnit T) a).val := by
  have e : fst C T ≫ (ρ_ C).inv = C ◁ toUnit T := by
    ext1
    · simp
    · exact Subsingleton.elim _ _
  change Picard.pull (fst C T).left (Picard.pull (ρ_ C).inv.left a.val) = Picard.pull (C ◁ toUnit T).left a.val
  rw [← Picard.pull_comp_apply, ← Over.comp_left, e]
variable {R F : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]
  {X Y Z : Scheme.{u}} (p : X ⟶ Spec (.of R)) [UniversallyClosed p] (P : PencilCover p)
  {g : Y ⟶ Spec (.of F)} {j : Y ⟶ X} (G : IsPullback j g p (baseMap R F))
  {r : Z ⟶ Spec (.of (IsLocalRing.ResidueField R))} {i : Z ⟶ X}
  (S : IsPullback i r p (baseMap R (IsLocalRing.ResidueField R)))
include P G S in
theorem eq_one_of_generates [Nonempty Y] (L : Picard.Group X)
    (hg : Picard.pull j L = 1) (hs : NonzeroGenerates (Picard.pull i L)) : L = 1 := by
  induction L using QuotientGroup.induction_on with
  | H e =>
    have : Nontrivial (overSections g (pullFrames j e) ⊤) := nonzero_of_trivial hg
    obtain ⟨s,hred⟩ := PrimitiveSections.exists_nonzero_reduction p P G S e
    exact FrameGluing.trivial_of_closed_generator p r i S s (hs _ rfl _ hred)
section Model
variable {C : Over (Spec (.of R))} [UniversallyClosed C.hom] (A : PencilCover C.hom)
    (c : Over.mk (𝟙 _) ⟶ C) (D : NodalPicardFunctor.FiberCondition C)
    [IsAlgClosed (IsLocalRing.ResidueField R)]
private abbrev closedBase := baseMap R (IsLocalRing.ResidueField R)
variable (hD : ∀ a ∈ D (IsLocalRing.ResidueField R) (closedBase (R := R)), NonzeroGenerates a)
include A hD in
theorem generic_injective_of_generates :
    Function.Injective (NodalPicardFunctor.pull c D (toUnit (Over.mk (baseMap R F)))) := by
  let T := Over.mk (baseMap R F)
  let T₀ := Over.mk (closedBase (R := R))
  apply (injective_iff_map_eq_one _).mpr
  intro a ha
  let L := Picard.pull (ρ_ C).inv.left a.val
  have hg : Picard.pull (pullback.fst C.hom T.hom) L = 1 := (unit_pull c D a).trans (congrArg Subtype.val ha)
  have hmem := ((NodalPicardFunctor.mem_classes c D a.val).mp a.prop).2
    (IsLocalRing.ResidueField R) T₀.hom (toUnit T₀)
  have hs : NonzeroGenerates (Picard.pull (pullback.fst C.hom T₀.hom) L) := by
    rw [show L = _ from rfl, unit_pull c D a]
    exact hD _ hmem
  have : Nonempty (pullback C.hom T.hom : Scheme.{u}) :=
    ⟨(RelativePicard.mark c T).left (IsLocalRing.closedPoint F)⟩
  have eq := eq_one_of_generates C.hom A (IsPullback.of_hasPullback C.hom T.hom)
    (IsPullback.of_hasPullback C.hom T₀.hom) L hg hs
  apply Subtype.ext
  have ht := congrArg (Picard.pull (ρ_ C).hom.left) eq
  change Picard.pull (ρ_ C).hom.left (Picard.pull (ρ_ C).inv.left a.val) = _ at ht
  rwa [← Picard.pull_comp_apply, ← Over.comp_left, Iso.hom_inv_id, Over.id_left,
    Picard.pull_id_apply, map_one] at ht
include A hD in
/-- Over a trait whose geometric closed field is already the residue field,
the nonvanishing criterion on allowed closed classes makes the represented group separated. -/
theorem separated_of_generates (G : Grp (Over (Spec (.of R)))) (e : yonedaGrp.obj G ≅ NodalPicardFunctor.functor c D) :
    IsSeparated G.X.hom := by
  apply TraitSection.separated_of_unit
  apply TraitSection.closedImmersion_of_unique_extension (K := FractionRing R) G.X.hom _ (by simp)
  intro t htf ht
  let a : 𝟙_ _ ⟶ G.X := Over.homMk t htf
  let T := Over.mk (baseMap R (FractionRing R))
  let j := toUnit T
  have he : j ≫ a = j ≫ η[G.X] := Over.OverMorphism.ext ht
  suffices h : a = η[G.X] from congrArg Over.Hom.left h
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app (op (𝟙_ _)))).injective
  apply generic_injective_of_generates (F := FractionRing R) A c D hD
  have nat (s : 𝟙_ _ ⟶ G.X) : NodalPicardFunctor.pull c D j ((e.hom.app (op (𝟙_ _))) s) =
      (e.hom.app (op T)) (j ≫ s) := congr($(e.hom.naturality j.op) s).symm
  change NodalPicardFunctor.pull c D j _ = NodalPicardFunctor.pull c D j _
  rw [nat,nat,he]
variable [IsReduced (pullback C.hom (closedBase (R := R)))]
    [IsIso (pullback.snd C.hom (closedBase (R := R))).appTop]
    (hD' : ∀ a ∈ D (IsLocalRing.ResidueField R) (closedBase (R := R)), IsOfFinOrder a)
include A hD' in
theorem separated (G : Grp (Over (Spec (.of R)))) (e : yonedaGrp.obj G ≅ NodalPicardFunctor.functor c D) :
    IsSeparated G.X.hom :=
  separated_of_generates A c D (fun a ha ↦ .of_torsion (pullback.snd C.hom (closedBase (R := R))) (hD' a ha)) G e
end Model
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BalancedSeparation
