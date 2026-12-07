import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.HilbertDivisor
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DivisorRigidity
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.BranchSections
import Submission.Lib.CurvePicardDiagonal.PointIdeal
-- Adapted from this tree, o097/x0223, SemistablePicard/EffectivePoint.lean at e3ce46c.
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Submission.Lib.CurvePicard CurveDivisors Submission.Lib.CurvePicardDiagonal
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameSections
open scoped Pointwise
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
/-- A rational point in an affine open is Cartier if its evaluation kernel
has a local regular generator on a principal neighborhood of that point. -/
theorem cartier_of_evaluation {X : Scheme.{u}} {k B : Type u} [Field k] [CommRing B]
    (j : Spec (.of B) ⟶ X) [IsOpenImmersion j] (v : B →+* k) (hv : Function.Surjective v)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom v) ≫ j)]
    {g r : B} (hg : g ∈ RingHom.ker v) (hreg : IsRegular g) (hr : r-1 ∈ RingHom.ker v)
    (hle : r • RingHom.ker v ≤ Ideal.span {g}) :
    CartierIdeal.IsCartier (Spec.map (CommRingCat.ofHom v) ≫ j).ker := by
  let K : Ideal B := RingHom.ker v
  let e : B ⧸ K ≃+* k := RingHom.quotientKerEquivOfSurjective hv
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K)) ≫ j
  let v' := Spec.map (CommRingCat.ofHom v) ≫ j
  let a := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
  have : IsIso a := Scheme.Spec.map_isIso e.symm.toCommRingCatIso.hom.op
  have hi : a ≫ v' = i := by
    rw [show a ≫ v' = (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom v)) ≫ j
      from (Category.assoc ..).symm, ← Spec.map_comp]
    refine congrArg (· ≫ j) (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z => ?_)))
    exact e.symm_apply_eq.mpr rfl
  have : IsClosedImmersion i := hi ▸ inferInstanceAs (IsClosedImmersion (a ≫ v'))
  have h := HilbertChart.isCartier_of_chart (B := CommRingCat.of B) (X := X) (g := g) (r := r) K j i rfl hg hreg hr hle
  rwa [← hi,Scheme.Hom.ker_comp_of_isIso] at h
/-- On an integral regular curve a Cartier divisor whose ideal is the
reduced point ideal has Weil class the singleton with coefficient one. -/
theorem pull_point_class {X Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [NoetherianSpace Y]
    {k : Type u} [Field k] (b : Y ⟶ X) (I : X.IdealSheafData) (hI : CartierIdeal.IsCartier I)
    (z : Spec (.of k) ⟶ Y) [IsClosedImmersion z] (h : I.comap b = z.ker)
    (v : Point Y) (hv : z (IsLocalRing.closedPoint k) = v.val)
    (hd : ∀ x : Point Y, IsDiscreteValuationRing (Y.presheaf.stalk x.val)) :
    Picard.pull b (CartierIdeal.lineClass I hI) = lineClass hd (.ofAdd (Finsupp.single v 1)) := by
  classical
  let E := CartierIdeal.presentation I hI
  let a (y : Y) := (b.stalkMap y).hom (E.generator (b y))
  have ha (y : Y) : stalkIdeal z.ker y = Ideal.span {a y} := by
    rw [← h,stalkIdeal_comap,CartierIdeal.stalk_span I hI,Ideal.map_span,Set.image_singleton]
  have hu (y : Y) (hy : y ≠ v.val) : IsUnit (a y) := by
    apply Ideal.span_singleton_eq_top.mp
    rw [← ha]
    apply stalkIdeal_eq_top
    change y ∉ (z.ker.support : Set Y)
    rwa [support_point_ker,hv]
  have hu' : Irreducible (a v.val) := by
    have := hd v
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    have H := stalkIdeal_ker_point z
    rw [hv] at H
    exact H.symm.trans (ha v.val)
  have hr (y : Y) : IsLeftRegular (a y) := by
    by_cases hy : y = v.val
    · subst y
      exact (IsRegular.of_ne_zero hu'.ne_zero).left
    · exact (hu y hy).isRegular.left
  change (E.pull b hr).lineClass = _
  apply (E.pull b hr).eq_divisorClass
  intro y
  have := hd y
  by_cases hy : v = y
  · subst y
    rw [Finsupp.single_eq_same]
    exact Scheme.ord_algebraMap_irreducible hu'
  · rw [Finsupp.single_eq_of_ne (Ne.symm hy)]
    exact Scheme.ord_algebraMap_eq_zero_of_isUnit (hu _ (fun h => hy (Subtype.ext h.symm)))
/-- Taking tensor powers sends sections to coordinatewise powers in the
corresponding frame. -/
def sectionPower {X : Scheme.{u}} {e : Frames X} {U : X.Opens} (s : sections e U) (n : ℕ) :
    sections (e^n) U := by
  refine ⟨s.val^n, fun x => ?_⟩
  convert (regularRing x).pow_mem (s.prop x) n using 1
  ext y
  change (s.val y)^n * ↑(((e.val x.val y.val)^n)⁻¹) = (s.val y * ↑((e.val x.val y.val)⁻¹))^n
  simp [mul_pow]
/-- The canonically framed section of the dual of an effective Cartier
ideal remains nonzero under every tensor power. -/
theorem positive_sections {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X]
    {s : X ⟶ Spec (.of k)} (P : PencilCover s) (E : CartierIdeal.Presentation X) (n : ℕ) :
    0 < Module.finrank k (overSections s (E.frames⁻¹ ^ n) ⊤) := by
  let t := sectionPower (SectionIdeal.canonicalSection E) n
  let x : X := Classical.choice inferInstance
  have ht : t ≠ 0 := by
    intro h
    have hz : E.generator x ^ n = 0 :=
      congrArg (fun a : sections (E.frames⁻¹ ^ n) ⊤ => a.val ⟨x,trivial⟩) h
    exact ((E.regular x).pow n).ne_zero hz
  have : Nontrivial (overSections s (E.frames⁻¹ ^ n) ⊤) := ⟨⟨t,0,ht⟩⟩
  have := finite_global_sections P (E.frames⁻¹ ^ n)
  exact Module.finrank_pos
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard
