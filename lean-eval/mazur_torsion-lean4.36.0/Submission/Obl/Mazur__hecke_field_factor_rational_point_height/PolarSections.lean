import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Denominators
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SmoothFactorial
import Submission.Obl.Mazur__hecke_field_factor_rational_point_height.LinearSystems
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SectionIdeal
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RationalSections
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PolarSections
open AlgebraicGeometry CategoryTheory TopologicalSpace
open Submission.Lib.CurvePicard Submission.Lib.CurvePicardDiagonal
open Mazur__curve_picard_model_on_geometric_divisors_at_five FrameSections LinearSystems
open scoped Pointwise
noncomputable section
universe u
variable {X : Scheme.{u}} [IsIntegral X] {ι : Type*} [Fintype ι] (f : ι → X.functionField)
abbrev den (x : X) := Denominators.ideal (X.presheaf.stalk x) f
private theorem affine_germ {U : X.Opens} [Nonempty U] (hU : IsAffineOpen U) (x : U) :
    (Denominators.ideal Γ(X,U) f).map (X.presheaf.germ U x.val x.prop).hom = den f x.val := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf x
  have := hU.isLocalization_stalk x
  have := functionField_isScalarTower X U x
  exact Denominators.localize Γ(X,U) (X.presheaf.stalk x.val) (hU.primeIdealOf x).asIdeal.primeCompl f
private theorem local_generator [IsLocallyNoetherian X] (d : ∀ x : X, X.presheaf.stalk x)
    (hd : ∀ x, den f x = Ideal.span {d x}) (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W) (s : Γ(X,W)),
      ∀ y (hy : y ∈ W), den f y = Ideal.span {X.presheaf.germ W y hy s} := by
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have : Nonempty U := ⟨x,hx⟩
  let a : U := ⟨x,hx⟩
  let I := Denominators.ideal Γ(X,U) f
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf a
  have := hU.isLocalization_stalk a
  have := IsLocallyNoetherian.component_noetherian (X := X) ⟨U,hU⟩
  have hI : (I.map (algebraMap Γ(X,U) (X.presheaf.stalk x))).IsPrincipal := by
    change ((Denominators.ideal Γ(X,U) f).map (X.presheaf.germ U x hx).hom).IsPrincipal
    rw [affine_germ f hU a,hd]
    infer_instance
  obtain ⟨g,hg,r,hr⟩ := Denominators.spread_generator Γ(X,U) I I.fg_of_isNoetherianRing
    (hU.primeIdealOf a).asIdeal.primeCompl (X.presheaf.stalk x) hI
  have hunit : IsUnit (X.presheaf.germ U x hx r.val) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) (hU.primeIdealOf a).asIdeal _).mpr r.prop
  let W := X.basicOpen r.val
  have i : W ≤ U := X.basicOpen_le _
  refine ⟨W,(X.mem_basicOpen _ x hx).mpr hunit,X.presheaf.map i.hom.op g,fun y hy ↦ ?_⟩
  rw [X.presheaf.germ_res_apply,← affine_germ f hU (⟨y,i hy⟩ : U)]
  exact map_ideal_eq_span_of_unit_multiplier I hg hr _ ((X.mem_basicOpen _ y (i hy)).mp hy)
variable {k : Type u} [Field k] [Infinite k] (p : X ⟶ Spec (.of k)) [Smooth p]
include p in
private theorem presentation : ∃ E : CartierIdeal.Presentation X,
    ∀ x, den f x = Ideal.span {E.generator x} := by
  classical
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have gen (x : X) : ∃ d : X.presheaf.stalk x, d ≠ 0 ∧ den f x = Ideal.span {d} :=
    letI := SmoothFactorial.stalk k p x
    Denominators.generator (X.presheaf.stalk x) f
  choose d hn hd using gen
  choose U hx s hs using local_generator f d hd
  have compat (x y : X) (hy : y ∈ U x) : Associated (d y) (X.presheaf.germ (U x) y hy (s x)) :=
    Ideal.span_singleton_eq_span_singleton.mp ((hd y).symm.trans (hs x y hy))
  let a (x y : X) := if h : y ∈ U x then (compat x y h).choose else 1
  refine ⟨⟨d,fun x ↦ (isRegular_iff_ne_zero.mpr (hn x)).left,U,hx,s,a,?_⟩,hd⟩
  intro x y hy
  simpa only [a,dite_eq_left hy] using (compat x y hy).choose_spec
include p in
theorem exists_ratios : ∃ (e : Frames X) (s : Global e) (t : ι → Global e),
    genericValue s ≠ 0 ∧ ∀ i, genericValue (t i) = genericValue s * f i := by
  classical
  obtain ⟨E,hE⟩ := presentation f p
  let e := E.frames⁻¹
  let s := SectionIdeal.canonicalSection E
  have hs : genericValue s ≠ 0 := Scheme.algebraMap_functionField_ne_zero (E.regular _).ne_zero
  have hm (x : X) : E.generator x ∈ den f x := hE x ▸ Ideal.subset_span rfl
  choose b hb using fun (x : X) (i : ι) ↦ hm x i
  have hh (i : ι) (x : (⊤ : X.Opens)) :
      stalkRat x.val (b x.val i) * (gauge x.val (e.val x.val)).val = genericValue s * f i := by
    change algebraMap _ X.functionField (b x.val i) * _ = _
    rw [hb, mul_right_comm]
    have h := rational_value e s x
    exact congrArg (· * f i) h
  let t (i : ι) : Global e := ⟨fun x ↦ b x.val i,sections_of_rational e _ _ (hh i)⟩
  refine ⟨e,s,t,hs,fun i ↦ ?_⟩
  exact (rational_value e (t i) (genericIn ⊤)).symm.trans (hh i _)
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.PolarSections
