import Submission.Lib.CurvePicardDiagonal.IdealStalk
import Submission.Lib.CurvePicardDiagonal.Effective
import Submission.Lib.CurvePicardDiagonal.Conormal
namespace Submission.Lib.CurvePicardDiagonal
open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.IdealSheafData
open Submission.Lib.CurvePicard
open scoped Pointwise
noncomputable section
universe u
variable {X Y : Scheme.{u}}
theorem stalkIdeal_eq_top {I : X.IdealSheafData} {x : X} (h : x ∉ I.support) :
    stalkIdeal I x = ⊤ := by
  have h0 : I.comap (X.fromSpecStalk x) = ⊤ := by
    apply (support_eq_bot_iff _).mp
    rw [support_comap]
    apply bot_unique
    intro z hz
    apply False.elim (h ?_)
    have hr : X.fromSpecStalk x z ∈ Set.range (X.fromSpecStalk x) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hr
    exact (show X.fromSpecStalk x z ⤳ x from hr).mem_closed I.support.isClosed hz
  rw [stalkIdeal, h0, OrderIso.map_top]
def HasGeneratorAt (I : X.IdealSheafData) (x : X) : Prop :=
  ∃ (U : X.Opens), x ∈ U ∧ ∃ s : Γ(X, U), ∀ (y : X) (hy : y ∈ U),
    stalkIdeal I y = Ideal.span {X.presheaf.germ U y hy s}
theorem hasGeneratorAt_of_notMem {I : X.IdealSheafData} {x : X} (h : x ∉ I.support) :
    HasGeneratorAt I x := by
  refine ⟨I.support.compl, h, 1, fun y hy => ?_⟩
  simp [stalkIdeal_eq_top hy]
set_option backward.isDefEq.respectTransparency false in
theorem hasGeneratorAt_of_openImmersion (f : X ⟶ Y) [IsOpenImmersion f] (I : Y.IdealSheafData)
    (x : X) (h : HasGeneratorAt (I.comap f) x) : HasGeneratorAt I (f x) := by
  obtain ⟨U, hx, s, hs⟩ := h
  refine ⟨f ''ᵁ U, ⟨_, hx, rfl⟩, (f.appIso U).inv s, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  apply (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.idealComapOrderIso.symm.injective
  change (stalkIdeal I (f y)).map (f.stalkMap y).hom = (Ideal.span {_}).map (f.stalkMap y).hom
  rw [← stalkIdeal_comap, hs y hy, Ideal.map_span, Set.image_singleton]
  have hfg : (f.appIso U).hom ≫ X.presheaf.germ U y hy =
      Y.presheaf.germ (f ''ᵁ U) (f y) ⟨_, hy, rfl⟩ ≫ f.stalkMap y := by
    rw [f.appIso_hom, Category.assoc, X.presheaf.germ_res, f.germ_stalkMap]
  have hg := congr($(hfg) ((f.appIso U).inv s))
  have hid : (f.appIso U).hom ((f.appIso U).inv s) = s := congr($(Iso.inv_hom_id (f.appIso U)) s)
  change X.presheaf.germ U y hy ((f.appIso U).hom _) = _ at hg
  rw [hid] at hg
  exact congrArg (fun t => Ideal.span {t}) hg
theorem hasGeneratorAt_spec {R : CommRingCat.{u}} (I : (Spec R).IdealSheafData) {g r : R}
    (hg : g ∈ specIdeal R I) (hr : r • (specIdeal R I) ≤ Ideal.span {g})
    (x : Spec R) (hx : r ∉ x.asIdeal) : HasGeneratorAt I x := by
  let g' := (Scheme.ΓSpecIso R).inv g
  let r' := (Scheme.ΓSpecIso R).inv r
  let U := (Spec R).basicOpen r'
  have hU : U = PrimeSpectrum.basicOpen r := by
    exact basicOpen_eq_of_affine ..
  refine ⟨U, hU ▸ hx, (Spec R).presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op g', ?_⟩
  intro y hy
  let φ := (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ y trivial
  have hu : IsUnit (φ r) := ((Spec R).mem_basicOpen r' y trivial).mp hy
  have HG := map_ideal_eq_span_of_unit_multiplier (specIdeal R I) hg hr φ.hom hu
  rw [stalkIdeal, Spec.fromSpecStalk_eq, specIdeal_comap, HG,
    (Spec R).presheaf.germ_res_apply]
  rfl
theorem exists_effectiveEquations [IsIntegral X] (I : X.IdealSheafData)
    (hη : genericPoint X ∉ I.support) (h : ∀ x, HasGeneratorAt I x) :
    ∃ E : EffectiveEquations X, ∀ x : X, stalkIdeal I x =
      Ideal.span {X.presheaf.germ _ x (E.mem x) (E.sectionAt x)} := by
  choose U hU s hs using h
  have hne (x : X) : s x ≠ 0 := by
    intro he
    have hηU := ((genericPoint_spec X).specializes (Set.mem_univ x)).mem_open (U x).isOpen (hU x)
    have H := hs x (genericPoint X) hηU
    rw [stalkIdeal_eq_top hη, he, map_zero, Ideal.span_singleton_zero] at H
    exact top_ne_bot H
  refine ⟨⟨U, hU, s, hne, fun x y hy => Ideal.span_singleton_eq_span_singleton.mp
    ((hs y y (hU y)).symm.trans (hs x y hy))⟩, fun x => hs x x (hU x)⟩
end
end Submission.Lib.CurvePicardDiagonal
