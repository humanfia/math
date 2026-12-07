import Submission.Lib.CurvePicard.PicardClasses
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Stein
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard.Picard
universe u
noncomputable section
namespace RegularFamilies
variable {X Y Z : Scheme.{u}}
theorem regular_of_eventuallyEq {x : X} {a b : Families X}
    (h : ∀ᶠ y in 𝓝 x, a y = b y) (hb : b ∈ regularAt X x) : a ∈ regularAt X x := by
  obtain ⟨U, hx, s, hs⟩ := hb
  obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp h
  let W : X.Opens := ⟨V, hVo⟩
  exact ⟨U ⊓ W, ⟨hx, hxV⟩, unitRes inf_le_left s, fun z hz =>
    (hV hz.2).trans ((hs z hz.1).trans (unitGerm_res inf_le_left z hz s).symm)⟩
/-- Extend the germs of a regular unit by the identity outside its domain. -/
def extendUnit {X : Scheme.{u}} (U : X.Opens) (s : Γ(X,U)ˣ) : Families X :=
  fun x => open Classical in if hx : x ∈ U then unitGerm U x hx s else 1
theorem extendUnit_mem {U : X.Opens} (s : Γ(X,U)ˣ) {x : X} (hx : x ∈ U) :
    extendUnit U s ∈ regularAt X x :=
  ⟨U, hx, s, fun _ h => dite_eq_left h⟩
theorem exists_section {U : X.Opens} (a : Families X) (ha : ∀ x ∈ U, a ∈ regularAt X x) :
    ∃ s : Γ(X,U)ˣ, ∀ (x : X) (hx : x ∈ U), unitGerm U x hx s = a x := by
  classical
  choose V hV s hs using fun x : U => ha x x.property
  let W (x : U) := V x ⊓ U
  let b (x : U) : Γ(X, W x) := (unitRes inf_le_left (s x)).val
  have hb (x : U) (y : X) (hy : y ∈ W x) : X.presheaf.germ (W x) y hy (b x) = (a y).val :=
    congrArg Units.val ((unitGerm_res inf_le_left y hy (s x)).trans (hs x y hy.1).symm)
  have cover : U ≤ iSup W := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hV ⟨x,hx⟩, hx⟩
  have compat : TopCat.Presheaf.IsCompatible X.presheaf W b := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf
    intro y hy
    exact (X.presheaf.germ_res_apply _ y hy (b i)).trans ((hb i y hy.1).trans
      ((hb j y hy.2).symm.trans (X.presheaf.germ_res_apply _ y hy (b j)).symm))
  obtain ⟨v, hv, _⟩ := X.sheaf.existsUnique_gluing' W U (fun _ => homOfLE inf_le_right) cover b compat
  have germ (x : X) (hx : x ∈ U) : X.presheaf.germ U x hx v = (a x).val := by
    let i : U := ⟨x,hx⟩
    have hi : x ∈ W i := ⟨hV i, hx⟩
    exact (X.presheaf.germ_res_apply (homOfLE (inf_le_right : W i ≤ U)) x hi v).symm.trans
      ((congrArg (X.presheaf.germ (W i) x hi) (hv i)).trans (hb i x hi))
  have hu := X.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ U v fun x hx =>
    (germ x hx).symm ▸ (a x).isUnit
  exact ⟨hu.unit, fun x hx => Units.ext ((congrArg (X.presheaf.germ U x hx) hu.unit_spec).trans (germ x hx))⟩
theorem pull_id (a : Families X) : pullFamilies (𝟙 X) a = a := by
  funext x
  apply Units.ext
  change (𝟙 X : X ⟶ X).stalkMap x _ = _
  rw [Scheme.Hom.stalkMap_id]
  rfl
theorem pull_comp (p : X ⟶ Y) (q : Y ⟶ Z) (a : Families Z) :
    pullFamilies p (pullFamilies q a) = pullFamilies (p ≫ q) a := by
  funext x
  apply Units.ext
  change _ = (p ≫ q).stalkMap x _
  rw [Scheme.Hom.stalkMap_comp]
  rfl
variable (p : X ⟶ Y) (c : Y ⟶ X) (hc : c ≫ p = 𝟙 Y)
    (hp : Mazur__abelian_hom_connected_finite_factor.IsoOnSections p)
include hc hp
/-- The mark detects regular changes of frame on any inverse image of an
open in the base. -/
theorem eq_pull_mark {U : Y.Opens} (a : Families X)
    (ha : ∀ x ∈ p ⁻¹ᵁ U, a ∈ regularAt X x) :
    ∀ x ∈ p ⁻¹ᵁ U, a x = pullFamilies p (pullFamilies c a) x := by
  obtain ⟨s, hs⟩ := exists_section a ha
  have := hp U
  let t := Units.map (inv (p.app U)).hom.toMonoidHom s
  let b := extendUnit U t
  have equal (x : X) (hx : p x ∈ U) : a x = pullFamilies p b x := by
    rw [← hs x hx]
    apply Units.ext
    change X.presheaf.germ (p ⁻¹ᵁ U) x hx s.val = p.stalkMap x (b (p x)).val
    rw [show b (p x) = unitGerm U (p x) hx t from dite_eq_left hx]
    change _ = p.stalkMap x (Y.presheaf.germ U (p x) hx t.val)
    rw [p.germ_stalkMap_apply, show p.app U t.val = s.val from IsIso.inv_hom_id_apply ..]
  have atMark (y : Y) (hy : y ∈ U) : pullFamilies c a y = b y := by
    have he : p (c y) = y := congr($(hc) y)
    have hm : a (c y) = pullFamilies p b (c y) := equal (c y) (he.symm ▸ hy)
    calc
      pullFamilies c a y = pullFamilies c (pullFamilies p b) y := congrArg
        (Units.map (c.stalkMap y).hom.toMonoidHom) hm
      _ = b y := congrFun ((pull_comp c p b).trans (hc ▸ pull_id b)) y
  intro x hx
  exact (equal x hx).trans (congrArg (Units.map (p.stalkMap x).hom.toMonoidHom) (atMark _ hx).symm)
end RegularFamilies
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
