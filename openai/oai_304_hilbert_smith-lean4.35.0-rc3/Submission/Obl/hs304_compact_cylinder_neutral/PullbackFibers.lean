import Submission.Obl.hs304_compact_cylinder_neutral.FiberStalk
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {W Y W' Y' : TopCat.{0}}
  {f : W ⟶ Y} {f' : W' ⟶ Y'} {u : W' ⟶ W} {v : Y' ⟶ Y}

/-- Any categorical pullback square is the literal topological fibre product. -/
def pullbackSquareHomeomorph (sq : IsPullback u f' f v) :
    W' ≃ₜ {p : W × Y' // f p.1 = v p.2} :=
  TopCat.homeoOfIso (sq.isoPullback ≪≫ TopCat.pullbackIsoProdSubtype f v)

theorem pullbackSquareHomeomorph_val (sq : IsPullback u f' f v) (x : W') :
    (pullbackSquareHomeomorph sq x).val = (u x, f' x) := by
  apply Prod.ext
  · change (pullback.fst f v) (sq.isoPullback.hom x) = u x
    exact ConcreteCategory.congr_hom sq.isoPullback_hom_fst x
  · change (pullback.snd f v) (sq.isoPullback.hom x) = f' x
    exact ConcreteCategory.congr_hom sq.isoPullback_hom_snd x

/-- The two coordinates of a pullback square induce its source topology. -/
theorem pullbackSquare_pair_isInducing (sq : IsPullback u f' f v) :
    IsInducing (fun x : W' => (u x, f' x)) := by
  have h := IsInducing.subtypeVal.comp (pullbackSquareHomeomorph sq).isInducing
  convert h using 1
  funext x
  exact (pullbackSquareHomeomorph_val sq x).symm

/-- The upstairs-to-downstairs map of each pullback fibre is inducing. -/
theorem pullbackSquare_fiber_isInducing (sq : IsPullback u f' f v) (y : Y') :
    IsInducing (fiberInclusion f' y ≫ u) := by
  have h := (pullbackSquare_pair_isInducing sq).comp (fiberInclusion_isInducing f' y)
  have h' : IsInducing (fun x : fiberSpace f' y => (u x.1, y)) := by
    convert h using 1
    funext x
    exact Prod.ext rfl x.2.symm
  exact IsInducing.of_comp
    (u.hom.continuous.comp continuous_subtype_val)
    (continuous_id.prodMk continuous_const) h'

/-- Every point of the downstairs fibre has an upstairs lift over the
specified base point, and these are exactly the fibre map's image. -/
theorem pullbackSquare_fiber_range (sq : IsPullback u f' f v) (y : Y') :
    Set.range (fiberInclusion f' y ≫ u) = f ⁻¹' {v y} := by
  ext w
  constructor
  · rintro ⟨x, rfl⟩
    change f (u x.1) = v y
    have h := ConcreteCategory.congr_hom sq.w x.1
    change f (u x.1) = v (f' x.1) at h
    rwa [x.2] at h
  · intro hw
    let z : {p : W × Y' // f p.1 = v p.2} := ⟨(w, y), hw⟩
    let x := (pullbackSquareHomeomorph sq).symm z
    have hx : (u x, f' x) = (w, y) := by
      rw [← pullbackSquareHomeomorph_val sq x]
      simp only [x, Homeomorph.apply_symm_apply, z]
    refine ⟨⟨x, congrArg Prod.snd hx⟩, ?_⟩
    exact congrArg Prod.fst hx

end
end Submission.Obl.hs304_compact_cylinder_neutral
