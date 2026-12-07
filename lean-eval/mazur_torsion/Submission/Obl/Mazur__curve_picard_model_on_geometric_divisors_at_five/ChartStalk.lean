import Submission.Lib.CurvePicardDiagonal.PointIdeal
/-! Local equations transported from a specified affine open of the curve to
the actual local ring of the curve. -/
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartStalk
open AlgebraicGeometry CategoryTheory Limits
open Submission.Lib.CurvePicardDiagonal
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
variable {Y : Scheme.{u}} {B : Type u} [CommRing B]
variable (j : Spec (.of B) ⟶ Y) [IsOpenImmersion j]
def germ (y : PrimeSpectrum B) : B →+* Y.presheaf.stalk (j y) :=
  ((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).presheaf.germ ⊤ y trivial ≫ inv (j.stalkMap y)).hom
theorem unit_germ (y : PrimeSpectrum B) {b : B} (h : b ∉ y.asIdeal) :
    IsUnit (germ j y b) := by
  let b' := (Scheme.ΓSpecIso (.of B)).inv b
  have hy : y ∈ (Spec (.of B)).basicOpen b' := by rwa [basicOpen_eq_of_affine]
  exact (((Spec (.of B)).mem_basicOpen b' y trivial).mp hy).map (inv (j.stalkMap y)).hom
theorem stalk_map (I : Y.IdealSheafData) (y : PrimeSpectrum B) :
    stalkIdeal I (j y) = (specIdeal _ (I.comap j)).map (germ j y) := by
  let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
  apply e.idealComapOrderIso.symm.injective
  change (stalkIdeal I (j y)).map (j.stalkMap y).hom = (_ : Ideal _).map (j.stalkMap y).hom
  rw [← stalkIdeal_comap, Ideal.map_map, stalkIdeal, Spec.fromSpecStalk_eq, specIdeal_comap]
  congr 1
  ext b
  change ((Scheme.ΓSpecIso (.of B)).inv ≫ (Spec (.of B)).presheaf.germ ⊤ y trivial) b =
    (j.stalkMap y) ((inv (j.stalkMap y)) _)
  rw [← ConcreteCategory.comp_apply, IsIso.inv_hom_id]
  rfl
theorem stalk_ker {D : Type u} [CommRing D] (φ : B →+* D)
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom φ) ≫ j)] (y : PrimeSpectrum B) :
    stalkIdeal (Spec.map (CommRingCat.ofHom φ) ≫ j).ker (j y) = (RingHom.ker φ).map (germ j y) := by
  rw [stalk_map j]
  have h : IsPullback (Spec.map (CommRingCat.ofHom φ)) (𝟙 _) j (Spec.map (CommRingCat.ofHom φ) ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  rw [ker_comap_of_isPullback h, specIdeal_ker]
  rfl
theorem span_of_local_equation {I : Ideal B} {g r : B} (hg : g ∈ I)
    (hr : r - 1 ∈ I) (hle : r • I ≤ Ideal.span {g}) (y : PrimeSpectrum B) (hy : I ≤ y.asIdeal) :
    I.map (germ j y) = Ideal.span {germ j y g} := by
  apply map_ideal_eq_span_of_unit_multiplier I hg hle
  apply unit_germ
  intro h
  have := y.asIdeal.sub_mem h (hy hr)
  exact y.isPrime.one_notMem (by simpa using this)
end
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartStalk
