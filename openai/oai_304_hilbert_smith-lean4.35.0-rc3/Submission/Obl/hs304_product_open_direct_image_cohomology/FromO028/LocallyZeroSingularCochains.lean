-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/LocallyZeroSingularCochains.lean.
-- Original provenance comments are retained below.
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.IntegralCochainEvaluation
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SmallChainQuotient
import Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.VanishingPrimitive
import Submission.Lib.HS304Transgression.CochainComparison
import Mathlib.Algebra.Category.Grp.Injective

/-! Locally zero singular cocycles have locally zero primitives. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf

open CategoryTheory TopologicalSpace Opposite Mathoverflow1973
open Submission.Lib.HS304Transgression.CupProduct
open Submission.Obl.hs304_as_sphere_homology_detection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

variable (R : Type) [CommRing R] (X : TopCat.{0})

/-- Vanishing on all chains subordinate to some open neighbourhood cover. -/
def IsLocallyZero (n : ℕ) (c : Cochain R (TopCat.toSSet.obj X) n) : Prop :=
  ∃ U : X → Set X, (∀ x, IsOpen (U x)) ∧ (∀ x, x ∈ U x) ∧
    smallChains U n ≤ LinearMap.ker (integralEvaluation R X n c)

theorem integralEvaluation_coboundary (n : ℕ) (c : Cochain R (TopCat.toSSet.obj X) n) :
    integralEvaluation R X (n + 1)
        (Submission.Lib.HS304Transgression.CupProduct.differential R _ c) =
      (integralEvaluation R X n c).comp
        ((FirstHurewicz.singularComplex X).d (n + 1) n).hom :=
  integralEvaluation_differential R X n c

theorem IsLocallyZero.coboundary {n : ℕ} {c : Cochain R (TopCat.toSSet.obj X) n}
    (hc : IsLocallyZero R X n c) :
    IsLocallyZero R X (n + 1)
      (Submission.Lib.HS304Transgression.CupProduct.differential R _ c) := by
  obtain ⟨U, hU, hxU, hc⟩ := hc
  refine ⟨U, hU, hxU, ?_⟩
  intro z hz
  change integralEvaluation R X (n + 1)
    (Submission.Lib.HS304Transgression.CupProduct.differential R _ c) z = 0
  rw [integralEvaluation_coboundary, LinearMap.comp_apply]
  exact hc (boundary_mem_smallChains U n z hz)

/-- Closed, locally zero zero-cochains vanish identically. -/
theorem locallyZero_zero_cocycle_eq_zero (c : Cochain R (TopCat.toSSet.obj X) 0)
    (hc : IsLocallyZero R X 0 c)
    (hdc : Submission.Lib.HS304Transgression.CupProduct.differential R _ c = 0) : c = 0 := by
  obtain ⟨U, hU, hxU, hsmall⟩ := hc
  have hclosed : (integralEvaluation R X 0 c).comp
      ((FirstHurewicz.singularComplex X).d 1 0).hom = 0 := by
    rw [← integralEvaluation_coboundary, hdc, integralEvaluation_zero]
  have hzero : integralEvaluation R X 0 c = 0 := by
    apply LinearMap.ext
    intro z
    have hd : ((FirstHurewicz.singularComplex X).d 0 (0 - 1)).hom z = 0 := by
      rw [(FirstHurewicz.singularComplex X).shape 0 0 (by decide)]
      rfl
    obtain ⟨b, hb⟩ := SmallChainQuotient.exists_boundary_mod_small U hU hxU 0 z
      (by rw [hd]; exact (smallChains U 0).zero_mem)
    have he : integralEvaluation R X 0 c
        (z - ((FirstHurewicz.singularComplex X).d 1 0).hom b) = 0 := hsmall hb
    have hbzero := LinearMap.congr_fun hclosed b
    change integralEvaluation R X 0 c (((FirstHurewicz.singularComplex X).d 1 0).hom b) = 0
      at hbzero
    change integralEvaluation R X 0 c z = 0
    simpa only [map_sub, hbzero, sub_zero] using he
  apply integralEvaluation_injective R X 0
  rw [hzero, integralEvaluation_zero]

/-- Positive closed cochains in the locally zero kernel have primitives
which remain in that kernel. The coefficients only need integer divisibility. -/
theorem locallyZero_cocycle_has_locallyZero_primitive [DivisibleBy R ℤ]
    (n : ℕ) (c : Cochain R (TopCat.toSSet.obj X) (n + 1))
    (hc : IsLocallyZero R X (n + 1) c)
    (hdc : Submission.Lib.HS304Transgression.CupProduct.differential R _ c = 0) :
    ∃ b : Cochain R (TopCat.toSSet.obj X) n,
      Submission.Lib.HS304Transgression.CupProduct.differential R _ b = c ∧
        IsLocallyZero R X n b := by
  obtain ⟨U, hU, hxU, hsmall⟩ := hc
  let C := FirstHurewicz.singularComplex X
  have hclosed : (integralEvaluation R X (n + 1) c).comp (C.d (n + 2) (n + 1)).hom = 0 := by
    rw [← integralEvaluation_coboundary, hdc, integralEvaluation_zero]
  obtain ⟨g, hg, hgsmall⟩ := exists_primitive_vanishing_on_submodule
    (Module.Baer.of_divisible R) (C.d (n + 1) n).hom (C.d (n + 2) (n + 1)).hom
    (smallChains U (n + 1)) (smallChains U n)
    (by
      intro v hv
      change (C.d (n + 1) n).hom v ∈ smallChains U n
      exact boundary_mem_smallChains U n v hv)
    (fun v hv => SmallChainQuotient.exists_boundary_mod_small U hU hxU (n + 1) v hv)
    (integralEvaluation R X (n + 1) c) hsmall (fun z => LinearMap.congr_fun hclosed z)
  refine ⟨cochainOfIntegralFunctional R X n g, ?_, U, hU, hxU, ?_⟩
  · apply integralEvaluation_injective R X (n + 1)
    rw [integralEvaluation_coboundary, integralEvaluation_cochainOfIntegralFunctional]
    exact LinearMap.ext hg
  · rw [integralEvaluation_cochainOfIntegralFunctional]
    exact hgsmall

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028.SingularCochainSheaf
