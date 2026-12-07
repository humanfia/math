import Submission.Obl.hs304_bicomplex_column_one_obstruction.Cycles
import Mathlib.Algebra.Homology.HomologicalBicomplex
import Mathlib.Algebra.Homology.Additive

namespace Submission.Obl.hs304_bicomplex_column_one_obstruction

open CategoryTheory

noncomputable section

variable {R : Type} [Ring R]

abbrev Bicomplex (R : Type) [Ring R] :=
  HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

abbrev verticalHomologyRow (K : Bicomplex R) (t : ℕ) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  (Functor.mapHomologicalComplex
    (HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) t)
    (ComplexShape.down ℕ)).obj K

/-- Exactness on the second page is a decomposition of a vertical cycle as a
horizontal boundary and a vertical boundary. -/
theorem e2_decomposition (K : Bicomplex R) (s t : ℕ)
    (h : Subsingleton ((verticalHomologyRow K t).homology s))
    (x : Cycles.Cycle (K.X s) t)
    (hx : ∃ y : (K.X (s - 1)).X (t + 1),
      ((K.X (s - 1)).d (t + 1) t).hom y = ((K.d s (s - 1)).f t).hom x.1) :
    ∃ (a : Cycles.Cycle (K.X (s + 1)) t) (b : (K.X s).X (t + 1)),
      ((K.X s).d (t + 1) t).hom b = x.1 - ((K.d (s + 1) s).f t).hom a.1 := by
  let z := Cycles.toHomology (K.X s) t x
  have hz : ((verticalHomologyRow K t).d s (s - 1)).hom z = 0 := by
    change (HomologicalComplex.homologyMap (K.d s (s - 1)) t).hom
      (Cycles.toHomology (K.X s) t x) = 0
    rw [Cycles.naturality]
    apply (Cycles.toHomology_eq_zero_iff _ _ _).mpr
    simpa only [Cycles.map_val] using hx
  obtain ⟨w, hw⟩ := Cycles.boundary_of_subsingleton (verticalHomologyRow K t) s h
    (Cycles.mk _ _ z hz)
  obtain ⟨a, ha⟩ := Cycles.toHomology_surjective (K.X (s + 1)) t w
  have heq : Cycles.toHomology (K.X s) t x =
      Cycles.toHomology (K.X s) t (Cycles.map (K.d (s + 1) s) t a) := by
    rw [← Cycles.naturality, ha]
    exact hw.symm
  refine ⟨a, ?_⟩
  simpa only [Cycles.map_val] using
    (Cycles.toHomology_eq_iff (K.X s) t x (Cycles.map (K.d (s + 1) s) t a)).mp heq

end

end Submission.Obl.hs304_bicomplex_column_one_obstruction
