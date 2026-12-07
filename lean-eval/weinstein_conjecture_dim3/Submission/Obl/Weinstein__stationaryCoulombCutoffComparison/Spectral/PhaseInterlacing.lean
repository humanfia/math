-- Adapted from this LOT tree, o060/x0158 at 0829e7d, PhaseInterlacing.lean.
import Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.ReducibleGaugeIndex

/-! # Finite inertia under the single residual phase constraint -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

open Module GaugeInertia
open scoped RealInnerProductSpace
open scoped Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Imposing a real linear constraint on any negative subspace can remove
at most one negative direction, including when the constraint vanishes. -/
theorem sigNeg_hyperplane (Q : QuadraticForm ℝ V) (C : Submodule ℝ V) [FiniteDimensional ℝ C]
    (f : V →ₗ[ℝ] ℝ) :
    let T := C ⊓ f.ker
    let : FiniteDimensional ℝ T := Submodule.finiteDimensional_of_le (show T ≤ C from inf_le_left)
    sigNeg (Q.restrict T) ≤ sigNeg (Q.restrict C) ∧ sigNeg (Q.restrict C) ≤ sigNeg (Q.restrict T)+1 := by
  let T := C ⊓ f.ker
  let : FiniteDimensional ℝ T := Submodule.finiteDimensional_of_le (show T ≤ C from inf_le_left)
  let i := Submodule.inclusion (show T ≤ C from inf_le_left)
  refine ⟨sigNeg_comp_le (Q.restrict C) i,?_⟩
  obtain ⟨N,dimN,neg⟩ := exists_finrank_eq_sigNeg_and_negDef (Q.restrict C)
  let F := C.subtype.comp N.subtype
  let g := f.comp F
  let K := g.ker
  let j : K →ₗ[ℝ] T := (F.comp K.subtype).codRestrict T (fun x => ⟨x.val.val.property,x.property⟩)
  have inj : Function.Injective j := fun x y eqn =>
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun v : T => (v:V)) eqn)))
  have nj : ((-(Q.restrict T)).restrict j.range).PosDef := by
    intro w hw
    obtain ⟨x,hx⟩ := w.property
    have xn : (x.val:N) ≠ 0 := by
      intro hz
      have : x = 0 := Subtype.ext hz
      exact hw (Subtype.ext (hx.symm.trans (this ▸ j.map_zero)))
    change 0 < -Q (w.val:V)
    rw [← hx]
    exact neg x.val xn
  have bound := le_sigNeg_of_negDef (Q.restrict T) nj
  rw [LinearMap.finrank_range_of_inj inj] at bound
  have dim := g.finrank_range_add_finrank_ker
  change finrank ℝ g.range + finrank ℝ K = finrank ℝ N at dim
  have one : finrank ℝ g.range ≤ 1 := g.range.finrank_le.trans_eq (Module.finrank_self ℝ)
  change sigNeg (Q.restrict C) ≤ sigNeg (Q.restrict T)+1
  change finrank ℝ K ≤ _ at bound
  omega

theorem transverse_interlacing (D : Reference V) (S A : End ℝ V) (ha : A.IsSymmetric)
    (q : V) (n : ℕ) :
    let C := spatialSpace D S n
    let T := transverseSpace D S q n
    below (compression A T) 0 ≤ below (compression A C) 0 ∧
      below (compression A C) 0 ≤ below (compression A T) 0 + 1 := by
  dsimp only
  rw [compression_count _ _ ha,compression_count _ _ ha]
  exact_mod_cast sigNeg_hyperplane (energy A) (spatialSpace D S n) ((innerₛₗ ℝ) q)

end Submission.Obl.Weinstein__stationaryCoulombCutoffComparison.Spectral.MorseIndex
