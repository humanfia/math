import Submission.Lib.LeeMovieRank
import Submission.Obl.Piccirillo__leeFusionRetraction.Dual
import Submission.Obl.Piccirillo__leeKnotHomologyDimension

namespace Submission.Obl.Piccirillo__leeFusionRetraction

open Submission.Lib Submission.Lib.BraidLee Submission.Lib.LeeFiltered
  Submission.Lib.RibbonPresentation Module
open scoped Classical Matrix

noncomputable section

variable (b : KnotBraid)

local instance (i : ℤ) : Fintype (Basis b i) := Fintype.ofFinite _
local instance (d : Diagram) (i : ℤ) : Fintype (LeeMovieRank.Basis d i) := Fintype.ofFinite _
local instance (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

private theorem character_at_strands (o : Bool) (l : Circle (vertical b) → Bool)
    (h : 0 < b.word.length) :
    LeeMovieRank.character o (fun k => l (circleOf (vertical b) (⟨0, h⟩, k))) =
      character (orientationColor b o) l := by
  change _ = ∏ c, weight (orientationColor b o c) (l c)
  rw [← Equiv.prod_comp (verticalCircles b).symm (fun c => weight (orientationColor b o c) (l c))]
  apply Finset.prod_congr rfl
  intro k _
  have hc : ((k.val + o.toNat) % 2 == 1) = (o ^^ decide (k.val % 2 = 1)) := by
    apply Bool.eq_iff_iff.mpr
    cases o <;> simp
    omega
  change (if l _ && ((k.val + o.toNat) % 2 == 1) then (-1 : ℚ) else 1) =
    if (o ^^ decide (k.val % 2 = 1)) && l _ then -1 else 1
  rw [hc, Bool.and_comm]
  rfl

private theorem movie_rows (h : 0 < b.word.length) :
    (LeeMovieRank.orientationRows (KnotEnd.braid b).diagram h : Matrix Bool (Basis b 0) ℚ).mulVecLin =
      orientationEvaluation b := by
  let rows : Matrix Bool (Basis b 0) ℚ := LeeMovieRank.orientationRows (KnotEnd.braid b).diagram h
  change rows.mulVecLin = _
  apply (Pi.basisFun ℚ (Basis b 0)).ext
  intro a
  funext o
  rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  rcases a with ⟨⟨s, l⟩, ha⟩
  change (if s = vertical b then LeeMovieRank.character o (fun k => l (circleOf s (⟨0,h⟩,k))) else 0) =
    ∑ z : Circle (vertical b) → Bool, character (orientationColor b o) z *
      ((Pi.single (⟨⟨s,l⟩,ha⟩ : Basis b 0) 1 : Chain b 0) (orientedBasis b z))
  by_cases hs : s = vertical b
  · subst s
    have hi (z : Circle (vertical b) → Bool) : orientedBasis b z = ⟨⟨vertical b, l⟩, ha⟩ ↔ z = l := by
      simp [orientedBasis]
    simp [Pi.single_apply, hi, character_at_strands]
  · have hi (z : Circle (vertical b) → Bool) : orientedBasis b z ≠ ⟨⟨s,l⟩,ha⟩ :=
      fun he => hs (congrArg (fun a : Basis b 0 => a.val.1) he.symm)
    simp [hs, hi]

/-- The two movie ranks at a knot endpoint recover respectively the dimension
and codimension of the filtration-one subspace of the frozen complex. -/
theorem knot_endpoint_ranks :
    LeeMovieRank.rank (KnotEnd.braid b).diagram false 1 = finrank ℚ (filteredHomology b) ∧
    LeeMovieRank.rank (KnotEnd.braid b).diagram true 0 = finrank ℚ (homology b ⧸ filteredHomology b) := by
  have h : 0 < b.word.length := List.length_pos_iff.mpr b.nonempty
  have h' : 0 < (KnotEnd.braid b).diagram.word.length := h
  have hd := Piccirillo.leeKnotHomologyDimension b
  have he := movie_rows b h
  delta LeeMovieRank.rank
  simp only [dite_eq_left h']
  delta LeeMovieRank.filteredRank
  constructor
  · let rows : Matrix Bool (Basis b 0) ℚ := LeeMovieRank.orientationRows (KnotEnd.braid b).diagram h
    change finrank ℚ ((cycles b ⊓ highSpace b).map rows.mulVecLin) = _
    have hr : (cycles b ⊓ highSpace b).map rows.mulVecLin =
        (filteredHomology b).map (homologyCoordinates b) := by
      rw [show rows.mulVecLin = orientationEvaluation b from he, inf_comm, coordinates_high]
    refine (congrArg (fun S : Submodule ℚ (Bool → ℚ) => finrank ℚ S) hr).trans ?_
    exact (Submodule.equivMapOfInjective _ (orientationEquiv b hd).injective (filteredHomology b)).finrank_eq.symm
  · let LowDual := {a : Basis b 0 // -quantumDegree a.val < 0}
    let P := LinearMap.funLeft ℚ ℚ (Subtype.val : LowDual → Basis b 0)
    have hz : ((inMatrix b).transpose.mulVecLin.ker ⊓ P.ker) = lowCocycles b := by
      ext v
      rw [mem_lowCocycles]
      apply and_congr
      · change (fun a : Basis b (-1) => ∑ z : Basis b 0, coefficient a.val z.val * v z) = 0 ↔ _
        exact funext_iff
      · change (fun a : LowDual => v a.val) = 0 ↔ _
        constructor
        · intro hh z hz
          exact congrFun hh (⟨z, by omega⟩ : LowDual)
        · intro hv
          funext ⟨z,hz⟩
          exact hv z (by omega)
    let rows : Matrix Bool (Basis b 0) ℚ := LeeMovieRank.orientationRows (KnotEnd.braid b).diagram h
    change finrank ℚ (((inMatrix b).transpose.mulVecLin.ker ⊓ P.ker).map rows.mulVecLin) = _
    have hr : ((inMatrix b).transpose.mulVecLin.ker ⊓ P.ker).map rows.mulVecLin =
        (lowCocycles b).map (orientationEvaluation b) := by
      rw [show rows.mulVecLin = orientationEvaluation b from he, hz]
    refine (congrArg (fun S : Submodule ℚ (Bool → ℚ) => finrank ℚ S) hr).trans ?_
    exact finrank_evaluation_lowCocycles b (Piccirillo.leeBoundariesAreCycles b) hd

end

end Submission.Obl.Piccirillo__leeFusionRetraction
