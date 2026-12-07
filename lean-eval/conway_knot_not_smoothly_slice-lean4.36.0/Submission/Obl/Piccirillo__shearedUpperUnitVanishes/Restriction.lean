import Submission.Obl.Piccirillo__leeRankPositiveTripleFront.Differential
import Submission.Obl.Piccirillo__leeRankStabilization.Image

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open scoped Classical

variable {d : Diagram}

/-- The ordinary block on the complement of the double-zero face. -/
def upperCell (i j : Crossing d) (q h : ℤ) : Set (Enhancement d) :=
  {a | ¬ (a.1 i = false ∧ a.1 j = false) ∧ homDegree a = h ∧ quantumDegree a = q}

/-- The marked coordinate vanishes on upper cycles if it is an ordinary row
boundary of the full cube. The primitive can be restricted because a nonzero
edge out of the upper region stays there. -/
theorem upper_of_primitive [Fintype (Enhancement d)] (i j : Crossing d)
    (q : ℤ) (mark : Enhancement d) (f : Enhancement d → ℚ)
    (row : ∀ a ∈ upperCell i j q 0,
      (∑ z, f z * (if quantumDegree z = quantumDegree a then coefficient a z else 0)) =
        if a = mark then 1 else 0)
    (x : upperCell i j q 0 → ℚ)
    (cycle : (fun z : upperCell i j q 1 =>
      ∑ a ∈ @Finset.univ (upperCell i j q 0) (Fintype.ofFinite _),
        coefficient a.val z.val * x a) = 0)
    (u : upperCell i j q 0) (hu : u.val = mark) : x u = 0 := by
  let _ : Fintype (upperCell i j q 0) := Fintype.ofFinite _
  let _ : Fintype (upperCell i j q 1) := Fintype.ofFinite _
  have restricted (a : upperCell i j q 0) :
      (∑ z : upperCell i j q 1, f z.val * coefficient a.val z.val) =
        if a = u then 1 else 0 := by
    have support (z : Enhancement d) (hc : coefficient a.val z ≠ 0)
        (hq : quantumDegree z = quantumDegree a.val) : z ∈ upperCell i j q 1 := by
      refine ⟨?_, ?_, hq.trans a.property.2.2⟩
      · rintro ⟨hi,hj⟩
        have mono := Piccirillo__leeRankPositiveTripleFront.bit_mono hc
        exact a.property.1 ⟨Bool.eq_false_iff.mpr (fun h => by simpa [hi] using mono i h),
          Bool.eq_false_iff.mpr (fun h => by simpa [hj] using mono j h)⟩
      · rw [Piccirillo__leeRankStabilization.edge_degree hc, a.property.2.1, zero_add]
    let term (z : Enhancement d) := f z * (if quantumDegree z = quantumDegree a.val
      then coefficient a.val z else 0)
    have cut : (∑ z, term z) = ∑ z : upperCell i j q 1, f z.val * coefficient a.val z.val := by
      let s := (upperCell i j q 1).toFinset
      calc
        _ = ∑ z ∈ s, term z := (Fintype.sum_subset fun z hn => by
          simp only [s, Set.mem_toFinset]
          by_contra hz
          by_cases hq : quantumDegree z = quantumDegree a.val
          · exact hn (by simp [term, hq, not_ne_iff.mp (fun hc => hz (support z hc hq))])
          · exact hn (by simp [term, hq])).symm
        _ = ∑ z : upperCell i j q 1, term z.val :=
          Finset.sum_subtype s (fun _ => Set.mem_toFinset) term
        _ = _ := Finset.sum_congr rfl fun z _ => by
          simp [term, z.property.2.2.trans a.property.2.2.symm]
    exact cut.symm.trans ((row a.val a.property).trans (by simp only [← hu, Subtype.ext_iff]))
  calc
    x u = ∑ a : upperCell i j q 0, (if a = u then 1 else 0) * x a := by simp
    _ = ∑ a : upperCell i j q 0, (∑ z : upperCell i j q 1, f z.val * coefficient a.val z.val) * x a := by
      simp_rw [restricted]
    _ = ∑ z : upperCell i j q 1, f z.val * ∑ a : upperCell i j q 0, coefficient a.val z.val * x a := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun z _ => by rw [show (∑ a : upperCell i j q 0,
      coefficient a.val z.val * x a) = 0 from congrFun cycle z, mul_zero]

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
