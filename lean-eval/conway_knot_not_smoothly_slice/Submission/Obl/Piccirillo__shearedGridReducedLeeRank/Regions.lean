import Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Quantum

namespace Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Regions

open Submission.Lib BraidLee
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain (diagram)
open scoped Classical
noncomputable section

local instance {b : KnotBraid} (s : Resolution b) : Fintype (Circle s) := Fintype.ofFinite _

abbrev Cell (b : KnotBraid) (S : Set (Resolution b)) (h : ℤ) :=
  {a : LeeMovieRank.Enhancement (diagram b) //
    a.1 ∈ S ∧ LeeMovieRank.homDegree a = h ∧ LeeMovieRank.quantumDegree a = topDegree b}

def diff (b : KnotBraid) (S : Set (Resolution b)) (h : ℤ)
    (x : Cell b S h → ℚ) (z : Cell b S (h + 1)) : ℚ :=
  letI := Fintype.ofFinite (Cell b S h)
  ∑ a : Cell b S h, LeeMovieRank.coefficient a.val z.val * x a

private theorem sum_on_support {I : Type*} [Fintype I] (p : I → Prop) [Fintype (Subtype p)]
    (f : I → ℚ) (hf : ∀ i, f i ≠ 0 → p i) : ∑ i : Subtype p, f i.val = ∑ i, f i := by
  classical
  let s := Finset.univ.filter p
  rw [← Finset.sum_subtype s (fun _ => by simp [s]) f]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  exact of_not_not fun hn => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf i hn⟩)

variable {b : KnotBraid}

/-- Restriction commutes with the differential at a target if every contributing
source lies in the region. Both sides here are in one quantum grading. -/
private theorem restrict_diff (S : Set (Resolution b)) (h : ℤ) (x : Enhancement b → ℚ)
    (grade : ∀ a, x a ≠ 0 → TopBidegree b h a)
    (z : Cell b S (h + 1))
    (region : ∀ a, x a ≠ 0 → coefficient a z.val ≠ 0 → a.1 ∈ S) :
    diff b S h (fun a => x a.val) z = (Quantum.D b).mulVec x z.val := by
  let cellF : Fintype (Cell b S h) := Fintype.ofFinite _
  change (∑ a : Cell b S h, coefficient a.val z.val * x a.val) =
    ∑ a : Enhancement b, Quantum.D b z.val a * x a
  calc
    _ = ∑ a : Cell b S h, Quantum.D b z.val a.val * x a.val := by
      apply Finset.sum_congr rfl
      intro a _
      have hq : @quantumDegree b z.val = @quantumDegree b a.val := z.property.2.2.trans a.property.2.2.symm
      rw [Quantum.entry (b := b) a.val z.val, ite_eq_left hq]
    _ = _ := by
      refine @sum_on_support (Enhancement b) _ (fun a => a.1 ∈ S ∧ TopBidegree b h a)
        cellF (fun a => Quantum.D b z.val a * x a) ?_
      intro a ha
      obtain ⟨hd, hx⟩ := mul_ne_zero_iff.mp ha
      refine ⟨region a hx ?_, grade a hx⟩
      intro hc
      exact hd (by simp [Quantum.entry (b := b) a z.val,hc])

/-- Lift the filling from the lower quotient. Removing its full boundary
leaves a representative in the upper subcomplex with the same unit value. -/
theorem rank_of_cut (L : Set (Resolution b))
    (lower_closed : ∀ a z : Enhancement b, z.1 ∈ L → coefficient a z ≠ 0 → a.1 ∈ L)
    (unit_upper : (allUnit b).1 ∉ L)
    (fill : ∀ x : Cell b L 0 → ℚ, diff b L 0 x = 0 →
      ∃ y : Cell b L (-1) → ℚ, diff b L (-1) y = x)
    (kill : ∀ x : Cell b Lᶜ 0 → ℚ, diff b Lᶜ 0 x = 0 →
      ∀ a : Cell b Lᶜ 0, a.val = allUnit b → x a = 0) :
    0 < LeeMovieRank.rank (diagram b) true (4 - topDegree b) := by
  apply rank_of_unit_vanishes
  intro x hx
  obtain ⟨v,hvg,hvc,hvx⟩ := Quantum.homogeneous_cycle x hx
  let lo (a : Cell b L 0) := v a.val
  have hc : diff b L 0 lo = 0 := by
    funext z
    exact (restrict_diff L 0 v hvg z (fun a _ hn => lower_closed a z.val z.property.1 hn)).trans
      (congrFun hvc z.val)
  obtain ⟨y,hy⟩ := fill lo hc
  let t (a : Enhancement b) : ℚ :=
    if ha : a.1 ∈ L ∧ TopBidegree b (-1) a then y ⟨a,ha⟩ else 0
  have ht (a : Enhancement b) (hn : t a ≠ 0) : a.1 ∈ L ∧ TopBidegree b (-1) a :=
    of_not_not fun ha => hn (dite_eq_right ha)
  have htres : (fun a : Cell b L (-1) => t a.val) = y := by
    funext a
    exact dite_eq_left a.property
  have hd (z : Cell b L 0) : (Quantum.D b).mulVec t z.val = v z.val := by
    have eq := restrict_diff L (-1) t (fun a ha => (ht a ha).2) z (fun a ha _ => (ht a ha).1)
    rw [htres, hy] at eq
    exact eq.symm
  let w := v - (Quantum.D b).mulVec t
  have hwg (a : Enhancement b) (hn : w a ≠ 0) : TopBidegree b 0 a := by
    by_cases ha : v a = 0
    · exact Quantum.image_grade (-1) t (fun z hz => (ht z hz).2) a
        (fun h => hn (by simp [w, ha, h]))
    · exact hvg a ha
  have hwu (a : Enhancement b) (hn : w a ≠ 0) : a.1 ∈ Lᶜ := by
    intro ha
    have e := hd ⟨a,ha,hwg a hn⟩
    exact hn (sub_eq_zero.mpr e.symm)
  have hwc : (Quantum.D b).mulVec w = 0 := by
    change (Quantum.D b).mulVec (v - (Quantum.D b).mulVec t) = 0
    rw [Matrix.mulVec_sub,hvc,Matrix.mulVec_mulVec,ordinary_square b ℚ,Matrix.zero_mulVec,sub_zero]
  have hupp : diff b Lᶜ 0 (fun a => w a.val) = 0 := by
    funext z
    exact (restrict_diff Lᶜ 0 w hwg z (fun a ha _ => hwu a ha)).trans (congrFun hwc z.val)
  let u : Cell b Lᶜ 0 := ⟨allUnit b,unit_upper,Quantum.unit_grade b⟩
  have hu := kill _ hupp u rfl
  change v (allUnit b) - (Quantum.D b).mulVec t (allUnit b) = 0 at hu
  rwa [Quantum.unit_boundary,sub_zero,hvx _ (Quantum.unit_grade b)] at hu

end
end Submission.Obl.Piccirillo__shearedGridReducedLeeRank.Regions
