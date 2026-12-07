import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.LeeExtremal
import Submission.Lib.LeeMovieRank
import Submission.Lib.RibbonPresentation
import Submission.Lib.SparseLeePairing
import Submission.Obl.Piccirillo__extremalChainOfPositiveRank.Rational
import Submission.Obl.Piccirillo__sparsePairingOfExtremalChain.Pairing

namespace Submission.Obl.Piccirillo__extremalChainOfPositiveRank

open Submission.Lib BraidLee SparseLeePairing LeeExtremal
open Submission.Obl.Piccirillo__leeHomologyOfSparsePairing (key supportTest)
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain
open scoped Classical

noncomputable section

local instance entryFintype (b : KnotBraid) : Fintype (Enhancement b) := Fintype.ofFinite _

variable {b : KnotBraid}

/-- List the nonzero coordinates after multiplying the rational vector by one
common denominator. Evaluation against any row scales by that same factor. -/
theorem integerEntries (x : Enhancement b → ℚ) :
    ∃ (v : Entries b) (c : ℚ), c ≠ 0 ∧ (∀ t ∈ v, x t.1 ≠ 0) ∧
      ∀ f : Enhancement b → ℚ, evaluate v f = c * ∑ a, f a * x a := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  have hnum (a : Enhancement b) : ∃ n : ℤ, (n : ℚ) = (d.val : ℚ) * x a := by
    obtain ⟨n, hn⟩ := hd a
    exact ⟨n, by simpa only [Algebra.smul_def, eq_intCast] using hn⟩
  choose n hn using hnum
  let s := Finset.univ.filter fun a => x a ≠ 0
  let v : Entries b := s.toList.map fun a => (a, n a)
  refine ⟨v, (d.val : ℚ), ?_, ?_, ?_⟩
  · exact_mod_cast nonZeroDivisors.ne_zero d.property
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp ha)).2
  · intro f
    simp only [evaluate, v, List.map_map, Function.comp_def, Finset.sum_map_toList,
      s, Finset.sum_filter, Finset.mul_sum, hn]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : x a = 0 <;> simp [ha, mul_assoc, mul_comm (x a) (f a)]

/-- Multiplication by the product of the two character signs interchanges the two
readouts. It leaves all keys in place, so the homogeneous-row implication from
the sparse pairing theorem can also be used in the opposite direction. -/
private theorem first_detected {v : Entries b} {r : ℤ}
    (hres : ∀ t ∈ v, degree b (key t.1) % 4 = r) (o : Bool)
    (ho : evaluate v (orientationRow b o) ≠ 0) : evaluate v (orientationRow b false) ≠ 0 := by
  cases o with
  | false => exact ho
  | true =>
    let sign (a : Enhancement b) := readKey b false (key a) * readKey b true (key a)
    have swap (a : Enhancement b) (o : Bool) :
        (sign a : ℚ) * orientationRow b o a = orientationRow b (!o) a := by
      rw [← read_key, ← read_key, ← Int.cast_mul, Int.cast_inj]
      cases o <;> simp only [sign, Bool.not_true, Bool.not_false, readKey, character] <;>
        split_ifs <;> norm_num
    let w : Entries b := v.map fun t => (t.1, t.2 * sign t.1)
    have eval_swap (o : Bool) : evaluate w (orientationRow b o) =
        evaluate v (orientationRow b (!o)) := by
      simp only [evaluate, w, List.map_map, Function.comp_def, Int.cast_mul, mul_assoc, swap]
    have hw : ∀ t ∈ w, degree b (key t.1) % 4 = r := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact hres u hu
    have hpos : evaluate w (orientationRow b false) ≠ 0 := (eval_swap false).symm ▸ ho
    exact (eval_swap true) ▸ opposite_nonzero hw hpos

private theorem check_of_detected (dual : Bool) {v : Entries b} {r : ℤ}
    (hs : ∀ t ∈ v, homDegree t.1 = 0 ∧
      (3 ≤ if dual then -quantumDegree t.1 else quantumDegree t.1) ∧ quantumDegree t.1 % 4 = r)
    (hc : Closed v dual) (o : Bool) (ho : evaluate v (orientationRow b o) ≠ 0) :
    LeeExtremal.check b dual (encode v) = true := by
  have hres (t) (ht : t ∈ v) : degree b (key t.1) % 4 = r := by
    rw [degree_key (hs t ht).1]
    exact (hs t ht).2.2
  have he : evaluation b (encode v) ≠ 0 := by
    intro h
    apply first_detected hres o ho
    rw [← evaluation_encode, h, Int.cast_zero]
  have supported : Supported v dual dual := by
    intro t ht
    obtain ⟨hh, hq, _⟩ := hs t ht
    refine ⟨hh, ?_⟩
    cases dual <;> simp [supportTest] at hq ⊢ <;> omega
  have hcheck := (checkChain_encode (layouts_covers b (encode v)) dual dual).mpr ⟨supported, hc⟩
  have hdeg (e : Key × ℤ) (he : e ∈ encode v) : degree b e.1 % 4 = r ∧
      (3 ≤ if dual then -degree b e.1 else degree b e.1) := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact ⟨hres t ht, by simpa only [degree_key (hs t ht).1] using (hs t ht).2.1⟩
  cases hv : encode v with
  | nil =>
    rw [hv] at he
    exact (he rfl).elim
  | cons e es =>
    obtain ⟨k,n⟩ := e
    rw [hv] at he hcheck hdeg
    simp only [LeeExtremal.check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq]
    refine ⟨⟨?_, he⟩, hcheck⟩
    intro t ht
    exact ⟨(hdeg t ht).1.trans (hdeg _ List.mem_cons_self).1.symm, (hdeg t ht).2⟩

end
end Submission.Obl.Piccirillo__extremalChainOfPositiveRank

open Submission.Obl.Piccirillo__extremalChainOfPositiveRank
open Submission.Obl.Piccirillo__sparsePairingOfExtremalChain

theorem Submission.Piccirillo.extremalChainOfPositiveRank : ∀ (b : Submission.Lib.BraidLee.KnotBraid) (dual : Bool), 0 < Submission.Lib.LeeMovieRank.rank (Submission.Lib.RibbonPresentation.Diagram.mk b.strands b.word) dual 3 → ∃ v : Submission.Lib.SparseLeePairing.Chain, Submission.Lib.LeeExtremal.check b dual v = true := by
  intro b dual h
  obtain ⟨x, o, r, hs, hc, ho⟩ := homogeneousWitness dual 3 h
  obtain ⟨v, c, hn, hv, he⟩ := integerEntries x
  refine ⟨encode v, check_of_detected dual (r := r) (fun t ht => hs t.1 (hv t ht)) ?_ o ?_⟩
  · intro z
    rw [he, hc z, mul_zero]
  · rw [he]
    exact mul_ne_zero hn ho
