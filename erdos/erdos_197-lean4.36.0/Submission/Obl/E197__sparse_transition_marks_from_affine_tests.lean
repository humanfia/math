import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.WideBandCells
import Submission.Lib.WideBandAnchorPaths
import Submission.Obl.E197__sparse_transition_marks_from_affine_tests.Reflection

open Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells Submission.Lib.WideBandAnchorPaths

namespace Submission.Obl.E197__sparse_transition_marks_from_affine_tests

noncomputable section
namespace Tests

variable (X : Tests)

/-- Restrict every endpoint to the centre residue, so its two reference
residues reflect to one another about that endpoint. -/
def centres (D : Cells) (t : Site) : Set (ZMod D.modulus) := {(D.centre t : ZMod D.modulus)}

def formWord (i s v : ℤ) : Bool := colour X.e (X.D.form s v i)

theorem certifies_test (t : AnchorTest X.e X.D (centres X.D)) :
    X.Certifies 8 (fun _ i => t.Passes (X.formWord i)) := by
  have h := X.reflection_flip t.edge t.levels.1 t.levels.2 t.src_mem t.dst_mem
    rfl (by ring : 2*t.x - t.y + t.y = t.x + t.x) t.pos t.anchor_col
  exact h.map fun _ _ flip ⟨hx, hy⟩ => (Bool.eq_not_iff.mp (flip hx)) hy

theorem certifies_tests (ts : List (AnchorTest X.e X.D (centres X.D))) :
    X.Certifies (8 * ts.length) (fun _ i => ∀ t ∈ ts, t.Passes (X.formWord i)) := by
  induction ts with
  | nil =>
    exact Certifies.of_forall (by simp)
  | cons t ts ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (8 * ts.length)]
    apply ((X.certifies_test t).and ih).map
    intro j i h a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact h.2 _ ha

theorem formWord_shift (d i : ℤ) :
    X.formWord i 1 (X.D.centre .base + X.D.modulus*d) = X.word (i+d) := by
  unfold formWord word Cells.word Cells.form
  congr 1
  ring

/-- The forward and backward translations mark the left and right ends of
changes with the same error bound, including changes next to a boundary. -/
theorem eventually_shift_errors (d : ℤ) :
    ∀ᶠ j in atTop, fraction (X.lo j) (X.hi j) {i | X.word (i+d) ≠ X.word i} ≤ X.ε := by
  have hm : ((X.D.centre .base + X.D.modulus*d : ℤ) : ZMod X.D.modulus) ∈ X.D.residues .base := by
    simpa using X.D.centre_mem .base
  have h := X.colours 1 _ .base (Or.inl ⟨rfl, rfl⟩) hm
  simpa only [lo, hi, ← formWord_shift, formWord, OfNat.one_ne_ofNat, ite_false, word] using h

theorem sparse_of_adjacent {k : ℕ} {τ : ℝ} (hp : X.Certifies k (fun _ i => X.word i = X.word (i+1)))
    (hsize : k * X.ε + 2 * X.ε ≤ τ) : X.D.SparseMarks X.e X.N X.L X.U τ := by
  filter_upwards [X.eventually_lo_lt_hi, hp, X.eventually_shift_errors 1,
    X.eventually_shift_errors (-1)] with j hlt hj hleft hright
  obtain ⟨E, hE, hc⟩ := hj
  let A := {i : ℤ | X.word (i+1) ≠ X.word i}
  let B := {i : ℤ | X.word (i+(-1)) ≠ X.word i}
  refine ⟨hlt, E ∪ (A ∪ B), ?_, ?_⟩
  · intro i hlo hhi changeAt
    change i+1 < X.hi j at hhi
    refine ⟨Or.inr (Or.inl changeAt.symm), Or.inr (Or.inr ?_), ?_⟩
    · change X.word (i+1+(-1)) ≠ X.word (i+1)
      simpa using changeAt
    · rintro ⟨p₀, p₁⟩
      apply changeAt (hc i ⟨hlo, by omega⟩ ?_)
      intro c
      apply pair_of_subset subset_union_left
      cases c
      · exact p₀
      · exact p₁
  · change fraction (X.lo j) (X.hi j) (E ∪ (A ∪ B)) ≤ τ
    have h₁ := fraction_union_le hlt E (A ∪ B)
    have h₂ := fraction_union_le hlt A B
    change fraction (X.lo j) (X.hi j) A ≤ X.ε at hleft
    change fraction (X.lo j) (X.hi j) B ≤ X.ε at hright
    linarith

end Tests
end
end Submission.Obl.E197__sparse_transition_marks_from_affine_tests

open Submission.Obl.E197__sparse_transition_marks_from_affine_tests

theorem Submission.E197.sparse_transition_marks_from_affine_tests : ∀ (e : Bool → ℕ → ℕ) (N : ℕ → ℝ), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.WideBandCells.UniformAnchorOrder e → (∀ j, 0 < N j) → Filter.Tendsto N Filter.atTop Filter.atTop → ∀ (L U : ℝ), 0 < L → L < U → ∀ τ : ℝ, 0 < τ → ∃ ε : ℝ, 0 < ε ∧ ∀ D : Submission.Lib.WideBandCells.Cells, Submission.Lib.WideBandCells.Cells.RankErrors D e N L U ε → Submission.Lib.WideBandCells.Cells.ColourErrors D e N L U ε → Submission.Lib.WideBandCells.Cells.SparseMarks D e N L U τ := by
  intro e N he ho hpos hN L U hL hU τ hτ
  obtain ⟨K, paths⟩ := uniform_base_comparisons ho
  let ε := τ / (8 * (K : ℝ) + 2)
  have hε : 0 < ε := div_pos hτ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro D hr hc
  let X : Tests := ⟨e, N, D, L, U, ε, he, hpos, hN, hL, hU, hε, hr, hc⟩
  let a := D.centre .base
  have hnext : ((a + D.modulus * (1 : ℤ) : ℤ) : ZMod D.modulus) ∈ Tests.centres D .base := by
    simp [Tests.centres, a]
  obtain ⟨ts, hn, force⟩ := paths D (Tests.centres D) (fun _ => rfl) a _
    (show (a : ZMod D.modulus) ∈ Tests.centres D .base from rfl) hnext
  apply X.sparse_of_adjacent (k := 8 * K)
  · apply ((X.certifies_tests ts).weaken (Nat.mul_le_mul_left 8 hn)).map
    intro j i passed
    exact (force (X.formWord i) passed).trans (X.formWord_shift 1 i)
  · change ((8 * K : ℕ) : ℝ) * ε + 2 * ε ≤ τ
    push_cast
    rw [← add_mul]
    apply le_of_eq
    dsimp only [ε]
    field_simp
