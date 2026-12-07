import Submission.Lib.WideBandCells

namespace Submission.Obl.E197__sparse_transition_marks_from_affine_tests

open Filter Set
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

noncomputable section

/-- A fixed family of tests, after the tolerance and the cells have been chosen. -/
structure Tests where
  e : Bool → ℕ → ℕ
  N : ℕ → ℝ
  D : Cells
  L : ℝ
  U : ℝ
  ε : ℝ
  avoiding : AvoidingPartition e
  scale_pos : ∀ j, 0 < N j
  scale_tendsto : Tendsto N atTop atTop
  lower_pos : 0 < L
  lower_lt_upper : L < U
  tolerance_pos : 0 < ε
  ranks : D.RankErrors e N L U ε
  colours : D.ColourErrors e N L U ε

namespace Tests

variable (X : Tests)

def lo (j : ℕ) : ℤ := cut X.L (X.N j / X.D.modulus)
def hi (j : ℕ) : ℤ := cut X.U (X.N j / X.D.modulus)

abbrev word := X.D.word X.e

theorem divided_tendsto : Tendsto (fun j => X.N j / (X.D.modulus : ℝ)) atTop atTop :=
  X.scale_tendsto.atTop_div_const (by exact_mod_cast X.D.positive)

theorem eventually_lo_lt_hi : ∀ᶠ j in atTop, X.lo j < X.hi j := by
  have h := (X.divided_tendsto.const_mul_atTop (sub_pos.mpr X.lower_lt_upper)).eventually_ge_atTop 1
  filter_upwards [h] with j hj
  apply Int.lt_ceil.mpr
  have hl := Int.ceil_lt_add_one (X.L * (X.N j / X.D.modulus))
  change 1 ≤ (X.U - X.L) * (X.N j / X.D.modulus) at hj
  unfold lo cut
  linarith only [hl, hj]

theorem eventually_form_gt (s v b : ℤ) (hs : 0 < s) :
    ∀ᶠ j in atTop, ∀ i ∈ Ico (X.lo j) (X.hi j), b < X.D.form s v i := by
  have hl : Tendsto X.lo atTop atTop := tendsto_ceil_atTop.comp
    (X.divided_tendsto.const_mul_atTop X.lower_pos)
  filter_upwards [hl.eventually_ge_atTop (max 0 (b-v+1))] with j hj i hi
  have h0 : 0 ≤ i := (le_max_left _ _).trans (hj.trans hi.1)
  have h1 : b-v+1 ≤ i := (le_max_right _ _).trans (hj.trans hi.1)
  have hm : 0 < (X.D.modulus : ℤ) := by exact_mod_cast X.D.positive
  have hsm : 1 ≤ s * X.D.modulus := mul_pos hs hm
  have hle := mul_le_mul_of_nonneg_right hsm h0
  unfold Cells.form
  linarith

theorem fraction_union_le {lo hi : ℤ} (hlt : lo < hi) (E F : Set ℤ) :
    fraction lo hi (E ∪ F) ≤ fraction lo hi E + fraction lo hi F := by
  classical
  unfold fraction
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast (sub_nonneg.mpr hlt.le))
  unfold intervalCount
  push_cast
  simp only [mem_union, Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

theorem pair_of_subset {w : ℤ → Bool} {E F : Set ℤ} {a b i : ℤ} {c : Bool}
    (h : E ⊆ F) (p : HasRefPair w F a b i c) : HasRefPair w E a b i c := by
  obtain ⟨l, hl, hf, hnl, hnf, hc, hc'⟩ := p
  exact ⟨l, hl, hf, fun x => hnl (h x), fun x => hnf (h x), hc, hc'⟩

/-- Outside marks of the stated total fraction, clean reference pairs of both
colours at i force P there. The entry i itself is allowed to be marked. -/
def Certifies (k : ℕ) (P : ℕ → ℤ → Prop) : Prop :=
  ∀ᶠ j in atTop, ∃ E : Set ℤ, fraction (X.lo j) (X.hi j) E ≤ k * X.ε ∧
    ∀ i ∈ Ico (X.lo j) (X.hi j),
      (∀ c, HasRefPair X.word E (X.lo j) (X.hi j) i c) → P j i

namespace Certifies

variable {X} {k m : ℕ} {P Q : ℕ → ℤ → Prop}

theorem of_forall (h : ∀ j i, P j i) : X.Certifies 0 P := by
  apply Eventually.of_forall
  intro j
  refine ⟨∅, ?_, fun i _ _ => h j i⟩
  simp [fraction, intervalCount]

theorem map (hp : X.Certifies k P) (f : ∀ j i, P j i → Q j i) : X.Certifies k Q := by
  filter_upwards [hp] with j hj
  obtain ⟨E, hE, h⟩ := hj
  exact ⟨E, hE, fun i hi pairs => f j i (h i hi pairs)⟩

theorem weaken (hp : X.Certifies k P) (hkm : k ≤ m) : X.Certifies m P := by
  filter_upwards [hp] with j hj
  obtain ⟨E, hE, h⟩ := hj
  exact ⟨E, hE.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) X.tolerance_pos.le), h⟩

theorem and (hp : X.Certifies k P) (hq : X.Certifies m Q) :
    X.Certifies (k + m) (fun j i => P j i ∧ Q j i) := by
  filter_upwards [X.eventually_lo_lt_hi, hp, hq] with j hlt hP hQ
  obtain ⟨E, hE, hp'⟩ := hP
  obtain ⟨F, hF, hq'⟩ := hQ
  refine ⟨E ∪ F, ?_, fun i hi pairs => ?_⟩
  · rw [Nat.cast_add, add_mul]
    exact (fraction_union_le hlt E F).trans (add_le_add hE hF)
  · exact ⟨hp' i hi (fun c => pair_of_subset subset_union_left (pairs c)),
      hq' i hi (fun c => pair_of_subset subset_union_right (pairs c))⟩

end Certifies
end Tests
end
end Submission.Obl.E197__sparse_transition_marks_from_affine_tests
