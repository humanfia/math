import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.Repelling
import Submission.Obl.parabolic_characteristic_component_properties.Bounded

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The filled Julia set, expressed using the bounded-orbit predicate in the obligation. -/
def filledSet (c : ℂ) : Set ℂ :=
  {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

lemma mem_filledSet_step_iff (c w : ℂ) : Tantibar c w ∈ filledSet c ↔ w ∈ filledSet c := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨max ‖w‖ M, ?_⟩
    intro n
    cases n with
    | zero => simpa using le_max_left ‖w‖ M
    | succ n => exact (hM n).trans (le_max_right _ _)
  · rintro ⟨M, hM⟩
    exact ⟨M, fun n => hM (n + 1)⟩

lemma mem_filledSet_iterate_iff (c w : ℂ) (n : ℕ) :
    (Tantibar c)^[n] w ∈ filledSet c ↔ w ∈ filledSet c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', mem_filledSet_step_iff, ih]

lemma norm_lt_of_mem_filledSet {c w : ℂ} (hw : w ∈ filledSet c) : ‖w‖ < ‖c‖ + 2 := by
  by_contra hn
  have hn' : ‖c‖ + 2 ≤ ‖w‖ := le_of_not_gt hn
  obtain ⟨M, hM⟩ := hw
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have he := parabolic_characteristic_component_properties.linear_escape hn' n
  have hb := hM n
  linarith [norm_nonneg w]

lemma isBounded_filledSet (c : ℂ) : Bornology.IsBounded (filledSet c) := by
  exact isBounded_iff_forall_norm_le.mpr
    ⟨‖c‖ + 2, fun w hw => (norm_lt_of_mem_filledSet hw).le⟩

lemma mem_filledSet_iff (c w : ℂ) :
    w ∈ filledSet c ↔ ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2 := by
  constructor
  · intro hw n
    exact (norm_lt_of_mem_filledSet ((mem_filledSet_iterate_iff c w n).mpr hw)).le
  · exact fun h => ⟨‖c‖ + 2, h⟩

lemma isClosed_filledSet (c : ℂ) : IsClosed (filledSet c) := by
  have he : filledSet c = ⋂ n : ℕ, {w | ‖(Tantibar c)^[n] w‖ ≤ ‖c‖ + 2} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq, mem_filledSet_iff]
  rw [he]
  exact isClosed_iInter fun n => isClosed_le
    ((parabolic_characteristic_component_properties.continuous_tantibar c).iterate n).norm
    continuous_const

/-- The integer-saturated escaping set in the frozen conclusion. -/
def escapingCoordinates (c : ℂ) (ψ : ℂ → ℂ) (R : ℝ) : Set ℂ :=
  {w | ∃ n : ℕ, (w - (n : ℂ)).re < -R ∧ ψ (w - (n : ℂ)) ∉ filledSet c}

lemma RepellingData.extension_mem_filled_iff {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) {w : ℂ} {n : ℕ}
    (hw : (w - (n : ℂ)).re < -R) :
    repellingExtension c ψ R w ∈ filledSet c ↔ ψ (w - (n : ℂ)) ∈ filledSet c := by
  have he := h.extension_add_nat (w - (n : ℂ)) n
  rw [sub_add_cancel, h.extension_eq hw] at he
  rw [he, mem_filledSet_iterate_iff]

lemma RepellingData.escapingCoordinates_eq_preimage {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) :
    escapingCoordinates c ψ R = repellingExtension c ψ R ⁻¹' (filledSet c)ᶜ := by
  ext w
  constructor
  · rintro ⟨n, hn, he⟩
    exact fun hh => he ((h.extension_mem_filled_iff hn).mp hh)
  · intro hw
    obtain ⟨n, hn⟩ := exists_nat_gt (w.re + R)
    have hm : (w - (n : ℂ)).re < -R := by
      simp only [Complex.sub_re, Complex.natCast_re]
      linarith
    exact ⟨n, hm, fun hh => hw ((h.extension_mem_filled_iff hm).mpr hh)⟩

lemma RepellingData.escapingCoordinates_open {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) : IsOpen (escapingCoordinates c ψ R) := by
  rw [h.escapingCoordinates_eq_preimage]
  exact (isClosed_filledSet c).isOpen_compl.preimage h.extension_differentiable.continuous

lemma RepellingData.escapingCoordinates_nonempty {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) : (escapingCoordinates c ψ R).Nonempty := by
  by_contra hn
  have hr : Set.range (repellingExtension c ψ R) ⊆ filledSet c := by
    rintro _ ⟨w, rfl⟩
    by_contra hw
    exact hn ⟨w, h.escapingCoordinates_eq_preimage.symm ▸ hw⟩
  obtain ⟨v, hv⟩ := h.extension_differentiable.exists_eq_const_of_bounded
    ((isBounded_filledSet c).subset hr)
  exact h.extension_not_constant v hv

lemma RepellingData.mem_escapingCoordinates_add_nat_iff {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) (n : ℕ) :
    w + (n : ℂ) ∈ escapingCoordinates c ψ R ↔ w ∈ escapingCoordinates c ψ R := by
  rw [h.escapingCoordinates_eq_preimage]
  change repellingExtension c ψ R (w + (n : ℂ)) ∉ filledSet c ↔
    repellingExtension c ψ R w ∉ filledSet c
  rw [h.extension_add_nat, mem_filledSet_iterate_iff]

lemma RepellingData.mem_escapingCoordinates_sub_nat_iff {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) (n : ℕ) :
    w - (n : ℂ) ∈ escapingCoordinates c ψ R ↔ w ∈ escapingCoordinates c ψ R := by
  simpa only [sub_add_cancel] using
    (h.mem_escapingCoordinates_add_nat_iff (w - (n : ℂ)) n).symm

lemma RepellingData.mem_escapingCoordinates_add_int_iff {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) (k : ℤ) :
    w + (k : ℂ) ∈ escapingCoordinates c ψ R ↔ w ∈ escapingCoordinates c ψ R := by
  cases k with
  | ofNat n => exact h.mem_escapingCoordinates_add_nat_iff w n
  | negSucc n =>
      simpa only [Int.cast_negSucc, sub_eq_add_neg] using
        h.mem_escapingCoordinates_sub_nat_iff w (n + 1)

lemma RepellingData.mem_escapingCoordinates_half_iff {c : ℂ} {ψ : ℂ → ℂ} {R : ℝ}
    (h : RepellingData c ψ R) (w : ℂ) :
    conj w + 1 / 2 ∈ escapingCoordinates c ψ R ↔ w ∈ escapingCoordinates c ψ R := by
  rw [h.escapingCoordinates_eq_preimage]
  change repellingExtension c ψ R (conj w + 1 / 2) ∉ filledSet c ↔
    repellingExtension c ψ R w ∉ filledSet c
  rw [h.extension_half, mem_filledSet_iterate_iff]

end Submission.Obl.root_characteristic_loop_common_access
