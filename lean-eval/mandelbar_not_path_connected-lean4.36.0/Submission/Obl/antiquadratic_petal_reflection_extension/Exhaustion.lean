import Submission.Port.RealIrreducible
import Submission.Obl.antiquadratic_petal_reflection_extension.Lift

-- v4.36 port: noncomputable section
noncomputable section


open Complex Set Metric Filter Topology
open scoped ComplexConjugate

namespace Submission.Obl.antiquadratic_petal_reflection_extension

def domains (U : Set ℂ) (T : ℂ → ℂ) (P : Set ℂ) : ℕ → Set ℂ
  | 0 => P
  | n + 1 => U ∩ T ⁻¹' domains U T P n

lemma mem_domains_iff {U P : Set ℂ} {T : ℂ → ℂ} (hT : MapsTo T U U)
    (n : ℕ) {w : ℂ} (hw : w ∈ U) :
    w ∈ domains U T P n ↔ T^[n] w ∈ P := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change (w ∈ U ∧ T w ∈ domains U T P n) ↔ _
    rw [and_iff_right hw, ih (hT hw), Function.iterate_succ_apply]

noncomputable def petalSequence {U P : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    (C : Cover U T v) (hTv : T v ≠ v) (p : Petal (U := U) T v P) :
    (n : ℕ) → Petal (U := U) T v (domains U T P n)
  | 0 => p
  | n + 1 => (lift_petal C hTv (petalSequence C hTv p n)).choose

lemma petalSequence_agrees {U P : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    (C : Cover U T v) (hTv : T v ≠ v) (p : Petal (U := U) T v P) (n : ℕ) :
    EqOn (petalSequence C hTv p (n + 1)).chart.reflection
      (petalSequence C hTv p n).chart.reflection (domains U T P n) :=
  (lift_petal C hTv (petalSequence C hTv p n)).choose_spec

lemma extension_of_absorption {U P : Set ℂ} {T : ℂ → ℂ} {v : ℂ}
    (C : Cover U T v) (hTv : T v ≠ v) (p : Petal (U := U) T v P)
    (habs : ∀ w ∈ U, ∃ n : ℕ, T^[n] w ∈ P) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H U ∧ MapsTo (fun w => conj (H w)) U U ∧
      ∀ w ∈ P, H w = conj (p.chart.reflection w) := by
  classical
  let d := domains U T P
  let pseq := petalSequence C hTv p
  have hmono : Monotone d := by
    apply monotone_nat_of_le_succ
    intro n w hw
    exact ⟨(pseq n).subset hw, (pseq n).maps hw⟩
  have hcompat : ∀ {n m : ℕ}, n ≤ m →
      EqOn (pseq m).chart.reflection (pseq n).chart.reflection (d n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      intro w hw
      exact (petalSequence_agrees C hTv p m (hmono hnm hw)).trans (ih hw)
  have hagree : ∀ (n m : ℕ) (w : ℂ), w ∈ d n → w ∈ d m →
      (pseq n).chart.reflection w = (pseq m).chart.reflection w := by
    intro n m w hn hm
    rcases le_total n m with h | h
    · exact (hcompat h hn).symm
    · exact hcompat h hm
  have hcover : ∀ w ∈ U, ∃ n, w ∈ d n := by
    intro w hw
    obtain ⟨n, hn⟩ := habs w hw
    exact ⟨n, (mem_domains_iff C.maps n hw).mpr hn⟩
  let H : ℂ → ℂ := fun w => if hw : w ∈ U then
    conj ((pseq (hcover w hw).choose).chart.reflection w) else 0
  have hH : ∀ n w, w ∈ d n → H w = conj ((pseq n).chart.reflection w) := by
    intro n w hw
    have hwU := (pseq n).subset hw
    dsimp [H]
    rw [dite_eq_left hwU]
    exact congrArg conj (hagree _ n w (hcover w hwU).choose_spec hw)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨n, hn⟩ := hcover w hw
    apply ((pseq n).chart.reflection_analytic w hn).congr
    filter_upwards [(pseq n).chart.open_source.eventually_mem hn] with z hz
    exact (hH n z hz).symm
  · intro w hw
    obtain ⟨n, hn⟩ := hcover w hw
    change conj (H w) ∈ U
    rw [hH n w hn, conj_conj]
    exact (pseq n).subset ((pseq n).chart.reflection_maps hn)
  · intro w hw
    exact hH 0 w hw

end Submission.Obl.antiquadratic_petal_reflection_extension
