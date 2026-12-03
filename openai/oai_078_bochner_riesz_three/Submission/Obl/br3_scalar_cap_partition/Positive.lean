import Submission.Obl.br3_scalar_cap_partition.Regularize

/-!
Adapted from this LOT tree, obligation o039, session x0144, branch x0144,
commit f1ec706ef363e55b8ed9f6a943d7e70760092cd0, file
Submission/Obl/br3_finite_cap_regularization/Positive.lean.
The source was written in this workspace; only its namespace and imports changed.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Submission.Obl.br3_scalar_cap_partition

open Finset

theorem sum_tag_indicator {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (μ : α → ℝ) (f : α → β) (b : β) (S : Finset α) :
    (∑ i ∈ S, if f i = b then μ i else 0) =
      mass μ (S ∩ Finset.univ.filter (fun i => f i = b)) := by
  classical
  have heq : S.filter (fun i => f i = b) = S ∩ Finset.univ.filter (fun i => f i = b) := by
    ext i
    simp
  rw [← Finset.sum_filter, heq]
  rfl

/-- Remove zero-mass bins, assigning their zero-mass rows to one retained
bin. All row indicators weighted by `μ` are preserved exactly. -/
theorem positive_partition {n K : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (hsum : (∑ i, μ i) = 1) (f : Fin n → Fin K) :
    ∃ k : ℕ, ∃ (d : Fin n → Fin k) (π : Fin k → ℝ) (b : Fin k → Fin K),
      (∀ l, 0 < π l) ∧ (∑ l, π l) = 1 ∧
      (∀ l, π l = mass μ (Finset.univ.filter (fun i => f i = b l))) ∧
      (∀ i l, (if d i = l then μ i else 0) = (if f i = b l then μ i else 0)) ∧
      ∀ G : Fin K → ℝ, (∑ l, π l * G (b l)) =
        ∑ l, mass μ (Finset.univ.filter (fun i => f i = l)) * G l := by
  classical
  let m : Fin K → ℝ := fun l => mass μ (Finset.univ.filter (fun i => f i = l))
  have hm : ∀ l, 0 ≤ m l := fun l => mass_nonneg μ hμ _
  have hmSum : (∑ l, m l) = 1 := by
    rw [show (∑ l, m l) = ∑ i, μ i from Finset.sum_fiberwise Finset.univ f μ]
    exact hsum
  have hex : ∃ l, 0 < m l := by
    by_contra h
    push Not at h
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun l _ => h l)
    rw [hmSum] at hs
    norm_num at hs
  let β := {l : Fin K // 0 < m l}
  obtain ⟨l₀, hl₀⟩ := hex
  let b₀ : β := ⟨l₀, hl₀⟩
  let e := Fintype.equivFin β
  let tag : Fin n → β := fun i => if h : 0 < m (f i) then ⟨f i, h⟩ else b₀
  let d : Fin n → Fin (Fintype.card β) := fun i => e (tag i)
  let b : Fin (Fintype.card β) → Fin K := fun l => (e.symm l).val
  let π : Fin (Fintype.card β) → ℝ := fun l => m (b l)
  have hsumG : ∀ G : Fin K → ℝ,
      (∑ l : Fin (Fintype.card β), π l * G (b l)) = ∑ l : Fin K, m l * G l := by
    intro G
    calc
      _ = ∑ l : β, m l.val * G l.val :=
        e.symm.sum_comp (fun l : β => m l.val * G l.val)
      _ = ∑ l ∈ Finset.univ.filter (fun l => 0 < m l), m l * G l :=
        (Finset.sum_subtype _ (by intro l; simp) (fun l => m l * G l)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hn : ¬0 < m l := by simpa using hl
        have hz : m l = 0 := le_antisymm (not_lt.mp hn) (hm l)
        simp [hz]
  refine ⟨Fintype.card β, d, π, b, ?_, ?_, fun _ => rfl, ?_, hsumG⟩
  · exact fun l => (e.symm l).property
  · have hh := hsumG (fun _ => 1)
    simpa [hmSum] using hh
  · intro i l
    by_cases hi : μ i = 0
    · simp [hi]
    · have hpos : 0 < μ i := lt_of_le_of_ne (hμ i) (Ne.symm hi)
      have hmf : 0 < m (f i) := hpos.trans_le
        (Finset.single_le_sum (fun i _ => hμ i) (by simp))
      have hd : d i = l ↔ f i = b l := by
        constructor
        · intro h
          have hh := congrArg (fun z => (e.symm z).val) h
          simpa [d, tag, hmf, b] using hh
        · intro h
          apply e.symm.injective
          apply Subtype.ext
          simpa [d, tag, hmf, b] using h
      simp only [hd]

/-- The positive-fiber version of scalar cap regularization. -/
theorem exists_positive_regular_partition (δ W : ℝ) (hδ : 0 < δ) (hW : 0 ≤ W)
    (N : ℕ) (hN : 0 < N) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < min e₀ 1 →
      ∀ n : ℕ, ∀ (μ : Fin n → ℝ) (h : ℝ) (R : Finset (Fin n) → ℝ → Prop),
      (∀ i, 0 ≤ μ i) → (∑ i, μ i) = 1 →
      (∀ S v, R S v → 0 ≤ v ∧ v ≤ W) →
      (∀ S T v, T ⊆ S → R S v → R T v) →
      (∃ d : Fin N → Finset (Fin n), (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j) →
      (∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ) (v : Fin k → ℝ),
        (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = μ i) →
        (∀ j, R (Finset.univ.filter (fun i => 0 < q i j)) (v j)) →
        (∑ i, ∑ j, q i j * (v j -
          Real.log (q i j / (μ i * ∑ l, q l j)) / Real.log (1 / e))) ≤ h) →
      ∃ k : ℕ, ∃ (d : Fin n → Fin k) (π H : Fin k → ℝ),
        (∀ l, 0 < π l) ∧ (∑ l, π l) = 1 ∧
        (∀ l, π l = ∑ i, if d i = l then μ i else 0) ∧
        (∀ l S v, R S v →
          (∑ i ∈ S, (if d i = l then μ i else 0) / π l) ≤ e ^ (v - H l)) ∧
        (∑ l, π l * H l) ≤ h + δ := by
  classical
  obtain ⟨e₀, he₀, hreg⟩ := exists_regular_partition δ W hδ hW N hN
  refine ⟨e₀, he₀, ?_⟩
  intro e he heSmall n μ h R hμ hsum hweight hdown hcover hroot
  obtain ⟨K, f, H, hcap, hlevel⟩ :=
    hreg e he heSmall n μ R h hμ hsum hweight hdown hcover hroot
  obtain ⟨k, d, π, b, hπpos, hπsum, hπmass, hind, hsumG⟩ :=
    positive_partition μ hμ hsum f
  refine ⟨k, d, π, fun l => H (b l), hπpos, hπsum, ?_, ?_, ?_⟩
  · intro l
    calc
      π l = mass μ (Finset.univ.filter (fun i => f i = b l)) := hπmass l
      _ = ∑ i, if f i = b l then μ i else 0 := by
        simpa only [Finset.univ_inter] using (sum_tag_indicator μ f (b l) Finset.univ).symm
      _ = ∑ i, if d i = l then μ i else 0 :=
        Finset.sum_congr rfl fun i _ => (hind i l).symm
  · intro l S v hS
    calc
      (∑ i ∈ S, (if d i = l then μ i else 0) / π l) =
          (∑ i ∈ S, if f i = b l then μ i else 0) / π l := by
        simp_rw [hind]
        exact (Finset.sum_div _ _ _).symm
      _ = mass μ (S ∩ Finset.univ.filter (fun i => f i = b l)) /
          mass μ (Finset.univ.filter (fun i => f i = b l)) := by
        rw [sum_tag_indicator, hπmass]
      _ ≤ e ^ (v - H (b l)) := hcap (b l) S v hS (by rw [← hπmass]; exact hπpos l)
  · rw [hsumG]
    exact hlevel

end Submission.Obl.br3_scalar_cap_partition
