import Submission.Obl.k4_matching_cofinal_palette_selection.Continuous
import Submission.Obl.k4_matching_cofinal_palette_selection.RecordMeasurability

namespace Submission.Obl.k4_matching_cofinal_palette_selection

open MeasureTheory Set
open scoped ENNReal

/-- Apply the entropy bound separately to each active derivative order and
retain the complement of all bad steps. -/
theorem record_good_subset (hpal : PaletteEstimate)
    {J q : ℕ} {d ε N γ δ θ : ℝ} {β : ℕ → ℝ}
    {r : ℝ → ℝ} {l : ℕ → ℝ → ℝ} {u : ℕ → ℝ} {m z : ℕ → ℕ}
    (hq : 1 ≤ q) (hN : 1 ≤ N) (hθ : 0 ≤ θ)
    (A : Finset ℕ) (hadm : Admissible J β r l q A m z γ)
    {n₁ n₂ : ℕ} {f₁ : Fin n₁ → ℝ → ℝ} {f₂ : Fin n₂ → ℝ → ℝ}
    {π₁ : Fin n₁ → ℝ} {π₂ : Fin n₂ → ℝ}
    {μ : Measure ((Fin n₁ × Fin n₂) × ℝ)} {h : ℕ → ℕ}
    {F : ℕ → ((Fin n₁ × Fin n₂) × ℝ) → ℕ} {S : Set ((Fin n₁ × Fin n₂) × ℝ)}
    (hr : Records J d β r l q u ε N n₁ n₂ f₁ f₂ π₁ π₂ μ h F S)
    (M : ℕ) (hM : 1 ≤ M)
    (hlocal : ∀ v ∈ Finset.Icc 1 J, (A.filter (fun k => m k = v)).Nonempty →
      ∀ x ∈ S,
        (referencePalette q v (z v) β N h f₁ f₂ '' {y | y ∈ S ∧ F (z v) y = F (z v) x}).Finite ∧
        (referencePalette q v (z v) β N h f₁ f₂ '' {y | y ∈ S ∧ F (z v) y = F (z v) x}).ncard ≤ M)
    (hbudget : ∀ b : ℕ → ℕ,
      (∀ v ∈ Finset.Icc 1 J,
        (b v : ℝ) * (θ * Real.log N * (1 / (2 : ℝ) ^ (J + 10))) ≤
          (6 * (J + 1) : ℕ) * Real.log (M : ℝ) + (q : ℝ)) →
      ∑ v ∈ Finset.Icc 1 J, (b v : ℝ) ≤ δ * (q : ℝ)) :
    ∃ G : Finset ℕ, G ⊆ A ∧ ((A \ G).card : ℝ) / (q : ℝ) ≤ δ ∧
      ∀ k ∈ G, PaletteGood J q (m k) (z (m k)) k β N θ f₁ f₂ μ h F S := by
  classical
  rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, hprob, _, _, hS, hμS, _, _, _, hmeas, hrec, _, _⟩
  letI := hprob
  let α : ℝ := 1 / (2 : ℝ) ^ (J + 10)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  let Bad := A.filter (fun k => ¬ PaletteGood J q (m k) (z (m k)) k β N θ f₁ f₂ μ h F S)
  let b : ℕ → ℕ := fun v => (Bad.filter (fun k => m k = v)).card
  have hbound : ∀ v ∈ Finset.Icc 1 J,
      (b v : ℝ) * (θ * Real.log N * α) ≤
        (6 * (J + 1) : ℕ) * Real.log (M : ℝ) + (q : ℝ) := by
    intro v hv
    by_cases hAv : (A.filter (fun k => m k = v)).Nonempty
    · obtain ⟨k₀, hk₀⟩ := hAv
      obtain ⟨hk₀A, hk₀v⟩ := Finset.mem_filter.mp hk₀
      obtain ⟨hk₀C, _, _, _, hz₀, _, _⟩ := hadm.2 k₀ hk₀A
      have hzq : z v ≤ q := by simpa only [hk₀v] using hz₀.trans (by omega : k₀ ≤ q)
      have hnest : ∀ a b, a ≤ b → b ≤ q → ∀ x ∈ S, ∀ y ∈ S,
          F b x = F b y → F a x = F a y := by
        intro a b hab hb x hx y hy hxy
        have hh := (hrec b hb x hx y hy).mp hxy
        exact (hrec a (hab.trans hb) x hx y hy).mpr (fun t ht => hh t (ht.trans hab))
      have hZm : Measurable (referencePalette q v (z v) β N h f₁ f₂) := by
        unfold referencePalette center
        exact measurable_two_arm_jet_bins n₁ n₂ (h (z v)) v f₁ f₂ (N ^ (β v + 6 / (q : ℝ)))
      have hb := continuous_pair_bad_steps_bound hpal μ S hS hμS F
        (referencePalette q v (z v) β N h f₁ f₂) q (z v) (6 * (J + 1)) M hzq
        (by omega) hM (fun k hk => (hmeas k hk).1) (fun k hk => (hmeas k hk).2)
        hnest hZm (hlocal v hv ⟨k₀, hk₀⟩) (A.filter (fun k => m k = v)) (by
          intro k hk
          obtain ⟨hkA, hkv⟩ := Finset.mem_filter.mp hk
          obtain ⟨hkC, _, _, _, hzk, _, _⟩ := hadm.2 k hkA
          exact ⟨Finset.mem_range.mp (hadm.1 hkA), by simpa only [hkv] using hzk, hkC⟩)
        N θ α hN hθ hα
      have heq : Bad.filter (fun k => m k = v) =
          (A.filter (fun k => m k = v)).filter (fun k =>
            ENNReal.ofReal α < badMass μ S F (referencePalette q v (z v) β N h f₁ f₂)
              (6 * (J + 1)) k (N ^ θ)) := by
        ext k
        constructor
        · intro hk
          obtain ⟨hkB, hkv⟩ := Finset.mem_filter.mp hk
          obtain ⟨hkA, hbad⟩ := Finset.mem_filter.mp hkB
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkA, hkv⟩, ?_⟩
          have hh : ¬ PaletteGood J q v (z v) k β N θ f₁ f₂ μ h F S := by
            simpa only [hkv] using hbad
          exact not_le.mp hh
        · intro hk
          obtain ⟨hkAv, hbad⟩ := Finset.mem_filter.mp hk
          obtain ⟨hkA, hkv⟩ := Finset.mem_filter.mp hkAv
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hkA, ?_⟩, hkv⟩
          have hh : ¬ PaletteGood J q v (z v) k β N θ f₁ f₂ μ h F S := not_le.mpr hbad
          simpa only [hkv] using hh
      simpa only [b, heq] using hb
    · have heq : Bad.filter (fun k => m k = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hkB, hkv⟩ := Finset.mem_filter.mp hk
        exact hAv ⟨k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hkB).1, hkv⟩⟩
      have hlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      simp only [b, heq, Finset.card_empty, Nat.cast_zero, zero_mul]
      positivity
  have htotal := hbudget b hbound
  have hmap : (↑Bad : Set ℕ).MapsTo m (↑(Finset.Icc 1 J) : Set ℕ) := by
    intro k hk
    have hh := hadm.2 k (Finset.mem_filter.mp hk).1
    exact Finset.mem_Icc.mpr ⟨hh.2.1, hh.2.2.1⟩
  have hsum : (Bad.card : ℝ) = ∑ v ∈ Finset.Icc 1 J, (b v : ℝ) := by
    dsimp only [b]
    exact_mod_cast (Finset.card_eq_sum_card_fiberwise hmap)
  rw [← hsum] at htotal
  let G := A \ Bad
  have hGA : G ⊆ A := Finset.sdiff_subset
  have hdiff : A \ G = Bad := by
    ext k
    by_cases hk : k ∈ Bad
    · have hkA := (Finset.mem_filter.mp hk).1
      simp [G, hk, hkA]
    · simp [G, hk]
  refine ⟨G, hGA, ?_, ?_⟩
  · rw [hdiff]
    exact (div_le_iff₀ (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq))).mpr htotal
  · intro k hk
    by_contra hbad
    exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨hGA hk, hbad⟩)

end Submission.Obl.k4_matching_cofinal_palette_selection
