import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.CreditLists

/-!
# Lists of incoming keys from predicted grid indices

The incoming key of a chain state is an actual translated grid label (time and four
integer indices) with a bounded number of tags over each grid label.  Given any
observation that predicts the time and the four indices within `L`, the possible keys
form a list of at most `(2L+1)^4` grid labels times the tag multiplicity
(`card_near_le`); conversely the same lemma lists any tagged grid observation given the
key.  `abs_floor_div_sub_le` turns real proximity of the underlying columns (in units of
the mesh) into index proximity, for arbitrary grid translations.

`exists_support_key_list` packages this for the keys of positive probability of a state,
in the form consumed by `credit_information_of_state` (`listP`, `nP`).
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

/-- **Tagged grid labels near a prediction.** If at most `N` elements of `s` share each
geometric label, then at most `(2L+1)^4 N` have a given time and indices within `L` of a
prediction. -/
theorem card_near_le {α : Type*} [DecidableEq α] (s : Finset α)
    (geo : α → ℝ × (Fin 4 → ℤ)) {N : ℕ}
    (htag : ∀ g, (s.filter fun a => geo a = g).card ≤ N) (τ : ℝ) (pred : Fin 4 → ℤ) (L : ℕ) :
    (s.filter fun a => (geo a).1 = τ ∧ ∀ i, |(geo a).2 i - pred i| ≤ L).card ≤
      (2 * L + 1) ^ 4 * N := by
  classical
  set s' := s.filter fun a => (geo a).1 = τ ∧ ∀ i, |(geo a).2 i - pred i| ≤ L with hs'
  have h1 : s'.card ≤ N * (s'.image geo).card := by
    apply Finset.card_le_mul_card_image
    intro g _
    refine le_trans (Finset.card_le_card ?_) (htag g)
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨(Finset.mem_filter.mp ha.1).1, ha.2⟩
  have hsub : s'.image geo ⊆ ({τ} : Finset ℝ) ×ˢ
      Fintype.piFinset (fun i => Finset.Icc (pred i - L) (pred i + L)) := by
    intro g hg
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨-, hτ, hi⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_product, Finset.mem_singleton, Fintype.mem_piFinset]
    refine ⟨hτ, fun i => ?_⟩
    have := abs_le.mp (hi i)
    rw [Finset.mem_Icc]
    constructor <;> linarith [this.1, this.2]
  have h2 : (s'.image geo).card ≤ (2 * L + 1) ^ 4 := by
    refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
    rw [Finset.card_product, Finset.card_singleton, one_mul, Fintype.card_piFinset]
    have hc : ∀ i, (Finset.Icc (pred i - L) (pred i + L)).card = 2 * L + 1 := by
      intro i; rw [Int.card_Icc]; omega
    simp only [hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc s'.card ≤ N * (s'.image geo).card := h1
    _ ≤ N * (2 * L + 1) ^ 4 := Nat.mul_le_mul_left _ h2
    _ = (2 * L + 1) ^ 4 * N := Nat.mul_comm _ _

/-- **Index proximity from real proximity.** Two translated floor indices (translations in
`[0,1)`) of points within `M` meshes differ by at most `M + 2`. -/
theorem abs_floor_div_sub_le {x y w o o' : ℝ} {M : ℕ} (hw : 0 < w)
    (ho : 0 ≤ o) (ho1 : o < 1) (ho' : 0 ≤ o') (ho'1 : o' < 1)
    (hxy : |x - y| ≤ M * w) :
    |⌊x / w - o⌋ - ⌊y / w - o'⌋| ≤ (M : ℤ) + 2 := by
  have h1 := Int.floor_le (x / w - o)
  have h2 := Int.lt_floor_add_one (x / w - o)
  have h3 := Int.floor_le (y / w - o')
  have h4 := Int.lt_floor_add_one (y / w - o')
  have h5 : |x / w - y / w| ≤ M := by
    rw [← sub_div, abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact hxy
  have h6 := abs_le.mp h5
  have hreal : |((⌊x / w - o⌋ - ⌊y / w - o'⌋ : ℤ) : ℝ)| < (M : ℝ) + 3 := by
    rw [abs_lt]; push_cast; constructor <;> linarith
  have hint : |⌊x / w - o⌋ - ⌊y / w - o'⌋| < (M : ℤ) + 3 := by
    exact_mod_cast hreal
  omega

open Submission.Lib.BR3PacketFinite.Information (fiberMass)

/-- **The key list of a chain state.** For the keys of positive probability of a state
whose grid labels carry at most `N` keys each, every prediction of the time and the four
grid indices within `L` gives a list of possible keys of size `(2L+1)^4 N` containing the
key of every positive sample satisfying the prediction. -/
theorem exists_support_key_list {Ω : Type*} [Fintype Ω] (prob : Ω → ℝ) {Key : Type*}
    [DecidableEq Key] (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) {N : ℕ}
    (htag : ∀ ω₀, ((Finset.univ.filter fun ω => 0 < prob ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card ≤ N)
    {Z : Type*} (τ : Z → ℝ) (pred : Z → Fin 4 → ℤ) (L : ℕ) :
    ∃ list : Z → Finset Key, (∀ z, (list z).card ≤ (2 * L + 1) ^ 4 * N) ∧
      ∀ ω z, 0 < prob ω → (keyGeo (key ω)).1 = τ z →
        (∀ i, |(keyGeo (key ω)).2 i - pred z i| ≤ L) → key ω ∈ list z := by
  classical
  set s := (Finset.univ.filter fun ω => 0 < prob ω).image key with hs
  refine ⟨fun z => s.filter fun κ => (keyGeo κ).1 = τ z ∧ ∀ i, |(keyGeo κ).2 i - pred z i| ≤ L,
    fun z => card_near_le s keyGeo ?_ (τ z) (pred z) L, ?_⟩
  · intro g
    by_cases hg : ∃ κ ∈ s, keyGeo κ = g
    · obtain ⟨κ, hκ, rfl⟩ := hg
      obtain ⟨ω₀, hω₀, rfl⟩ := Finset.mem_image.mp hκ
      refine le_trans (Finset.card_le_card ?_) (htag ω₀)
      intro κ' hκ'
      obtain ⟨hκ's, hκ'g⟩ := Finset.mem_filter.mp hκ'
      obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hκ's
      exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2, hκ'g⟩, rfl⟩
    · push Not at hg
      have : (s.filter fun a => keyGeo a = g) = ∅ := by
        apply Finset.filter_false_of_mem
        intro κ hκ
        exact hg κ hκ
      rw [this, Finset.card_empty]
      exact Nat.zero_le _
  · intro ω z hω hτ hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩, rfl⟩, hτ, hi⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
