import Submission.Obl.hs304_escape_commutators.Window

namespace Submission.Obl.hs304_escape_commutators

open Set Filter
open scoped Topology

variable {G : Type*} [Group G] {K : Set G} {q : G → ℝ}

/-- The sole numerical interface to the escape gauge used in this obligation. -/
def WindowCharacterization (K : Set G) (q : G → ℝ) : Prop :=
  ∀ (x : G) (n : ℕ), x ∈ powerWindow K n ↔ ((n : ℝ) + 1) * q x ≤ 1

theorem gauge_le_of_mem_powerWindow (hq : WindowCharacterization K q)
    {x : G} {n : ℕ} (hx : x ∈ powerWindow K n) : q x ≤ 1 / ((n : ℝ) + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ hn).mpr
  simpa only [mul_comm] using (hq x n).mp hx

theorem gauge_one (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    (hK : (1 : G) ∈ K) : q 1 = 0 := by
  apply le_antisymm _ (hq0 1)
  by_contra! hpos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact (not_lt_of_ge (gauge_le_of_mem_powerWindow hq (one_mem_powerWindow hK n))) hn

theorem gauge_le_one (hq : WindowCharacterization K q) (hK : (1 : G) ∈ K)
    (x : G) : q x ≤ 1 := by
  have hx : x ∈ powerWindow K 0 := by
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    simpa [hi0] using hK
  simpa using gauge_le_of_mem_powerWindow hq hx

theorem gauge_eq_zero_iff (hq0 : ∀ x : G, 0 ≤ q x)
    (hq : WindowCharacterization K q) (hK : (1 : G) ∈ K)
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) (x : G) :
    q x = 0 ↔ x = 1 := by
  constructor
  · intro hx
    apply all_powers_mem_eq_one hsymm hNSS
    intro n
    exact ((hq x n).mpr (by simp [hx])) n le_rfl
  · rintro rfl
    exact gauge_one hq0 hq hK

theorem mem_iff_gauge_le_half (hq : WindowCharacterization K q)
    (hK : (1 : G) ∈ K) (x : G) : x ∈ K ↔ q x ≤ 1 / 2 := by
  have hx : x ∈ powerWindow K 1 ↔ x ∈ K := by
    constructor
    · exact fun h => powerWindow_subset (by omega) h
    · intro h i hi
      have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · simpa using hK
      · simpa using h
  have h := hq x 1
  rw [hx] at h
  norm_num at h
  constructor
  · intro hxK
    have h2 := h.mp hxK
    linarith
  · intro hxq
    exact h.mpr (by linarith)

/-- Every nonidentity element has a first exit, with all earlier powers in `K`. -/
theorem exists_first_exit (hK : (1 : G) ∈ K)
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    {x : G} (hx : x ≠ 1) :
    ∃ e : ℕ, 1 ≤ e ∧ (∀ i : ℕ, i < e → x ^ i ∈ K) ∧ x ^ e ∉ K := by
  classical
  have hex : ∃ n : ℕ, x ^ n ∉ K := by
    by_contra! h
    exact hx (all_powers_mem_eq_one hsymm hNSS h)
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra! he
    have he0 : Nat.find hex = 0 := by omega
    exact Nat.find_spec hex (by simpa [he0] using hK)
  · intro i hi
    exact not_not.mp (Nat.find_min hex hi)

/-- The window specification determines the gauge within a factor of two. -/
theorem gauge_first_exit_bounds (hq : WindowCharacterization K q)
    {x : G} {e : ℕ} (he : 1 ≤ e) (hpre : ∀ i : ℕ, i < e → x ^ i ∈ K)
    (hexit : x ^ e ∉ K) :
    1 / ((e : ℝ) + 1) < q x ∧ q x ≤ 1 / (e : ℝ) := by
  constructor
  · have hfail : ¬ x ∈ powerWindow K e := fun hx => hexit (hx e le_rfl)
    have hbig : 1 < ((e : ℝ) + 1) * q x := lt_of_not_ge fun h => hfail ((hq x e).mpr h)
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (e : ℝ) + 1)).mpr
    nlinarith
  · have hx : x ∈ powerWindow K (e - 1) := by
      intro i hi
      exact hpre i (by omega)
    have hle := gauge_le_of_mem_powerWindow hq hx
    have he' : ((e - 1 : ℕ) : ℝ) + 1 = (e : ℝ) := by
      have heq : e - 1 + 1 = e := by omega
      exact_mod_cast heq
    rwa [he'] at hle

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- All gauges satisfying the window interface tend to zero at the identity. -/
theorem gauge_tendsto (hq0 : ∀ x : G, 0 ≤ q x) (hq : WindowCharacterization K q)
    (hK : K ∈ 𝓝 (1 : G)) : Tendsto q (𝓝 (1 : G)) (𝓝 (0 : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun x => ha.trans_le (hq0 x)
  · intro a ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
    filter_upwards [powerWindow_mem_nhds hK n] with x hx
    exact (gauge_le_of_mem_powerWindow hq hx).trans_lt hn

/-- A small gauge sublevel set lies in any prescribed identity neighbourhood. -/
theorem exists_gauge_ball_subset [T2Space G] (hKc : IsCompact K)
    (hK : K ∈ 𝓝 (1 : G)) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    (hq : WindowCharacterization K q) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ ε : ℝ, 0 < ε ∧ {x : G | q x < ε} ⊆ U := by
  obtain ⟨N, hN, hNU⟩ := exists_powerWindow_subset hKc hK hsymm hNSS hU
  refine ⟨1 / ((N : ℝ) + 1), by positivity, ?_⟩
  intro x hx
  apply hNU
  apply (hq x N).mpr
  have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)).mp hx.le
  simpa only [mul_comm] using h

end Topology

end Submission.Obl.hs304_escape_commutators
