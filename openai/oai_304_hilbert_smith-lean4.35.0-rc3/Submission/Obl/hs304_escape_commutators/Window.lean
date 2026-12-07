import Mathlib

/-!
Elementary consequences of the finite power window characterization.
-/

namespace Submission.Obl.hs304_escape_commutators

open Set Filter
open scoped Topology

variable {G : Type*} [Group G]

/-- The elements whose first `n` nonnegative powers stay in `K`. -/
def powerWindow (K : Set G) (n : ℕ) : Set G :=
  {x | ∀ i : ℕ, i ≤ n → x ^ i ∈ K}

theorem powerWindow_antitone (K : Set G) : Antitone (powerWindow K) := by
  intro m n hmn x hx i hi
  exact hx i (hi.trans hmn)

theorem one_mem_powerWindow {K : Set G} (hK : (1 : G) ∈ K) (n : ℕ) :
    (1 : G) ∈ powerWindow K n := by
  intro i hi
  simpa using hK

theorem powerWindow_subset {K : Set G} {n : ℕ} (hn : 1 ≤ n) :
    powerWindow K n ⊆ K := by
  intro x hx
  simpa using hx 1 hn

theorem powerWindow_succ (K : Set G) (n : ℕ) :
    powerWindow K (n + 1) = powerWindow K n ∩ (fun x : G => x ^ (n + 1)) ⁻¹' K := by
  ext x
  constructor
  · intro hx
    exact ⟨powerWindow_antitone K (Nat.le_succ n) hx, hx (n + 1) le_rfl⟩
  · rintro ⟨hx, hx'⟩ i hi
    rcases Nat.eq_or_lt_of_le hi with h | h
    · simpa [h] using hx'
    · exact hx i (Nat.le_of_lt_succ h)

theorem inv_mem_powerWindow_iff {K : Set G}
    (hK : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K) (x : G) (n : ℕ) :
    x⁻¹ ∈ powerWindow K n ↔ x ∈ powerWindow K n := by
  constructor <;> intro hx i hi
  · exact (hK (x ^ i)).mpr (by simpa only [inv_pow] using hx i hi)
  · simpa only [inv_pow] using (hK (x ^ i)).mp (hx i hi)

theorem all_powers_mem_eq_one {K : Set G}
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    {x : G} (hx : ∀ n : ℕ, x ^ n ∈ K) : x = 1 := by
  apply Subgroup.zpowers_eq_bot.mp
  apply hNSS
  intro y hy
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  cases k with
  | ofNat n => simpa using hx n
  | negSucc n => simpa only [zpow_negSucc] using (hsymm (x ^ (n + 1))).mp (hx (n + 1))

theorem iInter_powerWindow {K : Set G} (hK : (1 : G) ∈ K)
    (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥) :
    (⋂ n : ℕ, powerWindow K n) = {1} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact all_powers_mem_eq_one hsymm hNSS fun n => hx n n le_rfl
  · rintro rfl n
    exact one_mem_powerWindow hK n

theorem pow_mem_powerWindow {K V : Set G} {N m : ℕ}
    (hNV : powerWindow K N ⊆ V) {x : G} (hx : x ∈ powerWindow K (N * m)) :
    x ∈ powerWindow V m := by
  intro i hi
  apply hNV
  intro j hj
  rw [← pow_mul]
  apply hx
  calc
    i * j ≤ m * N := Nat.mul_le_mul hi hj
    _ = N * m := Nat.mul_comm _ _

section Topology

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isClosed_powerWindow {K : Set G} (hK : IsClosed K) (n : ℕ) :
    IsClosed (powerWindow K n) := by
  have heq : powerWindow K n =
      ⋂ (i : ℕ) (_ : i ≤ n), (fun x : G => x ^ i) ⁻¹' K := by
    ext x
    simp [powerWindow]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => hK.preimage (continuous_pow i)

theorem powerWindow_mem_nhds {K : Set G} (hK : K ∈ 𝓝 (1 : G)) (n : ℕ) :
    powerWindow K n ∈ 𝓝 (1 : G) := by
  induction n with
  | zero =>
    have heq : powerWindow K 0 = Set.univ := by
      ext x
      simp [powerWindow, mem_of_mem_nhds hK]
    rw [heq]
    exact Filter.univ_mem
  | succ n ih =>
    rw [powerWindow_succ]
    exact inter_mem ih ((continuous_pow (n + 1)).continuousAt.preimage_mem_nhds
      (by simpa using hK))

theorem isCompact_powerWindow [T2Space G] {K : Set G} (hK : IsCompact K)
    {n : ℕ} (hn : 1 ≤ n) : IsCompact (powerWindow K n) :=
  hK.of_isClosed_subset (isClosed_powerWindow hK.isClosed n) (powerWindow_subset hn)

/-- Compactness and NSS make the finite power windows a basis at the identity. -/
theorem exists_powerWindow_subset [T2Space G] {K : Set G} (hKc : IsCompact K)
    (hK : K ∈ 𝓝 (1 : G)) (hsymm : ∀ x : G, x ∈ K ↔ x⁻¹ ∈ K)
    (hNSS : ∀ H : Subgroup G, (H : Set G) ⊆ K → H = ⊥)
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : ℕ, 1 ≤ N ∧ powerWindow K N ⊆ U := by
  have hI : (⋂ n : ℕ, powerWindow K (n + 1)) = {1} := by
    apply Set.Subset.antisymm
    · intro x hx
      apply Set.mem_singleton_iff.mpr
      apply all_powers_mem_eq_one hsymm hNSS
      intro n
      exact Set.mem_iInter.mp hx n n (Nat.le_succ n)
    · rintro x rfl
      exact Set.mem_iInter.mpr fun n => one_mem_powerWindow (mem_of_mem_nhds hK) (n + 1)
  obtain ⟨N, hN⟩ := exists_subset_nhds_of_isCompact'
    (V := fun n : ℕ => powerWindow K (n + 1))
    (fun i j => ⟨max i j, powerWindow_antitone K (Nat.succ_le_succ (le_max_left _ _)),
      powerWindow_antitone K (Nat.succ_le_succ (le_max_right _ _))⟩)
    (fun n => isCompact_powerWindow hKc (Nat.succ_pos n))
    (fun n => isClosed_powerWindow hKc.isClosed (n + 1)) (by simpa [hI] using hU)
  exact ⟨N + 1, Nat.succ_pos N, hN⟩

end Topology

end Submission.Obl.hs304_escape_commutators
