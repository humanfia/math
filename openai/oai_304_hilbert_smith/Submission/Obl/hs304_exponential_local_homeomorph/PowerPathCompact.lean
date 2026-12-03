import Submission.Obl.hs304_exponential_local_homeomorph.PowerPathAlgebra
import Submission.Obl.hs304_exponential_local_homeomorph.Transfer

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Small closed gauge balls are compact. -/
theorem exists_compact_length_ball [LocallyCompactSpace G]
    (l : GroupNorm G) (hl : Continuous l)
    (hsmall : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) :
    ∃ S > 0, IsCompact {x : G | l x ≤ S} := by
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨ε, hε, heps⟩ := hsmall K hKnhds
  refine ⟨ε / 2, half_pos hε,
    hK.of_isClosed_subset (isClosed_le hl continuous_const) ?_⟩
  intro x hx
  apply heps
  change l x ≤ ε / 2 at hx
  change l x < ε
  linarith

variable [IsTopologicalGroup G]

/-- Bounded-length power strings with a small step lie in a common compact set. -/
theorem compact_bounded_powers (l : GroupNorm G) {S : ℝ} (hS : 0 < S)
    (hB : IsCompact {x : G | l x ≤ S}) (T : ℝ) :
    ∃ K : Set G, IsCompact K ∧ ∀ (x : G) (m : ℕ),
      0 < l x → l x ≤ S / 2 → (m : ℝ) * l x ≤ T → x ^ m ∈ K := by
  let B : Set G := {x : G | l x ≤ S}
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * T / S)
  let K₀ : ℕ → Set G := fun j => (fun p : G × G => p.1 ^ j * p.2) '' (B ×ˢ B)
  have hK₀ : ∀ j, IsCompact (K₀ j) := fun j =>
    (hB.prod hB).image ((continuous_fst.pow j).mul continuous_snd)
  let K := ⋃ j ∈ Iic M, K₀ j
  refine ⟨K, (finite_Iic M).isCompact_biUnion (fun j _ => hK₀ j), fun x m hx hxS hm => ?_⟩
  let N : ℕ := ⌊S / l x⌋₊
  have hNpos : 0 < N := Nat.floor_pos.mpr ((le_div_iff₀ hx).mpr (by linarith))
  have hNupper : (N : ℝ) * l x ≤ S :=
    (le_div_iff₀ hx).mp (Nat.floor_le (div_nonneg hS.le hx.le))
  have hNlower : S / 2 ≤ (N : ℝ) * l x := by
    have hfloor := (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one (S / l x))
    change S / 2 ≤ ((⌊S / l x⌋₊ : ℕ) : ℝ) * l x
    nlinarith
  let q := m / N
  let z := m % N
  have hqmul : (q : ℝ) * ((N : ℝ) * l x) ≤ T := by
    have hdiv : (q : ℝ) * (N : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self m N
    calc
      (q : ℝ) * ((N : ℝ) * l x) = ((q : ℝ) * (N : ℝ)) * l x := by ring
      _ ≤ (m : ℝ) * l x := mul_le_mul_of_nonneg_right hdiv hx.le
      _ ≤ T := hm
  have hqM : q ≤ M := by
    have hprod : (q : ℝ) * S ≤ 2 * T := by
      have hqN := mul_le_mul_of_nonneg_left hNlower (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
      nlinarith
    have hq : (q : ℝ) < (M : ℝ) := ((le_div_iff₀ hS).mpr hprod).trans_lt hM
    exact_mod_cast hq.le
  have hNx : x ^ N ∈ B := Submission.Obl.hs304_exponential_trotter_defect.length_pow_le l x N |>.trans hNupper
  have hzx : x ^ z ∈ B := by
    have hz : z ≤ N := (Nat.mod_lt m hNpos).le
    calc
      l (x ^ z) ≤ (z : ℝ) * l x :=
        Submission.Obl.hs304_exponential_trotter_defect.length_pow_le l x z
      _ ≤ (N : ℝ) * l x := mul_le_mul_of_nonneg_right (by exact_mod_cast hz) hx.le
      _ ≤ S := hNupper
  have hsplit : (x ^ N) ^ q * x ^ z = x ^ m := by
    rw [← pow_mul, ← pow_add]
    congr 1
    exact Nat.div_add_mod m N
  exact mem_iUnion.mpr ⟨q, mem_iUnion.mpr ⟨hqM, ⟨(x ^ N, x ^ z), ⟨hNx, hzx⟩, hsplit⟩⟩⟩

/-- Each time coordinate of the normalized paths eventually lies in a compact set. -/
theorem normalized_power_eventually_compact [LocallyCompactSpace G]
    (l : GroupNorm G) (hl : Continuous l)
    (hsmall : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U)
    (x : ℕ → G) (hx : ∀ n : ℕ, 0 < l (x n))
    (hzero : Tendsto (fun n => l (x n)) atTop (nhds 0)) (t : ℝ) :
    ∃ K : Set G, IsCompact K ∧ ∀ᶠ n in atTop, x n ^ ⌊t / l (x n)⌋ ∈ K := by
  obtain ⟨S, hS, hB⟩ := exists_compact_length_ball l hl hsmall
  obtain ⟨K, hK, hKmem⟩ := compact_bounded_powers l hS hB (|t| + S / 2)
  refine ⟨K ∪ (fun y : G => y⁻¹) '' K, hK.union (hK.image continuous_inv), ?_⟩
  filter_upwards [hzero.eventually (gt_mem_nhds (half_pos hS))] with n hn
  let q : ℤ := ⌊t / l (x n)⌋
  have habs : (q.natAbs : ℝ) = |(q : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have htotal : (q.natAbs : ℝ) * l (x n) ≤ |t| + S / 2 := by
    rw [habs]
    exact (abs_floor_mul_le (l (x n)) t (hx n)).trans (by linarith)
  have hnat := hKmem (x n) q.natAbs (hx n) hn.le htotal
  change x n ^ q ∈ K ∪ (fun y : G => y⁻¹) '' K
  by_cases hq : 0 ≤ q
  · apply Or.inl
    rw [← Int.natAbs_of_nonneg hq, zpow_natCast]
    exact hnat
  · apply Or.inr
    refine ⟨x n ^ q.natAbs, hnat, ?_⟩
    have hq' : q = -(q.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonpos (not_le.mp hq).le]
      ring
    change (x n ^ q.natAbs)⁻¹ = x n ^ q
    calc
      (x n ^ q.natAbs)⁻¹ = (x n ^ (q.natAbs : ℤ))⁻¹ := by rw [zpow_natCast]
      _ = x n ^ (-(q.natAbs : ℤ)) := (zpow_neg _ _).symm
      _ = x n ^ q := congrArg (fun m : ℤ => x n ^ m) hq'.symm

/-- A common ultrafilter extracts all coordinates of the normalized paths simultaneously. -/
theorem normalized_power_limits [LocallyCompactSpace G]
    (l : GroupNorm G) (hl : Continuous l)
    (hsmall : ∀ U : Set G, U ∈ nhds (1 : G) →
      ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U) : NormalizedPowerLimits l := by
  classical
  intro x hx hzero
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hpoint : ∀ t : ℝ, ∃ y : G, Tendsto
      (fun n : ℕ => x n ^ ⌊t / l (x n)⌋) (U : Filter ℕ) (nhds y) := by
    intro t
    obtain ⟨K, hK, hmem⟩ := normalized_power_eventually_compact l hl hsmall x hx hzero t
    have hmemU : ∀ᶠ n in (U : Filter ℕ), x n ^ ⌊t / l (x n)⌋ ∈ K := hU hmem
    have hmap : ((Ultrafilter.map (fun n : ℕ => x n ^ ⌊t / l (x n)⌋) U) : Filter G) ≤
        principal K := le_principal_iff.mpr hmemU
    obtain ⟨y, _hy, hlim⟩ := hK.ultrafilter_le_nhds _ hmap
    exact ⟨y, hlim⟩
  choose p hp using hpoint
  have hdata := one_parameter_of_normalized_power_limit l hl hsmall x hx
    (hzero.mono_left hU) p hp
  refine ⟨(U : Filter ℕ), p, inferInstance, hU, hdata.1, hdata.2.1, ?_, ?_⟩
  · intro t ht
    simpa only [abs_of_nonneg ht] using hdata.2.2 t
  · intro t ht
    have heq : (fun n : ℕ => x n ^ ⌊t / l (x n)⌋₊) =
        (fun n : ℕ => x n ^ ⌊t / l (x n)⌋) := by
      funext n
      rw [← Int.natCast_floor_eq_floor (div_nonneg ht (hx n).le), zpow_natCast]
    rw [heq]
    exact hp t

end Submission.Obl.hs304_exponential_local_homeomorph
