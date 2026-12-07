import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CharacteristicExactPeriod

/-!
# Exact odd period without specifying a marked numerator

The long-gap argument applies to every ray `k / 1023` with `31 ∤ k`.
At each angle `x` in its `-2` orbit, the next two angles have differences
`-3x` and `3x`. One of these two nonzero differences has representative at
most `511`, so an invariant orbit cannot contain a gap of size `512`.
-/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

open Submission.Obl.root_essential_loop_component_classification

lemma three_mul_angle_orbit_ne_zero {k : ℤ} (hk : ¬ (31 : ℤ) ∣ k) (n : ℕ) :
    (3 : ZMod 1023) * ((-2 : ZMod 1023) ^ n * (k : ZMod 1023)) ≠ 0 := by
  intro he
  have hdiv : (1023 : ℤ) ∣ 3 * ((-2 : ℤ) ^ n * k) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 1023).mp (by simpa only [Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, Int.cast_neg] using he)
  have h31 : (31 : ℤ) ∣ 3 * ((-2 : ℤ) ^ n * k) :=
    dvd_trans (by norm_num) hdiv
  have hp : Prime (31 : ℤ) := by norm_num
  rcases hp.dvd_mul.mp h31 with h3 | hrest
  · norm_num at h3
  · rcases hp.dvd_mul.mp hrest with hpow | hk'
    · have htwo := hp.dvd_of_dvd_pow hpow
      norm_num at htwo
    · exact hk hk'

lemma exists_short_gap_of_angle_invariant {L : Finset (ZMod 1023)}
    (hmap : ∀ x ∈ L, -2 * x ∈ L) {x : ZMod 1023} (hx : x ∈ L)
    (hne : 3 * x ≠ 0) : ∃ y ∈ L, 0 < (y - x).val ∧ (y - x).val ≤ 511 := by
  have hpos : 0 < (3 * x).val := ZMod.val_pos.mpr hne
  by_cases hsmall : (3 * x).val ≤ 511
  · refine ⟨4 * x, ?_, ?_⟩
    · convert hmap (-2 * x) (hmap x hx) using 1
      ring
    · rw [show (4 : ZMod 1023) * x - x = 3 * x by ring]
      exact ⟨hpos, hsmall⟩
  · refine ⟨-2 * x, hmap x hx, ?_⟩
    rw [show (-2 : ZMod 1023) * x - x = -(3 * x) by ring, ZMod.neg_val,
      ite_eq_right hne]
    have hv := ZMod.val_lt (3 * x)
    omega

/-- Every ray in this period-ten class is excluded from a fixed point of
the first antiholomorphic iterate. -/
theorem odd_angle_landing_not_fixed {c p : ℂ} {k : ℤ} (hc : c ∈ Mandelbar)
    (hk : ¬ (31 : ℤ) ∣ k) (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) :
    Tantibar c p ≠ p := by
  classical
  obtain ⟨q, hq, hlq⟩ := (bchart_bottcher hc).ray_lands k
  have hqp : q = p := tendsto_nhds_unique hlq hl
  subst q
  have hp0 := periodic_ray_landing_ne_zero hc hl hq
  intro hp
  let L : Finset (ZMod 1023) := Finset.univ.filter fun x =>
    ∃ n : ℕ, x = (-2 : ZMod 1023) ^ n * (k : ZMod 1023)
  have hmem (x : ZMod 1023) : x ∈ L ↔ ∃ n : ℕ, x = (-2 : ZMod 1023) ^ n * k := by
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
  have hL : L.Nonempty := ⟨k, (hmem k).mpr ⟨0, by simp⟩⟩
  have hmap : ∀ x ∈ L, -2 * x ∈ L := by
    intro x hx
    obtain ⟨n, hn⟩ := (hmem x).mp hx
    apply (hmem _).mpr
    exact ⟨n + 1, by rw [hn, pow_succ]; ring⟩
  have hbase : portrait_lands (bchart c) {(k : ZMod 1023)} p := by
    intro m hm
    have hm' := Finset.mem_singleton.mp hm
    subst m
    have hmod := rayLands_bchart_of_ray (k := k % 1023)
      (by simpa only [ray_emod] using hl)
    have hval : (((k : ZMod 1023).val : ℕ) : ℤ) = k % 1023 := by
      exact ZMod.val_intCast k
    convert hmod using 1
    have hval' : ((k : ZMod 1023).val : ℝ) = ((k % 1023 : ℤ) : ℝ) := by
      exact_mod_cast hval
    rw [hval']
  have hlands : portrait_lands (bchart c) L p := by
    intro x hx
    obtain ⟨n, rfl⟩ := (hmem x).mp hx
    have h := portrait_lands_lev (bchart_boettcherHyp hc) hbase n
    rw [show (Tantibar c)^[n] p = p from IsFixedPt.iterate hp n] at h
    exact h _ (by simp [lev])
  obtain ⟨x, hx, hlong⟩ := landing_star_has_long_gap hc hlands hL hp0
  have hxne : 3 * x ≠ 0 := by
    obtain ⟨n, rfl⟩ := (hmem x).mp hx
    exact three_mul_angle_orbit_ne_zero hk n
  obtain ⟨y, hy, hypos, hybound⟩ := exists_short_gap_of_angle_invariant hmap hx hxne
  exact not_mem_of_inOpenArc hx ⟨hypos, by omega⟩ hy

/-- Thus a fifth-return fixed point at such a ray landing has exact period
five. This applies to existential portrait numerators as well as `371`. -/
theorem odd_angle_landing_exact_five {c p : ℂ} {k : ℤ} (hc : c ∈ Mandelbar)
    (hk : ¬ (31 : ℤ) ∣ k) (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp5 : (Tantibar c)^[5] p = p) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmin : minimalPeriod (Tantibar c) p = 5 :=
    minimalPeriod_eq_prime hp5 (odd_angle_landing_not_fixed hc hk hl)
  intro n hn hn5 hfix
  have := (show IsPeriodicPt (Tantibar c) n p from hfix).minimalPeriod_le hn
  omega

theorem odd_angle_landing_exact_five_of_bottcher {c p : ℂ} {k : ℤ}
    (hc : c ∈ Mandelbar) {b : OpenPartialHomeomorph ℂ ℂ} (hb : Bottcher c b)
    (hk : ¬ (31 : ℤ) ∣ k) (hl : Tendsto (ray b k) atBot (𝓝 p))
    (hp5 : (Tantibar c)^[5] p = p) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p := by
  apply odd_angle_landing_exact_five hc hk _ hp5
  simpa only [ray_eq_bchart_ray hc hb k] using hl

end Submission.Obl.attachment_periodic_access_height
