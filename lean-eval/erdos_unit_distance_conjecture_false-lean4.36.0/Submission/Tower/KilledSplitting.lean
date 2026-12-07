/-
Adapted from `logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ClassFieldTheory/Witness.lean` and `KilledFrobenius.lean`.

This file contains only the elementary ramification-in-towers argument that
turns killed splitting detectors into complete splitting at every finite
tower stage.
-/

import Submission.Tower.InfiniteQuotientTower
import Mathlib.RingTheory.Flat.TorsionFree

set_option linter.style.haveILetI false

namespace Submission.Tower

open NumberField

/-- A prime of a tower layer above a rational prime `q` has absolute
ramification index and inertia degree one when `q` splits in the base and all
of its base-field splitting detectors die in the chosen quotient. -/
theorem primeOverQ_abs_split_of_killed
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (Q : ProPQuotient p (MaxUnramifiedProPGaloisGroup F p))
    (T : ProPTowerFromQuotient F p Q)
    (q : ℕ) (hq : q.Prime)
    (hqSplitsF :
      (∀ 𝔭 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
          Module.finrank ℚ F)
    (hKilled :
      ∀ (𝔭 : Ideal (𝓞 F)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
        Q.map (splittingDetectorAt F p 𝔭 hp hne) = 1)
    (j : ℕ) {𝔓 : Ideal (𝓞 (T.L j))}
    (h𝔓 : 𝔓 ∈
      (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 (T.L j))) :
    𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 := by
  let p0 : Ideal ℤ := Ideal.span {(q : ℤ)}
  let 𝔭 : Ideal (𝓞 F) :=
    Ideal.comap (algebraMap (𝓞 F) (𝓞 (T.L j))) 𝔓
  letI : Fact q.Prime := ⟨hq⟩
  letI : p0.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hp0ne : p0 ≠ ⊥ := by
    simpa [p0, Ideal.span_singleton_eq_bot] using
      (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne_zero)
  have h𝔓' : 𝔓 ∈ p0.primesOver (𝓞 (T.L j)) := by
    simpa [p0] using h𝔓
  have h𝔓prime : 𝔓.IsPrime := h𝔓'.1
  have h𝔓liesp0 : 𝔓.LiesOver p0 := h𝔓'.2
  letI : 𝔓.IsPrime := h𝔓prime
  letI : 𝔓.LiesOver p0 := h𝔓liesp0
  have h𝔭prime : 𝔭.IsPrime := by
    dsimp [𝔭]
    infer_instance
  have h𝔭liesp0 : 𝔭.LiesOver p0 := by
    dsimp [𝔭]
    infer_instance
  letI : 𝔭.IsPrime := h𝔭prime
  letI : 𝔭.LiesOver p0 := h𝔭liesp0
  have h𝔭mem : 𝔭 ∈ p0.primesOver (𝓞 F) :=
    ⟨h𝔭prime, h𝔭liesp0⟩
  have h𝔭ne : 𝔭 ≠ ⊥ :=
    Ideal.ne_bot_of_mem_primesOver hp0ne h𝔭mem
  have h𝔓memRel : 𝔓 ∈ 𝔭.primesOver (𝓞 (T.L j)) := by
    refine ⟨h𝔓prime, ?_⟩
    dsimp [𝔭]
    infer_instance
  letI : 𝔓.LiesOver 𝔭 := h𝔓memRel.2
  have hramRel : 𝔓.ramificationIdx (𝓞 F) = 1 :=
    (T.unramified j).unramified_at_finite
      𝔭 𝔓 h𝔭prime h𝔭ne h𝔓memRel
  have hkill :
      Q.map (splittingDetectorAt F p 𝔭 h𝔭prime h𝔭ne) = 1 :=
    hKilled 𝔭 h𝔭prime h𝔭ne (by simpa [p0] using h𝔭mem)
  have hinertRel : 𝔓.inertiaDeg (𝓞 F) = 1 := by
    exact (T.quotientMap_compat j 𝔭 h𝔭prime h𝔭ne).mp
      (by rw [hkill, MonoidHom.map_one]) 𝔓 h𝔓memRel
  have hbase : 𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1 :=
    hqSplitsF.1 𝔭 (by simpa [p0] using h𝔭mem)
  constructor
  · rw [Ideal.ramificationIdx_tower
      (R := ℤ) (S := 𝓞 F) (T := 𝓞 (T.L j))
      (q := 𝔭) (r := 𝔓)]
    simp [hbase.1, hramRel]
  · rw [Ideal.inertiaDeg_tower
      (R := ℤ) (S := 𝓞 F) (T := 𝓞 (T.L j))
      (q := 𝔭) (r := 𝔓)]
    simp [hbase.2, hinertRel]

/-- If every prime above a rational prime has ramification index and inertia
degree one, the number of primes above it is the absolute degree. -/
theorem primesOver_ncard_eq_finrank_of_abs_split
    (K : Type) [Field K] [NumberField K]
    (q : ℕ) (hq : q.Prime)
    (hSplit :
      ∀ 𝔓 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) :
    ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard =
      Module.finrank ℚ K := by
  let p0 : Ideal ℤ := Ideal.span {(q : ℤ)}
  letI : Fact q.Prime := ⟨hq⟩
  letI : p0.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  letI : p0.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  letI : Fintype (p0.primesOver (𝓞 K)) := Fintype.ofFinite _
  calc
    (p0.primesOver (𝓞 K)).ncard =
        ∑ _𝔓 : p0.primesOver (𝓞 K), 1 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      simp
    _ = ∑ 𝔓 : p0.primesOver (𝓞 K),
        𝔓.1.ramificationIdx ℤ * 𝔓.1.inertiaDeg ℤ := by
      apply Finset.sum_congr rfl
      intro 𝔓 _
      have hmem :
          𝔓.1 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
        change 𝔓.1 ∈ p0.primesOver (𝓞 K)
        exact 𝔓.2
      rcases hSplit 𝔓.1 hmem with ⟨he, hf⟩
      simp [he, hf]
    _ = Module.finrank ℤ (𝓞 K) :=
      Ideal.sum_ramification_inertia_eq_finrank p0 (𝓞 K)
    _ = Module.finrank ℚ K := NumberField.RingOfIntegers.rank K

/-- Complete splitting propagates to every finite layer of an infinite
quotient tower when all relevant splitting detectors vanish in the quotient. -/
theorem killedSplitting_in_tower
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (Q : ProPQuotient p (MaxUnramifiedProPGaloisGroup F p))
    (T : ProPTowerFromQuotient F p Q)
    (q : ℕ) (hq : q.Prime)
    (hqSplitsF :
      (∀ 𝔭 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F),
          𝔭.ramificationIdx ℤ = 1 ∧ 𝔭.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F)).ncard =
          Module.finrank ℚ F)
    (hKilled :
      ∀ (𝔭 : Ideal (𝓞 F)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥),
        𝔭 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 F) →
        Q.map (splittingDetectorAt F p 𝔭 hp hne) = 1) :
    ∀ j,
      (∀ 𝔓 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 (T.L j)),
          𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1) ∧
        ((Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver
            (𝓞 (T.L j))).ncard = Module.finrank ℚ (T.L j) := by
  intro j
  have hsplit :
      ∀ 𝔓 ∈ (Ideal.span {(q : ℤ)} : Ideal ℤ).primesOver (𝓞 (T.L j)),
        𝔓.ramificationIdx ℤ = 1 ∧ 𝔓.inertiaDeg ℤ = 1 :=
    fun _ h𝔓 ↦
      primeOverQ_abs_split_of_killed F p Q T q hq
        hqSplitsF hKilled j h𝔓
  exact ⟨hsplit,
    primesOver_ncard_eq_finrank_of_abs_split (T.L j) q hq hsplit⟩

end Submission.Tower
