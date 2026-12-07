import Mathlib

open Polynomial Filter Topology ProbabilityTheory MeasureTheory
open scoped ENNReal

private def putnam_1976_b3_prefix {Ω : Type*} {n : ℕ}
    (events : Fin n → Set Ω) : ℕ → Set Ω
  | 0 => Set.univ
  | k + 1 =>
      if hk : k < n then putnam_1976_b3_prefix events k ∩ events ⟨k, hk⟩
      else putnam_1976_b3_prefix events k

private lemma putnam_1976_b3_prefix_succ {Ω : Type*} {n k : ℕ}
    (events : Fin n → Set Ω) (hk : k < n) :
    putnam_1976_b3_prefix events (k + 1) =
      putnam_1976_b3_prefix events k ∩ events ⟨k, hk⟩ := by
  simp [putnam_1976_b3_prefix, hk]

private lemma putnam_1976_b3_mem_prefix_iff {Ω : Type*} {n k : ℕ}
    (events : Fin n → Set Ω) (hk : k ≤ n) (ω : Ω) :
    ω ∈ putnam_1976_b3_prefix events k ↔
      ∀ i : Fin n, (i : ℕ) < k → ω ∈ events i := by
  induction k with
  | zero =>
      simp [putnam_1976_b3_prefix]
  | succ k ih =>
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [putnam_1976_b3_prefix_succ events hkn]
      constructor
      · intro h i hi
        rcases h with ⟨hp, he⟩
        have hle : (i : ℕ) ≤ k := Nat.le_of_lt_succ hi
        rcases lt_or_eq_of_le hle with hik | hik
        · exact (ih (Nat.le_of_lt hkn)).1 hp i hik
        · subst hik
          simpa using he
      · intro h
        constructor
        · exact (ih (Nat.le_of_lt hkn)).2 fun i hi => h i (Nat.lt_succ_of_lt hi)
        · exact h ⟨k, hkn⟩ (Nat.lt_succ_self k)

private lemma putnam_1976_b3_prefix_eq_iInter {Ω : Type*} {n : ℕ}
    (events : Fin n → Set Ω) :
    putnam_1976_b3_prefix events n = ⋂ i : Fin n, events i := by
  ext ω
  rw [putnam_1976_b3_mem_prefix_iff events le_rfl ω]
  simp

private lemma putnam_1976_b3_prefix_measurable_generate {Ω : Type*}
    [MeasurableSpace Ω] {n : ℕ} (events : Fin n → Set Ω) :
    ∀ k : ℕ, k ≤ n →
      MeasurableSet[MeasurableSpace.generateFrom
        (Set.image events {j : Fin n | (j : ℤ) < (k : ℤ)})]
        (putnam_1976_b3_prefix events k)
  | 0, _ => by
      simp [putnam_1976_b3_prefix]
  | k + 1, hk => by
      have hkn : k < n := Nat.lt_of_succ_le hk
      rw [putnam_1976_b3_prefix_succ events hkn]
      have hsubset :
          Set.image events {j : Fin n | (j : ℤ) < (k : ℤ)} ⊆
            Set.image events {j : Fin n | (j : ℤ) < ((k + 1 : ℕ) : ℤ)} := by
        intro s hs
        rcases hs with ⟨j, hj, rfl⟩
        refine ⟨j, ?_, rfl⟩
        simpa using (lt_trans hj (show (k : ℤ) < ((k + 1 : ℕ) : ℤ) by omega))
      have hp :
          MeasurableSet[MeasurableSpace.generateFrom
            (Set.image events {j : Fin n | (j : ℤ) < ((k + 1 : ℕ) : ℤ)})]
            (putnam_1976_b3_prefix events k) :=
        (MeasurableSpace.generateFrom_mono hsubset) _
          (putnam_1976_b3_prefix_measurable_generate events k (Nat.le_of_lt hkn))
      have he :
          MeasurableSet[MeasurableSpace.generateFrom
            (Set.image events {j : Fin n | (j : ℤ) < ((k + 1 : ℕ) : ℤ)})]
            (events ⟨k, hkn⟩) :=
        MeasurableSpace.measurableSet_generateFrom
          ⟨⟨k, hkn⟩, by exact_mod_cast Nat.lt_succ_self k, rfl⟩
      exact hp.inter he

private lemma putnam_1976_b3_real_recurrence_bound
    (N : ℕ) (a : ℝ) (ha0 : 0 ≤ a)
    (u P : ℕ → ℝ)
    (hu01 : u 0 = 1 ∧ u 1 = 1 - a)
    (huk : ∀ k ≥ 1, u (k + 1) = u k - a * u (k - 1))
    (hupos : ∀ k : ℕ, u k > 0)
    (hP0 : P 0 = 1)
    (hP1 : u 1 ≤ P 1)
    (hrec : ∀ k : ℕ, 1 ≤ k → k < N → P (k + 1) ≥ P k - a * P (k - 1)) :
    u N ≤ P N := by
  have hmain :
      ∀ k : ℕ, k ≤ N →
        u k ≤ P k ∧ (k = 0 ∨ P k * u (k - 1) ≥ P (k - 1) * u k) := by
    intro k hkN
    induction k with
    | zero =>
        constructor
        · nlinarith [hP0, hu01.1]
        · exact Or.inl rfl
    | succ k ih =>
        have hkN' : k ≤ N := Nat.le_trans (Nat.le_succ k) hkN
        rcases ih hkN' with ⟨hlower, hratio_or⟩
        by_cases hk0 : k = 0
        · subst hk0
          constructor
          · exact hP1
          · right
            nlinarith [hP0, hu01.1, hP1]
        · have hkpos : 1 ≤ k := Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hk0)
          have hkltN : k < N := Nat.lt_of_succ_le hkN
          rcases hratio_or with hzero | hratio
          · exact False.elim (hk0 hzero)
          have hrec_k : P (k + 1) ≥ P k - a * P (k - 1) := hrec k hkpos hkltN
          have huk_k : u (k + 1) = u k - a * u (k - 1) := huk k hkpos
          have hstep_alg : (P k - a * P (k - 1)) * u k ≥ P k * u (k + 1) := by
            rw [huk_k]
            nlinarith [hratio, ha0]
          have hstep_left : (P k - a * P (k - 1)) * u k ≤ P (k + 1) * u k := by
            exact mul_le_mul_of_nonneg_right hrec_k (le_of_lt (hupos k))
          have hratio_succ : P (k + 1) * u k ≥ P k * u (k + 1) :=
            hstep_alg.trans hstep_left
          have hlower_mul : u k * u (k + 1) ≤ P k * u (k + 1) := by
            exact mul_le_mul_of_nonneg_right hlower (le_of_lt (hupos (k + 1)))
          constructor
          · nlinarith [hratio_succ, hlower_mul, hupos k]
          · exact Or.inr hratio_succ
  exact (hmain N le_rfl).1

/--
Suppose that we have $n$ events $A_1, \dots, A_n$, each of which has probability at least $1 - a$ of occufring, where $a < 1/4$. Further suppose that $A_i$ and $A_j$ are mutually independent if $|i-j| > 1$, although $A_i$ and $A_{i+1}$ may be dependent. Assume as known that the recurrence $u_{k+1} = u_k - au_{k-1}$, $u_0 = 1, u_1 = 1-a$ defines positive real numbers $u_k$ for $k = 0,1,\dots$. Show that the probability of all $A_1, \dots, A_n$ occurring is at least $u_n$.
-/
theorem putnam_1976_b3
(Ω : Type*)
[MeasurableSpace Ω]
(μ : Measure Ω)
[IsProbabilityMeasure μ]
(n : ℕ)
(hn : n ≥ 1)
(a : ℝ)
(ha : 0 ≤ a ∧ a < 1/4)
(u : ℕ → ℝ)
(hu01 : u 0 = 1 ∧ u 1 = 1 - a)
(huk : ∀ k ≥ 1, u (k + 1) = u k - a * (u (k-1)))
(hupos : ∀ k : ℕ, u k > 0)
(events : Fin n → Set Ω)
(heventsmeas : ∀ i : Fin n, MeasurableSet (events i))
(heventsprob : ∀ i : Fin n, μ (events i) ≥ ENNReal.ofReal (1 - a))
(heventsindep : ∀ i : Fin n,
  ProbabilityTheory.Indep (MeasurableSpace.generateFrom {events i})
    (MeasurableSpace.generateFrom (Set.image events {j : Fin n | (j : ℤ) < (i : ℤ) - 1})) μ)
: μ (⋂ i : Fin n, events i) ≥ ENNReal.ofReal (u n) :=
by
  classical
  let E : ℕ → Set Ω := putnam_1976_b3_prefix events
  let P : ℕ → ℝ := fun k => (μ (E k)).toReal
  have hP0 : P 0 = 1 := by
    simp [P, E, putnam_1976_b3_prefix]
  have h1a_nonneg : 0 ≤ 1 - a := by linarith [ha.2]
  have hnpos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hnpos⟩
  have hE1 : E 1 = events i0 := by
    dsimp [E, i0]
    rw [putnam_1976_b3_prefix_succ events hnpos]
    simp [putnam_1976_b3_prefix]
  have hP1 : u 1 ≤ P 1 := by
    have hprob : ENNReal.ofReal (1 - a) ≤ μ (E 1) := by
      simpa [hE1] using heventsprob i0
    have hto := ENNReal.toReal_mono (measure_ne_top μ (E 1)) hprob
    rw [hu01.2]
    simpa [P, ENNReal.toReal_ofReal h1a_nonneg] using hto
  have hrecP : ∀ k : ℕ, 1 ≤ k → k < n → P (k + 1) ≥ P k - a * P (k - 1) := by
    intro k hkpos hklt
    let ik : Fin n := ⟨k, hklt⟩
    have hkm1lt : k - 1 < n := by omega
    let im1 : Fin n := ⟨k - 1, hkm1lt⟩
    have hEk_succ : E (k + 1) = E k ∩ events ik := by
      dsimp [E, ik]
      rw [putnam_1976_b3_prefix_succ events hklt]
    have hEk : E k = E (k - 1) ∩ events im1 := by
      have hs := putnam_1976_b3_prefix_succ events hkm1lt
      have hk_sub_add : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
      dsimp [E, im1]
      simpa [hk_sub_add] using hs
    have hsplitENN :
        μ (E (k + 1)) + μ (E k \ events ik) = μ (E k) := by
      have h := measure_inter_add_diff (μ := μ) (E k) (heventsmeas ik)
      simpa [hEk_succ] using h
    let badR : ℝ := (μ (E k \ events ik)).toReal
    have hsplitReal : P (k + 1) + badR = P k := by
      have htop1 : μ (E (k + 1)) ≠ ∞ := measure_ne_top μ (E (k + 1))
      have htop2 : μ (E k \ events ik) ≠ ∞ := measure_ne_top μ (E k \ events ik)
      calc
        P (k + 1) + badR =
            (μ (E (k + 1)) + μ (E k \ events ik)).toReal := by
          rw [ENNReal.toReal_add htop1 htop2]
        _ = P k := by
          rw [hsplitENN]
    have hbad_subset : E k \ events ik ⊆ E (k - 1) ∩ (events ik)ᶜ := by
      intro ω hω
      rcases hω with ⟨hωE, hωnot⟩
      have hprev : ω ∈ E (k - 1) ∧ ω ∈ events im1 := by
        simpa [hEk] using hωE
      exact ⟨hprev.1, hωnot⟩
    have hbad_mono :
        μ (E k \ events ik) ≤ μ (E (k - 1) ∩ (events ik)ᶜ) :=
      measure_mono hbad_subset
    have hAcomp_gen :
        MeasurableSet[MeasurableSpace.generateFrom {events ik}] (events ik)ᶜ := by
      exact (MeasurableSpace.measurableSet_generateFrom (by simp)).compl
    have hsmall :
        MeasurableSet[MeasurableSpace.generateFrom
          (Set.image events {j : Fin n | (j : ℤ) < ((k - 1 : ℕ) : ℤ)})]
          (E (k - 1)) := by
      dsimp [E]
      exact putnam_1976_b3_prefix_measurable_generate events (k - 1) (by omega)
    have hsubset_gen :
        Set.image events {j : Fin n | (j : ℤ) < ((k - 1 : ℕ) : ℤ)} ⊆
          Set.image events {j : Fin n | (j : ℤ) < (ik : ℤ) - 1} := by
      intro s hs
      rcases hs with ⟨j, hj, rfl⟩
      refine ⟨j, ?_, rfl⟩
      have hkcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hj' : (j : ℤ) < (k : ℤ) - 1 := by
        simpa [hkcast] using hj
      simpa [ik] using hj'
    have hEprev_gen :
        MeasurableSet[MeasurableSpace.generateFrom
          (Set.image events {j : Fin n | (j : ℤ) < (ik : ℤ) - 1})]
          (E (k - 1)) :=
      (MeasurableSpace.generateFrom_mono hsubset_gen) _ hsmall
    have hindeq_left :
        μ ((events ik)ᶜ ∩ E (k - 1)) =
          μ (events ik)ᶜ * μ (E (k - 1)) :=
      ((ProbabilityTheory.Indep_iff _ _ μ).1 (heventsindep ik))
        (events ik)ᶜ (E (k - 1)) hAcomp_gen hEprev_gen
    have hindeq :
        μ (E (k - 1) ∩ (events ik)ᶜ) =
          μ (events ik)ᶜ * μ (E (k - 1)) := by
      simpa [Set.inter_comm] using hindeq_left
    have hsubENN : (1 : ℝ≥0∞) - ENNReal.ofReal (1 - a) = ENNReal.ofReal a := by
      have h := (ENNReal.ofReal_sub (1 : ℝ) h1a_nonneg).symm
      simpa using h
    have hAcomp_le : μ (events ik)ᶜ ≤ ENNReal.ofReal a := by
      calc
        μ (events ik)ᶜ = 1 - μ (events ik) := by
          simpa using
            (measure_compl (μ := μ) (heventsmeas ik) (measure_ne_top μ (events ik)))
        _ ≤ 1 - ENNReal.ofReal (1 - a) := tsub_le_tsub_left (heventsprob ik) 1
        _ = ENNReal.ofReal a := hsubENN
    have hbadENN_le : μ (E k \ events ik) ≤ ENNReal.ofReal a * μ (E (k - 1)) := by
      calc
        μ (E k \ events ik) ≤ μ (E (k - 1) ∩ (events ik)ᶜ) := hbad_mono
        _ = μ (events ik)ᶜ * μ (E (k - 1)) := hindeq
        _ ≤ ENNReal.ofReal a * μ (E (k - 1)) := mul_le_mul_left hAcomp_le _
    have hbadR_le : badR ≤ a * P (k - 1) := by
      have hright_ne_top : ENNReal.ofReal a * μ (E (k - 1)) ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ (E (k - 1)))
      have hto := ENNReal.toReal_mono hright_ne_top hbadENN_le
      simpa [badR, P, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.1] using hto
    linarith
  have hPn : u n ≤ P n :=
    putnam_1976_b3_real_recurrence_bound n a ha.1 u P hu01 huk hupos hP0 hP1 hrecP
  have htarget : E n = ⋂ i : Fin n, events i := by
    dsimp [E]
    exact putnam_1976_b3_prefix_eq_iInter events
  have hreal : u n ≤ (μ (⋂ i : Fin n, events i)).toReal := by
    simpa [P, htarget] using hPn
  exact ENNReal.ofReal_le_of_le_toReal hreal
