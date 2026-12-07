import Submission.Obl.RankBigonMatching.Ports

namespace Submission.Obl.RankBigonMatching

variable {D : Type*} {ρ : Equiv.Perm D} {s : List D}

/-- A unique transition from an outer edge to an inner edge leaves one backward
outer interval. Its complement has at most the number of inner edges. -/
theorem backward_run_of_unique_transition [DecidableEq D] (hc : PortCycle ρ s)
    (outer bigon : Finset D) (bound : (s.toFinset \ outer).card ≤ 3)
    (good : ∀ i ∈ s, i ∈ outer → ρ i ∈ outer → i ∈ bigon)
    {b : D} (hb : b ∈ s) (hbo : b ∈ outer) (hnext : ρ b ∉ outer)
    (unique : ∀ i ∈ s, i ∈ outer → ρ i ∉ outer → i = b) :
    ∃ k : ℕ, 0 < k ∧ k ≤ s.length ∧ s.length ≤ k + 3 ∧
      (∀ j : ℕ, j < k → (ρ⁻¹ ^ j) b ∈ outer) ∧
      ∀ j : ℕ, j + 1 < k → (ρ⁻¹ ^ (j + 1)) b ∈ bigon := by
  have hex : ∃ k : ℕ, (ρ⁻¹ ^ k) b ∉ outer :=
    ⟨s.length - 1, by simpa only [hc.inv_pow_pred_length hb] using hnext⟩
  let k : ℕ := Nat.find hex
  have hkle : k ≤ s.length - 1 := Nat.find_min' hex
    (by simpa only [hc.inv_pow_pred_length hb] using hnext)
  have hkbad : (ρ⁻¹ ^ k) b ∉ outer := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra hn
    have hkzero : k = 0 := by omega
    exact hkbad (by simpa [hkzero] using hbo)
  have before : ∀ j : ℕ, j < k → (ρ⁻¹ ^ j) b ∈ outer := by
    intro j hj
    exact Decidable.byContradiction (Nat.find_min hex hj)
  have step (j : ℕ) : ρ ((ρ⁻¹ ^ (j + 1)) b) = (ρ⁻¹ ^ j) b := by
    simp [pow_succ', Equiv.Perm.mul_apply]
  have after : ∀ j : ℕ, k ≤ j → j < s.length → (ρ⁻¹ ^ j) b ∉ outer := by
    intro j hkj
    induction j, hkj using Nat.le_induction with
    | base => intro _; exact hkbad
    | succ j hkj ih =>
      intro hj ho
      have hprev : (ρ⁻¹ ^ j) b ∉ outer := ih (by omega)
      have he : (ρ⁻¹ ^ (j + 1)) b = b :=
        unique _ (hc.inv_pow_mem hb _) ho (by rwa [step])
      have he' : (ρ⁻¹ ^ (j + 1)) b = (ρ⁻¹ ^ 0) b := by simpa using he
      have := hc.inv_pow_injective hb hj hc.positive he'
      omega
  have hcard : s.length - k ≤ (s.toFinset \ outer).card := by
    have hm : Set.MapsTo (fun j : ℕ => (ρ⁻¹ ^ (k + j)) b)
        (↑(Finset.range (s.length - k))) (↑(s.toFinset \ outer)) := by
      intro j hj
      have hj' : j < s.length - k := Finset.mem_range.mp hj
      exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hc.inv_pow_mem hb _),
        after _ (by omega) (by omega)⟩
    have hinj : Set.InjOn (fun j : ℕ => (ρ⁻¹ ^ (k + j)) b)
        (↑(Finset.range (s.length - k))) := by
      intro i hi j hj he
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      have hh := hc.inv_pow_injective hb (by omega : k + i < s.length)
        (by omega : k + j < s.length) he
      omega
    simpa using Finset.card_le_card_of_injOn _ hm hinj
  refine ⟨k, hkpos, by omega, by omega, before, ?_⟩
  intro j hj
  exact good _ (hc.inv_pow_mem hb _) (before _ hj) (by rw [step]; exact before _ (by omega))

/-- With every edge outer, omitting one corner gives a run using the whole cycle. -/
theorem backward_run_of_one_bad_corner (hc : PortCycle ρ s)
    (outer bigon : Finset D) (allOuter : ∀ i ∈ s, i ∈ outer)
    {b : D} (hb : b ∈ s) (good : ∀ i ∈ s, i ≠ b → i ∈ bigon) :
    (∀ j : ℕ, j < s.length → (ρ⁻¹ ^ j) b ∈ outer) ∧
      ∀ j : ℕ, j + 1 < s.length → (ρ⁻¹ ^ (j + 1)) b ∈ bigon := by
  refine ⟨fun j _ => allOuter _ (hc.inv_pow_mem hb _), ?_⟩
  intro j hj
  apply good _ (hc.inv_pow_mem hb _)
  intro he
  have he' : (ρ⁻¹ ^ (j + 1)) b = (ρ⁻¹ ^ 0) b := by simpa using he
  have := hc.inv_pow_injective hb hj hc.positive he'
  omega

/-- Boolean-flag form of the one-break extraction. -/
theorem flag_run_of_one_break [Fintype D] [DecidableEq D] (hc : PortCycle ρ s)
    (O B : D → Bool) (allOuter : ∀ i ∈ s, O i = true)
    (oneBreak : (s.toFinset.filter (fun i => B i = false)).card = 1) :
    ∃ (b : D) (k : ℕ), b ∈ s ∧ 0 < k ∧ k ≤ s.length ∧ s.length ≤ k + 3 ∧
      (∀ j : ℕ, j < k → O ((ρ⁻¹ ^ j) b) = true) ∧
      ∀ j : ℕ, j + 1 < k → B ((ρ⁻¹ ^ (j + 1)) b) = true := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp oneBreak
  have hmem : b ∈ s := by
    have hm : b ∈ s.toFinset.filter (fun i => B i = false) := by rw [hb]; simp
    exact List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
  have hg : ∀ i ∈ s, i ≠ b → B i = true := by
    intro i hi hne
    cases hx : B i with
    | true => rfl
    | false =>
      have hm : i ∈ s.toFinset.filter (fun i => B i = false) := by simp [hi, hx]
      rw [hb, Finset.mem_singleton] at hm
      exact False.elim (hne hm)
  have hr := backward_run_of_one_bad_corner hc
    (Finset.univ.filter (fun i => O i = true))
    (Finset.univ.filter (fun i => B i = true))
    (by simpa using allOuter) hmem (by simpa using hg)
  exact ⟨b, s.length, hmem, hc.positive, le_rfl, by omega,
    by simpa using hr.1, by simpa using hr.2⟩

/-- Boolean-flag form of the one-inner-interval extraction. -/
theorem flag_run_of_unique_transition [Fintype D] [DecidableEq D]
    (hc : PortCycle ρ s) (O B : D → Bool)
    (innerBound : (s.toFinset.filter (fun i => O i = false)).card ≤ 3)
    (oneExit : (s.toFinset.filter (fun i => O i = true ∧ O (ρ i) = false)).card = 1)
    (good : ∀ i ∈ s, O i = true → O (ρ i) = true → B i = true) :
    ∃ (b : D) (k : ℕ), b ∈ s ∧ 0 < k ∧ k ≤ s.length ∧ s.length ≤ k + 3 ∧
      (∀ j : ℕ, j < k → O ((ρ⁻¹ ^ j) b) = true) ∧
      ∀ j : ℕ, j + 1 < k → B ((ρ⁻¹ ^ (j + 1)) b) = true := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp oneExit
  have hm : b ∈ s.toFinset.filter (fun i => O i = true ∧ O (ρ i) = false) := by
    rw [hb]; simp
  obtain ⟨hbs, hbo, hbn⟩ := Finset.mem_filter.mp hm
  have hbe : b ∈ s := List.mem_toFinset.mp hbs
  let outer := Finset.univ.filter (fun i => O i = true)
  let bigon := Finset.univ.filter (fun i => B i = true)
  have hdiff : s.toFinset \ outer = s.toFinset.filter (fun i => O i = false) := by
    ext i
    cases hx : O i <;> simp [outer, hx]
  have hr := backward_run_of_unique_transition hc outer bigon
    (by rwa [hdiff]) (by simpa [outer, bigon] using good) hbe
    (by simpa [outer] using hbo) (by simp [outer, hbn])
    (by
      intro i hi ho hn
      have ho' : O i = true := by simpa [outer] using ho
      have hn' : O (ρ i) = false := by simpa [outer] using hn
      have he : i ∈ s.toFinset.filter (fun i => O i = true ∧ O (ρ i) = false) := by
        simp [hi, ho', hn']
      rw [hb, Finset.mem_singleton] at he
      exact he)
  obtain ⟨k, hk, hki, hkl, ho, hg⟩ := hr
  exact ⟨b, k, hbe, hk, hki, hkl, by simpa [outer] using ho, by simpa [bigon] using hg⟩

end Submission.Obl.RankBigonMatching
