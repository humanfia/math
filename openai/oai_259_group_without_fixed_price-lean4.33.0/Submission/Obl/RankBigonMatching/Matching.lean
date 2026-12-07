import Submission.Obl.RankBigonMatching.Bigons

set_option autoImplicit false

namespace Submission.Obl.RankBigonMatching

variable {D B G V : Type*} [Group G]

/-- A cyclic match, with the coefficient following every exterior letter. -/
def FullMatch (q : D → Option V) (p : Option V → List D) (l : D → B × Bool)
    (δ : D → G) (ρ : Equiv.Perm D) (v : V) (a b : D) : Prop :=
  q a = none ∧ q b = some v ∧ (p none).length = (p (some v)).length ∧
    ∀ j : ℕ, j < (p none).length →
      l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2) ∧
      δ ((ρ ^ j) a) = (δ ((ρ⁻¹ ^ (j + 1)) b))⁻¹

/-- A match omitting at most three ports of an inner vertex. -/
def LongMatch (q : D → Option V) (p : Option V → List D) (l : D → B × Bool)
    (δ : D → G) (ρ : Equiv.Perm D) (v : V) (a b : D) (k : ℕ) : Prop :=
  q a = none ∧ q b = some v ∧ 0 < k ∧ k ≤ (p none).length ∧
    k ≤ (p (some v)).length ∧ (p (some v)).length ≤ k + 3 ∧
    (∀ j : ℕ, j < k →
      l ((ρ ^ j) a) = ((l ((ρ⁻¹ ^ j) b)).1, !(l ((ρ⁻¹ ^ j) b)).2)) ∧
    ∀ j : ℕ, j + 1 < k → δ ((ρ ^ j) a) = (δ ((ρ⁻¹ ^ (j + 1)) b))⁻¹

variable {ρ α φ : Equiv.Perm D}

/-- Injective pairing bounds a bigon run by the number of outer ports. -/
theorem paired_run_length_le {s t : List D} (hin : PortCycle ρ s)
    (hout : PortCycle ρ t) {b : D} (hb : b ∈ s) (ha : α b ∈ t)
    {k : ℕ} (hk : k ≤ s.length)
    (hpair : ∀ j : ℕ, j < k → (ρ ^ j) (α b) = α ((ρ⁻¹ ^ j) b)) :
    k ≤ t.length := by
  classical
  have hc := Finset.card_le_card_of_injOn (s := Finset.range k) (t := t.toFinset)
    (fun j : ℕ => (ρ ^ j) (α b))
    (by
      intro j hj
      exact List.mem_toFinset.mpr (hout.pow_mem ha j))
    (by
      intro i hi j hj he
      have hi' : i < k := Finset.mem_range.mp hi
      have hj' : j < k := Finset.mem_range.mp hj
      change (ρ ^ i) (α b) = (ρ ^ j) (α b) at he
      rw [hpair i hi', hpair j hj'] at he
      exact hin.inv_pow_injective hb (by change i < s.length; omega)
        (by change j < s.length; omega) (α.injective he))
  simpa only [Finset.card_range, List.toFinset_card_of_nodup hout.nodup] using hc

/-- Pairing whole rotation cycles gives equal lengths. -/
theorem paired_cycles_length_eq {s t : List D} (hin : PortCycle ρ s)
    (hout : PortCycle ρ t) {b : D} (hb : b ∈ s) (ha : α b ∈ t)
    (hpair : ∀ j : ℕ, (ρ ^ j) (α b) = α ((ρ⁻¹ ^ j) b)) :
    t.length = s.length := by
  have hle : s.length ≤ t.length :=
    paired_run_length_le hin hout hb ha le_rfl (fun j _ => hpair j)
  have hip : (ρ⁻¹ ^ s.length) b = b := by
    rw [inv_pow, Equiv.Perm.inv_eq_iff_eq, hin.pow_length hb]
  have hop : (ρ ^ s.length) (α b) = α b := by rw [hpair, hip]
  have hp : Function.IsPeriodicPt ρ s.length (α b) := by
    simpa only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow] using hop
  have hge := hp.minimalPeriod_le hin.positive
  rw [hout.minimalPeriod_eq_length ha] at hge
  exact le_antisymm hge hle

variable {q : D → Option V} {p : Option V → List D}
    {l : D → B × Bool} {δ : D → G}

/-- The raw port membership convention used by the frozen statement. -/
theorem longMatch_of_bigon_run
    (hcycle : ∀ v, PortCycle ρ (p v))
    (hmem : ∀ v i, i ∈ p v ↔ q i = v)
    (hα : ∀ i, α (α i) = i)
    (hl : ∀ i, l (α i) = ((l i).1, !(l i).2)) (hφ : φ = α * ρ)
    (hface : ∀ i, ((List.range (Function.minimalPeriod φ i)).map
      (fun j => δ ((φ ^ j) i))).prod = 1) (hn : ∀ i, φ i ≠ i)
    {v : V} {b : D} {k : ℕ} (hb : q b = some v) (ha : q (α b) = none)
    (hk : 0 < k) (hki : k ≤ (p (some v)).length)
    (hkl : (p (some v)).length ≤ k + 3)
    (hbigon : ∀ j : ℕ, j + 1 < k →
      φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b) :
    LongMatch q p l δ ρ v (α b) b k := by
  have hin := (hmem (some v) b).mpr hb
  have hout := (hmem none (α b)).mpr ha
  have hpair := bigon_run_pairing hα hφ b k hbigon
  have hko := paired_run_length_le (hcycle (some v)) (hcycle none) hin hout hki hpair
  have hread := bigon_run_read l δ hα hl hφ hface hn b k hbigon
  exact ⟨ha, hb, hk, hko, hki, hkl, hread.1, hread.2⟩

/-- If every corner of an inner cycle is a bigon, it matches the whole outer cycle. -/
theorem fullMatch_of_all_bigons
    (hcycle : ∀ v, PortCycle ρ (p v))
    (hmem : ∀ v i, i ∈ p v ↔ q i = v)
    (hα : ∀ i, α (α i) = i)
    (hl : ∀ i, l (α i) = ((l i).1, !(l i).2)) (hφ : φ = α * ρ)
    (hface : ∀ i, ((List.range (Function.minimalPeriod φ i)).map
      (fun j => δ ((φ ^ j) i))).prod = 1) (hn : ∀ i, φ i ≠ i)
    {v : V} {b : D} (hb : q b = some v) (ha : q (α b) = none)
    (hbigon : ∀ i, q i = some v → φ (φ i) = i) :
    FullMatch q p l δ ρ v (α b) b := by
  have hin := (hmem (some v) b).mpr hb
  have hout := (hmem none (α b)).mpr ha
  have hall : ∀ k j : ℕ, j + 1 < k →
      φ (φ ((ρ⁻¹ ^ (j + 1)) b)) = (ρ⁻¹ ^ (j + 1)) b := by
    intro k j hj
    apply hbigon
    exact (hmem (some v) _).mp ((hcycle (some v)).inv_pow_mem hin _)
  have hpair : ∀ j : ℕ, (ρ ^ j) (α b) = α ((ρ⁻¹ ^ j) b) := by
    intro j
    exact bigon_run_pairing hα hφ b (j + 1) (hall (j + 1)) j (by omega)
  have he := paired_cycles_length_eq (hcycle (some v)) (hcycle none) hin hout hpair
  have hread := bigon_run_read l δ hα hl hφ hface hn b ((p none).length + 1)
    (hall ((p none).length + 1))
  refine ⟨ha, hb, he, ?_⟩
  intro j hj
  exact ⟨hread.1 j (by omega), hread.2 j (by omega)⟩

/-- Strings paired to distinct inner vertices have disjoint outer occurrences. -/
theorem paired_runs_disjoint
    (hcycle : ∀ v, PortCycle ρ (p v))
    (hmem : ∀ v i, i ∈ p v ↔ q i = v)
    {v w : V} {b c : D} {k m : ℕ} (hvw : v ≠ w)
    (hb : q b = some v) (hc : q c = some w)
    (hpairb : ∀ j : ℕ, j < k → (ρ ^ j) (α b) = α ((ρ⁻¹ ^ j) b))
    (hpairc : ∀ j : ℕ, j < m → (ρ ^ j) (α c) = α ((ρ⁻¹ ^ j) c)) :
    ∀ i j : ℕ, i < k → j < m → (ρ ^ i) (α b) ≠ (ρ ^ j) (α c) := by
  intro i j hi hj he
  rw [hpairb i hi, hpairc j hj] at he
  have he' := congrArg q (α.injective he)
  have hv : q ((ρ⁻¹ ^ i) b) = some v :=
    (hmem (some v) _).mp ((hcycle (some v)).inv_pow_mem ((hmem (some v) b).mpr hb) i)
  have hw : q ((ρ⁻¹ ^ j) c) = some w :=
    (hmem (some w) _).mp ((hcycle (some w)).inv_pow_mem ((hmem (some w) c).mpr hc) j)
  rw [hv, hw] at he'
  exact hvw (Option.some.inj he')

end Submission.Obl.RankBigonMatching
