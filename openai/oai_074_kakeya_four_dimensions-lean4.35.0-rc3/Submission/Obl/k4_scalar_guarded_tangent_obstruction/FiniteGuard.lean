import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Exclusion
import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Relax

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open Filter
open scoped Topology

theorem Chart.time_nonneg {p : RawData} {B k : ℕ} {r b h ε : ℝ}
    {truth : Bool} (hN : 1 < p.N k) (hc : Chart p B r b h ε truth k) : 0 ≤ h := by
  obtain ⟨T, n, γ, j, A, C, u, v, J, P, Λ, hc⟩ := hc
  have hT : (2 : ℝ) ^ T ≤ p.N k ^ h := hc.1
  have hone : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  by_contra hh
  have hlt : p.N k ^ h < 1 :=
    (Real.rpow_lt_one_iff_of_pos (by linarith)).2 (Or.inl ⟨hN, lt_of_not_ge hh⟩)
  linarith

/-- If a fixed atlas cost is not available, one fixed positive tolerance
already excludes that cost at every sufficiently late original sample. -/
theorem eventually_not_chart_of_not_known {p : RawData} (hp : Exact p)
    {r b h : ℝ} (hnot : ¬Known p r b h) (B : ℕ) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ¬Chart p B r b h ε false k := by
  by_cases hh : 0 ≤ h
  · by_contra! hbad
    apply hnot
    refine ⟨hh, B, hB, ?_⟩
    intro ε hε
    exact (hbad ε hε).mono fun k hk => hk.relax_false
      (hp.resolution_ge_one k) le_rfl (by linarith) le_rfl
  · refine ⟨1, zero_lt_one, Eventually.of_forall ?_⟩
    intro k hk
    exact hh (hk.time_nonneg (hp.resolution_gt_one k))

/-- A fixed finite family of forbidden costs has one common tolerance and
one common original-sample cutoff. -/
theorem finite_family_chart_exclusion {p : RawData} (hp : Exact p)
    {α : Type*} (s : Finset α) (r h : α → ℝ) (b : ℝ)
    (hnot : ∀ a ∈ s, ¬Known p (r a) b (h a)) (B : ℕ) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop,
      ∀ a ∈ s, ¬Chart p B (r a) b (h a) ε false k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨εa, hεa, hka⟩ := eventually_not_chart_of_not_known hp
      (hnot a (Finset.mem_insert_self _ _)) B hB
    obtain ⟨εs, hεs, hks⟩ := ih (fun a ha => hnot a (Finset.mem_insert_of_mem ha))
    refine ⟨min εa εs, lt_min hεa hεs, ?_⟩
    filter_upwards [hka, hks] with k hka hks a' ha' hc
    have hN : 1 ≤ p.N k := hp.resolution_ge_one k
    rcases Finset.mem_insert.mp ha' with rfl | ha'
    · exact hka (hc.relax_false hN le_rfl le_rfl (min_le_left _ _))
    · exact hks a' ha' (hc.relax_false hN le_rfl le_rfl (min_le_right _ _))

/-- A fixed-complexity exclusion inside any genuine exact problem. The
known-atlas lower bound is established before choosing the sample. -/
theorem finite_guard_of_known_exclusion {p : RawData} (hp : Exact p)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hknown : ∀ r h : ℝ, 0 ≤ r → r < p.L → Known p r p.L h → κ * r - δ / 4 < h)
    (B : ℕ) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ r h : ℝ, 0 ≤ r → r < p.L →
      h ≤ κ * r - δ → ¬Chart p B r p.L h ε false k := by
  classical
  let t : ℝ := δ / (4 * κ)
  have ht : 0 < t := div_pos hδ (mul_pos (by norm_num) hκ)
  have hκt : κ * t = δ / 4 := by
    dsimp [t]
    field_simp [hκ.ne']
  let s : Finset ℕ :=
    (Finset.range (⌊p.L / t⌋₊ + 1)).filter (fun (j : ℕ) => (j : ℝ) * t < p.L)
  have hnot : ∀ j ∈ s, ¬Known p ((j : ℝ) * t) p.L
      (κ * ((j : ℝ) * t) - δ / 2) := by
    intro j hj hk
    have hcost := hknown ((j : ℝ) * t) (κ * ((j : ℝ) * t) - δ / 2)
      (mul_nonneg (Nat.cast_nonneg _) ht.le) (Finset.mem_filter.mp hj).2 hk
    linarith
  obtain ⟨ε, hε, hk⟩ := finite_family_chart_exclusion hp s
    (fun j => (j : ℝ) * t) (fun j => κ * ((j : ℝ) * t) - δ / 2) p.L hnot B hB
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hk] with k hk r h hr hr1 hh hc
  let j : ℕ := ⌊r / t⌋₊
  have hjle : (j : ℝ) * t ≤ r := by
    have hf := Nat.floor_le (div_nonneg hr ht.le)
    exact (le_div_iff₀ ht).mp hf
  have hjlt : r < (j : ℝ) * t + t := by
    have hf := Nat.lt_floor_add_one (r / t)
    have hm := (div_lt_iff₀ ht).mp hf
    simpa only [add_mul, one_mul] using hm
  have hjbound : j ≤ ⌊p.L / t⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right hr1.le ht.le)
  have hjs : j ∈ s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by omega), hjle.trans_lt hr1⟩
  have htime : h ≤ κ * ((j : ℝ) * t) - δ / 2 := by
    have hm := mul_lt_mul_of_pos_left hjlt hκ
    nlinarith
  exact hk j hjs (hc.relax_false (hp.resolution_ge_one k)
    hjle htime le_rfl)

/-- A near-optimal genuine remaining problem has its own finite guard.
The strict horizon gap is checked in that exact problem before sampling. -/
theorem CriticalSequence.finite_guard_in_class (c : CriticalSequence) (i : ℕ)
    {p : RawData} (hp : Exact p) (hpd : p.d ≤ c.D₀ i)
    (hpS : p.S = c.S₀) (hpU : p.U = c.η * p.L)
    {δ : ℝ} (hδ : 0 < δ) (hb : 0 < c.b i)
    (hgap : c.b i * p.L - δ / 4 < Horizon p) (B : ℕ) (hB : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ r h : ℝ, 0 ≤ r → r < p.L →
      h ≤ c.b i * r - δ → ¬Chart p B r p.L h ε false k := by
  apply finite_guard_of_known_exclusion hp hb hδ ?_ B hB
  intro r h hr hrL hknown
  have hbudget := c.known_budget_in_class i hp hpd hpS hpU hr hrL hrL.le le_rfl hknown
  linarith only [hbudget, hgap]

/-- The exclusion cutoff is taken inside the original exact sequence,
after the outer stage and the finite complexity exponent are fixed. -/
theorem CriticalSequence.eventually_finite_guard (c : CriticalSequence)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ B : ℕ, 1 ≤ B → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ k in atTop, ∀ r h : ℝ, 0 ≤ r → r < 1 →
        h ≤ c.κ * r - δ → ¬Chart (c.p i) B r 1 h ε false k := by
  filter_upwards [c.eventually_known_cost_gt (show 0 < δ / 4 by linarith)] with i hi B hB
  have hexclusion : ∀ r h : ℝ, 0 ≤ r → r < (c.p i).L →
      Known (c.p i) r (c.p i).L h → c.κ * r - δ / 4 < h := by
    simpa only [c.length_eq_one i] using hi
  obtain ⟨ε, hε, hk⟩ := finite_guard_of_known_exclusion (c.exact i)
    c.κ_pos hδ hexclusion B hB
  exact ⟨ε, hε, by simpa only [c.length_eq_one i] using hk⟩

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
