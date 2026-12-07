import Submission.Obl.k4_subcritical_endpoint_native_pairing.NativeEntries
import Submission.Obl.k4_subcritical_endpoint_native_pairing.NativeParameters
import Submission.Obl.k4_subcritical_endpoint_native_pairing.Blocks
import Submission.Obl.k4_fixed_menu_density_pruning.ParentIncidences

namespace Submission.Obl.k4_subcritical_endpoint_native_pairing

open Set MeasureTheory Filter
open Submission.Obl.k4_critical_intercept_concentration.Data

noncomputable section

abbrev ParameterDomain := (ℤ × (Fin 2 → ℤ)) × ℤ

namespace Data

variable {α : Type} [MeasurableSpace α]

def parameterDomainReader (cfg : Data α) (k : ℕ) (s M : ℝ)
    (p : α × ℝ) : ParameterDomain :=
  ((⌊cfg.b k p.1 3 / cfg.N k ^ (-M)⌋,
    ![⌊cfg.b k p.1 0 / cfg.parameterWidth k s⌋,
      ⌊cfg.b k p.1 1 / cfg.parameterWidth k s⌋]),
    ⌊p.2 / cfg.timeLength k s⌋)

def nativeDomainTag (cfg : Data α) (k : ℕ) (s : ℝ)
    (e : NativeParameterIndex (cfg.n k s)) : ParameterDomain :=
  ((e.2.1, e.2.2), (cfg.j k s e.1 : ℕ))

def nativeParameterLines (cfg : Data α) (k : ℕ) (s M : ℝ)
    (e : NativeParameterIndex (cfg.n k s)) : Set α :=
  {l | l ∈ cfg.B k s e.1 ∧
    l ∈ goodOriginalLines (cfg.b k) (2 * cfg.K k) (cfg.N k ^ (-M)) ∧
    ⌊cfg.b k l 3 / cfg.N k ^ (-M)⌋ = e.2.1 ∧
    ![⌊cfg.b k l 0 / cfg.parameterWidth k s⌋,
      ⌊cfg.b k l 1 / cfg.parameterWidth k s⌋] = e.2.2}

def nativeParameterEvent (cfg : Data α) (k : ℕ) (s M : ℝ)
    (e : NativeParameterIndex (cfg.n k s)) : Set (α × ℝ) :=
  cfg.nativeParameterLines k s M e ×ˢ halfOpenTimeBlock (cfg.T k s) (cfg.j k s e.1)

variable {cfg : Data α}

theorem measurable_parameterDomainReader {k : ℕ} {s M : ℝ}
    (hb : Measurable (cfg.b k)) : Measurable (cfg.parameterDomainReader k s M) := by
  have hvel : Measurable (fun l => (⌊cfg.b k l 3 / cfg.N k ^ (-M)⌋ : ℤ)) := by fun_prop
  have hsq : Measurable (fun l => (![⌊cfg.b k l 0 / cfg.parameterWidth k s⌋,
      ⌊cfg.b k l 1 / cfg.parameterWidth k s⌋] : Fin 2 → ℤ)) := by
    apply measurable_pi_iff.mpr
    intro e
    fin_cases e <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  exact ((hvel.comp measurable_fst).prodMk (hsq.comp measurable_fst)).prodMk (by fun_prop)

theorem NativeLevel.measurableSet_nativeParameterLines (h : cfg.Prepared) {k : ℕ} {s M : ℝ}
    (a : cfg.NativeLevel k s) (e : NativeParameterIndex (cfg.n k s)) :
    MeasurableSet (cfg.nativeParameterLines k s M e) := by
  have hb := (h.basic k).1
  have hvel : Measurable (fun l => (⌊cfg.b k l 3 / cfg.N k ^ (-M)⌋ : ℤ)) := by fun_prop
  have hsq : Measurable (fun l => (![⌊cfg.b k l 0 / cfg.parameterWidth k s⌋,
      ⌊cfg.b k l 1 / cfg.parameterWidth k s⌋] : Fin 2 → ℤ)) := by
    apply measurable_pi_iff.mpr
    intro r
    fin_cases r <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> fun_prop
  exact (a.fitted_measurable e.1).inter
    ((measurableSet_goodOriginalLines hb _ _).inter
      ((measurableSet_eq_fun hvel measurable_const).inter
        (measurableSet_eq_fun hsq measurable_const)))

theorem NativeLevel.measurableSet_nativeParameterEvent (h : cfg.Prepared) {k : ℕ} {s M : ℝ}
    (a : cfg.NativeLevel k s) (e : NativeParameterIndex (cfg.n k s)) :
    MeasurableSet (cfg.nativeParameterEvent k s M e) :=
  (a.measurableSet_nativeParameterLines h e).prod (measurableSet_halfOpenTimeBlock _ _)

theorem nativeParameterEvent_subset_domain {k : ℕ} {s M : ℝ}
    (e : NativeParameterIndex (cfg.n k s)) :
    cfg.nativeParameterEvent k s M e ⊆
      {p | cfg.parameterDomainReader k s M p = cfg.nativeDomainTag k s e} := by
  intro p hp
  apply Prod.ext
  · exact Prod.ext hp.1.2.2.1 hp.1.2.2.2
  · exact halfOpenTimeBlock_code _ _ hp.2

theorem NativeLevel.nativeParameterEvent_disjoint {k : ℕ} {s M : ℝ}
    (a : cfg.NativeLevel k s) : Pairwise (fun e e' =>
      Disjoint (cfg.nativeParameterEvent k s M e) (cfg.nativeParameterEvent k s M e')) := by
  rintro ⟨i, v, q⟩ ⟨i', v', q'⟩ hne
  apply Set.disjoint_left.mpr
  intro p hp hp'
  by_cases hi : i = i'
  · subst i'
    have hv : v = v' := hp.1.2.2.1.symm.trans hp'.1.2.2.1
    have hq : q = q' := hp.1.2.2.2.symm.trans hp'.1.2.2.2
    subst v'
    subst q'
    exact hne rfl
  · by_cases hj : cfg.j k s i = cfg.j k s i'
    · exact Set.disjoint_left.mp (a.assignments.disjoint i i' hi hj)
        (a.assignments.fitted_subset i hp.1.1) (a.assignments.fitted_subset i' hp'.1.1)
    · exact Set.disjoint_left.mp (halfOpenTimeBlock_disjoint (cfg.T k s) hj) hp.2 hp'.2

/-- The original law loses no mass when its native table uses half-open blocks. -/
theorem NativeLevel.nativeParameterEvents_cover (h : cfg.Prepared) {k : ℕ} {s M : ℝ}
    (a : cfg.NativeLevel k s) (hMe : M ≤ cfg.e₀)
    (S : Finset (NativeParameterIndex (cfg.n k s)))
    (hS : ∀ i l, l ∈ cfg.B k s i →
      l ∈ goodOriginalLines (cfg.b k) (2 * cfg.K k) (cfg.N k ^ (-M)) →
      (⟨i, ⟨⌊cfg.b k l 3 / cfg.N k ^ (-M)⌋,
        ![⌊cfg.b k l 0 / cfg.parameterWidth k s⌋,
          ⌊cfg.b k l 1 / cfg.parameterWidth k s⌋]⟩⟩ : NativeParameterIndex (cfg.n k s)) ∈ S) :
    ∀ᵐ p ∂cfg.μ k, ∃ e ∈ S, p ∈ cfg.nativeParameterEvent k s M e := by
  have hboundary (j : Fin (2 ^ cfg.T k s)) :
      ∀ᵐ p ∂cfg.μ k, p.2 ≠ ((j : ℝ) + 1) / (2 : ℝ) ^ cfg.T k s :=
    (Measure.absolutelyContinuous_of_le_smul (h.basic k).2.2.2.1).ae_le
      (Submission.Obl.k4_fixed_menu_density_pruning.ae_time_ne (cfg.ν k) _)
  filter_upwards [a.assignments.covers, a.original_good_lines_ae h hMe,
    ae_all_iff.mpr hboundary] with p hp hgood htime
  obtain ⟨i, hi, ht⟩ := hp
  refine ⟨⟨i, ⟨⌊cfg.b k p.1 3 / cfg.N k ^ (-M)⌋,
      ![⌊cfg.b k p.1 0 / cfg.parameterWidth k s⌋,
        ⌊cfg.b k p.1 1 / cfg.parameterWidth k s⌋]⟩⟩,
    hS i p.1 hi hgood, ⟨hi, hgood, rfl, rfl⟩, ht.1, ?_⟩
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact hlt
  · exact (htime (cfg.j k s i) heq).elim

/-- The native incidence events satisfy the pointwise fit required by finite
matching; the weakened good-line defect is sufficient. -/
theorem Prepared.eventually_nativeParameterEvent_fit (h : cfg.Prepared) {s M : ℝ}
    (hsM : s < M) :
    ∀ᶠ k in atTop, ∀ (a : cfg.NativeLevel k s)
      (e : NativeParameterIndex (cfg.n k s)) (p : α × ℝ),
      p ∈ cfg.nativeParameterEvent k s M e →
      |(cfg.x k p.1 p.2) 3 - cfg.nativeParameter k s e.1
        ((e.2.1 : ℝ) * cfg.N k ^ (-M)) p.2 (cfg.b k p.1 0) (cfg.b k p.1 1)| ≤
          2 * cfg.K k * cfg.N k ^ (-s) := by
  filter_upwards [h.eventually_native_parameter_fit_of_binned_defect hsM] with k hk
  intro a e p hp
  have hχ : 0 < cfg.N k ^ (-M) := Real.rpow_pos_of_pos (by linarith [h.scale k]) _
  have hv := Submission.Obl.k4_scalar_coefficient_clustering.floor_scaled_error hχ (cfg.b k p.1 3)
  rw [hp.1.2.2.1] at hv
  apply hk a e.1 p.1 hp.1.1 _ p.2 (halfOpenTimeBlock_subset_I _ _ hp.2)
  · simpa only [mul_comm] using hv
  · exact hp.1.2.1.2

end Data
end
end Submission.Obl.k4_subcritical_endpoint_native_pairing
