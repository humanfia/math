import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.PoolBasics
import Submission.Obl.k4_wide_velocity_lists_scalar_preparation.PoolAbstract

namespace Submission.Obl.k4_wide_velocity_lists_scalar_preparation

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Data

variable {α : Type} [MeasurableSpace α]

/-- The original horizontal velocity bin at mesh `N^(-m)`. -/
def velBin (cfg : Data α) (k : ℕ) (m : ℝ) (p : α × ℝ) : ℤ :=
  ⌊cfg.b k p.1 3 / cfg.N k ^ (-m)⌋

namespace ListFrame

variable {cfg : Data α} {k : ℕ} {r v m ε : ℝ} (f : ListFrame cfg k r v m ε)

/-- The region of a deep original true label, in normalized block time and
with the half-open time piece of its label. -/
def region (s : ℝ) (i : Fin (cfg.n k s)) : Set (α × ℝ) :=
  {p | p.1 ∈ cfg.B k s i ∧ f.t₀ + f.q * p.2 ∈
    Ico (((cfg.j k s i : ℕ) : ℝ) / 2 ^ cfg.T k s)
      ((((cfg.j k s i : ℕ) : ℝ) + 1) / 2 ^ cfg.T k s)}

/-- Events on good trajectories before the end of the block, with bounded
base coordinates; almost every frame event is of this kind. -/
def goodSet : Set (α × ℝ) :=
  {p | p.1 ∈ f.good ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧
    ∀ e : Fin 3, |(cfg.x k p.1 (f.t₀ + f.q * p.2) ∘ Fin.castSucc) e| ≤ 2 * cfg.K k}

/-- The output state: scalar base cell and residual scalar bin. -/
def outState (p : α × ℝ) : (Fin 2 → ℤ) × ℤ :=
  (scalarCell (f.coeff p.1) p.2 (cfg.N k ^ (-m)),
    ⌊scalarX (f.coeff p.1) p.2 / cfg.N k ^ (-r - v)⌋)

/-- The listed output states of a deep label: one step around any of its good
events, and none when it has none. -/
def options (s : ℝ) (i : Fin (cfg.n k s)) : Finset ((Fin 2 → ℤ) × ℤ) := by
  classical
  exact if hx : ∃ p, p ∈ f.region s i ∧ p ∈ f.goodSet then
    stateBox (f.outState (Classical.choose hx)) else ∅

/-- A deep original true label meets only one step of output states. -/
theorem outState_mem_stateBox {s : ℝ} (hK : 1 ≤ cfg.K k) (hNpos : 0 < cfg.N k)
    (hdiam : ∀ i : Fin (cfg.n k s), ∀ l ∈ cfg.B k s i, ∀ l' ∈ cfg.B k s i,
      ∀ t ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i),
      ∀ t' ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i),
      ∀ e : Fin 4, |cfg.x k l t e - cfg.x k l' t' e| ≤
        48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹)
    (hN2 : (48 * cfg.K k ^ 4 + cfg.N k ^ (m / 10)) * ((2 : ℝ) ^ cfg.T k s)⁻¹ *
      cfg.N k ^ (m / 10) ≤ cfg.N k ^ (-m))
    (hN3 : 48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹ + 216 * cfg.N k ^ (m / 10) *
      (2 * cfg.K k) ^ 2 * (48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹) ≤
        cfg.N k ^ (-r - v))
    (hN4 : 48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹ ≤ 1)
    {i : Fin (cfg.n k s)} {p p₀ : α × ℝ}
    (hp : p ∈ f.region s i) (hpG : p ∈ f.goodSet)
    (hp₀ : p₀ ∈ f.region s i) (hp₀G : p₀ ∈ f.goodSet) :
    f.outState p ∈ stateBox (f.outState p₀) := by
  set q' : ℝ := ((2 : ℝ) ^ cfg.T k s)⁻¹ with hq'
  set t := f.t₀ + f.q * p.2 with ht
  set t' := f.t₀ + f.q * p₀.2 with ht'
  have hT : (0 : ℝ) < 2 ^ cfg.T k s := by positivity
  have hq'pos : 0 < q' := inv_pos.mpr hT
  have hKpos : 0 < cfg.K k := by linarith
  have hq := f.q_pos
  have hqi : 0 < f.q⁻¹ := inv_pos.mpr hq
  have hM : 0 < cfg.N k ^ (m / 10) := Real.rpow_pos_of_pos hNpos _
  have hIt : t ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
      (cfg.T k s) (cfg.j k s i) := Ico_subset_Icc_self hp.2
  have hIt' : t' ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
      (cfg.T k s) (cfg.j k s i) := Ico_subset_Icc_self hp₀.2
  have hlen : (((cfg.j k s i : ℕ) : ℝ) + 1) / 2 ^ cfg.T k s -
      ((cfg.j k s i : ℕ) : ℝ) / 2 ^ cfg.T k s = q' := by
    rw [hq']; field_simp; ring
  have hdt : |t - t'| ≤ q' := by
    rw [abs_le]
    have h1 := hp.2
    have h2 := hp₀.2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hx := fun e => hdiam i p.1 hp.1 p₀.1 hp₀.1 t hIt t' hIt' e
  obtain ⟨hqinv, hzv⟩ := f.frame_component_bounds
  have hone : 1 ≤ 48 * cfg.K k ^ 4 + cfg.N k ^ (m / 10) := by
    have : 1 ≤ cfg.K k ^ 4 := one_le_pow₀ hK
    linarith
  -- normalized time
  have hu : |p.2 - p₀.2| ≤ cfg.N k ^ (-m) := by
    have he : p.2 - p₀.2 = (t - t') * f.q⁻¹ := by
      rw [ht, ht']; field_simp; ring
    rw [he, abs_mul, abs_of_pos hqi]
    calc |t - t'| * f.q⁻¹ ≤ q' * cfg.N k ^ (m / 10) :=
          mul_le_mul hdt hqinv hqi.le hq'pos.le
      _ ≤ (48 * cfg.K k ^ 4 + cfg.N k ^ (m / 10)) * q' * cfg.N k ^ (m / 10) := by
          have := mul_le_mul_of_nonneg_right hone (mul_pos hq'pos hM).le
          nlinarith
      _ ≤ _ := hN2
  -- normalized horizontal coordinate
  have hY : |scalarY (f.coeff p.1) p.2 - scalarY (f.coeff p₀.1) p₀.2| ≤ cfg.N k ^ (-m) := by
    rw [f.scalarY_eq p.1 hpG.1 p.2, f.scalarY_eq p₀.1 hp₀G.1 p₀.2]
    have he : (cfg.x k p.1 t 1 - f.z₀ - f.zv * t) / f.q -
        (cfg.x k p₀.1 t' 1 - f.z₀ - f.zv * t') / f.q =
        ((cfg.x k p.1 t 1 - cfg.x k p₀.1 t' 1) - f.zv * (t - t')) * f.q⁻¹ := by
      field_simp; ring
    rw [he, abs_mul, abs_of_pos hqi]
    have hnum : |(cfg.x k p.1 t 1 - cfg.x k p₀.1 t' 1) - f.zv * (t - t')| ≤
        48 * cfg.K k ^ 4 * q' + cfg.N k ^ (m / 10) * q' := by
      calc _ ≤ |cfg.x k p.1 t 1 - cfg.x k p₀.1 t' 1| + |f.zv * (t - t')| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add (hx 1) (mul_le_mul hzv hdt (abs_nonneg _) hM.le)
    calc _ ≤ (48 * cfg.K k ^ 4 * q' + cfg.N k ^ (m / 10) * q') * cfg.N k ^ (m / 10) :=
          mul_le_mul hnum hqinv hqi.le (by positivity)
      _ = (48 * cfg.K k ^ 4 + cfg.N k ^ (m / 10)) * q' * cfg.N k ^ (m / 10) := by ring
      _ ≤ _ := hN2
  -- residual scalar
  have hX : |scalarX (f.coeff p.1) p.2 - scalarX (f.coeff p₀.1) p₀.2| ≤
      cfg.N k ^ (-r - v) := by
    rw [f.scalarX_eq p.1 hpG.1 p.2, f.scalarX_eq p₀.1 hp₀G.1 p₀.2]
    have hbg := quadratic_background_variation f.background f.background_degree
      (M := cfg.N k ^ (m / 10)) (R := 2 * cfg.K k)
      (δ := 48 * cfg.K k ^ 4 * q') f.background_coeff_bound (by linarith)
      (by positivity) hN4 (cfg.x k p₀.1 t' ∘ Fin.castSucc) (cfg.x k p.1 t ∘ Fin.castSucc)
      hp₀G.2.2 (fun e => hx (Fin.castSucc e))
    calc _ ≤ |cfg.x k p.1 t 3 - cfg.x k p₀.1 t' 3| +
          |MvPolynomial.eval (cfg.x k p.1 t ∘ Fin.castSucc) f.background -
            MvPolynomial.eval (cfg.x k p₀.1 t' ∘ Fin.castSucc) f.background| := by
          have := abs_sub (cfg.x k p.1 t 3 - cfg.x k p₀.1 t' 3)
            (MvPolynomial.eval (cfg.x k p.1 t ∘ Fin.castSucc) f.background -
              MvPolynomial.eval (cfg.x k p₀.1 t' ∘ Fin.castSucc) f.background)
          convert this using 2
          ring
      _ ≤ 48 * cfg.K k ^ 4 * q' + 216 * cfg.N k ^ (m / 10) * (2 * cfg.K k) ^ 2 *
          (48 * cfg.K k ^ 4 * q') := add_le_add (hx 3) hbg
      _ ≤ _ := hN3
  have hσm : 0 < cfg.N k ^ (-m) := Real.rpow_pos_of_pos hNpos _
  have hσr : 0 < cfg.N k ^ (-r - v) := Real.rpow_pos_of_pos hNpos _
  apply mem_stateBox
  · intro e
    fin_cases e
    · simpa [outState, scalarCell, Submission.Obl.k4_fixed_budget_quadratic_recovery.scalarCell]
        using floor_div_near hσm hu
    · simpa [outState, scalarCell, Submission.Obl.k4_fixed_budget_quadratic_recovery.scalarCell]
        using floor_div_near hσm hY
  · simpa [outState] using floor_div_near hσr hX

/-- A deep label with a good event descends from the frame's parent. -/
theorem descends {s : ℝ}
    (hAr : ∀ i i', i ≠ i' → cfg.j k r i = cfg.j k r i' →
      Disjoint (cfg.A k r i) (cfg.A k r i'))
    (hBAr : ∀ i, cfg.B k r i ⊆ cfg.A k r i) (hBAs : ∀ i, cfg.B k s i ⊆ cfg.A k s i)
    (hnest : ∀ i : Fin (cfg.n k s), ∃ h : Fin (cfg.n k r), cfg.A k s i ⊆ cfg.A k r h ∧
      Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k s) (cfg.j k s i) ⊆
        Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k r) (cfg.j k r h))
    {i : Fin (cfg.n k s)} {p : α × ℝ} (hp : p ∈ f.region s i) (hpG : p ∈ f.goodSet) :
    cfg.A k s i ⊆ cfg.A k r f.parent ∧
      Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k s) (cfg.j k s i) ⊆
        Icc f.t₀ (f.t₀ + f.q) := by
  obtain ⟨h, hA, hI⟩ := hnest i
  have hlh : p.1 ∈ cfg.A k r h := hA (hBAs i hp.1)
  have hlp : p.1 ∈ cfg.A k r f.parent := hBAr _ (f.good_subset hpG.1)
  have hhp : h = f.parent := by
    by_cases hj : cfg.j k r h = cfg.j k r f.parent
    · by_contra hne
      exact Set.disjoint_left.mp (hAr h f.parent hne hj) hlh hlp
    · exfalso
      apply hj
      apply Fin.ext
      have hu := hpG.2.1
      have hq := f.q_pos
      exact dyadic_parent_eq f.time_eq hq
        (by nlinarith [hu.1]) (by nlinarith [hu.2]) hp.2 hI
  subst hhp
  exact ⟨hA, f.time_eq ▸ hI⟩

/-- The deep reference weights of the labels with good events sum to at most
`27 * K`, measured against the original parent reference. -/
theorem options_budget {s : ℝ}
    (hAr : ∀ i i', i ≠ i' → cfg.j k r i = cfg.j k r i' →
      Disjoint (cfg.A k r i) (cfg.A k r i'))
    (hBAr : ∀ i, cfg.B k r i ⊆ cfg.A k r i) (hBAs : ∀ i, cfg.B k s i ⊆ cfg.A k s i)
    (hmeasA : ∀ i, MeasurableSet (cfg.A k s i))
    (hdisjs : ∀ i i', i ≠ i' → cfg.j k s i = cfg.j k s i' →
      Disjoint (cfg.A k s i) (cfg.A k s i'))
    (hnest : ∀ i : Fin (cfg.n k s), ∃ h : Fin (cfg.n k r), cfg.A k s i ⊆ cfg.A k r h ∧
      Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k s) (cfg.j k s i) ⊆
        Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k r) (cfg.j k r h))
    (hK : 0 ≤ cfg.K k) (h0 : f.weight ≠ 0) (ht : f.weight ≠ ⊤) :
    ∑ i, ((f.options s i).card : ℝ≥0∞) *
      (f.weight⁻¹ * ENNReal.ofReal (cfg.K k * ((2 : ℝ) ^ cfg.T k s)⁻¹) *
        cfg.ν k (cfg.A k s i)) ≤ ENNReal.ofReal (27 * cfg.K k) := by
  classical
  set q' : ℝ := ((2 : ℝ) ^ cfg.T k s)⁻¹ with hq'
  have hT : (0 : ℝ) < 2 ^ cfg.T k s := by positivity
  let D := Finset.univ.filter (fun i => ∃ p, p ∈ f.region s i ∧ p ∈ f.goodSet)
  let piece : Fin (cfg.n k s) → Set (α × ℝ) := fun i =>
    cfg.A k s i ×ˢ Ico (((cfg.j k s i : ℕ) : ℝ) / 2 ^ cfg.T k s)
      ((((cfg.j k s i : ℕ) : ℝ) + 1) / 2 ^ cfg.T k s)
  have hpiece : ∀ i, (cfg.ν k).prod volume (piece i) =
      ENNReal.ofReal q' * cfg.ν k (cfg.A k s i) := by
    intro i
    simp only [piece]
    rw [Measure.prod_prod, Real.volume_Ico, mul_comm]
    congr 2
    rw [hq']; field_simp; ring
  have hstep1 : ∀ i, ((f.options s i).card : ℝ≥0∞) *
      (f.weight⁻¹ * ENNReal.ofReal (cfg.K k * q') * cfg.ν k (cfg.A k s i)) ≤
      if i ∈ D then 27 * (f.weight⁻¹ * ENNReal.ofReal (cfg.K k) *
        ((cfg.ν k).prod volume (piece i))) else 0 := by
    intro i
    by_cases hi : ∃ p, p ∈ f.region s i ∧ p ∈ f.goodSet
    · have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp only [hiD, ↓reduceIte]
      rw [hpiece, ENNReal.ofReal_mul hK]
      have hc : (f.options s i).card = 27 := by
        simp only [options, hi, ↓reduceDIte, card_stateBox]
      rw [hc]
      apply le_of_eq
      push_cast
      ring
    · have hiD : i ∉ D := fun h => hi (Finset.mem_filter.mp h).2
      simp only [hiD, ↓reduceIte]
      have hc : (f.options s i).card = 0 := by
        simp only [options, hi, ↓reduceDIte, Finset.card_empty]
      simp [hc]
  have hdisjD : (D : Set (Fin (cfg.n k s))).PairwiseDisjoint piece := by
    intro i _ i' _ hii'
    simp only [Function.onFun, piece]
    by_cases hj : cfg.j k s i = cfg.j k s i'
    · exact Set.disjoint_prod.mpr (Or.inl (hdisjs i i' hii' hj))
    · exact Set.disjoint_prod.mpr (Or.inr (dyadic_Ico_disjoint
        (fun h => hj (Fin.ext h))))
  have hsub : (⋃ i ∈ D, piece i) ⊆ cfg.A k r f.parent ×ˢ Icc f.t₀ (f.t₀ + f.q) := by
    intro x hx
    obtain ⟨i, hiD, hxi⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨p, hp, hpG⟩ := (Finset.mem_filter.mp hiD).2
    obtain ⟨hA, hI⟩ := f.descends hAr hBAr hBAs hnest hp hpG
    exact ⟨hA hxi.1, hI (Ico_subset_Icc_self hxi.2)⟩
  have hsum : ∑ i ∈ D, (cfg.ν k).prod volume (piece i) ≤ f.weight := by
    rw [← measure_biUnion_finset hdisjD (fun i _ => (hmeasA i).prod measurableSet_Ico)]
    calc _ ≤ (cfg.ν k).prod volume (cfg.A k r f.parent ×ˢ Icc f.t₀ (f.t₀ + f.q)) :=
          measure_mono hsub
      _ = f.weight := by
          rw [Measure.prod_prod, Real.volume_Icc, weight, mul_comm]
          congr 2
          ring
  calc _ ≤ ∑ i, (if i ∈ D then 27 * (f.weight⁻¹ * ENNReal.ofReal (cfg.K k) *
          ((cfg.ν k).prod volume (piece i))) else 0) := Finset.sum_le_sum (fun i _ => hstep1 i)
    _ = ∑ i ∈ D, 27 * (f.weight⁻¹ * ENNReal.ofReal (cfg.K k) *
          ((cfg.ν k).prod volume (piece i))) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
    _ = 27 * (f.weight⁻¹ * ENNReal.ofReal (cfg.K k)) *
          ∑ i ∈ D, (cfg.ν k).prod volume (piece i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ 27 * (f.weight⁻¹ * ENNReal.ofReal (cfg.K k)) * f.weight := by gcongr
    _ = 27 * ENNReal.ofReal (cfg.K k) := by
        rw [mul_assoc, mul_assoc, mul_comm (ENNReal.ofReal (cfg.K k)) f.weight, ← mul_assoc f.weight⁻¹,
          ENNReal.inv_mul_cancel h0 ht, one_mul]
    _ = ENNReal.ofReal (27 * cfg.K k) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num


theorem measurable_outState : Measurable f.outState := by
  have hc : ∀ e, Measurable (fun p : α × ℝ => f.coeff p.1 e) := fun e =>
    (measurable_pi_apply e).comp (f.coeff_measurable.comp measurable_fst)
  have hY : Measurable (fun p : α × ℝ => scalarY (f.coeff p.1) p.2) := by
    simp only [scalarY, Submission.Obl.k4_fixed_budget_quadratic_recovery.scalarY]
    exact (hc 0).add (measurable_snd.mul (hc 1))
  have hX : Measurable (fun p : α × ℝ => scalarX (f.coeff p.1) p.2) := by
    simp only [scalarX, Submission.Obl.k4_fixed_budget_quadratic_recovery.scalarX]
    exact ((hc 2).add (measurable_snd.mul (hc 3))).add ((measurable_snd.pow_const 2).mul (hc 4))
  apply Measurable.prodMk
  · apply Measurable.of_eval
    intro e
    fin_cases e
    · simpa [scalarCell, Submission.Obl.k4_fixed_budget_quadratic_recovery.scalarCell] using
        (measurable_snd.div_const _).floor
    · simpa [scalarCell, Submission.Obl.k4_fixed_budget_quadratic_recovery.scalarCell] using
        (hY.div_const _).floor
  · exact (hX.div_const _).floor

theorem measurableSet_region {s : ℝ} (hB : ∀ i, MeasurableSet (cfg.B k s i))
    (i : Fin (cfg.n k s)) : MeasurableSet (f.region s i) :=
  ((hB i).preimage measurable_fst).inter
    (measurableSet_Ico.preimage (measurable_const.add (measurable_const.mul measurable_snd)))

theorem region_disjoint {s : ℝ} (hBA : ∀ i, cfg.B k s i ⊆ cfg.A k s i)
    (hdisj : ∀ i i', i ≠ i' → cfg.j k s i = cfg.j k s i' →
      Disjoint (cfg.A k s i) (cfg.A k s i')) :
    Pairwise (fun i i' => Disjoint (f.region s i) (f.region s i')) := by
  intro i i' hii'
  rw [Set.disjoint_left]
  intro p hp hp'
  by_cases hj : cfg.j k s i = cfg.j k s i'
  · exact Set.disjoint_left.mp (hdisj i i' hii' hj) (hBA i hp.1) (hBA i' hp'.1)
  · exact Set.disjoint_left.mp (dyadic_Ico_disjoint (fun h => hj (Fin.ext h))) hp.2 hp'.2

/-- Pooling at one deep depth `s`, given the original atlas facts used. -/
theorem pooled_of_setup (h : cfg.Valid) {s : ℝ}
    (hAr : ∀ i i', i ≠ i' → cfg.j k r i = cfg.j k r i' →
      Disjoint (cfg.A k r i) (cfg.A k r i'))
    (hBAr : ∀ i, cfg.B k r i ⊆ cfg.A k r i)
    (hνpar : cfg.ν k (cfg.A k r f.parent) ≠ 0)
    (hmeas : ∀ i, MeasurableSet (cfg.A k s i) ∧ MeasurableSet (cfg.B k s i) ∧
      cfg.B k s i ⊆ cfg.A k s i)
    (hdisjs : ∀ i i', i ≠ i' → cfg.j k s i = cfg.j k s i' →
      Disjoint (cfg.A k s i) (cfg.A k s i'))
    (hvel : ∀ (i : Fin (cfg.n k s)) (v₀ : ℤ), cfg.μ k {p | p.1 ∈ cfg.B k s i ∧
      p.2 ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i) ∧ ⌊cfg.b k p.1 3 / (cfg.N k ^ (-m))⌋ = v₀} ≤
      ENNReal.ofReal (cfg.K k * ((2 : ℝ) ^ cfg.T k s)⁻¹) * cfg.ν k (cfg.A k s i) *
        cfg.π k {w : ℝ | ⌊w / (cfg.N k ^ (-m))⌋ = v₀})
    (hcov : ∀ᵐ p ∂cfg.μ k, ∃ i, p.1 ∈ cfg.B k s i ∧
      p.2 ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i))
    (hnest : ∀ i : Fin (cfg.n k s), ∃ h : Fin (cfg.n k r), cfg.A k s i ⊆ cfg.A k r h ∧
      Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k s) (cfg.j k s i) ⊆
        Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k r) (cfg.j k r h))
    (hdiam : ∀ i : Fin (cfg.n k s), ∀ l ∈ cfg.B k s i, ∀ l' ∈ cfg.B k s i,
      ∀ t ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i),
      ∀ t' ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i),
      ∀ e : Fin 4, |cfg.x k l t e - cfg.x k l' t' e| ≤
        48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹)
    (hN2 : (48 * cfg.K k ^ 4 + cfg.N k ^ (m / 10)) * ((2 : ℝ) ^ cfg.T k s)⁻¹ *
      cfg.N k ^ (m / 10) ≤ cfg.N k ^ (-m))
    (hN3 : 48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹ + 216 * cfg.N k ^ (m / 10) *
      (2 * cfg.K k) ^ 2 * (48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹) ≤
        cfg.N k ^ (-r - v))
    (hN4 : 48 * cfg.K k ^ 4 * ((2 : ℝ) ^ cfg.T k s)⁻¹ ≤ 1) :
    ∃ τ : Measure (α × ℝ), τ ≤ f.law ∧
      f.law univ ≤ τ univ + ENNReal.ofReal (cfg.N k ^ (-ε) / 2) ∧
      ∃ terminal : Finset ((Fin 2 → ℤ) × ℤ),
        (terminal.card : ℝ) * (cfg.N k ^ (-m)) ^ 2 ≤
          54 * cfg.K k * cfg.N k ^ ε * (cfg.N k ^ ε * cfg.N k ^ (cfg.d * v)) ∧
        ∀ᵐ p ∂τ, f.outState p ∈ terminal := by
  classical
  have hK1 : 1 ≤ cfg.K k := h.loss_lower k
  have hKpos : 0 < cfg.K k := by linarith
  have hNpos : 0 < cfg.N k := by linarith [h.scale k]
  have hρμ : cfg.ρ k ≤ cfg.μ k := (h.basic k).2.2.2.2.1
  have hνprob : IsProbabilityMeasure (cfg.ν k) := (h.basic k).2.1
  have hπprob : IsProbabilityMeasure (cfg.π k) := (h.basic k).2.2.1
  have h0 : f.weight ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr f.q_pos).ne' hνpar
  have ht : f.weight ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hfin : IsFiniteMeasure f.law := f.isFiniteMeasure_law
  set T := cfg.T k s with hT
  have hTpos : (0 : ℝ) < 2 ^ T := by positivity
  have hσm : 0 < cfg.N k ^ (-m) := Real.rpow_pos_of_pos hNpos _
  -- the velocity bin and the binned palette
  have hbin : Measurable (fun w : ℝ => ⌊w / cfg.N k ^ (-m)⌋) :=
    (measurable_id.div_const _).floor
  let πb : Measure ℤ := (cfg.π k).map (fun w : ℝ => ⌊w / cfg.N k ^ (-m)⌋)
  have hπb : ∀ a : ℤ, πb {a} = cfg.π k {w : ℝ | ⌊w / (cfg.N k ^ (-m))⌋ = a} := by
    intro a
    rw [Measure.map_apply hbin (measurableSet_singleton a)]
    rfl
  have hπuniv : πb univ ≤ 1 := by
    rw [Measure.map_apply hbin MeasurableSet.univ, preimage_univ, measure_univ]
  have hvelm : Measurable (cfg.velBin k m) :=
    (((measurable_pi_apply 3).comp ((h.basic k).1.comp measurable_fst)).div_const _).floor
  -- almost every frame event is good
  have hgood : ∀ᵐ p ∂f.law, p ∈ f.goodSet := by
    have hbase := f.ae_of_original hρμ h0 ht (h.base_bound_ae k)
    have hsupp : ∀ᵐ p ∂f.law, p ∈ (univ : Set α) ×ˢ Icc (0 : ℝ) 1 :=
      ae_iff.mpr f.time_support
    have hone : ∀ᵐ p ∂f.law, p.2 ≠ 1 := by
      apply ae_iff.mpr
      have := f.law_time_countable_null (Set.countable_singleton (1 : ℝ))
      simpa using this
    filter_upwards [f.good_ae, hbase, hsupp, hone] with p hg hb hs h1
    exact ⟨hg, ⟨hs.2.1, lt_of_le_of_ne hs.2.2 h1⟩, hb⟩
  -- the deep labels cover almost every frame event
  have hcover : ∀ᵐ p ∂f.law, ∃ i, p ∈ f.region s i := by
    have h1 := f.ae_of_original hρμ h0 ht hcov
    have h2 : ∀ᵐ p ∂f.law, ∀ j : ℕ, f.t₀ + f.q * p.2 ≠ ((j : ℝ) + 1) / 2 ^ T := by
      apply ae_iff.mpr
      apply measure_mono_null _ (f.law_time_countable_null
        (Set.countable_range (fun j : ℕ => (((j : ℝ) + 1) / 2 ^ T - f.t₀) / f.q)))
      intro p hp
      simp only [not_forall, not_not, mem_ofPred_eq] at hp
      obtain ⟨j, hj⟩ := hp
      refine ⟨j, ?_⟩
      simp only
      rw [← hj]
      field_simp [f.q_pos.ne']
      ring
    filter_upwards [h1, h2] with p hp hne
    obtain ⟨i, hB, hI⟩ := hp
    exact ⟨i, hB, hI.1, lt_of_le_of_ne hI.2 (hne _)⟩
  -- each deep label lists only one step of output states
  have hopt : ∀ i, ∀ᵐ p ∂f.law, p ∈ f.region s i → f.outState p ∈ f.options s i := by
    intro i
    filter_upwards [hgood] with p hpG hpR
    have hx : ∃ p, p ∈ f.region s i ∧ p ∈ f.goodSet := ⟨p, hpR, hpG⟩
    simp only [options, hx, ↓reduceDIte]
    exact f.outState_mem_stateBox hK1 hNpos hdiam hN2 hN3 hN4 hpR hpG
      (Classical.choose_spec hx).1 (Classical.choose_spec hx).2
  -- deep palette domination
  have hW : ∀ i a, f.law (f.region s i ∩ cfg.velBin k m ⁻¹' {a}) ≤
      (f.weight⁻¹ * ENNReal.ofReal (cfg.K k * ((2 : ℝ) ^ cfg.T k s)⁻¹) *
        cfg.ν k (cfg.A k s i)) * πb {a} := by
    intro i a
    set E : Set (α × ℝ) := {p | p.1 ∈ cfg.B k s i ∧
      p.2 ∈ Submission.Obl.k4_critical_conditional_row_preparation.Data.I
        (cfg.T k s) (cfg.j k s i) ∧ ⌊cfg.b k p.1 3 / (cfg.N k ^ (-m))⌋ = a} with hE
    have hEm : MeasurableSet E := by
      simp only [hE, Set.ofPred_and]
      refine ((hmeas i).2.1.preimage measurable_fst).inter
        (((show MeasurableSet (Submission.Obl.k4_critical_conditional_row_preparation.Data.I (cfg.T k s) (cfg.j k s i)) from measurableSet_Icc).preimage measurable_snd).inter ?_)
      exact hvelm (measurableSet_singleton a)
    have hsub : f.region s i ∩ cfg.velBin k m ⁻¹' {a} ⊆ f.frameMap ⁻¹' E := by
      rintro p ⟨hpR, hpa⟩
      exact ⟨hpR.1, Ico_subset_Icc_self hpR.2, hpa⟩
    calc _ ≤ f.law (f.frameMap ⁻¹' E) := measure_mono hsub
      _ ≤ f.weight⁻¹ * cfg.μ k E := f.law_preimage_le hρμ h0 ht hEm
      _ ≤ f.weight⁻¹ * (ENNReal.ofReal (cfg.K k * ((2 : ℝ) ^ cfg.T k s)⁻¹) *
            cfg.ν k (cfg.A k s i) * cfg.π k {w : ℝ | ⌊w / (cfg.N k ^ (-m))⌋ = a}) := by
          gcongr
          exact hvel i a
      _ = _ := by rw [hπb]; ring
  -- the velocity-wise lists
  set M : ℝ := cfg.N k ^ ε * cfg.N k ^ (cfg.d * v) / (cfg.N k ^ (-m)) ^ 2 with hMdef
  have hL : ∀ a, (((f.lists a).card : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    intro a
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    rw [hMdef, le_div_iff₀ (by positivity)]
    exact f.lists_bound a
  set δ : ℝ := cfg.N k ^ (-ε) / (54 * cfg.K k) with hδdef
  have hδpos : 0 < δ := by positivity
  obtain ⟨τ, hτ, hmass, terminal, hcard, hae⟩ := pooled_terminal f.law f.outState
    f.measurable_outState (cfg.velBin k m) hvelm πb hπuniv (f.region s)
    (f.measurableSet_region (fun i => (hmeas i).2.1)) (f.region_disjoint
      (fun i => (hmeas i).2.2) hdisjs) hcover (f.options s) hopt _ hW f.lists
    (ENNReal.ofReal M) ENNReal.ofReal_ne_top hL f.lists_ae (ENNReal.ofReal δ)
    (ENNReal.ofReal_pos.mpr hδpos).ne' ENNReal.ofReal_ne_top
  refine ⟨τ, hτ, ?_, terminal, ?_, hae⟩
  · have hb := f.options_budget hAr hBAr (fun i => (hmeas i).2.2) (fun i => (hmeas i).1)
      hdisjs hnest hKpos.le h0 ht
    calc f.law univ ≤ _ := hmass
      _ ≤ τ univ + ENNReal.ofReal δ * ENNReal.ofReal (27 * cfg.K k) := by gcongr
      _ = τ univ + ENNReal.ofReal (cfg.N k ^ (-ε) / 2) := by
          rw [← ENNReal.ofReal_mul hδpos.le, hδdef]
          congr 2
          field_simp
          ring
  · have hc : (terminal.card : ℝ≥0∞) ≤ ENNReal.ofReal (δ⁻¹ * M) := by
      rw [ENNReal.ofReal_mul (inv_pos.mpr hδpos).le, ENNReal.ofReal_inv_of_pos hδpos]
      exact hcard
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hc
    calc (terminal.card : ℝ) * (cfg.N k ^ (-m)) ^ 2 ≤ δ⁻¹ * M * (cfg.N k ^ (-m)) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 54 * cfg.K k * cfg.N k ^ ε * (cfg.N k ^ ε * cfg.N k ^ (cfg.d * v)) := by
          rw [hδdef, hMdef]
          field_simp
          rw [← Real.rpow_add hNpos, neg_add_cancel, Real.rpow_zero]

end ListFrame

end Data

end

end Submission.Obl.k4_wide_velocity_lists_scalar_preparation
