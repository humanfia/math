import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoGood
import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoSupportKernel
import Submission.Obl.k4_critical_derivative_evaluation_lists.GeoAffineDefs
import Submission.Obl.k4_critical_derivative_evaluation_lists.AffineEntries

/-! The scalar spacetime support of one initial-position/velocity group of the
frozen critical horizontal model is covered by `K' a^(-1-d)` squares of side
`a = N^(-s)`: whole true boxes meeting the group, their disjoint original
witnesses with original floors, and one finite-mesh joint cap. -/

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Data

variable {α : Type} [MeasurableSpace α] {cfg : Data α}

theorem timeLength_pos (k : ℕ) (s : ℝ) : 0 < cfg.timeLength k s := by
  unfold timeLength
  positivity

theorem timeLength_le_one (k : ℕ) (s : ℝ) : cfg.timeLength k s ≤ 1 := by
  unfold timeLength
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

theorem mem_I_mid {k : ℕ} {s t : ℝ} {j : Fin (2 ^ cfg.T k s)} (ht : t ∈ I (cfg.T k s) j) :
    |t - (((j : ℕ) : ℝ) + 1 / 2) * cfg.timeLength k s| ≤ cfg.timeLength k s / 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.T k s := by positivity
  obtain ⟨h1, h2⟩ := ht
  have e1 : ((j : ℕ) : ℝ) / (2 : ℝ) ^ cfg.T k s = ((j : ℕ) : ℝ) * cfg.timeLength k s := by
    unfold timeLength; rw [div_eq_mul_inv]
  have e2 : (((j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ cfg.T k s =
      (((j : ℕ) : ℝ) + 1) * cfg.timeLength k s := by
    unfold timeLength; rw [div_eq_mul_inv]
  rw [e1] at h1
  rw [e2] at h2
  rw [abs_le]
  constructor <;> nlinarith

theorem mid_abs_le_one (k : ℕ) (s : ℝ) (j : Fin (2 ^ cfg.T k s)) :
    |(((j : ℕ) : ℝ) + 1 / 2) * cfg.timeLength k s| ≤ 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.T k s := by positivity
  have hj : ((j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ cfg.T k s := by
    have := j.isLt
    exact_mod_cast this
  have hq : 0 < cfg.timeLength k s := timeLength_pos k s
  rw [abs_of_nonneg (by positivity)]
  unfold timeLength
  rw [← div_eq_mul_inv, div_le_one hpos]
  linarith

theorem x_one (k : ℕ) (l : α) (t : ℝ) : (cfg.x k l t) 1 = cfg.b k l 0 + t * cfg.b k l 3 := rfl

theorem x_two (k : ℕ) (l : α) (t : ℝ) : (cfg.x k l t) 2 = cfg.b k l 1 + t * cfg.b k l 4 := rfl

theorem nativeHorizontalLine_zero (b : Fin 6 → ℝ) (t : ℝ) : nativeHorizontalLine b t 0 = t := rfl

theorem nativeHorizontalLine_one (b : Fin 6 → ℝ) (t : ℝ) :
    nativeHorizontalLine b t 1 = b 0 + t * b 3 := rfl

theorem nativeHorizontalLine_two (b : Fin 6 → ℝ) (t : ℝ) :
    nativeHorizontalLine b t 2 = b 1 + t * b 4 := rfl

/-- The transverse width `N^(-ℓ s)` of a true box is at most `K` times its
actual dyadic length. -/
theorem AssignmentLevel.transverse_le (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) :
    cfg.N k ^ (-cfg.ℓ * s) ≤ cfg.K k * cfg.timeLength k s := by
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hK : 0 < cfg.K k := by linarith [h.subpower.1 k]
  have hc := (time_length_comparison hN hK a.time_lower a.time_upper).2
  rw [h.horizontal_rate]
  exact hc

/-- Every original incidence of a true label lies in the label's whole true
horizontal box, with constant `K²`. -/
theorem AssignmentLevel.mem_trueBox (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) (i : Fin (cfg.n k s)) {l : α} (hl : l ∈ cfg.A k s i)
    {t : ℝ} (ht : t ∈ I (cfg.T k s) (cfg.j k s i)) (KK : ℝ) (hKK : cfg.K k ^ 2 ≤ KK) :
    nativeHorizontalLine (cfg.b k l) t ∈ horizontalTrueBox (cfg.c k s i)
      (((((cfg.j k s i : ℕ) : ℤ) : ℝ) + 1 / 2) * cfg.timeLength k s) (cfg.timeLength k s) KK := by
  have hK1 : 1 ≤ cfg.K k := h.subpower.1 k
  have hq : 0 < cfg.timeLength k s := timeLength_pos k s
  have hKK1 : cfg.K k ≤ KK := le_trans (by nlinarith) hKK
  obtain ⟨hg1, hg2, -⟩ := a.geometry i l hl t ht
  have htr := a.transverse_le h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [nativeHorizontalLine_zero, Int.cast_natCast] using mem_I_mid ht
  · rw [nativeHorizontalLine_one, nativeHorizontalLine_zero]
    rw [x_one] at hg1
    exact hg1.trans (mul_le_mul_of_nonneg_right hKK1 hq.le)
  · rw [nativeHorizontalLine_two, nativeHorizontalLine_one, nativeHorizontalLine_zero]
    rw [x_one, x_two] at hg2
    refine hg2.trans ?_
    calc
      cfg.K k * cfg.timeLength k s * cfg.N k ^ (-cfg.ℓ * s)
          ≤ cfg.K k * cfg.timeLength k s * (cfg.K k * cfg.timeLength k s) := by
            gcongr
      _ = cfg.K k ^ 2 * cfg.timeLength k s ^ 2 := by ring
      _ ≤ KK * cfg.timeLength k s ^ 2 := by gcongr

/-- The original whole-label witness floor, with three powers of the dyadic
length from the prior and one from time. -/
theorem AssignmentLevel.witness_floor (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) (i : Fin (cfg.n k s)) :
    ENNReal.ofReal (cfg.timeLength k s ^ 4 * (cfg.N k ^ (-s)) ^ cfg.d / cfg.K k ^ 3) ≤
      cfg.μ k {p | p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i) ∧
        |cfg.hidden k p| ≤ cfg.K k} := by
  have hK : 0 < cfg.K k := by linarith [h.subpower.1 k]
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hq : 0 < cfg.timeLength k s := timeLength_pos k s
  have : IsProbabilityMeasure (cfg.ν k) := (h.basic k).2.1
  have hprior := (a.critical_prior_bounds h i).1
  have hνA : ENNReal.ofReal (cfg.timeLength k s ^ 3 * (cfg.N k ^ (-s)) ^ cfg.d / cfg.K k ^ 2) ≤
      cfg.ν k (cfg.A k s i) := by
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hprior
  have hsub : cfg.B k s i ×ˢ I (cfg.T k s) (cfg.j k s i) ⊆
      {p | p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i) ∧
        |cfg.hidden k p| ≤ cfg.K k} ∪ (cfg.goodSet k s)ᶜ := by
    intro p hp
    by_cases hg : p ∈ cfg.goodSet k s
    · exact Or.inl ⟨hp.1, hp.2, goodSet_hidden hg⟩
    · exact Or.inr hg
  have hmass : cfg.μ k (cfg.B k s i ×ˢ I (cfg.T k s) (cfg.j k s i)) ≤
      cfg.μ k {p | p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i) ∧
        |cfg.hidden k p| ≤ cfg.K k} := by
    calc
      _ ≤ cfg.μ k ({p | p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i) ∧
          |cfg.hidden k p| ≤ cfg.K k} ∪ (cfg.goodSet k s)ᶜ) := measure_mono hsub
      _ ≤ _ + cfg.μ k (cfg.goodSet k s)ᶜ := measure_union_le _ _
      _ = _ := by rw [a.goodSet_compl_null h, add_zero]
  refine le_trans ?_ ((a.witness_lower i).trans hmass)
  calc
    ENNReal.ofReal (cfg.timeLength k s ^ 4 * (cfg.N k ^ (-s)) ^ cfg.d / cfg.K k ^ 3)
        = ENNReal.ofReal (cfg.timeLength k s / cfg.K k) *
          ENNReal.ofReal (cfg.timeLength k s ^ 3 * (cfg.N k ^ (-s)) ^ cfg.d / cfg.K k ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
    _ ≤ _ := mul_le_mul_right hνA _

/-- Every true label has one affine entry of subpower slopes fitting all of its
assigned trajectories on its whole time block. -/
theorem AssignmentLevel.exists_affine_entries (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) (hs : 0 ≤ s) :
    ∃ A : Fin (cfg.n k s) → Fin 4 → ℝ,
      (∀ i, ∀ e : Fin 3, |A i e.succ| ≤ 8 * cfg.K k ^ 4) ∧
      ∀ i, ∀ l ∈ cfg.B k s i, ∀ t ∈ I (cfg.T k s) (cfg.j k s i),
        |cfg.b k l 2 + t * cfg.b k l 5 - (A i 0 + A i 1 * t +
          A i 2 * (cfg.b k l 0 + t * cfg.b k l 3) + A i 3 * (cfg.b k l 1 + t * cfg.b k l 4))| ≤
          cfg.K k * cfg.N k ^ (-s) := by
  have hentry : ∀ i, ∃ L : Fin 4 → ℝ, (∀ e : Fin 3, |L e.succ| ≤ 8 * cfg.K k ^ 4) ∧
      ∀ l ∈ cfg.B k s i, ∀ t ∈ I (cfg.T k s) (cfg.j k s i),
        |cfg.b k l 2 + t * cfg.b k l 5 - (L 0 + L 1 * t +
          L 2 * (cfg.b k l 0 + t * cfg.b k l 3) + L 3 * (cfg.b k l 1 + t * cfg.b k l 4))| ≤
          cfg.K k * cfg.N k ^ (-s) := by
    intro i
    by_cases hB : (cfg.B k s i).Nonempty
    · obtain ⟨l₀, hl₀⟩ := hB
      have hpos : (0 : ℝ) < (2 : ℝ) ^ cfg.T k s := by positivity
      have ht₀ : ((cfg.j k s i : ℕ) : ℝ) / (2 : ℝ) ^ cfg.T k s ∈
          I (cfg.T k s) (cfg.j k s i) := by
        refine ⟨le_rfl, ?_⟩
        gcongr
        linarith
      obtain ⟨L, -, hL, hfit⟩ := a.active_affine_entry h hs i l₀ hl₀ _ ht₀
      exact ⟨L, hL, hfit⟩
    · refine ⟨0, fun e => by simp; positivity, ?_⟩
      intro l hl
      exact (hB ⟨l, hl⟩).elim
  choose A hA hfit using hentry
  exact ⟨A, hA, hfit⟩

/-- **Group scalar support.**  At a level where the frozen atlas holds, every
initial-position/velocity group (meshes `D` and `δv`) has its scalar
spacetime support, at every good incidence, in `K' a^(-1-d)` squares of side
`a = N^(-s)`, with `K' = 2473901162496 * K * (8K⁴+3)^7`.  The finite-mesh
joint cap `hcap` at base mesh `δb` is the only density input. -/
theorem AssignmentLevel.group_support_cover (h : cfg.Valid) {k : ℕ} {s : ℝ}
    (a : cfg.AssignmentLevel k s) (hs : 0 ≤ s)
    (D δv δb : ℝ) (hD : 0 < D) (hDa : D ≤ cfg.N k ^ (-s))
    (hDq : D ≤ cfg.timeLength k s ^ 2) (hδv : 0 < δv) (hδvD : δv ≤ D)
    (hdefD : cfg.N k ^ (-cfg.e₀) ≤ D)
    (hδb : 0 < δb) (hδbq : δb ≤ cfg.timeLength k s / 2)
    (hδbq2 : δb ≤ cfg.timeLength k s ^ 2)
    (haq : cfg.N k ^ (-s) ≤ cfg.timeLength k s)
    (hcap : ∀ (j : Fin 3 → ℤ) (n : ℤ),
      cfg.μ k {p | baseGridCode δb (nativeHorizontalLine (cfg.b k p.1) p.2) = j ∧
        ⌊cfg.hidden k p⌋ = n} ≤ ENNReal.ofReal (cfg.K k * δb ^ 3))
    (g : ℤ × ℤ × ℤ) :
    ∃ F : Finset (ℤ × ℤ),
      (F.card : ℝ) ≤ 2473901162496 * cfg.K k * (8 * cfg.K k ^ 4 + 3) ^ 7 /
        (cfg.N k ^ (-s) * (cfg.N k ^ (-s)) ^ cfg.d) ∧
      ∀ p ∈ cfg.goodSet k s, cfg.groupCode k D δv p.1 = g →
        (⌊p.2 / cfg.N k ^ (-s)⌋, ⌊cfg.hidden k p / cfg.N k ^ (-s)⌋) ∈ F := by
  classical
  have hK1 : 1 ≤ cfg.K k := h.subpower.1 k
  have hK0 : 0 ≤ cfg.K k := by linarith
  have hN : 2 ≤ cfg.N k := h.scale k
  have hq0 : 0 < cfg.timeLength k s := timeLength_pos k s
  have hq1 : cfg.timeLength k s ≤ 1 := timeLength_le_one k s
  have ha0 : 0 < cfg.N k ^ (-s) := Real.rpow_pos_of_pos (by linarith) _
  have ha1 : cfg.N k ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  set KK : ℝ := 8 * cfg.K k ^ 4 + 3 with hKK
  have hK4 : cfg.K k ≤ cfg.K k ^ 4 := by
    simpa using pow_le_pow_right₀ hK1 (show 1 ≤ 4 by norm_num)
  have hK2 : cfg.K k ^ 2 ≤ cfg.K k ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  have hK3 : cfg.K k ^ 3 ≤ cfg.K k ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
  have hKKK : cfg.K k ≤ KK := by rw [hKK]; nlinarith
  have hKK2 : cfg.K k ^ 2 ≤ KK := by rw [hKK]; nlinarith
  have hKK3 : cfg.K k ^ 3 ≤ KK := by rw [hKK]; nlinarith
  have hKK3' : (3 : ℝ) ≤ KK := by rw [hKK]; nlinarith [pow_nonneg hK0 4]
  let U : Set (α × ℝ) := cfg.goodSet k s ∩ {p | cfg.groupCode k D δv p.1 = g}
  by_cases hU : U.Nonempty
  swap
  · refine ⟨∅, ?_, fun p hp hg => (hU ⟨p, hp, hg⟩).elim⟩
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨y₀, hy₀, hy₀g⟩ := hU
  obtain ⟨i₀, -⟩ := goodSet_label hy₀
  let label : α × ℝ → Fin (cfg.n k s) := fun p =>
    if hp : ∃ i, p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i)
    then Classical.choose hp else i₀
  have hlabel : ∀ p ∈ cfg.goodSet k s,
      p.1 ∈ cfg.B k s (label p) ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s (label p)) := by
    intro p hp
    have hex := goodSet_label hp
    simp only [label, dite_eq_left hex]
    exact Classical.choose_spec hex
  obtain ⟨A, hAslope, hAfit⟩ := a.exists_affine_entries h hs
  let witness : Fin (cfg.n k s) → Set (α × ℝ) := fun i =>
    {p | p.1 ∈ cfg.B k s i ∧ p.2 ∈ I (cfg.T k s) (cfg.j k s i) ∧ |cfg.hidden k p| ≤ cfg.K k}
  let block : Fin (cfg.n k s) → ℤ := fun i => ((cfg.j k s i : ℕ) : ℤ)
  let center : Fin 3 → ℝ := ![(g.1 : ℝ) * D, (g.2.1 : ℝ) * D, (g.2.2 : ℝ) * δv]
  -- floors of the group codes
  have hfl0 : ∀ p ∈ U, |cfg.b k p.1 0 - center 0| ≤ D := by
    intro p hp
    have hg : cfg.groupCode k D δv p.1 = g := hp.2
    show |cfg.b k p.1 0 - (g.1 : ℝ) * D| ≤ D
    rw [← hg]
    exact abs_sub_floor_mul_le (cfg.b k p.1 0) D hD
  have hfl1 : ∀ p ∈ U, |cfg.b k p.1 1 - center 1| ≤ D := by
    intro p hp
    have hg : cfg.groupCode k D δv p.1 = g := hp.2
    show |cfg.b k p.1 1 - (g.2.1 : ℝ) * D| ≤ D
    rw [← hg]
    exact abs_sub_floor_mul_le (cfg.b k p.1 1) D hD
  have hfl3 : ∀ p ∈ U, |cfg.b k p.1 3 - center 2| ≤ δv := by
    intro p hp
    have hg : cfg.groupCode k D δv p.1 = g := hp.2
    show |cfg.b k p.1 3 - (g.2.2 : ℝ) * δv| ≤ δv
    rw [← hg]
    exact abs_sub_floor_mul_le (cfg.b k p.1 3) δv hδv
  have hp₀ : |center 0| ≤ KK := by
    have h1 := hfl0 y₀ ⟨hy₀, hy₀g⟩
    have h2 := goodSet_b0 hy₀
    have : |center 0| ≤ cfg.K k + D := by
      calc |center 0| = |cfg.b k y₀.1 0 - (cfg.b k y₀.1 0 - center 0)| := by ring_nf
        _ ≤ |cfg.b k y₀.1 0| + |cfg.b k y₀.1 0 - center 0| := abs_sub _ _
        _ ≤ _ := add_le_add h2 h1
    linarith
  have hp₂ : |center 2| ≤ KK := by
    have h1 := hfl3 y₀ ⟨hy₀, hy₀g⟩
    have h2 := goodSet_b3 hy₀
    have : |center 2| ≤ cfg.K k + δv := by
      calc |center 2| = |cfg.b k y₀.1 3 - (cfg.b k y₀.1 3 - center 2)| := by ring_nf
        _ ≤ |cfg.b k y₀.1 3| + |cfg.b k y₀.1 3 - center 2| := abs_sub _ _
        _ ≤ _ := add_le_add h2 h1
    linarith
  have hfin : IsFiniteMeasure (cfg.μ k) := h.incidence_finite k
  have hpointm : Measurable (fun p : α × ℝ => nativeHorizontalLine (cfg.b k p.1) p.2) := by
    apply Measurable.of_eval
    intro e
    fin_cases e
    · exact measurable_snd
    · exact (measurable_b_fst h k 0).add (measurable_snd.mul (measurable_b_fst h k 3))
    · exact (measurable_b_fst h k 1).add (measurable_snd.mul (measurable_b_fst h k 4))
  obtain ⟨F, hF, hmem⟩ := horizontal_group_spacetime_cover_pointwise (cfg.μ k) U
    (fun p => nativeHorizontalLine (cfg.b k p.1) p.2) (cfg.hidden k) (cfg.hidden k) label
    hpointm (measurable_hidden h k) witness (cfg.c k s) A block center
    (cfg.timeLength k s) KK D (cfg.N k ^ (-s)) cfg.d (cfg.K k) δb (cfg.K k)
    hq0 hq1 hKK3' ha0 ha1 haq hD.le hDa hDq hp₀ hp₂ hδb hK0 hδbq hδbq2
    (fun i => by simpa [block] using mid_abs_le_one (cfg := cfg) k s (cfg.j k s i))
    (by
      intro i i' hne hb
      have hj : cfg.j k s i = cfg.j k s i' := by
        apply Fin.ext
        have hb' : ((cfg.j k s i : ℕ) : ℤ) = ((cfg.j k s i' : ℕ) : ℤ) := hb
        exact_mod_cast hb'
      have hA := a.disjoint i i' hne hj
      refine Set.disjoint_left.mpr ?_
      intro p hp hp'
      exact Set.disjoint_left.mp hA (a.fitted_subset i hp.1) (a.fitted_subset i' hp'.1))
    (by
      intro i
      have heq : witness i = (cfg.B k s i ×ˢ I (cfg.T k s) (cfg.j k s i)) ∩
          {p | |cfg.hidden k p| ≤ cfg.K k} := by
        ext p
        simp only [witness, mem_ofPred_eq, mem_inter_iff, mem_prod, and_assoc]
      rw [heq]
      exact ((a.fitted_measurable i).prod measurableSet_Icc).inter
        (measurableSet_le (measurable_hidden h k).abs measurable_const))
    (by
      intro i
      refine le_trans ?_ (a.witness_floor h i)
      apply ENNReal.ofReal_le_ofReal
      have hnum : 0 ≤ cfg.timeLength k s ^ 4 * (cfg.N k ^ (-s)) ^ cfg.d := by positivity
      exact div_le_div_of_nonneg_left hnum (by positivity) hKK3)
    (fun i y hy => hy.2.2.trans hKKK)
    (by simpa only [mul_comm] using hcap)
    (by
      intro i y hy
      simpa [block] using a.mem_trueBox h i (a.fitted_subset i hy.1) hy.2.1 KK hKK2)
    (fun i => (a.coefficient_bound i 1).trans hKKK)
    (by
      intro i
      have hc := a.plane_center i
      have h1 : |cfg.c k s i 3 + cfg.c k s i 0 +
          (((cfg.j k s i : ℕ) : ℝ) + 1 / 2) * cfg.timeLength k s * cfg.c k s i 1| ≤
          cfg.K k * cfg.timeLength k s := by linarith [abs_nonneg (cfg.c k s i 4 -
            (((cfg.j k s i : ℕ) : ℝ) + 1 / 2) * cfg.timeLength k s)]
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hKKK hq0.le)
      simpa [block] using h2)
    (by
      intro i
      have hc := a.plane_center i
      have h1 : |cfg.c k s i 4 - (((cfg.j k s i : ℕ) : ℝ) + 1 / 2) * cfg.timeLength k s| ≤
          cfg.K k * cfg.timeLength k s := by linarith [abs_nonneg (cfg.c k s i 3 + cfg.c k s i 0 +
            (((cfg.j k s i : ℕ) : ℝ) + 1 / 2) * cfg.timeLength k s * cfg.c k s i 1)]
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hKKK hq0.le)
      simpa [block] using h2)
    (fun i e => (hAslope i e).trans (by rw [hKK]; linarith))
    (fun y hy => goodSet_time hy.1)
    (fun y hy => goodSet_hidden hy.1)
    (by
      intro y hy
      have ht := goodSet_time hy.1
      have ht1 : |y.2| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      have h0 := hfl0 y hy
      have h3 := hfl3 y hy
      rw [nativeHorizontalLine_one, nativeHorizontalLine_zero]
      unfold referenceZ
      calc
        _ = |(cfg.b k y.1 0 - center 0) + y.2 * (cfg.b k y.1 3 - center 2)| := by ring_nf
        _ ≤ |cfg.b k y.1 0 - center 0| + |y.2 * (cfg.b k y.1 3 - center 2)| := abs_add_le _ _
        _ ≤ D + 1 * D := by
          apply add_le_add h0
          rw [abs_mul]
          exact mul_le_mul ht1 (h3.trans hδvD) (abs_nonneg _) zero_le_one
        _ = 2 * D := by ring)
    (by
      intro y hy
      have ht := goodSet_time hy.1
      have ht1 : |y.2| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      have h0 := hfl0 y hy
      have h1 := hfl1 y hy
      have hdef := (goodSet_defect hy.1).trans hdefD
      rw [nativeHorizontalLine_two, nativeHorizontalLine_zero]
      unfold referenceY
      calc
        _ = |(cfg.b k y.1 1 - center 1) +
            y.2 * ((cfg.b k y.1 4 + cfg.b k y.1 0) - (cfg.b k y.1 0 - center 0))| := by ring_nf
        _ ≤ |cfg.b k y.1 1 - center 1| +
            |y.2 * ((cfg.b k y.1 4 + cfg.b k y.1 0) - (cfg.b k y.1 0 - center 0))| :=
          abs_add_le _ _
        _ ≤ D + 1 * (D + D) := by
          apply add_le_add h1
          rw [abs_mul]
          exact mul_le_mul ht1 ((abs_sub _ _).trans (add_le_add hdef h0)) (abs_nonneg _)
            zero_le_one
        _ = 3 * D := by ring)
    (by
      intro y hy
      obtain ⟨hB, hI⟩ := hlabel y hy.1
      simpa [block] using a.mem_trueBox h (label y) (a.fitted_subset _ hB) hI KK hKK2)
    (by
      intro y hy
      obtain ⟨hB, hI⟩ := hlabel y hy.1
      have hf := hAfit (label y) y.1 hB y.2 hI
      have heq : cfg.hidden k y - affineBaseEval (A (label y))
          (nativeHorizontalLine (cfg.b k y.1) y.2) =
          cfg.b k y.1 2 + y.2 * cfg.b k y.1 5 - (A (label y) 0 + A (label y) 1 * y.2 +
            A (label y) 2 * (cfg.b k y.1 0 + y.2 * cfg.b k y.1 3) +
            A (label y) 3 * (cfg.b k y.1 1 + y.2 * cfg.b k y.1 4)) := by
        simp only [hidden, affineBaseEval, nativeHorizontalLine_zero, nativeHorizontalLine_one,
          nativeHorizontalLine_two]
      rw [heq]
      exact hf.trans (mul_le_mul_of_nonneg_right hKKK ha0.le))
  refine ⟨F, hF, ?_⟩
  intro p hp hg
  simpa only [nativeHorizontalLine_zero] using hmem p ⟨hp, hg⟩

end Data

end

end Submission.Obl.k4_critical_derivative_evaluation_lists
