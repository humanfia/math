import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

noncomputable section

abbrev putnam_1993_b3_solution : ℚ × ℚ := (5 / 4, -1 / 4)
-- (5 / 4, -1 / 4)

private def putnam_1993_b3_eventFin : Set (Fin 2 → ℝ) :=
  {p | 0 < p ∧ p < 1 ∧ Even (round (p 0 / p 1))}

private def putnam_1993_b3_eventClosed : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ (0 < q.1 ∨ 0 < q.2) ∧
       q.1 ≤ 1 ∧ q.2 ≤ 1 ∧ (q.1 < 1 ∨ q.2 < 1) ∧
       Even (round (q.1 / q.2))}

private def putnam_1993_b3_eventOpen : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧
       Even (round (q.1 / q.2))}

private def putnam_1993_b3_A0 : Set (ℝ × ℝ) :=
  regionBetween (fun x : ℝ => 2 * x) (fun _ : ℝ => 1)
    (Set.Ioc 0 (1 / 2 : ℝ))

private def putnam_1993_b3_strip (n : ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧
       p.2 ∈ Set.Ioc (p.1 / (2 * (n : ℝ) + 5 / 2))
                      (p.1 / (2 * (n : ℝ) + 3 / 2))}

private def putnam_1993_b3_eventCalc : Set (ℝ × ℝ) :=
  putnam_1993_b3_A0 ∪ ⋃ n : ℕ, putnam_1993_b3_strip n

private def putnam_1993_b3_boundary : Set (ℝ × ℝ) :=
  {q | q.1 = (0 : ℝ)} ∪ {q | q.1 = 1} ∪
    {q | q.2 = 0} ∪ {q | q.2 = 1}

private def putnam_1993_b3_term (n : ℕ) : ℝ :=
  1 / (4 * (n : ℝ) + 3) - 1 / (4 * (n : ℝ) + 5)

private def putnam_1993_b3_alt (i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)

private lemma putnam_1993_b3_eventFin_preimage :
    putnam_1993_b3_eventFin =
      MeasurableEquiv.finTwoArrow ⁻¹' putnam_1993_b3_eventClosed := by
  ext p
  simp [putnam_1993_b3_eventFin, putnam_1993_b3_eventClosed,
    MeasurableEquiv.finTwoArrow_apply, Pi.lt_def, Pi.le_def, Fin.forall_fin_two]
  tauto

private lemma putnam_1993_b3_measurable_round_ratio :
    Measurable (fun q : ℝ × ℝ => round (q.1 / q.2)) := by
  rw [show (fun q : ℝ × ℝ => round (q.1 / q.2)) =
      fun q => Int.floor (q.1 / q.2 + 1 / 2) by
    funext q
    rw [round_eq]]
  exact ((measurable_fst.div measurable_snd).add measurable_const).floor

private lemma putnam_1993_b3_measurableSet_even_round_ratio :
    MeasurableSet {q : ℝ × ℝ | Even (round (q.1 / q.2))} := by
  exact (Set.Countable.measurableSet (Set.to_countable {z : ℤ | Even z})).preimage
    putnam_1993_b3_measurable_round_ratio

private lemma putnam_1993_b3_measurableSet_eventClosed :
    MeasurableSet putnam_1993_b3_eventClosed := by
  have h0 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
    measurableSet_le measurable_const measurable_fst
  have h1 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have h2 : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∨ 0 < q.2} := by
    rw [Set.ofPred_or]
    exact (measurableSet_lt measurable_const measurable_fst).union
      (measurableSet_lt measurable_const measurable_snd)
  have h3 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ 1} :=
    measurableSet_le measurable_fst measurable_const
  have h4 : MeasurableSet {q : ℝ × ℝ | q.2 ≤ 1} :=
    measurableSet_le measurable_snd measurable_const
  have h5 : MeasurableSet {q : ℝ × ℝ | q.1 < 1 ∨ q.2 < 1} :=
    (measurableSet_lt measurable_fst measurable_const).union
      (measurableSet_lt measurable_snd measurable_const)
  have h6 : MeasurableSet {q : ℝ × ℝ | Even (round (q.1 / q.2))} :=
    putnam_1993_b3_measurableSet_even_round_ratio
  have h := h0.inter (h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6)))))
  simpa only [putnam_1993_b3_eventClosed, setOf_and, and_assoc] using h

private lemma putnam_1993_b3_fst_line_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.1 = c} = 0 := by
  rw [show ({q : ℝ × ℝ | q.1 = c} : Set (ℝ × ℝ)) =
      ({c} : Set ℝ) ×ˢ (Set.univ : Set ℝ) by
    ext q
    simp]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma putnam_1993_b3_snd_line_zero (c : ℝ) :
    (volume : Measure (ℝ × ℝ)) {q : ℝ × ℝ | q.2 = c} = 0 := by
  rw [show ({q : ℝ × ℝ | q.2 = c} : Set (ℝ × ℝ)) =
      (Set.univ : Set ℝ) ×ˢ ({c} : Set ℝ) by
    ext q
    simp]
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

private lemma putnam_1993_b3_boundary_zero :
    (volume : Measure (ℝ × ℝ)) putnam_1993_b3_boundary = 0 := by
  unfold putnam_1993_b3_boundary
  simp [putnam_1993_b3_fst_line_zero, putnam_1993_b3_snd_line_zero]

private lemma putnam_1993_b3_eventClosed_iff_eventOpen_of_not_boundary {q : ℝ × ℝ}
    (hx0 : q.1 ≠ 0) (hx1 : q.1 ≠ 1) (hy0 : q.2 ≠ 0) (hy1 : q.2 ≠ 1) :
    q ∈ putnam_1993_b3_eventClosed ↔ q ∈ putnam_1993_b3_eventOpen := by
  constructor
  · intro hq
    rcases hq with ⟨hx0le, hy0le, _hpos, hx1le, hy1le, _hlt1, he⟩
    have hxpos : 0 < q.1 := lt_of_le_of_ne hx0le (Ne.symm hx0)
    have hypos : 0 < q.2 := lt_of_le_of_ne hy0le (Ne.symm hy0)
    have hxlt1 : q.1 < 1 := lt_of_le_of_ne hx1le hx1
    have hylt1 : q.2 < 1 := lt_of_le_of_ne hy1le hy1
    exact ⟨hxpos, hxlt1, hypos, hylt1, he⟩
  · intro hq
    rcases hq with ⟨hxpos, hxlt1, hypos, hylt1, he⟩
    exact ⟨hxpos.le, hypos.le, Or.inl hxpos, hxlt1.le, hylt1.le, Or.inl hxlt1, he⟩

private lemma putnam_1993_b3_eventClosed_ae_eventOpen :
    putnam_1993_b3_eventClosed =ᶠ[ae (volume : Measure (ℝ × ℝ))]
      putnam_1993_b3_eventOpen := by
  rw [Filter.eventuallyEq_set, ae_iff]
  refine measure_mono_null ?_ putnam_1993_b3_boundary_zero
  intro q hq
  by_contra hnot
  have hx0 : q.1 ≠ 0 := by
    intro h
    apply hnot
    simp [putnam_1993_b3_boundary, h]
  have hx1 : q.1 ≠ 1 := by
    intro h
    apply hnot
    simp [putnam_1993_b3_boundary, h]
  have hy0 : q.2 ≠ 0 := by
    intro h
    apply hnot
    simp [putnam_1993_b3_boundary, h]
  have hy1 : q.2 ≠ 1 := by
    intro h
    apply hnot
    simp [putnam_1993_b3_boundary, h]
  exact hq (putnam_1993_b3_eventClosed_iff_eventOpen_of_not_boundary hx0 hx1 hy0 hy1)

private lemma putnam_1993_b3_round_nonneg_of_pos {z : ℝ} (hz : 0 < z) :
    0 ≤ round z := by
  rw [round_eq]
  exact Int.floor_nonneg.mpr (by linarith)

private lemma putnam_1993_b3_even_nonneg_int_cases {k : ℤ} (hk0 : 0 ≤ k)
    (hke : Even k) :
    k = 0 ∨ ∃ n : ℕ, k = (2 * (n + 1) : ℕ) := by
  rcases Int.eq_ofNat_of_zero_le hk0 with ⟨m, rfl⟩
  have hmEven : Even m := by exact_mod_cast hke
  rcases hmEven with ⟨j, hj⟩
  cases j with
  | zero =>
      left
      omega
  | succ j =>
      right
      refine ⟨j, ?_⟩
      omega

private lemma putnam_1993_b3_round_zero_imp_two_mul_lt {x y : ℝ} (hy : 0 < y)
    (hr : round (x / y) = 0) :
    2 * x < y := by
  have hzlt : x / y < (1 : ℝ) / 2 := (round_eq_zero_iff.mp hr).2
  have hxy : x < ((1 : ℝ) / 2) * y := (div_lt_iff₀ hy).mp hzlt
  nlinarith

private lemma putnam_1993_b3_strip_bounds_of_round {x y : ℝ} (n : ℕ) (hy : 0 < y)
    (hr : round (x / y) = ((2 * (n + 1) : ℕ) : ℤ)) :
    x / (2 * (n : ℝ) + 5 / 2) < y ∧
      y ≤ x / (2 * (n : ℝ) + 3 / 2) := by
  have hI := (round_eq_iff.mp hr)
  have hk_low : ((((2 * (n + 1) : ℕ) : ℤ) : ℝ) - 1 / 2) =
      2 * (n : ℝ) + 3 / 2 := by
    norm_num
    ring
  have hk_high : ((((2 * (n + 1) : ℕ) : ℤ) : ℝ) + 1 / 2) =
      2 * (n : ℝ) + 5 / 2 := by
    norm_num
    ring
  rw [hk_low, hk_high] at hI
  constructor
  · have hb : 0 < 2 * (n : ℝ) + 5 / 2 := by positivity
    have hxy : x < (2 * (n : ℝ) + 5 / 2) * y := (div_lt_iff₀ hy).mp hI.2
    exact (div_lt_iff₀ hb).mpr (by nlinarith)
  · have ha : 0 < 2 * (n : ℝ) + 3 / 2 := by positivity
    have hxy : (2 * (n : ℝ) + 3 / 2) * y ≤ x := (le_div_iff₀ hy).mp hI.1
    exact (le_div_iff₀ ha).mpr (by nlinarith)

private lemma putnam_1993_b3_round_eq_of_strip_bounds {x y : ℝ} (n : ℕ)
    (hy : 0 < y)
    (hlo : x / (2 * (n : ℝ) + 5 / 2) < y)
    (hhi : y ≤ x / (2 * (n : ℝ) + 3 / 2)) :
    round (x / y) = ((2 * (n + 1) : ℕ) : ℤ) := by
  rw [round_eq_iff]
  have hk_low : ((((2 * (n + 1) : ℕ) : ℤ) : ℝ) - 1 / 2) =
      2 * (n : ℝ) + 3 / 2 := by
    norm_num
    ring
  have hk_high : ((((2 * (n + 1) : ℕ) : ℤ) : ℝ) + 1 / 2) =
      2 * (n : ℝ) + 5 / 2 := by
    norm_num
    ring
  rw [hk_low, hk_high]
  constructor
  · have ha : 0 < 2 * (n : ℝ) + 3 / 2 := by positivity
    have hxy0 : y * (2 * (n : ℝ) + 3 / 2) ≤ x := (le_div_iff₀ ha).mp hhi
    have hxy : (2 * (n : ℝ) + 3 / 2) * y ≤ x := by nlinarith
    exact (le_div_iff₀ hy).mpr hxy
  · have hb : 0 < 2 * (n : ℝ) + 5 / 2 := by positivity
    have hxy0 : x < y * (2 * (n : ℝ) + 5 / 2) := (div_lt_iff₀ hb).mp hlo
    have hxy : x < (2 * (n : ℝ) + 5 / 2) * y := by nlinarith
    exact (div_lt_iff₀ hy).mpr hxy

private lemma putnam_1993_b3_even_two_mul_succ (n : ℕ) :
    Even (((2 * (n + 1) : ℕ) : ℤ)) := by
  use ((n + 1 : ℕ) : ℤ)
  omega

private lemma putnam_1993_b3_round_eq_of_A0_mem {q : ℝ × ℝ}
    (hq : q ∈ putnam_1993_b3_A0) :
    round (q.1 / q.2) = 0 := by
  rcases hq with ⟨hxI, hyI⟩
  have hx0 : 0 < q.1 := hxI.1
  have hy0 : 0 < q.2 := by nlinarith [hyI.1, hx0]
  rw [round_eq_zero_iff]
  constructor
  · have hzpos : 0 < q.1 / q.2 := div_pos hx0 hy0
    linarith
  · have hxy : q.1 < (1 / 2 : ℝ) * q.2 := by nlinarith [hyI.1]
    exact (div_lt_iff₀ hy0).mpr hxy

private lemma putnam_1993_b3_round_eq_of_strip_mem {q : ℝ × ℝ} {n : ℕ}
    (hq : q ∈ putnam_1993_b3_strip n) :
    round (q.1 / q.2) = ((2 * (n + 1) : ℕ) : ℤ) := by
  rcases hq with ⟨hxI, hyI⟩
  have hy0 : 0 < q.2 := by
    have hx0 : 0 < q.1 := hxI.1
    have hlow_pos : 0 < q.1 / (2 * (n : ℝ) + 5 / 2) := by positivity
    exact lt_trans hlow_pos hyI.1
  exact putnam_1993_b3_round_eq_of_strip_bounds n hy0 hyI.1 hyI.2

private lemma putnam_1993_b3_eventOpen_iff_eventCalc_of_fst_ne_one {q : ℝ × ℝ}
    (hq1 : q.1 ≠ 1) :
    q ∈ putnam_1993_b3_eventOpen ↔ q ∈ putnam_1993_b3_eventCalc := by
  constructor
  · intro hq
    rcases hq with ⟨hx0, hx1, hy0, hy1, heven⟩
    have hzpos : 0 < q.1 / q.2 := div_pos hx0 hy0
    have hk0 : 0 ≤ round (q.1 / q.2) := putnam_1993_b3_round_nonneg_of_pos hzpos
    rcases putnam_1993_b3_even_nonneg_int_cases hk0 heven with hzero | ⟨n, hn⟩
    · left
      have h2xy : 2 * q.1 < q.2 :=
        putnam_1993_b3_round_zero_imp_two_mul_lt hy0 hzero
      have hxhalf : q.1 ≤ (1 : ℝ) / 2 := by nlinarith
      exact ⟨⟨hx0, hxhalf⟩, ⟨h2xy, hy1⟩⟩
    · right
      refine mem_iUnion.mpr ⟨n, ?_⟩
      have hbounds := putnam_1993_b3_strip_bounds_of_round n hy0 hn
      exact ⟨⟨hx0, le_of_lt hx1⟩, hbounds⟩
  · intro hq
    rcases hq with hA | hS
    · rcases hA with ⟨hxI, hyI⟩
      have hx0 : 0 < q.1 := hxI.1
      have hx1 : q.1 < 1 := by nlinarith [hxI.2]
      have hy0 : 0 < q.2 := by nlinarith [hyI.1, hx0]
      have hy1 : q.2 < 1 := hyI.2
      have hr : round (q.1 / q.2) = 0 := putnam_1993_b3_round_eq_of_A0_mem ⟨hxI, hyI⟩
      exact ⟨hx0, hx1, hy0, hy1, by rw [hr]; norm_num⟩
    · rcases mem_iUnion.mp hS with ⟨n, hstrip⟩
      rcases hstrip with ⟨hxI, hyI⟩
      have hx0 : 0 < q.1 := hxI.1
      have hx1 : q.1 < 1 := lt_of_le_of_ne hxI.2 hq1
      have hy0 : 0 < q.2 := by
        have hlow_pos : 0 < q.1 / (2 * (n : ℝ) + 5 / 2) := by positivity
        exact lt_trans hlow_pos hyI.1
      have hy1 : q.2 < 1 := by
        have ha : 0 < 2 * (n : ℝ) + 3 / 2 := by positivity
        have hnnonneg : 0 ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
        have hden_gt_one : 1 < 2 * (n : ℝ) + 3 / 2 := by nlinarith
        have hx_lt_den : q.1 < 2 * (n : ℝ) + 3 / 2 := by nlinarith
        have hupper_lt : q.1 / (2 * (n : ℝ) + 3 / 2) < 1 :=
          (div_lt_iff₀ ha).mpr (by nlinarith)
        exact lt_of_le_of_lt hyI.2 hupper_lt
      have hr := putnam_1993_b3_round_eq_of_strip_bounds n hy0 hyI.1 hyI.2
      exact ⟨hx0, hx1, hy0, hy1, by rw [hr]; exact putnam_1993_b3_even_two_mul_succ n⟩

private lemma putnam_1993_b3_eventOpen_ae_eventCalc :
    putnam_1993_b3_eventOpen =ᶠ[ae (volume : Measure (ℝ × ℝ))]
      putnam_1993_b3_eventCalc := by
  rw [Filter.eventuallyEq_set, ae_iff]
  refine measure_mono_null ?_ (putnam_1993_b3_fst_line_zero 1)
  intro q hq
  by_contra hnot
  have hq1 : q.1 ≠ 1 := by
    intro h
    exact hnot h
  exact hq (putnam_1993_b3_eventOpen_iff_eventCalc_of_fst_ne_one hq1)

private lemma putnam_1993_b3_measurableSet_strip (n : ℕ) :
    MeasurableSet (putnam_1993_b3_strip n) := by
  change MeasurableSet
    {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧
      p.2 ∈ Set.Ioc ((fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2)) p.1)
        ((fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2)) p.1)}
  exact measurableSet_region_between_oc
    (show Measurable (fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2)) by fun_prop)
    (show Measurable (fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2)) by fun_prop)
    measurableSet_Ioc

private lemma putnam_1993_b3_disjoint_A0_strip (n : ℕ) :
    Disjoint putnam_1993_b3_A0 (putnam_1993_b3_strip n) := by
  rw [Set.disjoint_left]
  intro q hA hS
  have h0 := putnam_1993_b3_round_eq_of_A0_mem hA
  have hn := putnam_1993_b3_round_eq_of_strip_mem hS
  have hcast : (0 : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) := h0.symm.trans hn
  omega

private lemma putnam_1993_b3_disjoint_A0_iUnion_strip :
    Disjoint putnam_1993_b3_A0 (⋃ n : ℕ, putnam_1993_b3_strip n) := by
  rw [Set.disjoint_left]
  intro q hA hU
  rcases mem_iUnion.mp hU with ⟨n, hS⟩
  exact (Set.disjoint_left.mp (putnam_1993_b3_disjoint_A0_strip n)) hA hS

private lemma putnam_1993_b3_pairwise_disjoint_strip :
    Pairwise (Function.onFun Disjoint putnam_1993_b3_strip) := by
  intro n m hnm
  change Disjoint (putnam_1993_b3_strip n) (putnam_1993_b3_strip m)
  rw [Set.disjoint_left]
  intro q hn hm
  have hrn := putnam_1993_b3_round_eq_of_strip_mem hn
  have hrm := putnam_1993_b3_round_eq_of_strip_mem hm
  have hnat : 2 * (n + 1) = 2 * (m + 1) := by exact_mod_cast hrn.symm.trans hrm
  omega

private lemma putnam_1993_b3_volume_region_between_oc_eq_lintegral'
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {s : Set α}
    (hf : Measurable f) (hg : Measurable g) (hs : MeasurableSet s) :
    μ.prod volume {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Ioc (f p.1) (g p.1)} =
      ∫⁻ y in s, ENNReal.ofReal ((g - f) y) ∂μ := by
  classical
  rw [Measure.prod_apply]
  · have h :
        (fun x => volume {a | x ∈ s ∧ a ∈ Ioc (f x) (g x)}) =
          s.indicator fun x => ENNReal.ofReal (g x - f x) := by
      funext x
      rw [indicator_apply]
      split_ifs with hx
      · have hxset : {a | x ∈ s ∧ a ∈ Ioc (f x) (g x)} = Ioc (f x) (g x) := by
          ext a
          simp [hx]
        simp only [hxset, Real.volume_Ioc]
      · have hxset : {a | x ∈ s ∧ a ∈ Ioc (f x) (g x)} = ∅ := by
          ext a
          simp [hx]
        simp only [hxset, measure_empty]
    change ∫⁻ x, volume {a | x ∈ s ∧ a ∈ Ioc (f x) (g x)} ∂μ = _
    rw [h, lintegral_indicator] <;> simp only [hs, Pi.sub_apply]
  · exact measurableSet_region_between_oc hf hg hs

private lemma putnam_1993_b3_volume_region_between_oc_eq_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {f g : α → ℝ} {s : Set α}
    (hf : Measurable f) (hg : Measurable g)
    (f_int : IntegrableOn f s μ) (g_int : IntegrableOn g s μ)
    (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    μ.prod volume {p : α × ℝ | p.1 ∈ s ∧ p.2 ∈ Ioc (f p.1) (g p.1)} =
      ENNReal.ofReal (∫ y in s, (g - f) y ∂μ) := by
  have hnn : 0 ≤ᵐ[μ.restrict s] (g - f) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    exact sub_nonneg.2 (hfg x hx)
  rw [putnam_1993_b3_volume_region_between_oc_eq_lintegral' hf hg hs]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (μ := μ.restrict s)
    (f := g - f) (g_int.sub f_int) hnn).symm

private lemma putnam_1993_b3_volume_A0 :
    (volume : Measure (ℝ × ℝ)) putnam_1993_b3_A0 = ENNReal.ofReal (1 / 4 : ℝ) := by
  rw [putnam_1993_b3_A0, Measure.volume_eq_prod]
  rw [volume_regionBetween_eq_integral]
  · congr 1
    change (∫ x in Set.Ioc (0 : ℝ) (1 / 2 : ℝ), (1 : ℝ) - 2 * x) =
      (1 / 4 : ℝ)
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num)]
    rw [intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const]
      rw [intervalIntegral.integral_const_mul]
      rw [integral_id]
      norm_num
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact (by fun_prop : Continuous fun x : ℝ => 2 * x).integrableOn_Ioc
  · exact (by fun_prop : Continuous fun _x : ℝ => (1 : ℝ)).integrableOn_Ioc
  · exact measurableSet_Ioc
  · intro x hx
    rw [mem_Ioc] at hx
    nlinarith

private lemma putnam_1993_b3_strip_integral (n : ℕ) :
    (∫ x in Set.Ioc (0 : ℝ) 1,
        x / (2 * (n : ℝ) + 3 / 2) - x / (2 * (n : ℝ) + 5 / 2)) =
      putnam_1993_b3_term n := by
  rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  rw [intervalIntegral.integral_sub]
  · rw [show (fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2)) =
        fun x => x * (2 * (n : ℝ) + 3 / 2)⁻¹ by
      funext x
      ring]
    rw [show (fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2)) =
        fun x => x * (2 * (n : ℝ) + 5 / 2)⁻¹ by
      funext x
      ring]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    rw [integral_id]
    simp [putnam_1993_b3_term]
    have h1 : (3 : ℝ) + (n : ℝ) * 4 ≠ 0 := by positivity
    have h2 : (5 : ℝ) + (n : ℝ) * 4 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma putnam_1993_b3_volume_strip (n : ℕ) :
    (volume : Measure (ℝ × ℝ)) (putnam_1993_b3_strip n) =
      ENNReal.ofReal (putnam_1993_b3_term n) := by
  rw [putnam_1993_b3_strip, Measure.volume_eq_prod]
  change (volume.prod volume)
      {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧
        p.2 ∈ Set.Ioc ((fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2)) p.1)
          ((fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2)) p.1)} =
    ENNReal.ofReal (putnam_1993_b3_term n)
  calc
    (volume.prod volume)
        {p : ℝ × ℝ | p.1 ∈ Set.Ioc (0 : ℝ) 1 ∧
          p.2 ∈ Set.Ioc ((fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2)) p.1)
            ((fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2)) p.1)}
        = ENNReal.ofReal (∫ x in Set.Ioc (0 : ℝ) 1,
            ((fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2)) -
             (fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2))) x ∂(volume : Measure ℝ)) := by
          exact putnam_1993_b3_volume_region_between_oc_eq_integral
            (μ := (volume : Measure ℝ))
            (f := fun x : ℝ => x / (2 * (n : ℝ) + 5 / 2))
            (g := fun x : ℝ => x / (2 * (n : ℝ) + 3 / 2))
            (s := Set.Ioc (0 : ℝ) 1)
            (by fun_prop) (by fun_prop)
            ((by fun_prop : Continuous fun x : ℝ =>
              x / (2 * (n : ℝ) + 5 / 2)).integrableOn_Ioc)
            ((by fun_prop : Continuous fun x : ℝ =>
              x / (2 * (n : ℝ) + 3 / 2)).integrableOn_Ioc)
            measurableSet_Ioc
            (by
              intro x hx
              have hxnonneg : 0 ≤ x := hx.1.le
              have hpos : 0 < 2 * (n : ℝ) + 3 / 2 := by positivity
              have hle : 2 * (n : ℝ) + 3 / 2 ≤
                  2 * (n : ℝ) + 5 / 2 := by linarith
              have hrec := one_div_le_one_div_of_le hpos hle
              have hmul := mul_le_mul_of_nonneg_left hrec hxnonneg
              simpa [div_eq_mul_inv, one_div] using hmul)
    _ = ENNReal.ofReal (putnam_1993_b3_term n) := by
      congr 1
      exact putnam_1993_b3_strip_integral n

private lemma putnam_1993_b3_term_nonneg (n : ℕ) :
    0 ≤ putnam_1993_b3_term n := by
  have hpos : 0 < 4 * (n : ℝ) + 3 := by positivity
  have hle : 4 * (n : ℝ) + 3 ≤ 4 * (n : ℝ) + 5 := by linarith
  have h := one_div_le_one_div_of_le hpos hle
  simpa [putnam_1993_b3_term] using sub_nonneg.mpr h

private lemma putnam_1993_b3_finite_sum_identity (N : ℕ) :
    (∑ n ∈ Finset.range N, putnam_1993_b3_term n) =
      1 - ∑ i ∈ Finset.range (2 * N + 1), putnam_1993_b3_alt i := by
  induction N with
  | zero =>
      norm_num [putnam_1993_b3_term, putnam_1993_b3_alt]
  | succ N ih =>
      calc
        (∑ n ∈ Finset.range (N + 1), putnam_1993_b3_term n)
            = (∑ n ∈ Finset.range N, putnam_1993_b3_term n) +
                putnam_1993_b3_term N := by
              rw [Finset.sum_range_succ]
        _ = 1 - ∑ i ∈ Finset.range (2 * N + 1), putnam_1993_b3_alt i +
              putnam_1993_b3_term N := by
              rw [ih]
        _ = 1 - ∑ i ∈ Finset.range (2 * (N + 1) + 1),
              putnam_1993_b3_alt i := by
          have hidx : 2 * (N + 1) + 1 = (2 * N + 1).succ.succ := by omega
          have hodd : (-1 : ℝ) ^ (2 * N + 1) = -1 := by
            rw [pow_add]
            simp [pow_mul]
          have heven : (-1 : ℝ) ^ (2 * N + 2) = 1 := by
            rw [show 2 * N + 2 = 2 * (N + 1) by omega]
            simp [pow_mul]
          conv_rhs =>
            rw [hidx, Finset.sum_range_succ, Finset.sum_range_succ]
          simp [putnam_1993_b3_term, putnam_1993_b3_alt, hodd, heven]
          ring_nf

private lemma putnam_1993_b3_term_hasSum :
    HasSum putnam_1993_b3_term (1 - Real.pi / 4) := by
  have hidx_tend : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b, ?_⟩
    intro a ha
    omega
  have hcomp := Real.tendsto_sum_pi_div_four.comp hidx_tend
  have hpartial : Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range N, putnam_1993_b3_term n)
      atTop (𝓝 (1 - Real.pi / 4)) := by
    have hpartial_eq :
        (fun N : ℕ => ∑ n ∈ Finset.range N, putnam_1993_b3_term n) =
          fun N : ℕ => 1 -
            ∑ i ∈ Finset.range (2 * N + 1), putnam_1993_b3_alt i := by
      funext N
      exact putnam_1993_b3_finite_sum_identity N
    rw [hpartial_eq]
    simpa [putnam_1993_b3_alt] using tendsto_const_nhds.sub hcomp
  exact (hasSum_iff_tendsto_nat_of_nonneg putnam_1993_b3_term_nonneg
    (1 - Real.pi / 4)).2 hpartial

private lemma putnam_1993_b3_tsum_ofReal_term :
    (∑' n : ℕ, ENNReal.ofReal (putnam_1993_b3_term n)) =
      ENNReal.ofReal (1 - Real.pi / 4) := by
  have hs : Summable putnam_1993_b3_term := putnam_1993_b3_term_hasSum.summable
  calc
    (∑' n : ℕ, ENNReal.ofReal (putnam_1993_b3_term n)) =
        ENNReal.ofReal (∑' n : ℕ, putnam_1993_b3_term n) := by
          exact (ENNReal.ofReal_tsum_of_nonneg putnam_1993_b3_term_nonneg hs).symm
    _ = ENNReal.ofReal (1 - Real.pi / 4) := by
          rw [putnam_1993_b3_term_hasSum.tsum_eq]

private lemma putnam_1993_b3_volume_eventCalc :
    (volume : Measure (ℝ × ℝ)) putnam_1993_b3_eventCalc =
      ENNReal.ofReal ((5 - Real.pi) / 4) := by
  have hUnion_meas : MeasurableSet (⋃ n : ℕ, putnam_1993_b3_strip n) :=
    MeasurableSet.iUnion putnam_1993_b3_measurableSet_strip
  calc
    (volume : Measure (ℝ × ℝ)) putnam_1993_b3_eventCalc
        = (volume : Measure (ℝ × ℝ)) putnam_1993_b3_A0 +
            (volume : Measure (ℝ × ℝ)) (⋃ n : ℕ, putnam_1993_b3_strip n) := by
              rw [putnam_1993_b3_eventCalc]
              exact measure_union putnam_1993_b3_disjoint_A0_iUnion_strip hUnion_meas
    _ = ENNReal.ofReal (1 / 4 : ℝ) +
          ∑' n : ℕ, (volume : Measure (ℝ × ℝ)) (putnam_1993_b3_strip n) := by
              rw [putnam_1993_b3_volume_A0]
              rw [measure_iUnion putnam_1993_b3_pairwise_disjoint_strip
                putnam_1993_b3_measurableSet_strip]
    _ = ENNReal.ofReal (1 / 4 : ℝ) +
          ∑' n : ℕ, ENNReal.ofReal (putnam_1993_b3_term n) := by
              congr 1
              apply tsum_congr
              intro n
              rw [putnam_1993_b3_volume_strip]
    _ = ENNReal.ofReal (1 / 4 : ℝ) + ENNReal.ofReal (1 - Real.pi / 4) := by
              rw [putnam_1993_b3_tsum_ofReal_term]
    _ = ENNReal.ofReal ((5 - Real.pi) / 4) := by
              have hnonneg : 0 ≤ 1 - Real.pi / 4 := by nlinarith [Real.pi_le_four]
              rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) hnonneg]
              congr 1
              ring

private lemma putnam_1993_b3_volume_fin_event :
    ((volume : Measure (Fin 2 → ℝ)) putnam_1993_b3_eventFin).toReal =
      (5 - Real.pi) / 4 := by
  have hclosed_null :
      NullMeasurableSet putnam_1993_b3_eventClosed
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    putnam_1993_b3_measurableSet_eventClosed.nullMeasurableSet
  have hmap := (MeasureTheory.measurePreserving_finTwoArrow
    (volume : Measure ℝ)).measure_preimage hclosed_null
  calc
    ((volume : Measure (Fin 2 → ℝ)) putnam_1993_b3_eventFin).toReal
        = (((Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
            putnam_1993_b3_eventFin)).toReal := by
              rw [MeasureTheory.volume_pi]
    _ = (((Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
            (MeasurableEquiv.finTwoArrow ⁻¹' putnam_1993_b3_eventClosed))).toReal := by
              rw [putnam_1993_b3_eventFin_preimage]
    _ = (((volume : Measure ℝ).prod (volume : Measure ℝ))
            putnam_1993_b3_eventClosed).toReal := by
              rw [hmap]
    _ = ((volume : Measure (ℝ × ℝ)) putnam_1993_b3_eventClosed).toReal := by
              rw [Measure.volume_eq_prod]
    _ = ((volume : Measure (ℝ × ℝ)) putnam_1993_b3_eventOpen).toReal := by
              rw [measure_congr putnam_1993_b3_eventClosed_ae_eventOpen]
    _ = ((volume : Measure (ℝ × ℝ)) putnam_1993_b3_eventCalc).toReal := by
              rw [measure_congr putnam_1993_b3_eventOpen_ae_eventCalc]
    _ = (5 - Real.pi) / 4 := by
              rw [putnam_1993_b3_volume_eventCalc]
              exact ENNReal.toReal_ofReal (by nlinarith [Real.pi_le_four] : 0 ≤ (5 - Real.pi) / 4)

/--
Two real numbers $x$ and $y$ are chosen at random in the interval $(0,1)$ with respect to the uniform distribution. What is the probability that the closest integer to $x/y$ is even? Express the answer in the form $r+s\pi$, where $r$ and $s$ are rational numbers.
-/
theorem putnam_1993_b3 :
  let (r, s) := putnam_1993_b3_solution;
  (MeasureTheory.volume
    {p : Fin 2 → ℝ | 0 < p ∧ p < 1 ∧ Even (round (p 0 / p 1))}
  ).toReal
  = r + s * Real.pi :=
by
  change ((volume : Measure (Fin 2 → ℝ)) putnam_1993_b3_eventFin).toReal =
    (5 / 4 : ℚ) + (-1 / 4 : ℚ) * Real.pi
  rw [putnam_1993_b3_volume_fin_event]
  norm_num
  ring

end
