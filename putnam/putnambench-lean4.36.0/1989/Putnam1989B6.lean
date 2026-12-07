import Mathlib
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Nat Filter Topology Set ProbabilityTheory MeasureTheory
open scoped Pointwise

private lemma putnam_1989_b6_linear_degree :
    ((1 : Polynomial ℝ) - Polynomial.X).degree = (1 : WithBot ℕ) := by
  rw [show (1 : Polynomial ℝ) - Polynomial.X =
      - (Polynomial.X - Polynomial.C (1 : ℝ)) by
    simp [sub_eq_add_neg, add_comm]]
  rw [Polynomial.degree_neg, Polynomial.degree_X_sub_C]

private lemma putnam_1989_b6_pow_degree (n : ℕ) :
    (((1 : Polynomial ℝ) - Polynomial.X) ^ n).degree = (n : WithBot ℕ) := by
  rw [Polynomial.degree_pow, putnam_1989_b6_linear_degree]
  simp

private lemma putnam_1989_b6_binomial_density (n : ℕ) (t : ℝ) :
    (∑ k ∈ Finset.range n,
        (Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) =
      1 - (1 - t) ^ n := by
  have hpow := add_pow t (1 - t) n
  have hsum :
      (∑ m ∈ Finset.range (n + 1),
          (Nat.choose n m : ℝ) * t ^ m * (1 - t) ^ (n - m)) = 1 := by
    calc
      (∑ m ∈ Finset.range (n + 1),
          (Nat.choose n m : ℝ) * t ^ m * (1 - t) ^ (n - m))
          = (t + (1 - t)) ^ n := by
            rw [hpow]
            refine Finset.sum_congr rfl ?_
            intro m hm
            ring
      _ = 1 := by ring
  rw [Finset.sum_range_succ'] at hsum
  have hsum' :
      (∑ k ∈ Finset.range n,
        (Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - (k + 1))) +
          (1 - t) ^ n = 1 := by
    simpa [Nat.choose_zero_right] using hsum
  linarith

private lemma putnam_1989_b6_rhs_binomial_sum
    (n : ℕ) (f : ℝ → ℝ) (hfcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∫ t in (0)..1, f t * (1 - (1 - t) ^ n) =
      ∑ k ∈ Finset.range n,
        ∫ t in (0)..1,
          f t * ((Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) *
            (1 - t) ^ (n - (k + 1))) := by
  have hterm_int :
      ∀ k ∈ Finset.range n,
        IntervalIntegrable
          (fun t : ℝ =>
            f t * ((Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) *
              (1 - t) ^ (n - (k + 1)))) volume 0 1 := by
    intro k _hk
    refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one ?_
    exact hfcont.mul (by fun_prop)
  rw [← intervalIntegral.integral_finsetSum hterm_int]
  apply intervalIntegral.integral_congr
  intro t _ht
  dsimp
  rw [← putnam_1989_b6_binomial_density n t]
  rw [Finset.mul_sum]

private lemma putnam_1989_b6_poly_degree (n : ℕ) [NeZero n] :
    ((1 : Polynomial ℝ) - ((1 : Polynomial ℝ) - Polynomial.X) ^ n).degree =
      (n : WithBot ℕ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Polynomial.degree_sub_eq_right_of_degree_lt]
  · exact putnam_1989_b6_pow_degree n
  · rw [putnam_1989_b6_pow_degree n]
    exact lt_of_le_of_lt Polynomial.degree_one_le (WithBot.coe_lt_coe.mpr hn)

private lemma putnam_1989_b6_poly_eval (n : ℕ) (t : ℝ) :
    Polynomial.eval t ((1 : Polynomial ℝ) - ((1 : Polynomial ℝ) - Polynomial.X) ^ n) =
      1 - (1 - t) ^ n := by
  simp

private lemma putnam_1989_b6_poly_mem_Icc (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Polynomial.eval t ((1 : Polynomial ℝ) - ((1 : Polynomial ℝ) - Polynomial.X) ^ n) ∈
      Icc (0 : ℝ) 1 := by
  rw [putnam_1989_b6_poly_eval]
  rcases ht with ⟨ht0, ht1⟩
  have hbase0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hbase1 : 1 - t ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - t) ^ n := pow_nonneg hbase0 n
  have hpow1 : (1 - t) ^ n ≤ 1 := pow_le_one₀ hbase0 hbase1
  constructor <;> linarith

private lemma putnam_1989_b6_strictMono_measurableSet (n : ℕ) :
    MeasurableSet {x : Fin n → ℝ | StrictMono x} := by
  rw [show {x : Fin n → ℝ | StrictMono x} =
      {x : Fin n → ℝ | ∀ a b : Fin n, a < b → x a < x b} by
    ext x
    rfl]
  rw [setOf_forall]
  refine MeasurableSet.iInter (fun a : Fin n => ?_)
  rw [setOf_forall]
  refine MeasurableSet.iInter (fun b : Fin n => ?_)
  by_cases hab : a < b
  · simpa [hab] using measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  · simp [hab]

private lemma putnam_1989_b6_X_measurableSet
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    MeasurableSet X := by
  have hstrict : MeasurableSet {x : Fin n → ℝ | StrictMono x} :=
    putnam_1989_b6_strictMono_measurableSet n
  have hX : X = {x : Fin n → ℝ | 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x} := by
    ext x
    exact X_def x
  rw [hX]
  have h0 : MeasurableSet {x : Fin n → ℝ | (0 : ℝ) < x 0} := by
    simpa using measurableSet_lt measurable_const (measurable_pi_apply (0 : Fin n))
  have h1 : MeasurableSet {x : Fin n → ℝ | x (-1) < (1 : ℝ)} := by
    simpa using measurableSet_lt (measurable_pi_apply ((-1 : Fin n))) measurable_const
  rw [show {x : Fin n → ℝ | 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x} =
      {x : Fin n → ℝ | 0 < x 0} ∩
        {x : Fin n → ℝ | x (-1) < 1} ∩
          {x : Fin n → ℝ | StrictMono x} by
    ext x
    simp [and_assoc]]
  exact (h0.inter h1).inter hstrict

private lemma putnam_1989_b6_strictMono_isOpen (n : ℕ) :
    IsOpen {x : Fin n → ℝ | StrictMono x} := by
  rw [show {x : Fin n → ℝ | StrictMono x} =
      {x : Fin n → ℝ | ∀ a b : Fin n, a < b → x a < x b} by
    ext x
    rfl]
  rw [setOf_forall]
  refine isOpen_iInter_of_finite (fun a : Fin n => ?_)
  rw [setOf_forall]
  refine isOpen_iInter_of_finite (fun b : Fin n => ?_)
  by_cases hab : a < b
  · simpa [hab] using isOpen_lt (continuous_apply a) (continuous_apply b)
  · simp [hab]

private lemma putnam_1989_b6_X_isOpen
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    IsOpen X := by
  have hX : X = {x : Fin n → ℝ | 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x} := by
    ext x
    exact X_def x
  rw [hX]
  have h0 : IsOpen {x : Fin n → ℝ | (0 : ℝ) < x 0} := by
    simpa using isOpen_lt continuous_const (continuous_apply (0 : Fin n))
  have h1 : IsOpen {x : Fin n → ℝ | x (-1) < (1 : ℝ)} := by
    simpa using isOpen_lt (continuous_apply ((-1 : Fin n))) continuous_const
  rw [show {x : Fin n → ℝ | 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x} =
      {x : Fin n → ℝ | 0 < x 0} ∩
        {x : Fin n → ℝ | x (-1) < 1} ∩
          {x : Fin n → ℝ | StrictMono x} by
    ext x
    simp [and_assoc]]
  exact (h0.inter h1).inter (putnam_1989_b6_strictMono_isOpen n)

private lemma putnam_1989_b6_X_nonempty
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    X.Nonempty := by
  let x : Fin n → ℝ := fun i => ((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)
  refine ⟨x, (X_def x).2 ?_⟩
  have hdenpos : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · dsimp [x]
    positivity
  · dsimp [x]
    have hlast : ((-1 : Fin n) : ℕ) < n := (-1 : Fin n).isLt
    have hle : (((-1 : Fin n) : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hlast
    rw [div_lt_one hdenpos]
    linarith
  · intro a b hab
    dsimp [x]
    rw [div_lt_div_iff_of_pos_right hdenpos]
    exact_mod_cast Nat.succ_lt_succ (show (a : ℕ) < (b : ℕ) from hab)

private lemma putnam_1989_b6_X_volume_pos
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    0 < volume X := by
  have hopen : IsOpen X := putnam_1989_b6_X_isOpen n X X_def
  have hne : X.Nonempty := putnam_1989_b6_X_nonempty n X X_def
  have hnot_empty : X ≠ ∅ := hne.ne_empty
  exact lt_of_le_of_ne (zero_le (a := volume X))
    (fun hzero => hnot_empty ((hopen.measure_eq_zero_iff volume).mp hzero.symm))

private lemma putnam_1989_b6_X_coord_mem_Ioo
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x)
    {x : Fin n → ℝ} (hx : x ∈ X) (i : Fin n) :
    x i ∈ Ioo (0 : ℝ) 1 := by
  rcases (X_def x).mp hx with ⟨h0, hlast, hmono⟩
  constructor
  · by_cases hi : i = 0
    · simpa [hi] using h0
    · exact lt_trans h0 (hmono ((Fin.pos_iff_ne_zero).2 hi))
  · cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
        by_cases hi : i = (-1 : Fin (m + 1))
        · simpa [hi] using hlast
        · have hle : i ≤ (-1 : Fin (m + 1)) := by
            rw [show (-1 : Fin (m + 1)) = Fin.last m by ext; simp]
            exact Fin.le_last i
          exact lt_trans (hmono (lt_of_le_of_ne hle hi)) hlast

private lemma putnam_1989_b6_X_subset_unitCube
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    X ⊆ Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (1 : ℝ)) := by
  intro x hx
  constructor <;> intro i
  · exact (putnam_1989_b6_X_coord_mem_Ioo n X X_def hx i).1.le
  · exact (putnam_1989_b6_X_coord_mem_Ioo n X X_def hx i).2.le

private lemma putnam_1989_b6_X_eq_ordered_unit_chamber
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    X = {x : Fin n → ℝ | (∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono x} := by
  ext x
  constructor
  · intro hx
    exact ⟨fun i => putnam_1989_b6_X_coord_mem_Ioo n X X_def hx i, ((X_def x).mp hx).2.2⟩
  · rintro ⟨hcoords, hmono⟩
    exact (X_def x).2 ⟨(hcoords 0).1, (hcoords (-1)).2, hmono⟩

private lemma putnam_1989_b6_unitCube_volume_lt_top (n : ℕ) :
    volume (Icc (fun _ : Fin n => (0 : ℝ)) (fun _ : Fin n => (1 : ℝ))) < ⊤ := by
  rw [Real.volume_Icc_pi]
  simp

private lemma putnam_1989_b6_X_volume_lt_top
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    volume X < ⊤ :=
  lt_of_le_of_lt (measure_mono (putnam_1989_b6_X_subset_unitCube n X X_def))
    (putnam_1989_b6_unitCube_volume_lt_top n)

private lemma putnam_1989_b6_X_volume_toReal_pos
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    0 < (volume X).toReal := by
  exact ENNReal.toReal_pos
    (putnam_1989_b6_X_volume_pos n X X_def).ne'
    (putnam_1989_b6_X_volume_lt_top n X X_def).ne

private lemma putnam_1989_b6_collision_volume_zero
    (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : ((Fin n → ℝ) →ₗ[ℝ] ℝ)) -
      (LinearMap.proj j : ((Fin n → ℝ) →ₗ[ℝ] ℝ))
  have hset : {x : Fin n → ℝ | x i = x j} = (L.ker : Set (Fin n → ℝ)) := by
    ext x
    simp [L, sub_eq_zero]
  rw [hset]
  apply MeasureTheory.Measure.addHaar_submodule
  intro hker
  rw [LinearMap.ker_eq_top] at hker
  have hji : j ≠ i := hij.symm
  have happ := LinearMap.congr_fun hker (fun k : Fin n => if k = i then (1 : ℝ) else 0)
  simp [L, hji] at happ

private lemma putnam_1989_b6_all_collisions_volume_zero (n : ℕ) :
    volume {x : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ x i = x j} = 0 := by
  let collisions : Set (Fin n → ℝ) :=
    ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {x : Fin n → ℝ | x p.1.1 = x p.1.2}
  have hcollisions : volume collisions = 0 := by
    apply measure_iUnion_null
    intro p
    exact putnam_1989_b6_collision_volume_zero n p.2
  refine measure_mono_null ?_ hcollisions
  intro x hx
  rcases hx with ⟨i, j, hij, hEq⟩
  exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, hEq⟩

private def putnam_1989_b6_chamber (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono (x ∘ σ)}

private def putnam_1989_b6_ordered_chamber_between (n : ℕ) (a b : ℝ) :
    Set (Fin n → ℝ) :=
  {x | (∀ i : Fin n, x i ∈ Ioo a b) ∧ StrictMono x}

private lemma putnam_1989_b6_tail_ordered_iff (m : ℕ) (x : Fin (m + 1) → ℝ) :
    ((0 < x 0 ∧ x 0 < 1) ∧
      (∀ i : Fin m, x 0 < Fin.tail x i ∧ Fin.tail x i < 1) ∧
      StrictMono (Fin.tail x)) ↔
    ((∀ i : Fin (m + 1), 0 < x i ∧ x i < 1) ∧ StrictMono x) := by
  constructor
  · rintro ⟨h0, htail, hmono_tail⟩
    constructor
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact h0
      · intro j
        have hj := htail j
        constructor
        · exact lt_trans h0.1 hj.1
        · simpa [Fin.tail] using hj.2
    · intro i j hij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
        · exact (lt_irrefl (0 : Fin (m + 1)) hij).elim
        · simpa [Fin.tail] using (htail b).1
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
        · exact (not_lt_of_ge (Fin.zero_le a.succ) hij).elim
        · have hab : a < b := by
            exact_mod_cast Nat.succ_lt_succ_iff.mp
              (show a.val + 1 < b.val + 1 from hij)
          simpa [Fin.tail] using hmono_tail hab
  · rintro ⟨hcoords, hmono⟩
    refine ⟨hcoords 0, ?_, ?_⟩
    · intro i
      exact ⟨by simpa [Fin.tail] using hmono (Fin.succ_pos i),
        by simpa [Fin.tail] using (hcoords i.succ).2⟩
    · intro i j hij
      have hsij : i.succ < j.succ := by
        exact_mod_cast Nat.succ_lt_succ (show i.val < j.val from hij)
      simpa [Fin.tail] using hmono hsij

private lemma putnam_1989_b6_init_ordered_between_iff
    (m : ℕ) (a b : ℝ) (x : Fin (m + 1) → ℝ) :
    ((a < x (Fin.last m) ∧ x (Fin.last m) < b) ∧
      (∀ i : Fin m, a < Fin.init x i ∧ Fin.init x i < x (Fin.last m)) ∧
      StrictMono (Fin.init x)) ↔
    ((∀ i : Fin (m + 1), a < x i ∧ x i < b) ∧ StrictMono x) := by
  constructor
  · rintro ⟨hlast, hinit, hmono_init⟩
    constructor
    · intro i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · have hj := hinit j
        constructor
        · simpa [Fin.init] using hj.1
        · exact lt_trans (by simpa [Fin.init] using hj.2) hlast.2
      · exact hlast
    · intro i j hij
      rcases Fin.eq_castSucc_or_eq_last i with ⟨ii, rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last j with ⟨jj, rfl⟩ | rfl
        · have hij' : ii < jj := by
            simpa using (Fin.castSucc_lt_castSucc_iff.mp hij)
          simpa [Fin.init] using hmono_init hij'
        · simpa [Fin.init] using (hinit ii).2
      · exact (not_lt_of_ge (Fin.le_last j) hij).elim
  · rintro ⟨hcoords, hmono⟩
    refine ⟨hcoords (Fin.last m), ?_, ?_⟩
    · intro i
      constructor
      · simpa [Fin.init] using (hcoords i.castSucc).1
      · simpa [Fin.init] using hmono (Fin.castSucc_lt_last i)
    · intro i j hij
      have hij' : i.castSucc < j.castSucc := by
        simpa using hij
      simpa [Fin.init] using hmono hij'

private lemma putnam_1989_b6_ordered_chamber_succ_zero_split (m : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0) ⁻¹'
      {z : ℝ × (Fin m → ℝ) |
        z.1 ∈ Ioo (0 : ℝ) 1 ∧
          z.2 ∈ putnam_1989_b6_ordered_chamber_between m z.1 1} =
      putnam_1989_b6_ordered_chamber_between (m + 1) 0 1 := by
  ext x
  simp [putnam_1989_b6_ordered_chamber_between,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
    putnam_1989_b6_tail_ordered_iff]

private lemma putnam_1989_b6_ordered_chamber_succ_last_split
    (m : ℕ) (a b : ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)) ⁻¹'
      {z : ℝ × (Fin m → ℝ) |
        z.1 ∈ Ioo a b ∧ z.2 ∈ putnam_1989_b6_ordered_chamber_between m a z.1} =
      putnam_1989_b6_ordered_chamber_between (m + 1) a b := by
  ext x
  simp [putnam_1989_b6_ordered_chamber_between,
    MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
    putnam_1989_b6_init_ordered_between_iff]

private def putnam_1989_b6_lower_prev : (j : ℕ) → (Fin j → ℝ) → ℝ
  | 0, _ => 0
  | j + 1, y => y (Fin.last j)

private lemma putnam_1989_b6_lower_prev_measurable (j : ℕ) :
    Measurable (putnam_1989_b6_lower_prev j) := by
  cases j with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply (Fin.last k)

private lemma putnam_1989_b6_lower_prev_continuous (j : ℕ) :
    Continuous (putnam_1989_b6_lower_prev j) := by
  cases j with
  | zero => exact continuous_const
  | succ k => exact continuous_apply (Fin.last k)

private lemma putnam_1989_b6_lower_prev_eq_cons
    (j : ℕ) (y : Fin j → ℝ) :
    putnam_1989_b6_lower_prev j y =
      (Fin.cons (α := fun _ : Fin (j + 1) => ℝ) 0 y) (-1 : Fin (j + 1)) := by
  cases j with
  | zero => rfl
  | succ k =>
      change y (Fin.last k) =
        (Fin.cons (α := fun _ : Fin (k + 2) => ℝ) 0 y) (-1 : Fin (k + 2))
      rw [show (-1 : Fin (k + 2)) = (Fin.last k).succ by
        ext
        simp [Fin.last]]
      rw [Fin.cons_succ]

private lemma putnam_1989_b6_lower_prev_le_of_mem
    (j : ℕ) {t : ℝ} {y : Fin j → ℝ}
    (ht : 0 ≤ t)
    (hy : y ∈ putnam_1989_b6_ordered_chamber_between j 0 t) :
    putnam_1989_b6_lower_prev j y ≤ t := by
  cases j with
  | zero =>
      simpa [putnam_1989_b6_lower_prev] using ht
  | succ k =>
      exact (hy.1 (Fin.last k)).2.le

private lemma putnam_1989_b6_lower_prev_lt_of_mem
    (j : ℕ) {t : ℝ} {y : Fin j → ℝ}
    (ht : 0 < t)
    (hy : y ∈ putnam_1989_b6_ordered_chamber_between j 0 t) :
    putnam_1989_b6_lower_prev j y < t := by
  cases j with
  | zero =>
      simpa [putnam_1989_b6_lower_prev] using ht
  | succ k =>
      exact (hy.1 (Fin.last k)).2

private lemma putnam_1989_b6_ordered_chamber_lower_iff
    (j : ℕ) {u t : ℝ} (h0u : 0 < u) (hut : u < t) (y : Fin j → ℝ) :
    y ∈ putnam_1989_b6_ordered_chamber_between j 0 u ↔
      y ∈ putnam_1989_b6_ordered_chamber_between j 0 t ∧
        putnam_1989_b6_lower_prev j y < u := by
  cases j with
  | zero =>
      simp [putnam_1989_b6_ordered_chamber_between,
        putnam_1989_b6_lower_prev, h0u]
  | succ k =>
      constructor
      · intro hy
        refine ⟨?_, ?_⟩
        · refine ⟨?_, hy.2⟩
          intro r
          exact ⟨(hy.1 r).1, lt_trans (hy.1 r).2 hut⟩
        · exact (hy.1 (Fin.last k)).2
      · rintro ⟨hy, hlast⟩
        refine ⟨?_, hy.2⟩
        intro r
        refine ⟨(hy.1 r).1, ?_⟩
        by_cases hr : r = Fin.last k
        · simpa [putnam_1989_b6_lower_prev, hr] using hlast
        · have hlt : r < Fin.last k := lt_of_le_of_ne (Fin.le_last r) hr
          exact lt_trans (hy.2 hlt) hlast

private lemma putnam_1989_b6_lower_prev_nonneg_of_mem
    (j : ℕ) {t : ℝ} {y : Fin j → ℝ}
    (hy : y ∈ putnam_1989_b6_ordered_chamber_between j 0 t) :
    0 ≤ putnam_1989_b6_lower_prev j y := by
  cases j with
  | zero =>
      simp [putnam_1989_b6_lower_prev]
  | succ k =>
      exact (hy.1 (Fin.last k)).1.le

private lemma putnam_1989_b6_ordered_chamber_between_measurableSet
    (n : ℕ) (a b : ℝ) :
    MeasurableSet (putnam_1989_b6_ordered_chamber_between n a b) := by
  have hcoords :
      MeasurableSet {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo a b} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i : Fin n =>
      measurableSet_Ioo.preimage (measurable_pi_apply i)
  have hstrict : MeasurableSet {x : Fin n → ℝ | StrictMono x} :=
    putnam_1989_b6_strictMono_measurableSet n
  rw [show putnam_1989_b6_ordered_chamber_between n a b =
      {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo a b} ∩
        {x : Fin n → ℝ | StrictMono x} by
    ext x
    simp [putnam_1989_b6_ordered_chamber_between]]
  exact hcoords.inter hstrict

private lemma putnam_1989_b6_lower_gap_volume_real
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y in putnam_1989_b6_ordered_chamber_between j 0 t,
        (t - putnam_1989_b6_lower_prev j y) =
      volume.real (putnam_1989_b6_ordered_chamber_between (j + 1) 0 t) := by
  let A : Set ((Fin j → ℝ) × ℝ) :=
    {p | p.1 ∈ putnam_1989_b6_ordered_chamber_between j 0 t ∧
      putnam_1989_b6_lower_prev j p.1 < p.2 ∧ p.2 < t}
  let B : Set (ℝ × (Fin j → ℝ)) :=
    {p | p.1 ∈ Ioo (0 : ℝ) t ∧
      p.2 ∈ putnam_1989_b6_ordered_chamber_between j 0 p.1}
  have hA_meas : MeasurableSet A := by
    dsimp [A]
    exact ((putnam_1989_b6_ordered_chamber_between_measurableSet j 0 t).preimage
      measurable_fst).inter
      ((measurableSet_lt
        ((putnam_1989_b6_lower_prev_measurable j).comp measurable_fst)
        measurable_snd).inter (measurableSet_lt measurable_snd measurable_const))
  have hB_meas : MeasurableSet B := by
    dsimp [B, putnam_1989_b6_ordered_chamber_between]
    have hfirst : MeasurableSet {p : ℝ × (Fin j → ℝ) | p.1 ∈ Ioo (0 : ℝ) t} :=
      measurableSet_Ioo.preimage measurable_fst
    have hcoords0 : MeasurableSet {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j, 0 < p.2 i} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i : Fin j =>
        measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_snd)
    have hcoords1 : MeasurableSet {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j, p.2 i < p.1} := by
      rw [setOf_forall]
      exact MeasurableSet.iInter fun i : Fin j =>
        measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have hstrict : MeasurableSet {p : ℝ × (Fin j → ℝ) | StrictMono p.2} :=
      (putnam_1989_b6_strictMono_measurableSet j).preimage measurable_snd
    rw [show {p : ℝ × (Fin j → ℝ) |
          p.1 ∈ Ioo (0 : ℝ) t ∧
            (∀ i : Fin j, p.2 i ∈ Ioo 0 p.1) ∧ StrictMono p.2} =
        {p : ℝ × (Fin j → ℝ) | p.1 ∈ Ioo (0 : ℝ) t} ∩
          {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j, 0 < p.2 i} ∩
          {p : ℝ × (Fin j → ℝ) | ∀ i : Fin j, p.2 i < p.1} ∩
          {p : ℝ × (Fin j → ℝ) | StrictMono p.2} by
      ext p
      constructor
      · rintro ⟨hp, hcoords, hmono⟩
        exact ⟨⟨⟨hp, fun i => (hcoords i).1⟩, fun i => (hcoords i).2⟩, hmono⟩
      · rintro ⟨⟨⟨hp, h0⟩, h1⟩, hmono⟩
        exact ⟨hp, fun i => ⟨h0 i, h1 i⟩, hmono⟩]
    exact ((hfirst.inter hcoords0).inter hcoords1).inter hstrict
  have hA_swap : A = Prod.swap ⁻¹' B := by
    ext p
    constructor
    · rintro ⟨hy, hprev, hut⟩
      have h0u : 0 < p.2 :=
        lt_of_le_of_lt (putnam_1989_b6_lower_prev_nonneg_of_mem j hy) hprev
      exact ⟨⟨h0u, hut⟩,
        (putnam_1989_b6_ordered_chamber_lower_iff j h0u hut p.1).2 ⟨hy, hprev⟩⟩
    · rintro ⟨⟨h0u, hut⟩, hyu⟩
      rcases (putnam_1989_b6_ordered_chamber_lower_iff j h0u hut p.1).1 hyu with
        ⟨hyt, hprev⟩
      exact ⟨hyt, hprev, hut⟩
  have hbox_finite : (volume.prod volume)
      ((pi univ (fun _ : Fin j => Ioo (0 : ℝ) t)) ×ˢ Ioo (0 : ℝ) t) < ⊤ := by
    rw [Measure.prod_prod]
    apply ENNReal.mul_lt_top
    · rw [Real.volume_pi_Ioo]
      simp
    · rw [Real.volume_Ioo]
      simp
  have hA_subset : A ⊆
      (pi univ (fun _ : Fin j => Ioo (0 : ℝ) t)) ×ˢ Ioo (0 : ℝ) t := by
    intro p hp
    rcases hp with ⟨hy, hprev, hut⟩
    have h0u : 0 < p.2 :=
      lt_of_le_of_lt (putnam_1989_b6_lower_prev_nonneg_of_mem j hy) hprev
    exact ⟨by intro i _; exact hy.1 i, ⟨h0u, hut⟩⟩
  have hA_finite : (volume.prod volume) A ≠ ⊤ := by
    exact (lt_of_le_of_lt (measure_mono hA_subset) hbox_finite).ne
  have hfiber (y : Fin j → ℝ) :
      (volume (Prod.mk y ⁻¹' A)).toReal =
        (putnam_1989_b6_ordered_chamber_between j 0 t).indicator
          (fun y => t - putnam_1989_b6_lower_prev j y) y := by
    by_cases hy : y ∈ putnam_1989_b6_ordered_chamber_between j 0 t
    · have hprev_le : putnam_1989_b6_lower_prev j y ≤ t :=
        putnam_1989_b6_lower_prev_le_of_mem j ht hy
      have hset : Prod.mk y ⁻¹' A = Ioo (putnam_1989_b6_lower_prev j y) t := by
        ext u
        simp [A, hy]
      rw [hset]
      rw [← measureReal_def, Real.volume_real_Ioo_of_le hprev_le]
      simp [Set.indicator_of_mem hy]
    · have hset : Prod.mk y ⁻¹' A = ∅ := by
        ext u
        simp [A, hy]
      rw [hset]
      simp [Set.indicator_of_notMem hy]
  have hA_prod_eq_B : (volume.prod volume) A = (volume.prod volume) B := by
    rw [hA_swap]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure (Fin j → ℝ)))
      (ν := (volume : Measure ℝ))).measure_preimage hB_meas.nullMeasurableSet
  have hB_prod_eq_chamber :
      (volume.prod volume) B =
        volume (putnam_1989_b6_ordered_chamber_between (j + 1) 0 t) := by
    rw [← Measure.volume_eq_prod ℝ (Fin j → ℝ)]
    symm
    calc
      volume (putnam_1989_b6_ordered_chamber_between (j + 1) 0 t) =
          volume ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (j + 1) => ℝ) (Fin.last j)) ⁻¹' B) := by
            rw [putnam_1989_b6_ordered_chamber_succ_last_split j 0 t]
      _ = volume B :=
          (volume_preserving_piFinSuccAbove
            (fun _ : Fin (j + 1) => ℝ) (Fin.last j)).measure_preimage
            hB_meas.nullMeasurableSet
  calc
    ∫ y in putnam_1989_b6_ordered_chamber_between j 0 t,
        (t - putnam_1989_b6_lower_prev j y)
        = ∫ y, (volume (Prod.mk y ⁻¹' A)).toReal := by
          rw [← integral_indicator
            (putnam_1989_b6_ordered_chamber_between_measurableSet j 0 t)]
          apply integral_congr_ae
          filter_upwards with y
          exact (hfiber y).symm
    _ = ((volume.prod volume) A).toReal := by
          rw [integral_toReal (measurable_measure_prodMk_left hA_meas).aemeasurable
            (Measure.ae_measure_lt_top hA_meas hA_finite)]
          rw [Measure.prod_apply hA_meas]
    _ = volume.real (putnam_1989_b6_ordered_chamber_between (j + 1) 0 t) := by
          rw [hA_prod_eq_B, hB_prod_eq_chamber, measureReal_def]

private def putnam_1989_b6_restIndexEquiv {m : ℕ} (i : Fin (m + 1)) :
    Fin i.val ⊕ Fin (m - i.val) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)))

private def putnam_1989_b6_restSplitEquiv {m : ℕ} (i : Fin (m + 1)) :
    (Fin m → ℝ) ≃ᵐ (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ) :=
  ((MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ)
    (putnam_1989_b6_restIndexEquiv i)).symm).trans
    (MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin i.val ⊕ Fin (m - i.val) => ℝ))

private lemma putnam_1989_b6_restSplit_measurePreserving
    {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (putnam_1989_b6_restSplitEquiv i) volume volume := by
  unfold putnam_1989_b6_restSplitEquiv
  exact (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin i.val ⊕ Fin (m - i.val) => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ)
      (putnam_1989_b6_restIndexEquiv i)).symm _)

private def putnam_1989_b6_endpointSplitEquiv {m : ℕ} (i : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) ≃ᵐ
      ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (putnam_1989_b6_restSplitEquiv i))

private lemma putnam_1989_b6_endpointSplit_measurePreserving
    {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (putnam_1989_b6_endpointSplitEquiv i) volume volume := by
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  let e₂ := MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (putnam_1989_b6_restSplitEquiv i)
  have h₂ : MeasurePreserving e₂ volume volume := by
    dsimp [e₂]
    rw [Measure.volume_eq_prod ℝ (Fin m → ℝ),
      Measure.volume_eq_prod ℝ ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ))]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      (putnam_1989_b6_restSplit_measurePreserving i)
  have h₁ : MeasurePreserving e₁ volume volume := by
    dsimp [e₁]
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
  unfold putnam_1989_b6_endpointSplitEquiv
  rw [MeasurableEquiv.coe_trans]
  exact h₂.comp h₁

private lemma putnam_1989_b6_restIndexEquiv_inl_val
    {m : ℕ} (i : Fin (m + 1)) (a : Fin i.val) :
    ((putnam_1989_b6_restIndexEquiv i (Sum.inl a)).val) = a.val := by
  simp [putnam_1989_b6_restIndexEquiv]

private lemma putnam_1989_b6_restIndexEquiv_inr_val
    {m : ℕ} (i : Fin (m + 1)) (b : Fin (m - i.val)) :
    ((putnam_1989_b6_restIndexEquiv i (Sum.inr b)).val) = i.val + b.val := by
  simp [putnam_1989_b6_restIndexEquiv]

private lemma putnam_1989_b6_endpointSplit_lower_index_val
    {m : ℕ} (i : Fin (m + 1)) (a : Fin i.val) :
    ((i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl a))).val) = a.val := by
  have hval :
      ((putnam_1989_b6_restIndexEquiv i (Sum.inl a)).val) = a.val :=
    putnam_1989_b6_restIndexEquiv_inl_val i a
  have hle : (putnam_1989_b6_restIndexEquiv i (Sum.inl a)).succ ≤ i := by
    rw [Fin.le_iff_val_le_val]
    simp [hval]
  rw [Fin.succAbove_of_succ_le i (putnam_1989_b6_restIndexEquiv i (Sum.inl a)) hle]
  simp [hval]

private lemma putnam_1989_b6_endpointSplit_upper_index_val
    {m : ℕ} (i : Fin (m + 1)) (b : Fin (m - i.val)) :
    ((i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr b))).val) =
      i.val + 1 + b.val := by
  have hval :
      ((putnam_1989_b6_restIndexEquiv i (Sum.inr b)).val) = i.val + b.val :=
    putnam_1989_b6_restIndexEquiv_inr_val i b
  have hle : i ≤ (putnam_1989_b6_restIndexEquiv i (Sum.inr b)).castSucc := by
    rw [Fin.le_iff_val_le_val]
    simp [hval]
  rw [Fin.succAbove_of_le_castSucc i (putnam_1989_b6_restIndexEquiv i (Sum.inr b)) hle]
  simp [hval, Nat.add_assoc]
  omega

private lemma putnam_1989_b6_endpointSplit_fst
    {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    (putnam_1989_b6_endpointSplitEquiv i x).1 = x i := rfl

private lemma putnam_1989_b6_endpointSplit_lower_apply
    {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) (a : Fin i.val) :
    (putnam_1989_b6_endpointSplitEquiv i x).2.1 a =
      x (i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl a))) := rfl

private lemma putnam_1989_b6_endpointSplit_upper_apply
    {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) (b : Fin (m - i.val)) :
    (putnam_1989_b6_endpointSplitEquiv i x).2.2 b =
      x (i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr b))) := rfl

private lemma putnam_1989_b6_endpointSplit_lower_index_lt
    {m : ℕ} (i : Fin (m + 1)) (a : Fin i.val) :
    i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl a)) < i := by
  rw [Fin.lt_def]
  rw [putnam_1989_b6_endpointSplit_lower_index_val]
  exact a.isLt

private lemma putnam_1989_b6_endpointSplit_upper_index_lt
    {m : ℕ} (i : Fin (m + 1)) (b : Fin (m - i.val)) :
    i < i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr b)) := by
  rw [Fin.lt_def]
  rw [putnam_1989_b6_endpointSplit_upper_index_val]
  omega

private lemma putnam_1989_b6_endpointSplit_lower_index_mono
    {m : ℕ} (i : Fin (m + 1)) {a b : Fin i.val} (hab : a < b) :
    i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl a)) <
      i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl b)) := by
  rw [Fin.lt_def]
  rw [putnam_1989_b6_endpointSplit_lower_index_val,
    putnam_1989_b6_endpointSplit_lower_index_val]
  exact_mod_cast hab

private lemma putnam_1989_b6_endpointSplit_upper_index_mono
    {m : ℕ} (i : Fin (m + 1)) {a b : Fin (m - i.val)} (hab : a < b) :
    i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr a)) <
      i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr b)) := by
  rw [Fin.lt_def]
  rw [putnam_1989_b6_endpointSplit_upper_index_val,
    putnam_1989_b6_endpointSplit_upper_index_val]
  exact Nat.add_lt_add_left (show a.val < b.val from hab) (i.val + 1)

private lemma putnam_1989_b6_endpointSplit_gap
    {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    x i - (Fin.cons (α := fun _ : Fin (m + 2) => ℝ) 0 x) i.castSucc =
      (putnam_1989_b6_endpointSplitEquiv i x).1 -
        putnam_1989_b6_lower_prev i.val
          (putnam_1989_b6_endpointSplitEquiv i x).2.1 := by
  rw [putnam_1989_b6_endpointSplit_fst]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · simp [putnam_1989_b6_lower_prev, Fin.cons]
  · cases j with
    | mk k hk =>
        change x ⟨k + 1, Nat.succ_lt_succ hk⟩ -
            (Fin.cons (α := fun _ : Fin (m + 2) => ℝ) 0 x)
              (Fin.castSucc ⟨k + 1, Nat.succ_lt_succ hk⟩) =
          x ⟨k + 1, Nat.succ_lt_succ hk⟩ -
            putnam_1989_b6_lower_prev (k + 1)
              (putnam_1989_b6_endpointSplitEquiv ⟨k + 1, Nat.succ_lt_succ hk⟩ x).2.1
        congr 1
        rw [putnam_1989_b6_lower_prev_eq_cons]
        rw [show (-1 : Fin (k + 2)) = (Fin.last k).succ by
          ext
          simp [Fin.last]]
        rw [Fin.cons_succ]
        rw [putnam_1989_b6_endpointSplit_lower_apply]
        apply congrArg x
        ext
        rw [putnam_1989_b6_endpointSplit_lower_index_val]
        simp [Fin.last]

private def putnam_1989_b6_endpointSplitRegion
    {m : ℕ} (i : Fin (m + 1)) :
    Set (ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ))) :=
  {z |
    z.1 ∈ Ioo (0 : ℝ) 1 ∧
      z.2.1 ∈ putnam_1989_b6_ordered_chamber_between i.val 0 z.1 ∧
      z.2.2 ∈ putnam_1989_b6_ordered_chamber_between (m - i.val) z.1 1}

private lemma putnam_1989_b6_endpointSplit_preimage_chamber
    {m : ℕ} (i : Fin (m + 1)) :
    (putnam_1989_b6_endpointSplitEquiv i) ⁻¹'
      putnam_1989_b6_endpointSplitRegion i =
      putnam_1989_b6_ordered_chamber_between (m + 1) 0 1 := by
  ext x
  constructor
  · intro hx
    change (putnam_1989_b6_endpointSplitEquiv i x).1 ∈ Ioo (0 : ℝ) 1 ∧
        (putnam_1989_b6_endpointSplitEquiv i x).2.1 ∈
          putnam_1989_b6_ordered_chamber_between i.val 0
            (putnam_1989_b6_endpointSplitEquiv i x).1 ∧
        (putnam_1989_b6_endpointSplitEquiv i x).2.2 ∈
          putnam_1989_b6_ordered_chamber_between (m - i.val)
            (putnam_1989_b6_endpointSplitEquiv i x).1 1 at hx
    rcases hx with ⟨ht, hlower, hupper⟩
    have ht' : x i ∈ Ioo (0 : ℝ) 1 := by
      simpa [putnam_1989_b6_endpointSplit_fst] using ht
    refine ⟨?_, ?_⟩
    · intro k
      by_cases hklt : k.val < i.val
      · let a : Fin i.val := ⟨k.val, hklt⟩
        have hidx :
            i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl a)) = k := by
          ext
          rw [putnam_1989_b6_endpointSplit_lower_index_val]
        have ha := hlower.1 a
        rw [putnam_1989_b6_endpointSplit_lower_apply,
          putnam_1989_b6_endpointSplit_fst] at ha
        simpa [← hidx] using ⟨ha.1, lt_trans ha.2 ht'.2⟩
      · by_cases hki : k = i
        · simpa [hki] using ht'
        · have hik : i.val < k.val := by
            have hle : i.val ≤ k.val := Nat.le_of_not_gt hklt
            have hne : i.val ≠ k.val := by
              intro hval
              exact hki (Fin.ext hval.symm)
            exact Nat.lt_of_le_of_ne hle hne
          let b : Fin (m - i.val) := ⟨k.val - (i.val + 1), by
            have hk : k.val < m + 1 := k.isLt
            omega⟩
          have hidx :
              i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr b)) = k := by
            ext
            rw [putnam_1989_b6_endpointSplit_upper_index_val]
            dsimp [b]
            omega
          have hb := hupper.1 b
          rw [putnam_1989_b6_endpointSplit_upper_apply,
            putnam_1989_b6_endpointSplit_fst] at hb
          simpa [← hidx] using ⟨lt_trans ht'.1 hb.1, hb.2⟩
    · intro a b hab
      by_cases hb_le_i : b.val ≤ i.val
      · have ha_lt_i : a.val < i.val := lt_of_lt_of_le (show a.val < b.val from hab) hb_le_i
        let aa : Fin i.val := ⟨a.val, ha_lt_i⟩
        have haidx :
            i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl aa)) = a := by
          ext
          rw [putnam_1989_b6_endpointSplit_lower_index_val]
        by_cases hbi : b = i
        · have haa := hlower.1 aa
          rw [putnam_1989_b6_endpointSplit_lower_apply,
            putnam_1989_b6_endpointSplit_fst] at haa
          simpa [haidx, hbi] using haa.2
        · have hb_lt_i : b.val < i.val := by
            exact Nat.lt_of_le_of_ne hb_le_i (by
              intro hval
              exact hbi (Fin.ext hval))
          let bb : Fin i.val := ⟨b.val, hb_lt_i⟩
          have hbidx :
              i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl bb)) = b := by
            ext
            rw [putnam_1989_b6_endpointSplit_lower_index_val]
          have haabb : aa < bb := by
            exact_mod_cast (show a.val < b.val from hab)
          have hlt := hlower.2 haabb
          rw [putnam_1989_b6_endpointSplit_lower_apply,
            putnam_1989_b6_endpointSplit_lower_apply] at hlt
          simpa [haidx, hbidx] using hlt
      · have hi_lt_b : i.val < b.val := Nat.lt_of_not_ge hb_le_i
        by_cases hi_le_a : i.val ≤ a.val
        · by_cases hai : a = i
          · let bb : Fin (m - i.val) := ⟨b.val - (i.val + 1), by
              have hb : b.val < m + 1 := b.isLt
              omega⟩
            have hbidx :
                i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr bb)) = b := by
              ext
              rw [putnam_1989_b6_endpointSplit_upper_index_val]
              dsimp [bb]
              omega
            have hbb := hupper.1 bb
            rw [putnam_1989_b6_endpointSplit_upper_apply,
              putnam_1989_b6_endpointSplit_fst] at hbb
            simpa [hai, hbidx] using hbb.1
          · have hi_lt_a : i.val < a.val := by
              exact Nat.lt_of_le_of_ne hi_le_a (by
                intro hval
                exact hai (Fin.ext hval.symm))
            let aa : Fin (m - i.val) := ⟨a.val - (i.val + 1), by
              have ha : a.val < m + 1 := a.isLt
              omega⟩
            let bb : Fin (m - i.val) := ⟨b.val - (i.val + 1), by
              have hb : b.val < m + 1 := b.isLt
              omega⟩
            have haidx :
                i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr aa)) = a := by
              ext
              rw [putnam_1989_b6_endpointSplit_upper_index_val]
              dsimp [aa]
              omega
            have hbidx :
                i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr bb)) = b := by
              ext
              rw [putnam_1989_b6_endpointSplit_upper_index_val]
              dsimp [bb]
              omega
            have haabb : aa < bb := by
              rw [Fin.lt_def]
              dsimp [aa, bb]
              omega
            have hlt := hupper.2 haabb
            rw [putnam_1989_b6_endpointSplit_upper_apply,
              putnam_1989_b6_endpointSplit_upper_apply] at hlt
            simpa [haidx, hbidx] using hlt
        · have ha_lt_i : a.val < i.val := Nat.lt_of_not_ge hi_le_a
          let aa : Fin i.val := ⟨a.val, ha_lt_i⟩
          let bb : Fin (m - i.val) := ⟨b.val - (i.val + 1), by
            have hb : b.val < m + 1 := b.isLt
            omega⟩
          have haidx :
              i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inl aa)) = a := by
            ext
            rw [putnam_1989_b6_endpointSplit_lower_index_val]
          have hbidx :
              i.succAbove (putnam_1989_b6_restIndexEquiv i (Sum.inr bb)) = b := by
            ext
            rw [putnam_1989_b6_endpointSplit_upper_index_val]
            dsimp [bb]
            omega
          have haa := hlower.1 aa
          have hbb := hupper.1 bb
          rw [putnam_1989_b6_endpointSplit_lower_apply,
            putnam_1989_b6_endpointSplit_fst] at haa
          rw [putnam_1989_b6_endpointSplit_upper_apply,
            putnam_1989_b6_endpointSplit_fst] at hbb
          exact lt_trans (by simpa [haidx] using haa.2) (by simpa [hbidx] using hbb.1)
  · rintro ⟨hcoords, hmono⟩
    change (putnam_1989_b6_endpointSplitEquiv i x).1 ∈ Ioo (0 : ℝ) 1 ∧
        (putnam_1989_b6_endpointSplitEquiv i x).2.1 ∈
          putnam_1989_b6_ordered_chamber_between i.val 0
            (putnam_1989_b6_endpointSplitEquiv i x).1 ∧
        (putnam_1989_b6_endpointSplitEquiv i x).2.2 ∈
          putnam_1989_b6_ordered_chamber_between (m - i.val)
            (putnam_1989_b6_endpointSplitEquiv i x).1 1
    refine ⟨by simpa [putnam_1989_b6_endpointSplit_fst] using hcoords i, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro a
        rw [putnam_1989_b6_endpointSplit_lower_apply,
          putnam_1989_b6_endpointSplit_fst]
        exact ⟨(hcoords _).1,
          hmono (putnam_1989_b6_endpointSplit_lower_index_lt i a)⟩
      · intro a b hab
        rw [putnam_1989_b6_endpointSplit_lower_apply,
          putnam_1989_b6_endpointSplit_lower_apply]
        exact hmono (putnam_1989_b6_endpointSplit_lower_index_mono i hab)
    · refine ⟨?_, ?_⟩
      · intro b
        rw [putnam_1989_b6_endpointSplit_upper_apply,
          putnam_1989_b6_endpointSplit_fst]
        exact ⟨hmono (putnam_1989_b6_endpointSplit_upper_index_lt i b),
          (hcoords _).2⟩
      · intro a b hab
        rw [putnam_1989_b6_endpointSplit_upper_apply,
          putnam_1989_b6_endpointSplit_upper_apply]
        exact hmono (putnam_1989_b6_endpointSplit_upper_index_mono i hab)

private lemma putnam_1989_b6_endpointSplitRegion_measurableSet
    {m : ℕ} (i : Fin (m + 1)) :
    MeasurableSet (putnam_1989_b6_endpointSplitRegion i) := by
  let e := putnam_1989_b6_endpointSplitEquiv i
  have hpre :
      MeasurableSet (e ⁻¹' putnam_1989_b6_endpointSplitRegion i) := by
    rw [putnam_1989_b6_endpointSplit_preimage_chamber i]
    exact putnam_1989_b6_ordered_chamber_between_measurableSet (m + 1) 0 1
  exact (e.measurableSet_preimage).mp hpre

private lemma putnam_1989_b6_endpointSplitRegion_integrable
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    IntegrableOn
      (fun z : ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) =>
        (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1)
      (putnam_1989_b6_endpointSplitRegion i) := by
  let box : Set (ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ))) :=
    Icc (0 : ℝ) 1 ×ˢ
      (Icc (fun _ : Fin i.val => (0 : ℝ)) (fun _ => (1 : ℝ)) ×ˢ
        Icc (fun _ : Fin (m - i.val) => (0 : ℝ)) (fun _ => (1 : ℝ)))
  have hsubset : putnam_1989_b6_endpointSplitRegion i ⊆ box := by
    intro z hz
    rcases hz with ⟨ht, hlower, hupper⟩
    refine ⟨⟨ht.1.le, ht.2.le⟩, ?_, ?_⟩
    · constructor <;> intro a
      · exact (hlower.1 a).1.le
      · exact (lt_trans (hlower.1 a).2 ht.2).le
    · constructor <;> intro a
      · exact (lt_trans ht.1 (hupper.1 a).1).le
      · exact (hupper.1 a).2.le
  have hbox_compact : IsCompact box := by
    exact (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).prod
      ((isCompact_Icc :
          IsCompact (Icc (fun _ : Fin i.val => (0 : ℝ)) (fun _ => (1 : ℝ)))).prod
        (isCompact_Icc :
          IsCompact (Icc (fun _ : Fin (m - i.val) => (0 : ℝ)) (fun _ => (1 : ℝ)))))
  have hf_box :
      ContinuousOn
        (fun z : ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) => f z.1) box := by
    exact hfcont.comp continuous_fst.continuousOn (by
      intro z hz
      exact hz.1)
  have hprev :
      Continuous
        (fun z : ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) =>
          putnam_1989_b6_lower_prev i.val z.2.1) :=
    (putnam_1989_b6_lower_prev_continuous i.val).comp
      (continuous_fst.comp continuous_snd)
  have hgap :
      ContinuousOn
        (fun z : ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) =>
          z.1 - putnam_1989_b6_lower_prev i.val z.2.1) box :=
    (continuous_fst.sub hprev).continuousOn
  exact (hgap.mul hf_box).integrableOn_compact hbox_compact |>.mono_set hsubset

private lemma putnam_1989_b6_endpointSplit_setIntegral
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ) :
    ∫ x in putnam_1989_b6_ordered_chamber_between (m + 1) 0 1,
        (x i - (Fin.cons (α := fun _ : Fin (m + 2) => ℝ) 0 x) i.castSucc) * f (x i) =
      ∫ z in putnam_1989_b6_endpointSplitRegion i,
        (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1 := by
  let e := putnam_1989_b6_endpointSplitEquiv i
  let g : ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) → ℝ :=
    fun z => (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1
  calc
    ∫ x in putnam_1989_b6_ordered_chamber_between (m + 1) 0 1,
        (x i - (Fin.cons (α := fun _ : Fin (m + 2) => ℝ) 0 x) i.castSucc) * f (x i)
        = ∫ x in e ⁻¹' putnam_1989_b6_endpointSplitRegion i,
            (x i - (Fin.cons (α := fun _ : Fin (m + 2) => ℝ) 0 x) i.castSucc) *
              f (x i) := by
          rw [putnam_1989_b6_endpointSplit_preimage_chamber i]
    _ = ∫ x in e ⁻¹' putnam_1989_b6_endpointSplitRegion i, g (e x) := by
          apply setIntegral_congr_fun
          · rw [putnam_1989_b6_endpointSplit_preimage_chamber i]
            exact putnam_1989_b6_ordered_chamber_between_measurableSet (m + 1) 0 1
          · intro x _hx
            simp [g, e, putnam_1989_b6_endpointSplit_fst,
              putnam_1989_b6_endpointSplit_gap i x]
    _ = ∫ z in putnam_1989_b6_endpointSplitRegion i, g z := by
          exact (putnam_1989_b6_endpointSplit_measurePreserving i).setIntegral_preimage_emb
            (putnam_1989_b6_endpointSplitEquiv i).measurableEmbedding g
            (putnam_1989_b6_endpointSplitRegion i)

private lemma putnam_1989_b6_endpointRect_integrable
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ) {t : ℝ} :
    IntegrableOn
      (fun p : (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ) =>
        (t - putnam_1989_b6_lower_prev i.val p.1) * f t)
      (putnam_1989_b6_ordered_chamber_between i.val 0 t ×ˢ
        putnam_1989_b6_ordered_chamber_between (m - i.val) t 1) := by
  let box : Set ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) :=
    Icc (fun _ : Fin i.val => (0 : ℝ)) (fun _ => t) ×ˢ
      Icc (fun _ : Fin (m - i.val) => t) (fun _ => (1 : ℝ))
  have hsubset :
      putnam_1989_b6_ordered_chamber_between i.val 0 t ×ˢ
          putnam_1989_b6_ordered_chamber_between (m - i.val) t 1 ⊆ box := by
    intro p hp
    constructor
    · constructor <;> intro a
      · exact (hp.1.1 a).1.le
      · exact (hp.1.1 a).2.le
    · constructor <;> intro a
      · exact (hp.2.1 a).1.le
      · exact (hp.2.1 a).2.le
  have hbox_compact : IsCompact box := by
    exact (isCompact_Icc :
      IsCompact (Icc (fun _ : Fin i.val => (0 : ℝ)) (fun _ => t))).prod
        (isCompact_Icc :
          IsCompact (Icc (fun _ : Fin (m - i.val) => t) (fun _ => (1 : ℝ))))
  have hcont :
      ContinuousOn
        (fun p : (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ) =>
          (t - putnam_1989_b6_lower_prev i.val p.1) * f t) box := by
    exact ((continuous_const.sub
      ((putnam_1989_b6_lower_prev_continuous i.val).comp continuous_fst)).mul
        continuous_const).continuousOn
  exact hcont.integrableOn_compact hbox_compact |>.mono_set hsubset

private lemma putnam_1989_b6_endpointRect_integral
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) :
    ∫ p in putnam_1989_b6_ordered_chamber_between i.val 0 t ×ˢ
          putnam_1989_b6_ordered_chamber_between (m - i.val) t 1,
        (t - putnam_1989_b6_lower_prev i.val p.1) * f t =
      f t * volume.real (putnam_1989_b6_ordered_chamber_between (i.val + 1) 0 t) *
        volume.real (putnam_1989_b6_ordered_chamber_between (m - i.val) t 1) := by
  let A : Set (Fin i.val → ℝ) :=
    putnam_1989_b6_ordered_chamber_between i.val 0 t
  let B : Set (Fin (m - i.val) → ℝ) :=
    putnam_1989_b6_ordered_chamber_between (m - i.val) t 1
  have hA_meas : MeasurableSet A :=
    putnam_1989_b6_ordered_chamber_between_measurableSet i.val 0 t
  have hInt :
      IntegrableOn
        (fun p : (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ) =>
          (t - putnam_1989_b6_lower_prev i.val p.1) * f t)
        (A ×ˢ B) := by
    simpa [A, B] using putnam_1989_b6_endpointRect_integrable i f
  calc
    ∫ p in A ×ˢ B, (t - putnam_1989_b6_lower_prev i.val p.1) * f t
        = ∫ y in A, ∫ z in B,
            (t - putnam_1989_b6_lower_prev i.val y) * f t := by
          exact setIntegral_prod
            (fun p : (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ) =>
              (t - putnam_1989_b6_lower_prev i.val p.1) * f t) hInt
    _ = ∫ y in A,
          volume.real B * ((t - putnam_1989_b6_lower_prev i.val y) * f t) := by
          apply setIntegral_congr_fun hA_meas
          intro y _hy
          dsimp
          rw [setIntegral_const]
          simp [smul_eq_mul, mul_comm]
    _ = volume.real B *
          ∫ y in A, (t - putnam_1989_b6_lower_prev i.val y) * f t := by
          rw [integral_const_mul]
    _ = volume.real B *
          ((∫ y in A, t - putnam_1989_b6_lower_prev i.val y) * f t) := by
          rw [integral_mul_const]
    _ = f t * volume.real (putnam_1989_b6_ordered_chamber_between (i.val + 1) 0 t) *
          volume.real (putnam_1989_b6_ordered_chamber_between (m - i.val) t 1) := by
          rw [putnam_1989_b6_lower_gap_volume_real i.val ht0]
          simp [B]
          ring

private lemma putnam_1989_b6_endpointSplitRegion_fiber_integral
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ) (t : ℝ) :
    ∫ p : (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ),
        (putnam_1989_b6_endpointSplitRegion i).indicator
          (fun z : ℝ × ((Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)) =>
            (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1) (t, p) =
      (Ioo (0 : ℝ) 1).indicator
        (fun t : ℝ =>
          ∫ p in putnam_1989_b6_ordered_chamber_between i.val 0 t ×ˢ
              putnam_1989_b6_ordered_chamber_between (m - i.val) t 1,
            (t - putnam_1989_b6_lower_prev i.val p.1) * f t) t := by
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
    let A : Set (Fin i.val → ℝ) :=
      putnam_1989_b6_ordered_chamber_between i.val 0 t
    let B : Set (Fin (m - i.val) → ℝ) :=
      putnam_1989_b6_ordered_chamber_between (m - i.val) t 1
    have hprod_meas : MeasurableSet (A ×ˢ B) :=
      (putnam_1989_b6_ordered_chamber_between_measurableSet i.val 0 t).prod
        (putnam_1989_b6_ordered_chamber_between_measurableSet (m - i.val) t 1)
    rw [← integral_indicator hprod_meas]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : p ∈ A ×ˢ B
    · have hpR : (t, p) ∈ putnam_1989_b6_endpointSplitRegion i := by
        exact ⟨ht, hp.1, hp.2⟩
      rw [Set.indicator_of_mem hpR, Set.indicator_of_mem hp]
    · have hpR : (t, p) ∉ putnam_1989_b6_endpointSplitRegion i := by
        intro hz
        exact hp ⟨hz.2.1, hz.2.2⟩
      rw [Set.indicator_of_notMem hpR, Set.indicator_of_notMem hp]
  · rw [Set.indicator_of_notMem ht]
    apply integral_eq_zero_of_ae
    filter_upwards with p
    have hpR : (t, p) ∉ putnam_1989_b6_endpointSplitRegion i := by
      intro hz
      exact ht hz.1
    rw [Set.indicator_of_notMem hpR]
    simp

private lemma putnam_1989_b6_endpointSplitRegion_integral
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∫ z in putnam_1989_b6_endpointSplitRegion i,
        (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1 =
      ∫ t in Ioo (0 : ℝ) 1,
        f t *
          volume.real (putnam_1989_b6_ordered_chamber_between (i.val + 1) 0 t) *
          volume.real (putnam_1989_b6_ordered_chamber_between (m - i.val) t 1) := by
  let P := (Fin i.val → ℝ) × (Fin (m - i.val) → ℝ)
  let R : Set (ℝ × P) := putnam_1989_b6_endpointSplitRegion i
  let G : ℝ × P → ℝ :=
    fun z => (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1
  have hR_meas : MeasurableSet R := by
    simpa [R] using putnam_1989_b6_endpointSplitRegion_measurableSet i
  have hInt_volume : Integrable (R.indicator G) (volume : Measure (ℝ × P)) := by
    simpa [R, G] using
      (putnam_1989_b6_endpointSplitRegion_integrable i f hfcont).integrable_indicator hR_meas
  have hInt_prod :
      Integrable (R.indicator G)
        ((volume : Measure ℝ).prod (volume : Measure P)) := by
    simpa [Measure.volume_eq_prod ℝ P] using hInt_volume
  calc
    ∫ z in putnam_1989_b6_endpointSplitRegion i,
        (z.1 - putnam_1989_b6_lower_prev i.val z.2.1) * f z.1
        = ∫ z, R.indicator G z := by
          rw [integral_indicator hR_meas]
    _ = ∫ z, R.indicator G z ∂((volume : Measure ℝ).prod (volume : Measure P)) := by
          rw [← Measure.volume_eq_prod ℝ P]
    _ = ∫ t, ∫ p : P, R.indicator G (t, p) := by
          exact integral_prod (fun z : ℝ × P => R.indicator G z) hInt_prod
    _ = ∫ t, (Ioo (0 : ℝ) 1).indicator
          (fun t : ℝ =>
            ∫ p in putnam_1989_b6_ordered_chamber_between i.val 0 t ×ˢ
                putnam_1989_b6_ordered_chamber_between (m - i.val) t 1,
              (t - putnam_1989_b6_lower_prev i.val p.1) * f t) t := by
          apply integral_congr_ae
          filter_upwards with t
          simpa [R, G, P] using putnam_1989_b6_endpointSplitRegion_fiber_integral i f t
    _ = ∫ t in Ioo (0 : ℝ) 1,
          ∫ p in putnam_1989_b6_ordered_chamber_between i.val 0 t ×ˢ
              putnam_1989_b6_ordered_chamber_between (m - i.val) t 1,
            (t - putnam_1989_b6_lower_prev i.val p.1) * f t := by
          rw [integral_indicator measurableSet_Ioo]
    _ = ∫ t in Ioo (0 : ℝ) 1,
        f t *
          volume.real (putnam_1989_b6_ordered_chamber_between (i.val + 1) 0 t) *
          volume.real (putnam_1989_b6_ordered_chamber_between (m - i.val) t 1) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          exact putnam_1989_b6_endpointRect_integral i f ht.1.le

private lemma putnam_1989_b6_chamber_measurableSet
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurableSet (putnam_1989_b6_chamber n σ) := by
  have hcoords : MeasurableSet {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} := by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun i : Fin n =>
      measurableSet_Ioo.preimage (measurable_pi_apply i)
  have hstrict : MeasurableSet {x : Fin n → ℝ | StrictMono (x ∘ σ)} :=
    (putnam_1989_b6_strictMono_measurableSet n).preimage (by fun_prop)
  rw [show putnam_1989_b6_chamber n σ =
      {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} ∩
        {x : Fin n → ℝ | StrictMono (x ∘ σ)} by
    ext x
    simp [putnam_1989_b6_chamber]]
  exact hcoords.inter hstrict

private lemma putnam_1989_b6_perm_comp_measurePreserving
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ => x ∘ σ) volume volume := by
  convert (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm) using 1
  ext x i
  symm
  simpa using
    (MeasurableEquiv.piCongrLeft_apply_apply (e := σ.symm) (β := fun _ : Fin n => ℝ) x (σ i))

private lemma putnam_1989_b6_chamber_preimage
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    putnam_1989_b6_chamber n σ =
      (fun x : Fin n → ℝ => x ∘ σ) ⁻¹'
        putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n)) := by
  ext x
  constructor
  · rintro ⟨hcoords, hmono⟩
    exact ⟨fun i => hcoords (σ i), by simpa [putnam_1989_b6_chamber] using hmono⟩
  · rintro ⟨hcoords, hmono⟩
    refine ⟨?_, ?_⟩
    · intro i
      simpa using hcoords (σ.symm i)
    · simpa [putnam_1989_b6_chamber] using hmono

private lemma putnam_1989_b6_chamber_volume_eq
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    volume (putnam_1989_b6_chamber n σ) =
      volume (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) := by
  rw [putnam_1989_b6_chamber_preimage n σ]
  exact (putnam_1989_b6_perm_comp_measurePreserving n σ).measure_preimage
    (putnam_1989_b6_chamber_measurableSet n 1).nullMeasurableSet

private lemma putnam_1989_b6_chamber_one (n : ℕ) :
    putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n)) =
      {x : Fin n → ℝ | (∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono x} := by
  ext x
  simp [putnam_1989_b6_chamber]

private lemma putnam_1989_b6_chamber_subset_unitOpenCube
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    putnam_1989_b6_chamber n σ ⊆
      {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} := by
  intro x hx
  exact hx.1

private lemma putnam_1989_b6_chamber_volume_lt_top
    (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    volume (putnam_1989_b6_chamber n σ) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono (putnam_1989_b6_chamber_subset_unitOpenCube n σ)) ?_
  rw [show {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} =
      pi univ (fun _ : Fin n => Ioo (0 : ℝ) 1) by
    ext x
    simp]
  rw [Real.volume_pi_Ioo]
  simp

private lemma putnam_1989_b6_chambers_pairwiseDisjoint (n : ℕ) :
    Set.PairwiseDisjoint (univ : Set (Equiv.Perm (Fin n))) (putnam_1989_b6_chamber n) := by
  classical
  intro σ _ τ _ hστ
  change Disjoint (putnam_1989_b6_chamber n σ) (putnam_1989_b6_chamber n τ)
  rw [Set.disjoint_left]
  intro x hxσ hxτ
  have hinjx : Function.Injective x := by
    intro i j hij
    have hcomp :
        (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) := by
      simpa using hij
    have hsymm := hxσ.2.injective hcomp
    simpa using congrArg σ hsymm
  have hcomp_eq : x ∘ σ = x ∘ τ :=
    Tuple.unique_monotone hxσ.2.monotone hxτ.2.monotone
  have hστ_eq : σ = τ := by
    ext i
    exact congrArg Fin.val (hinjx (congrFun hcomp_eq i))
  exact hστ hστ_eq

private lemma putnam_1989_b6_unitOpenCube_subset_chambers_union_collisions (n : ℕ) :
    {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} ⊆
      (⋃ σ : Equiv.Perm (Fin n), putnam_1989_b6_chamber n σ) ∪
        {x : Fin n → ℝ | ∃ i j : Fin n, i ≠ j ∧ x i = x j} := by
  classical
  intro x hx
  by_cases hcoll : ∃ i j : Fin n, i ≠ j ∧ x i = x j
  · exact Or.inr hcoll
  · refine Or.inl ?_
    refine mem_iUnion.2 ⟨Tuple.sort x, ?_⟩
    refine ⟨hx, ?_⟩
    have hinjx : Function.Injective x := by
      intro i j hij
      by_contra hne
      exact hcoll ⟨i, j, hne, hij⟩
    exact (Tuple.monotone_sort x).strictMono_of_injective
      (hinjx.comp (Tuple.sort x).injective)

private lemma putnam_1989_b6_unitOpenCube_ae_eq_chambers (n : ℕ) :
    {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} =ᵐ[volume]
      ⋃ σ : Equiv.Perm (Fin n), putnam_1989_b6_chamber n σ := by
  apply ae_eq_set.2
  constructor
  · refine measure_mono_null ?_ (putnam_1989_b6_all_collisions_volume_zero n)
    intro x hx
    rcases putnam_1989_b6_unitOpenCube_subset_chambers_union_collisions n hx.1 with hmem | hcoll
    · exact (hx.2 hmem).elim
    · exact hcoll
  · refine measure_mono_null ?_ (measure_empty : volume (∅ : Set (Fin n → ℝ)) = 0)
    intro x hx
    rcases mem_iUnion.mp hx.1 with ⟨σ, hxσ⟩
    exact (hx.2 hxσ.1).elim

private lemma putnam_1989_b6_unitOpenCube_volume_real (n : ℕ) :
    volume.real {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} = 1 := by
  rw [show {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1} =
      pi univ (fun _ : Fin n => Ioo (0 : ℝ) 1) by
    ext x
    simp]
  simp [measureReal_def, Real.volume_pi_Ioo]

private lemma putnam_1989_b6_X_volume_toReal_eq_inv_factorial
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x) :
    (volume X).toReal = ((Nat.factorial n : ℝ))⁻¹ := by
  classical
  let cube : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1}
  let chambers : Set (Fin n → ℝ) :=
    ⋃ σ : Equiv.Perm (Fin n), putnam_1989_b6_chamber n σ
  have hX_chamber : X = putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n)) := by
    rw [putnam_1989_b6_X_eq_ordered_unit_chamber n X X_def,
      putnam_1989_b6_chamber_one n]
  have hcube_chambers : volume.real cube = volume.real chambers := by
    simp only [cube, chambers]
    exact measureReal_congr (putnam_1989_b6_unitOpenCube_ae_eq_chambers n)
  have hchambers_sum :
      volume.real chambers =
        ∑ σ : Equiv.Perm (Fin n), volume.real (putnam_1989_b6_chamber n σ) := by
    have hpair :
        Set.PairwiseDisjoint (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
          (putnam_1989_b6_chamber n) := by
      simpa using putnam_1989_b6_chambers_pairwiseDisjoint n
    have hmeas :
        ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          MeasurableSet (putnam_1989_b6_chamber n σ) := by
      intro σ _
      exact putnam_1989_b6_chamber_measurableSet n σ
    have hfinite :
        ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          volume (putnam_1989_b6_chamber n σ) ≠ ⊤ := by
      intro σ _
      exact (putnam_1989_b6_chamber_volume_lt_top n σ).ne
    simpa [chambers] using
      (measureReal_biUnion_finset (μ := volume)
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (f := putnam_1989_b6_chamber n) hpair hmeas hfinite)
  have hsum_chambers :
      (∑ σ : Equiv.Perm (Fin n), volume.real (putnam_1989_b6_chamber n σ)) =
        (Nat.factorial n : ℝ) *
          volume.real (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) := by
    calc
      (∑ σ : Equiv.Perm (Fin n), volume.real (putnam_1989_b6_chamber n σ))
          = ∑ _σ : Equiv.Perm (Fin n),
              volume.real (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) := by
            refine Finset.sum_congr rfl ?_
            intro σ _
            simp [measureReal_def, putnam_1989_b6_chamber_volume_eq n σ]
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
              volume.real (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) := by
            simp
      _ = (Nat.factorial n : ℝ) *
              volume.real (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) := by
            simp [Fintype.card_perm]
  have hone :
      (1 : ℝ) =
        (Nat.factorial n : ℝ) *
          volume.real (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) := by
    calc
      (1 : ℝ) = volume.real cube := by
          change (1 : ℝ) =
            volume.real {x : Fin n → ℝ | ∀ i : Fin n, x i ∈ Ioo (0 : ℝ) 1}
          exact (putnam_1989_b6_unitOpenCube_volume_real n).symm
      _ = volume.real chambers := hcube_chambers
      _ = ∑ σ : Equiv.Perm (Fin n), volume.real (putnam_1989_b6_chamber n σ) :=
          hchambers_sum
      _ = (Nat.factorial n : ℝ) *
            volume.real (putnam_1989_b6_chamber n (1 : Equiv.Perm (Fin n))) :=
          hsum_chambers
  change volume.real X = ((Nat.factorial n : ℝ))⁻¹
  rw [hX_chamber]
  exact eq_inv_of_mul_eq_one_right hone.symm

private lemma putnam_1989_b6_ordered_chamber_unit_volume_real (n : ℕ) :
    volume.real (putnam_1989_b6_ordered_chamber_between n 0 1) =
      ((Nat.factorial n : ℝ))⁻¹ := by
  cases n with
  | zero =>
      have hset :
          putnam_1989_b6_ordered_chamber_between 0 0 1 =
            (univ : Set (Fin 0 → ℝ)) := by
        ext x
        simp [putnam_1989_b6_ordered_chamber_between, StrictMono]
      rw [hset]
      rw [Measure.volume_pi_eq_dirac]
      simp [measureReal_def]
  | succ m =>
      haveI : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
      let X : Set (Fin (m + 1) → ℝ) :=
        {x | 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x}
      have hX_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x := by
        intro x
        rfl
      have hX_eq :
          X = putnam_1989_b6_ordered_chamber_between (m + 1) 0 1 := by
        rw [putnam_1989_b6_X_eq_ordered_unit_chamber (m + 1) X hX_def]
        rfl
      rw [← hX_eq]
      simpa [measureReal_def] using
        putnam_1989_b6_X_volume_toReal_eq_inv_factorial (m + 1) X hX_def

private lemma putnam_1989_b6_ordered_chamber_zero_smul
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    putnam_1989_b6_ordered_chamber_between n 0 t =
      t • putnam_1989_b6_ordered_chamber_between n 0 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i
      rcases hx.1 i with ⟨h0, ht'⟩
      constructor
      · simpa [Pi.smul_apply, smul_eq_mul] using mul_pos (inv_pos.mpr ht) h0
      · have : t⁻¹ * x i < 1 := by
          rw [inv_mul_lt_iff₀ ht]
          simpa using ht'
        simpa [Pi.smul_apply, smul_eq_mul] using this
    · intro i j hij
      simpa [Pi.smul_apply, smul_eq_mul] using
        mul_lt_mul_of_pos_left (hx.2 hij) (inv_pos.mpr ht)
  · intro hx
    refine ⟨?_, ?_⟩
    · intro i
      rcases hx.1 i with ⟨h0, h1⟩
      constructor
      · have h0' : 0 < t⁻¹ * x i := by
          simpa [Pi.smul_apply, smul_eq_mul] using h0
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr ht)).mp h0'
      · have h1' : t⁻¹ * x i < 1 := by
          simpa [Pi.smul_apply, smul_eq_mul] using h1
        rw [inv_mul_lt_iff₀ ht] at h1'
        simpa using h1'
    · intro i j hij
      have hlt : t⁻¹ * x i < t⁻¹ * x j := by
        simpa [Pi.smul_apply, smul_eq_mul] using hx.2 hij
      exact lt_of_mul_lt_mul_left hlt (inv_nonneg.mpr ht.le)

private lemma putnam_1989_b6_ordered_chamber_zero_t_volume_real
    (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (putnam_1989_b6_ordered_chamber_between n 0 t) =
      t ^ n * ((Nat.factorial n : ℝ))⁻¹ := by
  rcases eq_or_lt_of_le ht with (rfl | htpos)
  · cases n with
    | zero =>
        have hset :
            putnam_1989_b6_ordered_chamber_between 0 0 0 =
              (univ : Set (Fin 0 → ℝ)) := by
          ext x
          simp [putnam_1989_b6_ordered_chamber_between, StrictMono]
        rw [hset, Measure.volume_pi_eq_dirac]
        simp [measureReal_def]
    | succ m =>
        have hset :
            putnam_1989_b6_ordered_chamber_between (m + 1) 0 0 =
              (∅ : Set (Fin (m + 1) → ℝ)) := by
          ext x
          simp [putnam_1989_b6_ordered_chamber_between]
        rw [hset]
        simp
  · rw [putnam_1989_b6_ordered_chamber_zero_smul n htpos]
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ht,
      ENNReal.toReal_mul]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg ht n)]
    rw [← measureReal_def, putnam_1989_b6_ordered_chamber_unit_volume_real n]

private lemma putnam_1989_b6_ordered_chamber_t_one_add_smul
    (n : ℕ) {t : ℝ} (ht : t < 1) :
    putnam_1989_b6_ordered_chamber_between n t 1 =
      ({fun _ : Fin n => t} : Set (Fin n → ℝ)) +
        (1 - t) • putnam_1989_b6_ordered_chamber_between n 0 1 := by
  have hscale_pos : 0 < 1 - t := sub_pos.mpr ht
  ext x
  constructor
  · intro hx
    rw [Set.mem_add]
    refine ⟨fun _ : Fin n => t, by simp, fun i => x i - t, ?_, ?_⟩
    · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hscale_pos.ne']
      refine ⟨?_, ?_⟩
      · intro i
        rcases hx.1 i with ⟨htx, hx1⟩
        constructor
        · simpa [Pi.smul_apply, smul_eq_mul] using
            mul_pos (inv_pos.mpr hscale_pos) (sub_pos.mpr htx)
        · have : (1 - t)⁻¹ * (x i - t) < 1 := by
            rw [inv_mul_lt_iff₀ hscale_pos]
            linarith
          simpa [Pi.smul_apply, smul_eq_mul] using this
      · intro i j hij
        have hlt : x i - t < x j - t := sub_lt_sub_right (hx.2 hij) t
        simpa [Pi.smul_apply, smul_eq_mul] using
          mul_lt_mul_of_pos_left hlt (inv_pos.mpr hscale_pos)
    · ext i
      simp
  · intro hx
    rw [Set.mem_add] at hx
    rcases hx with ⟨c, hc, y, hy, hcy⟩
    rcases hc with rfl
    subst x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hscale_pos.ne'] at hy
    refine ⟨?_, ?_⟩
    · intro i
      rcases hy.1 i with ⟨h0, h1⟩
      have h0' : 0 < y i := by
        have : 0 < (1 - t)⁻¹ * y i := by
          simpa [Pi.smul_apply, smul_eq_mul] using h0
        exact (mul_pos_iff_of_pos_left (inv_pos.mpr hscale_pos)).mp this
      have h1' : y i < 1 - t := by
        have : (1 - t)⁻¹ * y i < 1 := by
          simpa [Pi.smul_apply, smul_eq_mul] using h1
        rw [inv_mul_lt_iff₀ hscale_pos] at this
        simpa using this
      constructor
      · change t < t + y i
        linarith
      · change t + y i < 1
        linarith
    · intro i j hij
      have hlt : (1 - t)⁻¹ * y i < (1 - t)⁻¹ * y j := by
        simpa [Pi.smul_apply, smul_eq_mul] using hy.2 hij
      have hylt : y i < y j := lt_of_mul_lt_mul_left hlt (inv_nonneg.mpr hscale_pos.le)
      simpa [Pi.add_apply] using add_lt_add_left hylt t

private lemma putnam_1989_b6_ordered_chamber_t_one_volume_real
    (n : ℕ) {t : ℝ} (ht : t ≤ 1) :
    volume.real (putnam_1989_b6_ordered_chamber_between n t 1) =
      (1 - t) ^ n * ((Nat.factorial n : ℝ))⁻¹ := by
  rcases eq_or_lt_of_le ht with (rfl | htlt)
  · cases n with
    | zero =>
        have hset :
            putnam_1989_b6_ordered_chamber_between 0 1 1 =
              (univ : Set (Fin 0 → ℝ)) := by
          ext x
          simp [putnam_1989_b6_ordered_chamber_between, StrictMono]
        rw [hset]
        rw [Measure.volume_pi_eq_dirac]
        simp [measureReal_def]
    | succ m =>
        have hset :
            putnam_1989_b6_ordered_chamber_between (m + 1) 1 1 =
              (∅ : Set (Fin (m + 1) → ℝ)) := by
          ext x
          simp [putnam_1989_b6_ordered_chamber_between]
        rw [hset]
        simp
  · have hscale_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht
    rw [putnam_1989_b6_ordered_chamber_t_one_add_smul n htlt]
    rw [measureReal_def]
    simp only [Set.singleton_add, Set.image_add_left, measure_preimage_add]
    rw [Measure.addHaar_smul_of_nonneg volume hscale_nonneg,
      ENNReal.toReal_mul]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg hscale_nonneg n)]
    rw [← measureReal_def, putnam_1989_b6_ordered_chamber_unit_volume_real n]

private lemma putnam_1989_b6_endpoint_coefficient
    (n j : ℕ) (hj : j ≤ n) (t : ℝ) :
    (Nat.factorial n : ℝ) *
        (t ^ j * ((Nat.factorial j : ℝ))⁻¹) *
        ((1 - t) ^ (n - j) * ((Nat.factorial (n - j) : ℝ))⁻¹) =
      (Nat.choose n j : ℝ) * t ^ j * (1 - t) ^ (n - j) := by
  have hchoose : (Nat.choose n j : ℝ) =
      (Nat.factorial n : ℝ) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (n - j) : ℝ)) := by
    simpa using (Nat.cast_choose (K := ℝ) hj)
  rw [hchoose]
  field_simp [Nat.factorial_ne_zero]

private lemma putnam_1989_b6_endpoint_integral
    {m : ℕ} (i : Fin (m + 1)) (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (Nat.factorial (m + 1) : ℝ) *
        ∫ x in putnam_1989_b6_ordered_chamber_between (m + 1) 0 1,
          (x i - (Fin.cons (α := fun _ : Fin (m + 2) => ℝ) 0 x) i.castSucc) *
            f (x i) =
      ∫ t in (0)..1,
        f t * ((Nat.choose (m + 1) (i.val + 1) : ℝ) * t ^ (i.val + 1) *
          (1 - t) ^ ((m + 1) - (i.val + 1))) := by
  have hset := putnam_1989_b6_endpointSplit_setIntegral i f
  rw [hset, putnam_1989_b6_endpointSplitRegion_integral i f hfcont]
  calc
    (Nat.factorial (m + 1) : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1,
          f t *
            volume.real (putnam_1989_b6_ordered_chamber_between (i.val + 1) 0 t) *
            volume.real (putnam_1989_b6_ordered_chamber_between (m - i.val) t 1)
        =
      ∫ t in Ioo (0 : ℝ) 1,
        (Nat.factorial (m + 1) : ℝ) *
          (f t *
            volume.real (putnam_1989_b6_ordered_chamber_between (i.val + 1) 0 t) *
            volume.real (putnam_1989_b6_ordered_chamber_between (m - i.val) t 1)) := by
          rw [integral_const_mul]
    _ = ∫ t in Ioo (0 : ℝ) 1,
        f t * ((Nat.choose (m + 1) (i.val + 1) : ℝ) * t ^ (i.val + 1) *
          (1 - t) ^ ((m + 1) - (i.val + 1))) := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          have hj : i.val + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)
          have hsub : (m + 1) - (i.val + 1) = m - i.val := by omega
          have hcoeff := putnam_1989_b6_endpoint_coefficient (m + 1) (i.val + 1) hj t
          rw [hsub] at hcoeff ⊢
          dsimp
          rw [putnam_1989_b6_ordered_chamber_zero_t_volume_real (i.val + 1) ht.1.le,
            putnam_1989_b6_ordered_chamber_t_one_volume_real (m - i.val) ht.2.le]
          calc
            (Nat.factorial (m + 1) : ℝ) *
                (f t * (t ^ (i.val + 1) * ((Nat.factorial (i.val + 1) : ℝ))⁻¹) *
                  ((1 - t) ^ (m - i.val) * ((Nat.factorial (m - i.val) : ℝ))⁻¹))
                =
              f t * ((Nat.factorial (m + 1) : ℝ) *
                (t ^ (i.val + 1) * ((Nat.factorial (i.val + 1) : ℝ))⁻¹) *
                ((1 - t) ^ (m - i.val) * ((Nat.factorial (m - i.val) : ℝ))⁻¹)) := by
                ring
            _ = f t * ((Nat.choose (m + 1) (i.val + 1) : ℝ) * t ^ (i.val + 1) *
                  (1 - t) ^ (m - i.val)) := by
                rw [hcoeff]
    _ = ∫ t in (0)..1,
        f t * ((Nat.choose (m + 1) (i.val + 1) : ℝ) * t ^ (i.val + 1) *
          (1 - t) ^ ((m + 1) - (i.val + 1))) := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc

private lemma putnam_1989_b6_endpoint_integral_neZero
    (n : ℕ) [NeZero n] (i : Fin n) (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (Nat.factorial n : ℝ) *
        ∫ x in putnam_1989_b6_ordered_chamber_between n 0 1,
          (x i - (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) *
            f (x i) =
      ∫ t in (0)..1,
        f t * ((Nat.choose n (i.val + 1) : ℝ) * t ^ (i.val + 1) *
          (1 - t) ^ (n - (i.val + 1))) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
      simpa using putnam_1989_b6_endpoint_integral (m := m) i f hfcont

private lemma putnam_1989_b6_endpointTerm_integrable
    (n : ℕ) [NeZero n]
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x)
    (i : Fin n) (f : ℝ → ℝ)
    (hfcont : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Integrable
      (fun x : Fin n → ℝ =>
        (x i - (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) *
          f (x i)) (volume.restrict X) := by
  let box : Set (Fin n → ℝ) :=
    Icc (fun _ : Fin n => (0 : ℝ)) (fun _ => (1 : ℝ))
  have hsubset : X ⊆ box := putnam_1989_b6_X_subset_unitCube n X X_def
  have hbox_compact : IsCompact box := isCompact_Icc
  have hf_box :
      ContinuousOn (fun x : Fin n → ℝ => f (x i)) box := by
    exact hfcont.comp (continuous_apply i).continuousOn (by
      intro x hx
      exact ⟨hx.1 i, hx.2 i⟩)
  have hgap :
      ContinuousOn
        (fun x : Fin n → ℝ =>
          x i - (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) box := by
    have hpred :
        Continuous (fun x : Fin n → ℝ =>
          (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) := by
      rcases Fin.eq_zero_or_eq_succ i.castSucc with hzero | ⟨j, hj⟩
      · have hfun :
            (fun x : Fin n → ℝ =>
              (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) =
              fun _ => (0 : ℝ) := by
          funext x
          rw [hzero, Fin.cons_zero]
        rw [hfun]
        exact continuous_const
      · have hfun :
            (fun x : Fin n → ℝ =>
              (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) =
              fun x => x j := by
          funext x
          rw [hj, Fin.cons_succ]
        rw [hfun]
        exact continuous_apply j
    exact ((continuous_apply i).sub hpred).continuousOn
  exact ((hgap.mul hf_box).integrableOn_compact hbox_compact).mono_set hsubset |>.integrable

private lemma putnam_1989_b6_cond_integral
    (n : ℕ) (X : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) :
    ∫ x, g x ∂(volume[|X]) = (volume X).toReal⁻¹ * ∫ x in X, g x := by
  rw [ProbabilityTheory.cond]
  rw [integral_smul_measure]
  rw [ENNReal.toReal_inv]
  rfl

private lemma putnam_1989_b6_sum_expand
    (n : ℕ)
    (I : (Fin n → ℝ) → Fin (n + 2) → ℝ)
    (I_def : ∀ x, I x = Fin.cons 0 (Fin.snoc x 1))
    (S : (ℝ → ℝ) → (Fin (n + 2) → ℝ) → ℝ)
    (S_def : ∀ f x, S f x =
      ∑ i : Fin n.succ, (x i.succ - x i.castSucc) * f (x i.succ))
    (f : ℝ → ℝ) (x : Fin n → ℝ) :
    S f (I x) =
      ∑ i : Fin n.succ,
        ((Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) x 1) i -
          (Fin.cons (α := fun _ : Fin (n + 2) => ℝ) 0
            (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) x 1)) i.castSucc) *
          f ((Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) x 1) i) := by
  rw [S_def, I_def]
  simp

private lemma putnam_1989_b6_sum_expand_no_last
    (n : ℕ)
    (I : (Fin n → ℝ) → Fin (n + 2) → ℝ)
    (I_def : ∀ x, I x = Fin.cons 0 (Fin.snoc x 1))
    (S : (ℝ → ℝ) → (Fin (n + 2) → ℝ) → ℝ)
    (S_def : ∀ f x, S f x =
      ∑ i : Fin n.succ, (x i.succ - x i.castSucc) * f (x i.succ))
    (f : ℝ → ℝ) (hf1 : f 1 = 0) (x : Fin n → ℝ) :
    S f (I x) =
      ∑ i : Fin n, (x i - (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) *
        f (x i) := by
  rw [putnam_1989_b6_sum_expand n I I_def S S_def f x]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hf1, mul_zero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hpred :
      (Fin.cons (α := fun _ : Fin (n + 2) => ℝ) 0
        (Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) x 1)) i.castSucc.castSucc =
        (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc := by
    rcases i with ⟨k, hk⟩
    cases k with
    | zero => simp [Fin.cons]
    | succ k =>
        have hk' : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk
        simp [Fin.cons, Fin.snoc, hk']
  rw [hpred]

-- Note: uses (ℝ → ℝ) instead of (Set.Icc 0 1 → ℝ)
/--
Let $(x_1,x_2,\dots,x_n)$ be a point chosen at random from the $n$-dimensional region defined by $0< x_1< x_2<\dots< x_n<1$. Let $f$ be a continuous function on $[0,1]$ with $f(1)=0$. Set $x_0=0$ and $x_{n+1}=1$. Show that the expected value of the Riemann sum $\sum_{i=0}^n (x_{i+1}-x_i)f(x_{i+1})$ is $\int_0^1 f(t)P(t)\,dt$, where $P$ is a polynomial of degree $n$, independent of $f$, with $0 \leq P(t) \leq 1$ for $0 \leq t \leq 1$.
-/
theorem putnam_1989_b6
    (n : ℕ) [NeZero n]
    (I : (Fin n → ℝ) → Fin (n + 2) → ℝ)
    (I_def : ∀ x, I x = Fin.cons 0 (Fin.snoc x 1))
    (X : Set (Fin n → ℝ))
    (X_def : ∀ x, x ∈ X ↔ 0 < x 0 ∧ x (-1) < 1 ∧ StrictMono x)
    (S : (ℝ → ℝ) → (Fin (n + 2) → ℝ) → ℝ)
    (S_def : ∀ f x, S f x = ∑ i : Fin n.succ, (x i.succ - x i.castSucc) * f (x i.succ)) :
    ∃ P : Polynomial ℝ,
      P.degree = n ∧
      (∀ t ∈ Icc 0 1, P.eval t ∈ Icc 0 1) ∧
      (∀ f : ℝ → ℝ, f 1 = 0 → ContinuousOn f (Icc 0 1) →
        ∫ x, S f (I x) ∂ℙ[|X] = ∫ t in (0)..1, f t * P.eval t) :=
  by
  refine ⟨(1 : Polynomial ℝ) - ((1 : Polynomial ℝ) - Polynomial.X) ^ n,
    putnam_1989_b6_poly_degree n, putnam_1989_b6_poly_mem_Icc n, ?_⟩
  intro f hf1 hfcont
  have hX_meas : MeasurableSet X := putnam_1989_b6_X_measurableSet n X X_def
  have hcond :
      ∫ x, S f (I x) ∂ℙ[|X] =
        (volume X).toReal⁻¹ * ∫ x in X, S f (I x) := by
    simpa using putnam_1989_b6_cond_integral n X (fun x => S f (I x))
  have hcond_factorial :
      ∫ x, S f (I x) ∂ℙ[|X] =
        (Nat.factorial n : ℝ) * ∫ x in X, S f (I x) := by
    rw [hcond, putnam_1989_b6_X_volume_toReal_eq_inv_factorial n X X_def]
    simp
  have hsum : ∀ x : Fin n → ℝ,
      S f (I x) =
        ∑ i : Fin n, (x i - (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) *
          f (x i) := by
    intro x
    exact putnam_1989_b6_sum_expand_no_last n I I_def S S_def f hf1 x
  have hpoly_rhs :
      ∫ t in (0)..1,
          f t *
            Polynomial.eval t
              ((1 : Polynomial ℝ) - ((1 : Polynomial ℝ) - Polynomial.X) ^ n) =
        ∫ t in (0)..1, f t * (1 - (1 - t) ^ n) := by
    apply intervalIntegral.integral_congr
    intro t _ht
    dsimp
    rw [putnam_1989_b6_poly_eval]
  have hrhs_sum :
      ∫ t in (0)..1, f t * (1 - (1 - t) ^ n) =
        ∑ k ∈ Finset.range n,
          ∫ t in (0)..1,
            f t * ((Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) *
              (1 - t) ^ (n - (k + 1))) :=
    putnam_1989_b6_rhs_binomial_sum n f hfcont
  let T : Fin n → (Fin n → ℝ) → ℝ :=
    fun i x => (x i - (Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 x) i.castSucc) *
      f (x i)
  have hX_chamber : X = putnam_1989_b6_ordered_chamber_between n 0 1 := by
    rw [putnam_1989_b6_X_eq_ordered_unit_chamber n X X_def]
    rfl
  have hsum_integral :
      (Nat.factorial n : ℝ) * ∫ x in X, S f (I x) =
        ∑ i : Fin n, (Nat.factorial n : ℝ) * ∫ x in X, T i x := by
    have hS_set :
        ∫ x in X, S f (I x) = ∫ x in X, ∑ i : Fin n, T i x := by
      apply setIntegral_congr_fun hX_meas
      intro x _hx
      simpa [T] using hsum x
    calc
      (Nat.factorial n : ℝ) * ∫ x in X, S f (I x)
          = (Nat.factorial n : ℝ) * ∫ x in X, ∑ i : Fin n, T i x := by
            rw [hS_set]
      _ = (Nat.factorial n : ℝ) * (∑ i : Fin n, ∫ x in X, T i x) := by
            congr 1
            simpa using
              (integral_finsetSum
                (s := (Finset.univ : Finset (Fin n)))
                (μ := volume.restrict X)
                (f := fun i x => T i x)
                (by
                  intro i _hi
                  simpa [T] using
                    putnam_1989_b6_endpointTerm_integrable n X X_def i f hfcont))
      _ = ∑ i : Fin n, (Nat.factorial n : ℝ) * ∫ x in X, T i x := by
            rw [Finset.mul_sum]
  have hendpoint_sum :
      (∑ i : Fin n, (Nat.factorial n : ℝ) * ∫ x in X, T i x) =
        ∑ i : Fin n,
          ∫ t in (0)..1,
            f t * ((Nat.choose n (i.val + 1) : ℝ) * t ^ (i.val + 1) *
              (1 - t) ^ (n - (i.val + 1))) := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [hX_chamber]
    simpa [T] using putnam_1989_b6_endpoint_integral_neZero n i f hfcont
  have hfin_range :
      (∑ i : Fin n,
          ∫ t in (0)..1,
            f t * ((Nat.choose n (i.val + 1) : ℝ) * t ^ (i.val + 1) *
              (1 - t) ^ (n - (i.val + 1)))) =
        ∑ k ∈ Finset.range n,
          ∫ t in (0)..1,
            f t * ((Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) *
              (1 - t) ^ (n - (k + 1))) := by
    simpa using
      (Fin.sum_univ_eq_sum_range
        (fun k : ℕ =>
          ∫ t in (0)..1,
            f t * ((Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) *
              (1 - t) ^ (n - (k + 1)))) n)
  calc
    ∫ x, S f (I x) ∂ℙ[|X]
        = (Nat.factorial n : ℝ) * ∫ x in X, S f (I x) := hcond_factorial
    _ = ∑ i : Fin n, (Nat.factorial n : ℝ) * ∫ x in X, T i x := hsum_integral
    _ = ∑ i : Fin n,
          ∫ t in (0)..1,
            f t * ((Nat.choose n (i.val + 1) : ℝ) * t ^ (i.val + 1) *
              (1 - t) ^ (n - (i.val + 1))) := hendpoint_sum
    _ = ∑ k ∈ Finset.range n,
          ∫ t in (0)..1,
            f t * ((Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) *
              (1 - t) ^ (n - (k + 1))) := hfin_range
    _ = ∫ t in (0)..1, f t * (1 - (1 - t) ^ n) := hrhs_sum.symm
    _ = ∫ t in (0)..1,
          f t *
            Polynomial.eval t
              ((1 : Polynomial ℝ) - ((1 : Polynomial ℝ) - Polynomial.X) ^ n) :=
        hpoly_rhs.symm
