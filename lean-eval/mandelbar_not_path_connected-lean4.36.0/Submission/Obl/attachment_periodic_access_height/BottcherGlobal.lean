import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.BottcherExtension

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The Böttcher coordinate on `{w : green c w > green c 0}`

`stage c t n` is the `n`-fold reciprocal pullback of the disc of radius `exp (-t)`. As long
as the critical value stays out of the earlier stages these are simply connected, and the
square-root step extends the reciprocal Böttcher coordinate through them. With levels
`tlev c n = max (T0 c) (2 ^ n * green c 0 + 1)` the stages exhaust
`rdom c = {0} ∪ {u ≠ 0 | green c 0 < green c u⁻¹}`, which carries a reciprocal Böttcher
coordinate `rkappa c` (`RBott c (rdom c) (rkappa c)`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.root_parabolic_basin_boettcher (reciprocalMap reciprocalPullback
  mem_reciprocalPullback reciprocalPullback_open_simplyConnected reciprocalMap_eq_inv
  reciprocalPullback_zero reciprocalMap_ne_zero)

namespace Submission.Obl.attachment_periodic_access_height

/-- Iterated reciprocal pullbacks of a small disc. -/
def stage (c : ℂ) (t : ℝ) : ℕ → Set ℂ
  | 0 => ball 0 (Real.exp (-t))
  | n + 1 => reciprocalPullback c (stage c t n)

lemma zero_mem_stage (c : ℂ) (t : ℝ) (n : ℕ) : (0 : ℂ) ∈ stage c t n := by
  induction n with
  | zero => exact mem_ball_self (Real.exp_pos _)
  | succ n ih => exact reciprocalPullback_zero ih

/-- The critical value avoids the first `n` stages. -/
def StageGood (c : ℂ) (t : ℝ) (n : ℕ) : Prop := ∀ k < n, ∀ v ∈ stage c t k, 1 - c * v ≠ 0

lemma tantibar_inv_eq {c u : ℂ} (hu : u ≠ 0) :
    Tantibar c u⁻¹ = (1 + c * conj u ^ 2) / conj u ^ 2 := by
  have hc : conj u ≠ 0 := by simpa using hu
  simp only [Tantibar, map_inv₀, inv_pow]
  field_simp

lemma tantibar_inv_ne_zero_iff {c u : ℂ} (hu : u ≠ 0) :
    Tantibar c u⁻¹ ≠ 0 ↔ 1 + c * conj u ^ 2 ≠ 0 := by
  rw [tantibar_inv_eq hu]
  have hc : conj u ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa using hu)
  exact ⟨fun h h0 => h (by rw [h0, zero_div]), fun h => div_ne_zero h hc⟩

/-- Membership in a stage is an orbit condition. -/
lemma mem_stage_iff {c : ℂ} {t : ℝ} {n : ℕ} (hg : StageGood c t n) {u : ℂ} (hu : u ≠ 0) :
    u ∈ stage c t n ↔ (∀ k < n, (Tantibar c)^[k + 1] u⁻¹ ≠ 0) ∧
      Real.exp t < ‖(Tantibar c)^[n] u⁻¹‖ := by
  induction n generalizing u with
  | zero =>
    simp only [stage, mem_ball_zero_iff, not_lt_zero, IsEmpty.forall_iff, implies_true,
      true_and, iterate_zero, id_eq, norm_inv]
    rw [lt_inv_comm₀ (Real.exp_pos _) (norm_pos_iff.mpr hu), ← Real.exp_neg]
  | succ n ih =>
    have hg' : StageGood c t n := fun k hk => hg k (by omega)
    change u ∈ reciprocalPullback c (stage c t n) ↔ _
    rw [mem_reciprocalPullback (hg n (by omega)), ← tantibar_inv_ne_zero_iff hu]
    constructor
    · rintro ⟨hT, hm⟩
      have hm' : reciprocalMap c u = (Tantibar c u⁻¹)⁻¹ := reciprocalMap_eq_inv hu
      rw [hm'] at hm
      obtain ⟨h1, h2⟩ := (ih hg' (inv_ne_zero hT)).mp hm
      rw [inv_inv] at h1 h2
      refine ⟨fun k hk => ?_, ?_⟩
      · rcases k with _ | k
        · simpa using hT
        · have := h1 k (by omega)
          exact this
      · rwa [← iterate_succ_apply] at h2
    · rintro ⟨h1, h2⟩
      have hT : Tantibar c u⁻¹ ≠ 0 := by simpa using h1 0 (by omega)
      refine ⟨hT, ?_⟩
      rw [reciprocalMap_eq_inv hu]
      apply (ih hg' (inv_ne_zero hT)).mpr
      rw [inv_inv]
      refine ⟨fun k hk => ?_, ?_⟩
      · have := h1 (k + 1) (by omega)
        rwa [iterate_succ_apply] at this
      · rwa [iterate_succ_apply] at h2

lemma eq_inv_of_one_sub_mul_eq_zero {c v : ℂ} (he : 1 - c * v = 0) : c ≠ 0 ∧ v = c⁻¹ := by
  have hc : c ≠ 0 := by rintro rfl; simp at he
  refine ⟨hc, ?_⟩
  field_simp
  linear_combination -he

/-- If the critical orbit stays below the level, the critical value avoids the stages. -/
lemma stageGood_of_orbit {c : ℂ} {t : ℝ} :
    ∀ n : ℕ, (∀ k < n, ‖(Tantibar c)^[k] c‖ ≤ Real.exp t) → StageGood c t n
  | 0, _ => fun k hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, h => by
    have ih := stageGood_of_orbit n (fun k hk => h k (by omega))
    intro k hk v hv he
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih k hk v hv he
    · obtain ⟨hc, rfl⟩ := eq_inv_of_one_sub_mul_eq_zero he
      have hm := ((mem_stage_iff ih (inv_ne_zero hc)).mp hv).2
      rw [inv_inv] at hm
      linarith [h k (by omega)]

/-! ### A nonzero point with bounded orbit -/

lemma tantibar_tantibar (c w : ℂ) : Tantibar c (Tantibar c w) = (w ^ 2 + conj c) ^ 2 + c := by
  simp [Tantibar, map_add, map_pow]

lemma exists_fixed_ne_zero (c : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ Tantibar c (Tantibar c w) = w := by
  open Polynomial in
  by_cases h0 : conj c ^ 2 + c = 0
  · let Q : ℂ[X] := X ^ 3 + C (2 * conj c) * X - 1
    have hdeg : 0 < degree Q := by
      have : degree Q = 3 := by simp only [Q]; compute_degree!
      rw [this]; norm_num
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg
    simp only [Q, IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    refine ⟨w, hw0, ?_⟩
    rw [tantibar_tantibar]
    linear_combination w * hw + h0
  · let P : ℂ[X] := X ^ 4 + C (2 * conj c) * X ^ 2 - X + C (conj c ^ 2 + c)
    have hdeg : 0 < degree P := by
      have : degree P = 4 := by simp only [P]; compute_degree!
      rw [this]; norm_num
    obtain ⟨w, hw⟩ := Complex.exists_root hdeg
    simp only [P, IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_C] at hw
    have hw0 : w ≠ 0 := by rintro rfl; apply h0; simpa using hw
    refine ⟨w, hw0, ?_⟩
    rw [tantibar_tantibar]
    linear_combination hw

lemma exists_ne_zero_green_eq_zero (c : ℂ) : ∃ w : ℂ, w ≠ 0 ∧ green c w = 0 := by
  obtain ⟨w, hw0, hw⟩ := exists_fixed_ne_zero c
  refine ⟨w, hw0, (green_eq_zero_iff c w).mpr ⟨max ‖w‖ ‖Tantibar c w‖, fun n => ?_⟩⟩
  have key : ∀ m : ℕ, (Tantibar c)^[2 * m] w = w := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by ring, iterate_add_apply, ih]
      simpa using hw
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, key]; exact le_max_left _ _
  · rw [add_comm, iterate_add_apply, key]; simpa using le_max_right _ _

/-! ### Escaping estimates -/

lemma not_bounded_of_escR_le {c v : ℂ} (hv : escR c ≤ ‖v‖) :
    ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] v‖ ≤ M := by
  rintro ⟨M, hM⟩
  have h2 : 2 ≤ ‖v‖ := (two_le_escR c).trans hv
  have key : ∀ n : ℕ, (3 / 2 : ℝ) ^ n * ‖v‖ ≤ ‖(Tantibar c)^[n] v‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      have hn := escR_le_iterate hv n
      have hn2 : 2 ≤ ‖(Tantibar c)^[n] v‖ := (two_le_escR c).trans hn
      have := norm_tantibar_ge_of_escR_le hn
      rw [pow_succ]
      nlinarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (M / ‖v‖) (by norm_num : (1 : ℝ) < 3 / 2)
  have hv0 : 0 < ‖v‖ := by linarith
  have := key n
  have := hM n
  rw [div_lt_iff₀ hv0] at hn
  linarith

lemma green_pos_of_escR_le {c v : ℂ} (hv : escR c ≤ ‖v‖) : 0 < green c v :=
  (green_pos_iff c v).mpr (not_bounded_of_escR_le hv)

lemma log_norm_le_green_add_one {c v : ℂ} (hv : escR c ≤ ‖v‖) :
    Real.log ‖v‖ ≤ green c v + 1 := by
  have := abs_green_sub_log_le hv
  rw [abs_le] at this
  linarith [this.1]

lemma green_le_of_norm_lt {c v : ℂ} (hv : ‖v‖ < escR c) :
    green c v ≤ Real.log (escR c) + greenConst c := by
  have h := abs_green_sub_greenApprox_le c v 0
  have h0 := greenApprox_le_of_lt (n := 0) (by simpa using hv)
  simp only [pow_zero, div_one] at h h0
  rw [abs_le] at h
  linarith [h.2]

lemma green_param_orbit (c : ℂ) (k : ℕ) :
    green c ((Tantibar c)^[k] c) = 2 ^ (k + 1) * green c 0 := by
  have : (Tantibar c)^[k] c = (Tantibar c)^[k + 1] 0 := by
    rw [iterate_succ_apply]; simp [Tantibar]
  rw [this, green_iterate]

/-! ### Levels -/

/-- The base level. -/
noncomputable def T0 (c : ℂ) : ℝ := Real.log (escR c) + greenConst c + 2

lemma log_escR_le_T0 (c : ℂ) : Real.log (escR c) ≤ T0 c := by
  unfold T0; linarith [greenConst_pos c]

/-- The level used for the `n`-th stage. -/
noncomputable def tlev (c : ℂ) (n : ℕ) : ℝ := max (T0 c) (2 ^ n * green c 0 + 1)

lemma T0_le_tlev (c : ℂ) (n : ℕ) : T0 c ≤ tlev c n := le_max_left _ _

lemma escR_le_exp_of_T0_le {c : ℂ} {t : ℝ} (ht : T0 c ≤ t) : escR c ≤ Real.exp t := by
  have := log_escR_le_T0 c
  rw [← Real.exp_log (escR_pos c)]
  exact Real.exp_le_exp.mpr (by linarith)

lemma exp_neg_le_rrad_of_T0_le {c : ℂ} {t : ℝ} (ht : T0 c ≤ t) : Real.exp (-t) ≤ rrad c := by
  unfold rrad
  rw [Real.exp_neg]
  exact inv_anti₀ (escR_pos c) (escR_le_exp_of_T0_le ht)

lemma orbit_le_exp_tlev (c : ℂ) (n : ℕ) :
    ∀ k < n, ‖(Tantibar c)^[k] c‖ ≤ Real.exp (tlev c n) := by
  intro k hk
  by_cases hv : escR c ≤ ‖(Tantibar c)^[k] c‖
  · have h1 := log_norm_le_green_add_one hv
    rw [green_param_orbit] at h1
    have hg := green_nonneg c 0
    have h2 : (2 : ℝ) ^ (k + 1) * green c 0 ≤ 2 ^ n * green c 0 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hg
    have hpos : 0 < ‖(Tantibar c)^[k] c‖ := by linarith [escR_pos c]
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by unfold tlev; linarith [le_max_right (T0 c) (2 ^ n * green c 0 + 1)])
  · push Not at hv
    exact hv.le.trans (escR_le_exp_of_T0_le (T0_le_tlev c n))

lemma stageGood_tlev (c : ℂ) (n : ℕ) : StageGood c (tlev c n) n :=
  stageGood_of_orbit n (orbit_le_exp_tlev c n)

/-! ### Stages at a fixed level -/

lemma stage_mono_succ {c : ℂ} {t : ℝ} {k : ℕ} (hg : StageGood c t (k + 1))
    (ht : escR c ≤ Real.exp t) : stage c t k ⊆ stage c t (k + 1) := by
  have hg' : StageGood c t k := fun j hj => hg j (by omega)
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0; exact zero_mem_stage c t (k + 1)
  obtain ⟨h1, h2⟩ := (mem_stage_iff hg' hu0).mp hu
  have hv : escR c ≤ ‖(Tantibar c)^[k] u⁻¹‖ := ht.trans h2.le
  have hv2 : 2 ≤ ‖(Tantibar c)^[k] u⁻¹‖ := (two_le_escR c).trans hv
  have hge := norm_tantibar_ge_of_escR_le hv
  have hnext : Real.exp t < ‖(Tantibar c)^[k + 1] u⁻¹‖ := by
    rw [iterate_succ_apply']; nlinarith
  refine (mem_stage_iff hg hu0).mpr ⟨fun j hj => ?_, hnext⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h1 j hj
  · intro h0; rw [h0, norm_zero] at hnext; linarith [Real.exp_pos t]

lemma stage_escaping {c : ℂ} {t : ℝ} {k : ℕ} (hg : StageGood c t k) (ht : escR c ≤ Real.exp t)
    {u : ℂ} (hu : u ∈ stage c t k) (hu0 : u ≠ 0) : 0 < green c u⁻¹ := by
  obtain ⟨_, h2⟩ := (mem_stage_iff hg hu0).mp hu
  have := green_pos_of_escR_le (ht.trans h2.le)
  rw [green_iterate] at this
  exact pos_of_mul_pos_right this (by positivity)

lemma stage_ne_univ {c : ℂ} {t : ℝ} {k : ℕ} (hg : StageGood c t k) (ht : escR c ≤ Real.exp t) :
    stage c t k ≠ univ := by
  obtain ⟨w, hw0, hw⟩ := exists_ne_zero_green_eq_zero c
  intro he
  have hu : w⁻¹ ∈ stage c t k := he ▸ mem_univ _
  have := stage_escaping hg ht hu (inv_ne_zero hw0)
  rw [inv_inv, hw] at this
  exact lt_irrefl _ this

lemma stage_open_simplyConnected {c : ℂ} {t : ℝ} {n : ℕ} (hg : StageGood c t n)
    (ht : escR c ≤ Real.exp t) :
    ∀ k ≤ n, IsOpen (stage c t k) ∧ IsSimplyConnected (stage c t k) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨isOpen_ball, ?_⟩
    let : ContractibleSpace (ball (0 : ℂ) (Real.exp (-t))) :=
      (convex_ball (0 : ℂ) _).contractibleSpace ⟨0, mem_ball_self (Real.exp_pos _)⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) (Real.exp (-t))))
  | succ k ih =>
    obtain ⟨ho, hs⟩ := ih (by omega)
    have hgk : StageGood c t k := fun j hj => hg j (by omega)
    exact reciprocalPullback_open_simplyConnected ho hs (stage_ne_univ hgk ht)
      (zero_mem_stage c t k) (hg k (by omega))

/-- The reciprocal Böttcher coordinate on every stage below the critical level. -/
theorem exists_rbott_stage {c : ℂ} {t : ℝ} {n : ℕ} (hg : StageGood c t n)
    (ht : T0 c ≤ t) : ∀ k ≤ n, ∃ κ : ℂ → ℂ, RBott c (stage c t k) κ := by
  have hesc := escR_le_exp_of_T0_le ht
  intro k hk
  induction k with
  | zero => exact ⟨_, rbase (exp_neg_le_rrad_of_T0_le ht)⟩
  | succ k ih =>
    obtain ⟨κ, hκ⟩ := ih (by omega)
    have hgk1 : StageGood c t (k + 1) := fun j hj => hg j (by omega)
    obtain ⟨ho, hs⟩ := stage_open_simplyConnected hg hesc (k + 1) hk
    obtain ⟨κ', hκ', _⟩ := hκ.extend (hg k (by omega)) hs ho (stage_mono_succ hgk1 hesc)
    exact ⟨κ', hκ'⟩

/-! ### The whole domain -/

/-- The reciprocal domain `{0} ∪ {u ≠ 0 | green c 0 < green c u⁻¹}`. -/
def rdom (c : ℂ) : Set ℂ := {u | u = 0 ∨ (u ≠ 0 ∧ green c 0 < green c u⁻¹)}

lemma stage_tlev_subset_rdom (c : ℂ) (n : ℕ) : stage c (tlev c n) n ⊆ rdom c := by
  intro u hu
  by_cases hu0 : u = 0
  · exact Or.inl hu0
  obtain ⟨_, h2⟩ := (mem_stage_iff (stageGood_tlev c n) hu0).mp hu
  have hesc : escR c ≤ ‖(Tantibar c)^[n] u⁻¹‖ :=
    (escR_le_exp_of_T0_le (T0_le_tlev c n)).trans h2.le
  have h1 := log_norm_le_green_add_one hesc
  rw [green_iterate] at h1
  have hpos : 0 < ‖(Tantibar c)^[n] u⁻¹‖ := by linarith [escR_pos c]
  have h3 : tlev c n < Real.log ‖(Tantibar c)^[n] u⁻¹‖ := by
    rw [Real.lt_log_iff_exp_lt hpos]; exact h2
  have h4 : 2 ^ n * green c 0 + 1 ≤ tlev c n := le_max_right _ _
  have h5 : 2 ^ n * green c 0 < 2 ^ n * green c u⁻¹ := by linarith
  exact Or.inr ⟨hu0, lt_of_mul_lt_mul_left h5 (by positivity)⟩

lemma stage_tlev_mono (c : ℂ) (n : ℕ) :
    stage c (tlev c n) n ⊆ stage c (tlev c (n + 1)) (n + 1) := by
  intro u hu
  by_cases hu0 : u = 0
  · subst hu0; exact zero_mem_stage c _ _
  obtain ⟨h1, h2⟩ := (mem_stage_iff (stageGood_tlev c n) hu0).mp hu
  have hesc : escR c ≤ ‖(Tantibar c)^[n] u⁻¹‖ :=
    (escR_le_exp_of_T0_le (T0_le_tlev c n)).trans h2.le
  have hge := norm_tantibar_ge_of_escR_le hesc
  -- `(3/4) exp (2 t) ≥ exp (t')`
  have hlev : tlev c (n + 1) ≤ 2 * tlev c n - 1 / 2 := by
    unfold tlev
    have hT : 2 ≤ T0 c := by unfold T0; linarith [log_escR_nonneg c, greenConst_pos c]
    have hm1 := le_max_left (T0 c) (2 ^ n * green c 0 + 1)
    have hm2 := le_max_right (T0 c) (2 ^ n * green c 0 + 1)
    apply max_le
    · linarith
    · rw [pow_succ]; linarith
  have hexp : Real.exp (tlev c (n + 1)) ≤ 3 / 4 * Real.exp (tlev c n) ^ 2 := by
    calc Real.exp (tlev c (n + 1)) ≤ Real.exp (2 * tlev c n - 1 / 2) := Real.exp_le_exp.mpr hlev
      _ = Real.exp (tlev c n) ^ 2 * Real.exp (-(1 / 2)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
      _ ≤ 3 / 4 * Real.exp (tlev c n) ^ 2 := by
          have h1' : Real.exp (-(1 / 2)) ≤ 3 / 4 := by
            have := Real.add_one_le_exp (1 / 2 : ℝ)
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          nlinarith [Real.exp_pos (tlev c n), sq_nonneg (Real.exp (tlev c n))]
  have hnext : Real.exp (tlev c (n + 1)) < ‖(Tantibar c)^[n + 1] u⁻¹‖ := by
    rw [iterate_succ_apply']
    have : Real.exp (tlev c n) ^ 2 < ‖(Tantibar c)^[n] u⁻¹‖ ^ 2 := by
      have := Real.exp_pos (tlev c n)
      nlinarith
    linarith
  refine (mem_stage_iff (stageGood_tlev c (n + 1)) hu0).mpr ⟨fun j hj => ?_, hnext⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
  · exact h1 j hj
  · rw [hj]; intro h0; rw [h0, norm_zero] at hnext; linarith [Real.exp_pos (tlev c (n + 1))]

lemma stage_tlev_monotone (c : ℂ) : Monotone (fun n => stage c (tlev c n) n) :=
  monotone_nat_of_le_succ (stage_tlev_mono c)

lemma rdom_subset_iUnion (c : ℂ) : rdom c ⊆ ⋃ n, stage c (tlev c n) n := by
  intro u hu
  rcases hu with rfl | ⟨hu0, hgt⟩
  · exact mem_iUnion.mpr ⟨0, zero_mem_stage c _ 0⟩
  have hg0 := green_nonneg c 0
  have hpos : 0 < green c u⁻¹ := by linarith
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (max ((T0 c + 2) / green c u⁻¹) (3 / (green c u⁻¹ - green c 0))) (by norm_num : (1 : ℝ) < 2)
  have hn1 : T0 c + 2 < 2 ^ n * green c u⁻¹ := by
    have := (le_max_left _ _).trans_lt hn
    rwa [div_lt_iff₀ hpos] at this
  have hn2 : 3 < 2 ^ n * (green c u⁻¹ - green c 0) := by
    have := (le_max_right _ _).trans_lt hn
    rwa [div_lt_iff₀ (by linarith)] at this
  refine mem_iUnion.mpr ⟨n, (mem_stage_iff (stageGood_tlev c n) hu0).mpr ⟨fun k hk h0 => ?_, ?_⟩⟩
  · have := green_iterate c u⁻¹ (k + 1)
    rw [h0] at this
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith
  · set v := (Tantibar c)^[n] u⁻¹
    have hgv : green c v = 2 ^ n * green c u⁻¹ := green_iterate c u⁻¹ n
    by_cases hv : escR c ≤ ‖v‖
    · have habs := abs_green_sub_log_le hv
      rw [abs_le] at habs
      have hvpos : 0 < ‖v‖ := by linarith [escR_pos c]
      rw [← Real.exp_log hvpos]
      apply Real.exp_lt_exp.mpr
      unfold tlev
      apply max_lt <;> linarith [habs.2]
    · push Not at hv
      have := green_le_of_norm_lt hv
      unfold T0 at hn1
      linarith

/-- The reciprocal Böttcher coordinate on the whole domain. -/
theorem exists_rbott_rdom (c : ℂ) : ∃ κ : ℂ → ℂ, RBott c (rdom c) κ := by
  have hK : ∀ n, ∃ κ : ℂ → ℂ, RBott c (stage c (tlev c n) n) κ := fun n =>
    exists_rbott_stage (stageGood_tlev c n) (T0_le_tlev c n) n le_rfl
  choose K hK using hK
  have hmono := stage_tlev_monotone c
  -- all the stage coordinates agree with each other
  have hagree : ∀ m n, m ≤ n → EqOn (K n) (K m) (stage c (tlev c m) m) := by
    intro m n hmn
    exact ((hK n).mono (hmono hmn) (hK m).isOpen (hK m).isPreconnected (hK m).zero_mem).eqOn (hK m)
  classical
  let κ : ℂ → ℂ := fun u => if h : ∃ n, u ∈ stage c (tlev c n) n then K (Nat.find h) u else 1
  have hκ : ∀ n, EqOn κ (K n) (stage c (tlev c n) n) := by
    intro n u hu
    have h : ∃ n, u ∈ stage c (tlev c n) n := ⟨n, hu⟩
    have hval : κ u = K (Nat.find h) u := by simp only [κ]; exact dif_pos h
    rw [hval]
    have hm := Nat.find_spec h
    have hle := Nat.find_min' h hu
    exact (hagree _ n hle hm).symm
  have hU : rdom c = ⋃ n, stage c (tlev c n) n :=
    (rdom_subset_iUnion c).antisymm (iUnion_subset (stage_tlev_subset_rdom c))
  have hopen : IsOpen (rdom c) := hU ▸ isOpen_iUnion fun n => (hK n).isOpen
  refine ⟨κ, ⟨hopen, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hU]
    exact isPreconnected_iUnion ⟨0, mem_iInter.mpr fun n => zero_mem_stage c _ n⟩
      (fun n => (hK n).isPreconnected)
  · exact Or.inl rfl
  · intro u hu
    rw [hU] at hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    have hd := (hK n).diff u hn
    have hev : κ =ᶠ[𝓝 u] K n :=
      Filter.eventually_of_mem ((hK n).isOpen.mem_nhds hn) (hκ n)
    exact (hd.differentiableAt ((hK n).isOpen.mem_nhds hn)).congr_of_eventuallyEq hev
      |>.differentiableWithinAt
  · intro u hu
    rw [hU] at hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    rw [hκ n hn]
    exact (hK n).ne_zero u hn
  · intro u hu _
    rw [hU] at hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    -- `reciprocalMap c u` lies in the same stage
    have hr : reciprocalMap c u ∈ stage c (tlev c n) n := by
      rcases n with _ | n
      · exact mem_ball_zero_iff.mpr (lt_of_le_of_lt (reciprocalMap_norm_le
          ((le_of_lt (mem_ball_zero_iff.mp hn)).trans
            (exp_neg_le_rrad_of_T0_le (T0_le_tlev c 0))))
          (mem_ball_zero_iff.mp hn))
      · have hg := stageGood_tlev c (n + 1)
        have hm := (mem_reciprocalPullback (hg n (by omega))).mp hn
        exact stage_mono_succ hg (escR_le_exp_of_T0_le (T0_le_tlev c _)) hm.2
    rw [hκ n hn, hκ n hr]
    exact (hK n).feq u hn hr
  · have h0 := (hK 0).near
    have hev : κ =ᶠ[𝓝 0] K 0 :=
      Filter.eventually_of_mem ((hK 0).isOpen.mem_nhds (zero_mem_stage c _ 0)) (hκ 0)
    exact (hev.and h0).mono fun u h => h.1.trans h.2
  · intro u hu hu0
    rw [hU] at hu
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    rw [hκ n hn]
    exact (hK n).norm u hn hu0

/-- The canonical reciprocal Böttcher coordinate. -/
noncomputable def rkappa (c : ℂ) : ℂ → ℂ := Classical.choose (exists_rbott_rdom c)

theorem rbott_rkappa (c : ℂ) : RBott c (rdom c) (rkappa c) :=
  Classical.choose_spec (exists_rbott_rdom c)

end Submission.Obl.attachment_periodic_access_height
