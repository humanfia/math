/-
Adapted from: here:o040
Finite geometry and the actual matched physical/time profile construction by
sessions x0145 and x0393. Each block records its owned source module.
-/
import Mathlib
import Submission.Lib.BR3DepthProfiles.DepthProfile
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal
import Submission.Lib.BR3DepthProfiles.ProfileCompactness
import Submission.Lib.BR3PacketFinite.CoarseLabels
import Submission.Lib.BR3PacketFinite.InformationRepayment
import Submission.Lib.BR3ScalarExpansion
import Submission.Lib.BR3Transport

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarClock.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

/-- The dyadic level of a real precision depth, fixed once for all tests. -/
noncomputable def parameterDepthLevel (ρ d : ℝ) : ℕ :=
  ⌈d * (Real.log (1 / ρ) / Real.log 2)⌉₊

lemma parameterDepthLevel_mono {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) : parameterDepthLevel ρ a ≤ parameterDepthLevel ρ b := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_right hab (div_nonneg
    (Real.log_nonneg ((one_le_div hρ).mpr hρ1)) (Real.log_nonneg (by norm_num)))

lemma parameterDepthLevel_gap_bound {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    ((parameterDepthLevel ρ b - parameterDepthLevel ρ a : ℕ) : ℝ) ≤
      (b - a) * (Real.log (1 / ρ) / Real.log 2) + 1 := by
  have hell : 0 ≤ Real.log (1 / ρ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
      (Real.log_nonneg (by norm_num))
  have hb : 0 ≤ b := ha.trans hab
  have hceilb := Nat.ceil_lt_add_one (mul_nonneg hb hell)
  have hceila : a * (Real.log (1 / ρ) / Real.log 2) ≤
      (parameterDepthLevel ρ a : ℝ) := Nat.le_ceil _
  rw [Nat.cast_sub (parameterDepthLevel_mono hρ hρ1 hab)]
  change (⌈b * (Real.log (1 / ρ) / Real.log 2)⌉₊ : ℝ) -
      (⌈a * (Real.log (1 / ρ) / Real.log 2)⌉₊ : ℝ) ≤ _
  dsimp only [parameterDepthLevel] at hceila
  linarith

lemma parameterDepthLevel_scale_bound {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (2 : ℝ) ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) ≤
      2 * ρ ^ (-(b - a)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hexp : Real.log 2 * ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) =
      Real.log 2 + Real.log ρ * (-(b - a)) := by
    rw [one_div, Real.log_inv]
    field_simp [hlog2]
    ring
  have heq : (2 : ℝ) ^ ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) =
      2 * ρ ^ (-(b - a)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos hρ, hexp, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  calc
    _ = (2 : ℝ) ^ ((parameterDepthLevel ρ b - parameterDepthLevel ρ a : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (parameterDepthLevel_gap_bound hρ hρ1 ha hab)
    _ = _ := heq

lemma parameterDepthLevel_zero (ρ : ℝ) : parameterDepthLevel ρ 0 = 0 := by
  simp [parameterDepthLevel]

/-- The dyadic mesh is between one half and one times the requested mesh. -/
lemma parameterDepthLevel_precision_comparison {ρ d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) :
    ρ ^ (-d) ≤ (2 : ℝ) ^ parameterDepthLevel ρ d ∧
      (2 : ℝ) ^ parameterDepthLevel ρ d ≤ 2 * ρ ^ (-d) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have heq : (2 : ℝ) ^ (d * (Real.log (1 / ρ) / Real.log 2)) = ρ ^ (-d) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hρ]
    congr 1
    rw [one_div, Real.log_inv]
    field_simp [hlog2]
  constructor
  · rw [← heq, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact Nat.le_ceil _
  · simpa only [parameterDepthLevel_zero, Nat.sub_zero, sub_zero] using
      parameterDepthLevel_scale_bound hρ hρ1 (by norm_num : (0 : ℝ) ≤ 0) hd

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarPrefixes.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

/-- One scalar coordinate in the same exact real-depth dyadic tree. -/
noncomputable def scalarDepthBin (ρ d x : ℝ) : ℤ :=
  ⌊(2 : ℝ) ^ parameterDepthLevel ρ d * x⌋

lemma scalarDepthBin_div {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (x : ℝ) :
    scalarDepthBin ρ b x / ((2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) : ℕ) : ℤ) =
      scalarDepthBin ρ a x := by
  let k := parameterDepthLevel ρ a
  let l := parameterDepthLevel ρ b
  have hkl : k ≤ l := parameterDepthLevel_mono hρ hρ1 hab
  have hp : (2 : ℝ) ^ l = ((2 ^ (l - k) : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.sub_add_cancel hkl]
  change ⌊(2 : ℝ) ^ l * x⌋ / ((2 ^ (l - k) : ℕ) : ℤ) = ⌊(2 : ℝ) ^ k * x⌋
  rw [hp, mul_assoc]
  exact Int.natCast_mul_floor_div_cancel (n := 2 ^ (l - k)) (by positivity) _

lemma scalarDepthBin_nesting {ρ a b x y : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) (h : scalarDepthBin ρ b x = scalarDepthBin ρ b y) :
    scalarDepthBin ρ a x = scalarDepthBin ρ a y := by
  rw [← scalarDepthBin_div hρ hρ1 hab x, ← scalarDepthBin_div hρ hρ1 hab y, h]

lemma scalarDepthBin_children_card_le {α : Type*} (E : Finset α) (f : α → ℝ)
    {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (q : ℤ) :
    ((E.filter (fun ω => scalarDepthBin ρ a (f ω) = q)).image
      (fun ω => scalarDepthBin ρ b (f ω))).card ≤
      2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) := by
  classical
  let N : ℕ := 2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a)
  have hN : 0 < (N : ℤ) := by dsimp only [N]; positivity
  have hsub : (E.filter (fun ω => scalarDepthBin ρ a (f ω) = q)).image
      (fun ω => scalarDepthBin ρ b (f ω)) ⊆ Finset.Ico ((N : ℤ) * q) ((N : ℤ) * q + N) := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    have hdiv : scalarDepthBin ρ b (f ω) / N = q :=
      (scalarDepthBin_div hρ hρ1 hab (f ω)).trans (Finset.mem_filter.mp hω).2
    have hlo := Int.ediv_mul_le (scalarDepthBin ρ b (f ω)) hN.ne'
    have hhi := Int.emod_lt_of_pos (scalarDepthBin ρ b (f ω)) hN
    have hsum := Int.emod_add_mul_ediv (scalarDepthBin ρ b (f ω)) (N : ℤ)
    rw [hdiv] at hlo hsum
    exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
  calc
    _ ≤ (Finset.Ico ((N : ℤ) * q) ((N : ℤ) * q + N)).card := Finset.card_le_card hsub
    _ = N := by simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

/-- Clamping negative depths to level zero preserves the same increment
capacity; no nonnegative-depth assumption is needed in this version. -/
lemma parameterDepthLevel_gap_bound_all {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) :
    ((parameterDepthLevel ρ b - parameterDepthLevel ρ a : ℕ) : ℝ) ≤
      (b - a) * (Real.log (1 / ρ) / Real.log 2) + 1 := by
  have hell : 0 ≤ Real.log (1 / ρ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
      (Real.log_nonneg (by norm_num))
  by_cases ha : 0 ≤ a
  · exact parameterDepthLevel_gap_bound hρ hρ1 ha hab
  have hlevela : parameterDepthLevel ρ a = 0 := by
    apply Nat.ceil_eq_zero.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge ha) hell
  by_cases hb : 0 ≤ b
  · have hh := parameterDepthLevel_gap_bound hρ hρ1 (by norm_num : (0 : ℝ) ≤ 0) hb
    rw [parameterDepthLevel_zero, Nat.sub_zero, sub_zero] at hh
    rw [hlevela, Nat.sub_zero]
    have hcomp : b * (Real.log (1 / ρ) / Real.log 2) ≤
        (b - a) * (Real.log (1 / ρ) / Real.log 2) := by
      exact mul_le_mul_of_nonneg_right (by linarith) hell
    linarith
  · have hlevelb : parameterDepthLevel ρ b = 0 := by
      apply Nat.ceil_eq_zero.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hb) hell
    rw [hlevelb, Nat.zero_sub, Nat.cast_zero]
    have hh : 0 ≤ (b - a) * (Real.log (1 / ρ) / Real.log 2) :=
      mul_nonneg (sub_nonneg.mpr hab) hell
    linarith

lemma scalarDepthBin_log_capacity {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) :
    Real.log ((2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ a) : ℕ) : ℝ) ≤
      (b - a) * Real.log (1 / ρ) + Real.log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ ((b - a) * (Real.log (1 / ρ) / Real.log 2) + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (parameterDepthLevel_gap_bound_all hρ hρ1 hab) hlog.le
    _ = _ := by field_simp [hlog.ne']

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/InterceptCounts.lean (o040, x0145/x0393). -/
/-! Finite retained-fiber counts for Section 5 of the supplied paper. -/

namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

/-- Double counting witness incidences uses only point cells, independently of
how many exact particles supplied those witnesses. -/
lemma sum_card_witnesses {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (B : Finset β) (W : β → Finset α)
    (hW : ∀ b ∈ B, W b ⊆ P) :
    (∑ b ∈ B, (W b).card) = ∑ x ∈ P, (B.filter (fun b => x ∈ W b)).card := by
  classical
  calc
    _ = ∑ b ∈ B, ∑ x ∈ P, if x ∈ W b then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b hb
      have hfilter : P.filter (fun x => x ∈ W b) = W b := by
        ext x
        simp only [Finset.mem_filter]
        exact ⟨fun hx => hx.2, fun hx => ⟨hW b hb hx, hx⟩⟩
      calc
        (W b).card = (P.filter (fun x => x ∈ W b)).card := (congrArg Finset.card hfilter).symm
        _ = _ := by
          rw [← Finset.sum_filter]
          simp
    _ = ∑ x ∈ P, ∑ b ∈ B, if x ∈ W b then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by simp

lemma bounded_overlap_witness_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (B : Finset β) (W : β → Finset α) {m C : ℝ}
    (hW : ∀ b ∈ B, W b ⊆ P) (hrich : ∀ b ∈ B, m ≤ ((W b).card : ℝ))
    (hoverlap : ∀ x ∈ P, ((B.filter (fun b => x ∈ W b)).card : ℝ) ≤ C) :
    m * (B.card : ℝ) ≤ C * (P.card : ℝ) := by
  have hcount : (∑ b ∈ B, ((W b).card : ℝ)) =
      ∑ x ∈ P, ((B.filter (fun b => x ∈ W b)).card : ℝ) := by
    exact_mod_cast sum_card_witnesses P B W hW
  calc
    _ = ∑ b ∈ B, m := by simp [mul_comm]
    _ ≤ ∑ b ∈ B, ((W b).card : ℝ) := Finset.sum_le_sum hrich
    _ = _ := hcount
    _ ≤ ∑ x ∈ P, C := Finset.sum_le_sum hoverlap
    _ = _ := by simp [mul_comm]

/-- The integer bins within a fixed coordinate radius of one bin. -/
def integerGridNeighbors {d : ℕ} (q : Fin d → ℤ) (N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun k => Finset.Icc (q k - (N : ℤ)) (q k + (N : ℤ))

lemma card_integerGridNeighbors {d : ℕ} (q : Fin d → ℤ) (N : ℕ) :
    (integerGridNeighbors q N).card = (2 * N + 1) ^ d := by
  rw [integerGridNeighbors, Fintype.card_piFinset]
  have hcard : ∀ k : Fin d,
      (Finset.Icc (q k - (N : ℤ)) (q k + (N : ℤ))).card = 2 * N + 1 := by
    intro k
    rw [Int.card_Icc]
    have heq : q k + (N : ℤ) + 1 - (q k - N) = ((2 * N + 1 : ℕ) : ℤ) := by omega
    rw [heq, Int.toNat_natCast]
  simp_rw [hcard]
  simp

lemma mem_integerGridNeighbors_of_abs_le {d : ℕ} {b q : Fin d → ℤ} {N : ℕ}
    (h : ∀ k, |b k - q k| ≤ (N : ℤ)) : b ∈ integerGridNeighbors q N := by
  apply Fintype.mem_piFinset.mpr
  intro k
  obtain ⟨h1, h2⟩ := abs_le.mp (h k)
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Rich witnesses with intercepts in bounded enlargements give the exact
retained-intercept support estimate. -/
lemma retained_intercept_witness_count {α : Type*} [DecidableEq α] {d : ℕ}
    (P : Finset α) (B : Finset (Fin d → ℤ)) (W : (Fin d → ℤ) → Finset α)
    (intercept : α → Fin d → ℤ) (N : ℕ) {m : ℝ}
    (hW : ∀ b ∈ B, W b ⊆ P) (hrich : ∀ b ∈ B, m ≤ ((W b).card : ℝ))
    (hclose : ∀ b ∈ B, ∀ x ∈ W b, ∀ k, |b k - intercept x k| ≤ (N : ℤ)) :
    m * (B.card : ℝ) ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) * (P.card : ℝ) := by
  apply bounded_overlap_witness_count P B W hW hrich
  intro x hx
  have hsub : B.filter (fun b => x ∈ W b) ⊆ integerGridNeighbors (intercept x) N := by
    intro b hb
    obtain ⟨hbB, hxW⟩ := Finset.mem_filter.mp hb
    exact mem_integerGridNeighbors_of_abs_le (hclose b hbB x hxW)
  have hh := Finset.card_le_card hsub
  rw [card_integerGridNeighbors] at hh
  exact_mod_cast hh

/-- Distinct retained time children can supply the rich witnesses. No entropy
or cardinality bound for their exact particle labels is required. -/
lemma retained_time_children_intercept_count {α τ : Type*} [DecidableEq α] {d : ℕ}
    (P : Finset α) (B : Finset (Fin d → ℤ))
    (children : (Fin d → ℤ) → Finset τ) (point : (Fin d → ℤ) → τ → α)
    (intercept : α → Fin d → ℤ) (N : ℕ) {m : ℝ}
    (hrich : ∀ b ∈ B, m ≤ ((children b).card : ℝ))
    (hinj : ∀ b ∈ B, Set.InjOn (point b) (children b))
    (hpoint : ∀ b ∈ B, ∀ k ∈ children b, point b k ∈ P)
    (hclose : ∀ b ∈ B, ∀ k ∈ children b, ∀ l,
      |b l - intercept (point b k) l| ≤ (N : ℤ)) :
    m * (B.card : ℝ) ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) * (P.card : ℝ) := by
  classical
  apply retained_intercept_witness_count P B
    (fun b => (children b).image (point b)) intercept N
  · intro b hb x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hpoint b hb k hk
  · intro b hb
    rw [Finset.card_image_of_injOn (hinj b hb)]
    exact hrich b hb
  · intro b hb x hx l
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    exact hclose b hb k hk l

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/GridInformation.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open scoped BigOperators Classical

/-- Finite output labels whose decoded grid vectors lie in a fixed
neighborhood of a decoded coarse label. -/
noncomputable def gridLabelList {S T : Type*} [Fintype S] {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ) (N : ℕ) (y : T) : Finset S :=
  Finset.univ.filter (fun x => ∀ k, |decodeX x k - decodeY y k| ≤ (N : ℤ))

lemma card_gridLabelList_le {S T : Type*} [Fintype S] {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ) (y : T) :
    (gridLabelList decodeX decodeY N y).card ≤ (2 * N + 1) ^ d := by
  have hsub : (gridLabelList decodeX decodeY N y).image decodeX ⊆
      integerGridNeighbors (decodeY y) N := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact mem_integerGridNeighbors_of_abs_le (Finset.mem_filter.mp hx).2
  calc
    _ = ((gridLabelList decodeX decodeY N y).image decodeX).card :=
      (Finset.card_image_of_injective _ hX).symm
    _ ≤ (integerGridNeighbors (decodeY y) N).card := Finset.card_le_card hsub
    _ = _ := card_integerGridNeighbors _ _

section FiniteObservations

variable {Ω S T I J : Type*}
  [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Bounded geometric ambiguity gives an entropy error on the actual law,
including when the geometry is asserted only almost everywhere. -/
lemma conditional_le_grid_ambiguity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    Submission.Lib.BR3PacketFinite.Information.conditional μ X Y ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  apply Submission.Lib.BR3PacketFinite.Information.conditional_le_log_of_ae_lists μ X Y
    (gridLabelList decodeX decodeY N) (by positivity)
  · filter_upwards [hclose] with ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩
  · exact card_gridLabelList_le decodeX decodeY hX N

lemma entropy_difference_le_grid_ambiguity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    Submission.Lib.BR3PacketFinite.Information.entropy μ X -
      Submission.Lib.BR3PacketFinite.Information.entropy μ Y ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have hc := conditional_le_grid_ambiguity μ X Y decodeX decodeY hX N hclose
  have hn := Submission.Lib.BR3PacketFinite.Information.conditional_nonneg μ
    (Measurable.of_discrete : Measurable Y) (Measurable.of_discrete : Measurable X)
  rw [Submission.Lib.BR3PacketFinite.Information.conditional,
    ← Submission.Lib.BR3PacketFinite.Information.entropy_swap μ
      (Measurable.of_discrete : Measurable X) (Measurable.of_discrete : Measurable Y)] at hn
  unfold Submission.Lib.BR3PacketFinite.Information.conditional at hc
  linarith

/-- A geometric observation replacement costs the same fixed logarithmic
amount in conditional information, under any further finite conditioning. -/
lemma information_difference_le_grid_ambiguity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    Submission.Lib.BR3PacketFinite.Information.information μ particle X Z -
      Submission.Lib.BR3PacketFinite.Information.information μ particle Y Z ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have hcomp := Submission.Lib.BR3PacketFinite.Information.information_comparison μ
    (Measurable.of_discrete : Measurable particle) (Measurable.of_discrete : Measurable X)
    (Measurable.of_discrete : Measurable Y) (Measurable.of_discrete : Measurable Z)
  exact hcomp.trans (conditional_le_grid_ambiguity μ X (fun ω => (Y ω, Z ω))
    decodeX (fun y : T × J => decodeY y.1) hX N hclose)

lemma abs_information_difference_le_grid_ambiguity [Nonempty T]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) (X : Ω → S) (Y : Ω → T) {d : ℕ}
    (decodeX : S → Fin d → ℤ) (decodeY : T → Fin d → ℤ)
    (hX : Function.Injective decodeX) (hY : Function.Injective decodeY) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |decodeX (X ω) k - decodeY (Y ω) k| ≤ (N : ℤ)) :
    |Submission.Lib.BR3PacketFinite.Information.information μ particle X Z -
      Submission.Lib.BR3PacketFinite.Information.information μ particle Y Z| ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have h1 := information_difference_le_grid_ambiguity μ particle Z X Y decodeX decodeY hX N hclose
  have hreverse : ∀ᵐ ω ∂μ, ∀ k, |decodeY (Y ω) k - decodeX (X ω) k| ≤ (N : ℤ) := by
    filter_upwards [hclose] with ω hω k
    simpa only [abs_sub_comm] using hω k
  have h2 := information_difference_le_grid_ambiguity μ particle Z Y X decodeY decodeX hY N hreverse
  rw [abs_le]
  exact ⟨by linarith, h1⟩

end FiniteObservations

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ComplexGrid.lean (o040, x0145/x0393). -/
/-! Isotropic particle cells for the finite normalization of transport tables. -/

namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

/-- The two integer coordinates of the isotropic square containing `z`. -/
noncomputable def complexCell (s : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / s⌋, ⌊z.im / s⌋)

/-- The lower corner of an isotropic square. -/
noncomputable def complexCellCenter (s : ℝ) (q : ℤ × ℤ) : ℂ :=
  ⟨s * q.1, s * q.2⟩

/-- The cell-normalized particle always lies in the fixed complex disk of
radius two, without any assumption on the original domain bound. -/
lemma norm_complexCell_normalize_le_two {s : ℝ} (hs : 0 < s) (z : ℂ) :
    ‖s⁻¹ • (z - complexCellCenter s (complexCell s z))‖ ≤ 2 := by
  have hre : (s⁻¹ • (z - complexCellCenter s (complexCell s z))).re =
      Int.fract (z.re / s) := by
    simp only [complexCell, complexCellCenter, Complex.smul_re, Complex.sub_re,
      smul_eq_mul, Int.fract]
    field_simp [hs.ne']
  have him : (s⁻¹ • (z - complexCellCenter s (complexCell s z))).im =
      Int.fract (z.im / s) := by
    simp only [complexCell, complexCellCenter, Complex.smul_im, Complex.sub_im,
      smul_eq_mul, Int.fract]
    field_simp [hs.ne']
  have hh := Complex.norm_le_abs_re_add_abs_im
    (s⁻¹ • (z - complexCellCenter s (complexCell s z)))
  rw [hre, him, abs_of_nonneg (Int.fract_nonneg _),
    abs_of_nonneg (Int.fract_nonneg _)] at hh
  linarith [Int.fract_lt_one (z.re / s), Int.fract_lt_one (z.im / s)]

/-- Integer floor preserves an integer-radius interval. -/
lemma floor_mem_integer_neighbors {x y : ℝ} (N : ℕ) (h : |x - y| ≤ N) :
    ⌊x⌋ ∈ Finset.Icc (⌊y⌋ - (N : ℤ)) (⌊y⌋ + (N : ℤ)) := by
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have hh : y - (N : ℝ) ≤ x := by linarith [(abs_le.mp h).1]
    simpa only [Int.floor_sub_natCast] using Int.floor_mono hh
  · have hh : x ≤ y + (N : ℝ) := by linarith [(abs_le.mp h).2]
    simpa only [Int.floor_add_natCast] using Int.floor_mono hh

/-- A fixed finite neighborhood of an isotropic grid square. -/
def complexCellNeighbors (q : ℤ × ℤ) (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (q.1 - (N : ℤ)) (q.1 + (N : ℤ)) ×ˢ
    Finset.Icc (q.2 - (N : ℤ)) (q.2 + (N : ℤ))

lemma card_complexCellNeighbors (q : ℤ × ℤ) (N : ℕ) :
    (complexCellNeighbors q N).card = (2 * N + 1) ^ 2 := by
  simp only [complexCellNeighbors, Finset.card_product, Int.card_Icc]
  have h1 : q.1 + (N : ℤ) + 1 - (q.1 - N) = ((2 * N + 1 : ℕ) : ℤ) := by omega
  have h2 : q.2 + (N : ℤ) + 1 - (q.2 - N) = ((2 * N + 1 : ℕ) : ℤ) := by omega
  rw [h1, h2]
  simp only [Int.toNat_natCast, pow_two]

/-- Euclidean closeness bounds both integer coordinates of the grid cell. -/
lemma complexCell_mem_neighbors {s : ℝ} (hs : 0 < s) {z w : ℂ} (N : ℕ)
    (hz : ‖z - w‖ ≤ N * s) :
    complexCell s z ∈ complexCellNeighbors (complexCell s w) N := by
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · apply floor_mem_integer_neighbors
    rw [← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    exact (Complex.abs_re_le_norm (z - w)).trans hz
  · apply floor_mem_integer_neighbors
    rw [← sub_div, abs_div, abs_of_pos hs]
    apply (div_le_iff₀ hs).mpr
    exact (Complex.abs_im_le_norm (z - w)).trans hz

/-- An isotropic rectangle in any unit complex frame lies in a disk of twice
its coordinate radius. -/
lemma norm_le_two_mul_of_frame_bounds {z r : ℂ} {s : ℝ} (hr : ‖r‖ = 1)
    (hre : |(z * r).re| ≤ s) (him : |(z * r).im| ≤ s) : ‖z‖ ≤ 2 * s := by
  have hnorm : ‖z * r‖ = ‖z‖ := by rw [norm_mul, hr, mul_one]
  calc
    ‖z‖ = ‖z * r‖ := hnorm.symm
    _ ≤ |(z * r).re| + |(z * r).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ s + s := add_le_add hre him
    _ = 2 * s := by ring

/-- The particle cells meeting one target column have bounded cardinality,
uniformly in scale, orientation, and the original particle alphabet. -/
lemma target_particle_cells_card_le {ι : Type*} (P : Finset ι)
    (V A : ι → ℂ) (z w r : ℂ) {s c : ℝ} (hs : 0 < s)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hr : ‖r‖ = 1)
    (hcompat : ∀ i ∈ P,
      |((V i - z) * r).re| ≤ s ∧ |((V i - z) * r).im| ≤ s ∧
      |((A i + c • V i - w) * r).re| ≤ s ∧
      |((A i + c • V i - w) * r).im| ≤ s) :
    (P.image (fun i => (complexCell s (V i), complexCell s (A i)))).card ≤ 2025 := by
  classical
  let S : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    complexCellNeighbors (complexCell s z) 2 ×ˢ
      complexCellNeighbors (complexCell s (w - c • z)) 4
  have hsub : P.image (fun i => (complexCell s (V i), complexCell s (A i))) ⊆ S := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hv1, hv2, hx1, hx2⟩ := hcompat i hi
    have hv : ‖V i - z‖ ≤ 2 * s := norm_le_two_mul_of_frame_bounds hr hv1 hv2
    have hx : ‖A i + c • V i - w‖ ≤ 2 * s := norm_le_two_mul_of_frame_bounds hr hx1 hx2
    have ha : ‖A i - (w - c • z)‖ ≤ 4 * s := by
      have hid : A i - (w - c • z) = (A i + c • V i - w) - c • (V i - z) := by
        simp only [Algebra.smul_def]
        ring
      rw [hid]
      calc
        _ ≤ ‖A i + c • V i - w‖ + ‖c • (V i - z)‖ := norm_sub_le _ _
        _ = ‖A i + c • V i - w‖ + c * ‖V i - z‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
        _ ≤ 2 * s + 2 * s := add_le_add hx (by
          calc
            c * ‖V i - z‖ ≤ ‖V i - z‖ := mul_le_of_le_one_left (norm_nonneg _) hc.2
            _ ≤ 2 * s := hv)
        _ = _ := by ring
    exact Finset.mem_product.mpr ⟨complexCell_mem_neighbors hs 2 hv,
      complexCell_mem_neighbors hs 4 ha⟩
  calc
    _ ≤ S.card := Finset.card_le_card hsub
    _ = 2025 := by
      simp only [S, Finset.card_product, card_complexCellNeighbors]
      norm_num

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/LineGrid.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

/-- The physical space-time cell, including its time coordinate. -/
noncomputable def physicalPointCell {d : ℕ} (ρ c : ℝ) (x : Fin d → ℝ) :
    ℤ × (Fin d → ℤ) := (⌊c / ρ⌋, fun k => ⌊x k / ρ⌋)

/-- Intercepts of the lower grid representatives; the physical mesh cancels. -/
noncomputable def pointCellIntercept {d : ℕ} (v : Fin d → ℝ)
    (q : ℤ × (Fin d → ℤ)) (k : Fin d) : ℤ :=
  ⌊(q.2 k : ℝ) - v k * (q.1 : ℝ)⌋

lemma line_intercept_error {ρ T S R c x A u v : ℝ} (hρ : 0 < ρ)
    (hc : |c| ≤ T) (hslope : |u - v| ≤ S * ρ)
    (hline : |x - (A + c * u)| ≤ R * ρ) :
    |(x - c * v) / ρ - A / ρ| ≤ R + T * S := by
  have hT : 0 ≤ T := (abs_nonneg c).trans hc
  have hmul : |c * (u - v)| ≤ T * (S * ρ) := by
    rw [abs_mul]
    exact mul_le_mul hc hslope (abs_nonneg _) hT
  have hraw : |x - c * v - A| ≤ (R + T * S) * ρ := by
    calc
      _ = |(x - (A + c * u)) + c * (u - v)| := congrArg abs (by ring)
      _ ≤ |x - (A + c * u)| + |c * (u - v)| := abs_add_le _ _
      _ ≤ R * ρ + T * (S * ρ) := add_le_add hline hmul
      _ = _ := by ring
  rw [← sub_div, abs_div, abs_of_pos hρ]
  exact (div_le_iff₀ hρ).mpr hraw

/-- Rounding both coordinates costs at most `1+V` in intercept-cell units. -/
lemma rounded_line_intercept_error {ρ T S V R c x A u v : ℝ} (hρ : 0 < ρ)
    (hc : |c| ≤ T) (hv : |v| ≤ V) (hslope : |u - v| ≤ S * ρ)
    (hline : |x - (A + c * u)| ≤ R * ρ) :
    |((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - A / ρ| ≤
      R + T * S + 1 + V := by
  have hx : |ρ * (⌊x / ρ⌋ : ℝ) - x| ≤ ρ := by
    simpa only [Real.dist_eq, abs_sub_comm] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hρ x
  have ht : |c - ρ * (⌊c / ρ⌋ : ℝ)| ≤ ρ := by
    simpa only [Real.dist_eq] using
      Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hρ c
  have hT : 0 ≤ T := (abs_nonneg c).trans hc
  have hV : 0 ≤ V := (abs_nonneg v).trans hv
  have hmul : |c * (u - v)| ≤ T * (S * ρ) := by
    rw [abs_mul]
    exact mul_le_mul hc hslope (abs_nonneg _) hT
  have hround : |v * (c - ρ * (⌊c / ρ⌋ : ℝ))| ≤ V * ρ := by
    rw [abs_mul]
    exact mul_le_mul hv ht (abs_nonneg _) hV
  have hraw : |ρ * (⌊x / ρ⌋ : ℝ) - v * (ρ * (⌊c / ρ⌋ : ℝ)) - A| ≤
      (R + T * S + 1 + V) * ρ := by
    calc
      _ = |(ρ * (⌊x / ρ⌋ : ℝ) - x) + (x - (A + c * u)) +
          c * (u - v) + v * (c - ρ * (⌊c / ρ⌋ : ℝ))| := congrArg abs (by ring)
      _ ≤ |(ρ * (⌊x / ρ⌋ : ℝ) - x) + (x - (A + c * u)) + c * (u - v)| +
          |v * (c - ρ * (⌊c / ρ⌋ : ℝ))| := abs_add_le _ _
      _ ≤ (|ρ * (⌊x / ρ⌋ : ℝ) - x| + |x - (A + c * u)| + |c * (u - v)|) +
          |v * (c - ρ * (⌊c / ρ⌋ : ℝ))| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (ρ + R * ρ + T * (S * ρ)) + V * ρ := by
        gcongr
      _ = _ := by ring
  have heq : ((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - A / ρ =
      (ρ * (⌊x / ρ⌋ : ℝ) - v * (ρ * (⌊c / ρ⌋ : ℝ)) - A) / ρ := by
    field_simp
  rw [heq, abs_div, abs_of_pos hρ]
  exact (div_le_iff₀ hρ).mpr hraw

/-- A retained child and a witnessing incidence on the same approximate line
have uniformly close intercept bins. -/
lemma retained_line_intercept_bins_close {ρ T S V R c c₀ x x₀ A u v : ℝ}
    (hρ : 0 < ρ) (hc : |c| ≤ T) (hc₀ : |c₀| ≤ T) (hv : |v| ≤ V)
    (hslope : |u - v| ≤ S * ρ)
    (hline : |x - (A + c * u)| ≤ R * ρ)
    (hline₀ : |x₀ - (A + c₀ * u)| ≤ R * ρ)
    (N : ℕ) (hN : 2 * R + 2 * T * S + 1 + V ≤ (N : ℝ)) :
    |⌊(x₀ - c₀ * v) / ρ⌋ - ⌊(⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)⌋| ≤ (N : ℤ) := by
  have hchild := rounded_line_intercept_error hρ hc hv hslope hline
  have hanchor := line_intercept_error hρ hc₀ hslope hline₀
  have hclose : |((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - (x₀ - c₀ * v) / ρ| ≤
      (N : ℝ) := by
    calc
      _ ≤ |((⌊x / ρ⌋ : ℝ) - v * (⌊c / ρ⌋ : ℝ)) - A / ρ| +
          |A / ρ - (x₀ - c₀ * v) / ρ| := abs_sub_le _ _ _
      _ ≤ (R + T * S + 1 + V) + (R + T * S) :=
        add_le_add hchild (by simpa only [abs_sub_comm] using hanchor)
      _ ≤ _ := by linarith
  have hh := Finset.mem_Icc.mp (floor_mem_integer_neighbors N hclose)
  rw [abs_le]
  constructor <;> omega

/-- The retained-fiber intercept count with all physical-grid rounding and
slope-error hypotheses exposed. Distinct time children supply distinct point
cells even when exact particle labels have arbitrarily large multiplicity. -/
lemma retained_physical_line_intercept_count {d : ℕ} {ρ T S V R m : ℝ}
    (hρ : 0 < ρ) (v : Fin d → ℝ) (hv : ∀ k, |v k| ≤ V)
    (P : Finset (ℤ × (Fin d → ℤ))) (B : Finset (Fin d → ℤ))
    (children : (Fin d → ℤ) → Finset ℤ)
    (u A x₀ : (Fin d → ℤ) → Fin d → ℝ) (c₀ : (Fin d → ℤ) → ℝ)
    (time : (Fin d → ℤ) → ℤ → ℝ) (position : (Fin d → ℤ) → ℤ → Fin d → ℝ)
    (N : ℕ) (hN : 2 * R + 2 * T * S + 1 + V ≤ (N : ℝ))
    (hrich : ∀ b ∈ B, m ≤ ((children b).card : ℝ))
    (hslope : ∀ b ∈ B, ∀ k, |u b k - v k| ≤ S * ρ)
    (hanchor_time : ∀ b ∈ B, |c₀ b| ≤ T)
    (hanchor_line : ∀ b ∈ B, ∀ k, |x₀ b k - (A b k + c₀ b * u b k)| ≤ R * ρ)
    (hanchor_bin : ∀ b ∈ B, ∀ k, b k = ⌊(x₀ b k - c₀ b * v k) / ρ⌋)
    (htime_bin : ∀ b ∈ B, ∀ t ∈ children b, ⌊time b t / ρ⌋ = t)
    (hchild_time : ∀ b ∈ B, ∀ t ∈ children b, |time b t| ≤ T)
    (hchild_line : ∀ b ∈ B, ∀ t ∈ children b, ∀ k,
      |position b t k - (A b k + time b t * u b k)| ≤ R * ρ)
    (hpoint : ∀ b ∈ B, ∀ t ∈ children b,
      physicalPointCell ρ (time b t) (position b t) ∈ P) :
    m * (B.card : ℝ) ≤ (((2 * N + 1) ^ d : ℕ) : ℝ) * (P.card : ℝ) := by
  classical
  apply retained_time_children_intercept_count P B children
    (fun b t => physicalPointCell ρ (time b t) (position b t)) (pointCellIntercept v) N hrich
  · intro b hb t ht t' ht' heq
    have hh := congrArg Prod.fst heq
    simpa only [physicalPointCell, htime_bin b hb t ht, htime_bin b hb t' ht'] using hh
  · exact hpoint
  · intro b hb t ht k
    rw [hanchor_bin b hb k]
    exact retained_line_intercept_bins_close hρ (hchild_time b hb t ht)
      (hanchor_time b hb) (hv k) (hslope b hb k) (hchild_line b hb t ht k)
      (hanchor_line b hb k) N hN

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ShearGrid.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

/-- The canonical two-parameter affine-block shear of Section 7, with a
single common origin in all four coordinates. -/
def blockShear (c r : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0, p 1 + c * p 0, p 2 + r * p 0,
    p 3 + c * p 2 + r * p 1 + c * r * p 0]

lemma blockShear_zero (p : Fin 4 → ℝ) : blockShear 0 0 p = p := by
  ext k
  fin_cases k <;> simp [blockShear]

lemma blockShear_comp (c₀ r₀ c₁ r₁ : ℝ) (p : Fin 4 → ℝ) :
    blockShear c₁ r₁ (blockShear c₀ r₀ p) = blockShear (c₀ + c₁) (r₀ + r₁) p := by
  ext k
  fin_cases k <;> simp [blockShear] <;> ring

lemma blockShear_frame_change (c₀ r₀ c₁ r₁ : ℝ) (p : Fin 4 → ℝ) :
    blockShear (c₁ - c₀) (r₁ - r₀) (blockShear c₀ r₀ p) = blockShear c₁ r₁ p := by
  rw [blockShear_comp]
  congr 1 <;> ring

lemma blockShear_inverse (c r : ℝ) (p : Fin 4 → ℝ) :
    blockShear (-c) (-r) (blockShear c r p) = p := by
  simpa only [add_neg_cancel] using (blockShear_comp c r (-c) (-r) p).trans
    (by simp only [add_neg_cancel, blockShear_zero])

lemma blockShear_injective (c r : ℝ) : Function.Injective (blockShear c r) := by
  intro p q hpq
  have hh := congrArg (blockShear (-c) (-r)) hpq
  simpa only [blockShear_inverse] using hh

lemma blockShear_sub (c r : ℝ) (p q : Fin 4 → ℝ) :
    blockShear c r (p - q) = blockShear c r p - blockShear c r q := by
  ext k
  fin_cases k <;> simp [blockShear] <;> ring

/-- Explicit coordinate bounds avoid any choice of a Euclidean operator norm. -/
lemma blockShear_coordinate_bound {c r C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hc : |c| ≤ C) (hr : |r| ≤ C) (p : Fin 4 → ℝ)
    (hp : ∀ k, |p k| ≤ δ) : ∀ k, |blockShear c r p k| ≤ (1 + C) ^ 2 * δ := by
  have hmul (a : ℝ) (ha : |a| ≤ C) (k : Fin 4) : |a * p k| ≤ C * δ := by
    rw [abs_mul]
    exact mul_le_mul ha (hp k) (abs_nonneg _) hC
  have hcr : |c * r * p 0| ≤ C * C * δ := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hc hr (abs_nonneg _) hC) (hp 0)
      (abs_nonneg _) (mul_nonneg hC hC)
  intro k
  fin_cases k
  · change |p 0| ≤ (1 + C) ^ 2 * δ
    exact (hp 0).trans (by nlinarith [mul_nonneg (sq_nonneg C) hδ, mul_nonneg hC hδ])
  · change |p 1 + c * p 0| ≤ (1 + C) ^ 2 * δ
    calc
      _ ≤ |p 1| + |c * p 0| := abs_add_le _ _
      _ ≤ δ + C * δ := add_le_add (hp 1) (hmul c hc 0)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) hδ, mul_nonneg hC hδ]
  · change |p 2 + r * p 0| ≤ (1 + C) ^ 2 * δ
    calc
      _ ≤ |p 2| + |r * p 0| := abs_add_le _ _
      _ ≤ δ + C * δ := add_le_add (hp 2) (hmul r hr 0)
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg C) hδ, mul_nonneg hC hδ]
  · change |p 3 + c * p 2 + r * p 1 + c * r * p 0| ≤ (1 + C) ^ 2 * δ
    calc
      _ ≤ |p 3 + c * p 2 + r * p 1| + |c * r * p 0| := abs_add_le _ _
      _ ≤ (|p 3| + |c * p 2| + |r * p 1|) + |c * r * p 0| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δ + C * δ + C * δ) + C * C * δ := by
        gcongr
        · exact hp 3
        · exact hmul c hc 2
        · exact hmul r hr 1
      _ = _ := by ring

lemma blockShear_coordinate_lipschitz {c r C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hc : |c| ≤ C) (hr : |r| ≤ C) (p q : Fin 4 → ℝ)
    (hpq : ∀ k, |p k - q k| ≤ δ) :
    ∀ k, |blockShear c r p k - blockShear c r q k| ≤ (1 + C) ^ 2 * δ := by
  have hh := blockShear_coordinate_bound hC hδ hc hr (p - q) hpq
  rw [blockShear_sub] at hh
  exact hh

/-- Lower representatives on a common scalar mesh. -/
noncomputable def blockGridIndex (ρ : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun k => ⌊p k / ρ⌋

noncomputable def blockGridPoint (ρ : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => ρ * (blockGridIndex ρ p k : ℝ)

lemma blockGridPoint_error {ρ : ℝ} (hρ : 0 < ρ) (p : Fin 4 → ℝ) (k : Fin 4) :
    |p k - blockGridPoint ρ p k| ≤ ρ := by
  exact Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hρ (p k)

/-- Canonical bins from the same rounded pre-label point and bins from the
physical shear differ by a uniformly bounded integer radius. -/
lemma blockShear_rounding_bins_close {ρ c r C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hc : |c| ≤ C) (hr : |r| ≤ C) (N : ℕ) (hN : (1 + C) ^ 2 ≤ (N : ℝ))
    (p : Fin 4 → ℝ) (k : Fin 4) :
    |blockGridIndex ρ (blockShear c r p) k -
      blockGridIndex ρ (blockShear c r (blockGridPoint ρ p)) k| ≤ (N : ℤ) := by
  have hcoord := blockShear_coordinate_lipschitz hC hρ.le hc hr p
    (blockGridPoint ρ p) (blockGridPoint_error hρ p) k
  have hreal : |blockShear c r p k / ρ -
      blockShear c r (blockGridPoint ρ p) k / ρ| ≤ (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact (div_le_iff₀ hρ).mpr (hcoord.trans (mul_le_mul_of_nonneg_right hN hρ.le))
  have hh := Finset.mem_Icc.mp (floor_mem_integer_neighbors N hreal)
  change |⌊blockShear c r p k / ρ⌋ -
    ⌊blockShear c r (blockGridPoint ρ p) k / ρ⌋| ≤ (N : ℤ)
  rw [abs_le]
  constructor <;> omega

/-- Coordinatewise bounded ambiguity costs a fixed grid-neighborhood factor
on every finite retained subset. -/
lemma grid_image_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (N : ℕ)
    (hclose : ∀ x ∈ E, ∀ k, |f x k - g x k| ≤ (N : ℤ)) :
    (E.image f).card ≤ (2 * N + 1) ^ d * (E.image g).card := by
  classical
  have hsub : E.image f ⊆ (E.image g).biUnion (fun q => integerGridNeighbors q N) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_biUnion.mpr ⟨g x, Finset.mem_image_of_mem g hx,
      mem_integerGridNeighbors_of_abs_le (hclose x hx)⟩
  calc
    _ ≤ ((E.image g).biUnion (fun q => integerGridNeighbors q N)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ E.image g, (integerGridNeighbors q N).card := Finset.card_biUnion_le
    _ = _ := by simp [card_integerGridNeighbors, mul_comm]

/-- One grid description has a bounded number of values over each fixed
value of a coordinatewise-close description. -/
lemma grid_fiber_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (N : ℕ)
    (hclose : ∀ x ∈ E, ∀ k, |f x k - g x k| ≤ (N : ℤ)) (q : Fin d → ℤ) :
    ((E.filter (fun x => g x = q)).image f).card ≤ (2 * N + 1) ^ d := by
  classical
  have hsub : (E.filter (fun x => g x = q)).image f ⊆ integerGridNeighbors q N := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxE, hxq⟩ := Finset.mem_filter.mp hx
    apply mem_integerGridNeighbors_of_abs_le
    simpa only [hxq] using hclose x hxE
  simpa only [card_integerGridNeighbors] using Finset.card_le_card hsub

/-- Either system of post-shear bins has support at most a constant times the
other, including after arbitrary conditioning represented by `E`. -/
lemma blockShear_grid_support_comparison {α : Type*} (E : Finset α) (p : α → Fin 4 → ℝ)
    {ρ c r C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C) (hc : |c| ≤ C) (hr : |r| ≤ C)
    (N : ℕ) (hN : (1 + C) ^ 2 ≤ (N : ℝ)) :
    ((E.image (fun x => blockGridIndex ρ (blockShear c r (p x)))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ (blockShear c r (blockGridPoint ρ (p x))))).card) ∧
    ((E.image (fun x => blockGridIndex ρ (blockShear c r (blockGridPoint ρ (p x))))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ (blockShear c r (p x)))).card) := by
  constructor
  · apply grid_image_card_le_of_close
    intro x hx k
    exact blockShear_rounding_bins_close hρ hC hc hr N hN (p x) k
  · apply grid_image_card_le_of_close
    intro x hx k
    rw [abs_sub_comm]
    exact blockShear_rounding_bins_close hρ hC hc hr N hN (p x) k

/-- The same ambiguity bound holds when the frame parameters vary with a
recorded finite label, since the coefficient bound is uniform. -/
lemma blockShear_variable_grid_support_comparison {α : Type*}
    (E : Finset α) (p : α → Fin 4 → ℝ) (c r : α → ℝ)
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hc : ∀ x ∈ E, |c x| ≤ C) (hr : ∀ x ∈ E, |r x| ≤ C)
    (N : ℕ) (hN : (1 + C) ^ 2 ≤ (N : ℝ)) :
    ((E.image (fun x => blockGridIndex ρ (blockShear (c x) (r x) (p x)))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ
        (blockShear (c x) (r x) (blockGridPoint ρ (p x))))).card) ∧
    ((E.image (fun x => blockGridIndex ρ
        (blockShear (c x) (r x) (blockGridPoint ρ (p x))))).card ≤
      (2 * N + 1) ^ 4 *
      (E.image (fun x => blockGridIndex ρ (blockShear (c x) (r x) (p x)))).card) := by
  constructor
  · apply grid_image_card_le_of_close
    intro x hx k
    exact blockShear_rounding_bins_close hρ hC (hc x hx) (hr x hx) N hN (p x) k
  · apply grid_image_card_le_of_close
    intro x hx k
    rw [abs_sub_comm]
    exact blockShear_rounding_bins_close hρ hC (hc x hx) (hr x hx) N hN (p x) k

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/AdmissibleBoxes.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

/-- A diagonal change of box widths. -/
def boxDilation (s : Fin 4 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ := fun k => s k * p k

noncomputable def normalizedBoxShear (s : Fin 4 → ℝ) (c r : ℝ)
    (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => blockShear c r (boxDilation s p) k / s k

/-- The four admissible depth inequalities are exactly the four elementary
side-length comparisons needed to move the time and normal labels. -/
lemma blockShear_anisotropic_bound {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p : Fin 4 → ℝ) (hp : ∀ k, |p k| ≤ δ * s k) :
    ∀ k, |blockShear c r p k| ≤ 4 * δ * s k := by
  have hmul (a : ℝ) (j k : Fin 4) (ha : |a| * s j ≤ s k) :
      |a * p j| ≤ δ * s k := by
    calc
      _ = |a| * |p j| := abs_mul _ _
      _ ≤ |a| * (δ * s j) := mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)
      _ = δ * (|a| * s j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha hδ
  have hcr : |c * r| * s 0 ≤ s 3 := by
    calc
      _ = |c| * (|r| * s 0) := by rw [abs_mul]; ring
      _ ≤ |c| * s 2 := mul_le_mul_of_nonneg_left hrX (abs_nonneg _)
      _ ≤ _ := hcW
  intro k
  fin_cases k
  · change |p 0| ≤ 4 * δ * s 0
    exact (hp 0).trans (by nlinarith [mul_nonneg hδ (hs 0).le])
  · change |p 1 + c * p 0| ≤ 4 * δ * s 1
    exact ((abs_add_le _ _).trans (add_le_add (hp 1) (hmul c 0 1 hcX))).trans
      (by nlinarith [mul_nonneg hδ (hs 1).le])
  · change |p 2 + r * p 0| ≤ 4 * δ * s 2
    exact ((abs_add_le _ _).trans (add_le_add (hp 2) (hmul r 0 2 hrX))).trans
      (by nlinarith [mul_nonneg hδ (hs 2).le])
  · change |p 3 + c * p 2 + r * p 1 + c * r * p 0| ≤ 4 * δ * s 3
    calc
      _ ≤ |p 3 + c * p 2 + r * p 1| + |c * r * p 0| := abs_add_le _ _
      _ ≤ (|p 3| + |c * p 2| + |r * p 1|) + |c * r * p 0| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δ * s 3 + δ * s 3 + δ * s 3) + δ * s 3 :=
        add_le_add (add_le_add (add_le_add (hp 3) (hmul c 2 3 hcW))
          (hmul r 1 3 hrY)) (hmul (c * r) 0 3 hcr)
      _ = _ := by ring

lemma normalizedBoxShear_bound {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p : Fin 4 → ℝ) (hp : ∀ k, |p k| ≤ δ) :
    ∀ k, |normalizedBoxShear s c r p k| ≤ 4 * δ := by
  have hh := blockShear_anisotropic_bound hs hδ hcX hrX hcW hrY (boxDilation s p) ?_
  · intro k
    change |blockShear c r (boxDilation s p) k / s k| ≤ _
    rw [abs_div, abs_of_pos (hs k)]
    exact (div_le_iff₀ (hs k)).mpr (hh k)
  · intro k
    dsimp only [boxDilation]
    rw [abs_mul, abs_of_pos (hs k), mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hp k) (hs k).le

lemma normalizedBoxShear_sub (s : Fin 4 → ℝ) (c r : ℝ) (p q : Fin 4 → ℝ) :
    normalizedBoxShear s c r (p - q) = normalizedBoxShear s c r p - normalizedBoxShear s c r q := by
  have hbox : boxDilation s (p - q) = boxDilation s p - boxDilation s q := by
    ext k
    simp only [boxDilation, Pi.sub_apply, mul_sub]
  ext k
  change blockShear c r (boxDilation s (p - q)) k / s k = _
  rw [hbox, blockShear_sub]
  simp only [Pi.sub_apply, sub_div, normalizedBoxShear]

lemma normalizedBoxShear_lipschitz {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p q : Fin 4 → ℝ) (hpq : ∀ k, |p k - q k| ≤ δ) :
    ∀ k, |normalizedBoxShear s c r p k - normalizedBoxShear s c r q k| ≤ 4 * δ := by
  have hh := normalizedBoxShear_bound hs hδ hcX hrX hcW hrY (p - q) hpq
  rwa [normalizedBoxShear_sub] at hh

/-- An admissible box change preserves physical/canonical grid observations
up to four bins in each coordinate, independently of the four box widths. -/
lemma normalizedBoxShear_rounding_bins_close {s : Fin 4 → ℝ} {c r ρ : ℝ}
    (hs : ∀ k, 0 < s k) (hρ : 0 < ρ)
    (hcX : |c| * s 0 ≤ s 1) (hrX : |r| * s 0 ≤ s 2)
    (hcW : |c| * s 2 ≤ s 3) (hrY : |r| * s 1 ≤ s 3)
    (p : Fin 4 → ℝ) (k : Fin 4) :
    |blockGridIndex ρ (normalizedBoxShear s c r p) k -
      blockGridIndex ρ (normalizedBoxShear s c r (blockGridPoint ρ p)) k| ≤ (4 : ℤ) := by
  have hh := normalizedBoxShear_lipschitz hs hρ.le hcX hrX hcW hrY p
    (blockGridPoint ρ p) (blockGridPoint_error hρ p) k
  have hreal : |normalizedBoxShear s c r p k / ρ -
      normalizedBoxShear s c r (blockGridPoint ρ p) k / ρ| ≤ (4 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact (div_le_iff₀ hρ).mpr hh
  have hb := Finset.mem_Icc.mp (floor_mem_integer_neighbors 4 hreal)
  change |⌊normalizedBoxShear s c r p k / ρ⌋ -
    ⌊normalizedBoxShear s c r (blockGridPoint ρ p) k / ρ⌋| ≤ (4 : ℤ)
  rw [abs_le]
  constructor <;> omega

lemma normalizedBoxShear_support_comparison {α : Type*}
    (E : Finset α) (p : α → Fin 4 → ℝ) (s : Fin 4 → ℝ) (c r : α → ℝ)
    (hs : ∀ k, 0 < s k) {ρ : ℝ} (hρ : 0 < ρ)
    (hcX : ∀ x ∈ E, |c x| * s 0 ≤ s 1) (hrX : ∀ x ∈ E, |r x| * s 0 ≤ s 2)
    (hcW : ∀ x ∈ E, |c x| * s 2 ≤ s 3) (hrY : ∀ x ∈ E, |r x| * s 1 ≤ s 3) :
    ((E.image (fun x => blockGridIndex ρ (normalizedBoxShear s (c x) (r x) (p x)))).card ≤
      9 ^ 4 * (E.image (fun x => blockGridIndex ρ
        (normalizedBoxShear s (c x) (r x) (blockGridPoint ρ (p x))))).card) ∧
    ((E.image (fun x => blockGridIndex ρ
        (normalizedBoxShear s (c x) (r x) (blockGridPoint ρ (p x))))).card ≤
      9 ^ 4 * (E.image (fun x => blockGridIndex ρ (normalizedBoxShear s (c x) (r x) (p x)))).card) := by
  constructor
  · apply grid_image_card_le_of_close (N := 4)
    intro x hx k
    exact normalizedBoxShear_rounding_bins_close hs hρ (hcX x hx) (hrX x hx)
      (hcW x hx) (hrY x hx) (p x) k
  · apply grid_image_card_le_of_close (N := 4)
    intro x hx k
    rw [abs_sub_comm]
    exact normalizedBoxShear_rounding_bins_close hs hρ (hcX x hx) (hrX x hx)
      (hcW x hx) (hrY x hx) (p x) k

/-- The scalar power comparison used by each admissible edge. -/
lemma admissible_rpow_side_bound {ε a clock source target : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (ha : |a| ≤ ε ^ clock)
    (hdepth : target - source ≤ clock) : |a| * ε ^ source ≤ ε ^ target := by
  calc
    _ ≤ ε ^ clock * ε ^ source := mul_le_mul_of_nonneg_right ha (Real.rpow_pos_of_pos hε _).le
    _ = ε ^ (clock + source) := (Real.rpow_add hε clock source).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)

lemma admissible_rpow_box_comparisons {ε c r v m : ℝ} (L : Fin 4 → ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : |c| ≤ ε ^ v) (hr : |r| ≤ ε ^ (m * v))
    (hYX : L 1 - L 0 ≤ v) (hWX : L 2 - L 0 ≤ m * v)
    (hZW : L 3 - L 2 ≤ v) (hZY : L 3 - L 1 ≤ m * v) :
    (|c| * ε ^ L 0 ≤ ε ^ L 1) ∧ (|r| * ε ^ L 0 ≤ ε ^ L 2) ∧
      (|c| * ε ^ L 2 ≤ ε ^ L 3) ∧ (|r| * ε ^ L 1 ≤ ε ^ L 3) := by
  exact ⟨admissible_rpow_side_bound hε hε1 hc hYX,
    admissible_rpow_side_bound hε hε1 hr hWX,
    admissible_rpow_side_bound hε hε1 hc hZW,
    admissible_rpow_side_bound hε hε1 hr hZY⟩

/-- At every admissible depth tuple, changing labels within their cells is
uniformly Lipschitz after normalizing the four data widths. -/
lemma admissible_rpow_shear_lipschitz {ε c r v m δ : ℝ} (L : Fin 4 → ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 ≤ δ)
    (hc : |c| ≤ ε ^ v) (hr : |r| ≤ ε ^ (m * v))
    (hYX : L 1 - L 0 ≤ v) (hWX : L 2 - L 0 ≤ m * v)
    (hZW : L 3 - L 2 ≤ v) (hZY : L 3 - L 1 ≤ m * v)
    (p q : Fin 4 → ℝ) (hpq : ∀ k, |p k - q k| ≤ δ) :
    ∀ k, |normalizedBoxShear (fun j => ε ^ L j) c r p k -
      normalizedBoxShear (fun j => ε ^ L j) c r q k| ≤ 4 * δ := by
  obtain ⟨h1, h2, h3, h4⟩ := admissible_rpow_box_comparisons L hε hε1 hc hr hYX hWX hZW hZY
  exact normalizedBoxShear_lipschitz (fun _ => Real.rpow_pos_of_pos hε _) hδ h1 h2 h3 h4 p q hpq

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/AnchoredGrid.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

/-- Observe position at the lower endpoint of the observed time cell. -/
noncomputable def anchoredPointCell {d : ℕ} (δ c : ℝ) (V A : Fin d → ℝ) :
    ℤ × (Fin d → ℤ) :=
  (⌊c / δ⌋, fun k => ⌊(A k + (δ * (⌊c / δ⌋ : ℝ)) * V k) / δ⌋)

lemma anchoredPointCell_determined_by_time {d : ℕ} (δ c c' : ℝ)
    (V A : Fin d → ℝ) (ht : ⌊c / δ⌋ = ⌊c' / δ⌋) :
    anchoredPointCell δ c V A = anchoredPointCell δ c' V A := by
  simp only [anchoredPointCell, ht]

lemma anchoredPointCell_eq_iff_time {d : ℕ} (δ c c' : ℝ) (V A : Fin d → ℝ) :
    anchoredPointCell δ c V A = anchoredPointCell δ c' V A ↔ ⌊c / δ⌋ = ⌊c' / δ⌋ := by
  exact ⟨fun h => congrArg Prod.fst h, anchoredPointCell_determined_by_time δ c c' V A⟩

lemma anchoredPointCell_image_card_eq_time {α : Type*} {d : ℕ}
    (E : Finset α) (δ : ℝ) (c : α → ℝ) (V A : Fin d → ℝ) :
    (E.image (fun x => anchoredPointCell δ (c x) V A)).card =
      (E.image (fun x => ⌊c x / δ⌋)).card := by
  classical
  let f : ℤ → ℤ × (Fin d → ℤ) :=
    fun q => (q, fun k => ⌊(A k + (δ * (q : ℝ)) * V k) / δ⌋)
  have hf : Function.Injective f := by
    intro a b hab
    exact congrArg Prod.fst hab
  calc
    _ = ((E.image (fun x => ⌊c x / δ⌋)).image f).card := by
      rw [Finset.image_image]
      rfl
    _ = _ := Finset.card_image_of_injective _ hf

/-- With bounded velocity, moving from the physical time to the cell anchor
changes position bins by a fixed integer radius. -/
lemma physical_anchored_position_bins_close {d : ℕ} {δ c : ℝ} (hδ : 0 < δ)
    (V A : Fin d → ℝ) (N : ℕ) (hV : ∀ k, |V k| ≤ (N : ℝ)) (k : Fin d) :
    |(physicalPointCell δ c (fun l => A l + c * V l)).2 k -
      (anchoredPointCell δ c V A).2 k| ≤ (N : ℤ) := by
  have ht : |c - δ * (⌊c / δ⌋ : ℝ)| ≤ δ :=
    Submission.Lib.BR3ScalarExpansion.dist_floor_bin_le hδ c
  have hraw : |(A k + c * V k) - (A k + (δ * (⌊c / δ⌋ : ℝ)) * V k)| ≤
      (N : ℝ) * δ := by
    calc
      _ = |(c - δ * (⌊c / δ⌋ : ℝ)) * V k| := congrArg abs (by ring)
      _ = |c - δ * (⌊c / δ⌋ : ℝ)| * |V k| := abs_mul _ _
      _ ≤ δ * (N : ℝ) := mul_le_mul ht (hV k) (abs_nonneg _) hδ.le
      _ = _ := mul_comm _ _
  have hclose : |(A k + c * V k) / δ -
      (A k + (δ * (⌊c / δ⌋ : ℝ)) * V k) / δ| ≤ (N : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hraw
  have hh := Finset.mem_Icc.mp (floor_mem_integer_neighbors N hclose)
  change |⌊(A k + c * V k) / δ⌋ -
    ⌊(A k + (δ * (⌊c / δ⌋ : ℝ)) * V k) / δ⌋| ≤ (N : ℤ)
  rw [abs_le]
  constructor <;> omega

/-- Spatial neighbors with the time cell held exactly fixed. -/
def pointCellNeighbors {d : ℕ} (q : ℤ × (Fin d → ℤ)) (N : ℕ) :
    Finset (ℤ × (Fin d → ℤ)) :=
  (integerGridNeighbors q.2 N).image (fun z => (q.1, z))

lemma card_pointCellNeighbors {d : ℕ} (q : ℤ × (Fin d → ℤ)) (N : ℕ) :
    (pointCellNeighbors q N).card = (2 * N + 1) ^ d := by
  rw [pointCellNeighbors, Finset.card_image_of_injective]
  · exact card_integerGridNeighbors _ _
  · intro a b hab
    exact congrArg Prod.snd hab

lemma mem_pointCellNeighbors_of_close {d : ℕ} {p q : ℤ × (Fin d → ℤ)}
    (N : ℕ) (ht : p.1 = q.1) (hx : ∀ k, |p.2 k - q.2 k| ≤ (N : ℤ)) :
    p ∈ pointCellNeighbors q N := by
  apply Finset.mem_image.mpr
  exact ⟨p.2, mem_integerGridNeighbors_of_abs_le hx, Prod.ext ht.symm rfl⟩

lemma pointCell_fiber_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → ℤ × (Fin d → ℤ)) (N : ℕ)
    (ht : ∀ x ∈ E, (f x).1 = (g x).1)
    (hx : ∀ x ∈ E, ∀ k, |(f x).2 k - (g x).2 k| ≤ (N : ℤ))
    (q : ℤ × (Fin d → ℤ)) :
    ((E.filter (fun x => g x = q)).image f).card ≤ (2 * N + 1) ^ d := by
  classical
  have hsub : (E.filter (fun x => g x = q)).image f ⊆ pointCellNeighbors q N := by
    intro b hb
    obtain ⟨x, hxmem, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hxE, hxq⟩ := Finset.mem_filter.mp hxmem
    apply mem_pointCellNeighbors_of_close N
    · simpa only [hxq] using ht x hxE
    · simpa only [hxq] using hx x hxE
  simpa only [card_pointCellNeighbors] using Finset.card_le_card hsub

lemma pointCell_image_card_le_of_close {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → ℤ × (Fin d → ℤ)) (N : ℕ)
    (ht : ∀ x ∈ E, (f x).1 = (g x).1)
    (hx : ∀ x ∈ E, ∀ k, |(f x).2 k - (g x).2 k| ≤ (N : ℤ)) :
    (E.image f).card ≤ (2 * N + 1) ^ d * (E.image g).card := by
  classical
  have hsub : E.image f ⊆ (E.image g).biUnion (fun q => pointCellNeighbors q N) := by
    intro b hb
    obtain ⟨x, hxE, rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_biUnion.mpr ⟨g x, Finset.mem_image_of_mem g hxE,
      mem_pointCellNeighbors_of_close N (ht x hxE) (hx x hxE)⟩
  calc
    _ ≤ ((E.image g).biUnion (fun q => pointCellNeighbors q N)).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ E.image g, (pointCellNeighbors q N).card := Finset.card_biUnion_le
    _ = _ := by simp [card_pointCellNeighbors, mul_comm]

/-- Anchored and physical observations determine one another up to bounded
spatial ambiguity, on every finite retained population. -/
lemma physical_anchored_support_comparison {α : Type*} {d : ℕ}
    (E : Finset α) (c : α → ℝ) (V A : α → Fin d → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) (hV : ∀ x ∈ E, ∀ k, |V x k| ≤ (N : ℝ)) :
    ((E.image (fun x => physicalPointCell δ (c x) (fun k => A x k + c x * V x k))).card ≤
      (2 * N + 1) ^ d * (E.image (fun x => anchoredPointCell δ (c x) (V x) (A x))).card) ∧
    ((E.image (fun x => anchoredPointCell δ (c x) (V x) (A x))).card ≤
      (2 * N + 1) ^ d *
      (E.image (fun x => physicalPointCell δ (c x) (fun k => A x k + c x * V x k))).card) := by
  constructor
  · apply pointCell_image_card_le_of_close
    · intro x hx
      rfl
    · intro x hx k
      exact physical_anchored_position_bins_close hδ (V x) (A x) N (hV x hx) k
  · apply pointCell_image_card_le_of_close
    · intro x hx
      rfl
    · intro x hx k
      rw [abs_sub_comm]
      exact physical_anchored_position_bins_close hδ (V x) (A x) N (hV x hx) k

/-- On an exact particle fiber, physical point-cell count costs only a fixed
factor beyond its time-cell count. -/
lemma particle_physical_support_le_time {α : Type*} {d : ℕ}
    (E : Finset α) (c : α → ℝ) (V A : Fin d → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (N : ℕ) (hV : ∀ k, |V k| ≤ (N : ℝ)) :
    (E.image (fun x => physicalPointCell δ (c x) (fun k => A k + c x * V k))).card ≤
      (2 * N + 1) ^ d * (E.image (fun x => ⌊c x / δ⌋)).card := by
  have hh := (physical_anchored_support_comparison E c (fun _ => V) (fun _ => A)
    hδ N (fun _ _ => hV)).1
  rwa [anchoredPointCell_image_card_eq_time] at hh

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ObservationInformation.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open scoped Classical

/-- A grid observation recoded onto its actual finite image. -/
noncomputable def finiteGridTag {Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Ω → Fin d → ℤ) (ω : Ω) : (Finset.univ.image f) :=
  ⟨f ω, Finset.mem_image.mpr ⟨ω, Finset.mem_univ _, rfl⟩⟩

noncomputable def gridInformation {Ω I J : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace J] {d : ℕ}
    (μ : Measure Ω) (particle : Ω → I) (Z : Ω → J) (f : Ω → Fin d → ℤ) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.information μ particle (finiteGridTag f) Z

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Actual finite image coding turns coordinatewise grid ambiguity into a
uniform information error without a bound on either observation alphabet. -/
lemma abs_gridInformation_difference_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (f g : Ω → Fin d → ℤ) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, ∀ k, |f ω k - g ω k| ≤ (N : ℤ)) :
    |gridInformation μ particle Z f - gridInformation μ particle Z g| ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  letI : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  letI : Nonempty (Finset.univ.image g) := ⟨finiteGridTag g (Classical.choice inferInstance)⟩
  exact abs_information_difference_le_grid_ambiguity μ particle Z
    (finiteGridTag f) (finiteGridTag g) Subtype.val Subtype.val
    Subtype.val_injective Subtype.val_injective N hclose

/-- The admissible physical/canonical shear comparison in information units,
under any retained probability law and any additional finite conditioning. -/
lemma admissible_shear_grid_information_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) (p : Ω → Fin 4 → ℝ)
    (s : Fin 4 → ℝ) (c r : Ω → ℝ) (hs : ∀ k, 0 < s k) {ρ : ℝ} (hρ : 0 < ρ)
    (hbox : ∀ᵐ ω ∂μ, (|c ω| * s 0 ≤ s 1) ∧ (|r ω| * s 0 ≤ s 2) ∧
      (|c ω| * s 2 ≤ s 3) ∧ (|r ω| * s 1 ≤ s 3)) :
    |gridInformation μ particle Z (fun ω =>
        blockGridIndex ρ (normalizedBoxShear s (c ω) (r ω) (p ω))) -
      gridInformation μ particle Z (fun ω =>
        blockGridIndex ρ (normalizedBoxShear s (c ω) (r ω) (blockGridPoint ρ (p ω))))| ≤
      Real.log ((9 ^ 4 : ℕ) : ℝ) := by
  apply abs_gridInformation_difference_le μ particle Z _ _ 4
  filter_upwards [hbox] with ω hω k
  exact normalizedBoxShear_rounding_bins_close hs hρ hω.1 hω.2.1 hω.2.2.1 hω.2.2.2 (p ω) k

end

/-- The ordinary vector representation of a space-time grid label. -/
def spaceTimeGridVector {d : ℕ} (q : ℤ × (Fin d → ℤ)) : Fin (d + 1) → ℤ :=
  Fin.cons q.1 q.2

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- Anchoring at the time-cell endpoint costs a fixed information error. -/
lemma physical_anchored_grid_information_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ}
    (c : Ω → ℝ) (V A : Ω → Fin d → ℝ) {δ : ℝ} (hδ : 0 < δ) (N : ℕ)
    (hV : ∀ᵐ ω ∂μ, ∀ k, |V ω k| ≤ (N : ℝ)) :
    |gridInformation μ particle Z (fun ω => spaceTimeGridVector
        (physicalPointCell δ (c ω) (fun k => A ω k + c ω * V ω k))) -
      gridInformation μ particle Z (fun ω => spaceTimeGridVector
        (anchoredPointCell δ (c ω) (V ω) (A ω)))| ≤
      Real.log (((2 * N + 1) ^ (d + 1) : ℕ) : ℝ) := by
  apply abs_gridInformation_difference_le μ particle Z _ _ N
  filter_upwards [hV] with ω hω k
  refine Fin.cases ?_ (fun l => ?_) k
  · change |⌊c ω / δ⌋ - ⌊c ω / δ⌋| ≤ (N : ℤ)
    simp
  · exact physical_anchored_position_bins_close hδ (V ω) (A ω) N hω l

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/GridConditional.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open scoped Classical

noncomputable def gridConditional {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {d e : ℕ}
    (μ : Measure Ω) (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.conditional μ (finiteGridTag f) (finiteGridTag g)

section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma gridConditional_le_log_of_fiber_card (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d e : ℕ} (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) (N : ℕ)
    (hcard : ∀ b : (Finset.univ.image g),
      ((Finset.univ.filter (fun ω => g ω = b.val)).image f).card ≤ N) :
    gridConditional μ f g ≤ Real.log (N : ℝ) := by
  letI : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  let list (b : (Finset.univ.image g)) : Finset (Finset.univ.image f) :=
    (Finset.univ.filter (fun ω => g ω = b.val)).image (finiteGridTag f)
  apply Submission.Lib.BR3PacketFinite.Information.conditional_le_log_of_lists μ
    (finiteGridTag f) (finiteGridTag g) list
  · intro ω
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · intro b
    have hh := Finset.card_image_of_injective (list b)
      (Subtype.val_injective : Function.Injective (Subtype.val : (Finset.univ.image f) → Fin d → ℤ))
    rw [Finset.image_image] at hh
    change ((Finset.univ.filter (fun ω => g ω = b.val)).image f).card = (list b).card at hh
    rw [← hh]
    exact hcard b

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/DataProfiles.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open scoped Classical

/-- Coarsen one integer coordinate and retain every other observation. -/
def coordinateQuotient {d : ℕ} (i : Fin d) (N : ℕ) (q : Fin d → ℤ) : Fin d → ℤ :=
  fun k => if k = i then q k / (N : ℤ) else q k

lemma coordinateQuotient_fiber_card_le {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (i : Fin d) (N : ℕ) (hN : 0 < N)
    (hcomp : ∀ ω ∈ E, g ω = coordinateQuotient i N (f ω)) (q : Fin d → ℤ) :
    ((E.filter (fun ω => g ω = q)).image f).card ≤ N := by
  let F := (E.filter (fun ω => g ω = q)).image f
  have hpoint : ∀ z ∈ F, z i ∈ Finset.Ico ((N : ℤ) * q i) ((N : ℤ) * q i + N) := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hωE, hωq⟩ := Finset.mem_filter.mp hω
    have hdiv : f ω i / (N : ℤ) = q i := by
      have hh := congrFun (hcomp ω hωE) i
      simp only [coordinateQuotient, ite_true] at hh
      exact hh.symm.trans (congrFun hωq i)
    have hNz : 0 < (N : ℤ) := by exact_mod_cast hN
    have hlo := Int.ediv_mul_le (f ω i) hNz.ne'
    have hhi := Int.emod_lt_of_pos (f ω i) hNz
    have hsum := Int.emod_add_mul_ediv (f ω i) (N : ℤ)
    rw [hdiv] at hlo hsum
    exact Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩
  have hinj : Set.InjOn (fun z : Fin d → ℤ => z i) F := by
    intro a ha b hb hab
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ω', hω', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hωE, hωq⟩ := Finset.mem_filter.mp hω
    obtain ⟨hω'E, hω'q⟩ := Finset.mem_filter.mp hω'
    funext k
    by_cases hki : k = i
    · simpa only [hki] using hab
    · have h1 := congrFun (hcomp ω hωE) k
      have h2 := congrFun (hcomp ω' hω'E) k
      simp only [coordinateQuotient, ite_eq_right hki] at h1 h2
      exact h1.symm.trans ((congrFun hωq k).trans ((congrFun hω'q k).symm.trans h2))
  have hsub : F.image (fun z => z i) ⊆ Finset.Ico ((N : ℤ) * q i) ((N : ℤ) * q i + N) := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact hpoint a ha
  calc
    _ = (F.image (fun z => z i)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Ico ((N : ℤ) * q i) ((N : ℤ) * q i + N)).card := Finset.card_le_card hsub
    _ = N := by simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast]

lemma coordinateQuotient_coarse_fiber_card_le_one {α : Type*} {d : ℕ}
    (E : Finset α) (f g : α → Fin d → ℤ) (i : Fin d) (N : ℕ)
    (hcomp : ∀ ω ∈ E, g ω = coordinateQuotient i N (f ω)) (q : Fin d → ℤ) :
    ((E.filter (fun ω => f ω = q)).image g).card ≤ 1 := by
  have hsub : (E.filter (fun ω => f ω = q)).image g ⊆ {coordinateQuotient i N q} := by
    intro z hz
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hωE, hωq⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_singleton.mpr ((hcomp ω hωE).trans (congrArg (coordinateQuotient i N) hωq))
  simpa only [Finset.card_singleton] using Finset.card_le_card hsub

/-- The concrete finite data-grid observation at an arbitrary depth tuple. -/
noncomputable def dataDepthGrid {Ω : Type*} {d : ℕ} (ρ : ℝ) (L : Fin d → ℝ)
    (data : Ω → Fin d → ℝ) (ω : Ω) : Fin d → ℤ :=
  fun k => scalarDepthBin ρ (L k) (data ω k)

lemma dataDepthGrid_coordinate_quotient {Ω : Type*} {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) (ω : Ω) :
    dataDepthGrid ρ L data ω = coordinateQuotient i
      (2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ (L i)))
      (dataDepthGrid ρ (Function.update L i b) data ω) := by
  funext k
  by_cases hki : k = i
  · subst k
    simpa [dataDepthGrid, coordinateQuotient] using
      (scalarDepthBin_div hρ hρ1 hb (data ω i)).symm
  · simp [dataDepthGrid, coordinateQuotient, hki]

section Information

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma gridInformation_difference_le_gridConditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d e : ℕ}
    (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) :
    gridInformation μ particle Z f - gridInformation μ particle Z g ≤ gridConditional μ f g := by
  have hh := Submission.Lib.BR3PacketFinite.Information.information_comparison μ
    (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable (finiteGridTag f))
    (Measurable.of_discrete : Measurable (finiteGridTag g))
    (Measurable.of_discrete : Measurable Z)
  have hm := Submission.Lib.BR3PacketFinite.Information.conditional_monotone μ
    (Measurable.of_discrete : Measurable (finiteGridTag f))
    (Measurable.of_discrete : Measurable Z)
    (Measurable.of_discrete : Measurable (finiteGridTag g))
  have hs := Submission.Lib.BR3PacketFinite.Information.conditional_comp_injective μ
    (Measurable.of_discrete : Measurable (finiteGridTag f))
    (Measurable.of_discrete : Measurable (fun ω => (finiteGridTag g ω, Z ω)))
    Prod.swap Prod.swap_injective
  change Submission.Lib.BR3PacketFinite.Information.conditional μ (finiteGridTag f)
    (fun ω => (Z ω, finiteGridTag g ω)) =
    Submission.Lib.BR3PacketFinite.Information.conditional μ (finiteGridTag f)
      (fun ω => (finiteGridTag g ω, Z ω)) at hs
  rw [hs] at hm
  exact hh.trans hm

lemma dataDepthGrid_information_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    0 ≤ gridInformation μ particle Z (dataDepthGrid ρ (Function.update L i b) data) -
      gridInformation μ particle Z (dataDepthGrid ρ L data) ∧
    gridInformation μ particle Z (dataDepthGrid ρ (Function.update L i b) data) -
      gridInformation μ particle Z (dataDepthGrid ρ L data) ≤
      (b - L i) * Real.log (1 / ρ) + Real.log 2 := by
  let f := dataDepthGrid ρ (Function.update L i b) data
  let g := dataDepthGrid ρ L data
  let N : ℕ := 2 ^ (parameterDepthLevel ρ b - parameterDepthLevel ρ (L i))
  have hcomp : ∀ ω, g ω = coordinateQuotient i N (f ω) :=
    dataDepthGrid_coordinate_quotient hρ hρ1 L i hb data
  have hupper : gridConditional μ f g ≤ Real.log (N : ℝ) := by
    apply gridConditional_le_log_of_fiber_card μ f g N
    intro q
    exact coordinateQuotient_fiber_card_le Finset.univ f g i N (by dsimp [N]; positivity)
      (fun ω _ => hcomp ω) q.val
  have hlower : gridConditional μ g f ≤ 0 := by
    have hh := gridConditional_le_log_of_fiber_card μ g f 1 (fun q =>
      coordinateQuotient_coarse_fiber_card_le_one Finset.univ f g i N
        (fun ω _ => hcomp ω) q.val)
    simpa only [Nat.cast_one, Real.log_one] using hh
  constructor
  · have hh := (gridInformation_difference_le_gridConditional μ particle Z g f).trans hlower
    linarith
  · exact ((gridInformation_difference_le_gridConditional μ particle Z f g).trans hupper).trans
      (scalarDepthBin_log_capacity hρ hρ1 hb)

/-- Normalized concrete data information has coordinate capacities one, with
one vanishing dyadic error and no bound on the exact particle alphabet. -/
noncomputable def finiteDataDepthProfile (μ : Measure Ω) (particle : Ω → I) (Z : Ω → J)
    {d : ℕ} (ρ : ℝ) (data : Ω → Fin d → ℝ) (L : Fin d → ℝ) : ℝ :=
  gridInformation μ particle Z (dataDepthGrid ρ L data) / Real.log (1 / ρ)

lemma finiteDataDepthProfile_coordinate_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    0 ≤ finiteDataDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteDataDepthProfile μ particle Z ρ data L ∧
    finiteDataDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteDataDepthProfile μ particle Z ρ data L ≤
      b - L i + Real.log 2 / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := dataDepthGrid_information_increment μ particle Z hρ hρ1.le L i hb data
  simp only [finiteDataDepthProfile, ← sub_div]
  constructor
  · exact div_nonneg hh.1 hℓ.le
  · apply (div_le_iff₀ hℓ).mpr
    calc
      _ ≤ (b - L i) * Real.log (1 / ρ) + Real.log 2 := hh.2
      _ = _ := by field_simp

/-- The full observation keeps the coarse label as well as the data grid. -/
noncomputable def finiteObservationDepthProfile (μ : Measure Ω)
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (ρ : ℝ)
    (data : Ω → Fin d → ℝ) (L : Fin d → ℝ) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle
    (fun ω => (finiteGridTag (dataDepthGrid ρ L data) ω, Z ω)) / Real.log (1 / ρ)

/-- At fixed labels the full profile and its conditional data part differ
by exactly the particle information of the labels. -/
lemma finiteObservationDepthProfile_eq (μ : Measure Ω)
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (ρ : ℝ)
    (data : Ω → Fin d → ℝ) (L : Fin d → ℝ) :
    finiteObservationDepthProfile μ particle Z ρ data L =
      finiteDataDepthProfile μ particle Z ρ data L +
        Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle Z /
          Real.log (1 / ρ) := by
  unfold finiteObservationDepthProfile finiteDataDepthProfile gridInformation
    Submission.Lib.BR3PacketFinite.Information.mutualInformation
    Submission.Lib.BR3PacketFinite.Information.information
  ring

lemma finiteObservationDepthProfile_coordinate_increment (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    0 ≤ finiteObservationDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteObservationDepthProfile μ particle Z ρ data L ∧
    finiteObservationDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteObservationDepthProfile μ particle Z ρ data L ≤
      b - L i + Real.log 2 / Real.log (1 / ρ) := by
  simp only [finiteObservationDepthProfile_eq, add_sub_add_right_eq_sub]
  exact finiteDataDepthProfile_coordinate_increment μ particle Z hρ hρ1 L i hb data

end Information

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/CoordinateBounds.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open scoped BigOperators

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def replaceCoordinates (s : Finset ι) (x y : ι → ℝ) : ι → ℝ :=
  fun i => if i ∈ s then y i else x i

/-- Coordinate capacities telescope without an error depending on the mesh. -/
lemma coordinate_increment_sum (F : (ι → ℝ) → ℝ) (η : ℝ)
    (hinc : ∀ x i b, x i ≤ b →
      0 ≤ F (Function.update x i b) - F x ∧
      F (Function.update x i b) - F x ≤ b - x i + η)
    (x y : ι → ℝ) (hxy : ∀ i, x i ≤ y i) :
    0 ≤ F y - F x ∧ F y - F x ≤ ∑ i, (y i - x i + η) := by
  have hpartial (s : Finset ι) :
      0 ≤ F (replaceCoordinates s x y) - F x ∧
      F (replaceCoordinates s x y) - F x ≤ ∑ i ∈ s, (y i - x i + η) := by
    induction s using Finset.induction_on with
    | empty =>
      have h0 : replaceCoordinates (∅ : Finset ι) x y = x := by
        funext i
        simp [replaceCoordinates]
      rw [h0]
      simp
    | @insert i s hi ih =>
      have hvalue : replaceCoordinates s x y i = x i := by
        simp [replaceCoordinates, hi]
      have hstep := hinc (replaceCoordinates s x y) i (y i) (by
        simpa only [hvalue] using hxy i)
      rw [hvalue] at hstep
      have hupdate : replaceCoordinates (insert i s) x y =
          Function.update (replaceCoordinates s x y) i (y i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [replaceCoordinates]
        · simp [replaceCoordinates, hji]
      rw [hupdate, Finset.sum_insert hi]
      constructor <;> linarith [ih.1, ih.2, hstep.1, hstep.2]
  have htop : replaceCoordinates Finset.univ x y = y := by
    funext i
    simp [replaceCoordinates]
  simpa only [htop] using hpartial Finset.univ

/-- Separate monotone coordinate capacities imply a global additive-error
modulus, even when the finite function has discontinuities at every grid. -/
lemma abs_sub_le_sum_of_coordinate_increments (F : (ι → ℝ) → ℝ) (η : ℝ)
    (hinc : ∀ x i b, x i ≤ b →
      0 ≤ F (Function.update x i b) - F x ∧
      F (Function.update x i b) - F x ≤ b - x i + η)
    (x y : ι → ℝ) :
    |F x - F y| ≤ (∑ i, |x i - y i|) + (Fintype.card ι : ℝ) * η := by
  let z : ι → ℝ := fun i => min (x i) (y i)
  have hx := coordinate_increment_sum F η hinc z x (fun i => min_le_left _ _)
  have hy := coordinate_increment_sum F η hinc z y (fun i => min_le_right _ _)
  have hsum : (∑ _i : ι, η) = (Fintype.card ι : ℝ) * η := by simp
  have hxcap : ∑ i, (x i - z i + η) ≤
      (∑ i, |x i - y i|) + (Fintype.card ι : ℝ) * η := by
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h : x i - z i ≤ |x i - y i| := by
      dsimp [z]
      by_cases hxy : x i ≤ y i
      · rw [min_eq_left hxy, sub_self]
        exact abs_nonneg _
      · rw [min_eq_right (le_of_not_ge hxy)]
        exact le_abs_self _
    linarith
  have hycap : ∑ i, (y i - z i + η) ≤
      (∑ i, |x i - y i|) + (Fintype.card ι : ℝ) * η := by
    rw [← hsum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h : y i - z i ≤ |x i - y i| := by
      dsimp [z]
      by_cases hxy : x i ≤ y i
      · rw [min_eq_left hxy]
        exact (abs_sub_comm (y i) (x i)) ▸ le_abs_self _
      · rw [min_eq_right (le_of_not_ge hxy), sub_self]
        exact abs_nonneg _
    linarith
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2, hycap],
    by linarith [hy.1, hx.2, hxcap]⟩

/-- The ordinary sup metric on finite depth tuples controls the finite
profile with one vanishing error per coordinate. -/
lemma abs_sub_le_dist_of_coordinate_increments (F : (ι → ℝ) → ℝ) (η : ℝ)
    (hinc : ∀ x i b, x i ≤ b →
      0 ≤ F (Function.update x i b) - F x ∧
      F (Function.update x i b) - F x ≤ b - x i + η)
    (x y : ι → ℝ) :
    |F x - F y| ≤ (Fintype.card ι : ℝ) * dist x y + (Fintype.card ι : ℝ) * η := by
  have hs : ∑ i, |x i - y i| ≤ (Fintype.card ι : ℝ) * dist x y := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, nsmul_eq_mul, dist_eq_norm] using
      (Pi.sum_norm_apply_le_norm (x - y))
  have hh := abs_sub_le_sum_of_coordinate_increments F η hinc x y
  linarith

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/DataCompactness.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory Filter Topology
open scoped NNReal

section FiniteLaw

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma finiteDataDepthProfile_monotone (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ) :
    Monotone (finiteDataDepthProfile μ particle Z ρ data) := by
  intro x y hxy
  exact sub_nonneg.mp (coordinate_increment_sum _ (Real.log 2 / Real.log (1 / ρ))
    (fun L i b hb => finiteDataDepthProfile_coordinate_increment μ particle Z
      hρ hρ1 L i hb data) x y hxy).1

/-- A concrete finite data profile has a dimension-only continuity modulus,
uniformly in the finite sample, particle, and coarse-label alphabets. -/
lemma finiteDataDepthProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    |finiteDataDepthProfile μ particle Z ρ data x -
        finiteDataDepthProfile μ particle Z ρ data y| ≤
      (d : ℝ) * dist x y + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ)) := by
  simpa only [Fintype.card_fin] using
    abs_sub_le_dist_of_coordinate_increments _ (Real.log 2 / Real.log (1 / ρ))
      (fun L i b hb => finiteDataDepthProfile_coordinate_increment μ particle Z
        hρ hρ1 L i hb data) x y

lemma finiteObservationDepthProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ)
    (x y : Fin d → ℝ) :
    |finiteObservationDepthProfile μ particle Z ρ data x -
        finiteObservationDepthProfile μ particle Z ρ data y| ≤
      (d : ℝ) * dist x y + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ)) := by
  simpa only [finiteObservationDepthProfile_eq, add_sub_add_right_eq_sub] using
    finiteDataDepthProfile_modulus μ particle Z hρ hρ1 data x y

end FiniteLaw

section Compactness

/-- Coordinate capacities give compactness and pass to exact capacities
in the limit, without continuity of any finite approximation. -/
theorem exists_coordinate_capacity_profile_limit
    {d : ℕ} (F : ℕ → (Fin d → ℝ) → ℝ) (η : ℕ → ℝ)
    (hη : ∀ n, 0 ≤ η n) (hsmall : ∀ n, η n ≤ 1)
    (herror : Tendsto η atTop (𝓝 0)) (B : ℝ)
    (hinc : ∀ n L i b, L i ≤ b →
      0 ≤ F n (Function.update L i b) - F n L ∧
        F n (Function.update L i b) - F n L ≤ b - L i + η n)
    (hB : ∀ n, |F n 0| ≤ B) :
    ∃ g : (Fin d → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (d : ℝ≥0) g ∧ |g 0| ≤ B ∧
      TendstoLocallyUniformly (fun n => F (φ n)) g atTop ∧
      ∀ L i b, L i ≤ b →
        0 ≤ g (Function.update L i b) - g L ∧
          g (Function.update L i b) - g L ≤ b - L i := by
  have hηlim : Tendsto (fun n => (d : ℝ) * η n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := (d : ℝ))).mul herror
  have hmod (n : ℕ) (x y : Fin d → ℝ) :
      F n x ≤ F n y + ((d : ℝ≥0) : ℝ) * dist x y + (d : ℝ) * η n := by
    have hh := abs_sub_le_dist_of_coordinate_increments (F n) (η n) (hinc n) x y
    simp only [Fintype.card_fin] at hh
    have hh' : F n x - F n y ≤ (d : ℝ) * dist x y + (d : ℝ) * η n :=
      (le_abs_self _).trans hh
    simpa only [NNReal.coe_natCast] using (by linarith :
      F n x ≤ F n y + (d : ℝ) * dist x y + (d : ℝ) * η n)
  obtain ⟨g, φ, hφ, hglip, hgB, hlim⟩ :=
    Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit
      (0 : Fin d → ℝ) (d : ℝ≥0) F (fun n => (d : ℝ) * η n) (d : ℝ) B
      (fun n => mul_nonneg (Nat.cast_nonneg d) (hη n))
      (fun n => by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (hsmall n) (Nat.cast_nonneg d))
      hηlim hmod hB
  refine ⟨g, φ, hφ, hglip, hgB, hlim, ?_⟩
  intro L i b hb
  have hpoint (x : Fin d → ℝ) :
      Tendsto (fun n => F (φ n) x) atTop (𝓝 (g x)) :=
    hlim.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ x)
  have hdiff := (hpoint (Function.update L i b)).sub (hpoint L)
  have hfinite (n : ℕ) := hinc (φ n) L i b hb
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hdiff
      (Eventually.of_forall fun n => (hfinite n).1)
  · exact le_of_tendsto_of_tendsto hdiff
      (by simpa only [add_zero, Function.comp_def] using
        (tendsto_const_nhds (x := b - L i)).add (herror.comp hφ.tendsto_atTop))
      (Eventually.of_forall fun n => (hfinite n).2)

end Compactness

section Sequence

variable {Ω I J : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]
  [∀ n, Fintype (J n)] [∀ n, MeasurableSpace (J n)] [∀ n, MeasurableSingletonClass (J n)]

/-- Actual finite data-grid profiles have one locally uniform limit.
The sample, particle, and label alphabets may vary with precision. -/
theorem exists_finiteDataDepthProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (Z : (n : ℕ) → Ω n → J n)
    {d : ℕ} (data : (n : ℕ) → Ω n → Fin d → ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hsmall : ∀ n, Real.log 2 / Real.log (1 / ρ n) ≤ 1)
    (herror : Tendsto (fun n => Real.log 2 / Real.log (1 / ρ n)) atTop (𝓝 0))
    (B : ℝ)
    (hB : ∀ n, |finiteDataDepthProfile (μ n) (particle n) (Z n) (ρ n) (data n) 0| ≤ B) :
    ∃ g : (Fin d → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (d : ℝ≥0) g ∧ |g 0| ≤ B ∧
      TendstoLocallyUniformly
        (fun n => finiteDataDepthProfile (μ (φ n)) (particle (φ n)) (Z (φ n))
          (ρ (φ n)) (data (φ n))) g atTop ∧
      ∀ L i b, L i ≤ b →
        0 ≤ g (Function.update L i b) - g L ∧
          g (Function.update L i b) - g L ≤ b - L i := by
  apply exists_coordinate_capacity_profile_limit _
    (fun n => Real.log 2 / Real.log (1 / ρ n)) _ hsmall herror B _ hB
  · intro n
    exact div_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))).le
  · intro n L i b hb
    exact finiteDataDepthProfile_coordinate_increment (μ n) (particle n) (Z n)
      (hρ n) (hρ1 n) L i hb (data n)

/-- The same compactness keeps the full label information in the profile. -/
theorem exists_finiteObservationDepthProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (Z : (n : ℕ) → Ω n → J n)
    {d : ℕ} (data : (n : ℕ) → Ω n → Fin d → ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hsmall : ∀ n, Real.log 2 / Real.log (1 / ρ n) ≤ 1)
    (herror : Tendsto (fun n => Real.log 2 / Real.log (1 / ρ n)) atTop (𝓝 0))
    (B : ℝ)
    (hB : ∀ n, |finiteObservationDepthProfile (μ n) (particle n) (Z n)
      (ρ n) (data n) 0| ≤ B) :
    ∃ g : (Fin d → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (d : ℝ≥0) g ∧ |g 0| ≤ B ∧
      TendstoLocallyUniformly
        (fun n => finiteObservationDepthProfile (μ (φ n)) (particle (φ n)) (Z (φ n))
          (ρ (φ n)) (data (φ n))) g atTop ∧
      ∀ L i b, L i ≤ b →
        0 ≤ g (Function.update L i b) - g L ∧
          g (Function.update L i b) - g L ≤ b - L i := by
  apply exists_coordinate_capacity_profile_limit _
    (fun n => Real.log 2 / Real.log (1 / ρ n)) _ hsmall herror B _ hB
  · intro n
    exact div_nonneg (Real.log_nonneg (by norm_num))
      (Real.log_pos ((one_lt_div (hρ n)).mpr (hρ1 n))).le
  · intro n L i b hb
    exact finiteObservationDepthProfile_coordinate_increment (μ n) (particle n) (Z n)
      (hρ n) (hρ1 n) L i hb (data n)

end Sequence

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MixedInformation.lean (o040, x0145/x0393). -/
/-!
Finite information comparisons for the depth profile in Section 6 of the
supplied paper. All corners use the same probability law. In particular the
label refinement is not resampled between two data depths.
-/

namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

section FiniteLabels

variable {Ω T Y D Z : Type*} [MeasurableSpace Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
  [MeasurableSpace D] [Fintype D] [MeasurableSingletonClass D]
  [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]

omit [Fintype Y] in
/-- Deterministic recovery on the actual law has zero conditional entropy.
No assertion is needed on null fibers. -/
theorem conditional_eq_zero_of_ae_recovery (μ : Measure Ω)
    (datum : Ω → Y) (base : Ω → Z) (hb : Measurable base)
    (recover : Z → Y) (hrec : datum =ᵐ[μ] fun ω => recover (base ω)) :
    conditional μ datum base = 0 := by
  rw [conditional_congr_ae μ hrec Filter.EventuallyEq.rfl]
  have h := entropy_comp_injective μ hb (fun z : Z => (recover z, z))
    (fun _ _ heq => congrArg Prod.snd heq)
  unfold conditional
  change entropy μ ((fun z : Z => (recover z, z)) ∘ base) - entropy μ base = 0
  rw [h, sub_self]

omit [Fintype Y] in
/-- Constancy on observation fibers supplies a deterministic recovery map,
including when the observation is coded by its actual finite image. -/
theorem conditional_eq_zero_of_factorsThrough [Nonempty Y] (μ : Measure Ω)
    (datum : Ω → Y) (base : Ω → Z) (hb : Measurable base)
    (hfactor : Function.FactorsThrough datum base) : conditional μ datum base = 0 := by
  obtain ⟨recover, hrec⟩ := Function.factorsThrough_iff datum |>.mp hfactor
  exact conditional_eq_zero_of_ae_recovery μ datum base hb recover
    (Filter.Eventually.of_forall fun ω => congrFun hrec ω)

/-- Replacing a finite observation costs the entropy needed to recover the
old observation from the new one. -/
theorem mutual_information_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (old : Ω → Y) (new : Ω → Z)
    (hp : Measurable particle) (ho : Measurable old) (hn : Measurable new) :
    mutualInformation μ particle old - mutualInformation μ particle new ≤
      conditional μ old new := by
  have h := conditional_comparison μ hp hn ho
  unfold conditional mutualInformation at *
  linarith

omit [Fintype T] [MeasurableSingletonClass T] [Fintype Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSingletonClass Z] in
/-- The increase of particle information after adjoining a datum is its
conditional information, with no determinism assumption. -/
theorem mutual_increment_eq_information (μ : Measure Ω)
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z) :
    mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base =
      information μ particle datum base := by
  unfold mutualInformation information
  ring

/-- A data increment is its conditional entropy, less exactly the remaining
uncertainty of the datum given the particle and the existing observation. -/
theorem mutual_increment_eq_conditional_sub (μ : Measure Ω)
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum) (hb : Measurable base) :
    mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base =
      conditional μ datum base - conditional μ datum (fun ω => (particle ω, base ω)) := by
  rw [mutual_increment_eq_information, information_symm μ hp hd hb,
    information_eq_conditional]

/-- The capacity bound for a datum also bounds its increase in particle
information. The lower bound retains every zero-probability label. -/
theorem mutual_increment_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum) (hb : Measurable base) :
    0 ≤ mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base ∧
      mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base ≤ conditional μ datum base := by
  rw [mutual_increment_eq_information]
  refine ⟨information_nonneg μ hp hd hb, ?_⟩
  rw [information_symm μ hp hd hb, information_eq_conditional]
  exact sub_le_self _ (conditional_nonneg μ hd (hp.prodMk hb))

/-- When the datum is recovered from the particle and coarse observation
with entropy error eta, its information increment is within eta of its
conditional entropy. This permits bounded grid ambiguities. -/
theorem conditional_sub_error_le_mutual_increment (μ : Measure Ω)
    (particle : Ω → T) (datum : Ω → Y) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum) (hb : Measurable base)
    {η : ℝ} (hdet : conditional μ datum (fun ω => (particle ω, base ω)) ≤ η) :
    conditional μ datum base - η ≤
      mutualInformation μ particle (fun ω => (datum ω, base ω)) -
        mutualInformation μ particle base := by
  rw [mutual_increment_eq_conditional_sub μ particle datum base hp hd hb]
  exact sub_le_sub_left hdet _

/-- Further conditioning cannot increase a particle-information increment
by more than the datum's uncertainty given the particle. -/
theorem information_increment_le_data_error (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base) :
    information μ particle datum (fun ω => (extra ω, base ω)) -
        information μ particle datum base ≤
      conditional μ datum (fun ω => (particle ω, base ω)) := by
  have h := information_increment_le_dependence μ hp hd he hb
  have hcap : information μ extra datum (fun ω => (particle ω, base ω)) ≤
      conditional μ datum (fun ω => (particle ω, base ω)) := by
    rw [information_symm μ he hd (hp.prodMk hb), information_eq_conditional]
    exact sub_le_self _ (conditional_nonneg μ hd (he.prodMk (hp.prodMk hb)))
  exact h.trans hcap

/-- The finite mixed rectangle sign. The extra label may be either another
data refinement or a time/orientation refinement; all other coordinates
belong in base. An exact datum has zero right-hand side. -/
theorem mixed_mutual_information_le_data_error (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base) :
    mutualInformation μ particle (fun ω => (datum ω, extra ω, base ω)) -
        mutualInformation μ particle (fun ω => (extra ω, base ω)) -
        mutualInformation μ particle (fun ω => (datum ω, base ω)) +
        mutualInformation μ particle base ≤
      conditional μ datum (fun ω => (particle ω, base ω)) := by
  have h := information_increment_le_data_error μ particle datum extra base hp hd he hb
  rw [← mutual_increment_eq_information μ particle datum (fun ω => (extra ω, base ω)),
    ← mutual_increment_eq_information μ particle datum base] at h
  linarith

/-- Bounded replacement errors at the four corners survive as their sum.
The comparisons are one-sided in exactly the directions needed by the
mixed rectangle inequality. -/
theorem mixed_profile_rectangle_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base)
    {f00 f10 f01 f11 η e00 e10 e01 e11 : ℝ}
    (hdet : conditional μ datum (fun ω => (particle ω, base ω)) ≤ η)
    (h00 : f00 ≤ mutualInformation μ particle base + e00)
    (h10 : mutualInformation μ particle (fun ω => (datum ω, base ω)) ≤ f10 + e10)
    (h01 : mutualInformation μ particle (fun ω => (extra ω, base ω)) ≤ f01 + e01)
    (h11 : f11 ≤
      mutualInformation μ particle (fun ω => (datum ω, extra ω, base ω)) + e11) :
    f11 - f10 - f01 + f00 ≤ η + e00 + e10 + e01 + e11 := by
  have h := mixed_mutual_information_le_data_error μ particle datum extra base hp hd he hb
  linarith

/-- This observation form of the mixed sign consumes actual grid/frame
ambiguities at the four corners. The labels can have unrelated alphabets;
their cardinalities do not enter the bound. -/
theorem mixed_observation_rectangle_le
    {A00 A10 A01 A11 : Type*}
    [MeasurableSpace A00] [Fintype A00] [MeasurableSingletonClass A00]
    [MeasurableSpace A10] [Fintype A10] [MeasurableSingletonClass A10]
    [MeasurableSpace A01] [Fintype A01] [MeasurableSingletonClass A01]
    [MeasurableSpace A11] [Fintype A11] [MeasurableSingletonClass A11]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (extra : Ω → D) (base : Ω → Z)
    (O00 : Ω → A00) (O10 : Ω → A10) (O01 : Ω → A01) (O11 : Ω → A11)
    (hp : Measurable particle) (hd : Measurable datum)
    (he : Measurable extra) (hb : Measurable base)
    (hO00 : Measurable O00) (hO10 : Measurable O10)
    (hO01 : Measurable O01) (hO11 : Measurable O11) :
    mutualInformation μ particle O11 - mutualInformation μ particle O10 -
        mutualInformation μ particle O01 + mutualInformation μ particle O00 ≤
      conditional μ datum (fun ω => (particle ω, base ω)) +
        conditional μ O00 base +
        conditional μ (fun ω => (datum ω, base ω)) O10 +
        conditional μ (fun ω => (extra ω, base ω)) O01 +
        conditional μ O11 (fun ω => (datum ω, extra ω, base ω)) := by
  apply mixed_profile_rectangle_le μ particle datum extra base hp hd he hb le_rfl
  · have h := mutual_information_comparison μ particle O00 base hp hO00 hb
    linarith
  · have h := mutual_information_comparison μ particle
      (fun ω => (datum ω, base ω)) O10 hp (hd.prodMk hb) hO10
    linarith
  · have h := mutual_information_comparison μ particle
      (fun ω => (extra ω, base ω)) O01 hp (he.prodMk hb) hO01
    linarith
  · have h := mutual_information_comparison μ particle O11
      (fun ω => (datum ω, extra ω, base ω)) hp hO11 (hd.prodMk (he.prodMk hb))
    linarith

end FiniteLabels

section ObservationLattice

variable {Ω T J A00 A10 A01 A11 : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace J] [Fintype J] [MeasurableSingletonClass J]
  [MeasurableSpace A00] [Fintype A00] [MeasurableSingletonClass A00]
  [MeasurableSpace A10] [Fintype A10] [MeasurableSingletonClass A10]
  [MeasurableSpace A01] [Fintype A01] [MeasurableSingletonClass A01]
  [MeasurableSpace A11] [Fintype A11] [MeasurableSingletonClass A11]

/-- Submodularity for observations forming a refinement rectangle. The two
side observations determine the coarse corner, jointly determine the fine
corner, and one side is determined by the particle and coarse observation. This
is the exact data/data mixed sign for nested coordinate grids. -/
theorem mixed_information_le_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (label : Ω → J)
    (q00 : Ω → A00) (q10 : Ω → A10) (q01 : Ω → A01) (q11 : Ω → A11)
    (h10 : Function.FactorsThrough q00 q10)
    (h01 : Function.FactorsThrough q00 q01)
    (h11 : Function.FactorsThrough q11 (fun ω => (q10 ω, q01 ω)))
    (hdet : Function.FactorsThrough q10 (fun ω => (particle ω, q00 ω, label ω))) :
    information μ particle q11 label - information μ particle q10 label -
      information μ particle q01 label + information μ particle q00 label ≤ 0 := by
  classical
  let ω₀ : Ω := Classical.choice inferInstance
  let : Nonempty J := ⟨label ω₀⟩
  let : Nonempty A00 := ⟨q00 ω₀⟩
  let : Nonempty A10 := ⟨q10 ω₀⟩
  let : Nonempty A01 := ⟨q01 ω₀⟩
  let : Nonempty A11 := ⟨q11 ω₀⟩
  let base := fun ω => (q00 ω, label ω)
  have hdet' : conditional μ q10 (fun ω => (particle ω, base ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    exact hdet h
  have h00 : conditional μ base base = 0 :=
    conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete (fun _ _ h => h)
  have h10' : conditional μ (fun ω => (q10 ω, base ω))
      (fun ω => (q10 ω, label ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hq, hl⟩ := Prod.mk.inj h
    exact Prod.ext hq (Prod.ext (h10 hq) hl)
  have h01' : conditional μ (fun ω => (q01 ω, base ω))
      (fun ω => (q01 ω, label ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hq, hl⟩ := Prod.mk.inj h
    exact Prod.ext hq (Prod.ext (h01 hq) hl)
  have h11' : conditional μ (fun ω => (q11 ω, label ω))
      (fun ω => (q10 ω, q01 ω, base ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨h1, hrest⟩ := Prod.mk.inj h
    obtain ⟨h2, hbase⟩ := Prod.mk.inj hrest
    obtain ⟨_, hl⟩ := Prod.mk.inj hbase
    exact Prod.ext (h11 (Prod.ext h1 h2)) hl
  have h := mixed_observation_rectangle_le μ particle q10 q01 base
    base (fun ω => (q10 ω, label ω)) (fun ω => (q01 ω, label ω))
    (fun ω => (q11 ω, label ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  rw [hdet', h00, h10', h01', h11'] at h
  rw [← mutual_increment_eq_information μ particle q11 label,
    ← mutual_increment_eq_information μ particle q10 label,
    ← mutual_increment_eq_information μ particle q01 label,
    ← mutual_increment_eq_information μ particle q00 label]
  dsimp only [base] at h
  linarith

end ObservationLattice

section Refinement

variable {Ω T Y D Z : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
  [MeasurableSpace D] [Fintype D] [MeasurableSingletonClass D]
  [MeasurableSpace Z] [Fintype Z] [MeasurableSingletonClass Z]

/-- Data processing when recovery uses both the new datum and the
conditioning label. This includes finite image recodings of nested grids. -/
theorem information_le_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (old : Ω → Y) (new : Ω → D) (base : Ω → Z)
    (hrec : Function.FactorsThrough old (fun ω => (new ω, base ω))) :
    information μ particle old base ≤ information μ particle new base := by
  let : Nonempty Y := ⟨old (Classical.choice inferInstance)⟩
  have hzero := conditional_eq_zero_of_factorsThrough μ old
    (fun ω => (new ω, base ω)) Measurable.of_discrete hrec
  have h := information_comparison μ
    (Measurable.of_discrete : Measurable particle) (Measurable.of_discrete : Measurable old)
    (Measurable.of_discrete : Measurable new) (Measurable.of_discrete : Measurable base)
  rw [hzero] at h
  linarith

/-- When coarse is recovered from fine, adjoining fine to coarse accounts
for the full difference of their particle information. -/
theorem information_increment_of_coarsening (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (fine : Ω → Y) (coarse : Ω → D) (base : Ω → Z)
    (hrec : Function.FactorsThrough coarse fine) :
    information μ particle fine base - information μ particle coarse base =
      information μ particle fine (fun ω => (coarse ω, base ω)) := by
  have hleft : information μ particle (fun ω => (coarse ω, fine ω)) base ≤
      information μ particle fine base := by
    apply information_le_of_factorsThrough
    intro ω ω' h
    obtain ⟨hf, _⟩ := Prod.mk.inj h
    exact Prod.ext (hrec hf) hf
  have hright : information μ particle fine base ≤
      information μ particle (fun ω => (coarse ω, fine ω)) base := by
    apply information_le_of_factorsThrough
    intro ω ω' h
    exact congrArg (fun z : (D × Y) × Z => z.1.2) h
  have heq := le_antisymm hleft hright
  rw [information_chain μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable coarse) (Measurable.of_discrete : Measurable fine)
    (Measurable.of_discrete : Measurable base)] at heq
  linarith

/-- Refining a conditioning label cannot increase a conditional entropy.
The refinement may be given by constancy on fibers rather than a chosen
decoding function. -/
theorem conditional_antitone_of_factorsThrough (μ : Measure Ω) [IsProbabilityMeasure μ]
    (datum : Ω → Y) (old : Ω → D) (new : Ω → Z)
    (hrec : Function.FactorsThrough old new) :
    conditional μ datum new ≤ conditional μ datum old := by
  let : Nonempty D := ⟨old (Classical.choice inferInstance)⟩
  have hzero := conditional_eq_zero_of_factorsThrough μ old new Measurable.of_discrete hrec
  have h := conditional_comparison μ (Measurable.of_discrete : Measurable datum)
    (Measurable.of_discrete : Measurable new) (Measurable.of_discrete : Measurable old)
  rw [hzero] at h
  linarith

/-- A refinement of the labels can increase the information of a datum
only by the datum's residual uncertainty given the particle and old label. -/
theorem information_antitone_of_label_refinement (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (datum : Ω → Y) (old : Ω → D) (new : Ω → Z)
    (hrec : Function.FactorsThrough old new) :
    information μ particle datum new - information μ particle datum old ≤
      conditional μ datum (fun ω => (particle ω, old ω)) := by
  have hc := conditional_antitone_of_factorsThrough μ datum old new hrec
  have hn := conditional_nonneg μ (Measurable.of_discrete : Measurable datum)
    (Measurable.of_discrete : Measurable (fun ω => (particle ω, new ω)))
  rw [information_symm μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable datum) (Measurable.of_discrete : Measurable new),
    information_symm μ (Measurable.of_discrete : Measurable particle)
      (Measurable.of_discrete : Measurable datum) (Measurable.of_discrete : Measurable old),
    information_eq_conditional, information_eq_conditional]
  linarith

end Refinement

section ChangingFrames

variable {Ω T F0 C0 F1 C1 E0 E1 : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [Fintype T] [MeasurableSingletonClass T]
  [MeasurableSpace F0] [Fintype F0] [MeasurableSingletonClass F0]
  [MeasurableSpace C0] [Fintype C0] [MeasurableSingletonClass C0]
  [MeasurableSpace F1] [Fintype F1] [MeasurableSingletonClass F1]
  [MeasurableSpace C1] [Fintype C1] [MeasurableSingletonClass C1]
  [MeasurableSpace E0] [Fintype E0] [MeasurableSingletonClass E0]
  [MeasurableSpace E1] [Fintype E1] [MeasurableSingletonClass E1]

/-- The data/label mixed rectangle bound in the form needed for a frame
change. The old data may be replaced in the new label frame at bounded
ambiguity. Only the two indicated recovery directions are needed. -/
theorem data_label_mixed_information_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (fine0 : Ω → F0) (coarse0 : Ω → C0)
    (fine1 : Ω → F1) (coarse1 : Ω → C1) (label0 : Ω → E0) (label1 : Ω → E1)
    (hdata : Function.FactorsThrough coarse0 fine0)
    (hlabel : Function.FactorsThrough label0 label1) :
    information μ particle fine1 label1 - information μ particle coarse1 label1 -
        information μ particle fine0 label0 + information μ particle coarse0 label0 ≤
      conditional μ fine0 (fun ω => (particle ω, coarse0 ω, label0 ω)) +
        conditional μ fine1 (fun ω => (fine0 ω, label1 ω)) +
        conditional μ coarse0 (fun ω => (coarse1 ω, label1 ω)) := by
  have hbase : Function.FactorsThrough (fun ω => (coarse0 ω, label0 ω))
      (fun ω => (coarse0 ω, label1 ω)) := by
    intro ω ω' h
    obtain ⟨hc, hl⟩ := Prod.mk.inj h
    exact Prod.ext hc (hlabel hl)
  have hmix := information_antitone_of_label_refinement μ particle fine0
    (fun ω => (coarse0 ω, label0 ω)) (fun ω => (coarse0 ω, label1 ω)) hbase
  rw [← information_increment_of_coarsening μ particle fine0 coarse0 label1 hdata,
    ← information_increment_of_coarsening μ particle fine0 coarse0 label0 hdata] at hmix
  have hf := information_comparison μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable fine1) (Measurable.of_discrete : Measurable fine0)
    (Measurable.of_discrete : Measurable label1)
  have hc := information_comparison μ (Measurable.of_discrete : Measurable particle)
    (Measurable.of_discrete : Measurable coarse0) (Measurable.of_discrete : Measurable coarse1)
    (Measurable.of_discrete : Measurable label1)
  linarith

/-- For exact data the only errors in a data/label rectangle are the
bounded ambiguities from replacing the old frame by the new frame. -/
theorem data_label_mixed_information_le_frame_errors (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (particle : Ω → T) (fine0 : Ω → F0) (coarse0 : Ω → C0)
    (fine1 : Ω → F1) (coarse1 : Ω → C1) (label0 : Ω → E0) (label1 : Ω → E1)
    (hdata : Function.FactorsThrough coarse0 fine0)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough fine0 (fun ω => (particle ω, label0 ω))) :
    information μ particle fine1 label1 - information μ particle coarse1 label1 -
        information μ particle fine0 label0 + information μ particle coarse0 label0 ≤
      conditional μ fine1 (fun ω => (fine0 ω, label1 ω)) +
        conditional μ coarse0 (fun ω => (coarse1 ω, label1 ω)) := by
  let : Nonempty F0 := ⟨fine0 (Classical.choice inferInstance)⟩
  have hzero : conditional μ fine0 (fun ω => (particle ω, coarse0 ω, label0 ω)) = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    obtain ⟨hp, hrest⟩ := Prod.mk.inj h
    obtain ⟨_, hl⟩ := Prod.mk.inj hrest
    exact hdet (Prod.ext hp hl)
  have h := data_label_mixed_information_le μ particle fine0 coarse0 fine1 coarse1
    label0 label1 hdata hlabel
  simpa only [hzero, zero_add] using h

end ChangingFrames

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MixedDataProfiles.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Coarsening any collection of coordinates is deterministic. This also
covers refining the two grouped middle coordinates together. -/
lemma dataDepthGrid_monotone_factors {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L L' : Fin d → ℝ) (hL : ∀ k, L k ≤ L' k)
    (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough (finiteGridTag (dataDepthGrid ρ L data))
      (finiteGridTag (dataDepthGrid ρ L' data)) := by
  intro ω ω' h
  have hg := congrArg Subtype.val h
  change dataDepthGrid ρ L' data ω = dataDepthGrid ρ L' data ω' at hg
  apply Subtype.ext
  funext k
  exact scalarDepthBin_nesting hρ hρ1 (hL k) (congrFun hg k)

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Coarsening one data coordinate is deterministic on the actual grid
alphabets, even though those alphabets depend on the depths. -/
lemma dataDepthGrid_coarsening_factors {d : ℕ} {ρ b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ) (i : Fin d) (hb : L i ≤ b)
    (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough (finiteGridTag (dataDepthGrid ρ L data))
      (finiteGridTag (dataDepthGrid ρ (Function.update L i b) data)) := by
  intro ω ω' h
  apply Subtype.ext
  have hg := congrArg Subtype.val h
  change dataDepthGrid ρ (Function.update L i b) data ω =
    dataDepthGrid ρ (Function.update L i b) data ω' at hg
  change dataDepthGrid ρ L data ω = dataDepthGrid ρ L data ω'
  rw [dataDepthGrid_coordinate_quotient hρ hρ1 L i hb data ω,
    dataDepthGrid_coordinate_quotient hρ hρ1 L i hb data ω', hg]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Two singly refined coordinate grids determine the jointly refined
grid exactly. No approximation of cells or exceptional set is needed. -/
lemma dataDepthGrid_join_factors {d : ℕ} (ρ : ℝ) (L : Fin d → ℝ)
    (i j : Fin d) (b c : ℝ) (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough
      (finiteGridTag (dataDepthGrid ρ (Function.update (Function.update L i b) j c) data))
      (fun ω => (finiteGridTag (dataDepthGrid ρ (Function.update L i b) data) ω,
        finiteGridTag (dataDepthGrid ρ (Function.update L j c) data) ω)) := by
  intro ω ω' h
  obtain ⟨hi, hj⟩ := Prod.mk.inj h
  have hi' := congrArg Subtype.val hi
  have hj' := congrArg Subtype.val hj
  change dataDepthGrid ρ (Function.update L i b) data ω =
    dataDepthGrid ρ (Function.update L i b) data ω' at hi'
  change dataDepthGrid ρ (Function.update L j c) data ω =
    dataDepthGrid ρ (Function.update L j c) data ω' at hj'
  apply Subtype.ext
  change dataDepthGrid ρ (Function.update (Function.update L i b) j c) data ω =
    dataDepthGrid ρ (Function.update (Function.update L i b) j c) data ω'
  funext k
  by_cases hkj : k = j
  · subst k
    simpa [dataDepthGrid] using congrFun hj' j
  · simpa [dataDepthGrid, hkj] using congrFun hi' k

/-- Actual finite depth profiles have the data/data mixed sign whenever
the data are determined by the particle and fixed labels. There is no
cardinality assumption on the particle or label alphabet. -/
lemma dataDepthGrid_information_mixed_nonpos (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b c : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : Fin d → ℝ)
    (i j : Fin d) (hb : L i ≤ b) (hc : L j ≤ c) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    gridInformation μ particle Z
        (dataDepthGrid ρ (Function.update (Function.update L i b) j c) data) -
      gridInformation μ particle Z (dataDepthGrid ρ (Function.update L i b) data) -
      gridInformation μ particle Z (dataDepthGrid ρ (Function.update L j c) data) +
      gridInformation μ particle Z (dataDepthGrid ρ L data) ≤ 0 := by
  apply mixed_information_le_of_factorsThrough μ particle Z
    (finiteGridTag (dataDepthGrid ρ L data))
    (finiteGridTag (dataDepthGrid ρ (Function.update L i b) data))
    (finiteGridTag (dataDepthGrid ρ (Function.update L j c) data))
    (finiteGridTag (dataDepthGrid ρ (Function.update (Function.update L i b) j c) data))
    (dataDepthGrid_coarsening_factors hρ hρ1 L i hb data)
    (dataDepthGrid_coarsening_factors hρ hρ1 L j hc data)
    (dataDepthGrid_join_factors ρ L i j b c data)
  intro ω ω' h
  obtain ⟨hp, hrest⟩ := Prod.mk.inj h
  obtain ⟨_, hZ⟩ := Prod.mk.inj hrest
  apply Subtype.ext
  exact congrArg (fun q => fun k => scalarDepthBin ρ ((Function.update L i b) k) (q k))
    (hdata (Prod.ext hp hZ))

/-- Normalizing by log(1/rho) preserves the mixed rectangle sign. -/
lemma finiteDataDepthProfile_mixed_nonpos (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ b c : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : Fin d → ℝ)
    (i j : Fin d) (hb : L i ≤ b) (hc : L j ≤ c) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    finiteDataDepthProfile μ particle Z ρ data (Function.update (Function.update L i b) j c) -
      finiteDataDepthProfile μ particle Z ρ data (Function.update L i b) -
      finiteDataDepthProfile μ particle Z ρ data (Function.update L j c) +
      finiteDataDepthProfile μ particle Z ρ data L ≤ 0 := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h := dataDepthGrid_information_mixed_nonpos μ particle Z hρ hρ1.le L i j hb hc data hdata
  simpa only [finiteDataDepthProfile, ← sub_div, ← add_div] using
    div_nonpos_of_nonpos_of_nonneg h hℓ.le

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- Two depth observations determine their coordinatewise common refinement,
even when each refines several coordinates at once. -/
lemma dataDepthGrid_max_factors {d : ℕ} (ρ : ℝ) (L M : Fin d → ℝ)
    (data : Ω → Fin d → ℝ) :
    Function.FactorsThrough
      (finiteGridTag (dataDepthGrid ρ (fun k => max (L k) (M k)) data))
      (fun ω => (finiteGridTag (dataDepthGrid ρ L data) ω,
        finiteGridTag (dataDepthGrid ρ M data) ω)) := by
  intro ω ω' h
  obtain ⟨hL, hM⟩ := Prod.mk.inj h
  have hL' := congrArg Subtype.val hL
  have hM' := congrArg Subtype.val hM
  apply Subtype.ext
  funext k
  by_cases hLM : L k ≤ M k
  · simpa only [finiteGridTag, dataDepthGrid, max_eq_right hLM] using congrFun hM' k
  · simpa only [finiteGridTag, dataDepthGrid, max_eq_left (le_of_not_ge hLM)] using
      congrFun hL' k

/-- Submodularity on the entire depth lattice. It includes mixed signs
for grouped data, such as the joint middle coordinate at aspect one. -/
lemma dataDepthGrid_information_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L M : Fin d → ℝ) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    gridInformation μ particle Z (dataDepthGrid ρ (fun k => max (L k) (M k)) data) -
      gridInformation μ particle Z (dataDepthGrid ρ L data) -
      gridInformation μ particle Z (dataDepthGrid ρ M data) +
      gridInformation μ particle Z (dataDepthGrid ρ (fun k => min (L k) (M k)) data) ≤ 0 := by
  apply mixed_information_le_of_factorsThrough μ particle Z
    (finiteGridTag (dataDepthGrid ρ (fun k => min (L k) (M k)) data))
    (finiteGridTag (dataDepthGrid ρ L data)) (finiteGridTag (dataDepthGrid ρ M data))
    (finiteGridTag (dataDepthGrid ρ (fun k => max (L k) (M k)) data))
    (dataDepthGrid_monotone_factors hρ hρ1 _ L (fun _ => min_le_left _ _) data)
    (dataDepthGrid_monotone_factors hρ hρ1 _ M (fun _ => min_le_right _ _) data)
    (dataDepthGrid_max_factors ρ L M data)
  intro ω ω' h
  obtain ⟨hp, hrest⟩ := Prod.mk.inj h
  obtain ⟨_, hZ⟩ := Prod.mk.inj hrest
  apply Subtype.ext
  exact congrArg (fun q => fun k => scalarDepthBin ρ (L k) (q k)) (hdata (Prod.ext hp hZ))

lemma finiteDataDepthProfile_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (L M : Fin d → ℝ) (data : Ω → Fin d → ℝ)
    (hdata : Function.FactorsThrough data (fun ω => (particle ω, Z ω))) :
    finiteDataDepthProfile μ particle Z ρ data (fun k => max (L k) (M k)) -
      finiteDataDepthProfile μ particle Z ρ data L -
      finiteDataDepthProfile μ particle Z ρ data M +
      finiteDataDepthProfile μ particle Z ρ data (fun k => min (L k) (M k)) ≤ 0 := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h := dataDepthGrid_information_submodular μ particle Z hρ hρ1.le L M data hdata
  simpa only [finiteDataDepthProfile, ← sub_div, ← add_div] using
    div_nonpos_of_nonpos_of_nonneg h hℓ.le

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/LabelPrefixes.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Since every finite grid datum is a function of the sample, using the
sample as particle makes conditional information exactly conditional entropy. -/
lemma gridInformation_id_eq_gridConditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d e : ℕ} (f : Ω → Fin d → ℤ) (g : Ω → Fin e → ℤ) :
    gridInformation μ id (finiteGridTag g) f = gridConditional μ f g := by
  unfold gridInformation gridConditional
  rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    information_eq_conditional]
  have hz := conditional_eq_zero_of_ae_recovery μ (finiteGridTag f)
    (fun ω => (id ω, finiteGridTag g ω)) Measurable.of_discrete
    (fun p => finiteGridTag f p.1) (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, sub_zero]

lemma gridConditional_self (μ : Measure Ω) {d : ℕ} (f : Ω → Fin d → ℤ) :
    gridConditional μ f f = 0 := by
  exact conditional_eq_zero_of_ae_recovery μ (finiteGridTag f) (finiteGridTag f)
    Measurable.of_discrete id (Filter.Eventually.of_forall fun _ => rfl)

/-- Joint real-depth grid refinements have the sum of the scalar capacities.
No estimate of the entropy of the exact particle labels is used. -/
lemma dataDepthGrid_joint_conditional_capacity (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (data : Ω → Fin d → ℝ) (x y : Fin d → ℝ) (hxy : ∀ i, x i ≤ y i) :
    gridConditional μ (dataDepthGrid ρ y data) (dataDepthGrid ρ x data) ≤
      (∑ i, (y i - x i)) * Real.log (1 / ρ) + (d : ℝ) * Real.log 2 := by
  let coarse := dataDepthGrid ρ x data
  have hinc := coordinate_increment_sum
    (finiteDataDepthProfile μ id (finiteGridTag coarse) ρ data)
    (Real.log 2 / Real.log (1 / ρ))
    (fun L i b hb => finiteDataDepthProfile_coordinate_increment μ id (finiteGridTag coarse)
      hρ hρ1 L i hb data) x y hxy
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hself : gridInformation μ id (finiteGridTag coarse) coarse = 0 := by
    rw [gridInformation_id_eq_gridConditional, gridConditional_self]
  have hmain := hinc.2
  unfold finiteDataDepthProfile at hmain
  change gridInformation μ id (finiteGridTag coarse) (dataDepthGrid ρ y data) /
      Real.log (1 / ρ) - gridInformation μ id (finiteGridTag coarse) coarse /
      Real.log (1 / ρ) ≤ _ at hmain
  rw [hself, zero_div, sub_zero, gridInformation_id_eq_gridConditional] at hmain
  have hs : ∑ i : Fin d, (y i - x i + Real.log 2 / Real.log (1 / ρ)) =
      (∑ i, (y i - x i)) + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ)) := by
    rw [Finset.sum_add_distrib]
    simp
  rw [hs] at hmain
  have hh := (div_le_iff₀ hℓ).mp hmain
  calc
    _ ≤ ((∑ i, (y i - x i)) + (d : ℝ) * (Real.log 2 / Real.log (1 / ρ))) *
        Real.log (1 / ρ) := hh
    _ = _ := by field_simp [hℓ.ne'] <;> ring

/-- The exact common time/orientation prefix at the matched label clock. -/
noncomputable def matchedLabelGrid (ρ m v : ℝ) (time normal : Ω → ℝ)
    (ω : Ω) : Fin 2 → ℤ :=
  dataDepthGrid ρ ![v, m * v] (fun ω => ![time ω, normal ω]) ω

lemma matchedLabelGrid_conditional_capacity (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ m a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) :
    gridConditional μ (matchedLabelGrid ρ m b time normal)
      (matchedLabelGrid ρ m a time normal) ≤
      (1 + m) * (b - a) * Real.log (1 / ρ) + 2 * Real.log 2 := by
  have hh := dataDepthGrid_joint_conditional_capacity μ hρ hρ1
    (fun ω => ![time ω, normal ω]) ![a, m * a] ![b, m * b] (by
      intro i
      fin_cases i
      · exact hab
      · exact mul_le_mul_of_nonneg_left hab hm)
  change gridConditional μ (matchedLabelGrid ρ m b time normal)
    (matchedLabelGrid ρ m a time normal) ≤ _ at hh
  norm_num only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat, Nat.cast_succ, Nat.cast_zero, zero_add] at hh
  convert hh using 1 <;> ring

lemma matchedLabelGrid_factors {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) :
    Function.FactorsThrough (finiteGridTag (matchedLabelGrid ρ m a time normal))
      (finiteGridTag (matchedLabelGrid ρ m b time normal)) := by
  apply dataDepthGrid_monotone_factors hρ hρ1
  intro i
  fin_cases i
  · exact hab
  · exact mul_le_mul_of_nonneg_left hab hm

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/LabelContinuity.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section

variable {Ω T D0 D1 E0 E1 : Type*}
  [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype D0] [MeasurableSpace D0] [MeasurableSingletonClass D0]
  [Fintype D1] [MeasurableSpace D1] [MeasurableSingletonClass D1]
  [Fintype E0] [MeasurableSpace E0] [MeasurableSingletonClass E0]
  [Fintype E1] [MeasurableSpace E1] [MeasurableSingletonClass E1]

/-- Advancing nested labels costs their conditional entropy plus the two
physical-frame recovery errors, on the same original probability law. -/
lemma full_observation_label_increment_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) (oldData : Ω → D0) (newData : Ω → D1)
    (oldLabel : Ω → E0) (newLabel : Ω → E1)
    (hnest : Function.FactorsThrough oldLabel newLabel) {cap err0 err1 : ℝ}
    (hcap : conditional μ newLabel oldLabel ≤ cap)
    (hback : conditional μ oldData (fun ω => (newData ω, newLabel ω)) ≤ err0)
    (hforward : conditional μ newData (fun ω => (oldData ω, newLabel ω)) ≤ err1) :
    -err0 ≤ mutualInformation μ particle (fun ω => (newData ω, newLabel ω)) -
        mutualInformation μ particle (fun ω => (oldData ω, oldLabel ω)) ∧
      mutualInformation μ particle (fun ω => (newData ω, newLabel ω)) -
        mutualInformation μ particle (fun ω => (oldData ω, oldLabel ω)) ≤ cap + err1 := by
  let oldObs := fun ω => (oldData ω, oldLabel ω)
  let newObs := fun ω => (newData ω, newLabel ω)
  let : Nonempty E0 := ⟨oldLabel (Classical.choice inferInstance)⟩
  have hz : conditional μ oldLabel newObs = 0 := by
    apply conditional_eq_zero_of_factorsThrough μ _ _ Measurable.of_discrete
    intro ω ω' h
    exact hnest (congrArg Prod.snd h)
  have hold : conditional μ oldObs newObs ≤ err0 := by
    have hc := conditional_chain μ
      (Measurable.of_discrete : Measurable oldData)
      (Measurable.of_discrete : Measurable oldLabel)
      (Measurable.of_discrete : Measurable newObs)
    have hm := conditional_monotone μ
      (Measurable.of_discrete : Measurable oldData)
      (Measurable.of_discrete : Measurable oldLabel)
      (Measurable.of_discrete : Measurable newObs)
    rw [hz] at hc
    change conditional μ oldObs newObs = _ at hc
    change conditional μ oldData newObs ≤ err0 at hback
    linarith
  have hnew : conditional μ newObs oldObs ≤ cap + err1 := by
    have hc := conditional_chain μ
      (Measurable.of_discrete : Measurable newData)
      (Measurable.of_discrete : Measurable newLabel)
      (Measurable.of_discrete : Measurable oldObs)
    have hl := conditional_antitone_of_factorsThrough μ newLabel oldLabel oldObs (by
      intro ω ω' h
      exact congrArg Prod.snd h)
    have hd := conditional_antitone_of_factorsThrough μ newData
      (fun ω => (oldData ω, newLabel ω)) (fun ω => (newLabel ω, oldObs ω)) (by
        intro ω ω' h
        exact Prod.ext (congrArg (fun q => q.2.1) h) (congrArg Prod.fst h))
    change conditional μ newObs oldObs = _ at hc
    linarith
  have h0 := mutual_information_comparison μ particle oldObs newObs
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  have h1 := mutual_information_comparison μ particle newObs oldObs
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  constructor <;> linarith

end

section MatchedClock

variable {Ω T : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]

/-- The label-coordinate modulus for actual matched prefix observations.
Only the physical frame recovery hypotheses remain for geometry to supply. -/
lemma finiteObservationDepthProfile_label_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → T) {d : ℕ} {ρ m a b err : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) (oldData newData : Ω → Fin d → ℝ) (L : Fin d → ℝ)
    (hback : conditional μ (finiteGridTag (dataDepthGrid ρ L oldData))
      (fun ω => (finiteGridTag (dataDepthGrid ρ L newData) ω,
        finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ err)
    (hforward : conditional μ (finiteGridTag (dataDepthGrid ρ L newData))
      (fun ω => (finiteGridTag (dataDepthGrid ρ L oldData) ω,
        finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ err) :
    -err / Real.log (1 / ρ) ≤
      finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m b time normal))
          ρ newData L -
        finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m a time normal))
          ρ oldData L ∧
      finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m b time normal))
          ρ newData L -
        finiteObservationDepthProfile μ particle (finiteGridTag (matchedLabelGrid ρ m a time normal))
          ρ oldData L ≤
        (1 + m) * (b - a) + (2 * Real.log 2 + err) / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hh := full_observation_label_increment_bounds μ particle
    (finiteGridTag (dataDepthGrid ρ L oldData)) (finiteGridTag (dataDepthGrid ρ L newData))
    (finiteGridTag (matchedLabelGrid ρ m a time normal))
    (finiteGridTag (matchedLabelGrid ρ m b time normal))
    (matchedLabelGrid_factors hρ hρ1.le hm hab time normal)
    (matchedLabelGrid_conditional_capacity μ hρ hρ1 hm hab time normal) hback hforward
  unfold finiteObservationDepthProfile
  rw [← sub_div]
  constructor
  · exact div_le_div_of_nonneg_right hh.1 hℓ.le
  · apply (div_le_iff₀ hℓ).mpr
    calc
      _ ≤ (1 + m) * (b - a) * Real.log (1 / ρ) + 2 * Real.log 2 + err := hh.2
      _ = _ := by field_simp [hℓ.ne'] <;> ring

end MatchedClock

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/JointModulus.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

/-- Separate the final label coordinate from the data depths. -/
def depthTimeSplit {d : ℕ} (x : Fin (d + 1) → ℝ) : (Fin d → ℝ) × ℝ :=
  (fun i => x i.castSucc, x (Fin.last d))

lemma depthTimeSplit_dist_le {d : ℕ} (x y : Fin (d + 1) → ℝ) :
    dist (depthTimeSplit x) (depthTimeSplit y) ≤ dist x y := by
  rw [Prod.dist_eq]
  apply max_le
  · change ‖(fun i : Fin d => x i.castSucc) - (fun i => y i.castSucc)‖ ≤ ‖x - y‖
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr
    intro i
    exact norm_le_pi_norm (x - y) i.castSucc
  · simpa only [depthTimeSplit, dist_eq_norm, Pi.sub_apply] using
      norm_le_pi_norm (x - y) (Fin.last d)

/-- Data capacities hold without an admissibility restriction. Thus two
admissible observations can be compared at their common finer label clock;
the same modulus holds on all closed faces of the depth domain. -/
lemma joint_profile_modulus {d : ℕ}
    (F : (Fin d → ℝ) → ℝ → ℝ) (S : Set ((Fin d → ℝ) × ℝ))
    {k eData eLabel : ℝ} (hk : 0 ≤ k)
    (hdata : ∀ v x y, |F x v - F y v| ≤ (d : ℝ) * dist x y + eData)
    (hlabel : ∀ L a b, (L, a) ∈ S → a ≤ b →
      -eLabel ≤ F L b - F L a ∧ F L b - F L a ≤ k * (b - a) + eLabel)
    (x y : (Fin d → ℝ) × ℝ) (hx : x ∈ S) (hy : y ∈ S) :
    |F x.1 x.2 - F y.1 y.2| ≤
      ((d : ℝ) + k) * dist x y + eData + eLabel := by
  have hone (x y : (Fin d → ℝ) × ℝ) (hx : x ∈ S) (hy : y ∈ S) :
      F x.1 x.2 - F y.1 y.2 ≤
        (d : ℝ) * dist x.1 y.1 + k * |x.2 - y.2| + eData + eLabel := by
    by_cases hab : x.2 ≤ y.2
    · have hc := (hlabel x.1 x.2 y.2 hx hab).1
      have hd := (abs_le.mp (hdata y.2 x.1 y.1)).2
      have hkabs := mul_nonneg hk (abs_nonneg (x.2 - y.2))
      linarith
    · have hab' : y.2 ≤ x.2 := le_of_not_ge hab
      have hc := (hlabel y.1 y.2 x.2 hy hab').2
      have hd := (abs_le.mp (hdata x.2 x.1 y.1)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hab')]
      linarith
  have hxy := hone x y hx hy
  have hyx := hone y x hy hx
  rw [dist_comm y.1 x.1, abs_sub_comm y.2 x.2] at hyx
  have habs : |F x.1 x.2 - F y.1 y.2| ≤
      (d : ℝ) * dist x.1 y.1 + k * |x.2 - y.2| + eData + eLabel :=
    abs_le.mpr ⟨by linarith, hxy⟩
  have hd : dist x.1 y.1 ≤ dist x y := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hv : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, Real.dist_eq]
    exact le_max_right _ _
  have hdd := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have hvv := mul_le_mul_of_nonneg_left hv hk
  nlinarith

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ClockProfile.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

/-- The actual finite full observation at all four data depths and the
common matched time/orientation label clock. -/
noncomputable def finiteClockProfile {Ω I : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) (particle : Ω → I) (ρ m : ℝ) (time normal : Ω → ℝ)
    (data : ℝ → Ω → Fin 4 → ℝ) (z : Fin 5 → ℝ) : ℝ :=
  finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m (depthTimeSplit z).2 time normal)) ρ
    (data (depthTimeSplit z).2) (depthTimeSplit z).1

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Actual finite matched observations have one dimension-only modulus
on every domain where the two physical frame recoveries hold. -/
lemma finiteClockProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ m K : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m)
    (time normal : Ω → ℝ) (data : ℝ → Ω → Fin 4 → ℝ)
    (S : Set ((Fin 4 → ℝ) × ℝ))
    (hrec : ∀ L a b, (L, a) ∈ S → a ≤ b →
      conditional μ (finiteGridTag (dataDepthGrid ρ L (data a)))
          (fun ω => (finiteGridTag (dataDepthGrid ρ L (data b)) ω,
            finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ K ∧
        conditional μ (finiteGridTag (dataDepthGrid ρ L (data b)))
          (fun ω => (finiteGridTag (dataDepthGrid ρ L (data a)) ω,
            finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤ K)
    (x y : Fin 5 → ℝ) (hx : depthTimeSplit x ∈ S) (hy : depthTimeSplit y ∈ S) :
    |finiteClockProfile μ particle ρ m time normal data x -
        finiteClockProfile μ particle ρ m time normal data y| ≤
      (5 + m) * dist x y + (6 * Real.log 2 + K) / Real.log (1 / ρ) := by
  let F (L : Fin 4 → ℝ) (v : ℝ) := finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m v time normal)) ρ (data v) L
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdata (v : ℝ) (L L' : Fin 4 → ℝ) :
      |F L v - F L' v| ≤ 4 * dist L L' + 4 * (Real.log 2 / Real.log (1 / ρ)) := by
    simpa only [Nat.cast_ofNat] using finiteObservationDepthProfile_modulus μ particle
      (finiteGridTag (matchedLabelGrid ρ m v time normal)) hρ hρ1 (data v) L L'
  have hlabel (L : Fin 4 → ℝ) (a b : ℝ) (hS : (L, a) ∈ S) (hab : a ≤ b) :
      -((2 * Real.log 2 + K) / Real.log (1 / ρ)) ≤ F L b - F L a ∧
        F L b - F L a ≤ (1 + m) * (b - a) +
          (2 * Real.log 2 + K) / Real.log (1 / ρ) := by
    have hh := finiteObservationDepthProfile_label_increment μ particle hρ hρ1 hm hab
      time normal (data a) (data b) L (hrec L a b hS hab).1 (hrec L a b hS hab).2
    refine ⟨?_, hh.2⟩
    have hs : 0 ≤ (2 * Real.log 2) / Real.log (1 / ρ) :=
      div_nonneg (by positivity) hℓ.le
    rw [add_div]
    have hlower : -K / Real.log (1 / ρ) ≤ F L b - F L a := hh.1
    rw [neg_div] at hlower
    linarith only [hlower, hs]
  have hh := joint_profile_modulus F S (by linarith : 0 ≤ 1 + m) hdata hlabel
    (depthTimeSplit x) (depthTimeSplit y) hx hy
  have hconst : (4 : ℝ) + (1 + m) = 5 + m := by ring
  have herr : 4 * (Real.log 2 / Real.log (1 / ρ)) +
      (2 * Real.log 2 + K) / Real.log (1 / ρ) =
        (6 * Real.log 2 + K) / Real.log (1 / ρ) := by
    field_simp [hℓ.ne'] <;> ring
  rw [Nat.cast_ofNat, hconst, add_assoc, herr] at hh
  change |finiteClockProfile μ particle ρ m time normal data x -
    finiteClockProfile μ particle ρ m time normal data y| ≤ _ at hh
  have hd := mul_le_mul_of_nonneg_left (depthTimeSplit_dist_le x y)
    (by linarith : 0 ≤ 5 + m)
  linarith

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/DataBounds.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

lemma floor_abs_le_nat {x : ℝ} (N : ℕ) (hx : |x| ≤ (N : ℝ)) :
    |⌊x⌋| ≤ (N : ℤ) := by
  exact abs_le.mpr ⟨Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hx).1),
    by simpa using Int.floor_mono (abs_le.mp hx).2⟩

lemma finite_grid_image_card_le {Ω : Type*} [Fintype Ω] {d : ℕ}
    (f : Ω → Fin d → ℤ) (N : ℕ) (hf : ∀ ω k, |f ω k| ≤ (N : ℤ)) :
    (Finset.univ.image f).card ≤ (2 * N + 1) ^ d := by
  have hsub : Finset.univ.image f ⊆ integerGridNeighbors (0 : Fin d → ℤ) N := by
    intro q hq
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hq
    apply mem_integerGridNeighbors_of_abs_le
    intro k
    simpa only [Pi.zero_apply, sub_zero] using hf ω k
  simpa only [card_integerGridNeighbors] using Finset.card_le_card hsub

section

variable {Ω I J : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma finite_mutualInformation_eq_information_unit (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → I) (Y : Ω → J) :
    mutualInformation μ X Y = information μ X Y (fun _ => ()) := by
  have hX := entropy_comp_injective μ (Measurable.of_discrete : Measurable X)
    (fun x : I => (x, ())) (fun _ _ h => congrArg Prod.fst h)
  have hY := entropy_comp_injective μ (Measurable.of_discrete : Measurable Y)
    (fun y : J => (y, ())) (fun _ _ h => congrArg Prod.fst h)
  have hXY := entropy_comp_injective μ
    (Measurable.of_discrete : Measurable (fun ω => (X ω, Y ω)))
    (fun p : I × J => (p.1, p.2, ())) (by
      intro a b h
      exact Prod.ext (congrArg (fun q : I × J × Unit => q.1) h)
        (congrArg (fun q : I × J × Unit => q.2.1) h))
  simp only [Function.comp_def] at hX hY hXY
  unfold mutualInformation information
  rw [hX, hY, hXY, entropy_const μ ()]
  ring

lemma finite_mutualInformation_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → I) (Y : Ω → J) :
    0 ≤ mutualInformation μ X Y ∧ mutualInformation μ X Y ≤ entropy μ Y := by
  constructor
  · rw [finite_mutualInformation_eq_information_unit]
    exact information_nonneg μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
  · have hn := conditional_nonneg μ (Measurable.of_discrete : Measurable Y)
      (Measurable.of_discrete : Measurable X)
    rw [conditional, entropy_swap μ (Measurable.of_discrete : Measurable Y)
      (Measurable.of_discrete : Measurable X)] at hn
    unfold mutualInformation
    linarith

lemma gridInformation_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (f : Ω → Fin d → ℤ) :
    0 ≤ gridInformation μ particle Z f :=
  information_nonneg μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete

/-- A bounded grid observation bounds particle information independently
of the number of exact particles and labels. -/
lemma gridInformation_le_log_of_grid_bound (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} (f : Ω → Fin d → ℤ) (N : ℕ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |f ω k| ≤ (N : ℤ)) :
    gridInformation μ particle Z f ≤ Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  let : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  have hinfo : gridInformation μ particle Z f ≤ conditional μ (finiteGridTag f) Z := by
    unfold gridInformation
    rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      information_eq_conditional]
    exact sub_le_self _ (conditional_nonneg μ Measurable.of_discrete Measurable.of_discrete)
  apply hinfo.trans (conditional_le_grid_ambiguity μ (finiteGridTag f) Z
    Subtype.val (fun _ => (0 : Fin d → ℤ)) Subtype.val_injective N ?_)
  filter_upwards [hbound] with ω hω k
  change |f ω k - (0 : ℤ)| ≤ (N : ℤ)
  simpa only [sub_zero] using hω k

lemma finiteDataDepthProfile_zero_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ) (N : ℕ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |data ω k| ≤ (N : ℝ)) :
    0 ≤ finiteDataDepthProfile μ particle Z ρ data 0 ∧
      finiteDataDepthProfile μ particle Z ρ data 0 ≤
        Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hb : ∀ᵐ ω ∂μ, ∀ k, |dataDepthGrid ρ 0 data ω k| ≤ (N : ℤ) := by
    filter_upwards [hbound] with ω hω k
    simpa only [dataDepthGrid, Pi.zero_apply, scalarDepthBin, parameterDepthLevel_zero,
      pow_zero, one_mul] using floor_abs_le_nat N (hω k)
  exact ⟨div_nonneg (gridInformation_nonneg μ particle Z _) hℓ.le,
    div_le_div_of_nonneg_right (gridInformation_le_log_of_grid_bound μ particle Z _ N hb) hℓ.le⟩

/-- Bounded physical data supply the anchor required by profile compactness
at every precision with log(1/rho) at least one. -/
lemma finiteDataDepthProfile_zero_abs_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hℓ : 1 ≤ Real.log (1 / ρ))
    (data : Ω → Fin d → ℝ) (N : ℕ)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |data ω k| ≤ (N : ℝ)) :
    |finiteDataDepthProfile μ particle Z ρ data 0| ≤
      Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  have hh := finiteDataDepthProfile_zero_bounds μ particle Z hρ hρ1 data N hbound
  have hlog : 0 ≤ Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
    apply Real.log_nonneg
    have hp : 0 < (2 * N + 1) ^ d := by positivity
    exact_mod_cast (Nat.succ_le_of_lt hp)
  rw [abs_of_nonneg hh.1]
  apply hh.2.trans
  exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hℓ)).mpr
    (le_mul_of_one_le_right hlog hℓ)

/-- The full profile has a bounded anchor when the initial label alphabet
is bounded, independently of the exact particle alphabet. -/
lemma finiteObservationDepthProfile_zero_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (Z : Ω → J) {d : ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (data : Ω → Fin d → ℝ) (N K : ℕ)
    (hcard : Fintype.card J ≤ K)
    (hbound : ∀ᵐ ω ∂μ, ∀ k, |data ω k| ≤ (N : ℝ)) :
    0 ≤ finiteObservationDepthProfile μ particle Z ρ data 0 ∧
      finiteObservationDepthProfile μ particle Z ρ data 0 ≤
        (Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) + Real.log K) / Real.log (1 / ρ) := by
  let : Nonempty J := ⟨Z (Classical.choice inferInstance)⟩
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have hlabel : mutualInformation μ particle Z ≤ Real.log K := by
    calc
      _ ≤ entropy μ Z := (finite_mutualInformation_bounds μ particle Z).2
      _ ≤ Real.log (Fintype.card J) := entropy_le_log_card μ Z
      _ ≤ _ := Real.log_le_log (by exact_mod_cast (Fintype.card_pos (α := J)))
        (by exact_mod_cast hcard)
  constructor
  · exact div_nonneg (finite_mutualInformation_bounds μ particle
      (fun ω => (finiteGridTag (dataDepthGrid ρ 0 data) ω, Z ω))).1 hℓ.le
  · rw [finiteObservationDepthProfile_eq]
    have hd := (finiteDataDepthProfile_zero_bounds μ particle Z hρ hρ1 data N hbound).2
    have hl := div_le_div_of_nonneg_right hlabel hℓ.le
    rw [add_div]
    linarith

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedFrames.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

/-- The exact slope-chart coordinates of Section 6. -/
def particleFrame (c R : ℝ) (V A : ℂ) : Fin 4 → ℝ :=
  ![V.re, A.re + c * V.re, V.im - R * V.re,
    A.im + c * V.im - R * (A.re + c * V.re)]

lemma particleFrame_eq_blockShear (c R : ℝ) (V A : ℂ) :
    particleFrame c R V A = blockShear c (-R) ![V.re, A.re, V.im, A.im] := by
  ext k
  fin_cases k <;> simp [particleFrame, blockShear] <;> ring

/-- Frame differences use the difference of the two time/normal labels. -/
lemma particleFrame_change (c₀ R₀ c₁ R₁ : ℝ) (V A : ℂ) :
    particleFrame c₁ R₁ V A =
      blockShear (c₁ - c₀) (R₀ - R₁) (particleFrame c₀ R₀ V A) := by
  rw [particleFrame_eq_blockShear, particleFrame_eq_blockShear]
  rw [blockShear_comp]
  congr 1 <;> ring

/-- Matched boxes have side lengths `(s, s*t, s*r, s*t*r)`. -/
def matchedDilation (s t r : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![s * p 0, (s * t) * p 1, (s * r) * p 2, (s * t * r) * p 3]

noncomputable def matchedNormalization (s t r : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p 0 / s, p 1 / (s * t), p 2 / (s * r), p 3 / (s * t * r)]

lemma matchedNormalization_dilation {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (p : Fin 4 → ℝ) :
    matchedNormalization s t r (matchedDilation s t r p) = p := by
  ext k
  fin_cases k <;> simp [matchedNormalization, matchedDilation, hs, ht, hr]

lemma matchedDilation_normalization {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (p : Fin 4 → ℝ) :
    matchedDilation s t r (matchedNormalization s t r p) = p := by
  ext k
  fin_cases k <;> simp [matchedNormalization, matchedDilation, mul_div_cancel₀, hs, ht, hr]

/-- Matching the four side lengths conjugates the physical shear to the
normalized shear exactly. -/
lemma matchedDilation_shear (s t r c n : ℝ) (p : Fin 4 → ℝ) :
    matchedDilation s t r (blockShear c n p) =
      blockShear (t * c) (r * n) (matchedDilation s t r p) := by
  ext k
  fin_cases k <;> simp [matchedDilation, blockShear] <;> ring

lemma matchedNormalization_shear {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (c n : ℝ) (p : Fin 4 → ℝ) :
    matchedNormalization s t r (blockShear c n p) =
      blockShear (c / t) (n / r) (matchedNormalization s t r p) := by
  have hh := matchedDilation_shear s t r (c / t) (n / r)
    (matchedNormalization s t r p)
  rw [matchedDilation_normalization hs ht hr] at hh
  simp only [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ hr] at hh
  rw [← hh, matchedNormalization_dilation hs ht hr]

/-- A common pre-label center must itself be transformed at the advanced
label. With that center convention the normalized map is an exact shear. -/
lemma matched_frame_normalization {s t r : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    (hr : r ≠ 0) (c₀ R₀ c₁ R₁ : ℝ) (V A : ℂ) (center : Fin 4 → ℝ) :
    matchedNormalization s t r
      (particleFrame c₁ R₁ V A - blockShear (c₁ - c₀) (R₀ - R₁) center) =
      blockShear ((c₁ - c₀) / t) ((R₀ - R₁) / r)
        (matchedNormalization s t r (particleFrame c₀ R₀ V A - center)) := by
  rw [particleFrame_change c₀ R₀ c₁ R₁, ← blockShear_sub,
    matchedNormalization_shear hs ht hr]

lemma matchedDilation_rpow {ε : ℝ} (hε : 0 < ε) (i u m : ℝ) (p : Fin 4 → ℝ) :
    matchedDilation (ε ^ i) (ε ^ u) (ε ^ (m * u)) p =
      ![ε ^ i * p 0, ε ^ (i + u) * p 1, ε ^ (i + m * u) * p 2,
        ε ^ (i + (1 + m) * u) * p 3] := by
  rw [show i + (1 + m) * u = (i + u) + m * u by ring]
  ext k
  fin_cases k <;> simp [matchedDilation, Real.rpow_add hε, mul_assoc]

/-- The matched-clock side lengths are positive at every real depth, so the
normalization identities apply without extra depth restrictions. -/
lemma matched_frame_normalization_rpow {ε : ℝ} (hε : 0 < ε)
    (i u m c₀ R₀ c₁ R₁ : ℝ) (V A : ℂ) (center : Fin 4 → ℝ) :
    matchedNormalization (ε ^ i) (ε ^ u) (ε ^ (m * u))
      (particleFrame c₁ R₁ V A - blockShear (c₁ - c₀) (R₀ - R₁) center) =
      blockShear ((c₁ - c₀) / ε ^ u) ((R₀ - R₁) / ε ^ (m * u))
        (matchedNormalization (ε ^ i) (ε ^ u) (ε ^ (m * u))
          (particleFrame c₀ R₀ V A - center)) := by
  exact matched_frame_normalization (Real.rpow_pos_of_pos hε _).ne'
    (Real.rpow_pos_of_pos hε _).ne' (Real.rpow_pos_of_pos hε _).ne' _ _ _ _ _ _ _

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/PhysicalProfileBounds.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open scoped Classical

lemma particleFrame_abs_le {c R D : ℝ} {V A : ℂ}
    (hc : |c| ≤ 1) (hR : |R| ≤ 1) (hV : ‖V‖ ≤ D) (hA : ‖A‖ ≤ D) :
    ∀ k, |particleFrame c R V A k| ≤ 4 * D := by
  have hD : 0 ≤ D := (norm_nonneg V).trans hV
  have hraw : ∀ k : Fin 4, |(![V.re, A.re, V.im, A.im] : Fin 4 → ℝ) k| ≤ D := by
    intro k
    fin_cases k
    · exact (Complex.abs_re_le_norm V).trans hV
    · exact (Complex.abs_re_le_norm A).trans hA
    · exact (Complex.abs_im_le_norm V).trans hV
    · exact (Complex.abs_im_le_norm A).trans hA
  rw [particleFrame_eq_blockShear]
  simpa only [show (1 + (1 : ℝ)) ^ 2 = 4 by norm_num] using
    blockShear_coordinate_bound zero_le_one hD hc (by simpa only [abs_neg] using hR) _ hraw

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

lemma matchedLabelGrid_zero_card_le (ρ m : ℝ) (time normal : Ω → ℝ)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1) :
    (Finset.univ.image (matchedLabelGrid ρ m 0 time normal)).card ≤ 9 := by
  have hf : ∀ ω k, |matchedLabelGrid ρ m 0 time normal ω k| ≤ (1 : ℤ) := by
    intro ω k
    fin_cases k
    · simpa [matchedLabelGrid, dataDepthGrid, scalarDepthBin, parameterDepthLevel_zero] using
        floor_abs_le_nat 1 (by simpa only [Nat.cast_one] using htime ω)
    · simpa [matchedLabelGrid, dataDepthGrid, scalarDepthBin, parameterDepthLevel_zero] using
        floor_abs_le_nat 1 (by simpa only [Nat.cast_one] using hnormal ω)
  simpa using finite_grid_image_card_le (matchedLabelGrid ρ m 0 time normal) 1 hf

/-- Bounded physical particles and the initial common prefix give a
uniform anchor for the full profile, with no particle-alphabet term. -/
lemma physical_profile_initial_anchor (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hℓ : 1 ≤ Real.log (1 / ρ))
    (time normal c R : Ω → ℝ) (V A : Ω → ℂ) (N : ℕ)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1)
    (hc : ∀ ω, |c ω| ≤ 1) (hR : ∀ ω, |R ω| ≤ 1)
    (hV : ∀ ω, ‖V ω‖ ≤ (N : ℝ)) (hA : ∀ ω, ‖A ω‖ ≤ (N : ℝ)) :
    |finiteObservationDepthProfile μ particle
      (finiteGridTag (matchedLabelGrid ρ m 0 time normal)) ρ
      (fun ω => particleFrame (c ω) (R ω) (V ω) (A ω)) 0| ≤
        Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 := by
  have hcard : Fintype.card (Finset.univ.image (matchedLabelGrid ρ m 0 time normal)) ≤ 9 := by
    simpa using matchedLabelGrid_zero_card_le ρ m time normal htime hnormal
  have hdata : ∀ᵐ ω ∂μ, ∀ k,
      |particleFrame (c ω) (R ω) (V ω) (A ω) k| ≤ ((4 * N : ℕ) : ℝ) := by
    apply Filter.Eventually.of_forall
    intro ω k
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      particleFrame_abs_le (hc ω) (hR ω) (hV ω) (hA ω) k
  have hh := finiteObservationDepthProfile_zero_bounds μ particle
    (finiteGridTag (matchedLabelGrid ρ m 0 time normal)) hρ hρ1
    (fun ω => particleFrame (c ω) (R ω) (V ω) (A ω)) (4 * N) 9 hcard hdata
  have heq : 2 * (4 * N) + 1 = 8 * N + 1 := by ring
  rw [heq] at hh
  have hlog : 0 ≤ Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 := by
    apply add_nonneg
    · apply Real.log_nonneg
      have hp : 0 < (8 * N + 1) ^ 4 := by positivity
      exact_mod_cast Nat.succ_le_of_lt hp
    · exact Real.log_nonneg (by norm_num)
  rw [abs_of_nonneg hh.1]
  exact hh.2.trans ((div_le_iff₀ (lt_of_lt_of_le zero_lt_one hℓ)).mpr
    (le_mul_of_one_le_right hlog hℓ))

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/FrameGridRecovery.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open scoped Classical

/-- Allow the factor two introduced by rounding each admissible box width
to a dyadic width. The product term then has factor four. -/
lemma blockShear_anisotropic_bound_two {s : Fin 4 → ℝ} {c r δ : ℝ}
    (hs : ∀ k, 0 < s k) (hδ : 0 ≤ δ)
    (hcX : |c| * s 0 ≤ 2 * s 1) (hrX : |r| * s 0 ≤ 2 * s 2)
    (hcW : |c| * s 2 ≤ 2 * s 3) (hrY : |r| * s 1 ≤ 2 * s 3)
    (p : Fin 4 → ℝ) (hp : ∀ k, |p k| ≤ δ * s k) :
    ∀ k, |blockShear c r p k| ≤ 9 * δ * s k := by
  have hmul (a : ℝ) (j k : Fin 4) (ha : |a| * s j ≤ 2 * s k) :
      |a * p j| ≤ 2 * δ * s k := by
    calc
      _ = |a| * |p j| := abs_mul _ _
      _ ≤ |a| * (δ * s j) := mul_le_mul_of_nonneg_left (hp j) (abs_nonneg _)
      _ = δ * (|a| * s j) := by ring
      _ ≤ δ * (2 * s k) := mul_le_mul_of_nonneg_left ha hδ
      _ = _ := by ring
  have hcr : |c * r| * s 0 ≤ 4 * s 3 := by
    calc
      _ = |c| * (|r| * s 0) := by rw [abs_mul]; ring
      _ ≤ |c| * (2 * s 2) := mul_le_mul_of_nonneg_left hrX (abs_nonneg _)
      _ = 2 * (|c| * s 2) := by ring
      _ ≤ 2 * (2 * s 3) := mul_le_mul_of_nonneg_left hcW (by norm_num)
      _ = _ := by ring
  have hcrp : |c * r * p 0| ≤ 4 * δ * s 3 := by
    rw [abs_mul]
    calc
      |c * r| * |p 0| ≤ |c * r| * (δ * s 0) :=
        mul_le_mul_of_nonneg_left (hp 0) (abs_nonneg _)
      _ = δ * (|c * r| * s 0) := by ring
      _ ≤ δ * (4 * s 3) := mul_le_mul_of_nonneg_left hcr hδ
      _ = _ := by ring
  intro k
  fin_cases k
  · change |p 0| ≤ 9 * δ * s 0
    exact (hp 0).trans (by nlinarith [mul_nonneg hδ (hs 0).le])
  · change |p 1 + c * p 0| ≤ 9 * δ * s 1
    exact ((abs_add_le _ _).trans (add_le_add (hp 1) (hmul c 0 1 hcX))).trans
      (by nlinarith [mul_nonneg hδ (hs 1).le])
  · change |p 2 + r * p 0| ≤ 9 * δ * s 2
    exact ((abs_add_le _ _).trans (add_le_add (hp 2) (hmul r 0 2 hrX))).trans
      (by nlinarith [mul_nonneg hδ (hs 2).le])
  · change |p 3 + c * p 2 + r * p 1 + c * r * p 0| ≤ 9 * δ * s 3
    calc
      _ ≤ |p 3 + c * p 2 + r * p 1| + |c * r * p 0| := abs_add_le _ _
      _ ≤ (|p 3| + |c * p 2| + |r * p 1|) + |c * r * p 0| := by
        gcongr
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δ * s 3 + 2 * δ * s 3 + 2 * δ * s 3) + 4 * δ * s 3 :=
        add_le_add (add_le_add (add_le_add (hp 3) (hmul c 2 3 hcW))
          (hmul r 1 3 hrY)) hcrp
      _ = _ := by ring

/-- A grid with four independently specified positive widths. -/
noncomputable def boxGridIndex (s : Fin 4 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun k => ⌊p k / s k⌋

noncomputable def boxGridPoint (s : Fin 4 → ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => s k * (boxGridIndex s p k : ℝ)

lemma boxGridPoint_error {s : Fin 4 → ℝ} (hs : ∀ k, 0 < s k)
    (p : Fin 4 → ℝ) (k : Fin 4) : |p k - boxGridPoint s p k| ≤ s k := by
  exact blockGridPoint_error (hs k) p k

/-- The sheared true point and sheared old grid representative meet a
fixed number of new cells. The estimate also applies to the inverse shear. -/
lemma boxShear_rounding_bins_close {s : Fin 4 → ℝ} {c r : ℝ}
    (hs : ∀ k, 0 < s k)
    (hcX : |c| * s 0 ≤ 2 * s 1) (hrX : |r| * s 0 ≤ 2 * s 2)
    (hcW : |c| * s 2 ≤ 2 * s 3) (hrY : |r| * s 1 ≤ 2 * s 3)
    (p : Fin 4 → ℝ) (k : Fin 4) :
    |boxGridIndex s (blockShear c r p) k -
      boxGridIndex s (blockShear c r (boxGridPoint s p)) k| ≤ (9 : ℤ) := by
  have hh := blockShear_anisotropic_bound_two hs zero_le_one hcX hrX hcW hrY
    (p - boxGridPoint s p) (fun j => by simpa using boxGridPoint_error hs p j) k
  rw [blockShear_sub] at hh
  simp only [Pi.sub_apply, mul_one] at hh
  have hreal : |blockShear c r p k / s k -
      blockShear c r (boxGridPoint s p) k / s k| ≤ (9 : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos (hs k)]
    exact (div_le_iff₀ (hs k)).mpr hh
  have hb := Finset.mem_Icc.mp (floor_mem_integer_neighbors 9 hreal)
  change |⌊blockShear c r p k / s k⌋ -
    ⌊blockShear c r (boxGridPoint s p) k / s k⌋| ≤ (9 : ℤ)
  rw [abs_le]
  constructor <;> omega

section Entropy

variable {Ω E : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]

/-- Conditional on the refined label, a frame change costs at most the
fixed logarithm of 19^4 cells. The old label may be arbitrarily rare. -/
lemma boxShear_grid_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → E) (c r : E → ℝ) (s : Fin 4 → ℝ) (hs : ∀ k, 0 < s k)
    (data : Ω → Fin 4 → ℝ)
    (hbox : ∀ ω, (|c (label ω)| * s 0 ≤ 2 * s 1) ∧
      (|r (label ω)| * s 0 ≤ 2 * s 2) ∧ (|c (label ω)| * s 2 ≤ 2 * s 3) ∧
      (|r (label ω)| * s 1 ≤ 2 * s 3)) :
    Submission.Lib.BR3PacketFinite.Information.conditional μ
      (finiteGridTag (fun ω => boxGridIndex s
        (blockShear (c (label ω)) (r (label ω)) (data ω))))
      (fun ω => (finiteGridTag (fun v => boxGridIndex s (data v)) ω, label ω)) ≤
      Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  let f := fun ω => boxGridIndex s (blockShear (c (label ω)) (r (label ω)) (data ω))
  let g := fun ω => boxGridIndex s (data ω)
  let : Nonempty (Finset.univ.image f) := ⟨finiteGridTag f (Classical.choice inferInstance)⟩
  let decode : (Finset.univ.image g) × E → Fin 4 → ℤ := fun q =>
    boxGridIndex s (blockShear (c q.2) (r q.2) (fun k => s k * (q.1.val k : ℝ)))
  apply conditional_le_grid_ambiguity μ (finiteGridTag f)
    (fun ω => (finiteGridTag g ω, label ω)) Subtype.val decode Subtype.val_injective 9
  apply Filter.Eventually.of_forall
  intro ω k
  obtain ⟨h1, h2, h3, h4⟩ := hbox ω
  exact boxShear_rounding_bins_close hs h1 h2 h3 h4 (data ω) k

end Entropy

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MixedFrames.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

/-- The exact side lengths used by the nested data grids. -/
noncomputable def dataGridWidths (ρ : ℝ) (L : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun k => ((2 : ℝ) ^ parameterDepthLevel ρ (L k))⁻¹

lemma dataGridWidths_pos (ρ : ℝ) (L : Fin 4 → ℝ) (k : Fin 4) :
    0 < dataGridWidths ρ L k := by
  exact inv_pos.mpr (pow_pos (by norm_num) _)

lemma boxGridIndex_dataGridWidths (ρ : ℝ) (L : Fin 4 → ℝ) (p : Fin 4 → ℝ) :
    boxGridIndex (dataGridWidths ρ L) p = fun k => scalarDepthBin ρ (L k) (p k) := by
  funext k
  simp only [boxGridIndex, dataGridWidths, scalarDepthBin, div_inv_eq_mul, mul_comm]

/-- The four side comparisons, with the exact factor needed for dyadic
rounding of admissible real depths. -/
def DataGridShearBound (ρ : ℝ) (L : Fin 4 → ℝ) (c r : ℝ) : Prop :=
  (|c| * dataGridWidths ρ L 0 ≤ 2 * dataGridWidths ρ L 1) ∧
  (|r| * dataGridWidths ρ L 0 ≤ 2 * dataGridWidths ρ L 2) ∧
  (|c| * dataGridWidths ρ L 2 ≤ 2 * dataGridWidths ρ L 3) ∧
  (|r| * dataGridWidths ρ L 1 ≤ 2 * dataGridWidths ρ L 3)

lemma DataGridShearBound.neg {ρ : ℝ} {L : Fin 4 → ℝ} {c r : ℝ}
    (h : DataGridShearBound ρ L c r) : DataGridShearBound ρ L (-c) (-r) := by
  simpa only [DataGridShearBound, abs_neg] using h

/-- Equality of the raw grid functions also identifies their actual-image
conditional entropies. The finite image types themselves may change. -/
lemma conditional_finiteGridTag_eq_of_functions
    {Ω E : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSpace E]
    {d k : ℕ} (μ : Measure Ω) (label : Ω → E)
    (f f' : Ω → Fin d → ℤ) (g g' : Ω → Fin k → ℤ)
    (hf : f = f') (hg : g = g') :
    conditional μ (finiteGridTag f) (fun ω => (finiteGridTag g ω, label ω)) =
      conditional μ (finiteGridTag f') (fun ω => (finiteGridTag g' ω, label ω)) := by
  cases hf
  cases hg
  rfl

section

variable {Ω I E0 E1 : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype E0] [MeasurableSpace E0] [MeasurableSingletonClass E0]
  [Fintype E1] [MeasurableSpace E1] [MeasurableSingletonClass E1]

/-- Both finite frame observations recover one another at constant entropy
cost when the refined label specifies the shear. -/
lemma dataDepthGrid_frame_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    (label : Ω → E1) (c r : E1 → ℝ) (ρ : ℝ) (L : Fin 4 → ℝ)
    (data0 data1 : Ω → Fin 4 → ℝ)
    (hchange : ∀ ω, data1 ω = blockShear (c (label ω)) (r (label ω)) (data0 ω))
    (hbox : ∀ ω, DataGridShearBound ρ L (c (label ω)) (r (label ω))) :
    conditional μ (finiteGridTag (dataDepthGrid ρ L data1))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data0) ω, label ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) ∧
      conditional μ (finiteGridTag (dataDepthGrid ρ L data0))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data1) ω, label ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  have hplain (data : Ω → Fin 4 → ℝ) :
      (fun ω => boxGridIndex (dataGridWidths ρ L) (data ω)) = dataDepthGrid ρ L data := by
    funext ω
    exact boxGridIndex_dataGridWidths ρ L (data ω)
  constructor
  · have h := boxShear_grid_recovery_entropy μ label c r (dataGridWidths ρ L)
      (dataGridWidths_pos ρ L) data0 hbox
    have hnew : (fun ω => boxGridIndex (dataGridWidths ρ L)
        (blockShear (c (label ω)) (r (label ω)) (data0 ω))) =
        dataDepthGrid ρ L data1 := by
      funext ω
      rw [← hchange ω]
      exact boxGridIndex_dataGridWidths ρ L (data1 ω)
    rw [conditional_finiteGridTag_eq_of_functions μ label _ _ _ _ hnew (hplain data0)] at h
    exact h
  · have h := boxShear_grid_recovery_entropy μ label (fun e => -c e) (fun e => -r e)
      (dataGridWidths ρ L) (dataGridWidths_pos ρ L) data1 (fun ω => (hbox ω).neg)
    have hnew : (fun ω => boxGridIndex (dataGridWidths ρ L)
        (blockShear (-c (label ω)) (-r (label ω)) (data1 ω))) =
        dataDepthGrid ρ L data0 := by
      funext ω
      rw [hchange ω, blockShear_inverse]
      exact boxGridIndex_dataGridWidths ρ L (data0 ω)
    rw [conditional_finiteGridTag_eq_of_functions μ label _ _ _ _ hnew (hplain data1)] at h
    exact h

/-- The actual data/label mixed sign, before normalization. Both corners
of the data refinement obey the admissible box comparisons. The only loss
is two fixed frame-recovery logarithms. -/
lemma dataDepthGrid_label_mixed_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (label0 : Ω → E0) (label1 : Ω → E1) (c r : E1 → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L L' : Fin 4 → ℝ)
    (hL : ∀ k, L k ≤ L' k) (data0 data1 : Ω → Fin 4 → ℝ)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough data0 (fun ω => (particle ω, label0 ω)))
    (hchange : ∀ ω, data1 ω = blockShear (c (label1 ω)) (r (label1 ω)) (data0 ω))
    (hbox : ∀ ω, DataGridShearBound ρ L (c (label1 ω)) (r (label1 ω)))
    (hbox' : ∀ ω, DataGridShearBound ρ L' (c (label1 ω)) (r (label1 ω))) :
    gridInformation μ particle label1 (dataDepthGrid ρ L' data1) -
        gridInformation μ particle label1 (dataDepthGrid ρ L data1) -
        gridInformation μ particle label0 (dataDepthGrid ρ L' data0) +
        gridInformation μ particle label0 (dataDepthGrid ρ L data0) ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  have hdet' : Function.FactorsThrough (finiteGridTag (dataDepthGrid ρ L' data0))
      (fun ω => (particle ω, label0 ω)) := by
    intro ω ω' h
    apply Subtype.ext
    exact congrArg (fun q => fun k => scalarDepthBin ρ (L' k) (q k)) (hdet h)
  have h := data_label_mixed_information_le_frame_errors μ particle
    (finiteGridTag (dataDepthGrid ρ L' data0)) (finiteGridTag (dataDepthGrid ρ L data0))
    (finiteGridTag (dataDepthGrid ρ L' data1)) (finiteGridTag (dataDepthGrid ρ L data1))
    label0 label1 (dataDepthGrid_monotone_factors hρ hρ1 L L' hL data0) hlabel hdet'
  have hf := (dataDepthGrid_frame_recovery_entropy μ label1 c r ρ L' data0 data1
    hchange hbox').1
  have hc := (dataDepthGrid_frame_recovery_entropy μ label1 c r ρ L data0 data1
    hchange hbox).2
  exact h.trans (by linarith)

/-- The normalized frame errors vanish with the precision; the geometric
bound is independent of the finite alphabets and of the four depths. -/
lemma finiteDataDepthProfile_label_mixed_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (label0 : Ω → E0) (label1 : Ω → E1) (c r : E1 → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L L' : Fin 4 → ℝ)
    (hL : ∀ k, L k ≤ L' k) (data0 data1 : Ω → Fin 4 → ℝ)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough data0 (fun ω => (particle ω, label0 ω)))
    (hchange : ∀ ω, data1 ω = blockShear (c (label1 ω)) (r (label1 ω)) (data0 ω))
    (hbox : ∀ ω, DataGridShearBound ρ L (c (label1 ω)) (r (label1 ω)))
    (hbox' : ∀ ω, DataGridShearBound ρ L' (c (label1 ω)) (r (label1 ω))) :
    finiteDataDepthProfile μ particle label1 ρ data1 L' -
        finiteDataDepthProfile μ particle label1 ρ data1 L -
        finiteDataDepthProfile μ particle label0 ρ data0 L' +
        finiteDataDepthProfile μ particle label0 ρ data0 L ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h := dataDepthGrid_label_mixed_le μ particle label0 label1 c r hρ hρ1.le
    L L' hL data0 data1 hlabel hdet hchange hbox hbox'
  simpa only [finiteDataDepthProfile, ← sub_div, ← add_div] using
    div_le_div_of_nonneg_right h hℓ.le

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/DyadicBoxWidths.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

/-- The clamped dyadic side length is comparable to the requested side
length after clamping the depth at zero. The constants are uniform over
negative depths as well as positive depths. -/
lemma dyadic_width_bounds {ρ d : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ρ ^ (max d 0) / 2 ≤ ((2 : ℝ) ^ parameterDepthLevel ρ d)⁻¹ ∧
      ((2 : ℝ) ^ parameterDepthLevel ρ d)⁻¹ ≤ ρ ^ (max d 0) := by
  by_cases hd : 0 ≤ d
  · rw [max_eq_left hd]
    have hprec := parameterDepthLevel_precision_comparison hρ hρ1 hd
    rw [Real.rpow_neg hρ.le] at hprec
    let R := ρ ^ d
    let M := (2 : ℝ) ^ parameterDepthLevel ρ d
    have hR : 0 < R := Real.rpow_pos_of_pos hρ _
    have hM : 0 < M := pow_pos (by norm_num) _
    change R⁻¹ ≤ M ∧ M ≤ 2 * R⁻¹ at hprec
    have hlow : 1 ≤ R * M := by
      calc
        1 = R * R⁻¹ := by simp [hR.ne']
        _ ≤ R * M := mul_le_mul_of_nonneg_left hprec.1 hR.le
    have hhigh : R * M ≤ 2 := by
      calc
        _ ≤ R * (2 * R⁻¹) := mul_le_mul_of_nonneg_left hprec.2 hR.le
        _ = 2 := by field_simp
    change R / 2 ≤ M⁻¹ ∧ M⁻¹ ≤ R
    constructor
    · have h : R / 2 ≤ 1 / M := (le_div_iff₀ hM).mpr (by nlinarith)
      simpa only [one_div] using h
    · have h : 1 / M ≤ R := (div_le_iff₀ hM).mpr (by nlinarith)
      simpa only [one_div] using h
  · have hd' : d ≤ 0 := le_of_not_ge hd
    have hcoef : 0 ≤ Real.log (1 / ρ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div hρ).mpr hρ1))
        (Real.log_nonneg (by norm_num))
    have hlevel : parameterDepthLevel ρ d = 0 := by
      apply Nat.ceil_eq_zero.mpr
      exact mul_nonpos_of_nonpos_of_nonneg hd' hcoef
    rw [hlevel, max_eq_right hd']
    norm_num

lemma dataGridWidths_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (L : Fin 4 → ℝ) (k : Fin 4) :
    ρ ^ (max (L k) 0) / 2 ≤ dataGridWidths ρ L k ∧
      dataGridWidths ρ L k ≤ ρ ^ (max (L k) 0) := dyadic_width_bounds hρ hρ1

/-- Exact real-depth admissibility implies a factor-two dyadic side
comparison. Clamping negative depths cannot enlarge the positive depth
difference beyond the nonnegative clock. -/
lemma admissible_dyadic_side_bound {ρ a clock : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hclock : 0 ≤ clock) (ha : |a| ≤ ρ ^ clock) (L : Fin 4 → ℝ)
    (source target : Fin 4) (hdepth : L target - L source ≤ clock) :
    |a| * dataGridWidths ρ L source ≤ 2 * dataGridWidths ρ L target := by
  have hclip : max (L target) 0 ≤ clock + max (L source) 0 := by
    apply max_le
    · linarith [le_max_left (L source) 0]
    · linarith [le_max_right (L source) 0]
  calc
    _ ≤ ρ ^ clock * ρ ^ (max (L source) 0) :=
      mul_le_mul ha (dataGridWidths_bounds hρ hρ1 L source).2
        (dataGridWidths_pos ρ L source).le (Real.rpow_pos_of_pos hρ _).le
    _ = ρ ^ (clock + max (L source) 0) := (Real.rpow_add hρ _ _).symm
    _ ≤ ρ ^ (max (L target) 0) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hclip
    _ ≤ 2 * dataGridWidths ρ L target := by
      linarith [(dataGridWidths_bounds hρ hρ1 L target).1]

/-- All four dyadic box comparisons follow from exactly the closed-sided
depth cone of Section 6. No interior margin is required. -/
lemma dataGridShearBound_of_admissible {ρ c r v m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (hc : |c| ≤ ρ ^ v) (hr : |r| ≤ ρ ^ (m * v)) (L : Fin 4 → ℝ)
    (hYX : L 1 - L 0 ≤ v) (hWX : L 2 - L 0 ≤ m * v)
    (hZW : L 3 - L 2 ≤ v) (hZY : L 3 - L 1 ≤ m * v) :
    DataGridShearBound ρ L c r := by
  exact ⟨admissible_dyadic_side_bound hρ hρ1 hv hc L 0 1 hYX,
    admissible_dyadic_side_bound hρ hρ1 (mul_nonneg hm hv) hr L 0 2 hWX,
    admissible_dyadic_side_bound hρ hρ1 hv hc L 2 3 hZW,
    admissible_dyadic_side_bound hρ hρ1 (mul_nonneg hm hv) hr L 1 3 hZY⟩

section Information

open MeasureTheory

variable {Ω I E0 E1 : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [Fintype E0] [MeasurableSpace E0] [MeasurableSingletonClass E0]
  [Fintype E1] [MeasurableSpace E1] [MeasurableSingletonClass E1]

/-- The data/label rectangle estimate on the exact closed-sided depth
cone. Only the two old-time data corners need cone inequalities. -/
theorem finiteDataDepthProfile_admissible_label_mixed_le
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (label0 : Ω → E0) (label1 : Ω → E1) (c r : E1 → ℝ)
    {ρ v m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hv : 0 ≤ v) (hm : 0 ≤ m)
    (L L' : Fin 4 → ℝ) (hL : ∀ k, L k ≤ L' k) (data0 data1 : Ω → Fin 4 → ℝ)
    (hlabel : Function.FactorsThrough label0 label1)
    (hdet : Function.FactorsThrough data0 (fun ω => (particle ω, label0 ω)))
    (hchange : ∀ ω, data1 ω = blockShear (c (label1 ω)) (r (label1 ω)) (data0 ω))
    (hcoeff : ∀ ω, |c (label1 ω)| ≤ ρ ^ v ∧ |r (label1 ω)| ≤ ρ ^ (m * v))
    (hcone : L 1 - L 0 ≤ v ∧ L 2 - L 0 ≤ m * v ∧
      L 3 - L 2 ≤ v ∧ L 3 - L 1 ≤ m * v)
    (hcone' : L' 1 - L' 0 ≤ v ∧ L' 2 - L' 0 ≤ m * v ∧
      L' 3 - L' 2 ≤ v ∧ L' 3 - L' 1 ≤ m * v) :
    finiteDataDepthProfile μ particle label1 ρ data1 L' -
        finiteDataDepthProfile μ particle label1 ρ data1 L -
        finiteDataDepthProfile μ particle label0 ρ data0 L' +
        finiteDataDepthProfile μ particle label0 ρ data0 L ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) := by
  apply finiteDataDepthProfile_label_mixed_le μ particle label0 label1 c r hρ hρ1
    L L' hL data0 data1 hlabel hdet hchange
  · intro ω
    exact dataGridShearBound_of_admissible hρ hρ1.le hv hm
      (hcoeff ω).1 (hcoeff ω).2 L hcone.1 hcone.2.1 hcone.2.2.1 hcone.2.2.2
  · intro ω
    exact dataGridShearBound_of_admissible hρ hρ1.le hv hm
      (hcoeff ω).1 (hcoeff ω).2 L' hcone'.1 hcone'.2.1 hcone'.2.2.1 hcone'.2.2.2

end Information

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ScalarRepresentatives.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

/-- Left endpoints in the exact common scalar prefix tree. -/
noncomputable def scalarDepthRepresentative (ρ d x : ℝ) : ℝ :=
  (scalarDepthBin ρ d x : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ d

lemma scalarDepthRepresentative_error (ρ d x : ℝ) :
    0 ≤ x - scalarDepthRepresentative ρ d x ∧
      x - scalarDepthRepresentative ρ d x < 1 / (2 : ℝ) ^ parameterDepthLevel ρ d := by
  let q : ℝ := (2 : ℝ) ^ parameterDepthLevel ρ d
  have hq : 0 < q := by dsimp [q]; positivity
  have hlo := Int.floor_le (q * x)
  have hhi := Int.lt_floor_add_one (q * x)
  change 0 ≤ x - (⌊q * x⌋ : ℝ) / q ∧ x - (⌊q * x⌋ : ℝ) / q < 1 / q
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa only [mul_comm] using hlo))
  · have heq : x - (⌊q * x⌋ : ℝ) / q = (q * x - (⌊q * x⌋ : ℝ)) / q := by
      field_simp <;> ring
    rw [heq]
    exact (div_lt_div_iff_of_pos_right hq).mpr (by linarith)

lemma scalarDepthBin_representative (ρ d x : ℝ) :
    scalarDepthBin ρ d (scalarDepthRepresentative ρ d x) = scalarDepthBin ρ d x := by
  unfold scalarDepthRepresentative scalarDepthBin
  rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ parameterDepthLevel ρ d ≠ 0)]
  exact Int.floor_intCast _

lemma scalarDepthRepresentative_nested {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (x : ℝ) :
    scalarDepthRepresentative ρ a (scalarDepthRepresentative ρ b x) =
      scalarDepthRepresentative ρ a x := by
  unfold scalarDepthRepresentative
  congr 1
  exact congrArg (fun z : ℤ => (z : ℝ))
    (scalarDepthBin_nesting hρ hρ1 hab (scalarDepthBin_representative ρ b x))

/-- Both time and orientation representative changes stay inside their
common coarse prefix, with a constant independent of the level jump. -/
lemma scalarDepthRepresentative_change {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a ≤ b) (x : ℝ) :
    0 ≤ scalarDepthRepresentative ρ b x - scalarDepthRepresentative ρ a x ∧
      scalarDepthRepresentative ρ b x - scalarDepthRepresentative ρ a x <
        1 / (2 : ℝ) ^ parameterDepthLevel ρ a := by
  have hh := scalarDepthRepresentative_error ρ a (scalarDepthRepresentative ρ b x)
  rwa [scalarDepthRepresentative_nested hρ hρ1 hab] at hh

lemma parameterDepthLevel_mesh_le {ρ d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 ≤ d) :
    1 / (2 : ℝ) ^ parameterDepthLevel ρ d ≤ ρ ^ d := by
  have hh := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hρ (-d))
    (parameterDepthLevel_precision_comparison hρ hρ1 hd).1
  simpa only [Real.rpow_neg hρ.le, one_div, inv_inv] using hh

lemma scalarDepthRepresentative_change_le {ρ a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) (hab : a ≤ b) (x : ℝ) :
    |scalarDepthRepresentative ρ b x - scalarDepthRepresentative ρ a x| ≤ ρ ^ a := by
  have hh := scalarDepthRepresentative_change hρ hρ1 hab x
  rw [abs_of_nonneg hh.1]
  exact hh.2.le.trans (parameterDepthLevel_mesh_le hρ hρ1 ha)

lemma scalarDepthRepresentative_mono (ρ d : ℝ) :
    Monotone (scalarDepthRepresentative ρ d) := by
  intro x y hxy
  have hq : 0 ≤ (2 : ℝ) ^ parameterDepthLevel ρ d := by positivity
  have hh := Int.floor_mono (mul_le_mul_of_nonneg_left hxy hq)
  change scalarDepthBin ρ d x ≤ scalarDepthBin ρ d y at hh
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr hh) hq

lemma scalarDepthRepresentative_intCast (ρ d : ℝ) (z : ℤ) :
    scalarDepthRepresentative ρ d (z : ℝ) = z := by
  let n := parameterDepthLevel ρ d
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  change (⌊(2 : ℝ) ^ n * (z : ℝ)⌋ : ℝ) / (2 : ℝ) ^ n = z
  have heq : (2 : ℝ) ^ n * (z : ℝ) = (((2 : ℤ) ^ n * z : ℤ) : ℝ) := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  rw [heq, Int.floor_intCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  exact mul_div_cancel_left₀ _ hp

/-- Bounded integer-coordinate charts stay in the same bounded chart at
every common prefix, including the initial clock. -/
lemma scalarDepthRepresentative_abs_le_nat (ρ d x : ℝ) (N : ℕ) (hx : |x| ≤ (N : ℝ)) :
    |scalarDepthRepresentative ρ d x| ≤ (N : ℝ) := by
  have hl := scalarDepthRepresentative_mono ρ d (abs_le.mp hx).1
  have hh := scalarDepthRepresentative_mono ρ d (abs_le.mp hx).2
  have hminus : scalarDepthRepresentative ρ d (-(N : ℝ)) = -(N : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using
      scalarDepthRepresentative_intCast ρ d (-(N : ℤ))
  have hplus : scalarDepthRepresentative ρ d (N : ℝ) = (N : ℝ) := by
    simpa only [Int.cast_natCast] using scalarDepthRepresentative_intCast ρ d (N : ℤ)
  rw [hminus] at hl
  rw [hplus] at hh
  exact abs_le.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hh⟩

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedPrefixData.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory

/-- Decode the actual time endpoint from a matched prefix label. -/
noncomputable def matchedLabelTime (ρ v : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  (q 0 : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ v

/-- Decode the actual slope endpoint from the same matched label. -/
noncomputable def matchedLabelSlope (ρ m v : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  (q 1 : ℝ) / (2 : ℝ) ^ parameterDepthLevel ρ (m * v)

lemma matchedLabelTime_grid {Ω : Type*} (ρ m v : ℝ) (time normal : Ω → ℝ) (ω : Ω) :
    matchedLabelTime ρ v (matchedLabelGrid ρ m v time normal ω) =
      scalarDepthRepresentative ρ v (time ω) := rfl

lemma matchedLabelSlope_grid {Ω : Type*} (ρ m v : ℝ) (time normal : Ω → ℝ) (ω : Ω) :
    matchedLabelSlope ρ m v (matchedLabelGrid ρ m v time normal ω) =
      scalarDepthRepresentative ρ (m * v) (normal ω) := rfl

/-- The four physical observations in the common prefix frame. -/
noncomputable def matchedPrefixData {Ω : Type*} (ρ m v : ℝ)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) : Fin 4 → ℝ :=
  particleFrame (scalarDepthRepresentative ρ v (time ω))
    (scalarDepthRepresentative ρ (m * v) (normal ω)) (V ω) (A ω)

/-- The shear increments are functions of the refined matched label alone. -/
noncomputable def matchedPrefixTimeStep (ρ a b : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  matchedLabelTime ρ b q - scalarDepthRepresentative ρ a (matchedLabelTime ρ b q)

noncomputable def matchedPrefixSlopeStep (ρ m a b : ℝ) (q : Fin 2 → ℤ) : ℝ :=
  scalarDepthRepresentative ρ (m * a) (matchedLabelSlope ρ m b q) -
    matchedLabelSlope ρ m b q

lemma matchedPrefixData_shear {Ω : Type*} {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (hab : a ≤ b)
    (time normal : Ω → ℝ) (V A : Ω → ℂ) (ω : Ω) :
    matchedPrefixData ρ m b time normal V A ω =
      blockShear (matchedPrefixTimeStep ρ a b (matchedLabelGrid ρ m b time normal ω))
        (matchedPrefixSlopeStep ρ m a b (matchedLabelGrid ρ m b time normal ω))
        (matchedPrefixData ρ m a time normal V A ω) := by
  simp only [matchedPrefixData, matchedPrefixTimeStep, matchedPrefixSlopeStep,
    matchedLabelTime_grid, matchedLabelSlope_grid,
    scalarDepthRepresentative_nested hρ hρ1 hab,
    scalarDepthRepresentative_nested hρ hρ1 (mul_le_mul_of_nonneg_left hab hm)]
  exact particleFrame_change _ _ _ _ _ _

lemma matchedPrefixStep_bounds {Ω : Type*} {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b)
    (time normal : Ω → ℝ) (ω : Ω) :
    |matchedPrefixTimeStep ρ a b (matchedLabelGrid ρ m b time normal ω)| ≤ ρ ^ a ∧
      |matchedPrefixSlopeStep ρ m a b (matchedLabelGrid ρ m b time normal ω)| ≤
        ρ ^ (m * a) := by
  simp only [matchedPrefixTimeStep, matchedPrefixSlopeStep,
    matchedLabelTime_grid, matchedLabelSlope_grid,
    scalarDepthRepresentative_nested hρ hρ1 hab,
    scalarDepthRepresentative_nested hρ hρ1 (mul_le_mul_of_nonneg_left hab hm)]
  constructor
  · exact scalarDepthRepresentative_change_le hρ hρ1 ha hab _
  · simpa only [abs_sub_comm] using (scalarDepthRepresentative_change_le
      hρ hρ1 (mul_nonneg hm ha) (mul_le_mul_of_nonneg_left hab hm) (normal ω))

section FiniteSamples

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

omit [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
/-- The actual matched data are deterministic given the exact particle
and matched prefix. The fine original time is never substituted for its
prefix in this assertion. -/
lemma matchedPrefixData_factors (ρ m v : ℝ) (particle : Ω → I) (V A : I → ℂ)
    (time normal : Ω → ℝ) :
    Function.FactorsThrough (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
      (fun ω => (particle ω, finiteGridTag (matchedLabelGrid ρ m v time normal) ω)) := by
  intro ω ω' h
  obtain ⟨hp, hq⟩ := Prod.mk.inj h
  have hq' := congrArg Subtype.val hq
  have ht : scalarDepthRepresentative ρ v (time ω) =
      scalarDepthRepresentative ρ v (time ω') := by
    exact congrArg (matchedLabelTime ρ v) hq'
  have hr : scalarDepthRepresentative ρ (m * v) (normal ω) =
      scalarDepthRepresentative ρ (m * v) (normal ω') := by
    exact congrArg (matchedLabelSlope ρ m v) hq'
  simp only [matchedPrefixData, Function.comp_apply, ht, hr, hp]

/-- Both directions of frame recovery for the actual common-prefix process.
This supplies label-coordinate continuity and data/label mixed signs. -/
theorem matchedPrefixData_recovery_entropy (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ρ m a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hab : a ≤ b) (time normal : Ω → ℝ) (V A : Ω → ℂ)
    (L : Fin 4 → ℝ)
    (hcone : L 1 - L 0 ≤ a ∧ L 2 - L 0 ≤ m * a ∧
      L 3 - L 2 ≤ a ∧ L 3 - L 1 ≤ m * a) :
    let data0 := matchedPrefixData ρ m a time normal V A
    let data1 := matchedPrefixData ρ m b time normal V A
    Submission.Lib.BR3PacketFinite.Information.conditional μ
        (finiteGridTag (dataDepthGrid ρ L data1))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data0) ω,
          finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) ∧
      Submission.Lib.BR3PacketFinite.Information.conditional μ
        (finiteGridTag (dataDepthGrid ρ L data0))
        (fun ω => (finiteGridTag (dataDepthGrid ρ L data1) ω,
          finiteGridTag (matchedLabelGrid ρ m b time normal) ω)) ≤
        Real.log ((19 ^ 4 : ℕ) : ℝ) := by
  intro data0 data1
  apply dataDepthGrid_frame_recovery_entropy μ
    (finiteGridTag (matchedLabelGrid ρ m b time normal))
    (fun q => matchedPrefixTimeStep ρ a b q.val)
    (fun q => matchedPrefixSlopeStep ρ m a b q.val) ρ L data0 data1
  · exact matchedPrefixData_shear hρ hρ1 hm hab time normal V A
  · intro ω
    have hcoeff := matchedPrefixStep_bounds hρ hρ1 hm ha hab time normal ω
    exact dataGridShearBound_of_admissible hρ hρ1 ha hm hcoeff.1 hcoeff.2
      L hcone.1 hcone.2.1 hcone.2.2.1 hcone.2.2.2

/-- The full observations of actual prefix frames have the data/label
mixed sign, with one uniform error that vanishes as rho tends to zero. -/
theorem matchedPrefixData_label_mixed_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (ha : 0 ≤ a) (hab : a ≤ b)
    (time normal : Ω → ℝ) (L L' : Fin 4 → ℝ) (hL : ∀ k, L k ≤ L' k)
    (hcone : L 1 - L 0 ≤ a ∧ L 2 - L 0 ≤ m * a ∧
      L 3 - L 2 ≤ a ∧ L 3 - L 1 ≤ m * a)
    (hcone' : L' 1 - L' 0 ≤ a ∧ L' 2 - L' 0 ≤ m * a ∧
      L' 3 - L' 2 ≤ a ∧ L' 3 - L' 1 ≤ m * a) :
    let label0 := finiteGridTag (matchedLabelGrid ρ m a time normal)
    let label1 := finiteGridTag (matchedLabelGrid ρ m b time normal)
    let data0 := matchedPrefixData ρ m a time normal (V ∘ particle) (A ∘ particle)
    let data1 := matchedPrefixData ρ m b time normal (V ∘ particle) (A ∘ particle)
    finiteObservationDepthProfile μ particle label1 ρ data1 L' -
        finiteObservationDepthProfile μ particle label1 ρ data1 L -
        finiteObservationDepthProfile μ particle label0 ρ data0 L' +
        finiteObservationDepthProfile μ particle label0 ρ data0 L ≤
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) := by
  intro label0 label1 data0 data1
  have h := finiteDataDepthProfile_admissible_label_mixed_le μ particle label0 label1
    (fun q => matchedPrefixTimeStep ρ a b q.val)
    (fun q => matchedPrefixSlopeStep ρ m a b q.val) hρ hρ1 ha hm L L' hL data0 data1
    (matchedLabelGrid_factors hρ hρ1.le hm hab time normal)
    (matchedPrefixData_factors ρ m a particle V A time normal)
    (matchedPrefixData_shear hρ hρ1.le hm hab time normal (V ∘ particle) (A ∘ particle))
    (matchedPrefixStep_bounds hρ hρ1.le hm ha hab time normal) hcone hcone'
  simp only [finiteObservationDepthProfile_eq]
  linarith

/-- The full actual observations are submodular on the depth lattice at
fixed matched labels. This also handles grouped data refinements. -/
theorem matchedPrefixData_observation_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (m v : ℝ) (time normal : Ω → ℝ) (L M : Fin 4 → ℝ) :
    let label := finiteGridTag (matchedLabelGrid ρ m v time normal)
    let data := matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)
    finiteObservationDepthProfile μ particle label ρ data (fun k => max (L k) (M k)) -
        finiteObservationDepthProfile μ particle label ρ data L -
        finiteObservationDepthProfile μ particle label ρ data M +
        finiteObservationDepthProfile μ particle label ρ data (fun k => min (L k) (M k)) ≤ 0 := by
  intro label data
  have h := finiteDataDepthProfile_submodular μ particle label hρ hρ1 L M data
    (matchedPrefixData_factors ρ m v particle V A time normal)
  simp only [finiteObservationDepthProfile_eq]
  linarith

end FiniteSamples

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfile.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory Filter Topology
open scoped NNReal

/-- The exact closed-sided cone for the four data depths and label clock. -/
def matchedDepthAdmissible (m : ℝ) (L : Fin 4 → ℝ) (v : ℝ) : Prop :=
  0 ≤ v ∧ L 1 - L 0 ≤ v ∧ L 2 - L 0 ≤ m * v ∧
    L 3 - L 2 ≤ v ∧ L 3 - L 1 ≤ m * v

def matchedProfileDomain (m : ℝ) : Set (Fin 5 → ℝ) :=
  {z | matchedDepthAdmissible m (depthTimeSplit z).1 (depthTimeSplit z).2}

lemma zero_mem_matchedProfileDomain (m : ℝ) : (0 : Fin 5 → ℝ) ∈ matchedProfileDomain m := by
  simp [matchedProfileDomain, matchedDepthAdmissible, depthTimeSplit]

/-- The finite profile is constructed directly from the particle law,
its original time/slope variables, and their exact common prefixes. -/
noncomputable def matchedPhysicalProfile {Ω I : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) (particle : Ω → I) (V A : I → ℂ) (ρ m : ℝ)
    (time normal : Ω → ℝ) : (Fin 5 → ℝ) → ℝ :=
  finiteClockProfile μ particle ρ m time normal
    (fun v => matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))

section FiniteLaw

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

lemma matchedPhysicalProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (x y : Fin 5 → ℝ) (hx : x ∈ matchedProfileDomain m) (hy : y ∈ matchedProfileDomain m) :
    |matchedPhysicalProfile μ particle V A ρ m time normal x -
        matchedPhysicalProfile μ particle V A ρ m time normal y| ≤
      (5 + m) * dist x y +
        (6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) := by
  apply finiteClockProfile_modulus μ particle hρ hρ1 hm time normal
    (fun v => matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
    {q | matchedDepthAdmissible m q.1 q.2} ?_ x y hx hy
  intro L a b ha hab
  have hh := matchedPrefixData_recovery_entropy μ hρ hρ1.le hm ha.1 hab
    time normal (V ∘ particle) (A ∘ particle) L ha.2
  exact ⟨hh.2, hh.1⟩

lemma matchedPhysicalProfile_anchor (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hℓ : 1 ≤ Real.log (1 / ρ)) (time normal : Ω → ℝ) (N : ℕ)
    (htime : ∀ ω, |time ω| ≤ 1) (hnormal : ∀ ω, |normal ω| ≤ 1)
    (hV : ∀ i, ‖V i‖ ≤ (N : ℝ)) (hA : ∀ i, ‖A i‖ ≤ (N : ℝ)) :
    |matchedPhysicalProfile μ particle V A ρ m time normal 0| ≤
      Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 := by
  apply physical_profile_initial_anchor μ particle hρ hρ1 hℓ time normal
    (fun ω => scalarDepthRepresentative ρ 0 (time ω))
    (fun ω => scalarDepthRepresentative ρ (m * 0) (normal ω))
    (V ∘ particle) (A ∘ particle) N htime hnormal
  · intro ω
    simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ 0 (time ω) 1
      (by simpa only [Nat.cast_one] using htime ω)
  · intro ω
    simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * 0) (normal ω) 1
      (by simpa only [Nat.cast_one] using hnormal ω)
  · intro ω
    exact hV (particle ω)
  · intro ω
    exact hA (particle ω)

end FiniteLaw

section Sequence

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- Every bounded sequence of actual finite matched physical laws has a
single global Lipschitz profile and locally uniform convergence on the
whole closed-sided depth domain. No finite-profile or coding hypothesis
is assumed: the grids, prefix frames, modulus, and anchor are constructed. -/
theorem exists_matchedPhysicalProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (V A : (n : ℕ) → I n → ℂ)
    (time normal : (n : ℕ) → Ω n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hℓ : ∀ n, 1 ≤ Real.log (1 / ρ n)) (hlim : Tendsto ρ atTop (𝓝 0))
    (N : ℕ) (htime : ∀ n ω, |time n ω| ≤ 1) (hnormal : ∀ n ω, |normal n ω| ≤ 1)
    (hV : ∀ n i, ‖V n i‖ ≤ (N : ℝ)) (hA : ∀ n i, ‖A n i‖ ≤ (N : ℝ)) :
    ∃ g : (Fin 5 → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (⟨5 + m, by linarith⟩ : ℝ≥0) g ∧
      |g 0| ≤ Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 ∧
      TendstoLocallyUniformlyOn
        (fun n => matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
          (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m) := by
  let C := 6 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)
  let F (n : ℕ) := matchedPhysicalProfile (μ n) (particle n) (V n) (A n) (ρ n) m
    (time n) (normal n)
  let e (n : ℕ) := C / Real.log (1 / ρ n)
  have hC : 0 ≤ C := by
    exact add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Real.log_nonneg (by norm_num))
  have he (n : ℕ) : 0 ≤ e n :=
    div_nonneg hC (lt_of_lt_of_le zero_lt_one (hℓ n)).le
  have heC (n : ℕ) : e n ≤ C := by
    exact (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (hℓ n))).mpr
      (le_mul_of_one_le_right hC (hℓ n))
  have helim : Tendsto e atTop (𝓝 0) :=
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).const_div_atTop C
  apply Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit_on
    (matchedProfileDomain m) 0 (zero_mem_matchedProfileDomain m)
    (⟨5 + m, by linarith⟩ : ℝ≥0) F e C
    (Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9) he heC helim
  · intro n x hx y hy
    have hh := matchedPhysicalProfile_modulus (μ n) (particle n) (V n) (A n)
      (hρ n) (hρ1 n) hm (time n) (normal n) x y hx hy
    have hu := le_abs_self (F n x - F n y)
    change F n x ≤ F n y + (5 + m) * dist x y + e n
    change |F n x - F n y| ≤ (5 + m) * dist x y + e n at hh
    linarith
  · intro n
    exact matchedPhysicalProfile_anchor (μ n) (particle n) (V n) (A n)
      (hρ n) (hρ1 n) (hℓ n) (time n) (normal n) N (htime n) (hnormal n) (hV n) (hA n)

end Sequence

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/DepthCoordinates.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

lemma depthTimeSplit_snoc {d : ℕ} (L : Fin d → ℝ) (v : ℝ) :
    depthTimeSplit (Fin.snoc L v) = (L, v) := by
  simp [depthTimeSplit]

lemma snoc_depthTimeSplit {d : ℕ} (z : Fin (d + 1) → ℝ) :
    Fin.snoc (depthTimeSplit z).1 (depthTimeSplit z).2 = z := by
  exact Fin.snoc_init_self z

lemma depthTimeSplit_add_label {d : ℕ} (z : Fin (d + 1) → ℝ) (t : ℝ) :
    depthTimeSplit (z + t • Pi.single (Fin.last d) 1) =
      ((depthTimeSplit z).1, (depthTimeSplit z).2 + t) := by
  apply Prod.ext
  · funext i
    simp [depthTimeSplit, Pi.single_apply]
  · simp [depthTimeSplit, Pi.single_apply]

lemma depthTimeSplit_add_data {d : ℕ} (z : Fin (d + 1) → ℝ) (i : Fin d) (t : ℝ) :
    depthTimeSplit (z + t • Pi.single i.castSucc 1) =
      (Function.update (depthTimeSplit z).1 i ((depthTimeSplit z).1 i + t),
        (depthTimeSplit z).2) := by
  apply Prod.ext
  · funext k
    by_cases hki : k = i
    · subst k
      simp [depthTimeSplit, Pi.single_apply]
    · simp [depthTimeSplit, Pi.single_apply, hki]
  · simp [depthTimeSplit, Pi.single_apply]

lemma coordinate_update_min_max {d : ℕ} (L : Fin d → ℝ) (i j : Fin d) (hij : i ≠ j)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (fun k => min ((Function.update L i (L i + t)) k)
      ((Function.update L j (L j + s)) k)) = L ∧
    (fun k => max ((Function.update L i (L i + t)) k)
      ((Function.update L j (L j + s)) k)) =
        Function.update (Function.update L i (L i + t)) j (L j + s) := by
  constructor <;> funext k
  all_goals
    by_cases hki : k = i
    · subst k
      simp [Function.update, hij, min_eq_right (by linarith : L i ≤ L i + t),
        max_eq_left (by linarith : L i ≤ L i + t)]
    · by_cases hkj : k = j
      · subst k
        simp [Function.update, hki, min_eq_left (by linarith : L j ≤ L j + s),
          max_eq_right (by linarith : L j ≤ L j + s)]
      · simp [Function.update, hki, hkj]

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileIncrements.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory

noncomputable def matchedProfileError (ρ : ℝ) : ℝ :=
  (2 * Real.log ((19 ^ 4 : ℕ) : ℝ) + 2 * Real.log 2) / Real.log (1 / ρ)

def matchedCoordinateCapacity (m : ℝ) : Fin 5 → ℝ :=
  Fin.snoc (fun _ : Fin 4 => 1) (1 + m)

lemma matchedProfileError_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    0 ≤ matchedProfileError ρ ∧
      Real.log 2 / Real.log (1 / ρ) ≤ matchedProfileError ρ ∧
      (2 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) ≤
        matchedProfileError ρ ∧
      Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) ≤ matchedProfileError ρ ∧
      2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) ≤ matchedProfileError ρ := by
  have hℓ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hK : 0 ≤ Real.log ((19 ^ 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  unfold matchedProfileError
  refine ⟨div_nonneg (by positivity) hℓ.le, ?_, ?_, ?_, ?_⟩ <;>
    apply div_le_div_of_nonneg_right _ hℓ.le <;> linarith

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Every scalar data or label coordinate of the actual finite physical
profile has its stated capacity, with a single uniform vanishing error. -/
lemma matchedPhysicalProfile_coordinate_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (z : Fin 5 → ℝ) (hz : z ∈ matchedProfileDomain m) (i : Fin 5) {t : ℝ} (ht : 0 ≤ t) :
    -matchedProfileError ρ ≤
        matchedPhysicalProfile μ particle V A ρ m time normal (z + t • Pi.single i 1) -
          matchedPhysicalProfile μ particle V A ρ m time normal z ∧
      matchedPhysicalProfile μ particle V A ρ m time normal (z + t • Pi.single i 1) -
          matchedPhysicalProfile μ particle V A ρ m time normal z ≤
        matchedCoordinateCapacity m i * t + matchedProfileError ρ := by
  let L := (depthTimeSplit z).1
  let v := (depthTimeSplit z).2
  let F (q : (Fin 4 → ℝ) × ℝ) := finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m q.2 time normal)) ρ
    (matchedPrefixData ρ m q.2 time normal (V ∘ particle) (A ∘ particle)) q.1
  have hD : matchedDepthAdmissible m L v := hz
  have he := matchedProfileError_bounds hρ hρ1
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hrec := matchedPrefixData_recovery_entropy μ hρ hρ1.le hm hD.1
      (le_add_of_nonneg_right ht) time normal (V ∘ particle) (A ∘ particle) L hD.2
    have hh := finiteObservationDepthProfile_label_increment μ particle hρ hρ1 hm
      (le_add_of_nonneg_right ht) time normal
      (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
      (matchedPrefixData ρ m (v + t) time normal (V ∘ particle) (A ∘ particle)) L hrec.2 hrec.1
    simp only [add_sub_cancel_left] at hh
    rw [neg_div] at hh
    change -(Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ)) ≤ F (L, v + t) - F (L, v) ∧
      F (L, v + t) - F (L, v) ≤ (1 + m) * t +
        (2 * Real.log 2 + Real.log ((19 ^ 4 : ℕ) : ℝ)) / Real.log (1 / ρ) at hh
    change -matchedProfileError ρ ≤ F (depthTimeSplit (z + t • Pi.single (Fin.last 4) 1)) -
        F (depthTimeSplit z) ∧
      F (depthTimeSplit (z + t • Pi.single (Fin.last 4) 1)) - F (depthTimeSplit z) ≤ _
    rw [depthTimeSplit_add_label]
    simp only [matchedCoordinateCapacity, Fin.snoc_last]
    constructor <;> linarith [hh.1, hh.2, he.2.2.1, he.2.2.2.1]
  · have hh := finiteObservationDepthProfile_coordinate_increment μ particle
      (finiteGridTag (matchedLabelGrid ρ m v time normal)) hρ hρ1 L j
      (le_add_of_nonneg_right ht)
      (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))
    simp only [add_sub_cancel_left] at hh
    change 0 ≤ F (Function.update L j (L j + t), v) - F (L, v) ∧
      F (Function.update L j (L j + t), v) - F (L, v) ≤ t +
        Real.log 2 / Real.log (1 / ρ) at hh
    change -matchedProfileError ρ ≤ F (depthTimeSplit (z + t • Pi.single j.castSucc 1)) -
        F (depthTimeSplit z) ∧
      F (depthTimeSplit (z + t • Pi.single j.castSucc 1)) - F (depthTimeSplit z) ≤ _
    rw [depthTimeSplit_add_data]
    simp only [matchedCoordinateCapacity, Fin.snoc_castSucc, one_mul]
    constructor <;> linarith [hh.1, hh.2, he.1, he.2.1]

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileMixed.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory

section

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

/-- All native five-coordinate mixed rectangles of the actual physical
profile have one uniform error, including data/label rectangles. -/
lemma matchedPhysicalProfile_mixed_rectangle (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (V A : I → ℂ) {ρ m : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (time normal : Ω → ℝ)
    (z : Fin 5 → ℝ) (hz : z ∈ matchedProfileDomain m) (i j : Fin 5) (hij : i ≠ j)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hzt : z + t • Pi.single i 1 ∈ matchedProfileDomain m)
    (hzs : z + s • Pi.single j 1 ∈ matchedProfileDomain m) :
    matchedPhysicalProfile μ particle V A ρ m time normal
        (z + t • Pi.single i 1 + s • Pi.single j 1) -
      matchedPhysicalProfile μ particle V A ρ m time normal (z + t • Pi.single i 1) -
      matchedPhysicalProfile μ particle V A ρ m time normal (z + s • Pi.single j 1) +
      matchedPhysicalProfile μ particle V A ρ m time normal z ≤ matchedProfileError ρ := by
  let L := (depthTimeSplit z).1
  let v := (depthTimeSplit z).2
  let F (q : (Fin 4 → ℝ) × ℝ) := finiteObservationDepthProfile μ particle
    (finiteGridTag (matchedLabelGrid ρ m q.2 time normal)) ρ
    (matchedPrefixData ρ m q.2 time normal (V ∘ particle) (A ∘ particle)) q.1
  have hD : matchedDepthAdmissible m L v := hz
  have he := matchedProfileError_bounds hρ hρ1
  have hup (a : Fin 4) (r : ℝ) (hr : 0 ≤ r) :
      ∀ k, L k ≤ Function.update L a (L a + r) k := by
    intro k
    by_cases hka : k = a
    · subst k
      simpa using (le_add_of_nonneg_right hr : L a ≤ L a + r)
    · simp [hka]
  change F (depthTimeSplit (z + t • Pi.single i 1 + s • Pi.single j 1)) -
      F (depthTimeSplit (z + t • Pi.single i 1)) -
      F (depthTimeSplit (z + s • Pi.single j 1)) + F (depthTimeSplit z) ≤ matchedProfileError ρ
  cases i using Fin.lastCases <;> cases j using Fin.lastCases
  · exact False.elim (hij rfl)
  · rename_i j
    have hD' : matchedDepthAdmissible m (Function.update L j (L j + s)) v := by
      simpa [matchedProfileDomain, depthTimeSplit_add_data] using hzs
    have hh := matchedPrefixData_label_mixed_le μ particle V A hρ hρ1 hm hD.1
      (le_add_of_nonneg_right ht) time normal L (Function.update L j (L j + s))
      (hup j s hs) hD.2 hD'.2
    change F (Function.update L j (L j + s), v + t) - F (L, v + t) -
      F (Function.update L j (L j + s), v) + F (L, v) ≤
        2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) at hh
    simp only [depthTimeSplit_add_data, depthTimeSplit_add_label]
    linarith [he.2.2.2.2]
  · rename_i i
    have hD' : matchedDepthAdmissible m (Function.update L i (L i + t)) v := by
      simpa [matchedProfileDomain, depthTimeSplit_add_data] using hzt
    have hh := matchedPrefixData_label_mixed_le μ particle V A hρ hρ1 hm hD.1
      (le_add_of_nonneg_right hs) time normal L (Function.update L i (L i + t))
      (hup i t ht) hD.2 hD'.2
    change F (Function.update L i (L i + t), v + s) - F (L, v + s) -
      F (Function.update L i (L i + t), v) + F (L, v) ≤
        2 * Real.log ((19 ^ 4 : ℕ) : ℝ) / Real.log (1 / ρ) at hh
    simp only [depthTimeSplit_add_data, depthTimeSplit_add_label]
    linarith [he.2.2.2.2]
  · rename_i i j
    have hij' : i ≠ j := fun h => hij (congrArg Fin.castSucc h)
    have hcorner := coordinate_update_min_max L i j hij' ht hs
    have hh := matchedPrefixData_observation_submodular μ particle V A hρ hρ1 m v time normal
      (Function.update L i (L i + t)) (Function.update L j (L j + s))
    change F ((fun k => max (Function.update L i (L i + t) k)
        (Function.update L j (L j + s) k)), v) -
      F (Function.update L i (L i + t), v) - F (Function.update L j (L j + s), v) +
      F ((fun k => min (Function.update L i (L i + t) k)
        (Function.update L j (L j + s) k)), v) ≤ 0 at hh
    rw [hcorner.1, hcorner.2] at hh
    have hji : Function.update L i (L i + t) j = L j := by simp [hij'.symm]
    simp only [depthTimeSplit_add_data]
    change F (Function.update (Function.update L i (L i + t)) j
        (Function.update L i (L i + t) j + s), v) - F (Function.update L i (L i + t), v) -
      F (Function.update L j (L j + s), v) + F (L, v) ≤ matchedProfileError ρ
    rw [hji]
    exact hh.trans he.1

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedProfileLimits.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory Filter Topology
open scoped NNReal

/-- The exact coordinate capacities and mixed rectangle signs needed by
the characteristic-plane argument on the matched depth domain. -/
structure MatchedProfileBounds (m : ℝ) (g : (Fin 5 → ℝ) → ℝ) : Prop where
  coordinate : ∀ z j (t : ℝ), z ∈ matchedProfileDomain m → 0 ≤ t →
    z + t • Pi.single j 1 ∈ matchedProfileDomain m →
      0 ≤ g (z + t • Pi.single j 1) - g z ∧
        g (z + t • Pi.single j 1) - g z ≤ matchedCoordinateCapacity m j * t
  mixed : ∀ z j k (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ matchedProfileDomain m →
    z + t • Pi.single j 1 ∈ matchedProfileDomain m →
    z + s • Pi.single k 1 ∈ matchedProfileDomain m →
    z + t • Pi.single j 1 + s • Pi.single k 1 ∈ matchedProfileDomain m →
      g (z + t • Pi.single j 1 + s • Pi.single k 1) - g (z + t • Pi.single j 1) -
        g (z + s • Pi.single k 1) + g z ≤ 0

private theorem profile_bounds_of_limits (m : ℝ) (f : ℕ → (Fin 5 → ℝ) → ℝ)
    (g : (Fin 5 → ℝ) → ℝ) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hpoint : ∀ z ∈ matchedProfileDomain m, Tendsto (fun n => f n z) atTop (𝓝 (g z)))
    (hinc : ∀ n z j (t : ℝ), z ∈ matchedProfileDomain m → 0 ≤ t →
      z + t • Pi.single j 1 ∈ matchedProfileDomain m →
        -e n ≤ f n (z + t • Pi.single j 1) - f n z ∧
          f n (z + t • Pi.single j 1) - f n z ≤ matchedCoordinateCapacity m j * t + e n)
    (hmix : ∀ n z j k (t s : ℝ), j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ matchedProfileDomain m →
      z + t • Pi.single j 1 ∈ matchedProfileDomain m →
      z + s • Pi.single k 1 ∈ matchedProfileDomain m →
      z + t • Pi.single j 1 + s • Pi.single k 1 ∈ matchedProfileDomain m →
        f n (z + t • Pi.single j 1 + s • Pi.single k 1) - f n (z + t • Pi.single j 1) -
          f n (z + s • Pi.single k 1) + f n z ≤ e n) : MatchedProfileBounds m g := by
  have hh := Submission.Lib.BR3DepthProfiles.depth_profile_increment_limits
    (matchedProfileDomain m) (matchedCoordinateCapacity m) f g e he hpoint hinc (by
      intro n z j k t s hjk ht hs hz hzt hzs hzts
      have hzt' : z + (t : ℝ) • Pi.single j 1 ∈ matchedProfileDomain m := by
        simpa only [Nat.cast_smul_eq_nsmul] using hzt
      have hzs' : z + (s : ℝ) • Pi.single k 1 ∈ matchedProfileDomain m := by
        simpa only [Nat.cast_smul_eq_nsmul] using hzs
      have hzts' : z + (t : ℝ) • Pi.single j 1 + (s : ℝ) • Pi.single k 1 ∈
          matchedProfileDomain m := by simpa only [Nat.cast_smul_eq_nsmul] using hzts
      simpa only [Nat.cast_smul_eq_nsmul] using
        hmix n z j k (t : ℝ) (s : ℝ) hjk (Nat.cast_nonneg t) (Nat.cast_nonneg s)
          hz hzt' hzs' hzts')
  refine ⟨hh.1, ?_⟩
  -- The accepted helper's mixed times are natural numbers. Pass the real
  -- mixed rectangles directly through their four pointwise limits.
  intro z j k t s hjk ht hs hz hzt hzs hzts
  have hrect := (((hpoint _ hzts).sub (hpoint _ hzt)).sub (hpoint _ hzs)).add (hpoint z hz)
  exact le_of_tendsto_of_tendsto hrect he
    (Eventually.of_forall fun n => hmix n z j k t s hjk ht hs hz hzt hzs hzts)

lemma matchedProfileError_tendsto {ρ : ℕ → ℝ}
    (hρ : ∀ n, 0 < ρ n) (hlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => matchedProfileError (ρ n)) atTop (𝓝 0) := by
  let C : ℝ := 2 * Real.log ((19 ^ 4 : ℕ) : ℝ) + 2 * Real.log 2
  change Tendsto (fun n => C / Real.log (1 / ρ n)) atTop (𝓝 0)
  exact (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).const_div_atTop C

section

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- Capacities and mixed signs pass to the very same physical profile
and precision subsequence; no new conditional limiting law is selected. -/
theorem matchedPhysicalProfile_limit_bounds
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (V A : (n : ℕ) → I n → ℂ)
    (time normal : (n : ℕ) → Ω n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hρlim : Tendsto ρ atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (g : (Fin 5 → ℝ) → ℝ)
    (hconv : TendstoLocallyUniformlyOn
      (fun n => matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
        (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m)) :
    MatchedProfileBounds m g := by
  let f (n : ℕ) := matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
    (ρ (φ n)) m (time (φ n)) (normal (φ n))
  have he : Tendsto (fun n => matchedProfileError (ρ (φ n))) atTop (𝓝 0) :=
    matchedProfileError_tendsto (fun n => hρ (φ n)) (hρlim.comp hφ.tendsto_atTop)
  apply profile_bounds_of_limits m f g (fun n => matchedProfileError (ρ (φ n))) he
  · intro z hz
    exact hconv.tendsto_at (a := z) hz
  · intro n z j t hz ht _
    exact matchedPhysicalProfile_coordinate_increment (μ (φ n)) (particle (φ n))
      (V (φ n)) (A (φ n)) (hρ (φ n)) (hρ1 (φ n)) hm (time (φ n)) (normal (φ n)) z hz j ht
  · intro n z j k t s hjk ht hs hz hzt hzs _
    have hh := matchedPhysicalProfile_mixed_rectangle
      (Ω := Ω (φ n)) (I := I (φ n)) (ρ := ρ (φ n)) (m := m) (t := t) (s := s)
      (μ (φ n)) (particle (φ n))
      (V (φ n)) (A (φ n)) (hρ (φ n)) (hρ1 (φ n)) hm (time (φ n)) (normal (φ n))
      z hz j k hjk ht hs hzt hzs
    exact hh

/-- Construct the complete Lipschitz depth profile and all finite-information
hypotheses of the plane argument directly from bounded physical laws. -/
theorem exists_matchedPhysicalProfile_with_bounds
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (V A : (n : ℕ) → I n → ℂ)
    (time normal : (n : ℕ) → Ω n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hℓ : ∀ n, 1 ≤ Real.log (1 / ρ n)) (hlim : Tendsto ρ atTop (𝓝 0))
    (N : ℕ) (htime : ∀ n ω, |time n ω| ≤ 1) (hnormal : ∀ n ω, |normal n ω| ≤ 1)
    (hV : ∀ n i, ‖V n i‖ ≤ (N : ℝ)) (hA : ∀ n i, ‖A n i‖ ≤ (N : ℝ)) :
    ∃ g : (Fin 5 → ℝ) → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      LipschitzWith (⟨5 + m, by linarith⟩ : ℝ≥0) g ∧
      |g 0| ≤ Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 ∧
      TendstoLocallyUniformlyOn
        (fun n => matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
          (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m) ∧
      MatchedProfileBounds m g := by
  obtain ⟨g, φ, hφ, hglip, hgB, hconv⟩ := exists_matchedPhysicalProfile_limit
    μ particle V A time normal hm ρ hρ hρ1 hℓ hlim N htime hnormal hV hA
  exact ⟨g, φ, hφ, hglip, hgB, hconv,
    matchedPhysicalProfile_limit_bounds μ particle V A time normal hm ρ hρ hρ1 hlim φ hφ g hconv⟩

end

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/TimeProfile.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory Filter Topology
open Submission.Lib.BR3PacketFinite.Information
open scoped NNReal

/-- The conditional time-prefix entropy, in normalized information units. -/
noncomputable def finiteTimeProfile {Ω I : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSpace I]
    (μ : Measure Ω) (particle : Ω → I) (ρ : ℝ) (time : Ω → ℝ) (v : ℝ) : ℝ :=
  finiteDataDepthProfile μ id particle ρ (fun ω (_ : Fin 1) => time ω) (fun _ => v)

section FiniteLaw

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

lemma finiteTimeProfile_eq_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) (ρ : ℝ) (time : Ω → ℝ) (v : ℝ) :
    finiteTimeProfile μ particle ρ time v =
      conditional μ (finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ v (time ω)))
        particle / Real.log (1 / ρ) := by
  unfold finiteTimeProfile finiteDataDepthProfile gridInformation
  rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
    information_eq_conditional]
  have hz := conditional_eq_zero_of_ae_recovery μ
    (finiteGridTag (dataDepthGrid ρ (fun _ : Fin 1 => v) (fun ω _ => time ω)))
    (fun ω => (id ω, particle ω)) Measurable.of_discrete
    (fun q => finiteGridTag (dataDepthGrid ρ (fun _ : Fin 1 => v) (fun ω _ => time ω)) q.1)
    (Filter.Eventually.of_forall fun _ => rfl)
  rw [hz, sub_zero]
  rfl

lemma finiteTimeProfile_increment (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hab : a ≤ b) (time : Ω → ℝ) :
    0 ≤ finiteTimeProfile μ particle ρ time b - finiteTimeProfile μ particle ρ time a ∧
      finiteTimeProfile μ particle ρ time b - finiteTimeProfile μ particle ρ time a ≤
        b - a + Real.log 2 / Real.log (1 / ρ) := by
  have hu : Function.update (fun _ : Fin 1 => a) 0 b = (fun _ => b) := by
    funext i
    fin_cases i
    simp
  have hh := finiteDataDepthProfile_coordinate_increment μ id particle hρ hρ1
    (fun _ : Fin 1 => a) 0 hab (fun ω (_ : Fin 1) => time ω)
  rw [hu] at hh
  exact hh

/-- The time-profile increment is exactly the entropy of the fine prefix
conditional on the particle and the old prefix, on the same law. -/
lemma finiteTimeProfile_increment_eq_conditional (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ a b : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hab : a ≤ b) (time : Ω → ℝ) :
    finiteTimeProfile μ particle ρ time b - finiteTimeProfile μ particle ρ time a =
      conditional μ (finiteGridTag (fun ω (_ : Fin 1) => scalarDepthBin ρ b (time ω)))
        (fun ω => (finiteGridTag (fun v (_ : Fin 1) => scalarDepthBin ρ a (time v)) ω,
          particle ω)) / Real.log (1 / ρ) := by
  let f := dataDepthGrid ρ (fun _ : Fin 1 => b) (fun ω _ => time ω)
  let g := dataDepthGrid ρ (fun _ : Fin 1 => a) (fun ω _ => time ω)
  have hrec : Function.FactorsThrough (finiteGridTag g) (finiteGridTag f) :=
    dataDepthGrid_monotone_factors hρ hρ1 (fun _ => a) (fun _ => b) (fun _ => hab)
      (fun ω (_ : Fin 1) => time ω)
  have hh := information_increment_of_coarsening μ id (finiteGridTag f) (finiteGridTag g) particle hrec
  have hi : information μ id (finiteGridTag f) (fun ω => (finiteGridTag g ω, particle ω)) =
      conditional μ (finiteGridTag f) (fun ω => (finiteGridTag g ω, particle ω)) := by
    rw [information_symm μ Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete,
      information_eq_conditional]
    have hz := conditional_eq_zero_of_ae_recovery μ (finiteGridTag f)
      (fun ω => (id ω, finiteGridTag g ω, particle ω)) Measurable.of_discrete
      (fun q => finiteGridTag f q.1) (Filter.Eventually.of_forall fun _ => rfl)
    rw [hz, sub_zero]
  change information μ id (finiteGridTag f) particle / Real.log (1 / ρ) -
      information μ id (finiteGridTag g) particle / Real.log (1 / ρ) =
      conditional μ (finiteGridTag f) (fun ω => (finiteGridTag g ω, particle ω)) / Real.log (1 / ρ)
  rw [← sub_div, hh, hi]

lemma finiteTimeProfile_modulus (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (time : Ω → ℝ) (a b : ℝ) :
    |finiteTimeProfile μ particle ρ time a - finiteTimeProfile μ particle ρ time b| ≤
      dist a b + Real.log 2 / Real.log (1 / ρ) := by
  simpa only [finiteTimeProfile, Nat.cast_one, one_mul, dist_pi_const] using
    finiteDataDepthProfile_modulus μ id particle hρ hρ1
      (fun ω (_ : Fin 1) => time ω) (fun _ => a) (fun _ => b)

lemma finiteTimeProfile_zero_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (particle : Ω → I) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (time : Ω → ℝ)
    (htime : ∀ ω, |time ω| ≤ 1) :
    0 ≤ finiteTimeProfile μ particle ρ time 0 ∧
      finiteTimeProfile μ particle ρ time 0 ≤ Real.log 3 / Real.log (1 / ρ) := by
  have hh := finiteDataDepthProfile_zero_bounds μ id particle hρ hρ1
    (fun ω (_ : Fin 1) => time ω) 1
    (Filter.Eventually.of_forall fun ω _ => by simpa only [Nat.cast_one] using htime ω)
  rw [show (0 : Fin 1 → ℝ) = (fun _ => 0) by rfl] at hh
  simpa [finiteTimeProfile] using hh

end FiniteLaw

section Sequence

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- The actual conditional time-prefix profiles have a common Lipschitz,
monotone limit anchored at zero, without an entropy bound on the particle. -/
theorem exists_finiteTimeProfile_limit
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (time : (n : ℕ) → Ω n → ℝ)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hℓ : ∀ n, 1 ≤ Real.log (1 / ρ n)) (hlim : Tendsto ρ atTop (𝓝 0))
    (htime : ∀ n ω, |time n ω| ≤ 1) :
    ∃ S : ℝ → ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ LipschitzWith 1 S ∧ S 0 = 0 ∧
      Monotone S ∧ TendstoLocallyUniformly
        (fun n => finiteTimeProfile (μ (φ n)) (particle (φ n)) (ρ (φ n)) (time (φ n))) S atTop := by
  let F (n : ℕ) := finiteTimeProfile (μ n) (particle n) (ρ n) (time n)
  let e (n : ℕ) := Real.log 2 / Real.log (1 / ρ n)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hℓlim := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim
  have he (n : ℕ) : 0 ≤ e n := div_nonneg hlog2 (by linarith [hℓ n])
  have heA (n : ℕ) : e n ≤ Real.log 2 := by
    exact (div_le_iff₀ (by linarith [hℓ n])).mpr (le_mul_of_one_le_right hlog2 (hℓ n))
  have heB (n : ℕ) : |F n 0| ≤ Real.log 3 := by
    have hh := finiteTimeProfile_zero_bounds (μ n) (particle n) (hρ n) (hρ1 n) (time n) (htime n)
    rw [abs_of_nonneg hh.1]
    exact hh.2.trans ((div_le_iff₀ (by linarith [hℓ n])).mpr
      (le_mul_of_one_le_right hlog3 (hℓ n)))
  have hmod (n : ℕ) (a b : ℝ) : F n a ≤ F n b + ((1 : ℝ≥0) : ℝ) * dist a b + e n := by
    have hh := finiteTimeProfile_modulus (μ n) (particle n) (hρ n) (hρ1 n) (time n) a b
    have hu := le_abs_self (F n a - F n b)
    change F n a ≤ F n b + 1 * dist a b + e n
    change |F n a - F n b| ≤ dist a b + e n at hh
    linarith
  obtain ⟨S, φ, hφ, hSlip, _, hconv⟩ :=
    Submission.Lib.BR3DepthProfiles.exists_approximate_profile_limit (0 : ℝ) 1 F e
      (Real.log 2) (Real.log 3) he heA (hℓlim.const_div_atTop (Real.log 2)) hmod heB
  have hpoint (a : ℝ) : Tendsto (fun n => F (φ n) a) atTop (𝓝 (S a)) :=
    hconv.tendstoLocallyUniformlyOn.tendsto_at (a := a) (Set.mem_univ a)
  have hzero : Tendsto (fun n => F n 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hℓlim.const_div_atTop (Real.log 3))
    · intro n
      exact (finiteTimeProfile_zero_bounds (μ n) (particle n) (hρ n) (hρ1 n) (time n) (htime n)).1
    · intro n
      exact (finiteTimeProfile_zero_bounds (μ n) (particle n) (hρ n) (hρ1 n) (time n) (htime n)).2
  refine ⟨S, φ, hφ, hSlip, tendsto_nhds_unique (hpoint 0) (hzero.comp hφ.tendsto_atTop), ?_, hconv⟩
  intro a b hab
  exact le_of_tendsto_of_tendsto (hpoint a) (hpoint b) (Eventually.of_forall fun n =>
    sub_nonneg.mp (finiteTimeProfile_increment (μ (φ n)) (particle (φ n))
      (hρ (φ n)) (hρ1 (φ n)) hab (time (φ n))).1)

end Sequence

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/ProfileSubsequence.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open Filter

lemma locallyUniformOn_reindex {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (F : ℕ → X → Y) (g : X → Y) (S : Set X) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) (h : TendstoLocallyUniformlyOn F g atTop S) :
    TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop S := by
  intro u hu x hx
  obtain ⟨U, hU, hN⟩ := h u hu x hx
  exact ⟨U, hU, hφ.eventually hN⟩

lemma locallyUniform_reindex {X Y : Type*} [TopologicalSpace X] [UniformSpace Y]
    (F : ℕ → X → Y) (g : X → Y) (φ : ℕ → ℕ)
    (hφ : Tendsto φ atTop atTop) (h : TendstoLocallyUniformly F g atTop) :
    TendstoLocallyUniformly (fun n => F (φ n)) g atTop := by
  rw [← tendstoLocallyUniformlyOn_univ] at h ⊢
  exact locallyUniformOn_reindex F g Set.univ φ hφ h

end Submission.Lib.BR3MatchedPhysicalProfile

/- Source: Submission/Obl/br3_transport_of_cap_bounds/JointPhysicalTimeProfiles.lean (o040, x0145/x0393). -/
namespace Submission.Lib.BR3MatchedPhysicalProfile

open MeasureTheory Filter Topology
open scoped NNReal

variable {Ω I : ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n, Nonempty (Ω n)]
  [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSingletonClass (Ω n)]
  [∀ n, Fintype (I n)] [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]

/-- The actual physical information and conditional time entropy converge
along one sequence of original laws, with their respective capacities. -/
theorem exists_jointPhysicalTimeProfiles
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (particle : (n : ℕ) → Ω n → I n) (V A : (n : ℕ) → I n → ℂ)
    (time normal : (n : ℕ) → Ω n → ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hℓ : ∀ n, 1 ≤ Real.log (1 / ρ n)) (hlim : Tendsto ρ atTop (𝓝 0))
    (N : ℕ) (htime : ∀ n ω, |time n ω| ≤ 1) (hnormal : ∀ n ω, |normal n ω| ≤ 1)
    (hV : ∀ n i, ‖V n i‖ ≤ (N : ℝ)) (hA : ∀ n i, ‖A n i‖ ≤ (N : ℝ)) :
    ∃ (g : (Fin 5 → ℝ) → ℝ) (S : ℝ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      LipschitzWith (⟨5 + m, by linarith⟩ : ℝ≥0) g ∧ LipschitzWith 1 S ∧
      |g 0| ≤ Real.log (((8 * N + 1) ^ 4 : ℕ) : ℝ) + Real.log 9 ∧ S 0 = 0 ∧
      Monotone S ∧ MatchedProfileBounds m g ∧
      TendstoLocallyUniformlyOn
        (fun n => matchedPhysicalProfile (μ (φ n)) (particle (φ n)) (V (φ n)) (A (φ n))
          (ρ (φ n)) m (time (φ n)) (normal (φ n))) g atTop (matchedProfileDomain m) ∧
      TendstoLocallyUniformly
        (fun n => finiteTimeProfile (μ (φ n)) (particle (φ n)) (ρ (φ n)) (time (φ n))) S atTop := by
  obtain ⟨g, φ, hφ, hglip, hgB, hgconv, hgbounds⟩ := exists_matchedPhysicalProfile_with_bounds
    μ particle V A time normal hm ρ hρ hρ1 hℓ hlim N htime hnormal hV hA
  obtain ⟨S, ψ, hψ, hSlip, hS0, hSmono, hSconv⟩ := exists_finiteTimeProfile_limit
    (Ω := fun n => Ω (φ n)) (I := fun n => I (φ n))
    (fun n => μ (φ n)) (fun n => particle (φ n)) (fun n => time (φ n))
    (fun n => ρ (φ n)) (fun n => hρ (φ n)) (fun n => hρ1 (φ n)) (fun n => hℓ (φ n))
    (hlim.comp hφ.tendsto_atTop) (fun n => htime (φ n))
  refine ⟨g, S, φ ∘ ψ, hφ.comp hψ, hglip, hSlip, hgB, hS0, hSmono, hgbounds, ?_, hSconv⟩
  exact locallyUniformOn_reindex _ g (matchedProfileDomain m) ψ hψ.tendsto_atTop hgconv

end Submission.Lib.BR3MatchedPhysicalProfile
