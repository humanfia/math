/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.FiniteObservations

/-!
Simultaneous homogenization of arbitrary finite observations, with explicit
parts and retained support.  The parts are chosen before a later law.  Every
later dominated law inherits both the entropy bins and the concentration
of its sampled conditional surprises.
-/

namespace Submission.Lib.BR3Homogenization
namespace ObservationHomogenization

open Finset FiniteConditioning FiniteObservations
open scoped Classical

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {Parent Child : ι → Type*}
  [∀ j, Fintype (Parent j)] [∀ j, Fintype (Child j)]

/-- A finite part with a simultaneous uniform bin on its original support. -/
structure Part (e : ℝ) (p : Ω → ℝ) (X : (j : ι) → Ω → Parent j)
    (Y : (j : ι) → Ω → Child j) (a : ℝ) (H : ι → ℝ) where
  event : Finset Ω
  center : ι → ℝ
  center_bounds : ∀ j, 0 ≤ center j ∧ center j ≤ H j
  positive : ∀ ω ∈ event, 0 < p ω
  bin : ∀ ω ∈ event, ∀ j,
    center j ≤ surprise e p (X j) (Y j) ω ∧
      surprise e p (X j) (Y j) ω ≤ center j + a

noncomputable def Part.mass {e a : ℝ} {p : Ω → ℝ}
    {X : (j : ι) → Ω → Parent j} {Y : (j : ι) → Ω → Child j} {H : ι → ℝ}
    (P : Part e p X Y a H) : ℝ := ∑ ω ∈ P.event, p ω

/-- Normalize a part; statements using it require its mass to be positive. -/
noncomputable def Part.law {e a : ℝ} {p : Ω → ℝ}
    {X : (j : ι) → Ω → Parent j} {Y : (j : ι) → Ω → Child j} {H : ι → ℝ}
    (P : Part e p X Y a H) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ P.event then p ω / P.mass else 0

variable {e a : ℝ} {p : Ω → ℝ}
  {X : (j : ι) → Ω → Parent j} {Y : (j : ι) → Ω → Child j} {H : ι → ℝ}

omit [Fintype ι] [∀ j, Fintype (Parent j)] in
theorem Part.law_nonneg (P : Part e p X Y a H) (hmass : 0 < P.mass) :
    ∀ ω, 0 ≤ P.law ω := by
  classical
  intro ω
  unfold Part.law
  split_ifs with hω
  · exact div_nonneg (P.positive ω hω).le hmass.le
  · exact le_rfl

omit [Fintype ι] [∀ j, Fintype (Parent j)] in
theorem Part.law_total (P : Part e p X Y a H) (hmass : 0 < P.mass) :
    ∑ ω, P.law ω = 1 := by
  classical
  simp only [Part.law, ← sum_filter, filter_mem_eq_inter, univ_inter, ← sum_div]
  exact div_self hmass.ne'

omit [Fintype ι] [∀ j, Fintype (Parent j)] in
/-- Domination by the normalized retained part implies domination by the
original law, and it forces support inside the part. -/
theorem Part.domination (P : Part e p X Y a H) (hp : ∀ ω, 0 ≤ p ω)
    (hmass : 0 < P.mass) {q : Ω → ℝ} {K : ℝ}
    (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * P.law ω) :
    (∀ ω, q ω ≤ (K / P.mass) * p ω) ∧
      ∀ ω, 0 < q ω → ω ∈ P.event := by
  classical
  constructor
  · intro ω
    have hd := hdom ω
    unfold Part.law at hd
    split_ifs at hd with hω
    · convert hd using 1; ring
    · simp only [mul_zero] at hd
      exact hd.trans (mul_nonneg (div_nonneg hK.le hmass.le) (hp ω))
  · intro ω hω
    by_contra hnot
    have hd := hdom ω
    simp only [Part.law, hnot, ite_false, mul_zero] at hd
    exact (not_lt_of_ge hd) hω

theorem Part.entropy_bounds (P : Part e p X Y a H)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (he : 0 < e) (he1 : e < 1) (hmass : 0 < P.mass)
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * P.law ω) (j : ι) :
    P.center j - Real.log (K / P.mass) / Real.log (1 / e) ≤
      entropy q (X j) (Y j) / Real.log (1 / e) ∧
      entropy q (X j) (Y j) / Real.log (1 / e) ≤ P.center j + a := by
  have hd := P.domination hp hmass hK hdom
  apply entropy_bounds_of_surprise_bin hp hq hp1 hq1 he he1 (div_pos hK hmass)
    (X j) (Y j) hd.1
  intro ω hω
  exact P.bin ω (hd.2 ω hω) j

theorem Part.surprise_concentration (P : Part e p X Y a H)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (he : 0 < e) (he1 : e < 1) (hmass : 0 < P.mass)
    {q : Ω → ℝ} (hq : ∀ ω, 0 ≤ q ω) (hq1 : ∑ ω, q ω = 1)
    {K η : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hdom : ∀ ω, q ω ≤ K * P.law ω) (j : ι) :
    (∑ ω, if surprise e q (X j) (Y j) ω <
      P.center j - Real.log ((K / P.mass) / η) / Real.log (1 / e) ∨
      P.center j + a + Real.log (1 / η) / Real.log (1 / e) <
        surprise e q (X j) (Y j) ω then q ω else 0) ≤ 2 * η := by
  classical
  have hd := P.domination hp hmass hK hdom
  exact FiniteObservations.surprise_concentration hp hq hp1 hq1 he he1 (div_pos hK hmass) hη
    (X j) (Y j) hd.1 (fun ω hω => P.bin ω (hd.2 ω hω) j)

omit [Fintype ι] in
/-- The support bound is fixed before a later restriction is chosen. -/
theorem Part.child_support_bound (P : Part e p X Y a H)
    (hp : ∀ ω, 0 ≤ p ω) (he : 0 < e) (he1 : e < 1) (j : ι) (x : Parent j) :
    (((P.event.filter (fun ω => X j ω = x)).image (Y j)).card : ℝ) ≤
      1 / e ^ (P.center j + a) := by
  classical
  let S := (P.event.filter (fun ω => X j ω = x)).image (Y j)
  let T := table p (X j) (Y j)
  have hT := table_nonneg hp (X j) (Y j)
  have hδ : 0 < e ^ (P.center j + a) := Real.rpow_pos_of_pos he _
  have hpos (y : Child j) (hy : y ∈ S) : 0 < T x y := by
    obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
    obtain ⟨hωE, hωX⟩ := mem_filter.mp hω
    apply (table_pos_iff hp (X j) (Y j) x (Y j ω)).mpr
    exact ⟨ω, hωX, rfl, P.positive ω hωE⟩
  change (S.card : ℝ) ≤ _
  by_cases hx : 0 < row T x
  · have hb := support_count hT hx S (δ := e ^ (P.center j + a)) (fun y hy => by
      obtain ⟨ω, hω, rfl⟩ := mem_image.mp hy
      obtain ⟨hωE, hωX⟩ := mem_filter.mp hω
      have hbin := probability_bounds_of_surprise_bin hp he he1 (X j) (Y j)
        (P.positive ω hωE) (P.bin ω hωE j)
      rw [hωX] at hbin
      exact (le_div_iff₀ hx).mp hbin.1)
    exact (le_div_iff₀ hδ).mpr hb
  · have hS : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hx (row_pos hT (hpos y hy))
    simp only [hS, card_empty, Nat.cast_zero]
    exact (one_div_pos.mpr hδ).le

/-- The finite alphabet of all simultaneous bins. -/
abbrev Tags (H : ι → ℝ) (a : ℝ) := (j : ι) → Fin (⌊H j / a⌋₊ + 1)

omit [∀ j, Fintype (Parent j)] [∀ j, Fintype (Child j)] in
theorem finite_union_mass_le (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (P : ι → Ω → Prop) [∀ j ω, Decidable (P j ω)] :
    (∑ ω, if ∃ j, P j ω then p ω else 0) ≤
      ∑ j, ∑ ω, if P j ω then p ω else 0 := by
  classical
  rw [sum_comm]
  apply sum_le_sum
  intro ω _
  by_cases hω : ∃ j, P j ω
  · rw [ite_eq_left hω]
    obtain ⟨j, hj⟩ := hω
    have hnonneg (k : ι) : 0 ≤ if P k ω then p ω else 0 := by
      split_ifs <;> first | exact hp ω | exact le_rfl
    simpa only [hj, ite_true] using single_le_sum (fun k _ => hnonneg k) (mem_univ j)
  · simp only [hω, ite_false]
    exact sum_nonneg (fun k _ => by split_ifs; exact hp ω; exact le_rfl)

/-- Finite simultaneous homogenization, including every support and
domination requirement needed by a subsequent conditioning step. -/
theorem exists_parts (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (X : (j : ι) → Ω → Parent j) (Y : (j : ι) → Ω → Child j)
    (A : ι → ℝ) (hA : ∀ j, 0 ≤ A j) {e a σ θ : ℝ}
    (he : 0 < e) (he1 : e < 1) (ha : 0 < a) (hσ : 0 < σ) (hθ : 0 < θ)
    (hcard : ∀ j, (Fintype.card (Child j) : ℝ) ≤ e ^ (-A j)) :
    ∃ parts : Tags (fun j => A j + σ) a → Part e p X Y a (fun j => A j + σ),
      ∃ Z : Finset (Tags (fun j => A j + σ) a),
        Pairwise (fun z z' => Disjoint (parts z).event (parts z').event) ∧
        (∀ z ∈ Z, θ / (∏ j, (⌊(A j + σ) / a⌋₊ + 1) : ℕ) ≤ (parts z).mass) ∧
        1 - (Fintype.card ι : ℝ) * e ^ σ - θ ≤ ∑ z ∈ Z, (parts z).mass := by
  classical
  let H : ι → ℝ := fun j => A j + σ
  let f : ι → Ω → ℝ := fun j ω => surprise e p (X j) (Y j) ω
  let good : Finset Ω := univ.filter (fun ω => 0 < p ω ∧ ∀ j, f j ω ≤ H j)
  have hH (j : ι) : 0 ≤ H j := add_nonneg (hA j) hσ.le
  have hf : ∀ ω ∈ good, ∀ j, 0 ≤ f j ω ∧ f j ω ≤ H j := by
    intro ω hω j
    exact ⟨surprise_nonneg hp he he1 (X j) (Y j) ω, (mem_filter.mp hω).2.2 j⟩
  obtain ⟨tag, Z, hmass, hret, hbin⟩ :=
    Homogenization.exists_binned_core p good f H hH ha hθ hf
  let parts : Tags H a → Part e p X Y a H := fun z =>
    { event := good.filter (fun ω => tag ω = z)
      center := fun j => a * (z j : ℝ)
      center_bounds := fun j => Homogenization.bin_level_bounds (hH j) ha (z j)
      positive := fun ω hω => (mem_filter.mp (mem_filter.mp hω).1).2.1
      bin := by
        intro ω hω j
        obtain ⟨hgood, heq⟩ := mem_filter.mp hω
        have hb := hbin ω hgood j
        rw [heq] at hb
        exact ⟨hb.1, hb.2.le⟩ }
  have hbad : (∑ ω, if ∃ j, H j < f j ω then p ω else 0) ≤
      (Fintype.card ι : ℝ) * e ^ σ := by
    calc
      _ ≤ ∑ j, ∑ ω, if H j < f j ω then p ω else 0 := finite_union_mass_le p hp _
      _ ≤ ∑ _j : ι, e ^ σ := sum_le_sum (fun j _ =>
        surprise_tail hp hp1 he he1 (X j) (Y j) (hcard j))
      _ = _ := by simp
  have hsplit : (∑ ω ∈ good, p ω) +
      (∑ ω, if ∃ j, H j < f j ω then p ω else 0) = 1 := by
    rw [sum_filter, ← sum_add_distrib, ← hp1]
    apply sum_congr rfl
    intro ω _
    change (if 0 < p ω ∧ ∀ j, f j ω ≤ H j then p ω else 0) +
      (if ∃ j, H j < f j ω then p ω else 0) = p ω
    by_cases hω : p ω = 0
    · simp [hω]
    have hpos : 0 < p ω := lt_of_le_of_ne (hp ω) (Ne.symm hω)
    by_cases hgood : ∀ j, f j ω ≤ H j
    · have hn : ¬ ∃ j, H j < f j ω := by simpa only [not_exists, not_lt] using hgood
      simp [hpos, hgood, hn]
    · have hbad' : ∃ j, H j < f j ω := by simpa only [not_forall, not_le] using hgood
      simp only [hpos, hgood, and_false, ite_false, hbad', ite_true, zero_add]
  refine ⟨parts, Z, ?_, hmass, ?_⟩
  · intro z z' hne
    apply disjoint_left.mpr
    intro ω hω hω'
    have hz := (mem_filter.mp hω).2
    have hz' := (mem_filter.mp hω').2
    exact hne (hz.symm.trans hz')
  · change 1 - (Fintype.card ι : ℝ) * e ^ σ - θ ≤
      ∑ z ∈ Z, ∑ ω ∈ good.filter (fun ω => tag ω = z), p ω
    linarith

end ObservationHomogenization
end Submission.Lib.BR3Homogenization
