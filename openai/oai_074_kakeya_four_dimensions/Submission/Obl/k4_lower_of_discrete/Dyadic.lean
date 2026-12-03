import Submission.Obl.k4_lower_of_discrete.Cover
import WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.Dyadic

open Set Metric MeasureTheory
open scoped ENNReal NNReal

namespace Submission.Obl.k4_lower_of_discrete

noncomputable abbrev dyadicRadius := WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.dyadic

theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k :=
  WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.dyadic_pos k

theorem dyadicRadius_antitone : Antitone dyadicRadius :=
  WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.dyadic_antitone

theorem dyadicRadius_eq_zpow (k : ℕ) : dyadicRadius k = (2 : ℝ) ^ (-(k : ℤ)) := by
  simp [dyadicRadius, WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.dyadic,
    zpow_neg, inv_pow]

theorem dyadicRadius_eq_rpow (k : ℕ) : dyadicRadius k = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  simpa [zpow_neg] using dyadicRadius_eq_zpow k

/-- Indices in the half-open dyadic annulus of radii at scale `k`. -/
def dyadicClass (ρ : ℕ → ℝ) (k : ℕ) : Set ℕ :=
  {j | dyadicRadius (k + 1) < ρ j ∧ ρ j ≤ dyadicRadius k}

/-- The portion of a countable ball cover at one dyadic scale. -/
def dyadicCover {X : Type*} [MetricSpace X] (c : ℕ → X) (ρ : ℕ → ℝ)
    (k : ℕ) : Set X := ⋃ j ∈ dyadicClass ρ k, ball (c j) (ρ j)

theorem subset_iUnion_dyadicCover {X : Type*} [MetricSpace X]
    (c : ℕ → X) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j ∧ ρ j ≤ 1) :
    (⋃ j, ball (c j) (ρ j)) ⊆ ⋃ k, dyadicCover c ρ k := by
  rintro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one (hρ j).1 (hρ j).2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hk, hj⟩⟩⟩

theorem dyadicCover_eq_empty_of_lt {X : Type*} [MetricSpace X]
    (c : ℕ → X) (ρ : ℕ → ℝ) {N k : ℕ}
    (hρ : ∀ j, ρ j ≤ dyadicRadius N) (hk : k < N) :
    dyadicCover c ρ k = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨hjρ, _⟩ := mem_iUnion.mp hj
  exact (not_lt_of_ge ((hρ j).trans (dyadicRadius_antitone (by omega)))) hjρ.1

/-- Finite total Hausdorff cost implies that each scale class is finite. -/
theorem dyadicClass_finite (ρ : ℕ → ℝ) {s : ℝ} (hs : 0 < s)
    (hcost : (∑' j, ENNReal.ofReal (ρ j ^ s)) ≠ ⊤) (k : ℕ) :
    (dyadicClass ρ k).Finite := by
  have hpos : 0 < dyadicRadius (k + 1) ^ s :=
    Real.rpow_pos_of_pos (dyadicRadius_pos _) _
  apply (ENNReal.finite_const_le_of_tsum_ne_top hcost
    (ENNReal.ofReal_pos.mpr hpos).ne').subset
  intro j hj
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (dyadicRadius_pos _).le hj.1.le hs.le)

/-- The number of balls at a scale is bounded by the inverse cost of one ball. -/
theorem dyadicClass_card_le (ρ : ℕ → ℝ) {s : ℝ} (hs : 0 < s)
    (hcost : (∑' j, ENNReal.ofReal (ρ j ^ s)) ≤ 1)
    (k : ℕ) (F : Finset ℕ) (hF : (↑F : Set ℕ) ⊆ dyadicClass ρ k) :
    (F.card : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * s) := by
  have hpos : 0 < dyadicRadius (k + 1) ^ s :=
    Real.rpow_pos_of_pos (dyadicRadius_pos _) _
  have hbound : (F.card : ℝ) * dyadicRadius (k + 1) ^ s ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    calc
      ENNReal.ofReal ((F.card : ℝ) * dyadicRadius (k + 1) ^ s) =
          ∑ _j ∈ F, ENNReal.ofReal (dyadicRadius (k + 1) ^ s) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hpos.le)]
        simp
      _ ≤ ∑ j ∈ F, ENNReal.ofReal (ρ j ^ s) := by
        apply Finset.sum_le_sum
        intro j hj
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (dyadicRadius_pos _).le (hF hj).1.le hs.le)
      _ ≤ ∑' j, ENNReal.ofReal (ρ j ^ s) := ENNReal.sum_le_tsum F
      _ ≤ ENNReal.ofReal 1 := by simpa using hcost
  have hidentity : (dyadicRadius (k + 1) ^ s)⁻¹ =
      (2 : ℝ) ^ (((k : ℝ) + 1) * s) := by
    rw [dyadicRadius_eq_rpow, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    push_cast
    ring
  rw [← hidentity, ← one_div]
  exact (le_div_iff₀ hpos).mpr hbound

/-- A countable cover of a unit time interval has a scale carrying a polynomial
fraction of its time. The mesh ensures that the selected scale is at least `N`. -/
theorem exists_dyadic_mass {X : Type*} [MetricSpace X]
    (c : ℕ → X) (ρ : ℕ → ℝ) (f : ℝ → X) {N : ℕ}
    (hρ : ∀ j, 0 < ρ j ∧ ρ j ≤ dyadicRadius N)
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ ⋃ j, ball (c j) (ρ j)) :
    ∃ k : ℕ, N ≤ k ∧ ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) ≤
      volume {t : ℝ | t ∈ Icc 0 1 ∧ f t ∈ dyadicCover c ρ k} := by
  have hcover' : Icc (0 : ℝ) 1 ⊆ ⋃ k : ℕ,
      {t : ℝ | t ∈ Icc 0 1 ∧ f t ∈ dyadicCover c ρ k} := by
    intro t ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp (subset_iUnion_dyadicCover c ρ
      (fun j => ⟨(hρ j).1, (hρ j).2.trans
        (WangZahlLot.Obl.kakeya_three_le_dimH_of_tube_estimate.dyadic_le_one N)⟩)
      (hcover t ht))
    exact mem_iUnion.mpr ⟨k, ht, hk⟩
  have hsum : (1 : ℝ≥0∞) ≤ ∑' k : ℕ,
      volume {t : ℝ | t ∈ Icc 0 1 ∧ f t ∈ dyadicCover c ρ k} := by
    calc
      (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ _ := (measure_mono hcover').trans (measure_iUnion_le _)
  obtain ⟨k, hk⟩ := WangZahlLot.Seed.Kakeya.exists_le_of_le_tsum
    (by norm_num : (1 : ℝ≥0∞) ≠ 0) (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hsum
  have hk' : ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) ≤
      volume {t : ℝ | t ∈ Icc 0 1 ∧ f t ∈ dyadicCover c ρ k} := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact hk
  refine ⟨k, ?_, hk'⟩
  by_contra! hNk
  rw [dyadicCover_eq_empty_of_lt c ρ (fun j => (hρ j).2) hNk] at hk'
  have hpositive : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) := by
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hz : ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) ≤ 0 := by simpa using hk'
  exact hpositive.not_ge hz

/-- The outer measure of the parameter set yields one scale shared by a
polynomially large set of parameters. All witnesses may be nonmeasurable. -/
theorem exists_productive_scale {α X : Type*} [MeasurableSpace α] [MetricSpace X]
    (μ : Measure α) (A : Set α) (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ⊤)
    (c : ℕ → X) (ρ : ℕ → ℝ) (f : α → ℝ → X) {N : ℕ}
    (hρ : ∀ j, 0 < ρ j ∧ ρ j ≤ dyadicRadius N)
    (hcover : ∀ u ∈ A, ∀ t ∈ Icc (0 : ℝ) 1,
      f u t ∈ ⋃ j, ball (c j) (ρ j)) :
    ∃ k : ℕ, N ≤ k ∧ ENNReal.ofReal ((μ A).toReal / (4 * ((k : ℝ) + 1) ^ 2)) ≤
      μ {u | u ∈ A ∧ ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) ≤
        volume {t : ℝ | t ∈ Icc 0 1 ∧ f u t ∈ dyadicCover c ρ k}} := by
  let B : ℕ → Set α := fun k => {u | u ∈ A ∧ N ≤ k ∧
    ENNReal.ofReal (1 / (4 * ((k : ℝ) + 1) ^ 2)) ≤
      volume {t : ℝ | t ∈ Icc 0 1 ∧ f u t ∈ dyadicCover c ρ k}}
  have hAB : A ⊆ ⋃ k, B k := by
    intro u hu
    obtain ⟨k, hkN, hk⟩ := exists_dyadic_mass c ρ (f u) hρ (hcover u hu)
    exact mem_iUnion.mpr ⟨k, hu, hkN, hk⟩
  have hsum : μ A ≤ ∑' k, μ (B k) :=
    (measure_mono hAB).trans (measure_iUnion_le B)
  obtain ⟨k, hk⟩ := WangZahlLot.Seed.Kakeya.exists_le_of_le_tsum hA0 hAfin hsum
  have hk' : ENNReal.ofReal ((μ A).toReal / (4 * ((k : ℝ) + 1) ^ 2)) ≤ μ (B k) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hAfin,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact hk
  have hpositive : 0 < ENNReal.ofReal ((μ A).toReal / (4 * ((k : ℝ) + 1) ^ 2)) := by
    apply ENNReal.ofReal_pos.mpr
    exact div_pos (ENNReal.toReal_pos hA0 hAfin) (by positivity)
  have hNk : N ≤ k := by
    by_contra h
    have hB : B k = ∅ := by ext u; simp [B, h]
    rw [hB, measure_empty] at hk'
    exact hpositive.not_ge hk'
  refine ⟨k, hNk, ?_⟩
  simpa only [B, hNk, true_and] using hk'

/-- Enumerate the balls at one scale by a finite type, exactly as required by
the discrete estimate. -/
theorem exists_fin_dyadicCover {X : Type*} [MetricSpace X]
    (c : ℕ → X) (ρ : ℕ → ℝ) {s : ℝ} (hs : 0 < s)
    (hcost : (∑' j, ENNReal.ofReal (ρ j ^ s)) ≤ 1) (k : ℕ) :
    ∃ (m : ℕ) (z : Fin m → X) (r : Fin m → ℝ),
      (m : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * s) ∧
      (∀ j, (2 : ℝ) ^ (-((k : ℤ) + 1)) < r j ∧ r j ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
      dyadicCover c ρ k = ⋃ j, ball (z j) (r j) := by
  classical
  let F : Finset ℕ := (dyadicClass_finite ρ hs (ne_top_of_le_ne_top (by simp) hcost) k).toFinset
  have hF : ∀ j, j ∈ F ↔ j ∈ dyadicClass ρ k := by
    intro j
    exact Set.Finite.mem_toFinset _
  let e : Fin F.card ≃ {j // j ∈ F} := (Finset.equivFinOfCardEq rfl).symm
  refine ⟨F.card, fun j => c (e j), fun j => ρ (e j),
    dyadicClass_card_le ρ hs hcost k F (fun j hj => (hF j).mp hj), ?_, ?_⟩
  · intro j
    have hj := (hF (e j)).mp (e j).property
    simpa only [dyadicClass, mem_ofPred_eq, dyadicRadius_eq_zpow, Nat.cast_add, Nat.cast_one] using hj
  · ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨hjF, hxj⟩ := mem_iUnion.mp hj
      let jF : {j // j ∈ F} := ⟨j, (hF j).mpr hjF⟩
      exact mem_iUnion.mpr ⟨e.symm jF, by simpa only [Equiv.apply_symm_apply] using hxj⟩
    · intro hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e j, mem_iUnion.mpr ⟨(hF (e j)).mp (e j).property, hxj⟩⟩

end Submission.Obl.k4_lower_of_discrete
