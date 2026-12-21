import Mathlib

/-!
# Weighted `L²` bounds for families of planar strips (Córdoba)

Adapted from: here:o289 (x1047, `Submission/Obl/k4_profile_adapted_potential_completion/StripL2.lean`,
commit d023f71b), written there at x1051's request for the Width step.

Generic, Mathlib-only kernel: the
average number of strips with separated slopes through a point, weighted by strip area, is
`O(log n)`. Strips are graphs over a time interval,
`strip t₀ t₁ b s w = {p | p.1 ∈ [t₀, t₁], |p.2 - (b + s p.1)| ≤ w / 2}`, and all measures are
Lebesgue measure on `ℝ × ℝ`. No original law, density domination or list supplier is assumed
here: callers must provide those separately.

* `integral_sq_sum_indicator_le`: Schur / row-sum layer for any finite family of finite-measure
  sets: `∫ (∑ aⱼ 1_{Tⱼ})² ≤ (max row sum of μ (Tⱼ ∩ Tₖ)) ∑ aⱼ²`.
* `volume_strip_inter_le`, `volume_strip_inter_le_of_ne`: the area of the intersection of two
  strips of width `w` is at most `w (t₁ - t₀)`, and at most `w · 2 w / |s₁ - s₂|`.
* `sum_rowTerm_le`: if every slope has at most `P` slopes within `δ` of it, the row sums of the
  strip kernel are at most `P (t₁ - t₀) + 4 P (w / δ) (1 + log n)`.
* `integral_sq_sum_strip_le`: Córdoba's bound
  `∫ (∑ aⱼ 1_{Tⱼ})² ≤ w (P (t₁ - t₀) + 4 P (w / δ) (1 + log n)) ∑ aⱼ²`.
* `sum_measureReal_inter_high_le`, `sum_volume_strip_inter_high_le`: Markov deletion — the total
  area of the strips at points covered by more than `M` of them is at most `(∫ mult²) / M`.
-/

namespace Submission.Lib.K4StripCordoba

open MeasureTheory Set Finset
open scoped ENNReal

noncomputable section

section Schur

variable {X : Type*} {ι : Type*}

lemma sq_sum_indicator (s : Finset ι) (T : ι → Set X) (a : ι → ℝ) (x : X) :
    (∑ j ∈ s, a j * (T j).indicator (fun _ => (1 : ℝ)) x) ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, a j * a k * (T j ∩ T k).indicator (fun _ => (1 : ℝ)) x := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hj : x ∈ T j <;> by_cases hk : x ∈ T k <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hj, hk]

/-- Schur's test for a symmetric nonnegative finite kernel. -/
lemma schur_sum_le (s : Finset ι) (m : ι → ι → ℝ) (hm : ∀ j k, 0 ≤ m j k)
    (hsymm : ∀ j k, m j k = m k j) (a : ι → ℝ) (R : ℝ)
    (hrow : ∀ j ∈ s, ∑ k ∈ s, m j k ≤ R) :
    ∑ j ∈ s, ∑ k ∈ s, a j * a k * m j k ≤ R * ∑ j ∈ s, a j ^ 2 := by
  have h1 : ∀ j ∈ s, ∀ k ∈ s,
      a j * a k * m j k ≤ (a j ^ 2 / 2) * m j k + (a k ^ 2 / 2) * m j k := by
    intro j _ k _
    have : a j * a k ≤ a j ^ 2 / 2 + a k ^ 2 / 2 := by nlinarith [sq_nonneg (a j - a k)]
    nlinarith [hm j k]
  have e1 : ∑ j ∈ s, ∑ k ∈ s, ((a j ^ 2 / 2) * m j k + (a k ^ 2 / 2) * m j k)
      = ∑ j ∈ s, ∑ k ∈ s, (a j ^ 2 / 2) * m j k
        + ∑ j ∈ s, ∑ k ∈ s, (a k ^ 2 / 2) * m j k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib
  have e2 : ∑ j ∈ s, ∑ k ∈ s, (a k ^ 2 / 2) * m j k
      = ∑ j ∈ s, ∑ k ∈ s, (a j ^ 2 / 2) * m j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hsymm]
  have e3 : ∀ j ∈ s, ∑ k ∈ s, (a j ^ 2 / 2) * m j k = (a j ^ 2 / 2) * ∑ k ∈ s, m j k :=
    fun j _ => (Finset.mul_sum _ _ _).symm
  calc ∑ j ∈ s, ∑ k ∈ s, a j * a k * m j k
      ≤ ∑ j ∈ s, ∑ k ∈ s, ((a j ^ 2 / 2) * m j k + (a k ^ 2 / 2) * m j k) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => h1 j hj k hk
    _ = ∑ j ∈ s, a j ^ 2 * ∑ k ∈ s, m j k := by
        rw [e1, e2, ← two_mul, Finset.sum_congr rfl e3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j ∈ s, a j ^ 2 * R :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hrow j hj) (sq_nonneg _)
    _ = R * ∑ j ∈ s, a j ^ 2 := by rw [← Finset.sum_mul, mul_comm]

variable [MeasurableSpace X] (μ : Measure X)

/-- **Schur / row-sum layer.** For any finite family of measurable sets of finite measure,
the `L²` norm of a weighted sum of their indicators is controlled by the largest row sum of
the pairwise intersection measures. -/
theorem integral_sq_sum_indicator_le (s : Finset ι) (T : ι → Set X)
    (hT : ∀ j, MeasurableSet (T j)) (hfin : ∀ j, μ (T j) ≠ ∞) (a : ι → ℝ) (R : ℝ)
    (hrow : ∀ j ∈ s, ∑ k ∈ s, μ.real (T j ∩ T k) ≤ R) :
    ∫ x, (∑ j ∈ s, a j * (T j).indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂μ
      ≤ R * ∑ j ∈ s, a j ^ 2 := by
  have hint : ∀ j k, Integrable (fun x => a j * a k * (T j ∩ T k).indicator (fun _ => (1 : ℝ)) x) μ := by
    intro j k
    refine Integrable.const_mul ?_ _
    refine (integrable_indicator_iff ((hT j).inter (hT k))).2 ?_
    exact integrableOn_const (ne_top_of_le_ne_top (hfin j) (measure_mono Set.inter_subset_left))
  have hval : ∫ x, (∑ j ∈ s, a j * (T j).indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂μ
      = ∑ j ∈ s, ∑ k ∈ s, a j * a k * μ.real (T j ∩ T k) := by
    simp_rw [sq_sum_indicator]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => hint j k]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    congr 1
    exact integral_indicator_one ((hT j).inter (hT k))
  rw [hval]
  exact schur_sum_le s (fun j k => μ.real (T j ∩ T k)) (fun j k => measureReal_nonneg)
    (fun j k => by rw [Set.inter_comm]) a R hrow

end Schur

/-! ## Strips and their pairwise intersections -/

section Strips

/-- The strip of vertical width `w` around the segment `t ↦ b + s * t`, `t ∈ [t₀, t₁]`. -/
def strip (t₀ t₁ b s w : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc t₀ t₁ ∧ |p.2 - (b + s * p.1)| ≤ w / 2}

lemma measurableSet_strip (t₀ t₁ b s w : ℝ) : MeasurableSet (strip t₀ t₁ b s w) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁} := measurable_fst measurableSet_Icc
  have h2 : MeasurableSet {p : ℝ × ℝ | |p.2 - (b + s * p.1)| ≤ w / 2} :=
    measurableSet_le (by fun_prop) measurable_const
  exact h1.inter h2

/-- The set of times at which two strips of width `w` can meet. -/
def meetTimes (b₁ s₁ b₂ s₂ w : ℝ) : Set ℝ := {t | |(b₁ + s₁ * t) - (b₂ + s₂ * t)| ≤ w}

lemma measurableSet_meetTimes (b₁ s₁ b₂ s₂ w : ℝ) :
    MeasurableSet (meetTimes b₁ s₁ b₂ s₂ w) :=
  measurableSet_le (by fun_prop) measurable_const

lemma volume_meetTimes_le {b₁ s₁ b₂ s₂ w : ℝ} (h : s₁ ≠ s₂) :
    volume (meetTimes b₁ s₁ b₂ s₂ w) ≤ ENNReal.ofReal (2 * w / |s₁ - s₂|) := by
  have hd : 0 < |s₁ - s₂| := abs_pos.2 (sub_ne_zero.2 h)
  set c : ℝ := -(b₁ - b₂) / (s₁ - s₂)
  have hsub : meetTimes b₁ s₁ b₂ s₂ w ⊆ Icc (c - w / |s₁ - s₂|) (c + w / |s₁ - s₂|) := by
    intro t ht
    simp only [meetTimes, Set.mem_ofPred_eq] at ht
    have hne : s₁ - s₂ ≠ 0 := sub_ne_zero.2 h
    have key : (b₁ + s₁ * t) - (b₂ + s₂ * t) = (s₁ - s₂) * (t - c) := by
      simp only [c]; field_simp; ring
    rw [key, abs_mul] at ht
    have : |t - c| ≤ w / |s₁ - s₂| := by rw [le_div_iff₀ hd]; linarith [mul_comm |s₁ - s₂| |t - c|]
    rw [abs_le] at this
    constructor <;> linarith
  calc volume (meetTimes b₁ s₁ b₂ s₂ w)
      ≤ volume (Icc (c - w / |s₁ - s₂|) (c + w / |s₁ - s₂|)) := measure_mono hsub
    _ = ENNReal.ofReal (2 * w / |s₁ - s₂|) := by
        rw [Real.volume_Icc]; congr 1; ring

/-- Pointwise bound on the vertical slices of the intersection of two strips. -/
lemma volume_slice_strip_inter_le (t₀ t₁ b₁ s₁ b₂ s₂ w : ℝ) (t : ℝ) :
    volume (Prod.mk t ⁻¹' (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w))
      ≤ (Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w).indicator (fun _ => ENNReal.ofReal w) t := by
  by_cases ht : t ∈ Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w
  · rw [Set.indicator_of_mem ht]
    have hsub : Prod.mk t ⁻¹' (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w)
        ⊆ Icc (b₁ + s₁ * t - w / 2) (b₁ + s₁ * t + w / 2) := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_inter_iff, strip, Set.mem_ofPred_eq] at hx
      have := hx.1.2
      rw [abs_le] at this
      constructor <;> linarith
    calc volume (Prod.mk t ⁻¹' (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w))
        ≤ volume (Icc (b₁ + s₁ * t - w / 2) (b₁ + s₁ * t + w / 2)) := measure_mono hsub
      _ = ENNReal.ofReal w := by rw [Real.volume_Icc]; congr 1; ring
  · rw [Set.indicator_of_notMem ht]
    have hempty : Prod.mk t ⁻¹' (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_inter_iff, strip, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 _ h2'
      apply ht
      refine ⟨h1.1, ?_⟩
      simp only [meetTimes, Set.mem_ofPred_eq]
      have e : (b₁ + s₁ * t) - (b₂ + s₂ * t) = (x - (b₂ + s₂ * t)) - (x - (b₁ + s₁ * t)) := by ring
      rw [e]
      calc |(x - (b₂ + s₂ * t)) - (x - (b₁ + s₁ * t))|
          ≤ |x - (b₂ + s₂ * t)| + |x - (b₁ + s₁ * t)| := abs_sub _ _
        _ ≤ w / 2 + w / 2 := add_le_add h2' h1.2
        _ = w := by ring
    rw [hempty, measure_empty]

/-- The intersection of two strips has area at most `w` times the measure of the set of
times at which they can meet. -/
lemma volume_strip_inter_le_meet (t₀ t₁ b₁ s₁ b₂ s₂ w : ℝ) :
    volume (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w)
      ≤ ENNReal.ofReal w * volume (Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w) := by
  have hmeas := (measurableSet_strip t₀ t₁ b₁ s₁ w).inter (measurableSet_strip t₀ t₁ b₂ s₂ w)
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl,
    Measure.prod_apply hmeas]
  calc ∫⁻ t, volume (Prod.mk t ⁻¹' (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w))
      ≤ ∫⁻ t, (Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w).indicator (fun _ => ENNReal.ofReal w) t :=
        lintegral_mono fun t => volume_slice_strip_inter_le t₀ t₁ b₁ s₁ b₂ s₂ w t
    _ = ENNReal.ofReal w * volume (Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w) :=
        lintegral_indicator_const (measurableSet_Icc.inter (measurableSet_meetTimes _ _ _ _ _)) _

lemma volume_strip_inter_le (t₀ t₁ b₁ s₁ b₂ s₂ w : ℝ) (hw : 0 ≤ w) :
    volume (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w) ≤ ENNReal.ofReal (w * (t₁ - t₀)) := by
  calc volume (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w)
      ≤ ENNReal.ofReal w * volume (Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w) :=
        volume_strip_inter_le_meet _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal w * volume (Icc t₀ t₁) := by gcongr; exact Set.inter_subset_left
    _ = ENNReal.ofReal (w * (t₁ - t₀)) := by rw [Real.volume_Icc, ENNReal.ofReal_mul hw]

lemma volume_strip_inter_le_of_ne (t₀ t₁ b₁ s₁ b₂ s₂ w : ℝ) (hw : 0 ≤ w) (h : s₁ ≠ s₂) :
    volume (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w)
      ≤ ENNReal.ofReal (w * (2 * w / |s₁ - s₂|)) := by
  calc volume (strip t₀ t₁ b₁ s₁ w ∩ strip t₀ t₁ b₂ s₂ w)
      ≤ ENNReal.ofReal w * volume (Icc t₀ t₁ ∩ meetTimes b₁ s₁ b₂ s₂ w) :=
        volume_strip_inter_le_meet _ _ _ _ _ _ _
    _ ≤ ENNReal.ofReal w * volume (meetTimes b₁ s₁ b₂ s₂ w) := by
        gcongr; exact Set.inter_subset_right
    _ ≤ ENNReal.ofReal w * ENNReal.ofReal (2 * w / |s₁ - s₂|) := by
        gcongr; exact volume_meetTimes_le h
    _ = ENNReal.ofReal (w * (2 * w / |s₁ - s₂|)) := (ENNReal.ofReal_mul hw).symm

lemma volume_strip_le (t₀ t₁ b s w : ℝ) (hw : 0 ≤ w) :
    volume (strip t₀ t₁ b s w) ≤ ENNReal.ofReal (w * (t₁ - t₀)) := by
  have := volume_strip_inter_le t₀ t₁ b s b s w hw
  rwa [Set.inter_self] at this

lemma volume_strip_ne_top (t₀ t₁ b s w : ℝ) (hw : 0 ≤ w) : volume (strip t₀ t₁ b s w) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (volume_strip_le t₀ t₁ b s w hw)

end Strips

/-! ## Row sums for separated slopes -/

section RowSums

/-- The sum of reciprocals over a finite set of positive integers is at most the harmonic
number of its cardinality. -/
lemma sum_inv_le_harmonic (T : Finset ℕ) (h0 : (0 : ℕ) ∉ T) :
    ∑ m ∈ T, ((m : ℝ))⁻¹ ≤ (harmonic T.card : ℝ) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl a (hlt a h)
    have h0T : (0 : ℕ) ∉ T := fun h => h0 (Finset.mem_insert_of_mem h)
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ Finset.mem_insert_self a T)
    have hcard : T.card + 1 ≤ a := by
      have hsub : T ⊆ Finset.Ioo 0 a := by
        intro x hx
        rw [Finset.mem_Ioo]
        exact ⟨Nat.pos_of_ne_zero fun h => h0T (h ▸ hx), hlt x hx⟩
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ioo] at this
      omega
    rw [Finset.sum_insert haT, Finset.card_insert_of_notMem haT, harmonic_succ]
    push_cast
    have hinv : ((a : ℝ))⁻¹ ≤ ((T.card : ℝ) + 1)⁻¹ := by
      apply inv_anti₀ (by positivity)
      exact_mod_cast hcard
    linarith [ih h0T]

variable {ι : Type*}

/-- If every slope has at most `P` slopes within `δ` of it, then any set of indices whose
slopes are pairwise within `δ` has at most `P` elements. -/
lemma card_le_of_pairwise_close (S : Finset ι) (s : ι → ℝ) (δ : ℝ) (P : ℕ)
    (hsep : ∀ j ∈ S, (S.filter fun k => |s j - s k| < δ).card ≤ P)
    (A : Finset ι) (hAS : A ⊆ S) (hA : ∀ k ∈ A, ∀ k' ∈ A, |s k - s k'| < δ) :
    A.card ≤ P := by
  rcases A.eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
  · simp [h]
  · calc A.card ≤ (S.filter fun k => |s k₀ - s k| < δ).card := by
          apply Finset.card_le_card
          intro k hk
          rw [Finset.mem_filter]
          exact ⟨hAS hk, hA k₀ hk₀ k hk⟩
      _ ≤ P := hsep k₀ (hAS hk₀)

/-- The kernel bounding the normalised intersection of two strips. -/
def rowTerm (s : ι → ℝ) (δ h w : ℝ) (j k : ι) : ℝ :=
  if |s j - s k| < δ then h else 2 * w / |s j - s k|

/-- **Harmonic row-sum bound.** If every slope has at most `P` slopes within `δ` of it, the
row sums of the strip kernel are `O(P (h + (w/δ) log n))`. -/
theorem sum_rowTerm_le (S : Finset ι) (s : ι → ℝ) (δ h w : ℝ) (P : ℕ) (hδ : 0 < δ)
    (hh : 0 ≤ h) (hw : 0 ≤ w)
    (hsep : ∀ j ∈ S, (S.filter fun k => |s j - s k| < δ).card ≤ P) (j : ι) (hj : j ∈ S) :
    ∑ k ∈ S, rowTerm s δ h w j k ≤ P * h + 4 * P * (w / δ) * (1 + Real.log S.card) := by
  classical
  set near := S.filter fun k => |s j - s k| < δ with hnear
  set far := S.filter fun k => ¬ |s j - s k| < δ with hfar
  have hsplit : ∑ k ∈ S, rowTerm s δ h w j k
      = ∑ k ∈ near, h + ∑ k ∈ far, 2 * w / |s j - s k| := by
    simp only [rowTerm]
    rw [Finset.sum_ite]
  -- the near part
  have hnear_le : ∑ k ∈ near, h ≤ P * h := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsep j hj) hh
  -- the far part
  set mk : ι → ℕ := fun k => ⌊|s j - s k| / δ⌋₊ with hmk
  have hfar_mem : ∀ k ∈ far, δ ≤ |s j - s k| := by
    intro k hk
    rw [Finset.mem_filter] at hk
    exact not_lt.1 hk.2
  have hmk_pos : ∀ k ∈ far, 1 ≤ mk k := by
    intro k hk
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hδ, one_mul]
    exact hfar_mem k hk
  have hmk_le : ∀ k ∈ far, (mk k : ℝ) * δ ≤ |s j - s k| := by
    intro k hk
    have := Nat.floor_le (div_nonneg (abs_nonneg (s j - s k)) hδ.le)
    rwa [le_div_iff₀ hδ] at this
  have hterm : ∀ k ∈ far, 2 * w / |s j - s k| ≤ (2 * w / δ) * ((mk k : ℝ))⁻¹ := by
    intro k hk
    have hm : (0 : ℝ) < mk k := by exact_mod_cast hmk_pos k hk
    calc 2 * w / |s j - s k| ≤ 2 * w / ((mk k : ℝ) * δ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hmk_le k hk)
      _ = (2 * w / δ) * ((mk k : ℝ))⁻¹ := by field_simp
  -- each fiber of `mk` on the far set has at most `2P` elements
  have hfiber : ∀ m : ℕ, (far.filter fun k => mk k = m).card ≤ 2 * P := by
    intro m
    set fib := far.filter fun k => mk k = m
    have hfibS : fib ⊆ S := fun k hk => (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
    have hwin : ∀ k ∈ fib, (m : ℝ) * δ ≤ |s j - s k| ∧ |s j - s k| < ((m : ℝ) + 1) * δ := by
      intro k hk
      have hk' := (Finset.mem_filter.1 hk).2
      have := (Nat.floor_eq_iff (div_nonneg (abs_nonneg (s j - s k)) hδ.le)).1 hk'
      rw [le_div_iff₀ hδ, div_lt_iff₀ hδ] at this
      exact this
    have hcover : fib ⊆ (fib.filter fun k => s j < s k) ∪ (fib.filter fun k => s k < s j) := by
      intro k hk
      rcases lt_trichotomy (s j) (s k) with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h⟩)
      · exfalso
        have := (hwin k hk)
        have hfk := hfar_mem k (Finset.mem_filter.1 hk).1
        rw [h, sub_self, abs_zero] at hfk
        linarith
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, h⟩)
    have hup : (fib.filter fun k => s j < s k).card ≤ P := by
      apply card_le_of_pairwise_close S s δ P hsep _ ((Finset.filter_subset _ _).trans hfibS)
      intro k hk k' hk'
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk1', hk2'⟩ := Finset.mem_filter.1 hk'
      have e1 : |s j - s k| = s k - s j := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
      have e2 : |s j - s k'| = s k' - s j := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
      have w1 := hwin k hk1
      have w2 := hwin k' hk1'
      rw [e1] at w1
      rw [e2] at w2
      rw [abs_lt]
      constructor <;> nlinarith
    have hdown : (fib.filter fun k => s k < s j).card ≤ P := by
      apply card_le_of_pairwise_close S s δ P hsep _ ((Finset.filter_subset _ _).trans hfibS)
      intro k hk k' hk'
      obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
      obtain ⟨hk1', hk2'⟩ := Finset.mem_filter.1 hk'
      have e1 : |s j - s k| = s j - s k := abs_of_pos (by linarith)
      have e2 : |s j - s k'| = s j - s k' := abs_of_pos (by linarith)
      have w1 := hwin k hk1
      have w2 := hwin k' hk1'
      rw [e1] at w1
      rw [e2] at w2
      rw [abs_lt]
      constructor <;> nlinarith
    calc fib.card ≤ ((fib.filter fun k => s j < s k) ∪ (fib.filter fun k => s k < s j)).card :=
          Finset.card_le_card hcover
      _ ≤ (fib.filter fun k => s j < s k).card + (fib.filter fun k => s k < s j).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * P := by omega
  -- the image of `mk` avoids zero
  have h0img : (0 : ℕ) ∉ far.image mk := by
    intro h
    obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 h
    have := hmk_pos k hk
    omega
  have hcard_img : (far.image mk).card ≤ S.card :=
    (Finset.card_image_le).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hlog : Real.log (far.image mk).card ≤ Real.log S.card := by
    rcases Nat.eq_zero_or_pos (far.image mk).card with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hcard_img)
  have hsum_inv : ∑ k ∈ far, ((mk k : ℝ))⁻¹ ≤ 2 * P * (1 + Real.log S.card) := by
    rw [Finset.sum_comp (fun m : ℕ => ((m : ℝ))⁻¹) mk]
    calc ∑ m ∈ far.image mk, (far.filter fun k => mk k = m).card • ((m : ℝ))⁻¹
        ≤ ∑ m ∈ far.image mk, (2 * P : ℝ) * ((m : ℝ))⁻¹ := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber m) (by positivity)
      _ = (2 * P : ℝ) * ∑ m ∈ far.image mk, ((m : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * P : ℝ) * (harmonic (far.image mk).card : ℝ) := by
          gcongr; exact sum_inv_le_harmonic _ h0img
      _ ≤ (2 * P : ℝ) * (1 + Real.log S.card) := by
          gcongr
          exact (harmonic_le_one_add_log _).trans (by linarith)
  have hfar_le : ∑ k ∈ far, 2 * w / |s j - s k| ≤ 4 * P * (w / δ) * (1 + Real.log S.card) := by
    calc ∑ k ∈ far, 2 * w / |s j - s k| ≤ ∑ k ∈ far, (2 * w / δ) * ((mk k : ℝ))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (2 * w / δ) * ∑ k ∈ far, ((mk k : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * w / δ) * (2 * P * (1 + Real.log S.card)) := by gcongr
      _ = 4 * P * (w / δ) * (1 + Real.log S.card) := by ring
  rw [hsplit]
  linarith

end RowSums

/-! ## Córdoba's bound and the multiplicity corollary -/

section Cordoba

variable {ι : Type*}

/-- **Córdoba's `L²` strip bound.** Let `T j` be the strip of width `w` around
`t ↦ b j + s j * t` over `[t₀, t₁]`. If every slope has at most `P` slopes (itself included)
within `δ` of it, then for all real weights
`∫ (∑ⱼ aⱼ 1_{T j})² ≤ w (P (t₁ - t₀) + 4 P (w / δ) (1 + log n)) ∑ⱼ aⱼ²`, `n = #S`. -/
theorem integral_sq_sum_strip_le (S : Finset ι) (t₀ t₁ w δ : ℝ) (b s a : ι → ℝ) (P : ℕ)
    (ht : t₀ ≤ t₁) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hsep : ∀ j ∈ S, (S.filter fun k => |s j - s k| < δ).card ≤ P) :
    ∫ x, (∑ j ∈ S, a j * (strip t₀ t₁ (b j) (s j) w).indicator (fun _ => (1 : ℝ)) x) ^ 2
      ≤ w * (P * (t₁ - t₀) + 4 * P * (w / δ) * (1 + Real.log S.card)) * ∑ j ∈ S, a j ^ 2 := by
  have hh : 0 ≤ t₁ - t₀ := sub_nonneg.2 ht
  apply integral_sq_sum_indicator_le volume S (fun j => strip t₀ t₁ (b j) (s j) w)
    (fun j => measurableSet_strip _ _ _ _ _)
  · exact fun j => volume_strip_ne_top _ _ _ _ _ hw
  · intro j hj
    have hterm : ∀ k ∈ S, volume.real (strip t₀ t₁ (b j) (s j) w ∩ strip t₀ t₁ (b k) (s k) w)
        ≤ w * rowTerm s δ (t₁ - t₀) w j k := by
      intro k _
      rw [measureReal_def]
      unfold rowTerm
      split_ifs with hjk
      · exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hw hh)
          (volume_strip_inter_le _ _ _ _ _ _ _ hw)
      · have hne : s j ≠ s k := by
          intro h
          apply hjk
          rw [h, sub_self, abs_zero]
          exact hδ
        exact ENNReal.toReal_le_of_le_ofReal (by positivity)
          (volume_strip_inter_le_of_ne _ _ _ _ _ _ _ hw hne)
    calc ∑ k ∈ S, volume.real (strip t₀ t₁ (b j) (s j) w ∩ strip t₀ t₁ (b k) (s k) w)
        ≤ ∑ k ∈ S, w * rowTerm s δ (t₁ - t₀) w j k := Finset.sum_le_sum hterm
      _ = w * ∑ k ∈ S, rowTerm s δ (t₁ - t₀) w j k := (Finset.mul_sum _ _ _).symm
      _ ≤ w * (P * (t₁ - t₀) + 4 * P * (w / δ) * (1 + Real.log S.card)) := by
          gcongr
          exact sum_rowTerm_le S s δ (t₁ - t₀) w P hδ hh hw hsep j hj

end Cordoba

section Multiplicity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) {ι : Type*}

/-- The number of sets of the family containing `x`. -/
def mult (S : Finset ι) (T : ι → Set X) (x : X) : ℝ :=
  ∑ j ∈ S, (T j).indicator (fun _ => (1 : ℝ)) x

omit [MeasurableSpace X] in
lemma mult_nonneg (S : Finset ι) (T : ι → Set X) (x : X) : 0 ≤ mult S T x :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x

lemma measurable_mult (S : Finset ι) (T : ι → Set X) (hT : ∀ j, MeasurableSet (T j)) :
    Measurable (mult S T) := by
  unfold mult
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator (hT j)

lemma integrable_mult (S : Finset ι) (T : ι → Set X) (hT : ∀ j, MeasurableSet (T j))
    (hfin : ∀ j, μ (T j) ≠ ∞) : Integrable (mult S T) μ := by
  unfold mult
  exact integrable_finsetSum _ fun j _ =>
    (integrable_indicator_iff (hT j)).2 (integrableOn_const (hfin j))

lemma integrable_mult_sq (S : Finset ι) (T : ι → Set X) (hT : ∀ j, MeasurableSet (T j))
    (hfin : ∀ j, μ (T j) ≠ ∞) : Integrable (fun x => mult S T x ^ 2) μ := by
  have : (fun x => mult S T x ^ 2) = fun x => ∑ j ∈ S, ∑ k ∈ S,
      (1 : ℝ) * 1 * (T j ∩ T k).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    rw [← sq_sum_indicator]
    simp [mult]
  rw [this]
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => ?_
  refine Integrable.const_mul ?_ _
  refine (integrable_indicator_iff ((hT j).inter (hT k))).2 ?_
  exact integrableOn_const (ne_top_of_le_ne_top (hfin j) (measure_mono Set.inter_subset_left))

/-- **Markov overlap deletion.** The total measure of the family's sets at points where more
than `M` of them overlap is at most `(∫ mult²) / M`. -/
theorem sum_measureReal_inter_high_le (S : Finset ι) (T : ι → Set X)
    (hT : ∀ j, MeasurableSet (T j)) (hfin : ∀ j, μ (T j) ≠ ∞) (M : ℝ) (hM : 0 < M) :
    ∑ j ∈ S, μ.real (T j ∩ {x | M < mult S T x}) ≤ (∫ x, mult S T x ^ 2 ∂μ) / M := by
  set E := {x | M < mult S T x} with hE
  have hEm : MeasurableSet E := measurableSet_lt measurable_const (measurable_mult S T hT)
  have hfinE : ∀ j, μ (T j ∩ E) ≠ ∞ :=
    fun j => ne_top_of_le_ne_top (hfin j) (measure_mono Set.inter_subset_left)
  have h1 : ∑ j ∈ S, μ.real (T j ∩ E) = ∫ x, E.indicator (mult S T) x ∂μ := by
    have : ∀ j ∈ S, μ.real (T j ∩ E) = ∫ x, (T j ∩ E).indicator (fun _ => (1 : ℝ)) x ∂μ :=
      fun j _ => (integral_indicator_one ((hT j).inter hEm)).symm
    rw [Finset.sum_congr rfl this, ← integral_finsetSum _ fun j _ =>
      (integrable_indicator_iff ((hT j).inter hEm)).2 (integrableOn_const (hfinE j))]
    congr 1
    funext x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      unfold mult
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x ∈ T j
      · simp [Set.indicator_of_mem, hj, hx]
      · simp [Set.indicator_of_notMem, hj]
    · rw [Set.indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [Set.indicator_of_notMem, hx]
  have h2 : ∀ x, E.indicator (mult S T) x ≤ mult S T x ^ 2 / M := by
    intro x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx, le_div_iff₀ hM]
      have hx' : M < mult S T x := hx
      nlinarith [mult_nonneg S T x]
    · rw [Set.indicator_of_notMem hx]
      exact div_nonneg (sq_nonneg _) hM.le
  rw [h1, ← integral_div]
  exact integral_mono ((integrable_indicator_iff hEm).2 (integrable_mult μ S T hT hfin).integrableOn)
    ((integrable_mult_sq μ S T hT hfin).div_const M) h2

end Multiplicity

section CordobaMultiplicity

variable {ι : Type*}

/-- **Córdoba with Markov deletion.** Under the slope-separation hypothesis of
`integral_sq_sum_strip_le`, the total area of the strips at points covered by more than `M`
strips is at most `w (P (t₁ - t₀) + 4 P (w / δ) (1 + log n)) n / M`. Since the total area of the
strips is `n w (t₁ - t₀)`, the deleted fraction is at most
`(P + 4 P (w / (δ (t₁ - t₀))) (1 + log n)) / M`. -/
theorem sum_volume_strip_inter_high_le (S : Finset ι) (t₀ t₁ w δ : ℝ) (b s : ι → ℝ) (P : ℕ)
    (ht : t₀ ≤ t₁) (hw : 0 ≤ w) (hδ : 0 < δ)
    (hsep : ∀ j ∈ S, (S.filter fun k => |s j - s k| < δ).card ≤ P) (M : ℝ) (hM : 0 < M) :
    ∑ j ∈ S, volume.real (strip t₀ t₁ (b j) (s j) w ∩
        {x | M < mult S (fun k => strip t₀ t₁ (b k) (s k) w) x})
      ≤ w * (P * (t₁ - t₀) + 4 * P * (w / δ) * (1 + Real.log S.card)) * S.card / M := by
  have hfin : ∀ j, volume (strip t₀ t₁ (b j) (s j) w) ≠ ∞ :=
    fun j => volume_strip_ne_top _ _ _ _ _ hw
  refine (sum_measureReal_inter_high_le volume S _ (fun j => measurableSet_strip _ _ _ _ _)
    hfin M hM).trans ?_
  gcongr
  have := integral_sq_sum_strip_le S t₀ t₁ w δ b s (fun _ => 1) P ht hw hδ hsep
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at this
  simpa [mult] using this

end CordobaMultiplicity

end

end Submission.Lib.K4StripCordoba
