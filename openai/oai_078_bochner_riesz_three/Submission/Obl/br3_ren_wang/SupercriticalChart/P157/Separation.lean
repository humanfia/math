-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/Separation.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Model

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/Separation.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

/-- A closed-ball population bound gives a separated subset, with its
entire loss retained as a population factor. -/
theorem separated_subset_of_local_bound {X : Type*} [MetricSpace X]
    (P : Finset X) (hP : P.Nonempty) {δ D : ℝ} (hδ : 0 ≤ δ) (hD : 1 ≤ D)
    (hlocal : ∀ x ∈ P, ((P.filter (fun y => dist y x ≤ δ)).card : ℝ) ≤ D) :
    ∃ Q : Finset X, Q ⊆ P ∧ Q.Nonempty ∧ (P.card : ℝ) ≤ D * Q.card ∧
      ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → δ ≤ dist x y := by
  classical
  have hD0 : 0 ≤ D := by linarith
  obtain ⟨f, hf⟩ := Submission.Obl.br3_kt_critical_incidence.metric_coloring_of_local_card
    P hδ (Nat.floor_pos.mpr hD) (fun x hx => (Nat.le_floor_iff hD0).mpr (hlocal x hx))
  obtain ⟨i, hi, hmax⟩ := (P.image f).exists_max_image
    (fun i => (P.filter (fun x => f x = i)).card) (hP.image f)
  let Q := P.filter (fun x => f x = i)
  have hQsub : Q ⊆ P := Finset.filter_subset _ _
  have hQne : Q.Nonempty := by
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxi⟩⟩
  refine ⟨Q, hQsub, hQne, ?_, ?_⟩
  · have hsum := Finset.card_eq_sum_card_image f P
    calc
      (P.card : ℝ) = ∑ j ∈ P.image f, ((P.filter (fun x => f x = j)).card : ℝ) := by
        exact_mod_cast hsum
      _ ≤ ∑ _j ∈ P.image f, (Q.card : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact_mod_cast hmax j hj
      _ = ((P.image f).card : ℝ) * Q.card := by simp
      _ ≤ (⌊D⌋₊ : ℝ) * Q.card := by
        apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
        have hcard : (P.image f).card ≤ ⌊D⌋₊ := by
          simpa only [Fintype.card_fin] using (Finset.card_le_univ (s := P.image f))
        exact_mod_cast hcard
      _ ≤ D * Q.card := mul_le_mul_of_nonneg_right
        (Nat.floor_le (by linarith : 0 ≤ D)) (Nat.cast_nonneg _)
  · intro x hx y hy hne
    obtain ⟨hxP, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyP, hyi⟩ := Finset.mem_filter.mp hy
    exact (hf x hxP y hyP hne (hxi.trans hyi.symm)).le

/-- The frozen configuration with only point separation omitted. The line
separation hypothesis is still present in every original attached pencil. -/
structure RawConfiguration (δ η s d : ℝ)
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) : Prop where
  nonempty : P.Nonempty
  point_box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  point_nc : ∀ (z : Plane) (R : ℝ), δ ≤ R → R ≤ 1 →
    ((P.filter (fun x => dist x z ≤ R)).card : ℝ) ≤ δ ^ (-η) * R ^ d * P.card
  mass_pos : 0 < m
  fiber : ∀ x ∈ P, (T x).card = m ∧
    (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → δ ≤ dist l l') ∧
    (∀ (z : Plane) (R : ℝ), δ ≤ R → R ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ R)).card : ℝ) ≤
        δ ^ (-η) * R ^ s * (T x).card) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ δ)

/-- Small collision populations can be paid from the input tolerance of R.
No attached line is removed from any retained point's pencil. -/
theorem RwEstimate.with_point_collisions {s d b : ℝ} (hR : RwEstimate s d b)
    {α : ℝ} (hα : 0 < α) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ δ : ℝ, 0 < δ → δ < D → δ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        RawConfiguration δ η s d P m T →
        (∀ x ∈ P, ((P.filter (fun y => dist y x ≤ δ)).card : ℝ) ≤ δ ^ (-η)) →
        c * δ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηR, D, c, hηR, hD, hc, hbound⟩ := hR α hα
  let η := ηR / 2
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro δ hδ hδD hδ1 P m T hcfg hlocal
  have hδpow : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    hδ hδ1.le (by linarith)
  obtain ⟨Q, hQP, hQne, hmass, hQsep⟩ := separated_subset_of_local_bound P hcfg.nonempty
    hδ.le hδpow hlocal
  have hηpow : δ ^ (-η) ≤ δ ^ (-ηR) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by dsimp [η]; linarith)
  have hcfgQ : Cfg δ ηR s d Q m T := by
    unfold Cfg
    refine ⟨hQne, (fun x hx => hcfg.point_box x (hQP hx)), hQsep, ?_, hcfg.mass_pos, ?_⟩
    · intro z R hδR hR1
      have hR0 : 0 ≤ R := hδ.le.trans hδR
      have hnc := hcfg.point_nc z R hδR hR1
      have hcount : ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤
          ((P.filter (fun x => dist x z ≤ R)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQP))
      have hpow : δ ^ (-η) * δ ^ (-η) = δ ^ (-ηR) := by
        rw [← Real.rpow_add hδ]
        congr 1
        dsimp [η]
        ring
      calc
        _ ≤ δ ^ (-η) * R ^ d * P.card := hcount.trans hnc
        _ ≤ δ ^ (-η) * R ^ d * (δ ^ (-η) * Q.card) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
        _ = δ ^ (-ηR) * R ^ d * Q.card := by rw [← hpow]; ring
    · intro x hx
      obtain ⟨hm, hbox, hsep, hnc, hinc⟩ := hcfg.fiber x (hQP hx)
      refine ⟨hm, hbox, hsep, ?_, hinc⟩
      intro z R hδR hR1
      refine (hnc z R hδR hR1).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hηpow
          (Real.rpow_nonneg (hδ.le.trans hδR) _)) (Nat.cast_nonneg _)
  have h := hbound δ hδ hδD Q m T hcfgQ
  refine h.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))
  intro l hl
  obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
  exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hl⟩

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
