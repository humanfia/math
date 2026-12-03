import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Degree
import Submission.Lib.BR3TwoSided.Regularization

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open scoped BigOperators
open Submission.Lib.BR3TwoSided (Configuration Lower)

/-- Apply a finite collection of incidence restrictions simultaneously. -/
noncomputable def trimFibre {X Y K : Type*} (T : X → Finset Y)
    (levels : Finset K) (V : K → X → Finset Y) (x : X) : Finset Y := by
  classical
  exact (T x).filter (fun l => ∀ k ∈ levels, l ∈ V k x)

theorem trimFibre_subset {X Y K : Type*} (T : X → Finset Y)
    (levels : Finset K) (V : K → X → Finset Y) (x : X) :
    trimFibre T levels V x ⊆ T x := by
  classical
  exact Finset.filter_subset _ _

theorem trimFibre_subset_at {X Y K : Type*} (T : X → Finset Y)
    (levels : Finset K) (V : K → X → Finset Y) (x : X) {k : K} (hk : k ∈ levels) :
    trimFibre T levels V x ⊆ V k x := by
  classical
  intro l hl
  exact (Finset.mem_filter.mp hl).2 k hk

/-- The incidence losses of simultaneous restrictions add, with the original rows. -/
theorem trimFibre_loss {X Y K : Type*} [DecidableEq Y]
    (P : Finset X) (T : X → Finset Y) (levels : Finset K) (V : K → X → Finset Y)
    (hV : ∀ k ∈ levels, ∀ x ∈ P, V k x ⊆ T x) :
    (∑ x ∈ P, (((T x).card : ℝ) - (trimFibre T levels V x).card)) ≤
      ∑ k ∈ levels, ∑ x ∈ P, (((T x).card : ℝ) - (V k x).card) := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  have heq : T x \ trimFibre T levels V x = levels.biUnion (fun k => T x \ V k x) := by
    ext l
    simp only [Finset.mem_sdiff, trimFibre, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hl, hn⟩
      have hn' : ¬ ∀ k ∈ levels, l ∈ V k x := fun hh => hn ⟨hl, hh⟩
      push Not at hn'
      obtain ⟨k, hk, hkl⟩ := hn'
      exact ⟨k, hk, hl, hkl⟩
    · rintro ⟨k, hk, hl, hkl⟩
      exact ⟨hl, fun hh => hkl (hh.2 k hk)⟩
  have hcard : (T x).card - (trimFibre T levels V x).card ≤
      ∑ k ∈ levels, ((T x).card - (V k x).card) := by
    rw [← Finset.card_sdiff_of_subset (trimFibre_subset T levels V x), heq]
    exact (Finset.card_biUnion_le).trans_eq (Finset.sum_congr rfl (fun k hk =>
      Finset.card_sdiff_of_subset (hV k hk x hx)))
  have hreal : (((T x).card - (trimFibre T levels V x).card : ℕ) : ℝ) ≤
      ((∑ k ∈ levels, ((T x).card - (V k x).card) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcard
  rw [Nat.cast_sub (Finset.card_le_card (trimFibre_subset T levels V x)),
    Nat.cast_sum] at hreal
  convert hreal using 1
  symm
  exact Finset.sum_congr rfl (fun k hk =>
    Nat.cast_sub (Finset.card_le_card (hV k hk x hx)))

/-- Retained rows of a uniformly sized incidence system have the expected population. -/
theorem rich_retained_rows {X Y : Type*} (P : Finset X) (T V : X → Finset Y)
    {m : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (hm : (0 : ℝ) < m)
    (hcard : ∀ x ∈ P, (T x).card = m) (hV : ∀ x ∈ P, V x ⊆ T x)
    (hmass : 2 * θ * P.card * m ≤ ∑ x ∈ P, ((V x).card : ℝ)) :
    θ * P.card ≤ ((P.filter (fun x => θ * m ≤ ((V x).card : ℝ))).card : ℝ) := by
  classical
  let Q := P.filter (fun x => θ * m ≤ ((V x).card : ℝ))
  have hgood : (∑ x ∈ Q, ((V x).card : ℝ)) ≤ Q.card * m := by
    calc
      _ ≤ ∑ _x ∈ Q, (m : ℝ) := Finset.sum_le_sum (fun x hx => by
        have hh := Finset.card_le_card (hV x (Finset.mem_filter.mp hx).1)
        rw [hcard x (Finset.mem_filter.mp hx).1] at hh
        exact_mod_cast hh)
      _ = _ := by simp
  have hbad : (∑ x ∈ P.filter (fun x => ¬ θ * m ≤ ((V x).card : ℝ)),
      ((V x).card : ℝ)) ≤ P.card * (θ * m) := by
    calc
      _ ≤ ∑ _x ∈ P.filter (fun x => ¬ θ * m ≤ ((V x).card : ℝ)), θ * m :=
        Finset.sum_le_sum (fun x hx => (lt_of_not_ge (Finset.mem_filter.mp hx).2).le)
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (mul_nonneg hθ hm.le)
  have hsplit := Finset.sum_filter_add_sum_filter_not P
    (fun x => θ * m ≤ ((V x).card : ℝ)) (fun x => ((V x).card : ℝ))
  change θ * P.card ≤ (Q.card : ℝ)
  exact (mul_le_mul_iff_left₀ hm).mp (by linarith)

/-- Two-sided repair of a pruned source retains every hereditary constraint.
The union excess and all geometric populations refer to the repaired system. -/
theorem regularize_pruned_source {s d t ε e₀ e η : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2) (hε : 0 < ε)
    (he : e₀ + 2 * ε ≤ e) (hη : 4 * ε ≤ η) :
    ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ ≤ 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T V : Plane → Finset Plane),
      Configuration ρ ε s d P m T → Lower ρ ε d P →
      (∀ x ∈ P, Lower ρ ε s (T x)) →
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e₀)) * m →
      (∀ x ∈ P, V x ⊆ T x) →
      ∀ (H : Finset Plane → (Plane → Finset Plane) → Prop),
      (∀ {P Q : Finset Plane} {T U : Plane → Finset Plane},
        H P T → Q ⊆ P → (∀ x ∈ Q, U x ⊆ T x) → H Q U) → H P V →
      (∑ x ∈ P, (((T x).card : ℝ) - (V x).card)) ≤ P.card * m / 2 →
      ∃ (Q : Finset Plane) (n : ℕ) (U : Plane → Finset Plane),
        Q ⊆ P ∧ (∀ x ∈ Q, U x ⊆ V x) ∧
        Configuration ρ η s d Q n U ∧ Lower ρ η d Q ∧
        (∀ x ∈ Q, Lower ρ η s (U x)) ∧
        ((Q.biUnion U).card : ℝ) < ρ ^ (-(t + e)) * n ∧ H Q U := by
  classical
  obtain ⟨D₀, hD₀, hreg⟩ :=
    Submission.Lib.BR3TwoSided.regularize_retained_system hs hs2 hd hd2 hε
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
      (t := ε) (C := 4) hε (by norm_num)
  refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro ρ hρ hρD hρ1 P m T V hC hLP hLT hbudget hV H hH hPV hloss
  have hp : 0 ≤ ρ ^ ε := (Real.rpow_pos_of_pos hρ ε).le
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr hC.2.2.2.2.1
  have hpow := hsmall ρ hρ (hρD.trans_le (min_le_right D₀ D₁))
  have htotal : ∑ x ∈ P, ((T x).card : ℝ) = P.card * m := by
    simp only [Finset.sum_congr rfl (fun x hx =>
      congrArg (Nat.cast : ℕ → ℝ) (hC.2.2.2.2.2 x hx).1),
      Finset.sum_const, nsmul_eq_mul]
  have hmass : 2 * ρ ^ ε * P.card * m ≤ ∑ x ∈ P, ((V x).card : ℝ) := by
    rw [Finset.sum_sub_distrib, htotal] at hloss
    have hh := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (P.card : ℝ) * m by positivity)
    nlinarith
  let Q := P.filter (fun x => ρ ^ ε * m ≤ ((V x).card : ℝ))
  have hQP : Q ⊆ P := Finset.filter_subset _ _
  have hQpop := rich_retained_rows P T V hp hm
    (fun x hx => (hC.2.2.2.2.2 x hx).1) hV hmass
  obtain ⟨Q', n, U, hQ'Q, hU, hQ'pop, hn, hC', hLP', hLT'⟩ :=
    hreg ρ hρ (hρD.trans_le (min_le_left D₀ D₁)) hρ1 P m T hC hLP hLT Q V hQP
      hQpop (fun x hx => ⟨hV x (hQP hx), (Finset.mem_filter.mp hx).2⟩)
  have hQ'P := hQ'Q.trans hQP
  have hsub : Q'.biUnion U ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQ'P hx, hV x (hQ'P hx) (hU x hx hl)⟩
  refine ⟨Q', n, U, hQ'P, hU, hC'.weaken hρ hρ1 hη,
    hLP'.weaken hρ hρ1 hη, fun x hx => (hLT' x hx).weaken hρ hρ1 hη, ?_,
    hH hPV hQ'P hU⟩
  calc
    ((Q'.biUnion U).card : ℝ) ≤ ((P.biUnion T).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ < ρ ^ (-(t + e₀)) * m := hbudget
    _ = ρ ^ (-(t + (e₀ + 2 * ε))) * (ρ ^ (2 * ε) * m) := by
      rw [← mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring
    _ ≤ ρ ^ (-(t + (e₀ + 2 * ε))) * n :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hρ.le _)
    _ ≤ ρ ^ (-(t + e)) * n := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)) (Nat.cast_nonneg _)

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
