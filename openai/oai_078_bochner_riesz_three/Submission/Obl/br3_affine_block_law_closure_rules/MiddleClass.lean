import Submission.Obl.br3_affine_block_law_closure_rules.MiddleLaw

/-!
# A homogeneous class of incidences for the time profile

Written by session x0840 for o211 (Mathlib and this tree's own code only), for
the scalar `Y` profile test of the supplied paper (Section 7, tied clocks). The
paper homogenizes the conditional `Y`-prefix probabilities on a subpower part of
the one-label law. Here every incidence `(a,k)` is classified by the levels of
the label-`k` masses of its coarse time bins at the depths `j/J`, `1 ≤ j ≤ J`;
one class carries a share `1/(K+1)^J` of the mass, and on it every coarse bin
mass is `ρ^(G j)` up to the factor `ρ^ε₁`.

* `exists_class`: the homogeneous class.
* `exists_pin`: a pinned label `k₀` and a set of points incident to it inside
  the class, carrying a fixed share of the column, each of whose incidences lie
  in the class with a fixed share.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

/-- The coarse scale at depth `j/J`. -/
noncomputable def dscale (ρ : ℝ) (J j : ℕ) : ℝ := ρ ^ ((j : ℝ) / J)

theorem dscale_pos {ρ : ℝ} (hρ : 0 < ρ) (J j : ℕ) : 0 < dscale ρ J j :=
  Real.rpow_pos_of_pos hρ _

theorem le_dscale {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {J j : ℕ} (hJ : 0 < J) (hj : j ≤ J) :
    ρ ≤ dscale ρ J j := by
  unfold dscale
  have h : ((j : ℝ) / J) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hJ)]; exact_mod_cast hj
  calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
    _ ≤ ρ ^ ((j : ℝ) / J) := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le h

theorem dscale_le_one {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (J j : ℕ) : dscale ρ J j ≤ 1 :=
  Real.rpow_le_one hρ.le hρ1.le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem dscale_self {ρ : ℝ} {J : ℕ} (hJ : 0 < J) : dscale ρ J J = ρ := by
  unfold dscale
  rw [div_self (by exact_mod_cast hJ.ne'), Real.rpow_one]

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The mass of an incidence. -/
def pm (p : Fin D.N × Fin D.M) : ℝ := D.π p.1 p.2

theorem pm_nonneg (p : Fin D.N × Fin D.M) : 0 ≤ D.pm p := D.nonneg p.1 p.2

theorem sum_pm : ∑ p, D.pm p = 1 := by
  rw [← D.total, Fintype.sum_prod_type]; rfl

/-- The level classification of an incidence. -/
noncomputable def typ (J K : ℕ) (ε₁ : ℝ) (p : Fin D.N × Fin D.M) : Fin J → Fin (K + 1) :=
  fun i => ⟨min (level ρ ε₁ (D.cmass (dscale ρ J (i + 1)) p.2 p.1 / D.ν p.2)) K,
    Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem typ_spec (hρ : 0 < ρ) (hρ1 : ρ < 1) {J K : ℕ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (p : Fin D.N × Fin D.M) (hp : 0 < D.pm p) (i : Fin J) :
    D.cmass (dscale ρ J (i + 1)) p.2 p.1 ≤
        ρ ^ (((D.typ J K ε₁ p i : ℕ) : ℝ) * ε₁) * D.ν p.2 ∧
      ((D.typ J K ε₁ p i : ℕ) < K →
        ρ ^ (((D.typ J K ε₁ p i : ℕ) : ℝ) * ε₁ + ε₁) * D.ν p.2 <
          D.cmass (dscale ρ J (i + 1)) p.2 p.1) := by
  have hν : 0 < D.ν p.2 := D.label_pos hp
  set c := D.cmass (dscale ρ J (i + 1)) p.2 p.1 with hc
  have hc0 : 0 < c := hp.trans_le (D.le_cmass _ _ _)
  have hc1 : c ≤ D.ν p.2 := D.cmass_le _ _ _
  have hm0 : 0 < c / D.ν p.2 := div_pos hc0 hν
  have hm1 : c / D.ν p.2 ≤ 1 := (div_le_one hν).mpr hc1
  obtain ⟨hup, hlow⟩ := level_spec hρ hρ1 hε₁ hm0 hm1
  set L := level ρ ε₁ (c / D.ν p.2) with hL
  have htyp : ((D.typ J K ε₁ p i : ℕ)) = min L K := rfl
  constructor
  · have hmin : ((min L K : ℕ) : ℝ) * ε₁ ≤ (L : ℝ) * ε₁ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left L K) hε₁.le
    have hmono : ρ ^ ((L : ℝ) * ε₁) ≤ ρ ^ (((min L K : ℕ) : ℝ) * ε₁) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hmin
    rw [htyp]
    have := (div_le_iff₀ hν).mp (hup.trans hmono)
    linarith
  · intro hlt
    rw [htyp] at hlt ⊢
    have hmin : min L K = L := by
      rcases le_total L K with h | h
      · exact min_eq_left h
      · rw [min_eq_right h] at hlt; exact absurd hlt (lt_irrefl _)
    rw [hmin]
    have : ρ ^ ((L : ℝ) * ε₁ + ε₁) < c / D.ν p.2 := by
      have e : (L : ℝ) * ε₁ + ε₁ = ((L : ℝ) + 1) * ε₁ := by ring
      rw [e]; exact hlow
    exact (lt_div_iff₀ hν).mp this

/-- Incidences of capped level at one depth carry little mass. -/
theorem capped_mass_le (hρ : 0 < ρ) (hρ1 : ρ < 1) {J K : ℕ} {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (i : Fin J) :
    ∑ p ∈ univ.filter (fun p => 0 < D.pm p ∧ (D.typ J K ε₁ p i : ℕ) = K), D.pm p ≤
      ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) := by
  classical
  set θ := ρ ^ ((K : ℝ) * ε₁) with hθ
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg hρ.le _
  have hcol : ∀ k : Fin D.M,
      ∑ a ∈ univ.filter (fun a => 0 < D.pm (a, k) ∧ (D.typ J K ε₁ (a, k) i : ℕ) = K),
        D.π a k ≤ ρ ^ (-κ) * ρ ^ (-q) * θ * D.ν k := by
    intro k
    by_cases hk : 0 < D.ν k
    · calc ∑ a ∈ univ.filter (fun a => 0 < D.pm (a, k) ∧ (D.typ J K ε₁ (a, k) i : ℕ) = K),
            D.π a k
          ≤ ∑ a ∈ univ.filter (fun a => 0 < D.π a k ∧
              D.cmass (dscale ρ J (i + 1)) k a ≤ θ * D.ν k), D.π a k := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => D.nonneg a k)
            intro a ha
            obtain ⟨hpos, heq⟩ := (mem_filter.mp ha).2
            refine mem_filter.mpr ⟨mem_univ a, hpos, ?_⟩
            have h := (D.typ_spec hρ hρ1 hε₁ (K := K) (a, k) hpos i).1
            rw [heq] at h
            exact h
        _ ≤ ρ ^ (-κ) * ρ ^ (-q) * (θ * D.ν k) :=
            D.light_mass_le hρ hρ1.le k hk _ _ (mul_nonneg hθ0 hk.le)
        _ = ρ ^ (-κ) * ρ ^ (-q) * θ * D.ν k := by ring
    · have h0 : D.ν k = 0 := le_antisymm (not_lt.mp hk) (D.label_nonneg k)
      have hz : ∀ a, D.π a k = 0 := by
        intro a
        have := D.marginal k
        rw [h0] at this
        exact (sum_eq_zero_iff_of_nonneg (fun a _ => D.nonneg a k)).mp this.symm a (mem_univ a)
      simp [hz, h0]
  calc ∑ p ∈ univ.filter (fun p => 0 < D.pm p ∧ (D.typ J K ε₁ p i : ℕ) = K), D.pm p
      = ∑ k, ∑ a ∈ univ.filter (fun a => 0 < D.pm (a, k) ∧
          (D.typ J K ε₁ (a, k) i : ℕ) = K), D.π a k := by
        rw [sum_filter, Fintype.sum_prod_type_right]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_filter]; rfl
    _ ≤ ∑ k, ρ ^ (-κ) * ρ ^ (-q) * θ * D.ν k := sum_le_sum fun k _ => hcol k
    _ = ρ ^ (-κ) * ρ ^ (-q) * θ := by rw [← mul_sum, D.label_total, mul_one]

/-- A homogeneous class: all its incidences have coarse time-bin masses
`ρ^(G j)` up to the factor `ρ^ε₁` at every depth `j/J`, `1 ≤ j ≤ J`. -/
theorem exists_class (hρ : 0 < ρ) (hρ1 : ρ < 1) {J K : ℕ} (hJ : 0 < J) {ε₁ : ℝ}
    (hε₁ : 0 < ε₁) (hcap : ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) * J <
      1 / ((K : ℝ) + 1) ^ J) :
    ∃ (Ω : Finset (Fin D.N × Fin D.M)) (G : ℕ → ℝ),
      (∀ p ∈ Ω, 0 < D.pm p) ∧
      1 / ((K : ℝ) + 1) ^ J ≤ ∑ p ∈ Ω, D.pm p ∧
      (∀ j, 0 ≤ G j) ∧
      (∀ p ∈ Ω, ∀ j, 1 ≤ j → j ≤ J →
        ρ ^ (G j + ε₁) * D.ν p.2 < D.cmass (dscale ρ J j) p.2 p.1 ∧
          D.cmass (dscale ρ J j) p.2 p.1 ≤ ρ ^ (G j) * D.ν p.2) := by
  classical
  haveI : Nonempty (Fin (K + 1)) := ⟨0⟩
  obtain ⟨t, ht⟩ := exists_heavy_class D.pm (D.typ J K ε₁)
  rw [D.sum_pm, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at ht
  push_cast at ht
  -- the class with positive incidences
  set Ω := univ.filter (fun p => 0 < D.pm p ∧ D.typ J K ε₁ p = t) with hΩ
  have hΩmass : ∑ p ∈ univ.filter (fun p => D.typ J K ε₁ p = t), D.pm p = ∑ p ∈ Ω, D.pm p := by
    rw [hΩ, sum_filter, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : D.typ J K ε₁ p = t
    · by_cases h2 : 0 < D.pm p
      · simp [h1, h2]
      · have : D.pm p = 0 := le_antisymm (not_lt.mp h2) (D.pm_nonneg p)
        simp [h1, h2, this]
    · simp [h1]
  rw [hΩmass] at ht
  -- no level is capped
  have hnocap : ∀ i : Fin J, (t i : ℕ) < K := by
    intro i
    by_contra hcon
    have hK : (t i : ℕ) = K := le_antisymm (Nat.lt_succ_iff.mp (t i).isLt) (not_lt.mp hcon)
    have hsub : ∑ p ∈ Ω, D.pm p ≤
        ∑ p ∈ univ.filter (fun p => 0 < D.pm p ∧ (D.typ J K ε₁ p i : ℕ) = K), D.pm p := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => D.pm_nonneg p)
      intro p hp
      obtain ⟨hpos, hpt⟩ := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ p, hpos, by rw [hpt]; exact hK⟩
    have hcm := D.capped_mass_le hρ hρ1 hε₁ (J := J) (K := K) i
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hnn : 0 ≤ ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _))
        (Real.rpow_nonneg hρ.le _)
    have : ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) ≤
        ρ ^ (-κ) * ρ ^ (-q) * ρ ^ ((K : ℝ) * ε₁) * J := by nlinarith
    linarith
  -- the profile
  let G : ℕ → ℝ := fun j => if h : 1 ≤ j ∧ j ≤ J then
    (((t ⟨j - 1, by omega⟩ : Fin (K + 1)) : ℕ) : ℝ) * ε₁ else 0
  refine ⟨Ω, G, fun p hp => (mem_filter.mp hp).2.1, ht, ?_, ?_⟩
  · intro j
    simp only [G]
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) hε₁.le
    · exact le_rfl
  · intro p hp j hj1 hjJ
    obtain ⟨hpos, hpt⟩ := (mem_filter.mp hp).2
    have hjlt : j - 1 < J := by omega
    set i : Fin J := ⟨j - 1, hjlt⟩ with hi
    have hGj : G j = (((t i : Fin (K + 1)) : ℕ) : ℝ) * ε₁ := by
      simp only [G, hi]
      rw [dif_pos (show 1 ≤ j ∧ j ≤ J from ⟨hj1, hjJ⟩)]
    have hidx : (i : ℕ) + 1 = j := by simp [hi]; omega
    obtain ⟨hup, hlow⟩ := D.typ_spec hρ hρ1 hε₁ p hpos i
    rw [hpt] at hup hlow
    have hsc : dscale ρ J ((i : ℕ) + 1) = dscale ρ J j := by rw [hidx]
    rw [hGj, ← hsc]
    exact ⟨hlow (hnocap i), hup⟩

/-- A pinned label and points incident to it, inside a class of mass at least `m`. -/
theorem exists_pin (Ω : Finset (Fin D.N × Fin D.M)) (hΩ : ∀ p ∈ Ω, 0 < D.pm p) {m : ℝ}
    (hm : 0 < m) (hmass : m ≤ ∑ p ∈ Ω, D.pm p) :
    ∃ (k₀ : Fin D.M) (pts : Finset (Fin D.N)),
      (∀ a ∈ pts, (a, k₀) ∈ Ω) ∧
      0 < ∑ a ∈ pts, D.π a k₀ ∧
      m / 2 * D.ν k₀ ≤ ∑ a ∈ pts, D.π a k₀ ∧
      (∀ a ∈ pts, m / 2 * ∑ k, D.π a k ≤
        ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k) := by
  classical
  -- the class mass of a point
  let w : Fin D.N → ℝ := fun a => ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k
  let P : Fin D.N → ℝ := fun a => ∑ k, D.π a k
  have hw0 : ∀ a, 0 ≤ w a := fun a => sum_nonneg fun k _ => D.nonneg a k
  have hsumw : ∑ a, w a = ∑ p ∈ Ω, D.pm p := by
    have e : ∑ p ∈ Ω, D.pm p = ∑ p, if p ∈ Ω then D.pm p else 0 := by
      rw [← sum_filter]; congr 1; ext p; simp
    rw [e, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [w]
    rw [sum_filter]; rfl
  have hsumP : ∑ a, P a = 1 := D.total
  -- points with a large class share
  let Pstar := univ.filter (fun a => m / 2 * P a ≤ w a)
  have hPstar : m / 2 ≤ ∑ a ∈ Pstar, w a := by
    have hsplit := sum_filter_add_sum_filter_not univ (fun a => m / 2 * P a ≤ w a) w
    have hlow : ∑ a ∈ univ.filter (fun a => ¬ m / 2 * P a ≤ w a), w a ≤ m / 2 := by
      calc ∑ a ∈ univ.filter (fun a => ¬ m / 2 * P a ≤ w a), w a
          ≤ ∑ a ∈ univ.filter (fun a => ¬ m / 2 * P a ≤ w a), m / 2 * P a :=
            sum_le_sum fun a ha => le_of_lt (not_le.mp (mem_filter.mp ha).2)
        _ ≤ ∑ a, m / 2 * P a :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun a _ _ => mul_nonneg (by linarith) (sum_nonneg fun k _ => D.nonneg a k))
        _ = m / 2 := by rw [← mul_sum, hsumP, mul_one]
    rw [hsumw] at hsplit
    linarith
  -- the column masses of these points in the class
  let L : Fin D.M → ℝ := fun k => ∑ a ∈ Pstar.filter (fun a => (a, k) ∈ Ω), D.π a k
  have hL0 : ∀ k, 0 ≤ L k := fun k => sum_nonneg fun a _ => D.nonneg a k
  have hsumL : ∑ k, L k = ∑ a ∈ Pstar, w a := by
    have e1 : ∀ k, L k = ∑ a, if a ∈ Pstar then (if (a, k) ∈ Ω then D.π a k else 0) else 0 := by
      intro k
      simp only [L]
      rw [sum_filter, ← sum_filter (fun a => a ∈ Pstar)]
      congr 1; ext a; simp
    have e2 : ∑ a ∈ Pstar, w a = ∑ a, if a ∈ Pstar then w a else 0 := by
      rw [← sum_filter]; congr 1; ext a; simp
    rw [e2]
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · simp only [w]; rw [sum_filter]
    · simp
  set S := univ.filter (fun k => 0 < L k) with hS
  have hSsum : ∑ k ∈ S, L k = ∑ k, L k := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hL0 k)).symm
  have hSne : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty] at hSsum
    linarith
  have hle : ∑ k ∈ S, m / 2 * D.ν k ≤ ∑ k ∈ S, L k := by
    calc ∑ k ∈ S, m / 2 * D.ν k ≤ ∑ k, m / 2 * D.ν k :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun k _ _ => mul_nonneg (by linarith) (D.label_nonneg k))
      _ = m / 2 := by rw [← mul_sum, D.label_total, mul_one]
      _ ≤ ∑ k ∈ S, L k := by rw [hSsum, hsumL]; exact hPstar
  obtain ⟨k₀, hk₀S, hk₀⟩ := exists_le_of_sum_le hSne hle
  refine ⟨k₀, Pstar.filter (fun a => (a, k₀) ∈ Ω), fun a ha => (mem_filter.mp ha).2,
    (mem_filter.mp hk₀S).2, hk₀, fun a ha => ?_⟩
  exact (mem_filter.mp (mem_filter.mp ha).1).2

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
