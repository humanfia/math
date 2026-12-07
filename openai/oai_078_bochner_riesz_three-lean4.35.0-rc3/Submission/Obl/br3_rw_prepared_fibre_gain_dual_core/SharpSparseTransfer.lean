/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SharpSparseTransfer.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Adapted from this tree, o005, branch x0093, commit6043ef3, Submission/Obl/br3_ren_wang/SharpSparseTransfer.lean.
-- Original source attributions are retained below.
-- Adapted from this LOT tree, o125, x0479 split/s057 commit b7fc66c80d6c2a155023666a3599ca281e2b5f87.
-- Source: Submission/Obl/br3_rw_incidence_of_two_scale_exclusion/SparseRegular.lean
-- and Transfer.lean. The subset loss uses the accepted o021 API.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.BaseRates
import Submission.Obl.br3_eps_global_normalization
import Submission.Obl.br3_rw_regularize
import Submission.Obl.br3_rw_multiscale_of_expansion.Robustness

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoft

open Submission.Lib.BR3Incidence
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
  (RawIncidenceBound)

abbrev Gain := RawIncidenceBound

/-- A fixed power estimate for sparse systems whose point and fiber branching
populations are exactly regular on the chosen canonical block grid. -/
def SparseRegularPower (s d b η : ℝ) (N : ℕ) : Prop :=
  ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 → ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) → ∀ q : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℤ, (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) → (P.card : ℝ) ≤ ρ ^ (-d-η) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → (m : ℝ) ≤ ρ ^ (-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z = q k x)).card = (P.filter (fun z => q k z = q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z = q k l)).card = ((T y).filter (fun z => q k z = q k l')).card) → c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)


/-- Pruning a small power fraction only adds that power to the normalized
Frostman loss. This is used for both the point set and each attached fiber. -/
theorem nonconcentrated_subset_of_power_mass
    {E : Type*} [PseudoMetricSpace E] {ρ d κ ε η : ℝ} {P Q : Finset E}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hP : Nonconcentrated ρ d (ρ ^ (-κ)) P) (hQP : Q ⊆ P)
    (hmass : ρ ^ ε * (P.card : ℝ) ≤ Q.card) (hloss : κ + ε ≤ η) :
    Nonconcentrated ρ d (ρ ^ (-η)) Q := by
  exact (Submission.Obl.br3_rw_multiscale_of_expansion.nonconcentrated_subset_rpow
    hP hρ hQP hmass).mono_constant hρ
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))

/-- The sparse exact-regular power estimate implies a gain for arbitrary
configurations. The input loss of the regular estimate precedes `N`, allowing
the regularizer to choose `N` after all power-loss budgets have been fixed. -/
theorem gain_of_sparse_regular_power {s d t : ℝ}
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    (h : ∃ e η : ℝ, 0 < e ∧ 0 < η ∧
      ∀ N : ℕ, 0 < N → SparseRegularPower s d (t + e) η N) :
    ∃ e : ℝ, 0 < e ∧ Gain s d (t + e) := by
  classical
  obtain ⟨e, ηreg, he, hηreg, hregular⟩ := h
  let κ := ηreg / 4
  let ε := min κ (e / 8)
  let β := e / 8
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hε : 0 < ε := lt_min hκ (by positivity)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hεκ : ε ≤ κ := min_le_left _ _
  have hεe : ε ≤ e / 8 := min_le_right _ _
  have hκreg : κ ≤ ηreg := by dsimp [κ]; linarith
  have hloss : κ + ε ≤ ηreg := by dsimp [κ] at hεκ ⊢; linarith
  obtain ⟨N, hN, Dreg, hDreg, hprune⟩ :=
    Submission.br3_rw_regularize ε hε
  obtain ⟨Dcore, c, hDcore, hc, hcore⟩ := hregular N hN
  obtain ⟨ηin, Dnorm, hηin, hDnorm, hnormalize⟩ :=
    Submission.br3_eps_global_normalization s d κ β hs hs2 hd hd2 hκ hβ
  refine ⟨e / 2, by positivity, ?_⟩
  intro α hα
  refine ⟨ηin, min Dnorm (min Dreg (min Dcore 1)), c, hηin,
    lt_min hDnorm (lt_min hDreg (lt_min hDcore zero_lt_one)), hc, ?_⟩
  intro ρ hρ hρD P hP hbox hsep hnc m T hm hT
  obtain ⟨hρnorm, hρreg, hρcore, hρ1⟩ :
      ρ < Dnorm ∧ ρ < Dreg ∧ ρ < Dcore ∧ ρ < 1 := by
    simpa only [lt_min_iff] using hρD
  obtain ⟨Q, n, V, hQ, hQP, hn, hQcap, hncap, hQnc, hV, hratio⟩ :=
    hnormalize ρ hρ hρnorm P hP hbox hsep hnc m T hm (by
      intro x hx
      exact ⟨(hT x hx).1, (hT x hx).2.1,
        (hT x hx).2.2.1, (hT x hx).2.2.2.1⟩)
  obtain ⟨j, hlo, hhi, hpruneρ⟩ := hprune ρ hρ hρreg
  let q : ℕ → Plane → Fin 2 → ℤ :=
    fun k x i => ⌊(2 : ℝ) ^ (N * k) * x i⌋
  have hq : ∀ (k : ℕ) (x : Plane) (i : Fin 2),
      q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋ := fun _ _ _ => rfl
  have hQbox : ∀ x ∈ Q, |x 0| ≤ 1 ∧ |x 1| ≤ 1 :=
    fun x hx => hbox x (hQP hx)
  have hQsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y :=
    fun x hx y hy hxy => hsep x (hQP hx) y (hQP hy) hxy
  obtain ⟨Q₀, U, m₀, hQ₀Q, hQ₀, hmassQ, hm₀, hU, hregQ, hregU⟩ :=
    hpruneρ q hq Q V hQ hQbox hQsep (by
      intro x hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.card_pos.mp (by simpa only [(hV x hx).2.1] using hn)
      · intro y hy
        rw [(hV x hx).2.1, (hV y hy).2.1]
        omega
      · intro l hl
        exact (hT x (hQP hx)).2.1 l ((hV x hx).1 hl)
      · intro l hl l' hl' hne
        exact (hT x (hQP hx)).2.2.1 l ((hV x hx).1 hl)
          l' ((hV x hx).1 hl') hne)
  have hQ₀nc : Nonconcentrated ρ d (ρ ^ (-ηreg)) Q₀ :=
    nonconcentrated_subset_of_power_mass hρ hρ1.le hQnc hQ₀Q hmassQ hloss
  have hQ₀cap : (Q₀.card : ℝ) ≤ ρ ^ (-d - ηreg) := by
    calc
      _ ≤ (Q.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hQ₀Q)
      _ ≤ ρ ^ (-d - κ) := hQcap
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  have hUfiber : ∀ x ∈ Q₀, (U x).card = m₀ ∧
      (∀ l ∈ U x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ U x, ∀ l' ∈ U x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-ηreg)) (U x) ∧
      (∀ l ∈ U x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) := by
    intro x hx
    have hxQ := hQ₀Q hx
    have hxP := hQP hxQ
    have hUV := (hU x hx).1
    have hUT := hUV.trans (hV x hxQ).1
    refine ⟨(hU x hx).2.1, ?_, ?_, ?_, ?_⟩
    · exact fun l hl => (hT x hxP).2.1 l (hUT hl)
    · exact fun l hl l' hl' hne => (hT x hxP).2.2.1 l (hUT hl) l' (hUT hl') hne
    · apply nonconcentrated_subset_of_power_mass hρ hρ1.le (hV x hxQ).2.2 hUV
        _ hloss
      simpa only [(hU x hx).2.1] using (hU x hx).2.2
    · exact fun l hl => (hT x hxP).2.2.2.2 l (hUT hl)
  obtain ⟨x₀, hx₀⟩ := hQ₀
  have hQ₀ : Q₀.Nonempty := ⟨x₀, hx₀⟩
  have hmassU : ρ ^ ε * (n : ℝ) ≤ m₀ := by
    simpa only [(hV x₀ (hQ₀Q hx₀)).2.1] using (hU x₀ hx₀).2.2
  have hm₀n : m₀ ≤ n := by
    have hcard := Finset.card_le_card (hU x₀ hx₀).1
    simpa only [(hU x₀ hx₀).2.1, (hV x₀ (hQ₀Q hx₀)).2.1] using hcard
  have hm₀cap : (m₀ : ℝ) ≤ ρ ^ (-s - ηreg) :=
    (Nat.cast_le.mpr hm₀n).trans (hncap.trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)))
  have hbound : c * ρ ^ (-(t + e)) * (m₀ : ℝ) ≤ ((Q₀.biUnion U).card : ℝ) :=
    hcore ρ hρ hρcore hρ1 j hlo hhi q hq Q₀ hQ₀
      (fun x hx => hQbox x (hQ₀Q hx))
      (fun x hx y hy hxy => hQsep x (hQ₀Q hx) y (hQ₀Q hy) hxy)
      hQ₀nc hQ₀cap m₀ U hm₀ hUfiber hm₀cap hregQ hregU
  have hunion : Q₀.biUnion U ⊆ Q.biUnion V := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQ₀Q hx, (hU x hx).1 hl⟩
  have hnormbound : (c * ρ ^ (-(t + e)) * ρ ^ ε) * (n : ℝ)
      ≤ ((Q.biUnion V).card : ℝ) := by
    calc
      _ = (c * ρ ^ (-(t + e))) * (ρ ^ ε * (n : ℝ)) := by ring
      _ ≤ c * ρ ^ (-(t + e)) * m₀ :=
        mul_le_mul_of_nonneg_left hmassU
          (mul_nonneg hc.le (Real.rpow_nonneg hρ.le _))
      _ ≤ ((Q₀.biUnion U).card : ℝ) := hbound
      _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card hunion)
  have hpow : ρ ^ β * (ρ ^ (-(t + e)) * ρ ^ ε) =
      ρ ^ (-(t + e) + ε + β) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have hchain : (c * ρ ^ (-(t + e) + ε + β) * (m : ℝ)) * (n : ℝ)
      ≤ ((P.biUnion T).card : ℝ) * (n : ℝ) := by
    calc
      _ = ρ ^ β * ((c * ρ ^ (-(t + e)) * ρ ^ ε) * (n : ℝ)) * (m : ℝ) := by
        rw [← hpow]
        ring
      _ ≤ ρ ^ β * ((Q.biUnion V).card : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnormbound (Real.rpow_nonneg hρ.le _))
          (Nat.cast_nonneg m)
      _ ≤ _ := hratio
  have hfinal : c * ρ ^ (-(t + e) + ε + β) * (m : ℝ)
      ≤ ((P.biUnion T).card : ℝ) :=
    le_of_mul_le_mul_right hchain (Nat.cast_pos.mpr hn)
  apply le_trans _ hfinal
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg m)
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
  dsimp only [β]
  linarith


end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoft
