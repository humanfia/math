import Mathlib
import ChallengeDeps
import Submission.Lib.BR3Incidence
import Submission.Obl.br3_ren_wang.CriticalEstimate
import Submission.Obl.br3_rw_classical
import Submission.Obl.br3_rw_regularize

set_option linter.unusedVariables false

namespace Submission.Obl.br3_ren_wang

/-! This reduction adapts x0009's split glue (commit 8485b05). The classical
and regularization inputs are gate-accepted. The sharp middle-range core remains
an explicit hypothesis here. -/

/-- The exact frozen regularization input o011. -/
def RegularizationInput : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∃ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 ∧ ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) ∧ ∀ q : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℤ, (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) → ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ x ∈ P, (T x).Nonempty ∧ (∀ y ∈ P, (T x).card ≤ 2 * (T y).card) ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l')) → ∃ (Q : Finset (EuclideanSpace ℝ (Fin 2))) (U : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))) (m : ℕ), Q ⊆ P ∧ Q.Nonempty ∧ ρ ^ ε * (P.card : ℝ) ≤ Q.card ∧ 0 < m ∧ (∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m ∧ ρ ^ ε * ((T x).card : ℝ) ≤ m) ∧ (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, (Q.filter (fun z => q k z = q k x)).card = (Q.filter (fun z => q k z = q k y)).card) ∧ (∀ k : ℕ, k ≤ n → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ U x, ∀ l' ∈ U y, ((U x).filter (fun z => q k z = q k l)).card = ((U y).filter (fun z => q k z = q k l')).card)

/-- The exact frozen regularly branching middle-range input o012. -/
def RegularMiddleInput : Prop := by
  classical
  exact ∀ s d α : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s → 0 < α → ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ ρ₀ c : ℝ, 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 → ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) → ∀ q : ℕ → EuclideanSpace ℝ (Fin 2) → Fin 2 → ℤ, (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z = q k x)).card = (P.filter (fun z => q k z = q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z = q k l)).card = ((T y).filter (fun z => q k z = q k l')).card) → c * ρ ^ (-((d + s) / 2) + α) * m ≤ ((P.biUnion T).card : ℝ)


private abbrev E := EuclideanSpace ℝ (Fin 2)

private theorem weaken_dimension {ρ a d t : ℝ} {P : Finset E}
    (hρ : 0 < ρ) (htd : t ≤ d)
    (h : ∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ρ ^ (-a) * r ^ d * P.card) :
    ∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ρ ^ (-a) * r ^ t * P.card := by
  intro z r hr hr1
  have hrd : r ^ d ≤ r ^ t :=
    Real.rpow_le_rpow_of_exponent_ge (lt_of_lt_of_le hρ hr) hr1 htd
  exact (h z r hr hr1).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrd (by positivity)) (by positivity))

private theorem subset_counts {ρ a b ε d : ℝ} {P Q : Finset E}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hab : a + ε ≤ b)
    (hsub : Q ⊆ P) (hret : ρ ^ ε * (P.card : ℝ) ≤ Q.card)
    (h : ∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ρ ^ (-a) * r ^ d * P.card) :
    ∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        ρ ^ (-b) * r ^ d * Q.card := by
  intro z r hr hr1
  have hrpos : 0 < r := lt_of_lt_of_le hρ hr
  have hcount : ((Q.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      (P.filter (fun x => dist x z ≤ r)).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hp : ρ ^ (-(a + ε)) * ρ ^ ε = ρ ^ (-a) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hfactor : ρ ^ (-(a + ε)) ≤ ρ ^ (-b) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  calc
    ((Q.filter (fun x => dist x z ≤ r)).card : ℝ)
        ≤ ρ ^ (-a) * r ^ d * P.card := hcount.trans (h z r hr hr1)
    _ = (ρ ^ (-(a + ε)) * r ^ d) * (ρ ^ ε * (P.card : ℝ)) := by
      rw [← hp]
      ring
    _ ≤ (ρ ^ (-(a + ε)) * r ^ d) * (Q.card : ℝ) :=
      mul_le_mul_of_nonneg_left hret (by positivity)
    _ ≤ ρ ^ (-b) * r ^ d * Q.card := by
      gcongr

private theorem middle_range (hreg : RegularizationInput) (hcore : RegularMiddleInput) : ∀ s d α : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-((d + s) / 2) + α) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  intro s d α hs hs1 hsd hd hα
  obtain ⟨η, hη, hcore⟩ := hcore s d (α / 2)
    hs hs1 hsd hd (by positivity)
  let ε := min (η / 4) (α / 4)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεη : ε ≤ η / 4 := min_le_left _ _
  have hεα : ε ≤ α / 4 := min_le_right _ _
  obtain ⟨N, hN, ρe, hρe, hreg⟩ := hreg ε hε
  obtain ⟨ρc, c, hρc, hc, hcoreN⟩ := hcore N hN
  refine ⟨η / 4, min 1 (min ρe ρc), c, by positivity,
    lt_min zero_lt_one (lt_min hρe hρc), hc, ?_⟩
  intro ρ hρ hρ0 P hP hPb hPs hPn M T hT
  have hρ1 : ρ ≤ 1 := (lt_of_lt_of_le hρ0 (min_le_left _ _)).le
  have hρe' : ρ < ρe := lt_of_lt_of_le hρ0
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρc' : ρ < ρc := lt_of_lt_of_le hρ0
    ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hM : M ≤ 0
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hM) (by positivity)
  have hMpos : 0 < M := lt_of_not_ge hM
  obtain ⟨n, hn, hn', hregρ⟩ := hreg ρ hρ hρe'
  let q : ℕ → E → Fin 2 → ℤ := fun k x i => ⌊(2 : ℝ) ^ (N * k) * x i⌋
  have hq : ∀ (k : ℕ) (x : E) (i : Fin 2),
      q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋ := by intros; rfl
  have hTf : ∀ x ∈ P, (T x).Nonempty ∧
      (∀ y ∈ P, (T x).card ≤ 2 * (T y).card) ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') := by
    intro x hx
    have hxT := hT x hx
    refine ⟨Finset.card_pos.mp ?_, ?_, hxT.2.2.1, hxT.2.2.2.1⟩
    · exact_mod_cast lt_of_lt_of_le hMpos hxT.1
    · intro y hy
      have hyT := hT y hy
      exact_mod_cast (show ((T x).card : ℝ) ≤ 2 * (T y).card by linarith [hxT.2.1, hyT.1])
  obtain ⟨Q, U, m, hQP, hQ, hretP, hm, hU, hQreg, hUreg⟩ :=
    hregρ q hq P T hP hPb hPs hTf
  have hηsum : η / 4 + ε ≤ η := by linarith
  have hQn := subset_counts hρ hρ1 hηsum hQP hretP hPn
  have hUn : ∀ x ∈ Q, (U x).card = m ∧
      (∀ l ∈ U x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ U x, ∀ l' ∈ U x, l ≠ l' → ρ ≤ dist l l') ∧
      (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((U x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          ρ ^ (-η) * r ^ s * (U x).card) ∧
      (∀ l ∈ U x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) := by
    intro x hx
    have hxT := hT x (hQP hx)
    have hxU := hU x hx
    refine ⟨hxU.2.1, ?_, ?_, ?_, ?_⟩
    · exact fun l hl => hxT.2.2.1 l (hxU.1 hl)
    · exact fun l hl l' hl' hne => hxT.2.2.2.1 l (hxU.1 hl) l' (hxU.1 hl') hne
    · apply subset_counts hρ hρ1 hηsum hxU.1
      · simpa only [hxU.2.1] using hxU.2.2
      · exact hxT.2.2.2.2.1
    · exact fun l hl => hxT.2.2.2.2.2 l (hxU.1 hl)
  have hbound := hcoreN ρ hρ hρc' n hn hn' q hq Q hQ
    (fun x hx => hPb x (hQP hx))
    (fun x hx y hy hne => hPs x (hQP hx) y (hQP hy) hne)
    hQn m U hm hUn hQreg hUreg
  have hretM : ρ ^ ε * M ≤ (m : ℝ) := by
    obtain ⟨x, hx⟩ := hQ
    exact (mul_le_mul_of_nonneg_left (hT x (hQP hx)).1 (by positivity)).trans
      (hU x hx).2.2
  have hpow : ρ ^ (-((d + s) / 2) + α) ≤
      ρ ^ (-((d + s) / 2) + α / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have hUnion : Q.biUnion U ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, (hU x hx).1 hl⟩
  calc
    c * ρ ^ (-((d + s) / 2) + α) * M
        ≤ c * ρ ^ (-((d + s) / 2) + α / 2 + ε) * M := by
          gcongr
    _ = (c * ρ ^ (-((d + s) / 2) + α / 2)) * (ρ ^ ε * M) := by
      rw [Real.rpow_add hρ]
      ring
    _ ≤ (c * ρ ^ (-((d + s) / 2) + α / 2)) * m :=
      mul_le_mul_of_nonneg_left hretM (by positivity)
    _ ≤ ((Q.biUnion U).card : ℝ) := hbound
    _ ≤ ((P.biUnion T).card : ℝ) := by exact_mod_cast Finset.card_le_card hUnion

end Submission.Obl.br3_ren_wang

theorem Submission.Obl.br3_ren_wang.of_regular_inputs
    (hreg : Submission.Obl.br3_ren_wang.RegularizationInput)
    (hcore : Submission.Obl.br3_ren_wang.RegularMiddleInput) : ∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  intro s d α hs hs1 hd hd2 hα
  by_cases hds : d ≤ s
  · have hχ : min 1 (min d ((d + s) / 2)) = d := by
      rw [min_eq_left (by linarith : d ≤ (d + s) / 2), min_eq_right (hds.trans hs1)]
    simpa only [hχ] using Submission.br3_rw_classical s d α hs hs1 hd hds hα
  by_cases hs_eq : s = 1
  · subst s
    obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ :=
      Submission.br3_rw_classical 1 1 α zero_lt_one le_rfl zero_lt_one le_rfl hα
    refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
    intro ρ hρ hρ₀' P hP hPb hPs hPn M T hT
    have hd1 : 1 ≤ d := le_of_lt (lt_of_not_ge hds)
    have hχ : min 1 (min d ((d + 1) / 2)) = 1 :=
      min_eq_left (le_min hd1 (by linarith))
    have hPn' := Submission.Obl.br3_ren_wang.weaken_dimension hρ hd1 hPn
    simpa only [hχ] using h ρ hρ hρ₀' P hP hPb hPs hPn' M T hT
  · have hslt : s < 1 := lt_of_le_of_ne hs1 hs_eq
    by_cases hdcrit : 2 - s ≤ d
    · obtain ⟨η, D, c, hη, hD, hc, hest⟩ :=
        Submission.Obl.br3_ren_wang.estimate_above_critical hs hslt hdcrit hα
      refine ⟨η, D, c, hη, hD, hc, ?_⟩
      intro ρ hρ hρD P hP hPb hPs hPn M T hT
      exact hest ρ hρ hρD P M T {
        nonempty := hP
        point_bound := hPb
        point_sep := hPs
        point_nc := hPn
        card_lower := fun x hx => (hT x hx).1
        card_upper := fun x hx => (hT x hx).2.1
        line_bound := fun x hx => (hT x hx).2.2.1
        line_sep := fun x hx => (hT x hx).2.2.2.1
        line_nc := fun x hx => (hT x hx).2.2.2.2.1
        incident := fun x hx => (hT x hx).2.2.2.2.2 }
    let t := min d (2 - s)
    have hst : s < t := lt_min (lt_of_not_ge hds) (by linarith)
    have ht : t ≤ 2 - s := min_le_right _ _
    have htd : t ≤ d := min_le_left _ _
    have hχ : min 1 (min d ((d + s) / 2)) = (t + s) / 2 := by
      dsimp [t]
      by_cases h : d ≤ 2 - s
      · rw [min_eq_left h, min_eq_right (by linarith : (d + s) / 2 ≤ d),
          min_eq_right (by linarith : (d + s) / 2 ≤ 1)]
      · rw [min_eq_right (le_of_not_ge h), min_eq_left (le_min (by linarith) (by linarith))]
        ring
    obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ :=
      Submission.Obl.br3_ren_wang.middle_range hreg hcore s t α hs hslt hst ht hα
    refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
    intro ρ hρ hρ₀' P hP hPb hPs hPn M T hT
    have hPn' := Submission.Obl.br3_ren_wang.weaken_dimension hρ htd hPn
    simpa only [hχ] using h ρ hρ hρ₀' P hP hPb hPs hPn' M T hT

/-- Only the sharp regular middle estimate remains once the accepted
regularization and classical incidence theorems are imported. -/
theorem Submission.Obl.br3_ren_wang.of_regular_middle
    (hcore : Submission.Obl.br3_ren_wang.RegularMiddleInput) : ∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) * M ≤ ((P.biUnion T).card : ℝ) := by
  exact Submission.Obl.br3_ren_wang.of_regular_inputs Submission.br3_rw_regularize hcore
