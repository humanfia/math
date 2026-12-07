import Submission.Obl.k4_coarsened_outer_horizon_composition.Pruning
import Submission.Obl.k4_coarsened_outer_horizon_composition.Crossings
import Submission.Obl.k4_coarsened_outer_horizon_composition.CrossingsFormat
import Submission.Obl.k4_coarsened_outer_horizon_composition.FormatRule
import Submission.Obl.k4_tempered_grid_selection.Format

/-!
# Terminal systems at depth `r` become atlases known at the terminal observation

The list part of "Saturation and label knowledge" (Section 2 of the paper): restrict every
chart of a true terminal system at depth `r` to the incidences whose depth-`r` observation is
crossed by at most `θ` charts of the same world.  The pure density cap at depth `r`, the true
floor and the crossing volumes bound the removed mass; the lists of the coarse observation are
lists of the terminal observation as well.
-/

namespace Submission.Obl.k4_coarsened_outer_horizon_composition

open MeasureTheory Set
open scoped ENNReal

set_option linter.unusedVariables false

theorem fmt_mono {n : ℕ} {H H' : ℝ} {D D' : ℕ} {A : Set (Fin n → ℝ)} (h : fmt n H D A)
    (hH : H ≤ H') (hD : D ≤ D') : fmt n H' D' A := by
  obtain ⟨m, hm, p, hp, b, hb⟩ := h
  exact ⟨m, hm.trans hH, p, fun i => (hp i).trans hD, b, hb⟩

theorem pow_le_pow_of_one_le {Nk : ℝ} (hNk : 1 ≤ Nk) {M M' : ℕ} (hM : M ≤ M') :
    Nk ^ M ≤ Nk ^ M' := pow_le_pow_right₀ hNk hM

/-- Charts are monotone in the format exponents and the slack, and may be restricted to a
smaller measurable selection with its own format and extra condition. -/
theorem chart_mono {Nk : ℝ} (hNk : 1 ≤ Nk) {M M' D D' : ℕ} {κ κ' : ℝ} {T : ℕ} {jr r Bv : ℝ}
    {Ev : Set Inc} {c u : E2} {Q : Matrix (Fin 2) (Fin 2) ℝ} {R : MvPolynomial (Fin 4) ℝ}
    {A : Set Line} {F F' : Set Inc} {ex ex' : Prop}
    (h : chart Nk M D κ T jr r Bv Ev c u Q R A F ex) (hM : M ≤ M') (hD : D ≤ D')
    (hκ : κ ≤ κ') (hκ0 : 0 < κ) (hB : 0 ≤ Bv) (hδ : 0 < δ Nk r)
    (hF : F' ⊆ F) (hFm : MeasurableSet F')
    (hFf : ∀ i : ℕ, fmt 7 (Nk ^ M') D'
      {x₁ : Fin 7 → ℝ | ((i, fun j₁ : Fin 6 => x₁ j₁.castSucc), x₁ 6) ∈ F'})
    (hex : ex') : chart Nk M' D' κ' T jr r Bv Ev c u Q R A F' ex' := by
  have hMM := pow_le_pow_of_one_le hNk hM
  obtain ⟨hdet, hcu, hQQ, hQκ, hRdeg, hRco, hAm, hFm0, hfmt, hA, hFsel, hex0⟩ := h
  have h2T : (0 : ℝ) < 2 ^ T := by positivity
  refine ⟨hdet, hcu.trans hMM, hQQ.trans hMM, hQκ.trans (div_le_div_of_nonneg_right hκ h2T.le),
    hRdeg, fun e => (hRco e).trans hMM, hAm, hFm, fun i => ⟨fmt_mono (hfmt i).1 hMM hD, hFf i⟩,
    ?_, ?_, hex⟩
  · intro l hl
    obtain ⟨h1, h2, h3⟩ := hA l hl
    refine ⟨h1.trans hMM, fun e => (h2 e).trans hMM, fun t ht => ?_⟩
    obtain ⟨t1, t2, t3, t4⟩ := h3 t ht
    refine ⟨t1.trans hκ, t2.trans (mul_le_mul_of_nonneg_right hκ hδ.le),
      t3.trans (mul_le_mul_of_nonneg_right hκ hB), t4.trans ?_⟩
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (by positivity)) hδ.le
  · intro p hp
    obtain ⟨p1, p2, p3, p4⟩ := hFsel p (hF hp)
    refine ⟨p1, p2, p3, le_trans ?_ p4⟩
    exact div_le_div_of_nonneg_left hB hκ0 hκ

/-- Within one world, a point lies in at most two selections of a chart system. -/
theorem chart_multiplicity_le_two {W' C' T : ℕ} (γ : Fin C' → Fin W') (j : Fin C' → Fin (2 ^ T))
    (A : Fin C' → Set Line) (F : Fin C' → Set Inc)
    (hdisj : ∀ b b', b ≠ b' → γ b = γ b' → j b = j b' → Disjoint (A b) (A b'))
    (hsel : ∀ b, ∀ p ∈ F b, p.1 ∈ A b ∧
      p.2 ∈ Icc (((j b : ℕ) : ℝ) / (2 : ℝ) ^ T) ((((j b : ℕ) : ℝ) + 1) / (2 : ℝ) ^ T))
    (γ₁ : Fin W') (p : Inc) :
    (∑ b ∈ Finset.univ.filter (fun b => γ b = γ₁), (F b).indicator (1 : Inc → ℝ≥0∞) p) ≤ 2 := by
  classical
  have hsum : (∑ b ∈ Finset.univ.filter (fun b => γ b = γ₁), (F b).indicator (1 : Inc → ℝ≥0∞) p) =
      (((Finset.univ.filter (fun b => γ b = γ₁)).filter (fun b => p ∈ F b)).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : p ∈ F b <;> simp [h]
  rw [hsum]
  have hcard : ((Finset.univ.filter (fun b => γ b = γ₁)).filter (fun b => p ∈ F b)).card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun b => j b) ?_ ?_)
      (card_dyadic_intervals_le_two T p.2)
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hsel b p hb.2).2
    · intro b hb b' hb' hjj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb hb'
      by_contra hne
      have hd := hdisj b b' hne (hb.1.trans hb'.1.symm) hjj
      exact Set.disjoint_left.mp hd (hsel b p hb.2).1 (hsel b' p hb'.2).1
  exact_mod_cast hcard

end Submission.Obl.k4_coarsened_outer_horizon_composition

namespace Submission.Obl.k4_coarsened_outer_horizon_composition

open MeasureTheory Set MvPolynomial
open scoped ENNReal

/-- The incidence with tube index `i` and fiber coordinates `x₁`. -/
def liftInc (i : ℕ) (x₁ : Fin 7 → ℝ) : Inc := ((i, fun j₁ : Fin 6 => x₁ j₁.castSucc), x₁ 6)

/-- The base point of the observation, as polynomials of the fiber coordinates. -/
noncomputable def zPoly : Fin 3 → MvPolynomial (Fin 7) ℝ :=
  ![X 6, X 0 + X 6 * X 3, X 1 + X 6 * X 4]

/-- The scaled hidden coordinate, as a polynomial of the fiber coordinates. -/
noncomputable def levelPoly (s : ℝ) : MvPolynomial (Fin 7) ℝ := C s * (X 2 + X 6 * X 5)

theorem totalDegree_X_add_X_mul_X (i j k : Fin 7) :
    (X i + X j * X k : MvPolynomial (Fin 7) ℝ).totalDegree ≤ 2 := by
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_X]; norm_num
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]

theorem zPoly_degree (k : Fin 3) : (zPoly k).totalDegree ≤ 2 := by
  fin_cases k
  · simp [zPoly, totalDegree_X]
  · exact totalDegree_X_add_X_mul_X _ _ _
  · exact totalDegree_X_add_X_mul_X _ _ _

theorem levelPoly_degree (s : ℝ) : (levelPoly s).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact totalDegree_X_add_X_mul_X _ _ _

theorem obs_liftInc_fst (Bb a : ℝ) (i : ℕ) (x₁ : Fin 7 → ℝ) :
    (obs Bb a (liftInc i x₁)).1 = WithLp.toLp 2 (fun k => MvPolynomial.eval x₁ (zPoly k)) := by
  ext k
  fin_cases k <;> simp [obs, x, liftInc, zPoly]

theorem x_liftInc_three (i : ℕ) (x₁ : Fin 7 → ℝ) :
    x (liftInc i x₁).1 (liftInc i x₁).2 3 = x₁ 2 + x₁ 6 * x₁ 5 := rfl

theorem obs_liftInc_snd (Bb a : ℝ) (i : ℕ) (x₁ : Fin 7 → ℝ) :
    (obs Bb a (liftInc i x₁)).2 = ⌊MvPolynomial.eval x₁ (levelPoly (Bb / a))⌋ := by
  show ⌊Bb * x (liftInc i x₁).1 (liftInc i x₁).2 3 / a⌋ = _
  rw [x_liftInc_three]
  simp only [levelPoly, map_mul, eval_C, map_add, eval_X]
  congr 1
  ring

/-- The pruned selection keeps a polynomial format: the original tests, two tests per hidden
bin of the bounded range, and the nine crossing tests of every chart in every such bin. -/
theorem fmt_pruned_slice {Bb a θ : ℝ} (hθ : 0 ≤ θ) {NB C' : ℕ} (S : Finset (Fin C'))
    (Cr : Fin C' → Set Obs)
    (hCr : ∀ b n, fmt 3 9 2 {z : Fin 3 → ℝ | (WithLp.toLp 2 z, n) ∈ Cr b})
    {F : Set Inc} {H : ℝ} {D : ℕ} (i : ℕ) (hF : fmt 7 H D {x₁ | liftInc i x₁ ∈ F})
    (hbins : ∀ p ∈ F, |⌊Bb * x p.1 p.2 3 / a⌋| ≤ (NB : ℤ)) :
    fmt 7 (H + 2 * (2 * NB + 1) + C' * (2 * NB + 1) * 9) (max D 4)
      {x₁ | liftInc i x₁ ∈ F ∩ {p | crossCount S Cr (obs Bb a p) ≤ ENNReal.ofReal θ}} := by
  classical
  set K := 2 * NB + 1 with hK
  let m : Fin K → ℤ := fun k => (k : ℤ) - NB
  let ι := Unit ⊕ (Fin K ⊕ (Fin C' × Fin K))
  let Sfam : ι → Set (Fin 7 → ℝ) := fun t => match t with
    | Sum.inl _ => {x₁ | liftInc i x₁ ∈ F}
    | Sum.inr (Sum.inl k) => {x₁ | ⌊MvPolynomial.eval x₁ (levelPoly (Bb / a))⌋ = m k}
    | Sum.inr (Sum.inr (b, k)) =>
        (fun x₁ k' => MvPolynomial.eval x₁ (zPoly k')) ⁻¹'
          {z : Fin 3 → ℝ | (WithLp.toLp 2 z, m k) ∈ Cr b}
  let Hfam : ι → ℝ := fun t => match t with
    | Sum.inl _ => H
    | Sum.inr (Sum.inl _) => 2
    | Sum.inr (Sum.inr _) => 9
  have hfam : ∀ t, fmt 7 (Hfam t) (max D 4) (Sfam t) := by
    intro t
    rcases t with _ | k | ⟨b, k⟩
    · exact fmt_mono hF le_rfl (le_max_left _ _)
    · exact fmt_mono (fmt_floor_eq (levelPoly (Bb / a)) (levelPoly_degree _) (m k)) le_rfl
        (by omega)
    · exact fmt_mono (fmt_polynomial_preimage (hCr b (m k)) zPoly zPoly_degree) le_rfl
        (by omega)
  let rule : (ι → Prop) → Prop := fun v =>
    v (Sum.inl ()) ∧ ∃ k : Fin K, v (Sum.inr (Sum.inl k)) ∧
      (((S.filter fun b => v (Sum.inr (Sum.inr (b, k)))).card : ℕ) : ℝ) ≤ θ
  have hrule := fmt_rule Sfam Hfam hfam rule
  have hsum : ∑ t, Hfam t = H + 2 * (2 * NB + 1) + C' * (2 * NB + 1) * 9 := by
    simp only [ι, Fintype.sum_sum_type, Hfam, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_unit, Fintype.card_prod, nsmul_eq_mul, hK]
    push_cast
    ring
  rw [hsum] at hrule
  have hset : {x₁ | liftInc i x₁ ∈ F ∩ {p | crossCount S Cr (obs Bb a p) ≤ ENNReal.ofReal θ}} =
      {x | rule fun t => x ∈ Sfam t} := by
    ext x₁
    simp only [mem_ofPred_eq, mem_inter_iff, rule, Sfam]
    constructor
    · rintro ⟨hxF, hcount⟩
      refine ⟨hxF, ?_⟩
      have hb := hbins _ hxF
      set n := ⌊MvPolynomial.eval x₁ (levelPoly (Bb / a))⌋ with hn
      have hn' : (obs Bb a (liftInc i x₁)).2 = n := obs_liftInc_snd Bb a i x₁
      have hbn : |n| ≤ (NB : ℤ) := by
        rw [← hn']; exact hb
      have hk : (n + NB).toNat < K := by
        rw [hK]; have := abs_le.mp hbn; omega
      have hmk : m ⟨(n + NB).toNat, hk⟩ = n := by
        simp only [m]; have := abs_le.mp hbn; omega
      refine ⟨⟨(n + NB).toNat, hk⟩, hmk.symm, ?_⟩
      rw [crossCount_eq_card, ← ENNReal.ofReal_natCast,
        ENNReal.ofReal_le_ofReal_iff hθ] at hcount
      have hobs : obs Bb a (liftInc i x₁) =
          (WithLp.toLp 2 (fun k => MvPolynomial.eval x₁ (zPoly k)), n) :=
        Prod.ext (obs_liftInc_fst Bb a i x₁) hn'
      convert hcount using 4
      simp only [mem_preimage, mem_ofPred_eq, hmk, hobs]
    · rintro ⟨hxF, k, hk, hcount⟩
      refine ⟨hxF, ?_⟩
      have hn' : (obs Bb a (liftInc i x₁)).2 = m k := by
        rw [obs_liftInc_snd]; exact hk
      rw [crossCount_eq_card, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hθ]
      have hobs : obs Bb a (liftInc i x₁) =
          (WithLp.toLp 2 (fun k => MvPolynomial.eval x₁ (zPoly k)), m k) :=
        Prod.ext (obs_liftInc_fst Bb a i x₁) hn'
      convert hcount using 4
      simp only [mem_preimage, mem_ofPred_eq, hobs]
  rw [hset]
  exact hrule

end Submission.Obl.k4_coarsened_outer_horizon_composition
