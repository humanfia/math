import Mathlib

namespace Submission.Obl.br3_positive_transport_of_projection

open Finset

/-- The expanded finite score; repeated time labels are aggregated before
their conditional probability is taken. -/
noncomputable def score {n m : ℕ} (e : ℝ) (ω c : Fin m → ℝ)
    (p : Fin n → Fin m → ℝ) : ℝ :=
  (∑ j, (∑ i, p i j) * ω j) -
    (∑ i, ∑ j, p i j *
      (Real.log (p i j / ((∑ l, p i l) * ∑ l, p l j)) +
        2 * Real.log ((∑ l, if c l = c j then p i l else 0) /
          (∑ l, p i l)))) / Real.log (1 / e)

/-- A subset lies in a root cap of the stated weight. -/
def capRelation {n : ℕ} (e γ L : ℝ) (V A : Fin n → ℂ)
    (S : Finset (Fin n)) (v : ℝ) : Prop :=
  ∃ (b a : ℝ) (r z w : ℂ),
    0 ≤ b ∧ b ≤ a ∧ a ≤ L ∧ ‖r‖ = 1 ∧
    v = (1 + γ) * b + (1 - γ) * a ∧
    ∀ i ∈ S,
      |((V i - z) * r).re| ≤ e ^ b ∧
      |((V i - z) * r).im| ≤ e ^ a ∧
      |((A i - w) * r).re| ≤ e ^ b ∧
      |((A i - w) * r).im| ≤ e ^ a

theorem capRelation_downward {n : ℕ} {e γ L v : ℝ}
    {V A : Fin n → ℂ} {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hS : capRelation e γ L V A S v) :
    capRelation e γ L V A T v := by
  obtain ⟨b, a, r, z, w, hb, hba, ha, hr, hv, hmem⟩ := hS
  exact ⟨b, a, r, z, w, hb, hba, ha, hr, hv,
    fun i hi => hmem i (hTS hi)⟩

theorem capRelation_weight {n : ℕ} {e γ L K v : ℝ}
    {V A : Fin n → ℂ} {S : Finset (Fin n)}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hLK : L ≤ K)
    (hS : capRelation e γ L V A S v) : 0 ≤ v ∧ v ≤ 2 * K := by
  obtain ⟨b, a, r, z, w, hb, hba, ha, hr, rfl, hmem⟩ := hS
  have h1 : 0 ≤ 1 + γ := by linarith
  have h2 : 0 ≤ 1 - γ := by linarith
  constructor
  · exact add_nonneg (mul_nonneg h1 hb) (mul_nonneg h2 (hb.trans hba))
  · calc
      (1 + γ) * b + (1 - γ) * a ≤ (1 + γ) * a + (1 - γ) * a :=
        add_le_add (mul_le_mul_of_nonneg_left hba h1) le_rfl
      _ = 2 * a := by ring
      _ ≤ 2 * K := by linarith

/-- The number of zero-depth caps needed to cover the domain is fixed
before the particle alphabet and its law. -/
theorem exists_zero_cover (D : ℝ) (hD : 0 ≤ D) :
    ∃ N : ℕ, 0 < N ∧ ∃ z w : Fin N → ℂ,
      ∀ V A : ℂ, ‖V‖ ≤ D → ‖A‖ ≤ D →
        ∃ j, |(V - z j).re| ≤ 1 ∧ |(V - z j).im| ≤ 1 ∧
          |(A - w j).re| ≤ 1 ∧ |(A - w j).im| ≤ 1 := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ :=
    (isCompact_closedBall (0 : ℂ × ℂ) D).finite_cover_balls zero_lt_one
  let : Fintype s := hfin.fintype
  have hzero : (0 : ℂ × ℂ) ∈ Metric.closedBall 0 D := by simpa using hD
  obtain ⟨z₀, hz₀⟩ := Set.mem_iUnion.mp (hcover hzero)
  obtain ⟨hzs, hzball⟩ := Set.mem_iUnion.mp hz₀
  let : Nonempty s := ⟨⟨z₀, hzs⟩⟩
  let E := Fintype.equivFin s
  refine ⟨Fintype.card s, Fintype.card_pos,
    fun j => (E.symm j).val.1, fun j => (E.symm j).val.2, ?_⟩
  intro V A hV hA
  have hp : (V, A) ∈ Metric.closedBall (0 : ℂ × ℂ) D := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def,
      max_le_iff] using And.intro hV hA
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover hp)
  obtain ⟨hzs, hzball⟩ := Set.mem_iUnion.mp hz
  refine ⟨E ⟨z, hzs⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hd : dist V z.1 < 1 ∧ dist A z.2 < 1 := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using hzball
  have hV' : ‖V - z.1‖ ≤ 1 := (dist_eq_norm V z.1 ▸ hd.1).le
  have hA' : ‖A - z.2‖ ≤ 1 := (dist_eq_norm A z.2 ▸ hd.2).le
  exact ⟨(Complex.abs_re_le_norm _).trans hV',
    (Complex.abs_im_le_norm _).trans hV',
    (Complex.abs_re_le_norm _).trans hA',
    (Complex.abs_im_le_norm _).trans hA'⟩

end Submission.Obl.br3_positive_transport_of_projection
