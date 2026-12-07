import Submission.Obl.k4_scalar_true_terminal_lifting.FiniteInterface
import Submission.Obl.k4_scalar_true_terminal_lifting.RefinementData
import Submission.Obl.k4_scalar_true_atlas_terminal_lists

set_option autoImplicit false

namespace Submission.Obl.k4_scalar_true_terminal_lifting

open MeasureTheory Filter
open Submission.Obl.k4_scalar_linear_critical_extremizers.Split

theorem raw_data_of_chart {p : Code} {B : ℕ} {r b h ε : ℝ} {isTrue : Bool}
    {k T n : ℕ} {γ : Fin n → Fin (W p k)} {j : Fin n → Fin (2 ^ T)}
    {A : Fin n → Set (ℕ × (Fin 5 → ℝ))}
    {C : Fin n → Set ((ℕ × (Fin 5 → ℝ)) × ℝ)} {u v J : Fin n → ℝ}
    {P : Fin n → MvPolynomial (Fin 2) ℝ}
    {Λ : Fin (W p k) → ((Fin 2 → ℝ) × ℤ) → Finset (Fin n)}
    (hc : ChartData p B r b h ε isTrue k T n γ j A C u v J P Λ) :
    RawChartData p B r b h ε isTrue k T n γ j A C u v J P :=
  (k4_scalar_true_atlas_terminal_lists.chartData_iff_raw_and_lists.mp hc).1

theorem raw_chart_of_chart {p : Code} {B : ℕ} {r b h ε : ℝ} {isTrue : Bool}
    {k : ℕ} (hc : Chart p B r b h ε isTrue k) :
    RawChart p B r b h ε isTrue k := by
  obtain ⟨T, n, γ, j, A, C, u, v, J, P, Λ, hc⟩ := hc
  exact ⟨T, n, γ, j, A, C, u, v, J, P, raw_data_of_chart hc⟩

theorem raw_chart_mono {p : Code} {B : ℕ} {r b h h' ε ε' : ℝ} {isTrue : Bool}
    {k : ℕ} (hN : 1 ≤ N p k) (hh : h ≤ h') (he : ε ≤ ε')
    (hc : RawChart p B r b h ε isTrue k) : RawChart p B r b h' ε' isTrue k := by
  obtain ⟨T, n, γ, j, A, C, u, v, J, P, hc⟩ := hc
  exact ⟨T, n, γ, j, A, C, u, v, J, P,
    hc.mono hN le_rfl hh he⟩

/-- A fixed positive power saving is eventually smaller than half of a
weaker power saving. -/
theorem eventual_half_power (N₀ : ℕ → ℝ) (hN : ∀ k, 0 < N₀ k)
    (ht : Tendsto N₀ atTop atTop) {c ε : ℝ} (he : ε < c) :
    ∀ᶠ k in atTop, ENNReal.ofReal (N₀ k ^ (-c)) ≤
      ENNReal.ofReal (N₀ k ^ (-ε) / 2) := by
  have hz := ((tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp ht).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hz] with k hk
  apply ENNReal.ofReal_le_ofReal
  calc
    N₀ k ^ (-c) = N₀ k ^ (-ε) * N₀ k ^ (-(c - ε)) := by
      rw [← Real.rpow_add (hN k)]
      congr 1
      ring
    _ ≤ N₀ k ^ (-ε) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hk.le (Real.rpow_pos_of_pos (hN k) _).le
    _ = N₀ k ^ (-ε) / 2 := by ring

/-- Finite geometric composition, the proved terminal density estimate, and
the accepted terminal-list recovery theorem imply the frozen cost transport. -/
theorem lifting_of_finite_raw (hfinite : FiniteRawComposition)
    (hfloor : BadWorldsSmall) : LiftStatement := by
  intro p q r b h a hp hq hr hrL hrb hb hh hL href hcost
  obtain ⟨φ, loss, B, T, γ, j, A, C, u, v, J, P, Λ, θ, hbody⟩ := href
  let s := dataOfRefBody p q r b h φ loss B T γ j A C u v J P Λ θ hbody
  obtain ⟨ha, B₁, hB₁, hfrequent⟩ := hcost
  obtain ⟨B₂, hB₂, hcompose⟩ := hfinite (h + 1) (by linarith) s.B B₁ s.B_pos hB₁
  have hrecover :
      ∀ p : k4_scalar_true_atlas_terminal_lists.Data,
        k4_scalar_true_atlas_terminal_lists.Exact p → ∀ B : ℕ, 1 ≤ B →
        ∃ B' : ℕ, 1 ≤ B' ∧ ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧
            ∀ᶠ k in atTop, ∀ h : ℝ,
              RawChart p B (L p) (L p) h δ true k →
                Chart p B' (L p) (L p) h ε true k :=
    Submission.k4_scalar_true_atlas_terminal_lists
  obtain ⟨B₃, hB₃, hrecover⟩ := hrecover p hp B₂ hB₂
  refine ⟨add_nonneg hh ha, B₃, hB₃, ?_⟩
  intro η hη
  obtain ⟨ρ, hρ, hρη, hρ1, hrec⟩ := hrecover η hη
  let δ := ρ / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨c, hc, hbad⟩ := hfloor p q r b h hp hq hr hrL hrb hb hh hL
    φ loss B T γ j A C u v J P Λ θ hbody δ hδ
  let ε := min (ρ / 32) (min (c / 2) 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hερ : ε ≤ ρ / 32 := min_le_left _ _
  have hεc : ε ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hNq (k : ℕ) : 0 < N q k := lt_of_lt_of_le (by norm_num) (hq.1.1 k)
  have hsmall := eventual_half_power (N q) hNq hq.1.2.1 (by linarith : ε < c)
  have hloss : ∀ᶠ k in atTop, s.loss k ≤ ε :=
    (s.loss_zero.eventually (gt_mem_nhds hε)).mono (fun _ hk => hk.le)
  have hlarge : ∀ᶠ k in atTop, 2 ≤ N q k ^ ε :=
    ((tendsto_rpow_atTop hε).comp hq.1.2.1).eventually (eventually_ge_atTop 2)
  have hrecs := s.mono.tendsto_atTop.eventually hrec
  have hready : ∀ᶠ k in atTop,
      Chart q B₁ (L q) (L q) (a + ε) ε true k →
        Chart p B₃ (L p) (L p) (h + a + η) η true (s.φ k) := by
    filter_upwards [hbad, hsmall, hloss, hlarge, hrecs] with k hbadk hsmallk hlossk hlargek hreck
    intro hchild
    have hNp : 1 ≤ N p (s.φ k) := (by norm_num : (1 : ℝ) ≤ 2).trans (hp.1.1 _)
    have hparent : RawChartData p s.B r r (h + s.loss k) ε false (s.φ k)
        (s.T k) (W q k) (s.γ k) (s.j k) (s.A k) (s.C k) (s.u k) (s.v k) (s.J k) (s.P k) :=
      (raw_data_of_chart (s.chart k)).mono hNp le_rfl le_rfl hlossk
    have hweights :
        (let Z := ∑ i : Fin (W q k), ω p (s.φ k) (s.γ k i) * ((2 : ℝ) ^ s.T k)⁻¹ *
            (ν p (s.φ k) (s.γ k i) (s.A k i)).toReal
         0 < Z ∧ ∀ i, ω q k i =
            (ω p (s.φ k) (s.γ k i) * ((2 : ℝ) ^ s.T k)⁻¹ *
              (ν p (s.φ k) (s.γ k i) (s.A k i)).toReal) / Z) := by
      dsimp only
      constructor
      · simpa only [s.Z_eq k] using s.Z_pos k
      · intro i
        simpa only [s.Z_eq k] using s.weights k i
    have hraw := hcompose p q (s.φ k) k r (h + s.loss k) ε δ
      (sample_valid_of_exact hp _) (sample_valid_of_exact hq _) (s.resolution k)
      hr hL hε hε1 hδ hδ1 hlargek (by linarith) (s.T k) (s.γ k) (s.j k) (s.A k)
      (s.C k) (s.u k) (s.v k) (s.J k) (s.P k) (s.θ k) hparent
      (fun i => ⟨s.measurable_θ k i, s.index_θ k i, s.y_θ k i, s.x_θ k i,
        s.prior_law k i, s.selected_law k i⟩) hweights
      (by
        have heq : (∑ i : Fin (W q k), @ite ENNReal
            (ν p (s.φ k) (s.γ k i) (s.A k i) <
              ENNReal.ofReal (N q k ^ (f q (L q) - f p (L p) - δ) * s.J k i))
            (Classical.propDecidable _) (ENNReal.ofReal (ω q k i) * mu q k i Set.univ) 0) =
              badMass p q s.φ s.γ s.A s.J δ k := by
          unfold badMass
          apply Finset.sum_congr rfl
          intro i _
          split_ifs <;> rfl
        exact heq.le.trans (hbadk.trans hsmallk))
      (a + ε) (raw_chart_of_chart hchild)
    apply hreck (h + a + η)
    apply raw_chart_mono hNp (show (h + s.loss k) + (a + ε) ≤ h + a + η by linarith)
      (show 8 * (ε + δ) ≤ ρ by dsimp [δ]; linarith) hraw
  exact s.mono.tendsto_atTop.frequently
    (((hfrequent ε hε).and_eventually hready).mono (fun k hk => hk.2 hk.1))

end Submission.Obl.k4_scalar_true_terminal_lifting
