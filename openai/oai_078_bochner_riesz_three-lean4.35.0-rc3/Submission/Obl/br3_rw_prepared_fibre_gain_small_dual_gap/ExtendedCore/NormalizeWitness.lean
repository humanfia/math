-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/NormalizeWitness.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.ExcessTransfer
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowB

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (BinaryPrefixes)

/-- Normalize an actual dense graph on an independently chosen block
grid. The old excess is preserved on the new grid, while the entire new
graph inherits every original reverse-prefix cap. All source tolerances,
the retention power and the new block length precede the scale. -/
theorem normalize_with_witness {s d θ ηout loss : ℝ}
    (hs : 0 ≤ s) (hθ : 0 < θ) (hηout : 0 < ηout) (hloss : 0 < loss) :
    ∃ η : ℝ, 0 < η ∧ ∃ J : ℕ, 0 < J ∧ ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∃ n' : ℕ,
        1 / (2 : ℝ) ^ (J * n') ≤ ρ / 4 ∧
        ρ / 4 < 1 / (2 : ℝ) ^ (J * (n' - 1)) ∧
        ∀ (N n : ℕ) (P : Finset Plane) (m : ℕ) (T G : Plane → Finset Plane),
          Cfg ρ η s d P m T → (m : ℝ) ≤ ρ ^ (-s - η) →
          (∀ x ∈ P, G x ⊆ T x) →
          (P.card : ℝ) * m / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ) →
          (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
            ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
              ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card) →
          (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧
            ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
              (((T x).image (blockGrid N k)).card : ℝ)) →
          ∃ (Q : Finset Plane) (W : Plane → Finset Plane) (m' : ℕ),
            Q ⊆ P ∧ (∀ x ∈ Q, W x ⊆ G x) ∧
            ρ ^ loss * m ≤ (m' : ℝ) ∧ Cfg ρ ηout s d Q m' W ∧
            (m' : ℝ) ≤ ρ ^ (-s - θ / 4) ∧
            (∀ k : ℕ, k ≤ n' → ∀ x ∈ Q, ∀ y ∈ Q,
              (Q.filter (fun z => blockGrid J k z = blockGrid J k x)).card =
                (Q.filter (fun z => blockGrid J k z = blockGrid J k y)).card) ∧
            (∀ k : ℕ, k ≤ n' → ∀ x ∈ Q, ∀ y ∈ Q, ∀ l ∈ W x, ∀ l' ∈ W y,
              ((W x).filter (fun z => blockGrid J k z = blockGrid J k l)).card =
                ((W y).filter (fun z => blockGrid J k z = blockGrid J k l')).card) ∧
            (∃ x ∈ Q, ∃ k : ℕ, k ≤ n' ∧
              ρ ^ (-(θ / 2)) * ((2 : ℝ) ^ (J * k)) ^ s <
                (((W x).image (blockGrid J k)).card : ℝ)) ∧
            (∀ ψ : ℝ, BinaryPrefixes ρ ψ d P → BinaryPrefixes ρ ψ d Q) ∧
            (∀ ν σ : ℝ,
              (∀ l ∈ P.biUnion G,
                BinaryPrefixes ρ ν σ (P.filter (fun x => l ∈ G x))) →
              ∀ l ∈ Q.biUnion W,
                BinaryPrefixes ρ ν σ (Q.filter (fun x => l ∈ W x))) := by
  classical
  let χ := min (ηout / 8) (min (θ / 16) (loss / 8))
  let η := min (ηout / 2) (θ / 8)
  have hχ : 0 < χ := by dsimp [χ]; positivity
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hχη : χ ≤ ηout / 8 := min_le_left _ _
  have hχθ : χ ≤ θ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hχloss : χ ≤ loss / 8 := (min_le_right _ _).trans (min_le_right _ _)
  have hηη : η ≤ ηout / 2 := min_le_left _ _
  have hηθ : η ≤ θ / 8 := min_le_right _ _
  obtain ⟨J, hJ, Dr, hDr, hreg⟩ := regularize_dense hχ
  obtain ⟨Db, hDb, hbudget⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < θ / 4 by positivity) (show 0 < ((2 : ℝ) ^ J) ^ s by positivity)
  refine ⟨η, hη, J, hJ, min Dr Db, lt_min hDr hDb, ?_⟩
  intro ρ hρ hρD hρ1
  obtain ⟨n', hscale, hprev, hregn⟩ := hreg ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
  refine ⟨n', hscale, hprev, ?_⟩
  intro N n P m T G hcfg hmcap hGT hmass hregT hwitness
  obtain ⟨Q, W, m', hQP, hWG, _hPret, hmret, hcfg', hregQ, hregW⟩ :=
    hregn η s d P m T G hcfg hGT hmass
  have hWT x (hx : x ∈ Q) : W x ⊆ T x := (hWG x hx).trans (hGT x (hQP hx))
  have hcard x (hx : x ∈ P) : (T x).card = m := (hcfg.2.2.2.2.2 x hx).1
  have hcard' x (hx : x ∈ Q) : (W x).card = m' := (hcfg'.2.2.2.2.2 x hx).1
  obtain ⟨x, hx⟩ := hcfg'.1
  have hm'le : m' ≤ m := by
    rw [← hcard' x hx, ← hcard x (hQP hx)]
    exact card_le_card (hWT x hx)
  have hmout : (m' : ℝ) ≤ ρ ^ (-s - θ / 4) := by
    exact (Nat.cast_le.mpr hm'le).trans (hmcap.trans
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)))
  have hret x (hx : x ∈ Q) : ρ ^ (2 * χ) * ((T x).card : ℝ) ≤ (W x).card := by
    simpa only [hcard x (hQP hx), hcard' x hx] using hmret
  obtain ⟨x₀, hx₀, k, hkn, hexcess⟩ := hwitness
  obtain ⟨F, μ, _hF, hμ, _hprod, hcount, hpop⟩ :=
    Submission.Lib.BR3PrefixMass.common_population P T (blockGrid N k) m hcfg.1
      hcfg.2.2.2.2.1 hcard (hregT k hkn)
  have hexcx : ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
      (((T x).image (blockGrid 1 (N * k))).card : ℝ) := by
    have hgrid : blockGrid 1 (N * k) = blockGrid N k := by
      funext y i
      simp only [blockGrid, Nat.one_mul]
    rw [hgrid, hcount x (hQP hx), ← hcount x₀ hx₀]
    exact hexcess
  have hpopx : ∀ b ∈ (T x).image (blockGrid 1 (N * k)),
      ((T x).filter (fun z => blockGrid 1 (N * k) z = b)).card = μ := by
    have hgrid : blockGrid 1 (N * k) = blockGrid N k := by
      funext y i
      simp only [blockGrid, Nat.one_mul]
    simpa only [hgrid] using hpop x (hQP hx)
  have hbudget' : ((2 : ℝ) ^ J) ^ s * ρ ^ (θ - 2 * χ - θ / 2) ≤ 1 := by
    have hp : ρ ^ (θ - 2 * χ - θ / 2) ≤ ρ ^ (θ / 4) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      (hbudget ρ hρ (hρD.trans_le (min_le_right _ _)))
  obtain ⟨j, hjn, hexcnew⟩ := excess_on_new_grid hρ hρ1 hs (by linarith : η ≤ θ)
    hJ hscale (T x) (W x) (hWT x hx) hμ hpopx (hret x hx)
    (by simpa only [hcard x (hQP hx)] using hmcap) hexcx hbudget'
  refine ⟨Q, W, m', hQP, hWG, ?_,
    cfg_mono hρ hρ1 (by linarith : η + 2 * χ ≤ ηout) hcfg', hmout,
    hregQ, hregW, ⟨x, hx, j, hjn, hexcnew⟩, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith : 2 * χ ≤ loss))
      (Nat.cast_nonneg m)).trans hmret
  · intro ψ hprefix
    exact Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.binaryPrefixes_mono hQP hprefix
  · intro ν σ hreverse l hl
    have hlG : l ∈ P.biUnion G := by
      obtain ⟨y, hy, hl⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨y, hQP hy, hWG y hy hl⟩
    apply Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.binaryPrefixes_mono
      (B := P.filter (fun y => l ∈ G y)) ?_ (hreverse l hlG)
    intro y hy
    obtain ⟨hyQ, hlW⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hQP hyQ, hWG y hyQ hlW⟩

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.DenseRegularization
