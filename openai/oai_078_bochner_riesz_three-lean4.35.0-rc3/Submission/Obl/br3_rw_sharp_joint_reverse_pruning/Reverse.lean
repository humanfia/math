import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.TerminalSource
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Numerics
import Submission.Obl.br3_weighted_coefficients_of_unit_populations.CoefficientScales

set_option maxHeartbeats 800000

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)

namespace Pruning

/-- Prune the full terminal-rounded graph. Both its point allowance and
source tolerance are chosen before the block length. -/
theorem reverse_terminal_pruning {s d t eps : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (heps : 0 < eps) (hR : RWBound s d t) :
    ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ η ≤ 1 ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
        (m : ℝ) ≤ ρ ^ (-s - η) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
            (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid (mesh N k) z = grid (mesh N k) l)).card =
            ((T y).filter (fun z => grid (mesh N k) z = grid (mesh N k) l')).card) →
        (∀ k : ℕ, k ≤ n → ((P.image (grid (mesh N k))).card : ℝ) ≤
          ρ ^ (-ψ) * (mesh N k) ^ (-d)) →
      ∃ B : Plane → Finset Plane,
        (∀ x ∈ P, B x ⊆ Duality.terminalPencil (mesh N n) P T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ (∑ x ∈ P, ((B x).card : ℝ)) ∧
        ∀ (l z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (((P.filter (fun x => l ∈ B x)).filter (fun x => dist x z ≤ r)).card : ℝ) ≤
            ρ ^ (-eps) * r ^ (d - t) * ρ ^ t * P.card := by
  classical
  let e := eps / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨θ, a, hθ, ha, hae, hreverse⟩ :=
    sharp_reverse_population hs hs1 hd hd2 ht hσ he hR
  let ψ := θ / 4
  let η := min (a / 4) 1
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  have hη : 0 < η := lt_min (by positivity) zero_lt_one
  have hηa : η ≤ a / 2 := by have := min_le_left (a / 4) 1; dsimp [η]; linarith
  have hη1 : η ≤ 1 := min_le_right _ _
  obtain ⟨C, hC, hcut⟩ :=
    Submission.Obl.br3_weighted_coefficients_of_unit_populations.Coefficients.exists_dyadic_cutoff_constant
      8 η (by norm_num) hη
  obtain ⟨D₀, hD₀, hsource⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < a / 2 by positivity) (show 0 < (3 : ℝ) ^ s * (2 : ℝ) ^ a by positivity)
  obtain ⟨D₁, hD₁, hprefix⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < θ / 2 by positivity) (show 0 < (2 : ℝ) ^ θ by positivity)
  obtain ⟨D₂, hD₂, houtput⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < eps - e by dsimp [e]; linarith) (show 0 < (2 : ℝ) ^ d by positivity)
  refine ⟨ψ, η, hψ, hη, hη1, ?_⟩
  intro N hN
  obtain ⟨Dr, hDr, hprune⟩ := hreverse C hC N hN
  refine ⟨min (Dr / 2) (min D₀ (min D₁ (min D₂ (1 / 2)))), by positivity, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hcfg hPcap hmcap hregP hregT hpop
  obtain ⟨hρDr, hρrest⟩ := lt_min_iff.mp hρD
  obtain ⟨hρD₀, hρrest⟩ := lt_min_iff.mp hρrest
  obtain ⟨hρD₁, hρrest⟩ := lt_min_iff.mp hρrest
  obtain ⟨hρD₂, hρhalf⟩ := lt_min_iff.mp hρrest
  have hρ2 : 0 < 2 * ρ := by positivity
  have hρ21 : 2 * ρ < 1 := by linarith
  have hcoef : (3 : ℝ) ^ s * ρ ^ (-η) ≤ (2 * ρ) ^ (-a) :=
    doubling_tolerance hρ hρ1.le hηa (by positivity) (hsource ρ hρ hρD₀)
  have h3 : 1 ≤ (3 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs
  have hcoef₀ : ρ ^ (-η) ≤ (2 * ρ) ^ (-a) :=
    (le_mul_of_one_le_left (by positivity) h3).trans hcoef
  have hcoefP : ρ ^ (-ψ) ≤ (2 * ρ) ^ (-θ) := by
    have hp := doubling_tolerance hρ hρ1.le
      (show ψ ≤ θ / 2 by dsimp [ψ]; linarith) (show 0 ≤ (1 : ℝ) by norm_num)
      (by simpa only [one_mul] using hprefix ρ hρ hρD₁)
    simpa only [one_mul] using hp
  have hlarge : 2 ≤ ρ⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ hρ]; linarith
  obtain ⟨J, hJ, hJcut, hJcost⟩ := hcut ρ⁻¹ hlarge
  have hpowJ : ρ ^ (-8 : ℝ) ≤ (2 : ℝ) ^ J := by
    have hcut' : ((2 : ℝ) ^ J)⁻¹ ≤ ρ ^ (8 : ℕ) := by
      convert hJcut using 1 <;> norm_num
    have hh := (inv_le_comm₀ (by positivity : 0 < (2 : ℝ) ^ J)
      (by positivity : 0 < ρ ^ (8 : ℕ))).mp hcut'
    simpa only [Real.rpow_neg hρ.le, Real.rpow_ofNat] using hh
  have hJbudget : (J : ℝ) ^ 2 ≤ C * (2 * ρ) ^ (-a) := by
    have hcost : ((J : ℝ) + 1) ^ 2 ≤ C * ρ ^ (-η) := by
      simpa only [Real.rpow_neg_eq_inv_rpow] using hJcost
    calc
      _ ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) J]
      _ ≤ C * ρ ^ (-η) := hcost
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoef₀ hC.le
  have hPcut : P.card < 2 ^ J := by
    have hh : (P.card : ℝ) < (2 : ℝ) ^ J := hPcap.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 (by linarith : (-8 : ℝ) < -d - η)).trans_le hpowJ)
    exact_mod_cast hh
  have hmcut : m < 2 ^ J := by
    have hh : (m : ℝ) < (2 : ℝ) ^ J := hmcap.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 (by linarith : (-8 : ℝ) < -s - η)).trans_le hpowJ)
    exact_mod_cast hh
  have hsep := fun x hx => (hcfg.2.2.2.2.2 x hx).2.2.1
  have hsmall : 2 * mesh N n ≤ ρ := by linarith
  let T₀ := Duality.terminalPencil (mesh N n) P T
  have hTcard x (hx : x ∈ P) : (T₀ x).card = m :=
    (Duality.terminalPencil_card (mesh_pos N n) hsmall P T hx (hsep x hx)).trans
      (hcfg.2.2.2.2.2 x hx).1
  have hPfrost (z : Plane) (r : ℝ) (hr : 2 * ρ ≤ r) (hr1 : r ≤ 1) :
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ (2 * ρ) ^ (-a) * r ^ d * P.card :=
    (hcfg.2.2.2.1 z r (by linarith) hr1).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef₀
          (Real.rpow_nonneg (by linarith : 0 ≤ r) d)) (Nat.cast_nonneg _))
  have hTsource x (hx : x ∈ P) : (T₀ x).card = m ∧ m < 2 ^ J ∧
      (∀ l ∈ T₀ x, |l 0| ≤ 1) ∧
      (∀ z r, 2 * ρ ≤ r → r ≤ 1 →
        (((T₀ x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          (2 * ρ) ^ (-a) * r ^ s * m) ∧
      (∀ l ∈ T₀ x, |x 1 - l 0 * x 0 - l 1| ≤ 2 * ρ) := by
    refine ⟨hTcard x hx, hmcut, ?_, ?_, ?_⟩
    · intro l hl
      exact (Duality.terminalPencil_box P T
        (fun y hy => (hcfg.2.2.2.2.2 y hy).2.1) hx hl).1
    · intro z r hr hr1
      exact Duality.terminalPencil_normalized_nc hρ hρ1.le hη.le hs
        (mesh_pos N n) (by linarith) hcfg (by simpa only [mul_comm] using hcoef) x hx z r hr
    · intro l hl
      exact Duality.terminalPencil_incident (mesh_pos N n) hsmall P T hcfg.2.1
        (fun y hy => (hcfg.2.2.2.2.2 y hy).2.2.2.2) hx hl
  have hTreg := Duality.terminalPencil_grid_regular N n hsmall P T hsep hregT
  have hpop' k (hk : k ≤ n) : ((P.image (grid (mesh N k))).card : ℝ) ≤
      (2 * ρ) ^ (-θ) * (mesh N k) ^ (-d) :=
    (hpop k hk).trans (mul_le_mul_of_nonneg_right hcoefP (Real.rpow_nonneg (mesh_pos N k).le _))
  obtain ⟨B, hBT, hmass, hballs⟩ := hprune (2 * ρ) hρ2 (by linarith) hρ21 n
    (by linarith) (by linarith) J hJ hJbudget P m T₀ hcfg.1 hcfg.2.2.2.2.1
    (fun x hx => (hcfg.2.1 x hx).1) hPcut hPfrost hTsource hregP hTreg hpop'
  refine ⟨B, hBT, hmass, ?_⟩
  intro l z r hρr hr1
  let R := max (2 * ρ) r
  have hR : 2 * ρ ≤ R := le_max_left _ _
  have hrR : r ≤ R := le_max_right _ _
  have hR1 : R ≤ 1 := max_le hρ21.le hr1
  have hRr : R ≤ 2 * r := max_le (by linarith) (by linarith)
  calc
    _ ≤ (((P.filter (fun x => l ∈ B x)).filter (fun x => dist x z ≤ R)).card : ℝ) := by
      apply Nat.cast_le.mpr
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans hrR⟩
    _ ≤ (2 * ρ) ^ (-e) * R ^ (d - t) * P.card * (2 * ρ) ^ t := hballs l z R hR hR1
    _ = ((2 * ρ) ^ (-e) * R ^ (d - t) * (2 * ρ) ^ t) * P.card := by ring
    _ ≤ (ρ ^ (-eps) * r ^ (d - t) * ρ ^ t) * P.card :=
      mul_le_mul_of_nonneg_right
        (reverse_scaling hρ hρr hRr (hρ2.le.trans hR) ht hσ he.le
          (houtput ρ hρ hρD₂)) (Nat.cast_nonneg _)
    _ = _ := by ring

end Pruning

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning
