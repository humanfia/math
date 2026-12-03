-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainGraphExclusion.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainPacking

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped BigOperators Classical

/-- A dense tagged graph with two simultaneous code budgets is impossible.
The quadratic budget is relative to the number of tags; the sub-full code
budget supplies the cardinality gap below dimension two. No cardinality
window or cardinality upper bound is an input. -/
theorem uniform_tagged_graph_exclusion {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ d β γ ρ : ℝ, 2 * κ ≤ d → κ ≤ β → 2 * κ ≤ γ →
      0 < ρ → ρ < D →
      ∀ {ι : Type*} (J : Finset ι) (z : ι → Plane), (J.image z).Nonempty →
      (∀ x ∈ J.image z, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x ∈ J.image z, ∀ y ∈ J.image z, x ≠ y → ρ ≤ dist x y) →
      Nonconcentrated ρ d (ρ ^ (-η)) (J.image z) →
      (∀ x, ((J.filter (fun j => z j = x)).card : ℝ) ≤ ρ ^ (-η)) →
      ∀ S : Finset ℝ, S.Nonempty →
      (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|) →
      Nonconcentrated ρ β (ρ ^ (-η)) S →
      ∀ R : ℝ → ι → Prop,
      ρ ^ η * (S.card : ℝ) * J.card ≤
        ((((S ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ) →
      ∀ code : ℝ → ι → ℝ,
      (∀ a ∈ S, ∀ j ∈ J, R a j →
        |(z j 1 - a * z j 0) - code a j| ≤ 2 * ρ) →
      (∀ a ∈ S, (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) ≤
        ρ ^ (-(1 - γ))) →
      (∀ a ∈ S, (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) ^ 2 ≤
        ρ ^ (-η) * J.card) → False := by
  obtain ⟨e, η, D, he, hη, hηe, hD, hD1, hlarge⟩ := uniform_tagged_graph_sqrt_gain hκ hκ1
  let η₀ := min η (κ / 8)
  have hη₀ : 0 < η₀ := lt_min hη (by linarith)
  have hη₀η : η₀ ≤ η := min_le_left _ _
  have hη₀κ : η₀ ≤ κ / 8 := min_le_right _ _
  have hη₀e : η₀ < e := by linarith
  obtain ⟨D₁, hD₁, hD₁1, hconst⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound 13916 hη₀
  refine ⟨η₀, min D D₁, hη₀, lt_min hD hD₁, (min_le_left _ _).trans hD1, ?_⟩
  intro d β γ ρ hd hβ hγ hρ hρD ι J z hP hbox hsep hnc hfib S hS hSbox hSsep hSnc
    R hdense code hclose hcap hquad
  have hρ1 : ρ < 1 := hρD.trans_le ((min_le_left _ _).trans hD1)
  have hC : (13916 : ℝ) ≤ ρ ^ (-η₀) :=
    hconst ρ hρ (hρD.le.trans (min_le_right _ _))
  have htwo : (2 : ℝ) ≤ ρ ^ (-η₀) := (by norm_num : (2 : ℝ) ≤ 13916).trans hC
  have hhalf : ρ ^ (2 * η₀) ≤ ρ ^ η₀ / 2 := by
    have hh := Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
      hρ hρ1.le htwo (show η₀ + η₀ ≤ 2 * η₀ by linarith)
    linarith
  have hJ : J.Nonempty := Finset.image_nonempty.mp hP
  let H := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.heavyCols
    S J R (ρ ^ η₀)
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have hHpop := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.card_heavy_ge
    S J R hJ hdense
  change ρ ^ η₀ / 2 * (S.card : ℝ) ≤ (H.card : ℝ) at hHpop
  have hH : H.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (div_pos (Real.rpow_pos_of_pos hρ _) (by norm_num))
      (by exact_mod_cast hS.card_pos)).trans_le hHpop)
  obtain ⟨a, ha⟩ := hH
  let F := J.filter (R a)
  let Q := F.image z
  have hFJ : F ⊆ J := Finset.filter_subset _ _
  have hQP : Q ⊆ J.image z := Finset.image_subset_image hFJ
  have htag : ρ ^ (2 * η₀) * (J.image z).card ≤ (F.card : ℝ) := by
    have hpj : ((J.image z).card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_image_le
    have hh : ρ ^ η₀ / 2 * (J.card : ℝ) ≤ F.card := (Finset.mem_filter.mp ha).2
    exact (mul_le_mul_of_nonneg_left hpj (Real.rpow_nonneg hρ.le _)).trans
      ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hh)
  have hFfib : (F.card : ℝ) ≤ ρ ^ (-η₀) * Q.card :=
    Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers F z (fun x =>
      (show ((F.filter (fun j => z j = x)).card : ℝ) ≤
          (J.filter (fun j => z j = x)).card by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hFJ)).trans (hfib x))
  have hQmass : ρ ^ (3 * η₀) * (J.image z).card ≤ (Q.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (htag.trans hFfib) (Real.rpow_nonneg hρ.le η₀)
    have hid : ρ ^ η₀ * (ρ ^ (2 * η₀) * ((J.image z).card : ℝ)) =
        ρ ^ (3 * η₀) * (J.image z).card := by
      rw [← mul_assoc, ← Real.rpow_add hρ]; congr 2 <;> ring
    have hid' : ρ ^ η₀ * (ρ ^ (-η₀) * (Q.card : ℝ)) = Q.card := by
      rw [← mul_assoc, ← Real.rpow_add hρ]; simp
    rwa [hid, hid'] at hh
  have hQcap : (Q.card : ℝ) ≤ ρ ^ (-2 + γ - η₀) := by
    have hp := tagged_population_le_code_bins F z (code a) hρ hρ1.le
      (abs_le.mpr ⟨by linarith [(hSbox a (hHS ha)).1], (hSbox a (hHS ha)).2⟩)
      (fun x hx => hbox x (hQP hx) 0)
      (fun x hx y hy hxy => hsep x (hQP hx) y (hQP hy) hxy)
      (fun j hj => hclose a (hHS ha) j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
    refine hp.trans ((mul_le_mul_of_nonneg_left (hcap a (hHS ha)) (by positivity)).trans ?_)
    have heq : (13916 / ρ) * ρ ^ (-(1 - γ)) = 13916 * ρ ^ (-2 + γ) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring
    rw [heq]
    exact Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
      hρ hρ1.le hC (by linarith)
  have hPcap : ((J.image z).card : ℝ) ≤ ρ ^ (-(2 - κ)) := by
    have hh : ((J.image z).card : ℝ) ≤ ρ ^ (-2 + γ - 4 * η₀) := by
      apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hρ (3 * η₀))).mp
      calc
        ρ ^ (3 * η₀) * ((J.image z).card : ℝ) ≤ ρ ^ (-2 + γ - η₀) := hQmass.trans hQcap
        _ = ρ ^ (3 * η₀) * ρ ^ (-2 + γ - 4 * η₀) := by
          rw [← Real.rpow_add hρ]; congr 1; ring
    exact hh.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  have hpow : ρ ^ (-η₀) ≤ ρ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  obtain ⟨b, hb, hgain⟩ := hlarge d β ρ hd hβ hρ
    (hρD.trans_le (min_le_left _ _)) J z hP hbox hsep hPcap
    (hnc.mono_constant hρ hpow) (fun x => (hfib x).trans hpow) S hS hSbox hSsep
    (hSnc.mono_constant hρ hpow) R
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hη₀η) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans hdense) code hclose
  have htagpop : (J.card : ℝ) ≤ ρ ^ (-η₀) * (J.image z).card :=
    Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers J z hfib
  have hupper := (hquad b hb).trans (mul_le_mul_of_nonneg_left htagpop (Real.rpow_nonneg hρ.le _))
  have hleft : 0 ≤ ρ ^ (-e) * Real.sqrt ((J.image z).card : ℝ) := by positivity
  have hsq := (sq_le_sq₀ hleft (hleft.trans hgain)).mpr hgain
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  have hpow2 : (ρ ^ (-e)) ^ 2 = ρ ^ (-2 * e) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]; congr 1; ring
  have hpowη : ρ ^ (-η₀) * (ρ ^ (-η₀) * ((J.image z).card : ℝ)) =
      ρ ^ (-2 * η₀) * (J.image z).card := by
    rw [← mul_assoc, ← Real.rpow_add hρ]; congr 2 <;> ring
  rw [hpow2] at hsq
  rw [hpowη] at hupper
  have hstrict := mul_lt_mul_of_pos_right
    (Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 (show -2 * e < -2 * η₀ by linarith))
    (show (0 : ℝ) < (J.image z).card by exact_mod_cast hP.card_pos)
  exact (not_le_of_gt hstrict) (hsq.trans hupper)

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
