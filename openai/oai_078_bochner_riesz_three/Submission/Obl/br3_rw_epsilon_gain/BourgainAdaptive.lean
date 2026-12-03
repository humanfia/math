-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainAdaptive.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainTwoEnds

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped BigOperators Classical

/-- The actual cardinality defines an exact exponent at every fine scale.
Only upper and lower bounds on that exponent are needed. -/
theorem exists_exact_cardinality_dimension {ρ N a b : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hN : 0 < N)
    (hlo : ρ ^ (-a) ≤ N) (hhi : N ≤ ρ ^ (-b)) :
    ∃ t : ℝ, a ≤ t ∧ t ≤ b ∧ ρ ^ (-t) = N := by
  let t := -Real.logb ρ N
  have ht : ρ ^ (-t) = N := by
    simpa only [t, neg_neg] using Real.rpow_logb hρ (ne_of_lt hρ1) hN
  refine ⟨t, ?_, ?_, ht⟩
  · rw [← ht] at hlo
    have hh := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp hlo
    linarith
  · rw [← ht] at hhi
    have hh := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp hhi
    linarith

/-- A two-ends dense graph expands past half the parameter Frostman dimension,
without any near-exact cardinality hypothesis. A coarse cardinality upper
bound strictly below dimension two suffices. -/
theorem uniform_two_ends_tagged_graph_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ d β ρ : ℝ, 2 * κ ≤ d → κ ≤ β → 0 < ρ → ρ < D →
      ∀ {ι : Type*} (J : Finset ι) (z : ι → Plane), (J.image z).Nonempty →
      (∀ x ∈ J.image z, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x ∈ J.image z, ∀ y ∈ J.image z, x ≠ y → ρ ≤ dist x y) →
      ((J.image z).card : ℝ) ≤ ρ ^ (-(2 - κ)) →
      Nonconcentrated ρ d (ρ ^ (-η)) (J.image z) →
      (∀ x, ((J.filter (fun j => z j = x)).card : ℝ) ≤ ρ ^ (-η)) →
      ∀ S : Finset ℝ, S.Nonempty →
      (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|) →
      ∀ R : ℝ → ι → Prop,
      (∀ j ∈ J, Nonconcentrated ρ β (ρ ^ (-η)) (S.filter (fun a => R a j))) →
      ρ ^ η * (S.card : ℝ) * J.card ≤
        ((((S ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ) →
      ∀ code : ℝ → ι → ℝ,
      (∀ a ∈ S, ∀ j ∈ J, R a j →
        |(z j 1 - a * z j 0) - code a j| ≤ 2 * ρ) →
      ∃ a ∈ S, ρ ^ (-d / 2 - e) ≤
        (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) := by
  obtain ⟨e, η, D, he, hη, hD, hD1, hgraph⟩ :=
    uniform_two_ends_tagged_graph_gain_interval hκ hκ1
  let η₀ := min η (min κ e)
  have hη₀ : 0 < η₀ := lt_min hη (lt_min hκ he)
  have hη₀η : η₀ ≤ η := min_le_left _ _
  have hη₀κ : η₀ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀e : η₀ ≤ e := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e / 2, η₀, min D (1 / 2), by linarith, hη₀,
    lt_min hD (by norm_num), (min_le_left _ _).trans hD1, ?_⟩
  intro d β ρ hd hβ hρ hρD ι J z hP hbox hsep hhi hnc hfib S hS hSbox hSsep
    R htwo hdense code hclose
  have hρ1 : ρ < 1 := (hρD.trans_le (min_le_right _ _)).trans (by norm_num)
  have hp : ρ ^ (η₀ - d) ≤ ((J.image z).card : ℝ) := hnc.card_lower hρ hρ1.le hP
  obtain ⟨t, htlo, hthi, ht⟩ := exists_exact_cardinality_dimension hρ hρ1
    (by exact_mod_cast hP.card_pos) (a := d - η₀) (b := 2 - κ)
    (by convert hp using 1 <;> ring) hhi
  have hpow : ρ ^ (-η₀) ≤ ρ ^ (-η) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  obtain ⟨a, ha, hlarge⟩ := hgraph t κ ρ (by linarith) hthi le_rfl hρ
    (hρD.trans_le (min_le_left _ _)) J z hbox hsep
    (by rw [← ht]; exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
    (by rw [← ht]; exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
    ((hnc.mono_exponent hρ (Real.rpow_nonneg hρ.le _) (by linarith)).mono_constant hρ hpow)
    (fun x => (hfib x).trans hpow) S hS hSbox hSsep R
    (fun j hj => ((htwo j hj).mono_exponent hρ (Real.rpow_nonneg hρ.le _) hβ).mono_constant hρ hpow)
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hη₀η) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans hdense) code hclose
  refine ⟨a, ha, ?_⟩
  exact (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)).trans hlarge

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
