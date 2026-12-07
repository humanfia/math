-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainSizeGain.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainAdaptive

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped BigOperators Classical

/-- The actual cardinality version retains the square-root population gain.
The Frostman dimension is only used to keep that cardinality away from zero
on the logarithmic scale. -/
theorem uniform_two_ends_tagged_graph_sqrt_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ η ≤ e / 4 ∧ 0 < D ∧ D ≤ 1 ∧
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
      ∃ a ∈ S, ρ ^ (-e) * Real.sqrt ((J.image z).card : ℝ) ≤
        (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) := by
  obtain ⟨e, η, D, he, hη, hD, hD1, hgraph⟩ :=
    uniform_two_ends_tagged_graph_gain_interval hκ hκ1
  let η₀ := min η (min κ (e / 4))
  have hη₀ : 0 < η₀ := lt_min hη (lt_min hκ (by linarith))
  have hη₀η : η₀ ≤ η := min_le_left _ _
  have hη₀κ : η₀ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀e : η₀ ≤ e / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, η₀, min D (1 / 2), he, hη₀, hη₀e,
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
  have hroot : Real.sqrt ((J.image z).card : ℝ) = ρ ^ (-t / 2) := by
    rw [← ht, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [hroot, ← Real.rpow_add hρ]
  convert hlarge using 1 <;> ring

/-- The global-direction version keeps the square-root population gain.
It is suited to balanced coarse representatives of a two-ends column set. -/
theorem uniform_tagged_graph_sqrt_gain {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ η ≤ e / 4 ∧ 0 < D ∧ D ≤ 1 ∧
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
      Nonconcentrated ρ β (ρ ^ (-η)) S →
      ∀ R : ℝ → ι → Prop,
      ρ ^ η * (S.card : ℝ) * J.card ≤
        ((((S ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ) →
      ∀ code : ℝ → ι → ℝ,
      (∀ a ∈ S, ∀ j ∈ J, R a j →
        |(z j 1 - a * z j 0) - code a j| ≤ 2 * ρ) →
      ∃ a ∈ S, ρ ^ (-e) * Real.sqrt ((J.image z).card : ℝ) ≤
        (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) := by
  obtain ⟨e, η, D, he, hη, hD, hD1, hgraph⟩ :=
    uniform_tagged_graph_gain_interval hκ hκ1
  let η₀ := min η (min κ (e / 4))
  have hη₀ : 0 < η₀ := lt_min hη (lt_min hκ (by linarith))
  have hη₀η : η₀ ≤ η := min_le_left _ _
  have hη₀κ : η₀ ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀e : η₀ ≤ e / 4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, η₀, min D (1 / 2), he, hη₀, hη₀e,
    lt_min hD (by norm_num), (min_le_left _ _).trans hD1, ?_⟩
  intro d β ρ hd hβ hρ hρD ι J z hP hbox hsep hhi hnc hfib S hS hSbox hSsep
    hSnc R hdense code hclose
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
    (fun x => (hfib x).trans hpow) S hS hSbox hSsep
    ((hSnc.mono_exponent hρ (Real.rpow_nonneg hρ.le _) hβ).mono_constant hρ hpow) R
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le hη₀η) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans hdense) code hclose
  refine ⟨a, ha, ?_⟩
  have hroot : Real.sqrt ((J.image z).card : ℝ) = ρ ^ (-t / 2) := by
    rw [← ht, Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [hroot, ← Real.rpow_add hρ]
  convert hlarge using 1 <;> ring

/-- The window quadratic estimate bounds the code budget by a square root.
This algebraic form is independent of the choice of coordinates or mesh. -/
theorem code_budget_sq_le {N M K C : ℝ} (hN : 0 ≤ N) (hM : 0 < M)
    (hquad : C ^ 2 * N ≤ K * M ^ 2) : (C * N / M) ^ 2 ≤ K * N := by
  rw [div_pow]
  apply (div_le_iff₀ (sq_pos_of_pos hM)).mpr
  have hh := mul_le_mul_of_nonneg_right hquad hN
  nlinarith

/-- A square-root gain contradicts the window quadratic estimate once the
population/multiplicity loss is below the gain. -/
theorem sqrt_gain_excludes_code_budget {P N M K C G B : ℝ}
    (hP : 0 < P) (hN : 0 ≤ N) (hM : 0 < M) (hG : 0 ≤ G)
    (hgain : G * Real.sqrt P ≤ B) (hcodes : B ≤ C * N / M)
    (hquad : C ^ 2 * N ≤ K * M ^ 2) (hgap : K * N < G ^ 2 * P) : False := by
  have hbudget := code_budget_sq_le hN hM hquad
  have hB : G * Real.sqrt P ≤ C * N / M := hgain.trans hcodes
  have hleft : 0 ≤ G * Real.sqrt P := mul_nonneg hG (Real.sqrt_nonneg _)
  have hsq := sq_le_sq₀ hleft (hleft.trans hB) |>.mpr hB
  rw [mul_pow, Real.sq_sqrt hP.le] at hsq
  exact (not_le_of_gt hgap) (hsq.trans hbudget)

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
