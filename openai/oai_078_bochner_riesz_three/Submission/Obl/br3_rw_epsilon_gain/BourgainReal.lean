-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainReal.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainUniform
import Submission.Obl.br3_rw_epsilon_gain.MeshReserves
import Submission.Obl.br3_rw_epsilon_gain.GridRounding

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence

/-- A robust projection gain for arbitrary separated real point populations. -/
def RealProjectionGainAt (t k e η D : ℝ) : Prop := by
  classical
  exact ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ P : Finset Plane,
    (∀ x ∈ P, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
    ρ ^ (η - t) ≤ (P.card : ℝ) → (P.card : ℝ) ≤ ρ ^ (-t - η) →
    Nonconcentrated ρ k (ρ ^ (-η)) P →
    ∀ S : Finset ℝ, S.Nonempty →
    (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|) →
    Nonconcentrated ρ k (ρ ^ (-η)) S →
    ∃ a ∈ S, ∀ Q : Finset Plane, Q ⊆ P →
      ρ ^ e * P.card ≤ (Q.card : ℝ) →
      ρ ^ (-t / 2 - e) ≤ (Q.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).card

/-- The real-grid transfer keeps the witnesses uniform in the cardinality
dimension. All rounding constants are paid from fixed positive reserves. -/
theorem real_projection_gain_of_grid {k e η D : ℝ}
    (hk : 0 ≤ k) (hk1 : k ≤ 1) (he : 0 < e) (hη : 0 < η) (hD : 0 < D)
    {K : Set ℝ} (hK : ∀ t ∈ K, 0 < t ∧ t ≤ 2)
    (hgrid : ∀ t ∈ K, ProjectionGainAt t k e η D) :
    ∃ η₀ D₀ : ℝ, 0 < η₀ ∧ 0 < D₀ ∧
      ∀ t ∈ K, RealProjectionGainAt t k (e / 2) η₀ D₀ := by
  classical
  obtain ⟨η₀, D₁, hη₀, hD₁, hD₁1, hη₀η, hη₀e, hres⟩ :=
    exists_mesh_reserves e η 65536 71 he hη
  refine ⟨η₀, min D D₁, hη₀, lt_min hD hD₁, ?_⟩
  intro t ht ρ hρ hρD P hPbox hPsep hPlo hPhi hPNC S hS hSbox hSsep hSNC
  obtain ⟨ht0, ht2⟩ := hK t ht
  have hρD₁ : ρ < D₁ := hρD.trans_le (min_le_right _ _)
  have hρ1 : ρ ≤ 1 := hρD₁.le.trans hD₁1
  have hC : 1 ≤ ρ ^ (-η₀) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  have hPne : P.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (Real.rpow_pos_of_pos hρ (η₀ - t)).trans_le hPlo)
  obtain ⟨N, hN, hmesh, hscale⟩ := GridRounding.exists_grid_size hρ hρ1
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let μ : ℝ := 1 / (N : ℝ)
  have hμ : 0 < μ := one_div_pos.mpr (Nat.cast_pos.mpr hN)
  have hμρ : μ ≤ ρ := by dsimp [μ]; linarith
  have hscale' : ρ ≤ 64 * μ := by simpa [μ, div_eq_mul_inv] using hscale
  have hρ64 : ρ / 64 ≤ μ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 64)).mpr
    (by simpa only [mul_comm] using hscale')
  obtain ⟨hlo, hhi, hconst, hdense, hbins⟩ :=
    hres t ρ μ ht0 ht2 hρ hρD₁ hρ64 hμρ
  have hcard : (GridRounding.rounded N P).card = P.card :=
    GridRounding.rounded_card hN hρ hmesh hPbox hPsep
  have hpoint : Nonconcentrated μ k (μ ^ (-η))
      (cloud (GridRounding.rounded N P)) :=
    (GridRounding.rounded_nonconcentrated hN hρ hρ1 hk hk1 hC hmesh hscale
      hPne hPbox hPsep hPNC).mono_constant hμ hconst
  have hslope₀ : Nonconcentrated μ k (256 * ρ ^ (-η₀)) S :=
    GridRounding.real_nonconcentrated_finer_scale hρ hρ1 hμ hk hk1 hC
      hscale' hS (by simpa only [Real.dist_eq] using hSsep) hSNC
  have hslope : Nonconcentrated μ k (μ ^ (-η)) S :=
    hslope₀.mono_constant hμ ((mul_le_mul_of_nonneg_right
      (by norm_num : (256 : ℝ) ≤ 65536) (Real.rpow_nonneg hρ.le _)).trans hconst)
  obtain ⟨a, ha, hlarge⟩ := hgrid t ht N hN
    (hμρ.trans_lt (hρD.trans_le (min_le_left _ _)))
    (GridRounding.rounded N P)
    (by simpa only [hcard] using hlo.trans hPlo)
    (by simpa only [hcard] using hPhi.trans hhi) hpoint S hS hSbox
    (fun a ha b hb hab => hμρ.trans (hSsep a ha b hb hab)) hslope
  refine ⟨a, ha, ?_⟩
  intro Q hQP hQmass
  have hQbox : ∀ x ∈ Q, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx => hPbox x (hQP hx)
  have hQsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y :=
    fun x hx y hy => hPsep x (hQP hx) y (hQP hy)
  have hQcard : (GridRounding.rounded N Q).card = Q.card :=
    GridRounding.rounded_card hN hρ hmesh hQbox hQsep
  have hQdense : μ ^ e * (GridRounding.rounded N P).card ≤
      ((GridRounding.rounded N Q).card : ℝ) := by
    simpa only [hcard, hQcard] using
      (mul_le_mul_of_nonneg_right hdense (Nat.cast_nonneg P.card)).trans hQmass
  have hQsub : GridRounding.rounded N Q ⊆ GridRounding.rounded N P :=
    Finset.image_subset_image hQP
  have hgain := hlarge (GridRounding.rounded N Q) hQsub hQdense
  have hcompare := GridRounding.rounded_bins_card_le hN hρ hscale Q hQbox (hSbox a ha)
  change ((projectBins μ a (GridRounding.rounded N Q)).card : ℝ) ≤
    71 * (Q.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋)).card at hcompare
  exact (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 71)).mp
    (hbins.trans (hgain.trans hcompare))

theorem RealProjectionGainAt.mono_frostman {t k k' e η D : ℝ}
    (h : RealProjectionGainAt t k e η D) (hkk : k ≤ k') :
    RealProjectionGainAt t k' e η D := by
  intro ρ hρ hρD P hPbox hPsep hlow hupp hPNC S hS hSbox hSsep hSNC
  exact h ρ hρ hρD P hPbox hPsep hlow hupp
    (hPNC.mono_exponent hρ (Real.rpow_nonneg hρ.le _) hkk)
    S hS hSbox hSsep (hSNC.mono_exponent hρ (Real.rpow_nonneg hρ.le _) hkk)

/-- Bourgain's conclusion for arbitrary real points, with cardinality slack
and all numerical witnesses uniform in a compact range of dimensions. -/
theorem uniform_real_projection_gain_interval {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
      ∀ t k : ℝ, κ ≤ t → t ≤ 2 - κ → κ ≤ k → RealProjectionGainAt t k e η D := by
  obtain ⟨e, η, D, he, hη, hD, hgrid⟩ := uniform_projection_gain_interval hκ hκ1
  obtain ⟨η₀, D₀, hη₀, hD₀, hreal⟩ := real_projection_gain_of_grid hκ.le hκ1 he hη hD
    (K := Set.Icc κ (2 - κ)) (by
      intro t ht
      exact ⟨hκ.trans_le ht.1, by linarith [ht.2]⟩)
    (fun t ht => hgrid t κ ht.1 ht.2 le_rfl)
  exact ⟨e / 2, η₀, D₀, by linarith, hη₀, hD₀,
    fun t k ht ht' hk => (hreal t ⟨ht, ht'⟩).mono_frostman hk⟩

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
