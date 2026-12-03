-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/BourgainGraph.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.BourgainReal
import Submission.Lib.BR3AffineGain.Furstenberg
import Submission.Obl.br3_isotropic_grid_projections.Counting

namespace Submission.Obl.br3_rw_epsilon_gain.TorusGrid

open Submission.Lib.BR3Incidence
open scoped BigOperators Classical

private theorem dense_subset_nc {E : Type*} [PseudoMetricSpace E]
    {ρ k C C' d : ℝ} {S H : Finset E} (hρ : 0 < ρ) (_hd : 0 < d)
    (hHS : H ⊆ S) (hpop : d * S.card ≤ (H.card : ℝ))
    (hC : C ≤ C' * d) (hC' : 0 ≤ C') (h : Nonconcentrated ρ k C S) :
    Nonconcentrated ρ k C' H := by
  classical
  intro z r hρr hr
  have hsub : H.filter (fun x => dist x z ≤ r) ⊆ S.filter (fun x => dist x z ≤ r) :=
    Finset.filter_subset_filter _ hHS
  calc
    ((H.filter (fun x => dist x z ≤ r)).card : ℝ)
        ≤ ((S.filter (fun x => dist x z ≤ r)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ C * r ^ k * S.card := h z r hρr hr
    _ ≤ (C' * d) * r ^ k * S.card := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (hρ.le.trans hρr) _))
      (Nat.cast_nonneg _)
    _ = C' * r ^ k * (d * S.card) := by ring
    _ ≤ C' * r ^ k * H.card := mul_le_mul_of_nonneg_left hpop
      (mul_nonneg hC' (Real.rpow_nonneg (hρ.le.trans hρr) _))

/-- A dense tagged relation has a column with a large projected code set.
Tags may repeat the same parameter, with a bounded multiplicity. The code may
approximate the actual projection; no condition `1 < t` is used. -/
theorem tagged_graph_gain_of_real {t k e η D η₀ ρ : ℝ}
    (hgain : RealProjectionGainAt t k e η D)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hρD : ρ < D)
    (hη₀ : 0 < η₀) (hη : 3 * η₀ ≤ η) (he : 3 * η₀ ≤ e)
    (hconst : 71 ≤ ρ ^ (-η₀))
    {ι : Type*} (J : Finset ι) (z : ι → Plane)
    (hbox : ∀ x ∈ J.image z, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (hsep : ∀ x ∈ J.image z, ∀ y ∈ J.image z, x ≠ y → ρ ≤ dist x y)
    (hlo : ρ ^ (η₀ - t) ≤ ((J.image z).card : ℝ))
    (hhi : ((J.image z).card : ℝ) ≤ ρ ^ (-t - η₀))
    (hnc : Nonconcentrated ρ k (ρ ^ (-η₀)) (J.image z))
    (hfib : ∀ x, ((J.filter (fun j => z j = x)).card : ℝ) ≤ ρ ^ (-η₀))
    (S : Finset ℝ) (hS : S.Nonempty)
    (hSbox : ∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1)
    (hSsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|)
    (hSnc : Nonconcentrated ρ k (ρ ^ (-η₀)) S)
    (R : ℝ → ι → Prop)
    (hdense : ρ ^ η₀ * (S.card : ℝ) * J.card ≤
      ((((S ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ))
    (code : ℝ → ι → ℝ)
    (hclose : ∀ a ∈ S, ∀ j ∈ J, R a j →
      |(z j 1 - a * z j 0) - code a j| ≤ 2 * ρ) :
    ∃ a ∈ S, ρ ^ (-t / 2 - e / 2) ≤
      (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) := by
  classical
  let P := J.image z
  have hP : P.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (Real.rpow_pos_of_pos hρ (η₀ - t)).trans_le hlo)
  have hJ : J.Nonempty := Finset.image_nonempty.mp hP
  have hη₀η : η₀ ≤ η := by linarith
  have hpows (a b : ℝ) : ρ ^ a * ρ ^ b = ρ ^ (a + b) :=
    (Real.rpow_add hρ _ _).symm
  have htwo : (2 : ℝ) ≤ ρ ^ (-η₀) := (by norm_num : (2 : ℝ) ≤ 71).trans hconst
  have hhalf : ρ ^ (2 * η₀) ≤ ρ ^ η₀ / 2 := by
    have hh := Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
      hρ hρ1 htwo (show η₀ + η₀ ≤ 2 * η₀ by linarith)
    linarith
  let H := Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.heavyCols
    S J R (ρ ^ η₀)
  have hHS : H ⊆ S := Finset.filter_subset _ _
  have hHpop : ρ ^ (2 * η₀) * S.card ≤ (H.card : ℝ) :=
    (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans
      (Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData.card_heavy_ge
        S J R hJ hdense)
  have hH : H.Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (mul_pos (Real.rpow_pos_of_pos hρ _) (by exact_mod_cast hS.card_pos)).trans_le hHpop)
  have hHnc : Nonconcentrated ρ k (ρ ^ (-η)) H :=
    dense_subset_nc hρ (Real.rpow_pos_of_pos hρ _) hHS hHpop (by
      rw [hpows]
      exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith))
      (Real.rpow_nonneg hρ.le _) hSnc
  obtain ⟨a, ha, hlarge⟩ := hgain ρ hρ hρD P hbox hsep
    ((Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)).trans hlo)
    (hhi.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)))
    (hnc.mono_constant hρ (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)))
    H hH (fun a ha => hSbox a (hHS ha))
    (fun a ha b hb hab => hSsep a (hHS ha) b (hHS hb) hab) hHnc
  let F := J.filter (R a)
  let Q := F.image z
  have hFJ : F ⊆ J := Finset.filter_subset _ _
  have hQsub : Q ⊆ P := Finset.image_subset_image hFJ
  have htag : ρ ^ (2 * η₀) * P.card ≤ (F.card : ℝ) := by
    have hpj : (P.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_image_le
    have hh : ρ ^ η₀ / 2 * (J.card : ℝ) ≤ F.card := (Finset.mem_filter.mp ha).2
    exact (mul_le_mul_of_nonneg_left hpj (Real.rpow_nonneg hρ.le _)).trans
      ((mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)).trans hh)
  have hFfib : (F.card : ℝ) ≤ ρ ^ (-η₀) * Q.card :=
    Submission.Obl.br3_isotropic_grid_projections.card_le_of_fibers F z (fun x =>
      (show ((F.filter (fun j => z j = x)).card : ℝ) ≤
          (J.filter (fun j => z j = x)).card by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hFJ)).trans (hfib x))
  have hQmass : ρ ^ e * P.card ≤ (Q.card : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (htag.trans hFfib) (Real.rpow_nonneg hρ.le η₀)
    have hid : ρ ^ η₀ * (ρ ^ (2 * η₀) * (P.card : ℝ)) = ρ ^ (3 * η₀) * P.card := by
      rw [← mul_assoc, hpows]; congr 2 <;> ring
    have hid' : ρ ^ η₀ * (ρ ^ (-η₀) * (Q.card : ℝ)) = Q.card := by
      rw [← mul_assoc, hpows]; simp
    rw [hid, hid'] at hh
    exact (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 he) (Nat.cast_nonneg _)).trans hh
  have hb := hlarge Q hQsub hQmass
  have hcompare := GridRounding.bins_card_le_of_close F (code a)
    (fun j => z j 1 - a * z j 0) hρ hρ (by linarith)
    (fun j hj => hclose a (hHS ha) j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2)
  have himage : Q.image (fun x => ⌊(x 1 - a * x 0) / ρ⌋) =
      F.image (fun j => ⌊(z j 1 - a * z j 0) / ρ⌋) := by
    simp only [Q, Finset.image_image, Function.comp_def]
  rw [himage] at hb
  have hpay : 71 * ρ ^ (-t / 2 - e / 2) ≤ ρ ^ (-t / 2 - e) :=
    Submission.Obl.br3_heavy_transverse_projection_grid.constant_mul_rpow_le
      hρ hρ1 hconst (by linarith)
  exact ⟨a, hHS ha, (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 71)).mp
    (hpay.trans (hb.trans hcompare))⟩

/-- Uniform robust projection for dense tagged graphs in any compact
subinterval of `(0,2)`. Codes may depend on both the direction and the tag. -/
theorem uniform_tagged_graph_gain_interval {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ t k ρ : ℝ, κ ≤ t → t ≤ 2 - κ → κ ≤ k → 0 < ρ → ρ < D →
      ∀ {ι : Type*} (J : Finset ι) (z : ι → Plane),
      (∀ x ∈ J.image z, ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ x ∈ J.image z, ∀ y ∈ J.image z, x ≠ y → ρ ≤ dist x y) →
      ρ ^ (η - t) ≤ ((J.image z).card : ℝ) →
      ((J.image z).card : ℝ) ≤ ρ ^ (-t - η) →
      Nonconcentrated ρ k (ρ ^ (-η)) (J.image z) →
      (∀ x, ((J.filter (fun j => z j = x)).card : ℝ) ≤ ρ ^ (-η)) →
      ∀ S : Finset ℝ, S.Nonempty →
      (∀ a ∈ S, a ∈ Set.Icc (0 : ℝ) 1) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ρ ≤ |a - b|) →
      Nonconcentrated ρ k (ρ ^ (-η)) S →
      ∀ R : ℝ → ι → Prop,
      ρ ^ η * (S.card : ℝ) * J.card ≤
        ((((S ×ˢ J).filter (fun p : ℝ × ι => R p.1 p.2))).card : ℝ) →
      ∀ code : ℝ → ι → ℝ,
      (∀ a ∈ S, ∀ j ∈ J, R a j →
        |(z j 1 - a * z j 0) - code a j| ≤ 2 * ρ) →
      ∃ a ∈ S, ρ ^ (-t / 2 - e) ≤
        (((J.filter (R a)).image (fun j => ⌊code a j / ρ⌋)).card : ℝ) := by
  obtain ⟨e, η, D, he, hη, hD, hreal⟩ := uniform_real_projection_gain_interval hκ hκ1
  let η₀ := min (η / 4) (e / 4)
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by linarith)
  have hη₀η : η₀ ≤ η / 4 := min_le_left _ _
  have hη₀e : η₀ ≤ e / 4 := min_le_right _ _
  obtain ⟨D₁, hD₁, hD₁1, h71⟩ :=
    Submission.Obl.br3_bourgain_subset_projection.Counting.exists_power_bound 71 hη₀
  refine ⟨e / 2, η₀, min D D₁, by linarith, hη₀, lt_min hD hD₁,
    (min_le_right _ _).trans hD₁1, ?_⟩
  intro t k ρ ht ht' hk hρ hρD ι J z hbox hsep hlo hhi hnc hfib S hS hSbox hSsep hSnc
    R hdense code hclose
  exact tagged_graph_gain_of_real (hreal t k ht ht' hk) hρ
    (hρD.le.trans ((min_le_right _ _).trans hD₁1))
    (hρD.trans_le (min_le_left _ _)) hη₀ (by linarith) (by linarith)
    (h71 ρ hρ (hρD.le.trans (min_le_right _ _)))
    J z hbox hsep hlo hhi hnc hfib S hS hSbox hSsep hSnc R hdense code hclose

/-- Any uniform upper bound with a smaller gain exponent contradicts the
large column produced by the tagged-graph projection theorem. -/
theorem tagged_graph_exclusion {ρ t e ε : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hgap : ε < e) {S : Finset ℝ} {C : ℝ → ℝ}
    (hgain : ∃ a ∈ S, ρ ^ (-t / 2 - e) ≤ C a)
    (hupper : ∀ a ∈ S, C a ≤ ρ ^ (-t / 2 - ε)) : False := by
  obtain ⟨a, ha, hlarge⟩ := hgain
  exact (not_le_of_gt (Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 (by linarith)))
    (hlarge.trans (hupper a ha))

end Submission.Obl.br3_rw_epsilon_gain.TorusGrid
