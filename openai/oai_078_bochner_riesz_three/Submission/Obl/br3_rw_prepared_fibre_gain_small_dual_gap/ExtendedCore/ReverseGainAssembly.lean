-- Adapted from this LOT tree, o202, x0830 commit 11caf62074d3354e94c3b311610821986352b46a.
-- Source: Submission/Obl/br3_rw_fibre_excess_with_chosen_point_allowance/ReverseGainAssembly.lean.
-- Existing source and provenance comments are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.NormalizeWitness
import Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore.OriginalReverseControl

namespace Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore

open Finset
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior (BinaryPrefixes)
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Duality (reflect reflect_reflect)

/-- The local complementary-cell argument needs the reverse occupied
counts of its entire regular row family. Its source has no pruned-graph
parameter or relation to an earlier block grid. -/
def RegularReverseGain (s d t θ : ℝ) : Prop :=
  ∃ e η ψ ν : ℝ, 0 < e ∧ 0 < η ∧ 0 < ψ ∧ 0 < ν ∧
    ∀ N : ℕ, 0 < N → ∃ D : ℝ, 0 < D ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → (m : ℝ) ≤ ρ ^ (-s - θ / 2) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => blockGrid N k z = blockGrid N k x)).card =
            (P.filter (fun z => blockGrid N k z = blockGrid N k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => blockGrid N k z = blockGrid N k l)).card =
            ((T y).filter (fun z => blockGrid N k z = blockGrid N k l')).card) →
        (∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d) →
        (∀ l ∈ P.biUnion T,
          BinaryPrefixes ρ ν (d - t) (P.filter (fun x => l ∈ T x))) →
        (∃ x ∈ P, ∃ k : ℕ, k ≤ n ∧
          ρ ^ (-θ) * ((2 : ℝ) ^ (N * k)) ^ s <
            (((T x).image (blockGrid N k)).card : ℝ)) →
        ρ ^ (-(t + e)) * m ≤ ((P.biUnion T).card : ℝ)

/-- Original-rate reverse pruning followed by actual dense regularization
reduces the chosen-allowance conclusion to the regular complementary-cell
estimate. The fibre witness and both prefix premises belong to the new
graph itself, while its union is a subset of the original union. -/
theorem chosenGain_of_regular_reverse_gain {s d γ θ : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht2 : (d + s) / 2 - γ ≤ 2)
    (hσ : 0 ≤ d - ((d + s) / 2 - γ)) (hσ2 : d - ((d + s) / 2 - γ) ≤ 2)
    (hθ : 0 < θ) (hR : Inc s d ((d + s) / 2 - γ))
    (hgain : RegularReverseGain s d ((d + s) / 2 - γ) (θ / 2)) :
    ChosenGain s d γ θ := by
  classical
  let t := (d + s) / 2 - γ
  obtain ⟨eC, ηC, ψC, νC, heC, hηC, hψC, hνC, hgain⟩ := hgain
  obtain ⟨ηN, hηN, J, hJ, DN, hDN, hnormalize⟩ :=
    DenseRegularization.normalize_with_witness (d := d) hs hθ hηC (show 0 < eC / 4 by positivity)
  obtain ⟨ηR, hηR, hprune⟩ := OriginalReverseControl.prune hs hs2 hd hd2 ht2 hσ hσ2
    (show 0 < νC / 8 by positivity) hR
  obtain ⟨DF, hDF, hunreflect⟩ := PrefixRigidity.reflected_binary_prefixes
    (ψ := νC / 8) (d := d - t) (show 0 < νC / 8 by positivity)
  obtain ⟨DC, hDC, hJC⟩ := hgain J hJ
  let η := min ηN ηR
  let ψ := min θ (min (ψC / 2) (νC / 512))
  have hη : 0 < η := lt_min hηN hηR
  have hψ : 0 < ψ := by dsimp [ψ]; positivity
  have hψC' : ψ ≤ ψC / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hψν : ψ ≤ νC / 512 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ψ, eC / 2, η, hψ, min_le_left _ _, by positivity, hη, ?_⟩
  intro N hN
  obtain ⟨DR, hDR, hpruneN⟩ := hprune N hN
  obtain ⟨DB, hDB, hblockcost⟩ := Submission.Lib.BR3AffineGain.SamplingCore.exists_small_power
    (show 0 < ψC / 2 by positivity) (show 0 < ((2 : ℝ) ^ N) ^ d by positivity)
  let D := min DN (min DF (min DC (min DR DB)))
  refine ⟨D, 1, by dsimp [D]; positivity, zero_lt_one, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg _hPcap hmcap hregP hregT hprefix hwitness
  have hqeq : q = blockGrid N := by
    funext k x i
    exact hq k x i
  subst q
  obtain ⟨hρDN, hρDF, hρDC, hρDR, hρDB⟩ :
      ρ < DN ∧ ρ < DF ∧ ρ < DC ∧ ρ < DR ∧ ρ < DB := by
    simpa only [D, lt_min_iff] using hρD
  have hpreR : ∀ k : ℕ, k ≤ n → ((P.image (blockGrid N k)).card : ℝ) ≤
      ρ ^ (-((νC / 8) / 64)) * ((2 : ℝ) ^ (N * k)) ^ d := by
    intro k hk
    refine (hprefix k hk).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  obtain ⟨G, hGT, hmass, hreverse⟩ := hpruneN ρ hρ hρDR hρ1 n hscale hprev
    (blockGrid N) (fun _ _ _ => rfl) P m T
    (cfg_mono hρ hρ1 (min_le_right _ _) hcfg) hregP hpreR
  have hreverseG : ∀ l ∈ P.biUnion G,
      BinaryPrefixes ρ νC (d - t) (P.filter (fun x => l ∈ G x)) := by
    intro l _
    let S := P.filter (fun x => ∃ v ∈ G x, blockGrid N n v = blockGrid N n l)
    have hh := hunreflect ρ hρ hρDF (S.image reflect) (hreverse (blockGrid N n l))
    have hinv : (S.image reflect).image reflect = S := by
      simp only [image_image, Function.comp_def, reflect_reflect, image_id']
    rw [hinv] at hh
    intro j
    have hsub : P.filter (fun x => l ∈ G x) ⊆ S := by
      intro x hx
      obtain ⟨hxP, hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hxP, l, hl, rfl⟩
    calc
      _ ≤ ((S.image (blockGrid 1 j)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (image_subset_image hsub))
      _ ≤ ρ ^ (-(νC / 8 + νC / 8)) * ((2 : ℝ) ^ j) ^ (d - t) := hh j
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity)
  have hblockbudget : ρ ^ (-(ψC / 2)) * ((2 : ℝ) ^ N) ^ d ≤ ρ ^ (-ψC) := by
    calc
      _ = (((2 : ℝ) ^ N) ^ d * ρ ^ (ψC / 2)) * ρ ^ (-ψC) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        rw [show ψC / 2 + -ψC = -(ψC / 2) by ring]
        ring
      _ ≤ 1 * ρ ^ (-ψC) := mul_le_mul_of_nonneg_right
        (hblockcost ρ hρ hρDB) (by positivity)
      _ = _ := one_mul _
  have hbinaryP : BinaryPrefixes ρ ψC d P := by
    apply Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.binary_prefixes_of_block
      hρ hd hN hscale hblockbudget P hcfg.2.2.1
    intro k hk
    exact (hprefix k hk).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) (by positivity))
  obtain ⟨n', hnscale, hnprev, hnormalizeρ⟩ := hnormalize ρ hρ hρDN hρ1
  obtain ⟨Q, W, m', hQP, hWG, hmret, hcfgQ, hmcapQ, hregQ, hregW, hexcessQ,
      hpointQ, hreverseQ⟩ := hnormalizeρ N n P m T G
    (cfg_mono hρ hρ1 (min_le_left _ _) hcfg)
    (hmcap.trans (sparse_power_mono hρ hρ1 (min_le_left _ _)))
    (fun x hx => hGT x) (by
      nlinarith only [hmass, mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card)
        (Nat.cast_nonneg (α := ℝ) m)]) hregT hwitness
  have hprefixQ : ∀ k : ℕ, k ≤ n' → ((Q.image (blockGrid J k)).card : ℝ) ≤
      ρ ^ (-ψC) * ((2 : ℝ) ^ (J * k)) ^ d := by
    intro k _
    have hh := hpointQ ψC hbinaryP (J * k)
    have hgrid : blockGrid 1 (J * k) = blockGrid J k := by
      funext x i
      simp only [blockGrid, Nat.one_mul]
    simpa only [hgrid] using hh
  have hbound := hJC ρ hρ hρDC hρ1 n' hnscale hnprev Q m' W hcfgQ
    (by simpa only [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hmcapQ)
    hregQ hregW hprefixQ (hreverseQ νC (d - t) hreverseG) hexcessQ
  have hU : Q.biUnion W ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hQP hx, hGT x (hWG x hx hl)⟩
  have hscalar : ρ ^ (-(t + eC / 2)) ≤ ρ ^ (-(t + eC)) * ρ ^ (eC / 4) := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  simp only [one_mul]
  calc
    _ ≤ (ρ ^ (-(t + eC)) * ρ ^ (eC / 4)) * m :=
      mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg _)
    _ = ρ ^ (-(t + eC)) * (ρ ^ (eC / 4) * m) := by ring
    _ ≤ ρ ^ (-(t + eC)) * m' := mul_le_mul_of_nonneg_left hmret (by positivity)
    _ ≤ ((Q.biUnion W).card : ℝ) := hbound
    _ ≤ _ := Nat.cast_le.mpr (card_le_card hU)

end Submission.Obl.br3_rw_prepared_fibre_gain_small_dual_gap.ExtendedCore
