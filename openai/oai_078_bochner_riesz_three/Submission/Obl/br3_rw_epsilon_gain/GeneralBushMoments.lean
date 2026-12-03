-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralBushMoments.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushGeometry
import Submission.Obl.br3_rw_epsilon_gain.CoarseTubeUniform

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
open scoped Classical

/-- Closed balls cost only a factor two when the pin exponent is at most one. -/
theorem Config.closed_line_frostman {r s θ ε₀ ε κ : ℝ} {n : ℕ}
    {P : Finset E2} {D S J₀ : Finset (E2 × E2)}
    {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hβ : θ - s ≤ 1) {q : E2 × E2} (hq : q ∈ S) {ρ : ℝ} (hρ : r ≤ ρ) :
    (((S.filter (fun q' => cls q' = cls q)).filter
      (fun q' => dist q'.1 q.1 ≤ ρ)).card : ℝ) ≤
        (2 * r ^ (-κ)) * ρ ^ (θ - s) * (S.filter (fun q' => cls q' = cls q)).card := by
  have hr := H.fail.r_pos
  have hρ0 := hr.trans_le hρ
  have hfr := H.line_frostman q hq (2 * ρ) (by linarith)
  have hsub : ((S.filter (fun q' => cls q' = cls q)).filter
      (fun q' => dist q'.1 q.1 ≤ ρ)) ⊆
      ((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < 2 * ρ)) := by
    intro q' hq'
    exact mem_filter.mpr ⟨(mem_filter.mp hq').1, by linarith [(mem_filter.mp hq').2]⟩
  have htwo : (2 : ℝ) ^ (θ - s) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) hβ
  calc
    _ ≤ (((S.filter (fun q' => cls q' = cls q)).filter
        (fun q' => dist q'.1 q.1 < 2 * ρ)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ r ^ (-κ) * (2 * ρ) ^ (θ - s) * (S.filter (fun q' => cls q' = cls q)).card := hfr
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) hρ0.le]
      nlinarith only [mul_le_mul_of_nonneg_left htwo
        (show 0 ≤ r ^ (-κ) * ρ ^ (θ - s) *
          (S.filter (fun q' => cls q' = cls q)).card by positivity)]

/-- The actual twice-coarsened tube populations have a uniform cell moment
for every palette size, at every scale, when the balancing losses fit the
point-direction dimension gap. -/
theorem coarse_cell_moment {s θ ν : ℝ} (hs : 0 ≤ s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (r ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
      r ≤ r₀ → ε ≤ 1 → ε + κ ≤ ν * (θ - s) / 64 → 128 ≤ palBase r n →
      Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ h a : ℕ, 0 < h → h ≤ a → a ≤ n →
      (∑ t ∈ S.image (fun q => tb h (tb a (cls q))),
        (((S.filter (fun q => tb h (tb a (cls q)) = t)).image
          (fun q => cellOf (palScale r n h) q.1)).card : ℝ) ^ 2) ≤
        r ^ (-ν) * (cellCount (S.image Prod.fst) (palScale r n h) : ℝ) ^ 2 := by
  have hβ : 0 < θ - s := sub_pos.mpr hsθ
  have hβ1 : θ - s ≤ 1 := by linarith
  obtain ⟨rM, hrM, _, hmoment⟩ :=
    Submission.Obl.br3_rw_epsilon_gain.GeneralPointMoments.coarsened_cell_moment_uniform
      (by norm_num : (1 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) < 7) hν hν1 hβ hβ1
  obtain ⟨rC, hrC, _, hconstant⟩ :=
    Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.exists_power_bound
      2 (show 0 < ν * (θ - s) / 64 by positivity)
  refine ⟨min rM (min rC (1 / 4)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hbase H h a hh hha han
  have hr := H.fail.r_pos
  have hrM' : r ≤ rM := hsmall.trans (min_le_left _ _)
  have hrC' : r ≤ rC := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r ≤ 1 / 4 := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr1 : r < 1 := by linarith
  have hn : 0 < n := hh.trans_le (hha.trans han)
  have hhn : h ≤ n := hha.trans han
  let Δ := palScale r n h
  have hΔ : 0 < Δ := palScale_pos hr h
  have hrΔ : r ≤ Δ := r_le_palScale hr hr1 hn hhn
  have haΔ : palScale r n a ≤ Δ := palScale_antitone hr hr1 hn hha
  have hwidth : 64 * Δ ≤ 1 / 2 := by
    have hscale := palScale_le_inv_base hr hr1 hn hh
    have hinv : (palBase r n)⁻¹ ≤ (128 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbase
    linarith [hscale.trans hinv]
  let Q := S.image Prod.fst
  have hQc : ∀ x ρ, Δ ≤ ρ → ((Q.filter (fun p => dist p x ≤ ρ)).card : ℝ) ≤
      (1 / Δ) * ρ * Q.card := by
    intro x ρ hρ
    have hfactor : 1 ≤ (1 / Δ) * ρ := by rw [one_div_mul_eq_div, le_div_iff₀ hΔ]; simpa only [one_mul] using hρ
    calc
      _ ≤ (Q.card : ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg (α := ℝ) Q.card)]
  obtain ⟨rep, hrep, hinj, hclose, _, _⟩ := Multiscale.balanced_cell_representatives
    Q H.failS.P_ne (cellOf Δ) hΔ le_rfl (show 0 ≤ 1 / Δ by positivity)
    (show 0 ≤ r ^ (-2 * ε) by positivity) (H.pin_cell_balanced hhn)
    (fun _ _ _ _ heq => dist_le_of_cellOf_eq hΔ heq) hQc
  have hKC : r ^ (-ε) * (2 * r ^ (-κ)) ≤ r ^ (-(ν * (θ - s) / 32)) := by
    calc
      _ = 2 * r ^ (-(ε + κ)) := by rw [← mul_assoc, mul_comm (r ^ (-ε)) 2, mul_assoc, ← Real.rpow_add hr]; congr 2; ring
      _ ≤ r ^ (-(ν * (θ - s) / 64)) * r ^ (-(ν * (θ - s) / 64)) :=
        mul_le_mul (hconstant r hr hrC')
          (Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by linarith)) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add hr]; congr 1; ring
  have hJ : ∀ t ∈ S.image (fun q => tb h (tb a (cls q))), ‖t.1‖ ≤ 4 ∧ ‖t.2‖ = 1 := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    have hclass := H.coarse_class_mem han hq
    have htmem := H.tube_mem h hhn _ hclass
    have htD := H.lines_sub (H.tubes_sub h htmem)
    exact ⟨H.fail.P_norm _ (H.fail.D_mem _ htD).1, (H.fail.D_mem _ htD).2⟩
  have hsep : (↑(S.image (fun q => tb h (tb a (cls q)))) : Set (E2 × E2)).Pairwise (StripSep Δ) := by
    intro t ht u hu hne
    obtain ⟨q, hq, rfl⟩ := mem_image.mp ht
    obtain ⟨q', hq', rfl⟩ := mem_image.mp hu
    exact H.tubes_sep h hhn _ (H.tube_mem h hhn _ (H.coarse_class_mem han hq))
      _ (H.tube_mem h hhn _ (H.coarse_class_mem han hq')) hne
  have hinc : ∀ q ∈ S,
      |inner ℝ (q.1 - (tb h (tb a (cls q))).1) (tb h (tb a (cls q))).2| < 64 * Δ - 2 * Δ := by
    intro q hq
    have hclass := H.coarse_class_mem han hq
    have hinc := H.coarse_class_incidence hr1 hn han hq
    have htgeom := H.tube_geo h hhn _ hclass
    have hnorm := H.fail.P_norm _ (H.fail.D_mem _ (H.lines_sub hclass)).1
    have hhinc := Columns.assigned_tube_incidence
      (H.failS.P_norm q.1 (mem_image_of_mem Prod.fst hq)) hnorm hinc htgeom.1 htgeom.2
    linarith
  have hm := hmoment r Δ (64 * Δ) (2 * r ^ (-κ)) (r ^ (-ε)) (2 * Δ)
    hr hrM' hΔ (by linarith) (by linarith) hwidth (by rfl)
    (by positivity) (by positivity) (by positivity) (by linarith) hKC
    S cls (fun j => tb h (tb a j)) Prod.fst (fun q => cellOf Δ q.1) rep
    (H.failS.card_le_seven (hsθ.trans_le hθ).le hθ hε (by linarith))
    (fun q hq ρ hρ => H.closed_line_frostman hβ1 hq hρ)
    (H.bal_cell_tube2 h hhn h hhn a han)
    (fun q hq => hclose q.1 (mem_image_of_mem Prod.fst hq))
    (by simpa only [Q, image_image, Function.comp_def] using hinj)
    (by
      intro c hc
      have hc' : c ∈ Q.image (cellOf Δ) := by simpa only [Q, image_image, Function.comp_def] using hc
      exact H.failS.P_norm _ (hrep c hc').1)
    hJ hsep hinc
  simpa only [cellCount, Q, Δ, image_image, Function.comp_def] using hm

/-- The coarse tube union is exactly the image of its assigned label fiber. -/
theorem tubeCells_eq_fiber_cells {B : Type*} [DecidableEq B]
    (S : Finset (E2 × E2)) (f g : E2 × E2 → E2 × E2) (cell : E2 → B)
    (t : E2 × E2) :
    Columns.tubeCells S f (S.image Prod.fst) cell (S.image f) g t =
      (S.filter (fun q => g (f q) = t)).image (fun q => cell q.1) := by
  ext c
  constructor
  · intro hc
    obtain ⟨j, hj, hc⟩ := mem_biUnion.mp hc
    obtain ⟨p, hp, hpc⟩ := mem_image.mp hc
    obtain ⟨e, hpe, hfj⟩ := mem_pinsOf.mp (mem_inter.mp hp).1
    refine mem_image.mpr ⟨(p, e), mem_filter.mpr ⟨hpe, ?_⟩, hpc⟩
    simpa only [hfj] using (mem_filter.mp hj).2
  · intro hc
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hc
    obtain ⟨hqS, hqt⟩ := mem_filter.mp hq
    apply mem_biUnion.mpr
    refine ⟨f q, mem_filter.mpr ⟨mem_image_of_mem f hqS, hqt⟩, ?_⟩
    apply mem_image.mpr
    refine ⟨q.1, mem_inter.mpr ⟨?_, mem_image_of_mem Prod.fst hqS⟩, rfl⟩
    exact mem_image.mpr ⟨q, mem_filter.mpr ⟨hqS, rfl⟩, rfl⟩

/-- The moment in the original bush-proof notation, with the same global
cell population and no extra dimension-dependent coarse-scale factor. -/
theorem tube_second_moment {s θ ν : ℝ} (hs : 0 ≤ s) (hsθ : s < θ)
    (hθ : θ ≤ 1) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧
      ∀ (r ε₀ ε κ : ℝ) (n : ℕ) (P : Finset E2) (D S J₀ : Finset (E2 × E2))
        (cls : E2 × E2 → E2 × E2) (J₁ : ℕ → Finset (E2 × E2))
        (tb : ℕ → E2 × E2 → E2 × E2),
      r ≤ r₀ → ε ≤ 1 → ε + κ ≤ ν * (θ - s) / 64 → 128 ≤ palBase r n →
      Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb →
      ∀ h a : ℕ, 0 < h → h ≤ a → a ≤ n →
      (∑ t ∈ (S.image (fun q => tb a (cls q))).image (tb h),
        ((Columns.tubeCells S (fun q => tb a (cls q)) (S.image Prod.fst)
          (cellOf (palScale r n h)) (S.image (fun q => tb a (cls q))) (tb h) t).card : ℝ) ^ 2)
        ≤ r ^ (-ν) * (cellCount (S.image Prod.fst) (palScale r n h) : ℝ) ^ 2 := by
  obtain ⟨r₀, hr₀, hr₀4, hm⟩ := coarse_cell_moment hs hsθ hθ hν hν1
  refine ⟨r₀, hr₀, hr₀4, ?_⟩
  intro r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hbase H h a hh hha han
  have h := hm r ε₀ ε κ n P D S J₀ cls J₁ tb hsmall hε hbudget hbase H h a hh hha han
  simpa only [tubeCells_eq_fiber_cells, image_image, Function.comp_def] using h

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
