-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralWindowChart.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralBushWindowSpread

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open scoped Classical

/-- The line parameter chart in the frame of an actual window tube. -/
noncomputable def windowLineChart (r : ℝ) (n h : ℕ) (T j : E2 × E2) : ℝ × ℝ :=
  tubeLine (tubeAxis T) (lineChart (tubeAxis T) T).1 (lineChart (tubeAxis T) T).2
    (4 * (16 * palScale r n h)) j

/-- Actual window charts lie in a fixed bounded box and are separated at a
fixed fraction of the projection tolerance. No parameter net is required. -/
theorem Config.window_chart {r s θ ε₀ ε κ : ℝ} {n : ℕ} {P : Finset E2}
    {D S J₀ : Finset (E2 × E2)} {cls : E2 × E2 → E2 × E2} {J₁ : ℕ → Finset (E2 × E2)}
    {tb : ℕ → E2 × E2 → E2 × E2}
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n) (hrδ : r ≤ palScale r n a)
    (hρ : palScale r n h ≤ 1 / 2) (hsquare : palScale r n h ^ 2 ≤ palScale r n a)
    {T : E2 × E2} (hT : T ∈ S.image (fun q => tb h (tb a (cls q)))) :
    ‖T.2‖ = 1 ∧ ‖T.1‖ ≤ 4 ∧ (windowLines S cls tb a h T).Nonempty ∧
      (windowPins S cls tb a h T).Nonempty ∧
      (∀ j ∈ windowLines S cls tb a h T,
        |(windowLineChart r n h T j).1| ≤ 1 / 4 ∧
        |(windowLineChart r n h T j).2 - 4 * (windowLineChart r n h T j).1| ≤ 8 ∧
        ∀ y : ℝ, |y| ≤ 4 → |lineHeight (windowLineChart r n h T j) y| ≤ 7 / 2) ∧
      (∀ j ∈ windowLines S cls tb a h T, ∀ j' ∈ windowLines S cls tb a h T, j ≠ j' →
        tubeTol (27 * palScale r n a) (16 * palScale r n h) (palScale r n h / 2) / 1160 ≤
          dist (windowLineChart r n h T j) (windowLineChart r n h T j')) := by
  classical
  have hr := H.fail.r_pos
  let ρ := palScale r n h
  let R := palScale r n a
  have hρ0 : 0 < ρ := palScale_pos hr h
  have hR0 : 0 < R := palScale_pos hr a
  have hlam : 0 < 4 * (16 * ρ) := by positivity
  obtain ⟨qT, hqT, hqTT⟩ := Finset.mem_image.mp hT
  have hcl : cls qT ∈ J₀ := H.cls_mem qT (H.sub hqT)
  have hj : tb a (cls qT) ∈ J₀ := H.tubes_sub a (H.tube_mem a ha _ hcl)
  have hTJ : T ∈ J₀ := by
    rw [← hqTT]
    exact H.tubes_sub h (H.tube_mem h hh _ hj)
  have hT4 : ‖T.1‖ ≤ 4 := H.fail.P_norm _ (H.fail.D_mem T (H.lines_sub hTJ)).1
  have hT2 : ‖T.2‖ = 1 := (H.fail.D_mem T (H.lines_sub hTJ)).2
  have hqTW : qT ∈ windowLabels S cls tb a h T := mem_windowLabels.mpr ⟨hqT, hqTT⟩
  obtain ⟨hgeo, hsep, _, _⟩ := window_geometry H ha hh hrδ T
  have hcT : (lineChart (tubeAxis T) T).1 = 0 := by
    simp only [lineChart]
    exact cotNormal_tubeAxis_self T
  have hframe : ∀ j ∈ windowLines S cls tb a h T,
      1 / 2 ≤ |inner ℝ j.2 (Submission.Lib.BR3ScalarExpansion.wz_nonconcentrated_dot_products.perp (tubeAxis T))| ∧
      |(lineChart (tubeAxis T) j).1| ≤ 8 * ρ ∧
      ∀ y : ℝ, |y| ≤ 4 → |lineHeight (windowLineChart r n h T j) y| ≤ 7 / 2 := by
    intro j hj
    obtain ⟨hj2, _, hoff, hang⟩ := hgeo j hj
    obtain ⟨htrans, hslope, hheight⟩ := near_tube_chart hT2 hT4 hj2 hρ hlam hoff hang
    refine ⟨htrans, hslope, ?_⟩
    intro y hy
    refine (hheight y hy).trans ?_
    rw [div_le_iff₀ hlam]
    linarith
  refine ⟨hT2, hT4, ⟨_, Finset.mem_image_of_mem _ hqTW⟩,
    ⟨_, Finset.mem_image_of_mem _ hqTW⟩, ?_, ?_⟩
  · intro j hj
    have hf := hframe j hj
    have hslope : |(windowLineChart r n h T j).1| ≤ 1 / 4 := by
      dsimp only [windowLineChart, tubeLine]
      rw [hcT, sub_zero, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
      linarith only [hf.2.1, hρ0]
    have hintercept : |(windowLineChart r n h T j).2| ≤ 7 / 2 := by
      simpa only [lineHeight, mul_zero, add_zero] using hf.2.2 0 (by norm_num)
    refine ⟨hslope, ?_, hf.2.2⟩
    calc
      _ ≤ |(windowLineChart r n h T j).2| + |4 * (windowLineChart r n h T j).1| :=
        by simpa using (abs_sub_le (windowLineChart r n h T j).2 0
          (4 * (windowLineChart r n h T j).1))
      _ = |(windowLineChart r n h T j).2| + 4 * |(windowLineChart r n h T j).1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ ≤ 8 := by linarith
  · intro j hj j' hj' hne
    have hs := tubeLine_separated (cT := (lineChart (tubeAxis T) T).1)
      (aT := (lineChart (tubeAxis T) T).2) (tubeAxis_norm hT2) hlam (hgeo j hj).1 (hgeo j' hj').1
      (hgeo j' hj').2.1 (hframe j hj).1 (hframe j' hj').1 (hsep j hj j' hj' hne)
    have htol : tubeTol (27 * R) (16 * ρ) (ρ / 2) / 1160 ≤ R / (10 * (4 * (16 * ρ))) := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1160)).mpr
      rw [tubeTol_half hρ0]
      apply (div_le_iff₀ (by positivity : 0 < 64 * ρ)).mpr
      have he : R / (10 * (4 * (16 * ρ))) * 1160 * (64 * ρ) = 116 * R := by
        field_simp
        ring
      rw [he]
      nlinarith only [hsquare]
    exact htol.trans hs

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
