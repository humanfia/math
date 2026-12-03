-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralWindowContradiction.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralTwoEndsReduction
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowCodes
import Submission.Obl.br3_rw_epsilon_gain.GeneralWindowScalars

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralBush

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.GraphData
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.TubeCoordinates
open scoped Classical

/-- Every input of the bounded projection contradiction is constructed from
actual window geometry, moments, and the stated numerical coefficient bounds. -/
theorem Config.window_contradiction {s θ ζ r₀ δ₀ γ : ℝ}
    (hs : 0 ≤ s) (hsθ : s < θ) (hθ : θ ≤ 1)
    (hfalse : FineTwoEndsExclusion.{0} (2 * s) (θ - s) ((1 - s) / 2) ζ r₀ δ₀ γ)
    {r ε₀ ε κ : ℝ} {n : ℕ} {P : Finset Plane} {D S J₀ : Finset (Plane × Plane)}
    {cls : Plane × Plane → Plane × Plane} {J₁ : ℕ → Finset (Plane × Plane)}
    {tb : ℕ → Plane × Plane → Plane × Plane}
    (H : Config r s θ ε₀ ε κ n P D S J₀ cls J₁ tb)
    (hn : 0 < n) (hr1 : r < 1) (hr4 : r ≤ 1 / 4) (hε : ε ≤ 1)
    {p₀ : Plane} (hp₀ : p₀ ∈ S.image Prod.fst) {a h : ℕ} (ha : a ≤ n) (hh : h ≤ n)
    (hrR : 10 * r ≤ palScale r n a) (hRρ : 30 * palScale r n a ≤ palScale r n h)
    (hsquare : palScale r n h ^ 2 ≤ palScale r n a)
    (hρsmall : 21440 * palBase r n * palScale r n h ≤ 1 / 2)
    {d : ℝ} (hunif : ∀ t : ℕ, t ≤ n → |bushProfile r n S p₀ t - s * t| ≤ d * n)
    {c : ℝ} (hrc : r ≤ c) (hfar : r ^ (-κ) * c ^ (θ - s) ≤ 1 / 2)
    {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hmoment : ∀ i : ℕ, i ≤ n → 2 * r ≤ palScale r n i → 26 * palScale r n i ≤ 1 / 2 →
      (∑ t ∈ S.image (fun q => tb i (cls q)),
        (((S.filter (fun q => tb i (cls q) = t)).image Prod.fst).card : ℝ) ^ 2) ≤
          Cp * ((S.image Prod.fst).card : ℝ) ^ 2)
    {T : Plane × Plane} (hT : T ∈ S.image (fun q => tb h (tb a (cls q)))) :
    let ρ := palScale r n h
    let R := palScale r n a
    let δ := tubeTol (27 * R) (16 * ρ) (ρ / 2)
    let J := windowLines S cls tb a h T
    let U := windowPins S cls tb a h T
    let col := tubeCol (tubeAxis T) (ρ / 2)
    let I := U.image col
    let Rel := fun y j => ∃ x ∈ U, windowPin S cls tb a h T j x ∧ col x = y
    let Z := windowCountConstant r s ε c Cp (S.image cls).card
    r ≤ r₀ → δ < δ₀ → δ ≤ 2 * r ^ γ →
    lineFrostmanConstant r s ε c Cp (S.image cls).card d (palBase r n) ≤ δ ^ (-ζ) →
    winK0J r s ε d Z ≤ δ ^ (-ζ) → twoEndedConst r κ ε ≤ δ ^ (-ζ) →
    winC2 r s ε d Z * (ρ / R) ^ s ≤ δ ^ (-(1 - (1 - s) / 2)) →
    δ ^ ζ * (I.card : ℝ) * J.card ≤
      (((I ×ˢ J).filter (fun q => Rel q.1 q.2)).card : ℝ) → False := by
  classical
  dsimp only
  intro hrsmall htoksmall htokγ hLF hK hA hCode hDense
  let ρ := palScale r n h
  let R := palScale r n a
  let tok := tubeTol (27 * R) (16 * ρ) (ρ / 2)
  let J := windowLines S cls tb a h T
  let U := windowPins S cls tb a h T
  let col := tubeCol (tubeAxis T) (ρ / 2)
  let I := U.image col
  let Rel := fun y j => ∃ x ∈ U, windowPin S cls tb a h T j x ∧ col x = y
  let p := windowParameter r n h T
  have hr := H.fail.r_pos
  have hρ0 : 0 < ρ := palScale_pos hr h
  have hR0 : 0 < R := palScale_pos hr a
  have htok : 0 < tok := tubeTol_pos (by positivity) (by positivity) (by positivity)
  have hB := (palBase_gt_one hr hr1 hn).le
  have hBρ : ρ ≤ palBase r n * ρ := le_mul_of_one_le_left hρ0.le hB
  have hρ142 : 142 * ρ ≤ 1 / 2 := by nlinarith only [hρsmall, hBρ, hρ0]
  have hρ12 : ρ ≤ 1 / 2 := by linarith
  have hRρ2 : 2 * R ≤ ρ := by linarith
  have hrR' : r ≤ R := by linarith
  obtain ⟨hT2, hT4, hJ, hU, hbox, hsep⟩ := H.window_chart ha hh hrR' hρ12 hsquare hT
  have hI : I.Nonempty := hU.image col
  obtain ⟨hgeo, _, _, hU4⟩ := window_geometry H ha hh hrR' T
  have hIbox : ∀ y ∈ I, |y| ≤ 4 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact abs_tubeCol_le (tubeAxis_norm hT2) (by positivity) (hU4 x hx)
  have hUsub : U ⊆ S.image Prod.fst := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem Prod.fst (mem_windowLabels.mp hq).1
  have hIcard : (I.card : ℝ) ≤ r ^ (-7 : ℝ) := by
    calc
      _ ≤ (U.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ ((S.image Prod.fst).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hUsub)
      _ ≤ r ^ (-3 : ℝ) := H.pin_card_le_cube hr4 hε hθ
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr hr1.le (by norm_num)
  have hpointbox : ∀ j ∈ J, |p j 0| ≤ 1 ∧ |p j 1 - 4 * p j 0| ≤ 8 := by
    intro j hj
    change |(windowLineChart r n h T j).1| ≤ 1 ∧
      |(windowLineChart r n h T j).2 - 4 * (windowLineChart r n h T j).1| ≤ 8
    exact ⟨(hbox j hj).1.trans (by norm_num), (hbox j hj).2.1⟩
  have hpointsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → tok / 1160 ≤ dist (p j) (p j') := by
    intro j hj j' hj' hne
    refine (hsep j hj j' hj' hne).trans ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le
      (Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist (p j) (p j') 0)
      (Submission.Lib.BR3AffineGain.Affine.NormalChart.coord_sub_le_dist (p j) (p j') 1)
  have htolR : R / (100 * ρ) ≤ tok := by
    dsimp only [tok]
    rw [tubeTol_half hρ0, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ 8 * ρ ^ 2 * (100 * ρ) := by positivity
    have h2 : R * (64 * ρ) ≤ 108 * R * (100 * ρ) := by nlinarith only [mul_pos hR0 hρ0]
    linarith
  have hlf := H.window_line_frostman_of_moments hs (hsθ.trans_le hθ).le hn hr1 ha hh hRρ2
    (by linarith) hρsmall hT hp₀ hrc hfar Cp hCp hmoment hunif
  have hpointNC : ∀ x y R' : ℝ, tok ≤ R' →
      ((J.filter (fun j => |p j 0 - x| ≤ R' ∧ |p j 1 - y| ≤ R')).card : ℝ) ≤
        tok ^ (-ζ) * R' ^ (2 * s) * J.card := by
    intro x y R' hR'
    have hp : 0 < R' := htok.trans_le hR'
    have hh := hlf x y R' (htolR.trans hR')
    exact hh.trans (by gcongr)
  have htwo := window_two_ended H ha hh hs (hsθ.trans_le hθ).le hsθ.le hθ
    hrR' hρ12 hRρ2 hsquare T hT2
  have hclassNC : ∀ j ∈ J, ∀ x R' : ℝ, tok ≤ R' →
      ((I.filter (fun y => Rel y j ∧ |y - x| ≤ R')).card : ℝ) ≤
        tok ^ (-ζ) * R' ^ (θ - s) * (I.filter (fun y => Rel y j)).card := by
    intro j hj x R' hR'
    have hp : 0 < R' := htok.trans_le hR'
    exact (htwo j hj x R' hR').trans (by gcongr)
  obtain ⟨M, hM, hdeg, hquad, hcode⟩ := H.window_scalar_bounds_of_moment hs (hsθ.trans_le hθ).le
    hn hr1 hp₀ ha hh hrR hRρ hρ142 hunif hrc hfar Cp hCp
    (hmoment h hh (by linarith) (by linarith)) hT
  obtain ⟨code, hclose, hcount⟩ := H.window_codes ha hh hrR' hρ12 hsquare hT hM hdeg
  have hF : 8 * (J.card : ℝ) / M ≤ tok ^ (-(1 - (1 - s) / 2)) := hcode.trans hCode
  have hF2 : (8 * (J.card : ℝ) / M) ^ 2 ≤ tok ^ (-ζ) * J.card := by
    have hh := hquad.trans (mul_le_mul_of_nonneg_right hK (sq_nonneg M))
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hM)]
    have hmul := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg J.card)
    nlinarith only [hmul]
  refine hfalse r tok hr hrsmall htok htoksmall htokγ J p hJ hpointbox hpointsep hpointNC
    I hI hIcard hIbox Rel ?_ ?_ code ?_ ?_ ?_
  · simpa only [I, U, col, J, R, ρ, tok, Rel] using hDense
  · intro j hj x R' hR'
    simpa only [I, U, col, J, R, ρ, tok, Rel] using hclassNC j hj x R' hR'
  · intro y hy j hj hrel
    simpa only [p, U, col, J, R, ρ, tok, Rel] using hclose y hy j hj hrel
  · intro y hy
    simpa only [U, col, J, R, ρ, tok, Rel] using (hcount y hy).trans hF
  · intro y hy
    simpa only [U, col, J, R, ρ, tok, Rel] using
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (hcount y hy) 2).trans hF2

end Submission.Obl.br3_rw_epsilon_gain.GeneralBush
