import Submission.Obl.k4_profile_adapted_degree_reduction.MarkedReturn
import Submission.Obl.k4_profile_adapted_degree_reduction.ChartAccessors
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalLevelCover
import Submission.Obl.k4_physical_parent_potential_candidates.Restoration

/-!
# From A's heavy source and B's restoration to the literal candidate (x1100)

`cd_of_heavy_restoration`: the output of A (a heavy original source of one chart and class at the
deep level `iFine`, avoiding the census exception `bad`) together with B (a `RestorationOutput`:
a quadratic test fitting a retained part of the source over the old block, regular on it, with
loss `Cr`) and the core geometry G of that chart (a `MarkGeometry` whose exception lies in `bad`
and whose classes contain the source) give the frozen `cd`. The only remaining input is the real
inequality `hkey` comparing A's mass floor with the no-candidate cell cap.

All chart constants are read off the frozen path and atlas. The localization slack is `ε = 24`
(`chartFrame_rows_le_24`), and the chart radius is the atlas slack `N^α`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly

open MeasureTheory Set Metric MvPolynomial
open scoped ENNReal
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open Submission.Obl.k4_physical_parent_potential_candidates (RestorationOutput)

noncomputable section
set_option autoImplicit false

attribute [local instance] MarkGeometry.fintypeI

set_option maxHeartbeats 4000000 in
/-- **A's heavy source, B's restoration and G's marks give the literal candidate.** -/
theorem cd_of_heavy_restoration {d : ProblemData} {Sd η : ℝ} (hd : d.Valid Sd η)
    {k m Mp Dp : ℕ} {p : OriginalPath (d.W k)} {κ₁ δ₀ σ : ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 (d.N k) d.L (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ)
    {H : Fin (d.W k) → Set Ev}
    (hH : ∀ w, H w ⊆ {z | ∃ b : Fin p.C, p.lev b = m-1 ∧ p.world b = w ∧ z ∈ p.counted b})
    {atl : AtlasData (d.W k) p.C} {gain : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    (hat : atl.Valid (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) m s p.r p.T p.nw gain
      p.κ Mf Df q α e p.C p.lev p.world p.bin p.test p.assigned p.counted H)
    (hN : 1 ≤ d.N k) (hB : ∀ w, 0 < d.B k w) (hκα : p.κ ≤ d.N k ^ α)
    (a : Fin atl.C₂) (iFine : ℕ) (hiFine : atl.i < iFine) (hiFinem : iFine < m)
    (hdeep : (2 : ℝ)^p.T atl.i*d.N k^(atl.β*d.L+|p.nw atl.i|+4*α) ≤ (2 : ℝ)^p.T iFine)
    (hTle : p.T atl.i ≤ p.T iFine)
    -- A's heavy source of one class
    (code : ℤ) (Source : Set Ev) (hSm : MeasurableSet Source)
    (hSF : Source ⊆ atl.F₂ a ∩ H (p.world (atl.Χ a)))
    {thr dens : ℝ} (hthr : 0 < thr) (hdens : 0 < dens)
    (hmass : ENNReal.ofReal (thr*dens*(((2 : ℝ)^p.T atl.i)⁻¹*|Matrix.det (atl.Q₂ a)|)) ≤
      d.incidenceMeasure k (p.world (atl.Χ a)) Source)
    (bad : Set Ev) (hbad : ∀ z ∈ Source, z ∉ bad)
    -- B's restoration
    {Mcoef Cr width : ℝ} {LinesH : Set Ln} (hCr : 0 < Cr) (hw : 0 < width)
    (hrestore : RestorationOutput ((d.ν k (p.world (atl.Χ a))).prod volume) Mcoef Cr
      (d.B k (p.world (atl.Χ a))) width 1 (p.T atl.i) (p.bin (atl.Χ a)) LinesH Source)
    {Mc : ℕ} (hformat : Mcoef ≤ (d.N k)^Mc)
    -- G's marks for this chart
    {loss τ ρ θ : ℝ}
    (G : MarkGeometry p (fun b => (hp.chart b).1) (zero_lt_one.trans_le hp.one_le_slack)
      (p.world (atl.Χ a)) iFine loss τ (ρ*gain*d.L) θ)
    (hGbad : G.extraG ⊆ bad) (hGclass : ∀ z ∈ Source, G.classPt code z)
    -- cd and cap parameters
    {cc J D' : ℕ} {d₁ ag : ℝ}
    (hgain : gain ≤ ag) (hag : ag ≤ 1/8) (hroom : p.r iFine+2*ag*d.L ≤ d.L)
    (hrjL : p.r iFine ≤ d.L)
    (hwidthLo : δ (d.N k) (p.r iFine+ag*d.L) ≤ width)
    (hwidthHi : width ≤ 2*δ (d.N k) (p.r iFine+ag*d.L))
    {τcd : ℝ} (hττ : τ ≤ τcd)
    (hsmall : 2*(2*Cr) ≤ (d.N k)^(ρ*gain*d.L+τcd))
    (hd₁ : 0 ≤ d₁) (hd₁1 : d₁ < 1) (hτ : 0 ≤ τ)
    (hlinear : ∀ t, 0 ≤ t → t ≤ d.L → |d.f t-d.f 0-d₁*t| ≤ δ₀*d.L)
    (hq : 0 ≤ p.r iFine+ag*d.L) (hqL : p.r iFine+ag*d.L ≤ d.L)
    {pad Kc : ℝ} (hloss : 0 < loss) (hpad : 0 ≤ pad) (hround : 2 ≤ d.N k ^ pad)
    (hvel : ∀ᵐ z ∂(d.incidenceMeasure k (p.world (atl.Χ a))), ‖planarVelocity z.1‖ ≤ Kc)
    (hK : 0 ≤ Kc) (hθ : 0 < θ) (hω : 0 < d.ω k (p.world (atl.Χ a)))
    -- the remaining real comparison
    (hkey : (Fintype.card G.I : ℝ)*((1+2*24)*(2*d.N k^α+2*24)^2)*
      (d.N k ^ (-d.f (p.r iFine+ag*d.L)+(τ+d₁*loss+4*δ₀*d.L))*
        ((sameAmplitudeCellCountConstant p (d.N k) δ₀ d.L (d.K k) Kc θ*
          OriginalAmplitude.amplitudeBandConstant G.Dsignal p.κ (2*Cr) G.Uhidden G.E₀
            (G.A*d.N k ^ G.base) G.mhidden*
            d.N k ^ (τ+4*δ₀*d.L+d₁*(pad+loss)-(1-d₁)*(ρ*gain*d.L)/2))/
              (1-(2 : ℝ)^(-((1-d₁)/2))))) <
      thr*dens*(16*p.κ^2*d.N k^(-(p.nw atl.i+δ₀*d.L)))/Cr) :
    cd cc J D' (d.N k) d.L (d.W k) (d.ν k) (d.B k) Mc d₁ ρ gain τcd p.r p.T p.C p.lev
      p.world p.bin p.assigned H := by
  classical
  have hpath : Ψ (d.N k) d.L (d.W k) (d.ω k) (d.ν k) (d.E k) (d.B k) d.f κ₁ m s δ₀ Mp Dp σ
      p.r p.T p.nw p.κ p.C p.lev p.par p.world p.bin p.center p.velocity p.frame p.test
      p.assigned p.counted p.lists := hp
  have hN0 : 0 < d.N k := zero_lt_one.trans_le hN
  have hκ1 : 1 ≤ p.κ := hpath.1
  have hκ0 : 0 < p.κ := zero_lt_one.trans_le hκ1
  have hlevX : p.lev (atl.Χ a) = atl.i := atlas_lev hat a
  obtain ⟨test, A', S0, hdeg, hcoefT, hA'm, hA'sub, hS0m, hS0sub, hS0A', hwhole, hreg, hretain⟩ :=
    hrestore
  simp only [mul_one] at hwhole
  -- the original law on selected events
  have hE : ∀ X ⊆ atl.F₂ a, MeasurableSet X →
      d.incidenceMeasure k (p.world (atl.Χ a)) X = ((d.ν k (p.world (atl.Χ a))).prod volume) X := by
    intro X hX hXm
    change ((d.ν k (p.world (atl.Χ a))).prod volume).restrict (d.E k (p.world (atl.Χ a))) X = _
    rw [Measure.restrict_apply hXm, inter_eq_left.mpr]
    intro z hz
    exact (atlas_incidence hat a (hX hz)).1
  have hS0F : S0 ⊆ atl.F₂ a ∩ H (p.world (atl.Χ a)) := hS0sub.trans hSF
  have hdetQ₂ : (atl.Q₂ a).det ≠ 0 := atlas_det_ne hat a
  have hdQ : 0 < |(atl.Q₂ a).det| := abs_pos.mpr hdetQ₂
  have hqi : (0 : ℝ) < ((2 : ℝ)^p.T atl.i)⁻¹ := by positivity
  -- the retained source has the restored share of A's mass floor
  have hμ : ENNReal.ofReal (thr*dens*(((2 : ℝ)^p.T atl.i)⁻¹*|(atl.Q₂ a).det|)/Cr) ≤
      d.incidenceMeasure k (p.world (atl.Χ a)) S0 := by
    rw [hE S0 (fun z hz => (hS0F hz).1) hS0m]
    have h1 := hmass.trans_eq (hE Source (fun z hz => (hSF hz).1) hSm)
    have h2 := h1.trans hretain
    rw [ENNReal.ofReal_div_of_pos hCr]
    rw [ENNReal.div_le_iff (by simpa using hCr) ENNReal.ofReal_ne_top]
    exact h2.trans_eq (mul_comm _ _)
  have hS0pos : d.incidenceMeasure k (p.world (atl.Χ a)) S0 ≠ 0 := by
    intro hz
    rw [hz] at hμ
    have : (0 : ℝ) < thr*dens*(((2 : ℝ)^p.T atl.i)⁻¹*|(atl.Q₂ a).det|)/Cr := by positivity
    exact (ENNReal.ofReal_pos.mpr this).ne' (le_antisymm hμ bot_le)
  obtain ⟨z₀, hz₀⟩ := nonempty_of_measure_ne_zero hS0pos
  -- the clock ratio
  set Dg : ℕ := 2^(p.T iFine - p.T atl.i) with hDg_def
  have hpowDg : (2 : ℝ)^p.T iFine = (2 : ℝ)^p.T atl.i * (Dg : ℝ) := by
    rw [hDg_def, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_cancel' hTle]
  have hDg1 : 1 ≤ Dg := Nat.one_le_two_pow
  have hDgpos : (0 : ℝ) < Dg := by exact_mod_cast hDg1
  have hclock : (Dg : ℝ)*((2 : ℝ)^p.T iFine)⁻¹ = originalClockLength p (atl.Χ a) := by
    change _ = ((2 : ℝ)^p.T (p.lev (atl.Χ a)))⁻¹
    rw [hlevX, hpowDg]
    field_simp
  -- the chart rows across one deep cell
  set P : ℝ := d.N k ^ α with hP_def
  set m₂ : ℝ := d.N k ^ (-(p.nw atl.i+atl.β*d.L+α)) with hm₂_def
  set A₀ : ℝ := (2 : ℝ)^p.T atl.i with hA₀_def
  have hA₀ : 0 < A₀ := by positivity
  have hm₂ : 0 < m₂ := Real.rpow_pos_of_pos hN0 _
  have hsQ₂ : absSum (atl.Q₂ a) ≤ P / A₀ := atlas_absSum hat a
  have hsQ : absSum (p.frame (atl.Χ a)) ≤ p.κ / A₀ := by
    have h := path_absSum hpath (atl.Χ a)
    rwa [hlevX] at h
  have hdetlow : m₂ / A₀^2 ≤ |(atl.Q₂ a).det| := by
    have h := atlas_det_lower hat a
    rw [div_le_iff₀ (by positivity)]
    have h4 : (4 : ℝ)^p.T atl.i = A₀^2 := by
      rw [hA₀_def, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← h4]
    exact h
  -- one common line of the chart and its parent gives close centers
  have hl₀ : z₀.1 ∈ atl.A₂ a := (atlas_incidence hat a (hS0F hz₀).1).2.1
  have hl₀X : z₀.1 ∈ p.assigned (atl.Χ a) := atlas_A₂_sub hat a hl₀
  have hblock0 : (p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i ∈
      Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i) (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i) :=
    ⟨le_rfl, by gcongr; linarith⟩
  have hblock1 : (p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i + 1/A₀ ∈
      Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i) (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i) := by
    have he : (p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i + 1/A₀ =
        ((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i := by rw [hA₀_def]; ring
    rw [he]
    exact ⟨by gcongr; linarith, le_rfl⟩
  have hblockX : ∀ t ∈ Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i)
      (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i),
      t ∈ Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T (p.lev (atl.Χ a)))
        (((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T (p.lev (atl.Χ a))) := by
    intro t ht; rwa [hlevX]
  have hUbound : ∀ l : Fin 2, |p.velocity (atl.Χ a) l - atl.u₂ a l| ≤ 2*(P^2+p.κ^2) := by
    intro l
    have h := abs_velocity_sub_le hdetQ₂ (path_det_ne hpath (atl.Χ a)) (q := 1/A₀)
      (by positivity) (y z₀.1 _) (y z₀.1 _)
      (atlas_line_chart hat a hl₀ hblock0) (atlas_line_chart hat a hl₀ hblock1)
      (path_line_chart hpath (atl.Χ a) hl₀X (hblockX _ hblock0))
      (path_line_chart hpath (atl.Χ a) hl₀X (hblockX _ hblock1)) l
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hs2 : absSum (atl.Q₂ a) * P ≤ P / A₀ * P :=
      mul_le_mul_of_nonneg_right hsQ₂ (Real.rpow_nonneg hN0.le _)
    have hs3 : absSum (p.frame (atl.Χ a)) * p.κ ≤ p.κ / A₀ * p.κ :=
      mul_le_mul_of_nonneg_right hsQ hκ0.le
    have he : 2*(P^2+p.κ^2)*(1/A₀) = 2*(P/A₀*P + p.κ/A₀*p.κ) := by field_simp
    rw [he]
    linarith
  have hclockP : P^3 ≤ m₂ * (Dg : ℝ) := by
    have hD' : d.N k^(atl.β*d.L+|p.nw atl.i|+4*α) ≤ (Dg : ℝ) := by
      have h := hdeep
      rw [hpowDg] at h
      exact le_of_mul_le_mul_left (by linarith) hA₀ |>.trans_eq rfl
    have hexp : P^3 ≤ m₂ * d.N k^(atl.β*d.L+|p.nw atl.i|+4*α) := by
      rw [hP_def, hm₂_def, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
      apply Real.rpow_le_rpow_of_exponent_le hN
      push_cast
      linarith [le_abs_self (p.nw atl.i)]
    exact hexp.trans (mul_le_mul_of_nonneg_left hD' hm₂.le)
  have hεM : ∀ k' : Fin 2, (|(chartFrameM (atl.Q₂ a) ((4 * p.κ) • p.frame (atl.Χ a))) k' 0| +
      |(chartFrameM (atl.Q₂ a) ((4 * p.κ) • p.frame (atl.Χ a))) k' 1| +
      |chartFrameW (originalClockLength p (atl.Χ a)) (atl.Q₂ a) (p.velocity (atl.Χ a))
        (atl.u₂ a) k'|) / Dg ≤ 24 := by
    intro k'
    have hq : originalClockLength p (atl.Χ a) = 1 / A₀ := by
      change ((2 : ℝ)^p.T (p.lev (atl.Χ a)))⁻¹ = _
      rw [hlevX, hA₀_def, one_div]
    rw [hq]
    exact chartFrame_rows_le_24 hκ0.le hκα hA₀ hm₂ hDgpos hsQ₂ hsQ hdetlow hUbound le_rfl hclockP k'
  -- the parent frame determinant
  have hdetP : ((4 * p.κ) • p.frame (atl.Χ a)).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by positivity)) (path_det_ne hpath (atl.Χ a))
  have hdetPlow : 16*p.κ^2*d.N k^(-(p.nw atl.i+δ₀*d.L)) * ((2 : ℝ)^p.T atl.i)⁻¹^2 ≤
      |((4 * p.κ) • p.frame (atl.Χ a)).det| := by
    rw [Matrix.det_smul, abs_mul, Fintype.card_fin, abs_pow, abs_of_pos (by positivity : (0:ℝ) < 4*p.κ)]
    have h := path_det_lower hpath (atl.Χ a)
    rw [hlevX] at h
    have h4 : (4 : ℝ)^p.T atl.i = ((2 : ℝ)^p.T atl.i)^2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4] at h
    have hT : 0 < ((2 : ℝ)^p.T atl.i)^2 := by positivity
    have h' : d.N k^(-(p.nw atl.i+δ₀*d.L)) * ((2 : ℝ)^p.T atl.i)⁻¹^2 ≤
        |(p.frame (atl.Χ a)).det| := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hT]
      exact h
    calc 16*p.κ^2*d.N k^(-(p.nw atl.i+δ₀*d.L)) * ((2 : ℝ)^p.T atl.i)⁻¹^2
        = (4*p.κ)^2 * (d.N k^(-(p.nw atl.i+δ₀*d.L)) * ((2 : ℝ)^p.T atl.i)⁻¹^2) := by ring
      _ ≤ (4*p.κ)^2 * |(p.frame (atl.Χ a)).det| :=
          mul_le_mul_of_nonneg_left h' (by positivity)
  -- the scalar comparison
  have hgap := hgap_of_real p (p.world (atl.Χ a)) iFine ag τ d₁ loss δ₀ pad (ρ*gain*d.L) Kc θ
    G.Dsignal (2*Cr) G.Uhidden G.E₀ G.A G.base G.mhidden (Fintype.card G.I)
    ((1+2*24)*(2*d.N k^α+2*24)^2) (by positivity)
    (d.incidenceMeasure k (p.world (atl.Χ a)) S0) (thr := thr) (dens := dens)
    (dQ := |(atl.Q₂ a).det|) (Cr := Cr) (X := 16*p.κ^2*d.N k^(-(p.nw atl.i+δ₀*d.L)))
    (qi := ((2 : ℝ)^p.T atl.i)⁻¹) (detP := |((4 * p.κ) • p.frame (atl.Χ a)).det|) Dg
    hN0 hω hthr hdens hdQ hCr (by positivity) hqi
    (by rw [hclock]; change ((2 : ℝ)^p.T (p.lev (atl.Χ a)))⁻¹ = _; rw [hlevX])
    hμ hdetPlow hkey
  -- the return
  exact cd_of_marked_restored_source hd hp hat hB a iFine G code S0 hS0m hS0F
    (fun z hz => original_level_cover hpath hH hiFinem (hS0F hz).2)
    (fun z hz hG => hbad z (hS0sub hz) (hGbad hG)) (fun z hz => hGclass z (hS0sub hz)) hS0pos
    hdetQ₂ (Real.rpow_nonneg hN0.le _) hdetP
    (fun z hz => by
      have hinc := atlas_incidence hat a (hS0F hz).1
      refine ⟨atlas_A₂_sub hat a hinc.2.1, ?_, atlas_line_chart hat a hinc.2.1 hinc.2.2⟩
      change z.2 ∈ Icc ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T (p.lev (atl.Χ a)))
        ((p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T (p.lev (atl.Χ a)) + ((2 : ℝ)^p.T (p.lev (atl.Χ a)))⁻¹)
      rw [hlevX]
      have he : (p.bin (atl.Χ a) : ℝ)/(2 : ℝ)^p.T atl.i + ((2 : ℝ)^p.T atl.i)⁻¹ =
          ((p.bin (atl.Χ a) : ℝ)+1)/(2 : ℝ)^p.T atl.i := by ring
      rw [he]
      exact hinc.2.2)
    hvel A' hA'm hS0A' test hdeg (fun e => (hcoefT e).trans hformat) hCr hw hwhole hreg
    (fun z hz => by
      have hinc := atlas_incidence hat a (hS0F hz).1
      have hwz := (hwhole z.1 (hS0A' z hz) z.2 hinc.2.2).1
      refine ⟨?_, ?_⟩
      · calc |eval (point z.1 z.2) test| = |eval (xp z.1 z.2) test| := rfl
          _ ≤ Cr*width := hwz
          _ ≤ Cr*(2*delta (d.N k) (p.r iFine+ag*d.L)) := mul_le_mul_of_nonneg_left hwidthHi hCr.le
          _ = 2*Cr*delta (d.N k) (p.r iFine+ag*d.L) := by ring
      · calc d.B k (p.world (atl.Χ a))/(2*Cr) ≤ d.B k (p.world (atl.Χ a))/Cr :=
            div_le_div_of_nonneg_left (hB _).le hCr (by linarith)
          _ ≤ _ := hreg z hz)
    (by positivity) (le_of_lt hiFine) hiFinem hrjL hgain hag hroom hwidthLo hwidthHi
    hττ (by linarith) hd₁ hd₁1 hτ hlinear hq hqL hloss hpad hround Dg hDg1 hclock
    (by
      calc 1 / (Dg : ℝ) ≤ 1 := by rw [div_le_one hDgpos]; exact_mod_cast hDg1
        _ ≤ 24 := by norm_num)
    hεM hK hθ hω hgap

end

end Submission.Obl.k4_profile_adapted_degree_reduction.IncoherentAssembly
