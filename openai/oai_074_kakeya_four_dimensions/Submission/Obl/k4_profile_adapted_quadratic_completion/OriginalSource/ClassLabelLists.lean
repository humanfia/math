import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.HiddenCoreFloor
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.InterceptBounds
import Submission.Lib.K4XInterface.Basic

/-!
# Bounded lists of intercept classes per class-query observation

The class label of an incidence is `(v, interceptCode v width l)`. It is read from the
observation at the class query depth `r_c` up to a bounded list:

* the observation coarsens exactly to depth `r_j` (`gobs_coarsen`), where the original path's own
  lists hold at most `κ` level-`j` packets;
* a deep packet admits at most `N^α` atlas fragments (`originalMenus`);
* for a fragment `v`, the own intercept of a line through the observation lies within
  `Δ = E_fit + N^α δ_c` of the class equation at the observation's bin center. This uses the
  atlas whole-block fit and the chart bounds on assigned lines. So the code lies in a window of
  `2 Δ / width + 2` integers.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4XInterface (gobs_coarsen coarsenObs depthIdx)

noncomputable section

/-- The bin center of an observation, as a point of `ℝ⁴`. -/
def observationCenter (B δ : ℝ) (o : Observation) : Fin 4 → ℝ :=
  ![o.1 0, o.1 1, o.1 2, ((o.2 : ℝ) + 1 / 2) * δ / B]

/-- The window of codes compatible with a value `c` up to `Δ`. -/
def codeWindow (width Δ c : ℝ) : Finset ℤ :=
  Finset.Icc ⌊(c - Δ) / width⌋ ⌊(c + Δ) / width⌋

theorem mem_codeWindow {width Δ c y : ℝ} (hw : 0 < width) (hy : |y - c| ≤ Δ) :
    ⌊y / width⌋ ∈ codeWindow width Δ c := by
  rw [abs_le] at hy
  refine Finset.mem_Icc.mpr ⟨Int.floor_mono ?_, Int.floor_mono ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) hw.le
  · exact div_le_div_of_nonneg_right (by linarith) hw.le

theorem card_codeWindow_le {width Δ c : ℝ} (hw : 0 < width) (hΔ : 0 ≤ Δ) :
    ((codeWindow width Δ c).card : ℝ) ≤ 2 * Δ / width + 2 := by
  rw [codeWindow, Int.card_Icc]
  have h1 := Int.floor_le ((c + Δ) / width)
  have h2 := Int.lt_floor_add_one ((c - Δ) / width)
  have hsub : (c + Δ) / width - (c - Δ) / width = 2 * Δ / width := by field_simp; ring
  set n := ⌊(c + Δ) / width⌋ + 1 - ⌊(c - Δ) / width⌋ with hn
  have hcast : ((n.toNat : ℕ) : ℝ) = ((max n 0 : ℤ) : ℝ) := by
    rw [← Int.toNat_eq_max, Int.cast_natCast]
  rw [hcast, Int.cast_max, Int.cast_zero]
  apply max_le
  · rw [hn]; push_cast; linarith
  · have : 0 ≤ 2 * Δ / width := by positivity
    linarith

/-- The incidence's point agrees with the bin center in the base coordinates and is within
half a bin in the hidden coordinate. -/
theorem point_near_observationCenter {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (z : Incidence) :
    (∀ i : Fin 3, point z.1 z.2 i.castSucc = observationCenter B δ (observation B δ z) i.castSucc) ∧
      |point z.1 z.2 3 - observationCenter B δ (observation B δ z) 3| ≤ δ / (2 * B) := by
  constructor
  · intro i
    fin_cases i <;> simp [observationCenter, observation,
      Submission.Obl.k4_quadratic_finite_greedy_cover.obs, point,
      Submission.Obl.k4_quadratic_finite_greedy_cover.x]
  · set x3 := point z.1 z.2 3 with hx3
    have hbin : (observation B δ z).2 = ⌊B * x3 / δ⌋ := by
      simp [observation, Submission.Obl.k4_quadratic_finite_greedy_cover.obs, hx3, point]
    have hc : observationCenter B δ (observation B δ z) 3 = ((⌊B * x3 / δ⌋ : ℝ) + 1 / 2) * δ / B := by
      simp [observationCenter, hbin]
    rw [hc]
    set y := B * x3 / δ with hy
    have h1 := Int.floor_le y
    have h2 := Int.lt_floor_add_one y
    have hkey : x3 - ((⌊y⌋ : ℝ) + 1 / 2) * δ / B = (y - ⌊y⌋ - 1 / 2) * (δ / B) := by
      rw [hy]; field_simp; ring
    rw [hkey, abs_mul, abs_of_pos (div_pos hδ hB)]
    have hy' : |y - ⌊y⌋ - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |y - ⌊y⌋ - 1 / 2| * (δ / B) ≤ 1 / 2 * (δ / B) :=
          mul_le_mul_of_nonneg_right hy' (div_pos hδ hB).le
      _ = δ / (2 * B) := by field_simp

/-- A quadratic changes by at most `|∂₃Q(x)| h + |∂₃∂₃Q| h² / 2` along a hidden step `h`. -/
theorem quadratic_hidden_step (Q : Poly) (hQ : Q.totalDegree ≤ 2) (x c : Fin 4 → ℝ)
    (hbase : ∀ i : Fin 3, x i.castSucc = c i.castSucc) {h : ℝ} (hh : |c 3 - x 3| ≤ h) :
    |eval c Q - eval x Q| ≤ |eval x (pderiv 3 Q)| * h +
      |eval x (pderiv 3 (pderiv 3 Q))| * h ^ 2 / 2 := by
  have hupd : c = Function.update x 3 (x 3 + (c 3 - x 3)) := by
    funext i
    by_cases hi : i = 3
    · subst hi; simp
    · rw [Function.update_of_ne hi]
      have : ∃ k : Fin 3, i = k.castSucc := ⟨⟨i.val, by omega⟩, by ext; simp⟩
      obtain ⟨k, rfl⟩ := this
      exact (hbase k).symm
  rw [hupd, Submission.Lib.K4HiddenQuadratic.eval_update_add Q hQ x 3 (c 3 - x 3)]
  have hs := abs_nonneg (c 3 - x 3)
  have hsq : (c 3 - x 3) ^ 2 ≤ h ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ hs hh 2
  calc |eval x Q + (c 3 - x 3) * eval x (pderiv 3 Q) +
        (c 3 - x 3) ^ 2 / 2 * eval x (pderiv 3 (pderiv 3 Q)) - eval x Q|
      = |(c 3 - x 3) * eval x (pderiv 3 Q) +
          (c 3 - x 3) ^ 2 / 2 * eval x (pderiv 3 (pderiv 3 Q))| := by ring_nf
    _ ≤ |(c 3 - x 3) * eval x (pderiv 3 Q)| +
          |(c 3 - x 3) ^ 2 / 2 * eval x (pderiv 3 (pderiv 3 Q))| := abs_add_le _ _
    _ = |c 3 - x 3| * |eval x (pderiv 3 Q)| +
          (c 3 - x 3) ^ 2 / 2 * |eval x (pderiv 3 (pderiv 3 Q))| := by
        simp only [abs_mul, abs_div, abs_pow, sq_abs, abs_two]
    _ ≤ h * |eval x (pderiv 3 Q)| + h ^ 2 / 2 * |eval x (pderiv 3 (pderiv 3 Q))| := by
        gcongr
    _ = _ := by ring

/-- The class equation evaluates to the own-intercept residual. -/
theorem eval_rulingResidual {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (v : Fin a.n)
    (x : Fin 4 → ℝ) :
    eval x (a.rulingResidual v) =
      eval x (p.test (a.original v)) - eval (fun j : Fin 3 => x j.castSucc) (a.potential v) := by
  simp [AtlasData.rulingResidual, residualTest,
    Submission.Lib.K4ContactNormalization.baseCalibratedTest, eval_rename]
  rfl

section Atlas

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include ha in
/-- **The own intercept is read from the class-query observation.** For a counted event of a
fragment, the own intercept lies within `E_fit + N^α δ_c` of the class equation at the bin center
of the event's class-query observation. Hence its code lies in that observation's code window. -/
theorem AtlasData.Valid.interceptCode_mem_codeWindow (hNk : 1 ≤ Nk) (hα : 0 ≤ α)
    (v : Fin a.n) (hB : 0 < B (p.world (a.original v))) {δc : ℝ} (hδc : 0 < δc)
    (hδc4 : δc ≤ 4 * delta Nk (p.r a.level)) {width : ℝ} (hw : 0 < width)
    (z : Incidence) (hz : z ∈ a.counted v) :
    a.interceptCode v width z.1 ∈ codeWindow width
      (Nk ^ α * delta Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) +
        Nk ^ α * δc)
      (eval (observationCenter (B (p.world (a.original v))) δc
        (observation (B (p.world (a.original v))) δc z)) (a.rulingResidual v)) := by
  set Bw := B (p.world (a.original v)) with hBw
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  have hRdeg : (p.test (a.original v)).totalDegree ≤ 2 := hc.2.2.2.2.1
  have hcnt := hc.2.2.2.2.2.2.2.2.2.2.1 z hz
  have hasg := (hc.2.2.2.2.2.2.2.2.2.1 z.1 hcnt.2.1).2.2 z.2 hcnt.2.2.1
  have hfit := hv.2.2.2.2.2.2.2.2 z.1 hcnt.2.1 z.2 hcnt.2.2.1
  have hNα : 1 ≤ Nk ^ α := Real.one_le_rpow hNk hα
  have hδi : 0 < delta Nk (p.r a.level) := Submission.Lib.K4XInterface.gδ_pos _ _
  set x := point z.1 z.2 with hx
  set cpt := observationCenter Bw δc (observation Bw δc z) with hcpt
  obtain ⟨hbase, hhid⟩ := point_near_observationCenter hB hδc z
  have hQdeg : (a.rulingResidual v).totalDegree ≤ 2 :=
    residualTest_degree hRdeg hv.2.2.2.2.2.2.1 0
  have hstep := quadratic_hidden_step (a.rulingResidual v) hQdeg x cpt hbase
    (h := δc / (2 * Bw)) (by rw [abs_sub_comm]; exact hhid)
  rw [pderiv_rulingResidual] at hstep
  have hd1 : |eval x (pderiv 3 (p.test (a.original v)))| ≤ Nk ^ α * Bw := hasg.2.2.1
  have hd2 : |eval x (pderiv 3 (pderiv 3 (p.test (a.original v))))| ≤
      Nk ^ α * Bw ^ 2 / delta Nk (p.r a.level) := hasg.2.2.2
  have hcenter : |eval cpt (a.rulingResidual v) - eval x (a.rulingResidual v)| ≤ Nk ^ α * δc := by
    refine hstep.trans ?_
    have h1 : |eval x (pderiv 3 (p.test (a.original v)))| * (δc / (2 * Bw)) ≤
        Nk ^ α * δc / 2 := by
      calc _ ≤ Nk ^ α * Bw * (δc / (2 * Bw)) :=
            mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ = Nk ^ α * δc / 2 := by field_simp
    have h2 : |eval x (pderiv 3 (pderiv 3 (p.test (a.original v))))| * (δc / (2 * Bw)) ^ 2 / 2 ≤
        Nk ^ α * δc / 2 := by
      calc _ ≤ Nk ^ α * Bw ^ 2 / delta Nk (p.r a.level) * (δc / (2 * Bw)) ^ 2 / 2 := by
            gcongr
        _ = Nk ^ α * δc * (δc / (8 * delta Nk (p.r a.level))) := by field_simp; ring
        _ ≤ Nk ^ α * δc * (1 / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_iff₀ (by positivity)]; linarith
        _ = Nk ^ α * δc / 2 := by ring
    linarith
  have hown : |a.ownIntercept v z.1 - eval x (a.rulingResidual v)| ≤
      Nk ^ α * delta Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) := by
    have hdef : a.ownIntercept v z.1 =
        eval (point z.1 ((p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level))
          (p.test (a.original v)) -
        eval (fun j : Fin 3 =>
          point z.1 ((p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level) j.castSucc)
          (a.potential v) := rfl
    rw [eval_rulingResidual, hdef, abs_sub_comm]
    exact hfit
  apply mem_codeWindow hw
  calc |a.ownIntercept v z.1 - eval cpt (a.rulingResidual v)|
      ≤ |a.ownIntercept v z.1 - eval x (a.rulingResidual v)| +
          |eval x (a.rulingResidual v) - eval cpt (a.rulingResidual v)| := abs_sub_le _ _ _
    _ ≤ _ := by rw [abs_sub_comm (eval x _)]; exact add_le_add hown hcenter

end Atlas

/-- The bounded list of intercept classes compatible with a class-query observation. -/
def classLabelList {W : ℕ} (p : OriginalPath W) (a : AtlasData p) (Nk L α : ℝ) (j n : ℕ)
    (Bw δc width Δ : ℝ) (w : Fin W) (o : Observation) : Finset (Fin a.n × ℤ) := by
  classical
  exact (p.lists j w (coarsenObs n o)).biUnion (fun b => (a.originalMenus Nk L α b).biUnion
    (fun v => (codeWindow width Δ (eval (observationCenter Bw δc o) (a.rulingResidual v))).image
      (fun g => (v, g))))

theorem card_classLabelList_le {W : ℕ} (p : OriginalPath W) (a : AtlasData p) {Nk L α : ℝ}
    (j n : ℕ) (Bw δc : ℝ) {width Δ : ℝ} (hw : 0 < width) (hΔ : 0 ≤ Δ) (w : Fin W)
    (o : Observation) {κ M : ℝ} (hκ : ((p.lists j w (coarsenObs n o)).card : ℝ) ≤ κ)
    (hM : ∀ b, ((a.originalMenus Nk L α b).card : ℝ) ≤ M) (hM0 : 0 ≤ M) :
    ((classLabelList p a Nk L α j n Bw δc width Δ w o).card : ℝ) ≤
      κ * M * (2 * Δ / width + 2) := by
  classical
  unfold classLabelList
  have hwin : ∀ v : Fin a.n, ((codeWindow width Δ
      (eval (observationCenter Bw δc o) (a.rulingResidual v))).image
        (fun g => (v, g))).card ≤ 2 * Δ / width + 2 := fun v =>
    (Nat.cast_le.mpr Finset.card_image_le).trans (card_codeWindow_le hw hΔ)
  have hb : ∀ b, (((a.originalMenus Nk L α b).biUnion (fun v => (codeWindow width Δ
      (eval (observationCenter Bw δc o) (a.rulingResidual v))).image
        (fun g => (v, g)))).card : ℝ) ≤ M * (2 * Δ / width + 2) := by
    intro b
    calc _ ≤ (∑ v ∈ a.originalMenus Nk L α b, ((codeWindow width Δ
          (eval (observationCenter Bw δc o) (a.rulingResidual v))).image
            (fun g => (v, g))).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ v ∈ a.originalMenus Nk L α b, (2 * Δ / width + 2) := Finset.sum_le_sum fun v _ => hwin v
      _ = (a.originalMenus Nk L α b).card * (2 * Δ / width + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ M * (2 * Δ / width + 2) := by gcongr; exact hM b
  calc _ ≤ (∑ b ∈ p.lists j w (coarsenObs n o), (((a.originalMenus Nk L α b).biUnion
        (fun v => (codeWindow width Δ (eval (observationCenter Bw δc o)
          (a.rulingResidual v))).image (fun g => (v, g)))).card : ℝ)) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ b ∈ p.lists j w (coarsenObs n o), M * (2 * Δ / width + 2) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = (p.lists j w (coarsenObs n o)).card * (M * (2 * Δ / width + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ κ * (M * (2 * Δ / width + 2)) := by
        gcongr
    _ = κ * M * (2 * Δ / width + 2) := by ring

section Membership

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- **Every counted event is listed at its class-query observation.** -/
theorem mem_classLabelList (hNk : 1 ≤ Nk) (hα : 0 ≤ α) (v : Fin a.n) (b : Fin p.C)
    {rc : ℝ} (hrc : p.r (p.lev b) ≤ rc) (hw : p.world (a.original v) = p.world b)
    (hdeep : a.deep Nk L α b) (hB : 0 < B (p.world b))
    (hδc4 : delta Nk rc ≤ 4 * delta Nk (p.r a.level)) {width : ℝ} (hwid : 0 < width)
    (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b) :
    (v, a.interceptCode v width z.1) ∈ classLabelList p a Nk L α (p.lev b)
      (depthIdx Nk rc - depthIdx Nk (p.r (p.lev b))) (B (p.world b)) (delta Nk rc) width
      (Nk ^ α * delta Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) / Real.log Nk)) +
        Nk ^ α * delta Nk rc)
      (p.world b) (observation (B (p.world b)) (delta Nk rc) z) := by
  classical
  have hr0 : 0 ≤ p.r (p.lev b) := (hp.level_bounds (p.lev b) (hp.label_level b)).2.1.le
  have hknown := hp.known b z hzb
  rw [gobs_coarsen hNk hr0 hrc] at hknown
  unfold classLabelList
  refine Finset.mem_biUnion.mpr ⟨b, hknown, Finset.mem_biUnion.mpr ⟨v, ?_, ?_⟩⟩
  · simp only [AtlasData.originalMenus, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hdeep, hw, z, hzv, hzb⟩
  · apply Finset.mem_image.mpr
    refine ⟨a.interceptCode v width z.1, ?_, rfl⟩
    have h := ha.interceptCode_mem_codeWindow hNk hα v (hw ▸ hB) (δc := delta Nk rc)
      (Submission.Lib.K4XInterface.gδ_pos _ _) hδc4 hwid z hzv
    rw [hw] at h
    exact h

end Membership

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
