import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeCommonWindow
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.RulingTangents
import Submission.Obl.k4_physical_parent_potential_candidates.Analytic.RobustTests
import Submission.Lib.K4ContactNormalization.HomogeneousCorrection
import Submission.Lib.K4HiddenQuadratic

/-!
# Same-sign hidden floors of the class equation on refined native cores

The common class window (`NativeCommonWindow.native_core_class_window`) needs, on a native core,
a floor and one sign for the class equation's hidden derivative on the original packet's sheet.

* At actual counted events of a fragment and a deep low-curvature packet, the fragment's hidden
  derivative at the packet's corrected root keeps the atlas floor and ceiling up to a factor two
  (`actual_class_hidden_root_bounds`). The deep band only has to be narrower than the atlas band by
  `4 N^(2 alpha) kappa^2`.
* The hidden signal on the sheet is algebraic, so the GIVEN dense-jet bound turns its ceiling on a set
  of base volume `A⁻¹` into a gradient bound. The volume comes from the pair's full-reference floor and
  the inherited packet cap. Hence the floor and sign persist on refined cores of relative radius `s`
  with `A ^ J * (2 N^alpha) * (2 s) <= 1 / (4 N^alpha)` (`refined_core_hidden_floor`).
* Every source event lies in the refined core of its grid label `gridLabel t` (the paired-sheet
  ball-net grid), a finite menu fixed before any intercept class (`ae_refined_core_hidden_floor`).
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set Metric MvPolynomial
open Submission.Obl.k4_paired_sheet_discrepancy_matching.Pairing
open Submission.Obl.k4_quadratic_atlas_normalization

noncomputable section

/-- An algebraic function is differentiable on the closed ball of radius two. -/
theorem algebraic_differentiableAt {D : ℕ} {g : Base → ℝ} (hext : AlgebraicExtension D g)
    {x : Base} (hx : x ∈ closedBall (0 : Base) 2) : DifferentiableAt ℝ g x := by
  have hex : Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension D g :=
    hext
  have hball : x ∈ ball (0 : Base) 4 := closedBall_subset_ball (by norm_num : (2 : ℝ) < 4) hx
  exact (hex.contDiffOn.differentiableOn (by simp)).differentiableAt
    (isOpen_ball.mem_nhds hball)

/-- **Dense-jet norming of the gradient.** An algebraic function bounded by `hi` on a set of
volume at least `A⁻¹` in the unit ball has gradient at most `A ^ J * hi` on the ball of
radius two. -/
theorem algebraic_fderiv_norm_le {D J : ℕ} (hjet : JetBound D J) {g : Base → ℝ}
    (hext : AlgebraicExtension D g) {A hi : ℝ} (hA : 2 ≤ A) (hhi : 0 ≤ hi)
    {E : Set Base} (hE : MeasurableSet E) (hsub : E ⊆ closedBall (0 : Base) 1)
    (hvol : ENNReal.ofReal A⁻¹ ≤ volume E) (hbound : ∀ x ∈ E, |g x| ≤ hi)
    {x : Base} (hx : x ∈ closedBall (0 : Base) 2) :
    ‖fderiv ℝ g x‖ ≤ A ^ J * hi := by
  have hh := (hjet A hA g hext).1 E hi hE hsub hvol hhi hbound 1 (by norm_num) x hx
  rwa [norm_iteratedFDeriv_one] at hh

/-- **Floor and sign propagate.** If an algebraic function is bounded by `hi` on a set of
volume `A⁻¹`, then near any point of the radius-two ball where it is at least `lo` in size,
within distance `ρ` with `A ^ J * hi * ρ ≤ lo / 2`, it keeps half the floor and its sign. -/
theorem algebraic_floor_sign_near {D J : ℕ} (hjet : JetBound D J) {g : Base → ℝ}
    (hext : AlgebraicExtension D g) {A lo hi ρ : ℝ} (hA : 2 ≤ A) (hhi : 0 ≤ hi)
    {E : Set Base} (hE : MeasurableSet E) (hsub : E ⊆ closedBall (0 : Base) 1)
    (hvol : ENNReal.ofReal A⁻¹ ≤ volume E) (hbound : ∀ x ∈ E, |g x| ≤ hi)
    (hρ : A ^ J * hi * ρ ≤ lo / 2)
    {x₀ : Base} (hx₀ : x₀ ∈ closedBall (0 : Base) 2) (hlo : lo ≤ |g x₀|)
    {x : Base} (hx : x ∈ closedBall (0 : Base) 2) (hdist : ‖x - x₀‖ ≤ ρ) :
    lo / 2 ≤ |g x| ∧ (0 ≤ g x ↔ 0 ≤ g x₀) := by
  have hC : 0 ≤ A ^ J * hi := mul_nonneg (pow_nonneg (by linarith) _) hhi
  have hmv : ‖g x - g x₀‖ ≤ A ^ J * hi * ‖x - x₀‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => algebraic_differentiableAt hext hy)
      (fun y hy => algebraic_fderiv_norm_le hjet hext hA hhi hE hsub hvol hbound hy)
      (convex_closedBall (0 : Base) 2) hx₀ hx
  have hdiff : |g x - g x₀| ≤ lo / 2 := by
    rw [← Real.norm_eq_abs]
    exact hmv.trans ((mul_le_mul_of_nonneg_left hdist hC).trans hρ)
  have hlo0 : 0 ≤ lo := by
    have hρnn : 0 ≤ ρ := (norm_nonneg _).trans hdist
    nlinarith [mul_nonneg hC hρnn]
  rw [abs_le] at hdiff
  constructor
  · rcases le_total 0 (g x₀) with h0 | h0
    · rw [abs_of_nonneg h0] at hlo
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [abs_of_nonpos h0] at hlo
      rw [abs_of_nonpos (by linarith)]
      linarith
  · rcases le_total 0 (g x₀) with h0 | h0
    · rw [abs_of_nonneg h0] at hlo
      exact ⟨fun _ => h0, fun _ => by linarith⟩
    · rw [abs_of_nonpos h0] at hlo
      constructor
      · intro h; linarith
      · intro h
        have : g x₀ = 0 := le_antisymm h0 h
        rw [this] at hlo
        have hlo' : lo = 0 := le_antisymm (by simpa using hlo) hlo0
        subst hlo'
        linarith


/-- A smaller core inside a safe core is safe. -/
theorem discPosOn_refine {Q : Poly} {c : Base} {r : ℝ} (hr : 0 < r)
    (hpos : DiscPosOn Q c (2 * r)) {y : Base} (hy : y ∈ closedBall (0 : Base) (3 / 2))
    {s : ℝ} (hs1 : s ≤ 1 / 4) :
    DiscPosOn Q (c + (4 * r) • y) (2 * (r * s)) := by
  intro ζ hζ
  apply hpos
  have hy' : ‖y‖ ≤ 3 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hemb : emb (c + (4 * r) • y) = emb c + emb ((4 * r) • y) := by
    ext i; simp [emb]
  have hnorm : ‖emb ((4 * r) • y)‖ ≤ 6 * r := by
    rw [norm_emb, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith
  rw [mem_ball] at hζ ⊢
  rw [hemb] at hζ
  calc dist ζ (emb c) ≤ dist ζ (emb c + emb ((4 * r) • y)) +
        dist (emb c + emb ((4 * r) • y)) (emb c) := dist_triangle _ _ _
    _ < 8 * (2 * (r * s)) + 6 * r := by
        apply add_lt_add_of_lt_of_le hζ
        rw [dist_eq_norm, add_sub_cancel_left]
        exact hnorm
    _ ≤ 8 * (2 * r) := by nlinarith

/-- The native signal on a refined core is the parent core's signal at the rescaled point. -/
theorem quarterNativeSignal_refine {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (B σ : ℝ) (F : Poly) (c : Base) (r : ℝ) (y : Base) (s : ℝ) (x : Base) :
    quarterNativeSignal p b B σ F (c + (4 * r) • y) (r * s) x =
      quarterNativeSignal p b B σ F c r (y + s • x) := by
  unfold quarterNativeSignal
  congr 1
  rw [smul_add, smul_smul, add_assoc]
  congr 2
  ring_nf

/-- **Refined-core hidden floor.** On a safe core, suppose the class hidden signal
(divided by `lam > 0`) is at most `hi` in size on a base set of volume `A⁻¹`. Then every refined
core of relative radius `s`, with `A ^ J * hi * (2 s) ≤ lo / 2`, that contains a point where the
signal is at least `lo` in size is still safe, keeps half the floor and keeps one sign. -/
theorem refined_core_hidden_floor {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (hQ : (p.test b).totalDegree ≤ 2) (B : ℝ) (c : Base) {r σ : ℝ} (hr : 0 < r)
    (hσ : σ ^ 2 = 1) (hpos : DiscPosOn (unitNativeTest p b B (p.test b)) c (2 * r))
    (P : Poly) (hP : P.totalDegree ≤ 2) {lam : ℝ} (hlam : 0 < lam)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    {A lo hi s : ℝ} (hA : 2 ≤ A) (hhi : 0 ≤ hi)
    {E : Set Base} (hE : MeasurableSet E) (hsub : E ⊆ closedBall (0 : Base) 1)
    (hvol : ENNReal.ofReal A⁻¹ ≤ volume E)
    (hbound : ∀ x ∈ E, |quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x / lam| ≤ hi)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) (hs : A ^ J * hi * (2 * s) ≤ lo / 2)
    {y : Base} (hy : y ∈ closedBall (0 : Base) (3 / 2))
    {x₀ : Base} (hx₀ : x₀ ∈ closedBall (0 : Base) 1) (hx₀y : ‖x₀ - y‖ ≤ s)
    (hlo : lo ≤ |quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x₀ / lam|) :
    DiscPosOn (unitNativeTest p b B (p.test b)) (c + (4 * r) • y) (2 * (r * s)) ∧
    ∀ x ∈ closedBall (0 : Base) 1,
      lam * (lo / 2) ≤
          |quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) (c + (4 * r) • y) (r * s) x| ∧
        decide (0 ≤ quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P)
            (c + (4 * r) • y) (r * s) x) =
          decide (0 ≤ quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x₀) := by
  refine ⟨discPosOn_refine hr hpos hy hs1, fun x hx => ?_⟩
  have hdeg : (pderiv (3 : Fin 4) P).totalDegree ≤ 2 :=
    (Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred P 3).trans (by omega)
  have hext0 := (quarterNativeSignal_first_extensions p b hQ B c hr hσ hpos
    (pderiv (3 : Fin 4) P) hdeg lam hlam.ne').1
  have hext : AlgebraicExtension D
      (fun x => quarterNativeSignal p b B σ (pderiv (3 : Fin 4) P) c r x / lam) :=
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension.mono_degree
      hD hext0
  have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hy' : ‖y‖ ≤ 3 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hpt : y + s • x ∈ closedBall (0 : Base) 2 := by
    rw [mem_closedBall, dist_zero_right]
    calc ‖y + s • x‖ ≤ ‖y‖ + ‖s • x‖ := norm_add_le _ _
      _ = ‖y‖ + s * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      _ ≤ 3 / 2 + (1 / 4) * 1 := by gcongr
      _ ≤ 2 := by norm_num
  have hdist : ‖(y + s • x) - x₀‖ ≤ 2 * s := by
    calc ‖(y + s • x) - x₀‖ = ‖(y - x₀) + s • x‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖s • x‖ := norm_add_le _ _
      _ ≤ s + s * 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0, norm_sub_rev]
          gcongr
      _ = 2 * s := by ring
  have hx₀2 : x₀ ∈ closedBall (0 : Base) 2 := closedBall_subset_closedBall (by norm_num) hx₀
  obtain ⟨hfl, hsg⟩ := algebraic_floor_sign_near hjet hext hA hhi hE hsub hvol hbound hs hx₀2
    hlo hpt hdist
  rw [quarterNativeSignal_refine]
  refine ⟨?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_left hfl hlam.le
    rw [abs_div, abs_of_pos hlam, mul_div_cancel₀ _ hlam.ne'] at h
    exact h
  · simp only [div_nonneg_iff, hlam.le, not_le.mpr hlam, and_true, and_false, or_false]
      at hsg
    simp only [decide_eq_decide]
    exact hsg


/-- The class residual has the hidden derivative of its original fragment test. -/
theorem pderiv_rulingResidual {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (v : Fin a.n) :
    pderiv (3 : Fin 4) (a.rulingResidual v) = pderiv 3 (p.test (a.original v)) := by
  unfold AtlasData.rulingResidual residualTest
  exact Submission.Lib.K4ContactNormalization.pderiv_baseCalibratedTest _ _

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- On the canonical native sheet of a low-curvature original packet, every polynomial is
read at the incidence's corrected root. -/
theorem actual_low_curvature_sheet_eval (b : Fin p.C) (hB : 0 < B (p.world b))
    (z : Incidence) (hz : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b)))) (F : Poly) :
    nativeSheetSignal p b (B (p.world b))
        (nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2)) F
        (unitBasePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) z) =
      eval (nativeRootPoint (p.test b) (point z.1 z.2)) F := by
  have hsheet := actual_low_curvature_root_sheet hp b hB z hz hsmall
  unfold nativeSheetSignal unitBasePoint
  rw [hsheet, Complex.ofReal_re]
  change eval (Fin.snoc (originalUnitBaseEncoding p b (hp.chart b).1
      (zero_lt_one.trans_le hp.one_le_slack) (basePoint z))
      (nativeRootPoint (p.test b) (point z.1 z.2) 3)) (unitNativeTest p b 1 F) = _
  rw [eval_unitNativeTest_at_original, inv_one, one_mul]
  have hupd : Function.update (point z.1 z.2) 3
      (nativeRootPoint (p.test b) (point z.1 z.2) 3) =
      nativeRootPoint (p.test b) (point z.1 z.2) := by simp [nativeRootPoint]
  rw [hupd]

variable {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
/-- **Root transfer of the class hidden derivative.** At an actual counted event of a
fragment and a deep low-curvature packet, the fragment's hidden derivative at the packet's
corrected root keeps the atlas floor and ceiling up to a factor two, once the deep band is
narrower than the atlas band by `4 N^(2 alpha) kappa^2`. -/
theorem actual_class_hidden_root_bounds (hNk : 1 ≤ Nk) (hα : 0 ≤ α)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b)) (z : Incidence) (hzv : z ∈ a.counted v) (hzb : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 4 * (Nk ^ α) ^ 2 * p.κ ^ 2 * delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level)) :
    B (p.world b) / (2 * Nk ^ α) ≤
        |eval (nativeRootPoint (p.test b) (point z.1 z.2)) (pderiv 3 (p.test (a.original v)))| ∧
      |eval (nativeRootPoint (p.test b) (point z.1 z.2)) (pderiv 3 (p.test (a.original v)))| ≤
        2 * Nk ^ α * B (p.world b) := by
  set x := point z.1 z.2 with hx
  set R := p.test (a.original v) with hR
  set Bw := B (p.world b) with hBw
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hNα : 1 ≤ Nk ^ α := Real.one_le_rpow hNk hα
  have hNα0 : 0 < Nk ^ α := zero_lt_one.trans_le hNα
  -- the atlas chart of the fragment
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have hc := hv.2.1
  have hRdeg : R.totalDegree ≤ 2 := hc.2.2.2.2.1
  have hcnt := hc.2.2.2.2.2.2.2.2.2.2.1 z hzv
  have hasg := (hc.2.2.2.2.2.2.2.2.2.1 z.1 hcnt.2.1).2.2 z.2 hcnt.2.2.1
  have hfirst : Bw / Nk ^ α ≤ |eval x (pderiv 3 R)| := by
    have h := hcnt.2.2.2
    rw [hw] at h
    exact h
  have hceil : |eval x (pderiv 3 R)| ≤ Nk ^ α * Bw := by
    have h := hasg.2.2.1
    rw [hw] at h
    exact h
  have hcurv : |eval x (pderiv 3 (pderiv 3 R))| ≤
      Nk ^ α * Bw ^ 2 / delta Nk (p.r a.level) := by
    have h := hasg.2.2.2
    rw [hw] at h
    exact h
  -- the deep packet's root correction
  have hs := hp.counted_support b z hzb
  have hwhole := ((hp.chart b).2.2.2.2.2.2.2.2.2.1 z.1 hs.2.1).2.2 z.2 hs.2.2.1
  have hδj : 0 < delta Nk (p.r (p.lev b)) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hδi : 0 < delta Nk (p.r a.level) := Submission.Lib.K4XInterface.gδ_pos _ _
  have hroot := native_root_correction (p.test b) (hp.chart b).2.2.2.2.1 x
    hB hκ hδj hwhole.2.1 hs.2.2.2 hsmall
  set step := nativeRootPoint (p.test b) x 3 - x 3 with hstep
  have hpt : nativeRootPoint (p.test b) x = Function.update x 3 (x 3 + step) := by
    rw [hstep, add_sub_cancel]
    simp [nativeRootPoint]
  have hstepB : Bw * |step| ≤ 2 * p.κ ^ 2 * delta Nk (p.r (p.lev b)) := by
    have h := hroot.2.2
    rw [← mul_sub, abs_mul, abs_of_pos hB, abs_sub_comm] at h
    exact h
  have htaylor := Submission.Lib.K4HiddenQuadratic.eval_update_add_pderiv R hRdeg x 3 step
  rw [← hpt] at htaylor
  -- the correction term is at most half the atlas floor
  have hcorr : |step * eval x (pderiv 3 (pderiv 3 R))| ≤ Bw / (2 * Nk ^ α) := by
    rw [abs_mul]
    have hstep' : |step| ≤ 2 * p.κ ^ 2 * delta Nk (p.r (p.lev b)) / Bw := by
      rw [le_div_iff₀ hB]; linarith
    calc |step| * |eval x (pderiv 3 (pderiv 3 R))|
        ≤ (2 * p.κ ^ 2 * delta Nk (p.r (p.lev b)) / Bw) *
            (Nk ^ α * Bw ^ 2 / delta Nk (p.r a.level)) :=
          mul_le_mul hstep' hcurv (abs_nonneg _) (by positivity)
      _ = 2 * p.κ ^ 2 * Nk ^ α * Bw * (delta Nk (p.r (p.lev b)) / delta Nk (p.r a.level)) := by
          field_simp
      _ ≤ 2 * p.κ ^ 2 * Nk ^ α * Bw * (1 / (4 * (Nk ^ α) ^ 2 * p.κ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_div_iff₀ hδi (by positivity)]
          linarith
      _ = Bw / (2 * Nk ^ α) := by field_simp; ring
  rw [htaylor]
  have hNB : Bw / (2 * Nk ^ α) ≤ Nk ^ α * Bw := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hB hNα0]
  constructor
  · have h1 : Bw / Nk ^ α - Bw / (2 * Nk ^ α) = Bw / (2 * Nk ^ α) := by field_simp; ring
    have := abs_add_le (eval x (pderiv 3 R) + step * eval x (pderiv 3 (pderiv 3 R)))
      (-(step * eval x (pderiv 3 (pderiv 3 R))))
    rw [add_neg_cancel_right, abs_neg] at this
    linarith
  · have := abs_add_le (eval x (pderiv 3 R)) (step * eval x (pderiv 3 (pderiv 3 R)))
    linarith

end Actual


section Assembly

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp in
/-- The class hidden signal at a source point's core coordinates is the fragment's hidden
derivative at the packet's corrected root. -/
theorem quarter_class_hidden_signal_eq (b : Fin p.C) (hB : 0 < B (p.world b))
    (c : Base) {r : ℝ} (hr : 0 < r) (P : Poly) (z : Incidence) (hz : z ∈ p.counted b)
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b)))) :
    quarterNativeSignal p b (B (p.world b))
        (nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2)) P c r
        (quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z) =
      eval (nativeRootPoint (p.test b) (point z.1 z.2)) P := by
  unfold quarterNativeSignal quarterNativePoint
  rw [nativeCoreCoordinates_inverse c hr.ne']
  exact actual_low_curvature_sheet_eval hp b hB z hz hsmall P

include hp ha in
/-- **Same-sign hidden floor on the refined core of every source event.** Let `μ` be a pair
source on a safe core of a low-curvature deep packet `b`, carried by counted events of the
fragment `v` with root sign `σ`. Assume every measurable base set carrying `μ` has
`θ ≤ F * volume`, where `F * A⁻¹ < θ` (the inherited packet cap against the full reference).
Then almost every event's refined core at grid label `gridLabel t` is safe. On it, the class
hidden signal has size at least `B / (4 N^alpha)` and a fixed sign. -/
theorem ae_refined_core_hidden_floor (hNk : 1 ≤ Nk) (hα : 0 ≤ α)
    (v : Fin a.n) (b : Fin p.C) (hw : p.world (a.original v) = p.world b)
    (hB : 0 < B (p.world b))
    (hsmall : |curvature (p.test b) 3| ≤
      B (p.world b)^2/(8*p.κ^3*delta Nk (p.r (p.lev b))))
    (hgap : 4 * (Nk ^ α) ^ 2 * p.κ ^ 2 * delta Nk (p.r (p.lev b)) ≤ delta Nk (p.r a.level))
    (c : Base) {r σ : ℝ} (hr : 0 < r) (hσ : σ ^ 2 = 1)
    (hpos : DiscPosOn (unitNativeTest p b (B (p.world b)) (p.test b)) c (2 * r))
    (μ : Measure Incidence)
    (hsupp : ∀ᵐ z ∂μ, z ∈ a.counted v ∧ z ∈ p.counted b ∧
      nativeRootSign (p.test b) (B (p.world b)) (point z.1 z.2) = σ ∧
      quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z ∈
        closedBall (0 : Base) 1)
    (F θ : ENNReal)
    (hvol : ∀ V : Set Base, MeasurableSet V →
      (∀ᵐ z ∂μ, quarterNativePoint p b (hp.chart b).1
        (zero_lt_one.trans_le hp.one_le_slack) c r z ∈ V) → θ ≤ F * volume V)
    {A : ℝ} (hA : 2 ≤ A) (hAθ : F * ENNReal.ofReal A⁻¹ < θ)
    {D J : ℕ} (hjet : JetBound D J) (hD : 578 ≤ D)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4)
    (ht : A ^ J * (2 * Nk ^ α) * (2 * t) ≤ 1 / (4 * Nk ^ α)) :
    ∀ᵐ z ∂μ,
      let x₀ := quarterNativePoint p b (hp.chart b).1 (zero_lt_one.trans_le hp.one_le_slack) c r z
      let y := gridCenter t (gridLabel t x₀)
      DiscPosOn (unitNativeTest p b (B (p.world b)) (p.test b)) (c + (4 * r) • y) (2 * (r * t)) ∧
      ∀ x ∈ closedBall (0 : Base) 1,
        B (p.world b) / (4 * Nk ^ α) ≤
            |quarterNativeSignal p b (B (p.world b)) σ (pderiv (3 : Fin 4) (a.rulingResidual v))
              (c + (4 * r) • y) (r * t) x| ∧
          decide (0 ≤ quarterNativeSignal p b (B (p.world b)) σ
              (pderiv (3 : Fin 4) (a.rulingResidual v)) (c + (4 * r) • y) (r * t) x) =
            decide (0 ≤ quarterNativeSignal p b (B (p.world b)) σ
              (pderiv (3 : Fin 4) (a.rulingResidual v)) c r x₀) := by
  set Bw := B (p.world b) with hBw
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hNα : 1 ≤ Nk ^ α := Real.one_le_rpow hNk hα
  have hNα0 : 0 < Nk ^ α := zero_lt_one.trans_le hNα
  have hQ : (p.test b).totalDegree ≤ 2 := (hp.chart b).2.2.2.2.1
  have hRv : (p.test (a.original v)).totalDegree ≤ 2 := (ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.1
  set Z := quarterNativePoint p b (hp.chart b).1 hκ c r with hZ
  set P := a.rulingResidual v with hP
  set g : Base → ℝ := fun x =>
    quarterNativeSignal p b Bw σ (pderiv (3 : Fin 4) P) c r x / Bw with hg
  -- the signal is algebraic
  have hdeg : (pderiv (3 : Fin 4) P).totalDegree ≤ 2 := by
    rw [hP, pderiv_rulingResidual]
    exact (Submission.Lib.K4HiddenQuadratic.totalDegree_pderiv_le_pred _ 3).trans (by omega)
  have hext0 := (quarterNativeSignal_first_extensions p b hQ Bw c hr hσ hpos
    (pderiv (3 : Fin 4) P) hdeg Bw hB.ne').1
  have hext : AlgebraicExtension D g :=
    Submission.Obl.k4_physical_parent_potential_candidates.Analytic.HasRealExtension.mono_degree
      hD hext0
  -- pointwise bounds at source events
  have hsrc : ∀ᵐ z ∂μ, Z z ∈ closedBall (0 : Base) 1 ∧
      1 / (2 * Nk ^ α) ≤ |g (Z z)| ∧ |g (Z z)| ≤ 2 * Nk ^ α := by
    filter_upwards [hsupp] with z hz
    obtain ⟨hzv, hzb, hsign, hzc⟩ := hz
    have heq := quarter_class_hidden_signal_eq hp b hB c hr (pderiv (3 : Fin 4) P) z hzb hsmall
    rw [hsign] at heq
    have hbnd := actual_class_hidden_root_bounds hp ha hNk hα v b hw hB z hzv hzb hsmall hgap
    rw [hP, pderiv_rulingResidual] at heq
    refine ⟨hzc, ?_, ?_⟩
    · change 1 / (2 * Nk ^ α) ≤
        |quarterNativeSignal p b Bw σ (pderiv (3 : Fin 4) P) c r (Z z) / Bw|
      rw [hP, pderiv_rulingResidual, heq, abs_div, abs_of_pos hB, le_div_iff₀ hB]
      have h := hbnd.1
      calc 1 / (2 * Nk ^ α) * Bw = Bw / (2 * Nk ^ α) := by ring
        _ ≤ _ := h
    · change |quarterNativeSignal p b Bw σ (pderiv (3 : Fin 4) P) c r (Z z) / Bw| ≤ 2 * Nk ^ α
      rw [hP, pderiv_rulingResidual, heq, abs_div, abs_of_pos hB, div_le_iff₀ hB]
      exact hbnd.2
  -- the sublevel set carrying the source has volume at least A⁻¹
  set Esub := {x : Base | x ∈ closedBall (0 : Base) 1 ∧ |g x| ≤ 2 * Nk ^ α} with hEsub
  have hEm : MeasurableSet Esub := measurable_algebraic_sublevel hext _
  have hEvol : ENNReal.ofReal A⁻¹ ≤ volume Esub := by
    by_contra hlt
    have hlt' : volume Esub < ENNReal.ofReal A⁻¹ := lt_of_not_ge hlt
    have hθ := hvol Esub hEm (by
      filter_upwards [hsrc] with z hz
      exact ⟨hz.1, hz.2.2⟩)
    have hmono : F * volume Esub ≤ F * ENNReal.ofReal A⁻¹ := mul_le_mul' le_rfl hlt'.le
    exact absurd (hθ.trans hmono) (not_le.mpr hAθ)
  -- refined cores
  filter_upwards [hsrc] with z hz
  obtain ⟨hzc, hlo, -⟩ := hz
  dsimp only
  have hdist : ‖Z z - gridCenter t (gridLabel t (Z z))‖ ≤ t :=
    norm_sub_gridCenter_le ht0 (Z z)
  have hy : gridCenter t (gridLabel t (Z z)) ∈ closedBall (0 : Base) (3 / 2) := by
    rw [mem_closedBall, dist_zero_right]
    have hz1 : ‖Z z‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hzc
    calc ‖gridCenter t (gridLabel t (Z z))‖
        ≤ ‖Z z‖ + ‖Z z - gridCenter t (gridLabel t (Z z))‖ := by
          have := norm_sub_norm_le (Z z) (Z z - gridCenter t (gridLabel t (Z z)))
          rw [sub_sub_cancel] at this
          linarith [norm_sub_norm_le (gridCenter t (gridLabel t (Z z))) (Z z),
            norm_sub_rev (gridCenter t (gridLabel t (Z z))) (Z z)]
      _ ≤ 1 + 1 / 4 := add_le_add hz1 (hdist.trans ht1)
      _ ≤ 3 / 2 := by norm_num
  have hs' : A ^ J * (2 * Nk ^ α) * (2 * t) ≤ (1 / (2 * Nk ^ α)) / 2 := by
    calc _ ≤ 1 / (4 * Nk ^ α) := ht
      _ = (1 / (2 * Nk ^ α)) / 2 := by field_simp; ring
  have hbound : ∀ x ∈ Esub, |quarterNativeSignal p b Bw σ (pderiv (3 : Fin 4) P) c r x / Bw| ≤
      2 * Nk ^ α := fun x hx => hx.2
  have hmain := refined_core_hidden_floor p b hQ Bw c hr hσ hpos P (by
      rw [hP]; exact residualTest_degree hRv (ha.2.2.2.2.2.2.2.2.1 v).2.2.2.2.2.2.1 0)
    hB hjet hD hA (by positivity) hEm (fun x hx => hx.1) hEvol hbound ht0.le ht1 hs' hy hzc
    (by rw [norm_sub_rev] at hdist ⊢; exact hdist) hlo
  refine ⟨hmain.1, fun x hx => ?_⟩
  obtain ⟨hfl, hsg⟩ := hmain.2 x hx
  refine ⟨?_, hsg⟩
  calc Bw / (4 * Nk ^ α) = Bw * (1 / (2 * Nk ^ α) / 2) := by field_simp; ring
    _ ≤ _ := hfl

end Assembly

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
