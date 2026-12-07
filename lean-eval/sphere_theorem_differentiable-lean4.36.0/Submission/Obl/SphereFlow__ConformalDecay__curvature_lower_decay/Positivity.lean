import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Calculus
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Chart
import Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay.Evolution

/-!
# The curvature stays positive along the conformal flow

`Dw_lt`: if `K₀ > 0`, every trajectory that is smooth up to `t = 0` with `w(0) = 0` has
`k - ∂ₜw ≥ c e^{-2kt}` with `c = min K₀ > 0`; that is, the curvature `K = k - ∂ₜw` of
`e^{2w} g₀` satisfies `K ≥ (min K₀) e^{-2kt} > 0`. Proof: `Φ = e^{2kt} K` satisfies
`∂ₜΦ = e^{2kt}(e^{-2w} Δ₀K + 2K²) ≥ 0` at a spatial minimum (`hasDerivAt_Dw`,
`hessTr_nonpos_of_isMax`), `Φ(0) = K₀` (`Dw_zero`), and `min_principle`.

`deriv_lt_of_flow` restates this with the hypotheses in the form of the frozen statements
(`T : WithTop ℝ`, smoothness on `{0 ≤ t < T}`).
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay

open Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

/-- Positivity of the curvature along the flow, with a quantitative lower bound. -/
theorem Dw_lt (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 2 ≤ Module.finrank ℝ E) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ)
    (hK₀ : ∀ (X Y : Π x : M, TangentSpace I x), ContMDiff I I.tangent ∞ (T% X) →
      ContMDiff I I.tangent ∞ (T% Y) → ∀ x : M, g₀.inner x (X x) (X x) = 1 →
      g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 →
      0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    {w : ℝ → M → ℝ} {T : ℝ} (hT : 0 < T)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 T})
    (hw0 : ∀ y, w 0 y = 0)
    (hRF : ∀ t ∈ Ioo 0 T, ∀ (X Y : Π x : M, TangentSpace I x),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) → ∀ x : M,
      g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 →
      HasDerivAt (fun s => w s x) (k + Real.exp (-2 * w t x) * (hessTr cov X Y (w t) x
        - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) :
    ∃ c > 0, ∀ t ∈ Ico 0 T, ∀ x, c * Real.exp (-2 * k * t) ≤ k - Dw w t x := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, fun t _ x => (IsEmpty.false x).elim⟩
  have hwo : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ioo 0 T} := hw.mono fun p hp => Ioo_subset_Ico_self hp
  have hDc := continuousOn_Dw hw
  -- the initial curvature is positive
  have hinit : ∀ x, 0 < k - Dw w 0 x := by
    intro x
    obtain ⟨X, Y, hX, hY, hXX, hYY, hXY⟩ :=
      Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.exists_orthonormal_pair
        g₀ hdim x
    have h := Dw_zero cov hX hY hT x hw hw0 (fun s hs => hRF s hs X Y hX hY x hXX hYY hXY)
    rw [h]
    linarith [hK₀ X Y hX hY x hXX hYY hXY]
  have hc0 : Continuous fun x => k - Dw w 0 x := by
    have h1 : ContinuousOn (fun x => Dw w 0 x) univ :=
      hDc.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨⟨le_rfl, hT⟩, mem_univ _⟩)
    exact continuous_const.sub (continuousOn_univ.mp h1)
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc0.continuousOn
  refine ⟨k - Dw w 0 xm, hinit xm, ?_⟩
  set Φ : ℝ → M → ℝ := fun t x => Real.exp (2 * k * t) * (k - Dw w t x) with hΦ
  have hΦc : ContinuousOn (fun p : ℝ × M => Φ p.1 p.2) (Ico 0 T ×ˢ univ) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul
      (continuousOn_const.sub hDc)
  have hΦ0 : ∀ x, k - Dw w 0 xm ≤ Φ 0 x := by
    intro x
    simp only [hΦ, mul_zero, Real.exp_zero, one_mul]
    exact hxm (mem_univ x)
  have hΦd : ∀ t ∈ Ioo 0 T, ∀ x, (∀ y, Φ t x ≤ Φ t y) →
      ∃ d, 0 ≤ d ∧ HasDerivAt (fun s => Φ s x) d t := by
    intro t ht x hmin
    obtain ⟨X, Y, hX, hY, hXX, hYY, hXY⟩ :=
      Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.exists_orthonormal_pair
        g₀ hdim x
    have hD := hasDerivAt_Dw cov hX hY x hwo (fun s hs => hRF s hs X Y hX hY x hXX hYY hXY) ht
    have hmax : ∀ y, Dw w t y ≤ Dw w t x := by
      intro y
      have h1 := hmin y
      simp only [hΦ] at h1
      have h2 := (mul_le_mul_iff_of_pos_left (Real.exp_pos (2 * k * t))).mp h1
      linarith
    have hhess := hessTr_nonpos_of_isMax cov hX hY (contMDiff_Dw hwo ht) hmax
    have hE : HasDerivAt (fun s => Real.exp (2 * k * s)) (Real.exp (2 * k * t) * (2 * k)) t := by
      have := ((hasDerivAt_id t).const_mul (2 * k)).exp
      simpa using this
    refine ⟨_, ?_, hE.mul (hD.const_sub k)⟩
    have hpos := Real.exp_pos (2 * k * t)
    have hpos' := Real.exp_pos (-2 * w t x)
    have : 0 ≤ Real.exp (2 * k * t) * (2 * k) * (k - Dw w t x) + Real.exp (2 * k * t) *
        -(-2 * Dw w t x * (Dw w t x - k) + Real.exp (-2 * w t x) * hessTr cov X Y (Dw w t) x) := by
      have h3 : 0 ≤ 2 * (k - Dw w t x) ^ 2 - Real.exp (-2 * w t x) * hessTr cov X Y (Dw w t) x := by
        nlinarith [sq_nonneg (k - Dw w t x)]
      have h4 := mul_nonneg hpos.le h3
      linarith [h4, show Real.exp (2 * k * t) * (2 * k) * (k - Dw w t x) + Real.exp (2 * k * t) *
        -(-2 * Dw w t x * (Dw w t x - k) + Real.exp (-2 * w t x) * hessTr cov X Y (Dw w t) x)
        = Real.exp (2 * k * t) * (2 * (k - Dw w t x) ^ 2
          - Real.exp (-2 * w t x) * hessTr cov X Y (Dw w t) x) by ring]
    exact this
  have hmp := min_principle hΦc hΦ0 hΦd
  intro t ht x
  have h1 := hmp t ht x
  simp only [hΦ] at h1
  have hE : Real.exp (-2 * k * t) * Real.exp (2 * k * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * k * t)).le
  calc (k - Dw w 0 xm) * Real.exp (-2 * k * t)
      = Real.exp (-2 * k * t) * (k - Dw w 0 xm) := by ring
    _ ≤ Real.exp (-2 * k * t) * (Real.exp (2 * k * t) * (k - Dw w t x)) := h2
    _ = k - Dw w t x := by rw [← mul_assoc, hE, one_mul]

/-- `Dw_lt` with the hypotheses as in the frozen statements: every time derivative `d` of a
trajectory smooth up to `t = 0` satisfies `d < k` (the curvature `k - d` is positive). -/
theorem deriv_lt_of_flow (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ)
    (hK₀ : ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
        g₀.inner x (X x) (Y x) = (0 : ℝ) →
        0 < g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))
    (T : WithTop ℝ) (w : ℝ → M → ℝ)
    (hw : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T})
    (hw0 : ∀ x : M, w 0 x = 0)
    (hRF : ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) →
        g₀.inner x (X x) (Y x) = (0 : ℝ) →
        HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) *
          (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x)
              - mvfderiv I (w t) x (cov X x (X x)))
            + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x)
              - mvfderiv I (w t) x (cov Y x (Y x))))
            - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t) :
    ∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (x : M) (d : ℝ),
      HasDerivAt (fun s : ℝ => w s x) d t → d < k := by
  intro t ht htT x d hd
  -- a real horizon `T'` with `t < T' ≤ T`
  obtain ⟨T', htT', hT'T⟩ : ∃ T' : ℝ, t < T' ∧ (T' : WithTop ℝ) ≤ T := by
    induction T using WithTop.recTopCoe with
    | top => exact ⟨t + 1, by linarith, le_top⟩
    | coe T => exact ⟨T, WithTop.coe_lt_coe.mp htT, le_rfl⟩
  have hT' : 0 < T' := ht.trans htT'
  have hw' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p | p.1 ∈ Ico 0 T'} :=
    hw.mono fun p hp => ⟨hp.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hp.2) hT'T⟩
  have hRF' : ∀ s ∈ Ioo 0 T', ∀ (X Y : Π x : M, TangentSpace I x),
      ContMDiff I I.tangent ∞ (T% X) → ContMDiff I I.tangent ∞ (T% Y) → ∀ x : M,
      g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 → g₀.inner x (X x) (Y x) = 0 →
      HasDerivAt (fun s' => w s' x) (k + Real.exp (-2 * w s x) * (hessTr cov X Y (w s) x
        - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) s :=
    fun s hs => hRF s hs.1 (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hs.2) hT'T)
  obtain ⟨c, hc, hbound⟩ := Dw_lt g₀ hdim.ge cov k hK₀ hT' hw' hw0 hRF'
  have h1 := hbound t ⟨ht.le, htT'⟩ x
  rw [Dw_eq_deriv ht, hd.deriv] at h1
  have := mul_pos hc (Real.exp_pos (-2 * k * t))
  linarith

end Submission.Obl.SphereFlow__ConformalDecay__curvature_lower_decay
