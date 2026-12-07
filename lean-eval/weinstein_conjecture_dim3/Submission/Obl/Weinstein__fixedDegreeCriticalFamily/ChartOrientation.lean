import Submission.Obl.Weinstein__smallCurvaturePrimitive.Coordinates

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartOrientation

open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Set Metric
open scoped ContDiff

noncomputable section

def top (τ : ℝ) (X Y : BoxSpace → BoxSpace) (w : Field) (p : BoxSpace) : ℂ :=
  Complex.I * cov w.A w.α p (τ⁻¹,0) - cov w.A w.β p (X p) + Complex.I * cov w.A w.β p (Y p)

def bot (τ : ℝ) (X Y : BoxSpace → BoxSpace) (w : Field) (p : BoxSpace) : ℂ :=
  cov w.A w.α p (X p) + Complex.I * cov w.A w.α p (Y p) - Complex.I * cov w.A w.β p (τ⁻¹,0)

/-- Chart estimates in an adapted frame of either transverse orientation. -/
structure Estimates (τ : ℝ) (X Y : BoxSpace → BoxSpace) (row : Fin 4 → BoxSpace → ℂ)
    (H r : ℝ) (w : Field) (m : BoxSpace → ℝ) (σ : Fin 3 → BoxSpace → ℝ) : Prop where
  smoothα : ContDiffOn ℝ ∞ w.α wideBox
  smoothβ : ContDiffOn ℝ ∞ w.β wideBox
  smoothA : ContDiffOn ℝ ∞ w.A wideBox
  rowTop : EqOn (top τ X Y w) (fun p ↦ row 0 p * w.α p + row 1 p * w.β p) wideBox
  rowBot : EqOn (bot τ X Y w) (fun p ↦ row 2 p * w.α p + row 3 p * w.β p) wideBox
  bounds : ∀ p ∈ wideBox,
    ‖w.α p‖ ≤ 1 + H / r ∧ ‖w.β p‖ ≤ H / Real.sqrt r ∧
    |curv w.A p (X p) (Y p) - r * (‖w.α p‖ ^ 2 - ‖w.β p‖ ^ 2 - 1)| ≤ H ∧
    |curv w.A p (Y p) (τ⁻¹,0)| ≤ H * (1 + r * ‖w.α p‖ * ‖w.β p‖) ∧
    |curv w.A p (τ⁻¹,0) (X p)| ≤ H * (1 + r * ‖w.α p‖ * ‖w.β p‖)
  modulus : ∀ p ∈ box, ‖w.α p‖ = m p
  moment : ∀ j p, p ∈ box → ∀ v, |fderiv ℝ (σ j) p v| ≤
    H * (‖v‖ + ‖cov w.A w.α p v‖ + ‖cov w.A w.β p v‖)

def reflected (w : Field) : Field where
  α := fun p ↦ star (w.α p)
  β := fun p ↦ -star (w.β p)
  A := -w.A

def reflectedRow (row : Fin 4 → BoxSpace → ℂ) (i : Fin 4) (p : BoxSpace) : ℂ :=
  if i = 0 ∨ i = 3 then -star (row i p) else star (row i p)

private theorem cov_conj (A : BoxSpace → BoxSpace →L[ℝ] ℝ) {f : BoxSpace → ℂ} {p : BoxSpace}
    (hf : DifferentiableAt ℝ f p) (v : BoxSpace) :
    cov (-A) (fun y ↦ star (f y)) p v = star (cov A f p v) := by
  have h := (Complex.conjCLE.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  change fderiv ℝ (Complex.conjCLE ∘ f) p v + _ = _
  rw [h]
  simp [cov]

private theorem cov_neg (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (f : BoxSpace → ℂ) (p v : BoxSpace) :
    cov A (-f) p v = -cov A f p v := by simp [cov, fderiv_neg, add_comm]

private theorem cov_neg_dir (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (f : BoxSpace → ℂ) (p v : BoxSpace) :
    cov A f p (-v) = -cov A f p v := by simp [cov, add_comm]

private theorem curvature_flip (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (p v w : BoxSpace) :
    curv (-A) p v w = -curv A p v w := by simp [curv, fderiv_neg]; ring

private theorem curvature_neg_left (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (p v w : BoxSpace) :
    curv A p (-v) w = -curv A p v w := by simp [curv]; ring

private theorem curvature_neg_right (A : BoxSpace → BoxSpace →L[ℝ] ℝ) (p v w : BoxSpace) :
    curv A p v (-w) = -curv A p v w := by simp [curv]; ring

private theorem cov_reflected (w : Field) {p : BoxSpace} (ha : DifferentiableAt ℝ w.α p)
    (hb : DifferentiableAt ℝ w.β p) (v : BoxSpace) :
    cov (reflected w).A (reflected w).α p v = star (cov w.A w.α p v) ∧
    cov (reflected w).A (reflected w).β p v = -star (cov w.A w.β p v) :=
  ⟨cov_conj w.A ha v, (cov_neg (-w.A) (fun y ↦ star (w.β y)) p v).trans (congrArg Neg.neg (cov_conj w.A hb v))⟩

private theorem reflected_smooth {row : Fin 4 → BoxSpace → ℂ}
    (h : ∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (row i) p) :
    ∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (reflectedRow row i) p := by
  intro i p hp
  have hc : ContDiffAt ℝ 1 (fun y ↦ star (row i y)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p (h i p hp)
  change ContDiffAt ℝ 1 (fun y ↦ if i = 0 ∨ i = 3 then -star (row i y) else star (row i y)) p
  by_cases hi : i = 0 ∨ i = 3
  · simpa [hi] using hc.neg
  · simpa [hi] using hc

theorem Estimates.reflect {τ H r : ℝ} {X Y : BoxSpace → BoxSpace} {row : Fin 4 → BoxSpace → ℂ}
    {w : Field} {m : BoxSpace → ℝ} {σ : Fin 3 → BoxSpace → ℝ}
    (h : Estimates τ X Y row H r w m σ) : Estimates τ X (-Y) (reflectedRow row) H r (reflected w) m σ := by
  have ha : ContDiffOn ℝ ∞ (fun p ↦ star (w.α p)) wideBox := Complex.conjCLE.contDiff.comp_contDiffOn h.smoothα
  have hb : ContDiffOn ℝ ∞ (fun p ↦ star (w.β p)) wideBox := Complex.conjCLE.contDiff.comp_contDiffOn h.smoothβ
  have hc {p : BoxSpace} (hp : p ∈ wideBox) := cov_reflected w
    ((h.smoothα.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
    ((h.smoothβ.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp))
  refine ⟨ha,hb.neg,h.smoothA.neg,?_,?_,?_,?_,?_⟩
  · intro p hp
    have he := congrArg (fun b : ℂ ↦ -star b) (h.rowTop hp)
    dsimp only [top] at he ⊢
    rw [Pi.neg_apply, cov_neg_dir, (hc hp _).1, (hc hp _).2, (hc hp _).2]
    norm_num [reflectedRow, reflected, Complex.star_def] at he ⊢
    linear_combination he
  · intro p hp
    have he := congrArg (fun b : ℂ ↦ star b) (h.rowBot hp)
    dsimp only [bot] at he ⊢
    rw [Pi.neg_apply, cov_neg_dir, (hc hp _).1, (hc hp _).1, (hc hp _).2]
    norm_num [reflectedRow, reflected, Complex.star_def] at he ⊢
    linear_combination he
  · intro p hp
    simpa only [reflected, Pi.neg_apply, norm_neg, norm_star, curvature_flip, curvature_neg_right,
      curvature_neg_left, neg_neg, abs_neg] using h.bounds p hp
  · intro p hp
    simpa [reflected] using h.modulus p hp
  · intro j p hp v
    have hp' : p ∈ wideBox := by
      rw [Submission.Obl.Weinstein__smallCurvaturePrimitive.box_ball] at hp
      exact ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) hp
    rw [(hc hp' v).1, (hc hp' v).2, norm_neg, norm_star, norm_star]
    exact h.moment j p hp v

/-- The change of orientation is either the identity or conjugation in the reflected frame. -/
theorem oriented_chart_explicit (X Y : BoxSpace → BoxSpace) (row : Fin 4 → BoxSpace → ℂ)
    (hX : ContDiffOn ℝ ∞ X wideBox) (hY : ContDiffOn ℝ ∞ Y wideBox)
    (hsgn : (∀ p ∈ wideBox, 0 < area (X p).2 (Y p).2) ∨
      (∀ p ∈ wideBox, area (X p).2 (Y p).2 < 0))
    (hrow : ∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (row i) p) :
    ∃ (q : BoxFrame) (b : Fin 4 → BoxSpace → ℂ) (changeField : Field → Field),
      (changeField = id ∨ changeField = reflected) ∧
      (∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (b i) p) ∧
      ∀ τ H r w m σ, Estimates τ X Y row H r w m σ →
        Estimates τ q.X q.Y b H r (changeField w) m σ := by
  rcases hsgn with hp | hn
  · exact ⟨⟨X,Y,hX,hY,hp⟩,row,id,Or.inl rfl,hrow,fun _ _ _ _ _ _ h ↦ h⟩
  · refine ⟨⟨X,-Y,hX,hY.neg,?_⟩,reflectedRow row,reflected,Or.inr rfl,reflected_smooth hrow,
      fun _ _ _ _ _ _ h ↦ h.reflect⟩
    intro p hp
    have hs := hn p hp
    simp [area] at hs ⊢
    linarith

/-- The oriented frame, matrix and transformation can be selected before the solution. -/
theorem oriented_chart (X Y : BoxSpace → BoxSpace) (row : Fin 4 → BoxSpace → ℂ)
    (hX : ContDiffOn ℝ ∞ X wideBox) (hY : ContDiffOn ℝ ∞ Y wideBox)
    (hsgn : (∀ p ∈ wideBox, 0 < area (X p).2 (Y p).2) ∨
      (∀ p ∈ wideBox, area (X p).2 (Y p).2 < 0))
    (hrow : ∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (row i) p) :
    ∃ (q : BoxFrame) (b : Fin 4 → BoxSpace → ℂ) (changeField : Field → Field),
      (∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (b i) p) ∧
      ∀ τ H r w m σ, Estimates τ X Y row H r w m σ →
        Estimates τ q.X q.Y b H r (changeField w) m σ := by
  obtain ⟨q,b,change,_,hb,he⟩ := oriented_chart_explicit X Y row hX hY hsgn hrow
  exact ⟨q,b,change,hb,he⟩

end

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartOrientation
