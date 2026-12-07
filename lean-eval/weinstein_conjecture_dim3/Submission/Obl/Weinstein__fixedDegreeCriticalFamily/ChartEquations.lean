import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartCurvature
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartMoment
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartOrientation

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.MovingDirac
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne_smoothAt box_ball box_in_double)
open ChartAxes ChartOrientation
open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]
  [Fact (Module.finrank ℝ E = 3)] [MeasurableSpace M]
  {a : OneForm I (M := M)} {da : TwoForm I (M := M)}
  {R : (x : M) → TangentSpace I x} {c : BoxCover I M} {τ L : ℝ}
  {e : OpenPartialHomeomorph BoxSpace M}

/-- Every smooth unit lift of the contact covector gives a chart field.
The transformation to the positive transverse orientation is explicit. -/
theorem framed_chart_estimates_in_frame (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hL : 1 ≤ L) (hτ : 0 < τ) (he : ReebChart I R τ e)
    (z : BoxSpace → Spinor) (hz : ∀ p ∈ closedBall 0 2, ContDiffAt ℝ ∞ z p ∧
      realPair (z p) (z p) = 1 ∧ ∀ j, moment j (z p) = g.frame.components a (e p) j) :
    ∃ (q : BoxFrame) (b : Fin 4 → BoxSpace → ℂ) (D : ℝ) (change : Field → Field),
      1 ≤ D ∧ (∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (b i) p) ∧
      (change = id ∨ change = reflected) ∧
      ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u → Pointwise g L r u →
        Estimates τ q.X q.Y b D r (change (ChartCurvature.field e z u))
          (fun p => alpha g u (e p)) (fun j p => moment j (u.spinor (e p))) := by
  classical
  let V := reference g.frame e
  let U := rotated z V
  let Γ (p : BoxSpace) (i j k : Fin 3) := g.frame.christoffel i j k (e p)
  let row := chartRow z V Γ
  have hV {p : BoxSpace} (hp : p ∈ closedBall 0 2) (i : Fin 3) : ContDiffAt ℝ ∞ (V i) p :=
    reference_smoothAt g.frame he.1 hp i
  have hU (i : Fin 3) : ContDiffOn ℝ ∞ (U i) wideBox := fun p hp =>
    (rotated_smoothAt (hz p (ball_subset_closedBall hp)).1 (hV (ball_subset_closedBall hp)) i).contDiffWithinAt
  have hΓ {p : BoxSpace} (hp : p ∈ closedBall 0 2) (i j k : Fin 3) :
      ContDiffAt ℝ ∞ (fun x ↦ Γ x i j k) p :=
    (((smooth_christoffel g.frame i j k (e p)).comp p (he.1 p hp).2.1)).contDiffAt
  have hrow (i : Fin 4) (p : BoxSpace) (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ 1 (row i) p :=
    (chartRow_smoothAt (hz p hp).1 (hV hp) (hΓ hp) i).of_le (by simp)
  have htime {p : BoxSpace} (hp : p ∈ wideBox) : U 0 p = (τ⁻¹,0) :=
    rotated_time g ha hR he hτ.ne' hp (hz p (ball_subset_closedBall hp)).2.2
  have hsign := area_sign (hU 1) (hU 2) fun p hp =>
    rotated_area_ne_zero g ha hR he hτ.ne' hp (hz p (ball_subset_closedBall hp)).2.1
      (hz p (ball_subset_closedBall hp)).2.2
  obtain ⟨q,b,changeField,hkind,hb,hchange⟩ := oriented_chart_explicit (U 1) (U 2) row (hU 1) (hU 2) hsign hrow
  obtain ⟨K,hK,hbound⟩ := ChartCurvature.chart_bounds g h he.1 hz hL
  have hK₀ := zero_le_one.trans hK
  obtain ⟨C,hC,hmom⟩ := ChartMoment.reference_moment_bound z (1+K) (by linarith) fun p hp => (hz p hp).1
  let D := max K C
  have hKD : K ≤ D := le_max_left _ _
  have hCD : C ≤ D := le_max_right _ _
  refine ⟨q,b,D,changeField,hK.trans hKD,hb,hkind,?_⟩
  intro r u hr hu hpt
  let w := ChartCurvature.field e z u
  let m := fun p => alpha g u (e p)
  let σ := fun j p => moment j (u.spinor (e p))
  have hr₀ := zero_lt_one.trans_le hr
  have hψ {p : BoxSpace} (hp : p ∈ closedBall 0 2) : ContDiffAt ℝ ∞ (u.spinor ∘ e) p :=
    (((hu.1 (e p)).comp p (he.1 p hp).2.1)).contDiffAt
  have hs {p : BoxSpace} (hp : p ∈ closedBall 0 2) :
      ContDiffAt ℝ ∞ (fun y ↦ toContact (z y) (u.spinor (e y))) p :=
    smooth_toContact.contDiffAt.comp p ((hz p hp).1.prodMk (hψ hp))
  have hun {p : BoxSpace} (hp : p ∈ wideBox) : ∀ᶠ y in 𝓝 p, realPair (z y) (z y) = 1 :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hp) fun y hy => (hz y (ball_subset_closedBall hy)).2.1
  have hrows {p : BoxSpace} (hp : p ∈ wideBox) :
      (top τ (U 1) (U 2) w p, bot τ (U 1) (U 2) w p) =
        (row 0 p * w.α p + row 1 p * w.β p, row 2 p * w.α p + row 3 p * w.β p) := by
    have hc := ball_subset_closedBall hp
    have hd := reference_dirac_in_chart g.frame u.potential (fun j => V j p)
      ((he.1 p hc).2.1.mdifferentiableAt (by simp)) ((hu.1 (e p)).mdifferentiableAt (by simp))
      (reference_push g.frame he.1 hc) (hu.2.2.1 (e p))
    have hh := chart_dirac_rows w.A V Γ (hz p hc).1 (hψ hc) (hun hp) hd
    change (Complex.I * cov w.A w.α p (U 0 p) - cov w.A w.β p (U 1 p) + Complex.I * cov w.A w.β p (U 2 p),
      cov w.A w.α p (U 1 p) + Complex.I * cov w.A w.α p (U 2 p) - Complex.I * cov w.A w.β p (U 0 p)) = _ at hh
    rwa [htime hp] at hh
  have hraw : Estimates τ (U 1) (U 2) row D r w m σ := by
    refine ⟨fun p hp => (hs (ball_subset_closedBall hp)).fst.contDiffWithinAt,
      fun p hp => (hs (ball_subset_closedBall hp)).snd.contDiffWithinAt,
      fun p hp => (pullOne_smoothAt u.potential (he.1 p (ball_subset_closedBall hp)).2.1).contDiffWithinAt,
      fun _ hp => congrArg Prod.fst (hrows hp),fun _ hp => congrArg Prod.snd (hrows hp),?_,?_,?_⟩
    · intro p hp
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hbound r u hr hu hpt p hp
      have hmix : K*(1+r*‖w.α p‖*‖w.β p‖) ≤ D*(1+r*‖w.α p‖*‖w.β p‖) :=
        mul_le_mul_of_nonneg_right hKD (by positivity)
      rw [← htime hp]
      exact ⟨h₁.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hKD hr₀.le)),
        h₂.trans (div_le_div_of_nonneg_right hKD (Real.sqrt_nonneg _)),h₃.trans hKD,
        h₄.trans hmix,h₅.trans hmix⟩
    · intro p hp
      exact (ChartCurvature.lengths g (hz p (box_in_double hp)).2.1 (hz p (box_in_double hp)).2.2 u).1
    · intro j p hp v
      have hp' : p ∈ wideBox := ball_subset_ball (by norm_num : (1:ℝ) ≤ 2) (box_ball ▸ hp)
      have hc := box_in_double hp
      obtain ⟨hα,hβ,_⟩ := hbound r u hr hu hpt p hp'
      have hbα : ‖w.α p‖ ≤ 1+K := hα.trans (add_le_add le_rfl (div_le_self hK₀ hr))
      have hbβ : ‖w.β p‖ ≤ 1+K := (hβ.trans (div_le_self hK₀ (Real.one_le_sqrt.mpr hr))).trans (by linarith)
      have heq : (fun y ↦ moment j (fromContact (z y) (w.α y,w.β y))) =ᶠ[𝓝 p] σ j :=
        (hun hp').mono fun y hy => congrArg (moment j) (fromContact_toContact hy (u.spinor (e y)))
      rw [← heq.fderiv_eq]
      exact (hmom w j p hc ((hs hc).fst.differentiableAt (by simp))
        ((hs hc).snd.differentiableAt (by simp)) hbα hbβ v).trans (mul_le_mul_of_nonneg_right hCD (by positivity))
  exact hchange τ D r w m σ hraw

/-- In an arbitrary smooth Reeb chart the same field has smooth fixed Dirac rows,
the contact curvature estimates and a covariant bound on all reference moment derivatives. -/
theorem framed_reeb_chart_equations (g : Background a c) (h : OneForm I (M := M))
    (ha : IsContactForm3 I a da) (hR : IsReebVectorField I a da R)
    (hL : 1 ≤ L) (hτ : 0 < τ) (he : ReebChart I R τ e) :
    ∃ (q : BoxFrame) (row : Fin 4 → BoxSpace → ℂ) (H₀ : ℝ),
      1 ≤ H₀ ∧ (∀ i p, p ∈ closedBall 0 2 → ContDiffAt ℝ 1 (row i) p) ∧
      ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u → Pointwise g L r u →
      ∃ w : Field, ContDiffOn ℝ ∞ w.α wideBox ∧ ContDiffOn ℝ ∞ w.β wideBox ∧
        ContDiffOn ℝ ∞ w.A wideBox ∧
        EqOn (diracTop τ q w) (fun p ↦ row 0 p * w.α p + row 1 p * w.β p) wideBox ∧
        EqOn (diracBot τ q w) (fun p ↦ row 2 p * w.α p + row 3 p * w.β p) wideBox ∧
        (∀ p ∈ wideBox, ‖w.α p‖ ≤ 1 + H₀/r ∧ ‖w.β p‖ ≤ H₀/Real.sqrt r ∧
          |curv w.A p (q.X p) (q.Y p) - r * (‖w.α p‖^2 - ‖w.β p‖^2 - 1)| ≤ H₀ ∧
          |curv w.A p (q.Y p) (τ⁻¹,0)| ≤ H₀ * (1 + r * ‖w.α p‖ * ‖w.β p‖) ∧
          |curv w.A p (τ⁻¹,0) (q.X p)| ≤ H₀ * (1 + r * ‖w.α p‖ * ‖w.β p‖)) ∧
        (∀ p ∈ box, ‖w.α p‖ = alpha g u (e p)) ∧ ∀ j p, p ∈ box → ∀ v,
          |fderiv ℝ (fun y ↦ moment j (u.spinor (e y))) p v| ≤
            H₀ * (‖v‖ + ‖cov w.A w.α p v‖ + ‖cov w.A w.β p v‖) := by
  obtain ⟨z,hz⟩ := chart_lift g he.1
  obtain ⟨q,b,D,change,hD,hb,_,fields⟩ := framed_chart_estimates_in_frame g h ha hR hL hτ he z hz
  refine ⟨q,b,D,hD,hb,?_⟩
  intro r u hr hu hpt
  have fin := fields r u hr hu hpt
  exact ⟨_,fin.smoothα,fin.smoothβ,fin.smoothA,fin.rowTop,fin.rowBot,
    fin.bounds,fin.modulus,fin.moment⟩

end
end Submission.Obl.Weinstein__fixedDegreeCriticalFamily
