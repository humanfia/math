import Submission.Obl.SphereFlow__Geodesic__myers_length_bound.Chart

open Bundle Set Filter CovariantDerivative LeanEval.Geometry.SphereTheorem
open Submission.Obl.constant_curvature_sphere
open Submission.Obl.constant_curvature_sphere.ChartConnection
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

section Taylor

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Second-order Taylor bound for vector-valued functions of one variable. -/
theorem taylor2_norm_le {f f' f'' : ℝ → F} {s ε : ℝ}
    (hf : ∀ u ∈ uIcc 0 s, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ uIcc 0 s, HasDerivAt f' (f'' u) u)
    (hb : ∀ u ∈ uIcc 0 s, ‖f'' u - f'' 0‖ ≤ ε) :
    ‖f s - f 0 - s • f' 0 - (s ^ 2 / 2) • f'' 0‖ ≤ ε * s ^ 2 := by
  have hconv : Convex ℝ (uIcc (0:ℝ) s) := convex_uIcc 0 s
  have h0 : (0:ℝ) ∈ uIcc 0 s := left_mem_uIcc
  have hs : s ∈ uIcc 0 s := right_mem_uIcc
  have hε : 0 ≤ ε := le_trans (norm_nonneg _) (hb 0 h0)
  have hψ : ∀ u ∈ uIcc 0 s, ‖f' u - f' 0 - u • f'' 0‖ ≤ ε * |s| := by
    intro u hu
    have hd : ∀ v ∈ uIcc 0 s, HasDerivWithinAt (fun v ↦ f' v - f' 0 - v • f'' 0)
        (f'' v - f'' 0) (uIcc 0 s) v := by
      intro v hv
      have := ((hf' v hv).sub_const (f' 0)).fun_sub ((hasDerivAt_id v).smul_const (f'' 0))
      simp only [id_eq, one_smul] at this
      exact this.hasDerivWithinAt
    have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun v hv ↦ hb v hv) h0 hu
    have hu' : |u - 0| ≤ |s - 0| := abs_sub_left_of_mem_uIcc hu
    simp only [sub_zero, zero_smul, sub_self, Real.norm_eq_abs] at hm hu'
    calc ‖f' u - f' 0 - u • f'' 0‖ ≤ ε * |u| := hm
      _ ≤ ε * |s| := mul_le_mul_of_nonneg_left hu' hε
  have hd : ∀ v ∈ uIcc 0 s, HasDerivWithinAt (fun v ↦ f v - f 0 - v • f' 0 - (v ^ 2 / 2) • f'' 0)
      (f' v - f' 0 - v • f'' 0) (uIcc 0 s) v := by
    intro v hv
    have h2 : HasDerivAt (fun v : ℝ ↦ (v ^ 2 / 2) • f'' 0) (v • f'' 0) v := by
      have := ((hasDerivAt_pow 2 v).div_const 2).smul_const (f'' 0)
      convert this using 1
      congr 1
      push_cast
      ring
    have := (((hf v hv).sub_const (f 0)).fun_sub ((hasDerivAt_id v).smul_const (f' 0))).fun_sub h2
    simp only [id_eq, one_smul] at this
    exact this.hasDerivWithinAt
  have hm := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun v hv ↦ hψ v hv) h0 hs
  simp only [sub_zero, zero_smul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, Real.norm_eq_abs] at hm
  calc ‖f s - f 0 - s • f' 0 - (s ^ 2 / 2) • f'' 0‖ ≤ ε * |s| * |s| := hm
    _ = ε * s ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

end Taylor

section Junction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

/-- The second order variation curve `z + s v - (s²/2) Γ(z)(v,v)` in a chart. -/
noncomputable def varCurve (Γ : E → E →L[ℝ] E →L[ℝ] E) (z v : E) (s : ℝ) : E :=
  z + s • v + s ^ 2 • (-(1 / 2 : ℝ) • Γ z v v)

theorem continuous_varCurve (Γ : E → E →L[ℝ] E →L[ℝ] E) (z v : E) :
    Continuous (varCurve Γ z v) := by
  unfold varCurve; fun_prop

theorem varCurve_zero (Γ : E → E →L[ℝ] E →L[ℝ] E) (z v : E) : varCurve Γ z v 0 = z := by
  simp [varCurve]

variable (A : CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative A ∞]

/-- At a junction of two charts the second order variation curves agree up to `o(s²)`. -/
theorem junction_gap {p q : M} {z : E} (hz : z ∈ transDom I p q) (v : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s : ℝ, |s| ≤ δ → varCurve (gammaInChart A p) z v s ∈ transDom I p q ∧
      ‖chartTrans I p q (varCurve (gammaInChart A p) z v s) -
        varCurve (gammaInChart A q) (chartTrans I p q z) (fderiv ℝ (chartTrans I p q) z v) s‖
        ≤ ε * s ^ 2 := by
  set ψ := chartTrans I p q with hψ
  set W : E := -(1 / 2 : ℝ) • gammaInChart A p z v v with hW
  set y := varCurve (gammaInChart A p) z v with hy
  have hyd : ∀ s, HasDerivAt y (v + (2 * s) • W) s := fun s ↦ hasDerivAt_quad z v W s
  have hy'd : ∀ s, HasDerivAt (fun s : ℝ ↦ v + (2 * s) • W) ((2 : ℝ) • W) s :=
    fun s ↦ hasDerivAt_lin2 v W s
  have hopen := isOpen_transDom (I := I) p q
  have hy0 : y 0 = z := varCurve_zero _ _ _
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ := Metric.continuousAt_iff.mp
    ((continuous_varCurve (gammaInChart A p) z v).continuousAt (x := 0)) r hr
  have hymem : ∀ s, |s| < δ₀ → y s ∈ transDom I p q := fun s hs ↦
    hball (by rw [← hy0]; exact hδ₀' (by simpa [Real.dist_eq] using hs))
  have hψC : ∀ w ∈ transDom I p q, ContDiffAt ℝ ∞ ψ w := fun w hw ↦ contDiffAt_chartTrans hw
  set f'' : ℝ → E := fun s ↦ fderiv ℝ (fderiv ℝ ψ) (y s) (v + (2 * s) • W) (v + (2 * s) • W) +
    fderiv ℝ ψ (y s) ((2 : ℝ) • W) with hf''
  have hD1 : ∀ s, |s| < δ₀ → HasDerivAt (fun s ↦ ψ (y s)) (fderiv ℝ ψ (y s) (v + (2 * s) • W)) s :=
    fun s hs ↦ ((hψC _ (hymem s hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hyd s)
  have hD2 : ∀ s, |s| < δ₀ → HasDerivAt (fun s ↦ fderiv ℝ ψ (y s) (v + (2 * s) • W)) (f'' s) s := by
    intro s hs
    have h1 : DifferentiableAt ℝ (fderiv ℝ ψ) (y s) :=
      ((hψC _ (hymem s hs)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have h2 := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := E →L[ℝ] E)
      (l := fderiv ℝ ψ) (f := y) s h1.hasFDerivAt (hyd s)
    exact h2.clm_apply (hy'd s)
  have hcont : ContinuousAt f'' 0 := by
    have hc2 : ContinuousAt (fderiv ℝ (fderiv ℝ ψ)) (y 0) := by
      rw [hy0]
      exact (((hψC z hz).fderiv_right (m := ∞) (by simp)).fderiv_right (m := 0)
        (by simp)).continuousAt
    have hc1 : ContinuousAt (fderiv ℝ ψ) (y 0) := by
      rw [hy0]
      exact ((hψC z hz).fderiv_right (m := 0) (by simp)).continuousAt
    have hyc : ContinuousAt y 0 := (continuous_varCurve _ _ _).continuousAt
    have hlin : Continuous (fun s : ℝ ↦ v + (2 * s) • W) := by fun_prop
    exact (((hc2.comp hyc).clm_apply hlin.continuousAt).clm_apply hlin.continuousAt).add
      ((hc1.comp hyc).clm_apply continuousAt_const)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨min (δ₀ / 2) (δ₁ / 2), by positivity, fun s hs ↦ ?_⟩
  have hs0 : |s| < δ₀ := by linarith [min_le_left (δ₀ / 2) (δ₁ / 2)]
  have hs1 : |s| < δ₁ := by linarith [min_le_right (δ₀ / 2) (δ₁ / 2)]
  refine ⟨hymem s hs0, ?_⟩
  have hus : ∀ u ∈ uIcc 0 s, |u| ≤ |s| := fun u hu ↦ by simpa using abs_sub_left_of_mem_uIcc hu
  have hT := taylor2_norm_le (f := fun s ↦ ψ (y s))
    (fun u hu ↦ hD1 u (lt_of_le_of_lt (hus u hu) hs0))
    (fun u hu ↦ hD2 u (lt_of_le_of_lt (hus u hu) hs0))
    (fun u hu ↦ by
      rw [← dist_eq_norm]
      exact (hδ₁' (by simpa [Real.dist_eq] using lt_of_le_of_lt (hus u hu) hs1)).le)
  have hlaw := gammaInChart_trans A hz v v
  rw [← hψ] at hlaw
  have h20 : v + (2 * (0:ℝ)) • W = v := by simp
  have hf''0 : f'' 0 = fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z ((2:ℝ) • W) := by
    simp only [hf'', hy0, h20]
  rw [hy0, h20, hf''0] at hT
  have hrhs : varCurve (gammaInChart A q) (ψ z) (fderiv ℝ ψ z v) s =
      ψ z + s • fderiv ℝ ψ z v +
        (s ^ 2 / 2) • (fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z ((2:ℝ) • W)) := by
    simp only [varCurve, hlaw, hW, map_smul]
    module
  rw [hrhs]
  calc ‖ψ (y s) - (ψ z + s • fderiv ℝ ψ z v +
        (s ^ 2 / 2) • (fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z ((2:ℝ) • W)))‖
      = ‖ψ (y s) - ψ z - s • fderiv ℝ ψ z v -
        (s ^ 2 / 2) • (fderiv ℝ (fderiv ℝ ψ) z v v + fderiv ℝ ψ z ((2:ℝ) • W))‖ := by
        congr 1; abel
    _ ≤ ε * s ^ 2 := hT

end Junction

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
