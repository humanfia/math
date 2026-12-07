import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Bridge
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Bochner
import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.Maximum

/-!
# Global bounds by the maximum principle

For a solution `w` of the scalar flow on `(0, T)` with `|w| ≤ C`, and `0 < t₁ < T`:

* `q = e^{-2w}|dw|²` satisfies `∂ₜq ≤ e^{-2w}Δq + A q + B √q` (Bochner), hence is bounded on
  `[t₁, T)`; so is `|dw|²`;
* `v = ∂ₜw` satisfies `∂ₜv = e^{-2w}Δv - 2v(v - k)`, so `v` is bounded above; and
  `F = -v + β|dw|²` satisfies `∂ₜF ≤ e^{-2w}ΔF - c v² + D` for large `β` (using
  `(Δw)² ≤ 2|Hess w|²` in dimension two and `Δw = e^{2w}(v - k) + K`), so `v` is bounded below.

Hence `|dw|²` and `Δw` are bounded on `[t₁, T) × M`, read in every chart.

## Implementation

* Chart calculus at an interior maximum: `Glo_lapOp_nonpos` (a local maximum has `lapOp ≤ 0`),
  `Glo_lapOp_lin`, `Glo_hess_symm`, joint continuity of `gradSq` (`Glo_gradSq_joint`).
* `Glo_m`: one continuous function of the chart coefficients bounding all of them (and the
  inverse of the ellipticity of `P`); by compactness a single bound `A` holds at every point in
  some chart (`Glo_Setup.unif`).
* `Glo_Setup`: abstract chart data (charts around every point, `CoeffHyp`, chart solutions and
  chart-independent global functions `pf = |dw|²`, `Lf = Δw`). The three maximum principle steps
  are `Glo_Setup.q_step`, `Glo_Setup.v_step`, `Glo_Setup.F_step`, with the real-number algebra
  in `Glo_q_alg`, `Glo_F_alg`; `Glo_Setup.bounds` assembles them with the scalar maximum
  principles of `Maximum.lean`.
* `global_bounds`: instance of `Glo_Setup.bounds` for the charts `extChartAt I x`, using
  `chart_gradSq` and `chart_lap` (with an orthonormal pair at every point) for chart independence.
-/

open Set Filter Topology Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

section GloAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Glo_dd_contDiffOn {f : E → ℝ} {Ω : Set E} (hf : ContDiffOn ℝ ∞ f Ω) (hΩ : IsOpen Ω)
    (v : E) : ContDiffOn ℝ ∞ (dd f v) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

theorem Glo_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {Ω : Set E} (hf : ContDiffOn ℝ ∞ f Ω) (hΩ : IsOpen Ω) {z : E} (hz : z ∈ Ω) :
    DifferentiableAt ℝ f z :=
  (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)

theorem Glo_dd_dd {f : E → ℝ} {Ω : Set E} (hf : ContDiffOn ℝ ∞ f Ω) (hΩ : IsOpen Ω)
    {z : E} (hz : z ∈ Ω) (u v : E) : dd (dd f v) u z = fderiv ℝ (fderiv ℝ f) z u v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    Glo_differentiableAt (hf.fderiv_of_isOpen hΩ (by simp)) hΩ hz
  have h := fderiv_clm_apply (c := fderiv ℝ f) (u := fun _ : E => v) hd
    (differentiableAt_const v)
  show fderiv ℝ (fun y => fderiv ℝ f y v) z u = _
  rw [h]
  simp

/-- Necessary second order condition at a local maximum, along a line. -/
theorem Glo_second_nonpos {f : E → ℝ} {Ω : Set E} (hf : ContDiffOn ℝ ∞ f Ω) (hΩ : IsOpen Ω)
    {z : E} (hz : z ∈ Ω) (hmax : IsLocalMax f z) (u : E) :
    fderiv ℝ (fderiv ℝ f) z u u ≤ 0 := by
  set g : ℝ → ℝ := fun s => f (z + s • u) with hg
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => z + s • u) u s := by
    intro s
    simpa using ((hasDerivAt_id s).smul_const u).const_add z
  have hlc : Continuous (fun s : ℝ => z + s • u) := by fun_prop
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • u ∈ Ω := by
    have hc0 : ContinuousAt (fun s : ℝ => z + s • u) 0 := hlc.continuousAt
    have hmem : Ω ∈ 𝓝 ((fun s : ℝ => z + s • u) 0) := by simpa using hΩ.mem_nhds hz
    exact hc0.preimage_mem_nhds hmem
  have hderiv : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s => fderiv ℝ f (z + s • u) u := by
    filter_upwards [hnear] with s hs
    have := (Glo_differentiableAt hf hΩ hs).hasFDerivAt.comp_hasDerivAt s (hline s)
    exact this.deriv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    Glo_differentiableAt (hf.fderiv_of_isOpen hΩ (by simp)) hΩ hz
  have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ f (z + s • u) u)
      (fderiv ℝ (fderiv ℝ f) z u u) 0 := by
    have h := hd2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
    have h' := h.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa using h'
  have hdd : deriv (deriv g) 0 = fderiv ℝ (fderiv ℝ f) z u u :=
    hderiv.deriv_eq.trans h2.deriv
  have hgmax : IsLocalMax g 0 := by
    have hc : ContinuousAt (fun s : ℝ => z + s • u) 0 := hlc.continuousAt
    have h0 : (fun s : ℝ => z + s • u) 0 = z := by simp
    have hm : IsLocalMax f ((fun s : ℝ => z + s • u) 0) := by rw [h0]; exact hmax
    exact IsLocalMax.comp_continuous (g := fun s : ℝ => z + s • u) (b := 0) hm hc
  have hg0 : deriv g 0 = 0 := hgmax.deriv_eq_zero
  have hgc : ContinuousAt g 0 :=
    (Glo_differentiableAt hf hΩ hz).continuousAt.comp_of_eq hlc.continuousAt (by simp)
  by_contra hpos
  rw [not_le] at hpos
  have hmin : IsLocalMin g 0 :=
    isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hg0 hgc
  have heq : ∀ᶠ s in 𝓝 (0 : ℝ), g s = g 0 := by
    filter_upwards [hgmax, hmin] with s h1 h2
    exact le_antisymm h1 h2
  have hderiv0 : deriv g =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [heq.eventually_nhds] with s hs
    have : g =ᶠ[𝓝 s] fun _ => g 0 := hs
    rw [this.deriv_eq]
    simp
  have : deriv (deriv g) 0 = 0 := by
    rw [hderiv0.deriv_eq]
    simp
  linarith

/-- A symmetric positive definite `2 × 2` matrix has positive diagonal and determinant. -/
theorem Glo_det_pos (P : Fin 2 → Fin 2 → ℝ) (hPs : P 0 1 = P 1 0)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j) :
    0 < P 0 0 ∧ 0 < P 1 1 ∧ 0 < P 0 0 * P 1 1 - P 0 1 * P 1 0 := by
  have ha : 0 < P 0 0 := by
    have := hPp ![1, 0] (by
      intro h0
      have := congr_fun h0 0
      simp at this)
    simpa [Fin.sum_univ_two] using this
  have hc : 0 < P 1 1 := by
    have := hPp ![0, 1] (by
      intro h0
      have := congr_fun h0 1
      simp at this)
    simpa [Fin.sum_univ_two] using this
  have hdet : 0 < P 0 0 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) := by
    have := hPp ![-P 0 1, P 0 0] (by
      intro h0
      have := congr_fun h0 1
      simp at this
      linarith)
    simp [Fin.sum_univ_two] at this
    rw [← hPs] at this ⊢
    nlinarith
  exact ⟨ha, hc, pos_of_mul_pos_right hdet ha.le⟩

/-- If `∑ ξᵢ ξⱼ hᵢⱼ ≤ 0` for all `ξ` and `P` is symmetric positive definite, then
`∑ Pᵢⱼ hᵢⱼ ≤ 0`. -/
theorem Glo_trace_nonpos (P h : Fin 2 → Fin 2 → ℝ) (hPs : P 0 1 = P 1 0)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j)
    (hh : ∀ ξ : Fin 2 → ℝ, ∑ i, ∑ j, ξ i * ξ j * h i j ≤ 0) :
    ∑ i, ∑ j, P i j * h i j ≤ 0 := by
  obtain ⟨ha, -, hdet'⟩ := Glo_det_pos P hPs hPp
  have h1 := hh ![P 0 0, P 0 1]
  have h2 := hh ![0, 1]
  simp [Fin.sum_univ_two] at h1 h2 ⊢
  have key : P 0 0 * (P 0 0 * h 0 0 + P 0 1 * h 0 1 + (P 1 0 * h 1 0 + P 1 1 * h 1 1)) =
      (P 0 0 * P 0 0 * h 0 0 + P 0 0 * P 0 1 * h 0 1 +
        (P 0 1 * P 0 0 * h 1 0 + P 0 1 * P 0 1 * h 1 1)) +
      (P 0 0 * P 1 1 - P 0 1 * P 1 0) * h 1 1 := by
    rw [← hPs]; ring
  have hm : (P 0 0 * P 1 1 - P 0 1 * P 1 0) * h 1 1 ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdet'.le h2
  by_contra hc
  rw [not_le] at hc
  have := mul_pos ha hc
  linarith

end GloAnalysis


section GloAnalysis2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At a local maximum of a smooth function, `lapOp ≤ 0`. -/
theorem Glo_lapOp_nonpos {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) {z : E} (hz : z ∈ Ω) (hmax : IsLocalMax f z) :
    lapOp b P Γ f z ≤ 0 := by
  have h0 : fderiv ℝ f z = 0 := hmax.fderiv_eq_zero
  have hdd0 : ∀ v, dd f v z = 0 := fun v => by simp [dd, h0]
  have hsec : ∀ u v, dd (dd f v) u z = fderiv ℝ (fderiv ℝ f) z u v :=
    fun u v => Glo_dd_dd hf hc.isOpen hz u v
  have hneg : ∀ ξ : Fin 2 → ℝ,
      ∑ i, ∑ j, ξ i * ξ j * fderiv ℝ (fderiv ℝ f) z (b i) (b j) ≤ 0 := by
    intro ξ
    have h := Glo_second_nonpos hf hc.isOpen hz hmax (ξ 0 • b 0 + ξ 1 • b 1)
    simp only [map_add, map_smul, add_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul] at h
    simp only [Fin.sum_univ_two]
    linarith
  have := Glo_trace_nonpos (fun i j => P i j z) (fun i j => fderiv ℝ (fderiv ℝ f) z (b i) (b j))
    (hc.P_symm 0 1 z hz) (hc.P_pos z hz) hneg
  simp only [lapOp, hdd0, hsec, mul_zero, Finset.sum_const_zero, sub_zero]
  exact this

/-- Linearity of `lapOp` on smooth functions. -/
theorem Glo_lapOp_lin {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) {z : E} (hz : z ∈ Ω) (α β : ℝ) :
    lapOp b P Γ (fun y => α * f y + β * g y) z = α * lapOp b P Γ f z + β * lapOp b P Γ g z := by
  have h1 : ∀ y ∈ Ω, ∀ v, dd (fun y => α * f y + β * g y) v y = α * dd f v y + β * dd g v y := by
    intro y hy v
    have hfy := (Glo_differentiableAt hf hΩ hy).hasFDerivAt
    have hgy := (Glo_differentiableAt hg hΩ hy).hasFDerivAt
    have h : HasFDerivAt (fun y => α * f y + β * g y)
        (α • fderiv ℝ f y + β • fderiv ℝ g y) y := (hfy.const_mul α).add (hgy.const_mul β)
    show fderiv ℝ (fun y => α * f y + β * g y) y v = α * fderiv ℝ f y v + β * fderiv ℝ g y v
    rw [h.fderiv]
    simp
  have h2 : ∀ u v, dd (dd (fun y => α * f y + β * g y) v) u z =
      α * dd (dd f v) u z + β * dd (dd g v) u z := by
    intro u v
    have heq : dd (fun y => α * f y + β * g y) v =ᶠ[𝓝 z]
        fun y => α * dd f v y + β * dd g v y := by
      filter_upwards [hΩ.mem_nhds hz] with y hy
      exact h1 y hy v
    have hfv := (Glo_differentiableAt (Glo_dd_contDiffOn hf hΩ v) hΩ hz).hasFDerivAt
    have hgv := (Glo_differentiableAt (Glo_dd_contDiffOn hg hΩ v) hΩ hz).hasFDerivAt
    have h : HasFDerivAt (fun y => α * dd f v y + β * dd g v y)
        (α • fderiv ℝ (dd f v) z + β • fderiv ℝ (dd g v) z) z :=
      (hfv.const_mul α).add (hgv.const_mul β)
    have := h.fderiv
    show fderiv ℝ (dd (fun y => α * f y + β * g y) v) z u =
      α * fderiv ℝ (dd f v) z u + β * fderiv ℝ (dd g v) z u
    rw [heq.fderiv_eq, this]
    simp
  simp only [lapOp, h2, h1 z hz, Fin.sum_univ_two]
  ring

/-- The covariant Hessian of a smooth function is symmetric. -/
theorem Glo_hess_symm {b : Module.Basis (Fin 2) ℝ E} {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hΓ : ∀ i j k, ∀ z ∈ Ω, Γ i j k z = Γ j i k z) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) {z : E} (hz : z ∈ Ω) (i j : Fin 2) :
    hess b Γ f z i j = hess b Γ f z j i := by
  have hs : IsSymmSndFDerivAt ℝ f z :=
    (hf.contDiffAt (hΩ.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  unfold hess
  rw [Glo_dd_dd hf hΩ hz, Glo_dd_dd hf hΩ hz, hs (b i) (b j)]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [hΓ i j k z hz]

theorem Glo_gradSq_contDiffOn {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (gradSq b P f) Ω := by
  unfold gradSq
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact ((hP i j).mul (Glo_dd_contDiffOn hf hΩ (b i))).mul (Glo_dd_contDiffOn hf hΩ (b j))

theorem Glo_lapOp_contDiffOn {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω)
    (hP : ∀ i j, ContDiffOn ℝ ∞ (P i j) Ω) (hΓ : ∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) Ω)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) : ContDiffOn ℝ ∞ (lapOp b P Γ f) Ω := by
  unfold lapOp
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  refine (hP i j).mul ((Glo_dd_contDiffOn (Glo_dd_contDiffOn hf hΩ (b j)) hΩ (b i)).sub ?_)
  apply ContDiffOn.sum
  intro k _
  exact (hΓ i j k).mul (Glo_dd_contDiffOn hf hΩ (b k))

theorem Glo_slice_contDiffOn {W : ℝ → E → ℝ} {S : Set ℝ} {Ω : Set E}
    (hW : ContDiffOn ℝ ∞ (fun q : ℝ × E => W q.1 q.2) (S ×ˢ Ω)) {t : ℝ} (ht : t ∈ S) :
    ContDiffOn ℝ ∞ (W t) Ω :=
  hW.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨ht, hz⟩)

theorem Glo_dd_slice {W : ℝ → E → ℝ} {U : Set (ℝ × E)}
    (hW : ContDiffOn ℝ ∞ (fun q : ℝ × E => W q.1 q.2) U) (hU : IsOpen U)
    {t : ℝ} {z : E} (hz : (t, z) ∈ U) (v : E) :
    dd (W t) v z = dd (fun q : ℝ × E => W q.1 q.2) (0, v) (t, z) := by
  have h := (Glo_differentiableAt hW hU hz).hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)
  have h' : fderiv ℝ (W t) z = (fderiv ℝ (fun q : ℝ × E => W q.1 q.2) (t, z)).comp
      (ContinuousLinearMap.inr ℝ ℝ E) := h.fderiv
  simp only [dd, h']
  simp

theorem Glo_gradSq_joint {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {U : Set (ℝ × E)} {Ω : Set E} (hU : IsOpen U) (hUΩ : ∀ q ∈ U, q.2 ∈ Ω)
    (hP : ∀ i j, ContinuousOn (P i j) Ω) {W : ℝ → E → ℝ}
    (hW : ContDiffOn ℝ ∞ (fun q : ℝ × E => W q.1 q.2) U) :
    ContinuousOn (fun q : ℝ × E => gradSq b P (W q.1) q.2) U := by
  have hd : ∀ v, ContinuousOn (dd (fun q : ℝ × E => W q.1 q.2) (0, v)) U :=
    fun v => (Glo_dd_contDiffOn hW hU (0, v)).continuousOn
  have hPs : ∀ i j, ContinuousOn (fun q : ℝ × E => P i j q.2) U :=
    fun i j => (hP i j).comp continuousOn_snd (fun q hq => hUΩ q hq)
  have heq : ∀ q ∈ U, gradSq b P (W q.1) q.2 = ∑ i, ∑ j, P i j q.2 *
      dd (fun q : ℝ × E => W q.1 q.2) (0, b i) q *
      dd (fun q : ℝ × E => W q.1 q.2) (0, b j) q := by
    intro q hq
    have h : ∀ v, dd (W q.1) v q.2 = dd (fun q : ℝ × E => W q.1 q.2) (0, v) q :=
      fun v => Glo_dd_slice hW hU (t := q.1) (z := q.2) hq v
    simp only [gradSq, h]
  refine ContinuousOn.congr ?_ heq
  exact continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _
    (fun j _ => ((hPs i j).mul (hd (b i))).mul (hd (b j))))

end GloAnalysis2

section GloAlgebra

theorem Glo_quad_nonneg (P : Fin 2 → Fin 2 → ℝ)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j) (ξ : Fin 2 → ℝ) :
    0 ≤ ∑ i, ∑ j, P i j * ξ i * ξ j := by
  by_cases h : ξ = 0
  · subst h; simp
  · exact (hPp ξ h).le

theorem Glo_pos_bound (P : Fin 2 → Fin 2 → ℝ) (hPs : P 0 1 = P 1 0)
    (hPp : ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, P i j * ξ i * ξ j) (ξ : Fin 2 → ℝ) :
    ξ 0 ^ 2 + ξ 1 ^ 2 ≤ (P 0 0 + P 1 1) / (P 0 0 * P 1 1 - P 0 1 * P 1 0) *
      ∑ i, ∑ j, P i j * ξ i * ξ j := by
  obtain ⟨ha, hc, hdet⟩ := Glo_det_pos P hPs hPp
  rw [div_mul_eq_mul_div, le_div_iff₀ hdet]
  simp only [Fin.sum_univ_two]
  rw [← hPs]
  nlinarith [sq_nonneg (P 0 0 * ξ 0 + P 0 1 * ξ 1), sq_nonneg (P 0 1 * ξ 0 + P 1 1 * ξ 1)]

theorem Glo_bilin_bound (c : Fin 2 → Fin 2 → ℝ) (x y : Fin 2 → ℝ) {A : ℝ}
    (hc : ∀ i j, |c i j| ≤ A) :
    |∑ i, ∑ j, c i j * x i * y j| ≤ A * ((|x 0| + |x 1|) * (|y 0| + |y 1|)) := by
  simp only [Fin.sum_univ_two]
  have h : ∀ i j, |c i j * x i * y j| ≤ A * (|x i| * |y j|) := by
    intro i j
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc i j) (by positivity)
  have habs : |c 0 0 * x 0 * y 0 + c 0 1 * x 0 * y 1 + (c 1 0 * x 1 * y 0 + c 1 1 * x 1 * y 1)|
      ≤ |c 0 0 * x 0 * y 0| + |c 0 1 * x 0 * y 1| +
        (|c 1 0 * x 1 * y 0| + |c 1 1 * x 1 * y 1|) :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  have e : A * ((|x 0| + |x 1|) * (|y 0| + |y 1|)) = A * (|x 0| * |y 0|) + A * (|x 0| * |y 1|)
      + (A * (|x 1| * |y 0|) + A * (|x 1| * |y 1|)) := by ring
  rw [e]
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

theorem Glo_sq_sum_abs (x : Fin 2 → ℝ) : (|x 0| + |x 1|) ^ 2 ≤ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  nlinarith [sq_abs (x 0), sq_abs (x 1), sq_nonneg (|x 0| - |x 1|)]

theorem Glo_sum_abs_bound (x : Fin 2 → ℝ) : |x 0| + |x 1| ≤ 1 + 2 * (x 0 ^ 2 + x 1 ^ 2) := by
  have h1 : |x 0| + |x 1| ≤ 1 + (|x 0| + |x 1|) ^ 2 := by
    nlinarith [sq_nonneg (|x 0| + |x 1| - 1 / 2)]
  linarith [Glo_sq_sum_abs x]

theorem Glo_G_bound (c : Fin 2 → Fin 2 → ℝ) (ξ η : Fin 2 → ℝ) {A p : ℝ} (hA : 0 ≤ A)
    (hc : ∀ i j, |c i j| ≤ A) (hη : ∀ j, |η j| ≤ A) (hN : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ A * p) :
    |∑ i, ∑ j, c i j * ξ i * η j| ≤ 2 * A ^ 2 * (1 + 2 * A * p) := by
  have h1 := Glo_bilin_bound c ξ η hc
  have h2 : |η 0| + |η 1| ≤ 2 * A := by linarith [hη 0, hη 1]
  have h3 := Glo_sum_abs_bound ξ
  have hb : 0 ≤ 1 + 2 * (A * p) := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  calc |∑ i, ∑ j, c i j * ξ i * η j| ≤ A * ((|ξ 0| + |ξ 1|) * (|η 0| + |η 1|)) := h1
    _ ≤ A * ((1 + 2 * (A * p)) * (2 * A)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact mul_le_mul (by linarith) h2 (by positivity) hb
    _ = 2 * A ^ 2 * (1 + 2 * A * p) := by ring

theorem Glo_R_bound (c : Fin 2 → Fin 2 → ℝ) (ξ : Fin 2 → ℝ) {A p : ℝ} (hA : 0 ≤ A)
    (hc : ∀ i j, |c i j| ≤ A) (hN : ξ 0 ^ 2 + ξ 1 ^ 2 ≤ A * p) :
    |∑ i, ∑ j, c i j * ξ i * ξ j| ≤ 2 * A ^ 2 * p := by
  have h1 := Glo_bilin_bound c ξ ξ hc
  have h2 := Glo_sq_sum_abs ξ
  calc _ ≤ A * ((|ξ 0| + |ξ 1|) * (|ξ 0| + |ξ 1|)) := h1
    _ ≤ A * (2 * (A * p)) := by
        apply mul_le_mul_of_nonneg_left _ hA
        nlinarith
    _ = 2 * A ^ 2 * p := by ring

theorem Glo_q_alg {A E2 k ε ε4 L S p κ G R q : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hεE : ε ≤ E2)
    (hε4 : ε4 = ε ^ 2) (hL : L ≤ 0) (hS : 0 ≤ S) (hp : 0 ≤ p) (hκ : |κ| ≤ A)
    (hG : |G| ≤ 2 * A ^ 2 * (1 + 2 * A * p)) (hR : |R| ≤ 2 * A ^ 2 * p) (hq : ε * p = q) :
    ε * L - 2 * ε4 * S - 2 * k * ε * p + 6 * ε4 * κ * p - 2 * ε4 * G - ε4 * R ≤
      (2 * |k| + 6 * E2 * A + 8 * A ^ 3 * E2 + 2 * A ^ 2 * E2) * q + 4 * A ^ 2 * E2 ^ 2 := by
  subst hε4 hq
  have hE2 : 0 < E2 := hε.trans_le hεE
  have hq0 : 0 ≤ ε * p := mul_nonneg hε.le hp
  have h1 : ε * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hL
  have h2 : 0 ≤ ε ^ 2 * S := by positivity
  have h3 : -(2 * k * ε * p) ≤ 2 * |k| * (ε * p) := by
    have := neg_abs_le k
    nlinarith
  have h4 : 6 * ε ^ 2 * κ * p ≤ 6 * E2 * A * (ε * p) := by
    have hκ' : κ ≤ A := (le_abs_self κ).trans hκ
    have e1 : ε * κ ≤ ε * A := mul_le_mul_of_nonneg_left hκ' hε.le
    have e2 : ε * A ≤ E2 * A := mul_le_mul_of_nonneg_right hεE hA
    have e3 : ε * κ * (ε * p) ≤ E2 * A * (ε * p) := mul_le_mul_of_nonneg_right (e1.trans e2) hq0
    nlinarith
  have h5 : -(2 * ε ^ 2 * G) ≤ 4 * A ^ 2 * E2 ^ 2 + 8 * A ^ 3 * E2 * (ε * p) := by
    have hG' : -G ≤ 2 * A ^ 2 * (1 + 2 * A * p) := (neg_le_abs G).trans hG
    have e1 : -(2 * ε ^ 2 * G) ≤ 2 * ε ^ 2 * (2 * A ^ 2 * (1 + 2 * A * p)) := by
      have : 0 ≤ 2 * ε ^ 2 := by positivity
      nlinarith
    have e2 : ε ^ 2 ≤ E2 ^ 2 := by nlinarith
    have e2' : A ^ 2 * ε ^ 2 ≤ A ^ 2 * E2 ^ 2 := mul_le_mul_of_nonneg_left e2 (by positivity)
    have e3 : A ^ 3 * ε * (ε * p) ≤ A ^ 3 * E2 * (ε * p) := by
      apply mul_le_mul_of_nonneg_right _ hq0
      exact mul_le_mul_of_nonneg_left hεE (by positivity)
    nlinarith
  have h6 : -(ε ^ 2 * R) ≤ 2 * A ^ 2 * E2 * (ε * p) := by
    have hR' : -R ≤ 2 * A ^ 2 * p := (neg_le_abs R).trans hR
    have e1 : -(ε ^ 2 * R) ≤ ε ^ 2 * (2 * A ^ 2 * p) := by
      have : 0 ≤ ε ^ 2 := by positivity
      nlinarith
    have e3 : A ^ 2 * ε * (ε * p) ≤ A ^ 2 * E2 * (ε * p) := by
      apply mul_le_mul_of_nonneg_right _ hq0
      exact mul_le_mul_of_nonneg_left hεE (by positivity)
    nlinarith
  nlinarith

theorem Glo_F_alg {A E2 P₁ k ε v ℓ κ Lv Lp H G R p : ℝ} (hε : 0 < ε)
    (hεE : ε ≤ E2) (hp0 : 0 ≤ p) (hp : p ≤ P₁)
    (hLF : -1 * Lv + 8 * E2 * Lp ≤ 0) (hH : ℓ ^ 2 ≤ 2 * H) (hκ : |κ| ≤ A)
    (hG : |G| ≤ 2 * A ^ 2 * (1 + 2 * A * P₁)) (hR : |R| ≤ 2 * A ^ 2 * P₁)
    (hv : v = k + ε * (ℓ - κ)) :
    -(ε * Lv - 2 * v * (v - k)) + 8 * E2 * (ε * (Lp - 2 * H - 2 * G - R) - 4 * (v - k) * p) ≤
      ((8 * E2 ^ 2 * A ^ 2 + 32 * E2 ^ 2 * A ^ 2 * (1 + 2 * A * P₁) + 16 * E2 ^ 2 * A ^ 2 * P₁)
        + (2 * |k| + 32 * E2 * P₁) ^ 2) - (k - v) ^ 2 / 2 := by
  have hE2 : 0 < E2 := hε.trans_le hεE
  set u := v - k with hu
  have hid : -(ε * Lv - 2 * v * (v - k)) + 8 * E2 * (ε * (Lp - 2 * H - 2 * G - R) - 4 * u * p)
      = ε * (-1 * Lv + 8 * E2 * Lp) + 2 * v * (v - k) - 8 * E2 * (ε * (2 * H))
        - 8 * E2 * (ε * (2 * G)) - 8 * E2 * (ε * R) - 8 * E2 * (4 * u * p) := by ring
  rw [hid]
  have h1 : ε * (-1 * Lv + 8 * E2 * Lp) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hLF
  have hm : ε * ℓ = u + ε * κ := by rw [hu, hv]; ring
  have hεℓ : (ε * ℓ) ^ 2 ≤ E2 * (ε * ℓ ^ 2) := by
    have e : (ε * ℓ) ^ 2 = ε * (ε * ℓ ^ 2) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hεE (by positivity)
  have hεκ : (ε * κ) ^ 2 ≤ E2 ^ 2 * A ^ 2 := by
    have h : |ε * κ| ≤ E2 * A := by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_mul hεE hκ (abs_nonneg _) hE2.le
    have h0 : 0 ≤ |ε * κ| := abs_nonneg _
    have : |ε * κ| ^ 2 ≤ (E2 * A) ^ 2 := by gcongr
    rw [sq_abs] at this
    linarith
  have hsq : u ^ 2 / 2 - (ε * κ) ^ 2 ≤ (u + ε * κ) ^ 2 := by
    nlinarith [sq_nonneg (u + 2 * (ε * κ))]
  have hmain : 4 * u ^ 2 - 8 * E2 ^ 2 * A ^ 2 ≤ 8 * E2 * (ε * ℓ ^ 2) := by
    rw [hm] at hεℓ
    linarith
  have hHt : 8 * E2 * (ε * ℓ ^ 2) ≤ 8 * E2 * (ε * (2 * H)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hH hε.le
  have hGt : -(8 * E2 * (ε * (2 * G))) ≤ 16 * E2 ^ 2 * (2 * A ^ 2 * (1 + 2 * A * P₁)) := by
    have e1 : -G ≤ |G| := neg_le_abs G
    have e2 : ε * (-G) ≤ E2 * |G| :=
      (mul_le_mul_of_nonneg_left e1 hε.le).trans (mul_le_mul_of_nonneg_right hεE (abs_nonneg G))
    have e3 : E2 * |G| ≤ E2 * (2 * A ^ 2 * (1 + 2 * A * P₁)) :=
      mul_le_mul_of_nonneg_left hG hE2.le
    have e4 : 16 * E2 * (ε * (-G)) ≤ 16 * E2 * (E2 * (2 * A ^ 2 * (1 + 2 * A * P₁))) :=
      mul_le_mul_of_nonneg_left (e2.trans e3) (by positivity)
    linarith
  have hRt : -(8 * E2 * (ε * R)) ≤ 8 * E2 ^ 2 * (2 * A ^ 2 * P₁) := by
    have e1 : -R ≤ |R| := neg_le_abs R
    have e2 : ε * (-R) ≤ E2 * |R| :=
      (mul_le_mul_of_nonneg_left e1 hε.le).trans (mul_le_mul_of_nonneg_right hεE (abs_nonneg R))
    have e3 : E2 * |R| ≤ E2 * (2 * A ^ 2 * P₁) := mul_le_mul_of_nonneg_left hR hE2.le
    have e4 : 8 * E2 * (ε * (-R)) ≤ 8 * E2 * (E2 * (2 * A ^ 2 * P₁)) :=
      mul_le_mul_of_nonneg_left (e2.trans e3) (by positivity)
    linarith
  have hpt : -(8 * E2 * (4 * u * p)) ≤ 32 * E2 * P₁ * |u| := by
    have e1 : -u * p ≤ |u| * P₁ := by
      have : -u ≤ |u| := neg_le_abs u
      calc -u * p ≤ |u| * p := mul_le_mul_of_nonneg_right this hp0
        _ ≤ |u| * P₁ := mul_le_mul_of_nonneg_left hp (abs_nonneg u)
    have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0:ℝ) ≤ 32 * E2)
    linarith
  have hvt : 2 * v * (v - k) ≤ 2 * u ^ 2 + 2 * |k| * |u| := by
    have e : 2 * v * (v - k) = 2 * u ^ 2 + 2 * k * u := by rw [hu]; ring
    rw [e]
    have : k * u ≤ |k| * |u| := by rw [← abs_mul]; exact le_abs_self _
    linarith
  have hD : (2 * |k| + 32 * E2 * P₁) * |u| ≤ (2 * |k| + 32 * E2 * P₁) ^ 2 + u ^ 2 / 4 := by
    nlinarith [sq_nonneg ((2 * |k| + 32 * E2 * P₁) - |u| / 2), sq_abs u]
  have hku : (k - v) ^ 2 = u ^ 2 := by rw [hu]; ring
  rw [hku]
  linarith [sq_nonneg u]

end GloAlgebra

section GloCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single quantity bounding all chart coefficients that enter the estimates. -/
noncomputable def Glo_m (b : Module.Basis (Fin 2) ℝ E) (P : Fin 2 → Fin 2 → E → ℝ)
    (Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ) (κ : E → ℝ) (z : E) : ℝ :=
  (∑ i, ∑ j, |P i j z|) + (∑ j, |dd κ (b j) z|) + (∑ i, ∑ j, |bochnerR b P Γ z i j|) + |κ z|
    + (P 0 0 z + P 1 1 z) / (P 0 0 z * P 1 1 z - P 0 1 z * P 1 0 z)

theorem Glo_bochnerR_contDiffOn {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} (hc : CoeffHyp b P Γ Ω) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => bochnerR b P Γ z k l) Ω := by
  have hΩ := hc.isOpen
  have hQ : ∀ l, ContDiffOn ℝ ∞ (lapQ P Γ l) Ω := by
    intro l
    show ContDiffOn ℝ ∞ (fun z => -∑ a, ∑ c, P a c z * Γ a c l z) Ω
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro c _
    exact (hc.P_smooth a c).mul (hc.Γ_smooth a c l)
  unfold bochnerR
  refine ((Glo_lapOp_contDiffOn hΩ hc.P_smooth hc.Γ_smooth (hc.P_smooth k l)).sub ?_).sub ?_
  · apply ContDiffOn.mul contDiffOn_const
    apply ContDiffOn.sum
    intro i _
    exact (hc.P_smooth i k).mul (Glo_dd_contDiffOn (hQ l) hΩ (b i))
  · apply ContDiffOn.mul contDiffOn_const
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    apply ContDiffOn.sum
    intro a _
    apply ContDiffOn.sum
    intro c _
    exact (((hc.P_smooth i a).mul (hc.P_smooth j c)).mul (hc.Γ_smooth i j k)).mul
      (hc.Γ_smooth a c l)

theorem Glo_m_contOn {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} {κ : E → ℝ} (hc : CoeffHyp b P Γ Ω)
    (hκ : ContDiffOn ℝ ∞ κ Ω) : ContinuousOn (Glo_m b P Γ κ) Ω := by
  have hΩ := hc.isOpen
  have hPc : ∀ i j, ContinuousOn (P i j) Ω := fun i j => (hc.P_smooth i j).continuousOn
  have h1 : ContinuousOn (fun z => ∑ i, ∑ j, |P i j z|) Ω :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j _ => (hPc i j).abs))
  have h2 : ContinuousOn (fun z => ∑ j, |dd κ (b j) z|) Ω :=
    continuousOn_finsetSum _ (fun j _ => (Glo_dd_contDiffOn hκ hΩ (b j)).continuousOn.abs)
  have h3 : ContinuousOn (fun z => ∑ i, ∑ j, |bochnerR b P Γ z i j|) Ω :=
    continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _
      (fun j _ => (Glo_bochnerR_contDiffOn hc i j).continuousOn.abs))
  have h4 : ContinuousOn (fun z => |κ z|) Ω := hκ.continuousOn.abs
  have h5 : ContinuousOn
      (fun z => (P 0 0 z + P 1 1 z) / (P 0 0 z * P 1 1 z - P 0 1 z * P 1 0 z)) Ω := by
    refine ((hPc 0 0).add (hPc 1 1)).div
      (((hPc 0 0).mul (hPc 1 1)).sub ((hPc 0 1).mul (hPc 1 0))) ?_
    intro z hz
    exact (Glo_det_pos (fun i j => P i j z) (hc.P_symm 0 1 z hz) (hc.P_pos z hz)).2.2.ne'
  exact (((h1.add h2).add h3).add h4).add h5

theorem Glo_le_sum2 (f : Fin 2 → Fin 2 → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : Fin 2) :
    f i j ≤ ∑ i, ∑ j, f i j := by
  have h1 : f i j ≤ ∑ j, f i j :=
    Finset.single_le_sum (f := fun j => f i j) (fun j _ => hf i j) (Finset.mem_univ j)
  have h2 : ∑ j, f i j ≤ ∑ i, ∑ j, f i j :=
    Finset.single_le_sum (f := fun i => ∑ j, f i j)
      (fun i _ => Finset.sum_nonneg (fun j _ => hf i j)) (Finset.mem_univ i)
  exact h1.trans h2

theorem Glo_m_bounds {b : Module.Basis (Fin 2) ℝ E} {P : Fin 2 → Fin 2 → E → ℝ}
    {Γ : Fin 2 → Fin 2 → Fin 2 → E → ℝ} {Ω : Set E} {κ : E → ℝ} (hc : CoeffHyp b P Γ Ω)
    {z : E} (hz : z ∈ Ω) {A : ℝ} (hm : Glo_m b P Γ κ z ≤ A) :
    (∀ i j, |P i j z| ≤ A) ∧ (∀ j, |dd κ (b j) z| ≤ A) ∧
      (∀ i j, |bochnerR b P Γ z i j| ≤ A) ∧ |κ z| ≤ A ∧
      ∀ ξ : Fin 2 → ℝ, ξ 0 ^ 2 + ξ 1 ^ 2 ≤ A * ∑ i, ∑ j, P i j z * ξ i * ξ j := by
  obtain ⟨ha, hc', hdet⟩ :=
    Glo_det_pos (fun i j => P i j z) (hc.P_symm 0 1 z hz) (hc.P_pos z hz)
  have hr : 0 ≤ (P 0 0 z + P 1 1 z) / (P 0 0 z * P 1 1 z - P 0 1 z * P 1 0 z) :=
    div_nonneg (by linarith) hdet.le
  have s1 : 0 ≤ ∑ i, ∑ j, |P i j z| :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have s2 : 0 ≤ ∑ j, |dd κ (b j) z| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have s3 : 0 ≤ ∑ i, ∑ j, |bochnerR b P Γ z i j| :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => abs_nonneg _))
  have s4 : 0 ≤ |κ z| := abs_nonneg _
  unfold Glo_m at hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have := Glo_le_sum2 (fun i j => |P i j z|) (fun _ _ => abs_nonneg _) i j
    linarith
  · intro j
    have : |dd κ (b j) z| ≤ ∑ j, |dd κ (b j) z| :=
      Finset.single_le_sum (f := fun j => |dd κ (b j) z|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    linarith
  · intro i j
    have := Glo_le_sum2 (fun i j => |bochnerR b P Γ z i j|) (fun _ _ => abs_nonneg _) i j
    linarith
  · linarith
  · intro ξ
    have h1 := Glo_pos_bound (fun i j => P i j z) (hc.P_symm 0 1 z hz) (hc.P_pos z hz) ξ
    have h2 := Glo_quad_nonneg (fun i j => P i j z) (hc.P_pos z hz) ξ
    have h3 : (P 0 0 z + P 1 1 z) / (P 0 0 z * P 1 1 z - P 0 1 z * P 1 0 z) ≤ A := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h3 h2)

end GloCoeff

section GloCompact

/-- Local bounds on a compact space give a uniform bound. -/
theorem Glo_uniform {M : Type*} [TopologicalSpace M] [CompactSpace M] (G : M → ℝ → Prop)
    (hmono : ∀ y A A', G y A → A ≤ A' → G y A') (hloc : ∀ x, ∃ A, ∀ᶠ y in 𝓝 x, G y A) :
    ∃ A, 0 ≤ A ∧ ∀ y, G y A := by
  choose A hA using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | G y (A x)})
    (fun x _ => hA x)
  refine ⟨∑ x ∈ t, |A x|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), fun y => ?_⟩
  have hy : y ∈ ⋃ x ∈ t, {y | G y (A x)} := ht (mem_univ y)
  rw [mem_iUnion₂] at hy
  obtain ⟨x, hx, hGx⟩ := hy
  exact hmono y _ _ hGx ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun x => |A x|) (fun _ _ => abs_nonneg _) hx))

theorem Glo_shift_cont {M : Type*} [TopologicalSpace M] {G : ℝ → M → ℝ} {T t₁ : ℝ}
    (hG : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Ioo 0 T ×ˢ univ)) (ht₁ : 0 < t₁) :
    ContinuousOn (fun q : ℝ × M => G (t₁ + q.1) q.2) (Ico 0 (T - t₁) ×ˢ univ) := by
  have hf : Continuous (fun q : ℝ × M => (t₁ + q.1, q.2)) := by fun_prop
  refine hG.comp hf.continuousOn ?_
  intro q hq
  refine ⟨⟨?_, ?_⟩, mem_univ _⟩
  · show 0 < t₁ + q.1
    linarith [hq.1.1]
  · show t₁ + q.1 < T
    linarith [hq.1.2]

theorem Glo_init_bound {M : Type*} [TopologicalSpace M] [CompactSpace M] {G : ℝ → M → ℝ}
    {T t₁ : ℝ} (hG : ContinuousOn (fun q : ℝ × M => G q.1 q.2) (Ioo 0 T ×ˢ univ))
    (ht : t₁ ∈ Ioo 0 T) : ∃ B, ∀ y, G t₁ y ≤ B := by
  have hc : Continuous (G t₁) :=
    hG.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨ht, mem_univ _⟩)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨B, fun y => (le_abs_self _).trans (by simpa using hB y (mem_univ y))⟩

end GloCompact

section GloSetupSec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M]

/-- Abstract chart data for the maximum principle arguments: a family of charts `φ x` around
every point, chart coefficients, the chart solutions, and chart-independent global functions
`pf` (the squared gradient) and `Lf` (the Laplacian) of the time slices. -/
structure Glo_Setup (b : Module.Basis (Fin 2) ℝ E) (φ : M → PartialEquiv M E)
    (P : M → Fin 2 → Fin 2 → E → ℝ) (Γ : M → Fin 2 → Fin 2 → Fin 2 → E → ℝ) (K : M → ℝ)
    (k T : ℝ) (w pf Lf : ℝ → M → ℝ) : Prop where
  src_open : ∀ x, IsOpen (φ x).source
  mem_src : ∀ x, x ∈ (φ x).source
  cont : ∀ x, ContinuousOn (φ x) (φ x).source
  coef : ∀ x, CoeffHyp b (P x) (Γ x) (φ x).target
  κ_smooth : ∀ x, ContDiffOn ℝ ∞ (fun z => K ((φ x).symm z)) (φ x).target
  sol : ∀ x, ChartSol b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (φ x).target 0 T
    (fun t z => w t ((φ x).symm z))
  hp : ∀ t ∈ Ioo 0 T, ∀ x, ∀ z ∈ (φ x).target,
    gradSq b (P x) (fun z' => w t ((φ x).symm z')) z = pf t ((φ x).symm z)
  hL : ∀ t ∈ Ioo 0 T, ∀ x, ∀ z ∈ (φ x).target,
    lapOp b (P x) (Γ x) (fun z' => w t ((φ x).symm z')) z = Lf t ((φ x).symm z)

/-- `q = e^{-2w}|dw|²`. -/
noncomputable def Glo_q (w pf : ℝ → M → ℝ) (t : ℝ) (y : M) : ℝ :=
  Real.exp (-2 * w t y) * pf t y

/-- `v = ∂ₜw = k + e^{-2w}(Δw - K)`. -/
noncomputable def Glo_v (k : ℝ) (K : M → ℝ) (w Lf : ℝ → M → ℝ) (t : ℝ) (y : M) : ℝ :=
  k + Real.exp (-2 * w t y) * (Lf t y - K y)

/-- `F = -v + β|dw|²`. -/
noncomputable def Glo_F (β k : ℝ) (K : M → ℝ) (w pf Lf : ℝ → M → ℝ) (t : ℝ) (y : M) : ℝ :=
  -Glo_v k K w Lf t y + β * pf t y

namespace Glo_Setup

variable {b : Module.Basis (Fin 2) ℝ E} {φ : M → PartialEquiv M E}
  {P : M → Fin 2 → Fin 2 → E → ℝ} {Γ : M → Fin 2 → Fin 2 → Fin 2 → E → ℝ} {K : M → ℝ}
  {k T : ℝ} {w pf Lf : ℝ → M → ℝ}

theorem Wsmooth (S : Glo_Setup b φ P Γ K k T w pf Lf) (x : M) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ContDiffOn ℝ ∞ (fun z => w t ((φ x).symm z)) (φ x).target :=
  Glo_slice_contDiffOn (W := fun t z => w t ((φ x).symm z)) (S.sol x).1 ht

theorem v_eq (S : Glo_Setup b φ P Γ K k T w pf Lf) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    {z : E} (hz : z ∈ (φ x).target) :
    vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (fun t z => w t ((φ x).symm z)) t z =
      Glo_v k K w Lf t ((φ x).symm z) := by
  simp only [vfun, Glo_v]
  rw [S.hL t ht x z hz]

theorem q_eq (S : Glo_Setup b φ P Γ K k T w pf Lf) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : M)
    {z : E} (hz : z ∈ (φ x).target) :
    Real.exp (-2 * w t ((φ x).symm z)) * gradSq b (P x) (fun z' => w t ((φ x).symm z')) z =
      Glo_q w pf t ((φ x).symm z) := by
  rw [S.hp t ht x z hz]
  rfl

theorem pf_nonneg (S : Glo_Setup b φ P Γ K k T w pf Lf) {t : ℝ} (ht : t ∈ Ioo 0 T) (y : M) :
    0 ≤ pf t y := by
  have hz : φ y y ∈ (φ y).target := (φ y).map_source (S.mem_src y)
  have h := S.hp t ht y (φ y y) hz
  rw [(φ y).left_inv (S.mem_src y)] at h
  rw [← h]
  exact Glo_quad_nonneg (fun i j => P y i j (φ y y)) ((S.coef y).P_pos _ hz) _

theorem contOn_of_charts (S : Glo_Setup b φ P Γ K k T w pf Lf) {F : ℝ → M → ℝ}
    (f : M → ℝ → E → ℝ)
    (hf : ∀ x, ContinuousOn (fun q : ℝ × E => f x q.1 q.2) (Ioo 0 T ×ˢ (φ x).target))
    (hrel : ∀ x, ∀ t ∈ Ioo 0 T, ∀ y ∈ (φ x).source, F t y = f x t (φ x y)) :
    ContinuousOn (fun q : ℝ × M => F q.1 q.2) (Ioo 0 T ×ˢ univ) := by
  rintro ⟨t, y⟩ hq
  have hU : Ioo 0 T ×ˢ (φ y).source ∈ 𝓝 (t, y) :=
    (isOpen_Ioo.prod (S.src_open y)).mem_nhds ⟨hq.1, S.mem_src y⟩
  have hg : ContinuousOn (fun q : ℝ × M => f y q.1 (φ y q.2)) (Ioo 0 T ×ˢ (φ y).source) := by
    refine (hf y).comp (continuousOn_fst.prodMk ((S.cont y).comp continuousOn_snd ?_)) ?_
    · intro q hq
      exact hq.2
    · intro q hq
      exact ⟨hq.1, (φ y).map_source hq.2⟩
  have hca : ContinuousAt (fun q : ℝ × M => f y q.1 (φ y q.2)) (t, y) := hg.continuousAt hU
  refine (hca.congr ?_).continuousWithinAt
  filter_upwards [hU] with q hq
  exact (hrel y q.1 hq.1 q.2 hq.2).symm

theorem w_cont (S : Glo_Setup b φ P Γ K k T w pf Lf) :
    ContinuousOn (fun q : ℝ × M => w q.1 q.2) (Ioo 0 T ×ˢ univ) := by
  refine S.contOn_of_charts (fun x t z => w t ((φ x).symm z))
    (fun x => (S.sol x).1.continuousOn) ?_
  intro x t _ y hy
  simp only [(φ x).left_inv hy]

theorem pf_cont (S : Glo_Setup b φ P Γ K k T w pf Lf) :
    ContinuousOn (fun q : ℝ × M => pf q.1 q.2) (Ioo 0 T ×ˢ univ) := by
  refine S.contOn_of_charts
    (fun x t z => gradSq b (P x) (fun z' => w t ((φ x).symm z')) z) ?_ ?_
  · intro x
    have h := Glo_gradSq_joint (b := b) (W := fun t z => w t ((φ x).symm z))
      (isOpen_Ioo.prod (S.coef x).isOpen) (fun q hq => hq.2)
      (fun i j => ((S.coef x).P_smooth i j).continuousOn) (S.sol x).1
    exact h
  · intro x t ht y hy
    rw [S.hp t ht x (φ x y) ((φ x).map_source hy), (φ x).left_inv hy]

theorem q_cont (S : Glo_Setup b φ P Γ K k T w pf Lf) :
    ContinuousOn (fun q : ℝ × M => Glo_q w pf q.1 q.2) (Ioo 0 T ×ˢ univ) :=
  ((Real.continuous_exp.comp_continuousOn (continuousOn_const.mul S.w_cont))).mul S.pf_cont

theorem unif [CompactSpace M] (S : Glo_Setup b φ P Γ K k T w pf Lf) :
    ∃ A, 0 ≤ A ∧ ∀ y, ∃ x, y ∈ (φ x).source ∧
      Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z)) (φ x y) ≤ A := by
  apply Glo_uniform
  · rintro y A A' ⟨x, hx, hm⟩ hAA'
    exact ⟨x, hx, hm.trans hAA'⟩
  · intro x
    refine ⟨Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z)) (φ x x) + 1, ?_⟩
    have hz : φ x x ∈ (φ x).target := (φ x).map_source (S.mem_src x)
    have hm : ContinuousAt (Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z))) (φ x x) :=
      (Glo_m_contOn (S.coef x) (S.κ_smooth x)).continuousAt ((S.coef x).isOpen.mem_nhds hz)
    have hφ : ContinuousAt (φ x) x :=
      (S.cont x).continuousAt ((S.src_open x).mem_nhds (S.mem_src x))
    have hc := hm.comp hφ
    filter_upwards [(S.src_open x).mem_nhds (S.mem_src x),
      hc.eventually_lt_const (lt_add_one _)] with y hy hlt
    exact ⟨x, hy, hlt.le⟩

variable [FiniteDimensional ℝ E]

theorem v_cont (S : Glo_Setup b φ P Γ K k T w pf Lf) :
    ContinuousOn (fun q : ℝ × M => Glo_v k K w Lf q.1 q.2) (Ioo 0 T ×ˢ univ) := by
  refine S.contOn_of_charts
    (fun x t z => vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k
      (fun t z => w t ((φ x).symm z)) t z) ?_ ?_
  · intro x
    exact (vfun_smooth (S.coef x) (S.κ_smooth x) (S.sol x)).continuousOn
  · intro x t ht y hy
    rw [S.v_eq ht x ((φ x).map_source hy), (φ x).left_inv hy]

theorem F_cont (S : Glo_Setup b φ P Γ K k T w pf Lf) (β : ℝ) :
    ContinuousOn (fun q : ℝ × M => Glo_F β k K w pf Lf q.1 q.2) (Ioo 0 T ×ˢ univ) :=
  S.v_cont.neg.add (continuousOn_const.mul S.pf_cont)


/-- At a spatial maximum of `q`, `∂ₜq ≤ A₁ q + B₁`. -/
theorem q_step (S : Glo_Setup b φ P Γ K k T w pf Lf) {A C : ℝ} (hA : 0 ≤ A)
    (hunif : ∀ y, ∃ x, y ∈ (φ x).source ∧
      Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z)) (φ x y) ≤ A)
    (hC : ∀ t : ℝ, 0 < t → t < T → ∀ x : M, |w t x| ≤ C)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {y : M} (hmax : ∀ y', Glo_q w pf t y' ≤ Glo_q w pf t y) :
    ∃ d, HasDerivAt (fun s => Glo_q w pf s y) d t ∧
      d ≤ (2 * |k| + 6 * Real.exp (2 * C) * A + 8 * A ^ 3 * Real.exp (2 * C)
        + 2 * A ^ 2 * Real.exp (2 * C)) * Glo_q w pf t y
        + 4 * A ^ 2 * Real.exp (2 * C) ^ 2 := by
  obtain ⟨x, hyx, hm⟩ := hunif y
  have hc := S.coef x
  have hΩ := hc.isOpen
  have hz : φ x y ∈ (φ x).target := (φ x).map_source hyx
  have hzy : (φ x).symm (φ x y) = y := (φ x).left_inv hyx
  obtain ⟨hPb, hdκ, hRb, hκb, hpos⟩ := Glo_m_bounds hc hz hm
  have hWs := S.Wsmooth x ht
  have hfq : ContDiffOn ℝ ∞ (fun z => Real.exp (-2 * w t ((φ x).symm z)) *
      gradSq b (P x) (fun z' => w t ((φ x).symm z')) z) (φ x).target :=
    (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hWs)).mul
      (Glo_gradSq_contDiffOn hΩ hc.P_smooth hWs)
  have hloc : IsLocalMax (fun z => Real.exp (-2 * w t ((φ x).symm z)) *
      gradSq b (P x) (fun z' => w t ((φ x).symm z')) z) (φ x y) := by
    filter_upwards [hΩ.mem_nhds hz] with z hz'
    rw [S.q_eq ht x hz', S.q_eq ht x hz, hzy]
    exact hmax _
  have hlap := Glo_lapOp_nonpos hc hfq hz hloc
  have hder := qfun_evolution hc (S.κ_smooth x) (S.sol x) ht hz
  have hev : (fun s => Glo_q w pf s y) =ᶠ[𝓝 t] fun s =>
      Real.exp (-2 * w s ((φ x).symm (φ x y))) *
        gradSq b (P x) (fun z' => w s ((φ x).symm z')) (φ x y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [S.q_eq hs x hz, hzy]
  refine ⟨_, hder.congr_of_eventuallyEq hev, ?_⟩
  have hwC : |w t y| ≤ C := hC t ht.1 ht.2 y
  refine Glo_q_alg (A := A) (E2 := Real.exp (2 * C)) hA (Real.exp_pos _) ?_ ?_ hlap ?_ ?_ ?_
    ?_ ?_ ?_
  · rw [hzy]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (w t y)])
  · rw [sq, ← Real.exp_add]
    ring_nf
  · exact sqTerm_nonneg (fun i j => P x i j (φ x y)) (fun i j => hc.P_symm i j _ hz)
      (hc.P_pos _ hz) (hess b (Γ x) (fun z => w t ((φ x).symm z)) (φ x y))
      (fun i j => Glo_hess_symm hΩ hc.Γ_symm hWs hz i j)
      (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y))
  · exact Glo_quad_nonneg (fun i j => P x i j (φ x y)) (hc.P_pos _ hz) _
  · exact hκb
  · exact Glo_G_bound (fun i j => P x i j (φ x y))
      (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y))
      (fun j => dd (fun z => K ((φ x).symm z)) (b j) (φ x y)) hA hPb hdκ
      (hpos (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y)))
  · exact Glo_R_bound (fun i j => bochnerR b (P x) (Γ x) (φ x y) i j)
      (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y)) hA hRb
      (hpos (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y)))
  · rw [S.q_eq ht x hz, hzy]

/-- At a spatial maximum of `v`, `∂ₜv ≤ -2 v (v - k)`. -/
theorem v_step (S : Glo_Setup b φ P Γ K k T w pf Lf) {t : ℝ} (ht : t ∈ Ioo 0 T) {y : M}
    (hmax : ∀ y', Glo_v k K w Lf t y' ≤ Glo_v k K w Lf t y) :
    ∃ d, HasDerivAt (fun s => Glo_v k K w Lf s y) d t ∧
      d ≤ -2 * Glo_v k K w Lf t y * (Glo_v k K w Lf t y - k) := by
  have hyx := S.mem_src y
  have hc := S.coef y
  have hΩ := hc.isOpen
  have hz : φ y y ∈ (φ y).target := (φ y).map_source hyx
  have hzy : (φ y).symm (φ y y) = y := (φ y).left_inv hyx
  have hfv : ContDiffOn ℝ ∞ (vfun b (P y) (Γ y) (fun z => K ((φ y).symm z)) k
      (fun t z => w t ((φ y).symm z)) t) (φ y).target :=
    Glo_slice_contDiffOn (W := vfun b (P y) (Γ y) (fun z => K ((φ y).symm z)) k
      (fun t z => w t ((φ y).symm z))) (vfun_smooth hc (S.κ_smooth y) (S.sol y)) ht
  have hloc : IsLocalMax (vfun b (P y) (Γ y) (fun z => K ((φ y).symm z)) k
      (fun t z => w t ((φ y).symm z)) t) (φ y y) := by
    filter_upwards [hΩ.mem_nhds hz] with z hz'
    rw [S.v_eq ht y hz', S.v_eq ht y hz, hzy]
    exact hmax _
  have hlap := Glo_lapOp_nonpos hc hfv hz hloc
  have hder := vfun_evolution hc (S.κ_smooth y) (S.sol y) ht hz
  have hev : (fun s => Glo_v k K w Lf s y) =ᶠ[𝓝 t] fun s => vfun b (P y) (Γ y)
      (fun z => K ((φ y).symm z)) k (fun t z => w t ((φ y).symm z)) s (φ y y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [S.v_eq hs y hz, hzy]
  refine ⟨_, hder.congr_of_eventuallyEq hev, ?_⟩
  have h1 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (-2 * w t ((φ y).symm (φ y y)))).le
    hlap
  rw [S.v_eq ht y hz, hzy] at *
  linarith

/-- At a spatial maximum of `F = -v + β p` (with `β = 8 e^{2C}`) and with `p ≤ P₁`,
`∂ₜF ≤ D - (k - v)² / 2`. -/
theorem F_step (S : Glo_Setup b φ P Γ K k T w pf Lf) {A C P₁ : ℝ} (hA : 0 ≤ A)
    (hunif : ∀ y, ∃ x, y ∈ (φ x).source ∧
      Glo_m b (P x) (Γ x) (fun z => K ((φ x).symm z)) (φ x y) ≤ A)
    (hC : ∀ t : ℝ, 0 < t → t < T → ∀ x : M, |w t x| ≤ C)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (hpb : ∀ y, pf t y ≤ P₁) {y : M}
    (hmax : ∀ y', Glo_F (8 * Real.exp (2 * C)) k K w pf Lf t y' ≤
      Glo_F (8 * Real.exp (2 * C)) k K w pf Lf t y) :
    ∃ d, HasDerivAt (fun s => Glo_F (8 * Real.exp (2 * C)) k K w pf Lf s y) d t ∧
      d ≤ ((8 * Real.exp (2 * C) ^ 2 * A ^ 2
        + 32 * Real.exp (2 * C) ^ 2 * A ^ 2 * (1 + 2 * A * P₁)
        + 16 * Real.exp (2 * C) ^ 2 * A ^ 2 * P₁) + (2 * |k| + 32 * Real.exp (2 * C) * P₁) ^ 2)
        - (k - Glo_v k K w Lf t y) ^ 2 / 2 := by
  obtain ⟨x, hyx, hm⟩ := hunif y
  have hc := S.coef x
  have hΩ := hc.isOpen
  have hz : φ x y ∈ (φ x).target := (φ x).map_source hyx
  have hzy : (φ x).symm (φ x y) = y := (φ x).left_inv hyx
  obtain ⟨hPb, hdκ, hRb, hκb, hpos⟩ := Glo_m_bounds hc hz hm
  have hWs := S.Wsmooth x ht
  have hfv : ContDiffOn ℝ ∞ (vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k
      (fun t z => w t ((φ x).symm z)) t) (φ x).target :=
    Glo_slice_contDiffOn (W := vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k
      (fun t z => w t ((φ x).symm z))) (vfun_smooth hc (S.κ_smooth x) (S.sol x)) ht
  have hfp : ContDiffOn ℝ ∞ (gradSq b (P x) (fun z' => w t ((φ x).symm z'))) (φ x).target :=
    Glo_gradSq_contDiffOn hΩ hc.P_smooth hWs
  have hFz : ∀ z ∈ (φ x).target,
      -1 * vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (fun t z => w t ((φ x).symm z)) t z
        + 8 * Real.exp (2 * C) * gradSq b (P x) (fun z' => w t ((φ x).symm z')) z =
      Glo_F (8 * Real.exp (2 * C)) k K w pf Lf t ((φ x).symm z) := by
    intro z hz'
    rw [S.v_eq ht x hz', S.hp t ht x z hz']
    simp only [Glo_F]
    ring
  have hloc : IsLocalMax (fun z =>
      -1 * vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (fun t z => w t ((φ x).symm z)) t z
        + 8 * Real.exp (2 * C) * gradSq b (P x) (fun z' => w t ((φ x).symm z')) z) (φ x y) := by
    filter_upwards [hΩ.mem_nhds hz] with z hz'
    rw [hFz z hz', hFz _ hz, hzy]
    exact hmax _
  have hsm : ContDiffOn ℝ ∞ (fun z =>
      -1 * vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (fun t z => w t ((φ x).symm z)) t z
        + 8 * Real.exp (2 * C) * gradSq b (P x) (fun z' => w t ((φ x).symm z')) z)
      (φ x).target :=
    (contDiffOn_const.mul hfv).add (contDiffOn_const.mul hfp)
  have hlapF := Glo_lapOp_nonpos hc hsm hz hloc
  rw [Glo_lapOp_lin hΩ hfv hfp hz] at hlapF
  have hder := ((vfun_evolution hc (S.κ_smooth x) (S.sol x) ht hz).neg).add
    ((gradSq_evolution hc (S.κ_smooth x) (S.sol x) ht hz).const_mul (8 * Real.exp (2 * C)))
  have hev : (fun s => Glo_F (8 * Real.exp (2 * C)) k K w pf Lf s y) =ᶠ[𝓝 t] fun s =>
      -vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (fun t z => w t ((φ x).symm z)) s (φ x y)
        + 8 * Real.exp (2 * C) * gradSq b (P x) (fun z' => w s ((φ x).symm z')) (φ x y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [S.v_eq hs x hz, S.hp s hs x _ hz, hzy]
    rfl
  refine ⟨_, hder.congr_of_eventuallyEq hev, ?_⟩
  have hvy : vfun b (P x) (Γ x) (fun z => K ((φ x).symm z)) k (fun t z => w t ((φ x).symm z)) t
      (φ x y) = Glo_v k K w Lf t y := by
    rw [S.v_eq ht x hz, hzy]
  have hpy : gradSq b (P x) (fun z' => w t ((φ x).symm z')) (φ x y) = pf t y := by
    rw [S.hp t ht x _ hz, hzy]
  have hp0 : 0 ≤ gradSq b (P x) (fun z' => w t ((φ x).symm z')) (φ x y) :=
    Glo_quad_nonneg (fun i j => P x i j (φ x y)) (hc.P_pos _ hz) _
  have hpP : gradSq b (P x) (fun z' => w t ((φ x).symm z')) (φ x y) ≤ P₁ := hpy ▸ hpb y
  have hN : ∀ ξ : Fin 2 → ℝ, (∑ i, ∑ j, P x i j (φ x y) * ξ i * ξ j) ≤ P₁ →
      ξ 0 ^ 2 + ξ 1 ^ 2 ≤ A * P₁ :=
    fun ξ hξ => (hpos ξ).trans (mul_le_mul_of_nonneg_left hξ hA)
  rw [← hvy]
  refine Glo_F_alg (A := A) (E2 := Real.exp (2 * C)) (P₁ := P₁)
    (ℓ := lapOp b (P x) (Γ x) (fun z => w t ((φ x).symm z)) (φ x y))
    (κ := K ((φ x).symm (φ x y))) (Real.exp_pos _) ?_ hp0 hpP hlapF ?_ hκb ?_ ?_ rfl
  · rw [hzy]
    exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (w t y), hC t ht.1 ht.2 y])
  · exact trace_sq_le (fun i j => P x i j (φ x y)) (fun i j => hc.P_symm i j _ hz)
      (hc.P_pos _ hz) (hess b (Γ x) (fun z => w t ((φ x).symm z)) (φ x y))
      (fun i j => Glo_hess_symm hΩ hc.Γ_symm hWs hz i j)
  · exact Glo_G_bound (fun i j => P x i j (φ x y))
      (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y))
      (fun j => dd (fun z => K ((φ x).symm z)) (b j) (φ x y)) hA hPb hdκ (hN _ hpP)
  · exact Glo_R_bound (fun i j => bochnerR b (P x) (Γ x) (φ x y) i j)
      (fun i => dd (fun z => w t ((φ x).symm z)) (b i) (φ x y)) hA hRb (hN _ hpP)


/-- The abstract global bounds: `|dw|²` and `Δw` are bounded on `[t₁, T)` in every chart. -/
theorem bounds [CompactSpace M] (S : Glo_Setup b φ P Γ K k T w pf Lf)
    {C : ℝ} (hC : ∀ t : ℝ, 0 < t → t < T → ∀ x : M, |w t x| ≤ C)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) :
    ∃ P₁ Λ : ℝ, ∀ t ∈ Ico t₁ T, ∀ x : M, ∀ z ∈ (φ x).target,
      gradSq b (P x) (fun z' => w t ((φ x).symm z')) z ≤ P₁ ∧
        |lapOp b (P x) (Γ x) (fun z' => w t ((φ x).symm z')) z| ≤ Λ := by
  obtain ⟨A, hA, hunif⟩ := S.unif
  have hT' : 0 < T - t₁ := sub_pos.mpr ht₁T
  have hsh : ∀ s : ℝ, 0 ≤ s → s < T - t₁ → t₁ + s ∈ Ioo 0 T :=
    fun s h0 h1 => ⟨by linarith, by linarith⟩
  have hsh' : ∀ s : ℝ, 0 ≤ s → s < T - t₁ → t₁ + s ∈ Ico t₁ T :=
    fun s h0 h1 => ⟨by linarith, by linarith⟩
  have ht₁m : t₁ ∈ Ioo 0 T := ⟨ht₁, ht₁T⟩
  have hIco : ∀ t ∈ Ico t₁ T, t ∈ Ioo 0 T := fun t ht => ⟨ht₁.trans_le ht.1, ht.2⟩
  have hback : ∀ t ∈ Ico t₁ T, 0 ≤ t - t₁ ∧ t - t₁ < T - t₁ ∧ t₁ + (t - t₁) = t :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2], by ring⟩
  have hE : ∀ t ∈ Ioo 0 T, ∀ y, Real.exp (2 * w t y) ≤ Real.exp (2 * C) := by
    intro t ht y
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (w t y), hC t ht.1 ht.2 y])
  -- Step 1: `q = e^{-2w}|dw|²` is bounded, hence so is `|dw|²`.
  obtain ⟨A₁, B₁, hqstep⟩ : ∃ A₁ B₁ : ℝ, ∀ t ∈ Ioo 0 T, ∀ y,
      (∀ y', Glo_q w pf t y' ≤ Glo_q w pf t y) →
      ∃ d, HasDerivAt (fun s => Glo_q w pf s y) d t ∧ d ≤ A₁ * Glo_q w pf t y + B₁ :=
    ⟨_, _, fun t ht y hmax => S.q_step hA hunif hC ht hmax⟩
  obtain ⟨Q0, hQ0⟩ := Glo_init_bound S.q_cont ht₁m
  have hq1 := upper_bound_of_linear_spatial_max_derivative
    (q := fun s y => Glo_q w pf (t₁ + s) y) (A := A₁) (B := B₁) (C := max Q0 0) hT'
    (le_max_right _ _) (Glo_shift_cont S.q_cont ht₁)
    (fun s h0 h1 y => mul_nonneg (Real.exp_pos _).le (S.pf_nonneg (hsh s h0 h1) y))
    (fun y => by
      simp only [add_zero]
      exact (hQ0 y).trans (le_max_left Q0 0))
    (fun s h0 h1 y hmax => by
      obtain ⟨d, hd, hdb⟩ := hqstep (t₁ + s) (hsh s h0.le h1) y hmax
      exact ⟨d, hd.comp_const_add t₁ s, hdb⟩)
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ, ∀ t ∈ Ico t₁ T, ∀ y, Glo_q w pf t y ≤ Q₁ := by
    refine ⟨(max Q0 0 + 1) * Real.exp ((|A₁| + |B₁| + 1) * (T - t₁)), fun t ht y => ?_⟩
    obtain ⟨h0, h1, he⟩ := hback t ht
    have h := hq1 (t - t₁) h0 h1 y
    simp only [he] at h
    exact h
  obtain ⟨P₁, hP₁0, hpf⟩ : ∃ P₁ : ℝ, 0 ≤ P₁ ∧ ∀ t ∈ Ico t₁ T, ∀ y, pf t y ≤ P₁ := by
    refine ⟨Real.exp (2 * C) * max Q₁ 0, mul_nonneg (Real.exp_pos _).le (le_max_right _ _),
      fun t ht y => ?_⟩
    have htm := hIco t ht
    have e : pf t y = Real.exp (2 * w t y) * Glo_q w pf t y := by
      simp only [Glo_q]
      rw [← mul_assoc, ← Real.exp_add, show 2 * w t y + -2 * w t y = 0 by ring, Real.exp_zero,
        one_mul]
    rw [e]
    exact mul_le_mul (hE t htm y) ((hQ₁ t ht y).trans (le_max_left _ _))
      (mul_nonneg (Real.exp_pos _).le (S.pf_nonneg htm y)) (Real.exp_pos _).le
  -- Step 2: `v` is bounded above.
  obtain ⟨V0, hV0⟩ := Glo_init_bound S.v_cont ht₁m
  have hv1 := upper_bound_of_spatial_max_derivative
    (w := fun s y => Glo_v k K w Lf (t₁ + s) y) (T := T - t₁) (C := max V0 (max k 0))
    (Glo_shift_cont S.v_cont ht₁)
    (fun y => by
      simp only [add_zero]
      exact (hV0 y).trans (le_max_left _ _))
    (fun s h0 h1 y hmax hgt => by
      obtain ⟨d, hd, hdb⟩ := S.v_step (hsh s h0.le h1) hmax
      refine ⟨d, hd.comp_const_add t₁ s, ?_⟩
      have hk : k < Glo_v k K w Lf (t₁ + s) y :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hgt
      have h0' : 0 < Glo_v k K w Lf (t₁ + s) y :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hgt
      nlinarith)
  -- Step 3: `F = -v + β|dw|²` is bounded above, hence `v` is bounded below.
  obtain ⟨D, hFstep⟩ : ∃ D : ℝ, ∀ t ∈ Ico t₁ T, ∀ y,
      (∀ y', Glo_F (8 * Real.exp (2 * C)) k K w pf Lf t y' ≤
        Glo_F (8 * Real.exp (2 * C)) k K w pf Lf t y) →
      ∃ d, HasDerivAt (fun s => Glo_F (8 * Real.exp (2 * C)) k K w pf Lf s y) d t ∧
        d ≤ D - (k - Glo_v k K w Lf t y) ^ 2 / 2 :=
    ⟨_, fun t ht y hmax => S.F_step hA hunif hC (hIco t ht) (hpf t ht) hmax⟩
  obtain ⟨F0, hF0⟩ := Glo_init_bound (S.F_cont (8 * Real.exp (2 * C))) ht₁m
  have hF1 := upper_bound_of_quadratic_spatial_max_derivative
    (w := fun s y => Glo_F (8 * Real.exp (2 * C)) k K w pf Lf (t₁ + s) y)
    (r := fun s y => k - Glo_v k K w Lf (t₁ + s) y) (T := T - t₁) (C := F0)
    (L := 8 * Real.exp (2 * C) * P₁ - k) (D := D)
    (Glo_shift_cont (S.F_cont _) ht₁)
    (fun y => by
      simp only [add_zero]
      exact hF0 y)
    (fun s h0 h1 y => by
      have hp := hpf (t₁ + s) (hsh' s h0 h1) y
      have hβ : 0 ≤ 8 * Real.exp (2 * C) := by positivity
      have hm := mul_le_mul_of_nonneg_left hp hβ
      simp only [Glo_F]
      linarith)
    (fun s h0 h1 y hmax => by
      obtain ⟨d, hd, hdb⟩ := hFstep (t₁ + s) (hsh' s h0.le h1) y hmax
      exact ⟨d, hd.comp_const_add t₁ s, hdb⟩)
  -- Conclusion.
  obtain ⟨Vb, hVb⟩ : ∃ Vb : ℝ, ∀ t ∈ Ico t₁ T, ∀ y, |Glo_v k K w Lf t y| ≤ Vb := by
    refine ⟨max (max V0 (max k 0)) (max F0 (8 * Real.exp (2 * C) * P₁ - k + |D| + 1)),
      fun t ht y => ?_⟩
    obtain ⟨h0, h1, he⟩ := hback t ht
    have hvu : Glo_v k K w Lf t y ≤ max V0 (max k 0) := by
      have h := hv1 (t - t₁) h0 h1 y
      simp only [he] at h
      exact h
    have hFu : Glo_F (8 * Real.exp (2 * C)) k K w pf Lf t y ≤
        max F0 (8 * Real.exp (2 * C) * P₁ - k + |D| + 1) := by
      have h := hF1 (t - t₁) h0 h1 y
      simp only [he] at h
      exact h
    have hβp : 0 ≤ 8 * Real.exp (2 * C) * pf t y :=
      mul_nonneg (by positivity) (S.pf_nonneg (hIco t ht) y)
    simp only [Glo_F] at hFu
    rw [abs_le]
    constructor
    · linarith [le_max_right (max V0 (max k 0))
        (max F0 (8 * Real.exp (2 * C) * P₁ - k + |D| + 1))]
    · linarith [le_max_left (max V0 (max k 0))
        (max F0 (8 * Real.exp (2 * C) * P₁ - k + |D| + 1))]
  have hLf : ∀ t ∈ Ico t₁ T, ∀ y, |Lf t y| ≤ Real.exp (2 * C) * (Vb + |k|) + A := by
    intro t ht y
    have htm := hIco t ht
    have hK : |K y| ≤ A := by
      obtain ⟨x', hyx', hm'⟩ := hunif y
      have h := (Glo_m_bounds (S.coef x') ((φ x').map_source hyx') hm').2.2.2.1
      simp only [(φ x').left_inv hyx'] at h
      exact h
    have e : Lf t y = (Glo_v k K w Lf t y - k) * Real.exp (2 * w t y) + K y := by
      simp only [Glo_v]
      have hexp : Real.exp (-2 * w t y) * Real.exp (2 * w t y) = 1 := by
        rw [← Real.exp_add, show -2 * w t y + 2 * w t y = 0 by ring, Real.exp_zero]
      calc Lf t y = (Real.exp (-2 * w t y) * Real.exp (2 * w t y)) * (Lf t y - K y) + K y := by
            rw [hexp]; ring
        _ = _ := by ring
    have hv := hVb t ht y
    have h2 : |Glo_v k K w Lf t y - k| ≤ Vb + |k| :=
      (abs_sub _ _).trans (by linarith [hv])
    have hVk : 0 ≤ Vb + |k| := by linarith [abs_nonneg (Glo_v k K w Lf t y), abs_nonneg k]
    rw [e]
    calc |(Glo_v k K w Lf t y - k) * Real.exp (2 * w t y) + K y|
        ≤ |Glo_v k K w Lf t y - k| * Real.exp (2 * w t y) + |K y| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (Vb + |k|) * Real.exp (2 * C) + A :=
          add_le_add (mul_le_mul h2 (hE t htm y) (Real.exp_pos _).le hVk) hK
      _ = Real.exp (2 * C) * (Vb + |k|) + A := by ring
  refine ⟨P₁, Real.exp (2 * C) * (Vb + |k|) + A, fun t ht x z hz => ?_⟩
  rw [S.hp t (hIco t ht) x z hz, S.hL t (hIco t ht) x z hz]
  exact ⟨hpf t ht _, hLf t ht _⟩

end Glo_Setup

end GloSetupSec

section GloMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M]
  [CompactSpace M] in
/-- A time slice of a jointly smooth function is smooth. -/
theorem Glo_contMDiff_slice {w : ℝ → M → ℝ} {T : ℝ}
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < T}) {τ : ℝ} (hτ : τ ∈ Ioo 0 T) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (w τ) := by
  have hopen : IsOpen {p : ℝ × M | 0 < p.1 ∧ p.1 < T} := isOpen_Ioo.preimage continuous_fst
  intro y
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) (τ, y) :=
    hs.contMDiffAt (hopen.mem_nhds hτ)
  have h2 : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => ((τ, y) : ℝ × M)) y :=
    contMDiffAt_const.prodMk contMDiffAt_id
  exact h1.comp y h2

theorem global_bounds (g₀ : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : Module.finrank ℝ E = 2)
    (hg : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : cov.ContMDiffCovariantDerivative ∞) (htor : cov.torsion = 0)
    (hmet : @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
      (RiemannianBundle.mk g₀) cov) (k : ℝ) {T : ℝ} (hT : 0 < T) {w : ℝ → M → ℝ}
    (hs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ p.1 < T})
    (hpde : ∀ t : ℝ, 0 < t → t < T → ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (X x)) →
      ContMDiff I I.tangent ∞ (fun x : M => TotalSpace.mk' E x (Y x)) →
      ∀ x : M, g₀.inner x (X x) (X x) = 1 → g₀.inner x (Y x) (Y x) = 1 →
        g₀.inner x (X x) (Y x) = 0 →
        HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) *
          (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x)
              - mvfderiv I (w t) x (cov X x (X x)))
            + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x)
              - mvfderiv I (w t) x (cov Y x (Y x))))
            - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)
    {C : ℝ} (hC : ∀ t : ℝ, 0 < t → t < T → ∀ x : M, |w t x| ≤ C)
    {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁T : t₁ < T) :
    ∃ P₁ Λ : ℝ, ∀ t ∈ Ico t₁ T, ∀ x₀ : M, ∀ z ∈ (extChartAt I x₀).target,
      gradSq (chartBasis hdim) (chartP g₀ hdim x₀)
          (fun z' => w t ((extChartAt I x₀).symm z')) z ≤ P₁ ∧
        |lapOp (chartBasis hdim) (chartP g₀ hdim x₀) (chartΓ cov hdim x₀)
          (fun z' => w t ((extChartAt I x₀).symm z')) z| ≤ Λ := by
  have hslice : ∀ t : ℝ, t ∈ Ioo 0 T → ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t) :=
    fun t ht => Glo_contMDiff_slice hs ht
  choose X Y hX hY h1 h2 h3 using fun y : M =>
    Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap.exists_orthonormal_pair
      (I := I) g₀ hdim.ge y
  have hsol := fun x₀ : M =>
    chartSol_of_solution g₀ hdim hg cov hcov htor hmet k hT hs hpde x₀
  have S : Glo_Setup (chartBasis hdim) (fun x => extChartAt I x) (fun x => chartP g₀ hdim x)
      (fun x => chartΓ cov hdim x) (gaussK g₀ hdim cov) k T w
      (fun t y => (mvfderiv I (w t) y (X y y)) ^ 2 + (mvfderiv I (w t) y (Y y y)) ^ 2)
      (fun t y => (mvfderiv I (fun y' : M => mvfderiv I (w t) y' (X y y')) y (X y y)
          - mvfderiv I (w t) y (cov (X y) y (X y y)))
        + (mvfderiv I (fun y' : M => mvfderiv I (w t) y' (Y y y')) y (Y y y)
          - mvfderiv I (w t) y (cov (Y y) y (Y y y)))) :=
    { src_open := fun x => isOpen_extChartAt_source x
      mem_src := fun x => mem_extChartAt_source x
      cont := fun x => continuousOn_extChartAt x
      coef := fun x => chart_coeffHyp g₀ hdim hg cov hcov htor hmet x
      κ_smooth := fun x => (hsol x).2
      sol := fun x => (hsol x).1
      hp := by
        intro t ht x z hz
        have hy := (extChartAt I x).map_target hz
        have h := chart_gradSq g₀ hdim hg x (hslice t ht) hy _ _ (h1 _) (h2 _) (h3 _)
        rw [(extChartAt I x).right_inv hz] at h
        exact h.symm
      hL := by
        intro t ht x z hz
        have hy := (extChartAt I x).map_target hz
        have h := chart_lap g₀ hdim hg cov hcov htor hmet x (hslice t ht) hy _ _ (hX _) (hY _)
          (h1 _) (h2 _) (h3 _)
        rw [(extChartAt I x).right_inv hz] at h
        exact h.symm }
  exact S.bounds hC ht₁ ht₁T

end GloMain

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
