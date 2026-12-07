-- Adapted from this LOT tree, o070/x0171 at deb4397, FreeCharts.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, FreeCharts.lean.
import Submission.Lib.FiniteMorseApproximation.Family

/-! Polynomial circle invariants giving quotient coordinates wherever one
spinor coordinate is nonzero. All the coordinate functions vanish to first
order along the fixed locus. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace FreeCharts

open Function Set Module Filter ComplexConjugate
open Submission.Lib.FiniteMorseApproximation
open scoped Topology ContDiff

variable {b c : ℕ}

abbrev Slice (b : ℕ) {c : ℕ} (j : Fin c) :=
  (Fin b → ℝ) × ℝ × ({k : Fin c // k ≠ j} → ℂ)

def coord (j : Fin c) (x : State b c) : Slice b j :=
  (Complex.normSq (x.2 j) • x.1, Complex.normSq (x.2 j),
    fun k => conj (x.2 j) * x.2 k)

def sectionAt (j : Fin c) (y : Slice b j) : State b c :=
  (y.2.1⁻¹ • y.1, fun k => if h : k = j then (Real.sqrt y.2.1 : ℂ)
    else y.2.2 ⟨k,h⟩ / (Real.sqrt y.2.1 : ℂ))

theorem coord_smooth (j : Fin c) : ContDiff ℝ ∞ (@coord b c j) := by
  have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  have hc : ContDiff ℝ ∞ (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
  unfold coord
  simp only [Complex.normSq_apply]
  fun_prop

theorem coord_rotate (j : Fin c) (z : ℂ) (hz : ‖z‖ = 1) (x : State b c) :
    coord j (rotate z x) = coord j x := by
  have hnorm : Complex.normSq z = 1 := by simp [Complex.normSq_eq_norm_sq,hz]
  have hconj : conj z * z = 1 := by simp [Complex.conj_mul',hz]
  apply Prod.ext
  · simp [coord, rotate, hnorm]
  apply Prod.ext
  · simp [coord, rotate, hnorm]
  funext k
  change conj (z * x.2 j) * (z * x.2 k) = conj (x.2 j) * x.2 k
  rw [map_mul]
  calc
    _ = (conj z * z) * (conj (x.2 j) * x.2 k) := by ring
    _ = _ := by rw [hconj,one_mul]

theorem section_smooth (j : Fin c) {y : Slice b j} (hy : 0 < y.2.1) :
    ContDiffAt ℝ ∞ (sectionAt j) y := by
  have hc : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hn : ((Real.sqrt y.2.1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hy).ne'
  unfold sectionAt
  apply ContDiffAt.prodMk
  · fun_prop (disch := first | assumption | positivity)
  apply contDiffAt_pi.mpr
  intro k
  by_cases hk : k = j <;> simp only [hk, ↓reduceDIte]
  · fun_prop (disch := first | assumption | positivity)
  · simp only [div_eq_mul_inv]
    fun_prop (disch := first | assumption | positivity)

theorem right_inverse (j : Fin c) {y : Slice b j} (hy : 0 < y.2.1) :
    coord j (sectionAt j y) = y := by
  have hnorm : Complex.normSq (Real.sqrt y.2.1 : ℂ) = y.2.1 := by
    rw [Complex.normSq_ofReal,Real.mul_self_sqrt hy.le]
  apply Prod.ext
  · simp [coord,sectionAt,hnorm,smul_smul,hy.ne']
  apply Prod.ext
  · simpa [coord,sectionAt] using hnorm
  funext k
  simp [coord,sectionAt,k.property, div_eq_inv_mul,
    (show (Real.sqrt y.2.1 : ℂ) ≠ 0 by exact_mod_cast (Real.sqrt_pos.mpr hy).ne')]

def unitAt (j : Fin c) (x : State b c) := x.2 j / (‖x.2 j‖ : ℂ)

theorem norm_unitAt (j : Fin c) {x : State b c} (hx : x.2 j ≠ 0) :
    ‖unitAt j x‖ = 1 := by simp [unitAt,hx]

theorem rotate_section (j : Fin c) {x : State b c} (hx : x.2 j ≠ 0) :
    rotate (unitAt j x) (sectionAt j (coord j x)) = x := by
  have hnorm : Complex.normSq (x.2 j) ≠ 0 := by simpa using hx
  have hs : Real.sqrt (Complex.normSq (x.2 j)) = ‖x.2 j‖ := by
    simp [Complex.normSq_eq_norm_sq]
  have hne : (‖x.2 j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
  apply Prod.ext
  · simp [rotate,sectionAt,coord,smul_smul,hnorm]
  funext k
  by_cases hk : k = j
  · simp [rotate,sectionAt,coord,unitAt,hk,hs,hne]
  · simp only [rotate,sectionAt,coord,Pi.smul_apply,smul_eq_mul,hk,↓reduceDIte,hs,unitAt]
    field_simp
    linear_combination (x.2 k) * Complex.mul_conj' (x.2 j)

theorem surjective_derivative (j : Fin c) {x : State b c} (hx : x.2 j ≠ 0) :
    Surjective (fderiv ℝ (coord j) x) := by
  let y := coord j x
  have hy : 0 < y.2.1 := (Complex.normSq_pos.mpr hx)
  let s (w : Slice b j) := rotate (unitAt j x) (sectionAt j w)
  have hs : ContDiffAt ℝ ∞ s y := by
    have hrot : ContDiff ℝ ∞ (rotate (b := b) (c := c) (unitAt j x)) := by unfold rotate; fun_prop
    exact hrot.contDiffAt.comp y (section_smooth j hy)
  have hsx : s y = x := rotate_section j hx
  have heq : (coord j) ∘ s =ᶠ[𝓝 y] id := by
    have hpos : ∀ᶠ w : Slice b j in 𝓝 y, 0 < w.2.1 :=
      continuousAt_const.eventually_lt (continuous_fst.comp continuous_snd).continuousAt hy
    filter_upwards [hpos] with w hw
    exact (coord_rotate j _ (norm_unitAt j hx) _).trans (right_inverse j hw)
  have hD := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((coord_smooth j).differentiable (by simp) _) (hs.differentiableAt (by simp)),
    hsx, fderiv_id] at hD
  intro v
  exact ⟨_, congrArg (fun L : Slice b j →L[ℝ] Slice b j => L v) hD⟩

theorem phase_in_kernel (j : Fin c) (x : State b c) :
    fderiv ℝ (coord j) x (phase x) = 0 := by
  let path (t : ℝ) := rotate (circleMap 0 1 t) x
  have hstart : path 0 = x := by simp [path,rotate,circleMap_zero]
  have hpath : HasDerivAt path (phase x) 0 := by
    simpa [path,rotate,phase,circleMap_zero] using
      (hasDerivAt_const (0:ℝ) x.1).prodMk ((hasDerivAt_circleMap 0 1 0).smul_const x.2)
  have horbit : coord j ∘ path = fun _ => coord j x := by
    funext t
    exact coord_rotate j _ (by simp [norm_circleMap_zero]) _
  have h := ((coord_smooth j).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hpath
  rw [horbit, hstart] at h
  exact h.unique (hasDerivAt_const _ _)

theorem kernel_eq_phase (j : Fin c) {x : State b c} (hx : x.2 j ≠ 0) :
    (fderiv ℝ (coord j) x).ker = Submodule.span ℝ {phase x} := by
  have hphase : phase x ≠ 0 := by
    intro hz
    have h := congrArg (fun v : State b c => v.2 j) hz
    simp [phase,hx] at h
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (phase_in_kernel j x))
  rw [finrank_span_singleton hphase]
  have h := (fderiv ℝ (coord j) x).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (surjective_derivative j hx), finrank_top] at h
  have hcard : Fintype.card {k : Fin c // k ≠ j} = c-1 := by
    simp
  simp only [Slice,State,finrank_prod,finrank_pi_fintype,Complex.finrank_real_complex,finrank_self,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,hcard,mul_one] at h
  have := j.isLt
  change b + (1 + (c - 1)*2) + finrank ℝ (fderiv ℝ (@coord b c j) x).ker = b + c*2 at h
  omega

end FreeCharts
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
