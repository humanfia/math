/-
Adapted from: here:o107
Written in this tree by x0353, commits b38e8db through 29b5a36.
-/
import Submission.Lib.K4HorizontalCoercivity.HorizontalCoercivity
import Submission.Lib.K4HorizontalCoercivity.AffineTaylor

/-! Localization of horizontal Hessian coercivity to smooth sheets on open domains. -/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

open Filter Set
open scoped Topology ContDiff

/-- A smooth function on an open finite-dimensional domain has a global smooth
extension agreeing on a neighborhood of any chosen interior point. -/
theorem exists_smooth_local_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (q : E) (hq : q ∈ U) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ f =ᶠ[𝓝 q] g := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hq)
  let b : ContDiffBump q :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr
      rIn_lt_rOut := half_lt_self hr }
  have hbU : tsupport (b : E → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact hball
  let g : E → ℝ := fun x => b x * f x
  refine ⟨g, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact b.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · have hxb : x ∉ tsupport (b : E → ℝ) := fun h => hx (hbU h)
      have hb0 := notMem_tsupport_iff_eventuallyEq.mp hxb
      have hg0 : g =ᶠ[𝓝 x] (0 : E → ℝ) := by
        filter_upwards [hb0] with y hy
        simp [g, hy]
      exact contDiffAt_const.congr_of_eventuallyEq hg0
  · filter_upwards [b.eventuallyEq_one] with x hx
    simp [g, hx]

def horizontalDirectionX (f : HorizontalBase → ℝ) (q : HorizontalBase) : ℝ :=
  fderiv ℝ f q ![1, 0, -q 1]

def horizontalDirectionZ (f : HorizontalBase → ℝ) (q : HorizontalBase) : ℝ :=
  fderiv ℝ f q ![0, 1, q 0]

def horizontalSymmetricSecond (f : HorizontalBase → ℝ) (q : HorizontalBase) : ℝ :=
  horizontalDirectionX (horizontalDirectionZ f) q +
    horizontalDirectionZ (horizontalDirectionX f) q

theorem horizontalDirectionX_congr {f g : HorizontalBase → ℝ} {q : HorizontalBase}
    (h : f =ᶠ[𝓝 q] g) : horizontalDirectionX f =ᶠ[𝓝 q] horizontalDirectionX g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  simp only [horizontalDirectionX, hx]

theorem horizontalDirectionZ_congr {f g : HorizontalBase → ℝ} {q : HorizontalBase}
    (h : f =ᶠ[𝓝 q] g) : horizontalDirectionZ f =ᶠ[𝓝 q] horizontalDirectionZ g := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with x hx
  simp only [horizontalDirectionZ, hx]

/-- The finite set of horizontal jets actually needed by the commutator calculation. -/
structure HorizontalJetBounds (f : HorizontalBase → ℝ) (q : HorizontalBase) (E : ℝ) : Prop where
  xx : |horizontalDirectionX (horizontalDirectionX f) q| ≤ E
  zz : |horizontalDirectionZ (horizontalDirectionZ f) q| ≤ E
  sym : |horizontalSymmetricSecond f q| ≤ E
  x_sym : |horizontalDirectionX (horizontalSymmetricSecond f) q| ≤ E
  z_xx : |horizontalDirectionZ (horizontalDirectionX (horizontalDirectionX f)) q| ≤ E
  z_sym : |horizontalDirectionZ (horizontalSymmetricSecond f) q| ≤ E
  x_zz : |horizontalDirectionX (horizontalDirectionZ (horizontalDirectionZ f)) q| ≤ E
  xx_zz : |horizontalDirectionX (horizontalDirectionX
    (horizontalDirectionZ (horizontalDirectionZ f))) q| ≤ E
  zz_xx : |horizontalDirectionZ (horizontalDirectionZ
    (horizontalDirectionX (horizontalDirectionX f))) q| ≤ E
  xz_sym : |horizontalDirectionX (horizontalDirectionZ (horizontalSymmetricSecond f)) q| ≤ E
  zx_sym : |horizontalDirectionZ (horizontalDirectionX (horizontalSymmetricSecond f)) q| ≤ E

theorem HorizontalJetBounds.congr {f g : HorizontalBase → ℝ} {q : HorizontalBase} {E : ℝ}
    (hf : HorizontalJetBounds f q E) (h : f =ᶠ[𝓝 q] g) : HorizontalJetBounds g q E := by
  have hxx := horizontalDirectionX_congr (horizontalDirectionX_congr h)
  have hzz := horizontalDirectionZ_congr (horizontalDirectionZ_congr h)
  have hsym : horizontalSymmetricSecond f =ᶠ[𝓝 q] horizontalSymmetricSecond g := by
    filter_upwards [horizontalDirectionX_congr (horizontalDirectionZ_congr h),
      horizontalDirectionZ_congr (horizontalDirectionX_congr h)] with x hx hz
    exact congrArg₂ (fun a b : ℝ => a + b) hx hz
  exact
    { xx := by rw [← hxx.eq_of_nhds]; exact hf.xx
      zz := by rw [← hzz.eq_of_nhds]; exact hf.zz
      sym := by rw [← hsym.eq_of_nhds]; exact hf.sym
      x_sym := by rw [← (horizontalDirectionX_congr hsym).eq_of_nhds]; exact hf.x_sym
      z_xx := by rw [← (horizontalDirectionZ_congr hxx).eq_of_nhds]; exact hf.z_xx
      z_sym := by rw [← (horizontalDirectionZ_congr hsym).eq_of_nhds]; exact hf.z_sym
      x_zz := by rw [← (horizontalDirectionX_congr hzz).eq_of_nhds]; exact hf.x_zz
      xx_zz := by
        rw [← (horizontalDirectionX_congr (horizontalDirectionX_congr hzz)).eq_of_nhds]
        exact hf.xx_zz
      zz_xx := by
        rw [← (horizontalDirectionZ_congr (horizontalDirectionZ_congr hxx)).eq_of_nhds]
        exact hf.zz_xx
      xz_sym := by
        rw [← (horizontalDirectionX_congr (horizontalDirectionZ_congr hsym)).eq_of_nhds]
        exact hf.xz_sym
      zx_sym := by
        rw [← (horizontalDirectionZ_congr (horizontalDirectionX_congr hsym)).eq_of_nhds]
        exact hf.zx_sym }

theorem horizontal_coercivity_from_jets (f : HorizontalBase → ℝ) (hf : ContDiff ℝ ∞ f)
    (q : HorizontalBase) (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hqt : |q 0| ≤ K) (hqz : |q 1| ≤ K) (h : HorizontalJetBounds f q E) :
    ∀ i j : Fin 3, |fderiv ℝ (fderiv ℝ f) q (Pi.single i 1) (Pi.single j 1)| ≤
      8 * K ^ 2 * E := by
  exact horizontal_coercivity_expanded f hf q K E hK hE hqt hqz
    ⟨h.xx, h.zz, h.sym⟩ ⟨h.x_sym, h.z_xx, h.z_sym, h.x_zz⟩
    ⟨h.xx_zz, h.zz_xx, h.xz_sym, h.zx_sym⟩

/-- The coercivity estimate applies to a sheet defined only on its stable open domain. -/
theorem horizontal_coercivity_on (U : Set HorizontalBase) (hU : IsOpen U)
    (f : HorizontalBase → ℝ) (hf : ContDiffOn ℝ ∞ f U) (q : HorizontalBase) (hq : q ∈ U)
    (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E) (hqt : |q 0| ≤ K) (hqz : |q 1| ≤ K)
    (h : HorizontalJetBounds f q E) :
    ∀ i j : Fin 3, |fderiv ℝ (fderiv ℝ f) q (Pi.single i 1) (Pi.single j 1)| ≤
      8 * K ^ 2 * E := by
  obtain ⟨g, hg, hfg⟩ := exists_smooth_local_extension U hU f hf q hq
  have heq : fderiv ℝ (fderiv ℝ f) q = fderiv ℝ (fderiv ℝ g) q :=
    (hfg.fderiv (𝕜 := ℝ)).fderiv_eq
  intro i j
  rw [heq]
  exact horizontal_coercivity_from_jets g hg q K E hK hE hqt hqz (h.congr hfg) i j

/-- Uniform horizontal jet bounds on a stable convex domain give one affine fit.
There is no hypothesis on the size of the function or its affine part. -/
theorem horizontal_affine_approximation
    (U : Set HorizontalBase) (hU : IsOpen U) (hc : Convex ℝ U)
    (f : HorizontalBase → ℝ) (hf : ContDiffOn ℝ ∞ f U)
    (K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E)
    (hcoords : ∀ q ∈ U, |q 0| ≤ K ∧ |q 1| ≤ K)
    (hjets : ∀ q ∈ U, HorizontalJetBounds f q E)
    (x y : HorizontalBase) (hx : x ∈ U) (hy : y ∈ U) :
    |f y - f x - fderiv ℝ f x (y - x)| ≤ 72 * K ^ 2 * E * ‖y - x‖ ^ 2 := by
  have hH : ∀ q ∈ U, ‖fderiv ℝ (fderiv ℝ f) q‖ ≤ 72 * K ^ 2 * E := by
    intro q hq
    have he := horizontal_coercivity_on U hU f hf q hq K E hK hE
      (hcoords q hq).1 (hcoords q hq).2 (hjets q hq)
    have hn := norm_bilinear_of_entries (fderiv ℝ (fderiv ℝ f) q)
      (8 * K ^ 2 * E) (by positivity) he
    convert hn using 1 <;> ring
  exact affine_remainder_le_of_hessian_bound U hU hc f (hf.of_le (by simp))
    (72 * K ^ 2 * E) (by positivity) hH x y hx hy

end

end Submission.Lib.K4HorizontalCoercivity
