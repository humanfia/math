import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartAxes

/-! # Curvature equations and estimates in the spin frame of a contact chart -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartCurvature

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__smallCurvaturePrimitive (pullOne)
open ChartAxes
open Set Metric
open scoped ContDiff Manifold

theorem moment_axis (s : Spinor) : moment 0 s = ‖s.1‖^2 - ‖s.2‖^2 := by
  norm_num [moment, cliff, realPair, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

theorem moment_off_axis (s : Spinor) (i : Fin 3) (hi : i ≠ 0) :
    |moment i s| ≤ 2 * ‖s.1‖ * ‖s.2‖ := by
  let w := star s.1 * s.2
  have hn : ‖w‖ = ‖s.1‖ * ‖s.2‖ := by simp [w]
  have h₁ : moment 1 s = -2 * w.im := by
    norm_num [w, moment, cliff, realPair, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im]
    ring
  have h₂ : moment 2 s = 2 * w.re := by
    norm_num [w, moment, cliff, realPair, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_im]
    ring
  rw [mul_assoc, ← hn]
  fin_cases i
  · contradiction
  · change |moment 1 s| ≤ _
    rw [h₁, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm w) (by norm_num : (0:ℝ) ≤ 2)
  · change |moment 2 s| ≤ _
    rw [h₂, abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm w) (by norm_num : (0:ℝ) ≤ 2)

theorem inverse_moment {z : Spinor} (hz : realPair z z = 1) (s : Spinor) (i : Fin 3) :
    ∑ j, axes z i j * moment j s = moment i (toContact z s) := by
  let t := toContact z s
  have hm (j : Fin 3) : moment j s = ∑ k, axes z k j * moment k t := by
    rw [← rotate_moment, fromContact_toContact hz]
  calc
    _ = ∑ j, ∑ k, (axes z i j * axes z k j) * moment k t := by
      simp only [hm, Finset.mul_sum, mul_assoc]
    _ = ∑ k, (∑ j, axes z i j * axes z k j) * moment k t := by
      rw [Finset.sum_comm]; simp only [Finset.sum_mul]
    _ = _ := by simp [axes_orthogonal, hz, t]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

local notation "IB" => 𝓘(ℝ,BoxSpace)

def field (e : BoxSpace → M) (z : BoxSpace → Spinor) (u : Configuration I M) : Field where
  α p := (toContact (z p) (u.spinor (e p))).1
  β p := (toContact (z p) (u.spinor (e p))).2
  A := pullOne I e u.potential

def perturbation (g : Background a c) (h : OneForm I (M := M)) (e : BoxSpace → M)
    (z : BoxSpace → Spinor) (i : Fin 3) (p : BoxSpace) :=
  ∑ j, axes (z p) i j * g.frame.curl (g.frame.components h) (e p) j

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem lengths (g : Background a c) {e : BoxSpace → M} {z : BoxSpace → Spinor}
    {p : BoxSpace} (hz : realPair (z p) (z p) = 1)
    (hm : ∀ j, moment j (z p) = g.frame.components a (e p) j) (u : Configuration I M) :
    ‖(field e z u).α p‖ = alpha g u (e p) ∧ ‖(field e z u).β p‖ = beta g u (e p) := by
  have h₁ := first_length (z p) (u.spinor (e p))
  have h₂ := second_length (z p) (u.spinor (e p))
  simp only [hz, one_mul, hm] at h₁ h₂
  exact ⟨(Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt h₁),
    (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt h₂)⟩

/-- The rotated coordinate field has the three exact curvature equations,
including the rotated curl of the fixed perturbation. -/
theorem cyclic_curvature (g : Background a c) (h : OneForm I (M := M))
    {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    {z : BoxSpace → Spinor} {p : BoxSpace} (hp : p ∈ wideBox)
    (hz : realPair (z p) (z p) = 1) (hm : ∀ j, moment j (z p) = g.frame.components a (e p) j)
    {r : ℝ} {u : Configuration I M} (hu : Solves g h r u) (i : Fin 3) :
    let U := rotated z (reference g.frame e)
    let s := toContact (z p) (u.spinor (e p))
    curv (field e z u).A p (U (i+1) p) (U (i+2) p) =
      r * (moment i s - if i = 0 then 1 else 0) + perturbation g h e z i p := by
  dsimp only
  rw [show (field e z u).A = pullOne I e u.potential from rfl,
    curv_pullOne_on (s := wideBox) isOpen_ball (fun y hy => (he y (ball_subset_closedBall hy)).2.1)
      (fun _ hy => reebChart_invertible he (ball_subset_closedBall hy)) hu.2.1 hp,
    rotated_twoForm g.frame he (ball_subset_closedBall hp) hz hu.2.1]
  have h₀ (j : Fin 3) : g.frame.components a (e p) j = axes (z p) 0 j := (hm j).symm
  have heq (j : Fin 3) : axes (z p) i j * g.frame.magnetic u.curvature (e p) j =
      r * (axes (z p) i j * moment j (u.spinor (e p))) -
      r * (axes (z p) i j * axes (z p) 0 j) +
      axes (z p) i j * g.frame.curl (g.frame.components h) (e p) j := by
    rw [hu.2.2.2, h₀]
    ring
  simp_rw [heq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    inverse_moment hz, axes_orthogonal, hz, one_pow, mul_sub]
  rfl

omit [T2Space M] in
theorem bound_perturbation (g : Background a c) (h : OneForm I (M := M))
    {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e) {z : BoxSpace → Spinor}
    (hz : ∀ p ∈ closedBall 0 2, ContDiffAt ℝ ∞ z p) :
    ∃ B ≥ (0 : ℝ), ∀ i, ∀ p ∈ wideBox, |perturbation g h e z i p| ≤ B := by
  have hc (i : Fin 3) : ContinuousOn (perturbation g h e z i) (closedBall 0 2) := by
    apply continuousOn_finsetSum
    intro j _ p hp
    exact ((((smooth_axes i j).contDiffAt.comp p (hz p hp)).continuousAt).mul
      ((smooth_curl g.frame h j (e p)).continuousAt.comp (he p hp).2.1.continuousAt)).continuousWithinAt
  choose B hB using fun i => (isCompact_closedBall (0 : BoxSpace) 2).exists_bound_of_continuousOn (hc i)
  obtain ⟨C,hC⟩ := Finite.bddAbove_range B
  exact ⟨max 0 C, le_max_left _ _, fun i p hp =>
    ((hB i p (ball_subset_closedBall hp)).trans (hC (mem_range_self i))).trans (le_max_right _ _)⟩

/-- The second contact component is uniformly of order one over the square root of the coupling. -/
theorem component_sizes {A B L r : ℝ} (hL : 1 ≤ L) (hr : 1 ≤ r)
    (hB : B^2 ≤ L/r * max 0 (1-A^2) + L/r^2) : B ≤ 2*L/Real.sqrt r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hL₀ := zero_le_one.trans hL
  have h1 : max 0 (1-A^2) ≤ 1 := max_le zero_le_one (sub_le_self _ (sq_nonneg _))
  have h2 : L/r^2 ≤ L/r :=
    div_le_div_of_nonneg_left hL₀ hr₀ (by nlinarith only [mul_nonneg hr₀.le (sub_nonneg.mpr hr)])
  have hh : B^2 ≤ L/r + L/r :=
    hB.trans (add_le_add ((mul_le_mul_of_nonneg_left h1 (div_nonneg hL₀ hr₀.le)).trans_eq (mul_one _)) h2)
  have hbr : B^2 * r ≤ 2*L := by
    calc
      _ ≤ (L/r + L/r)*r := mul_le_mul_of_nonneg_right hh hr₀.le
      _ = _ := by field_simp; ring
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hr₀)).mpr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hr₀.le]
  nlinarith only [hbr, mul_nonneg hL₀ (sub_nonneg.mpr hL)]

/-- Uniform local spinor and quadratic curvature estimates before choosing
the transverse coordinate orientation. -/
theorem chart_bounds (g : Background a c) (h : OneForm I (M := M))
    {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    {z : BoxSpace → Spinor} (hz : ∀ p ∈ closedBall 0 2, ContDiffAt ℝ ∞ z p ∧
      realPair (z p) (z p) = 1 ∧ ∀ j, moment j (z p) = g.frame.components a (e p) j)
    {L : ℝ} (hL : 1 ≤ L) :
    ∃ K ≥ (1 : ℝ), ∀ r (u : Configuration I M), 1 ≤ r → Solves g h r u → Pointwise g L r u →
    ∀ p ∈ wideBox,
      let w := field e z u
      let U := rotated z (reference g.frame e)
      let F := curv w.A p
      let B := K * (1 + r * ‖w.α p‖ * ‖w.β p‖)
      ‖w.α p‖ ≤ 1 + K/r ∧ ‖w.β p‖ ≤ K/Real.sqrt r ∧
      |F (U 1 p) (U 2 p) - r * (‖w.α p‖^2 - ‖w.β p‖^2 - 1)| ≤ K ∧
      |F (U 2 p) (U 0 p)| ≤ B ∧ |F (U 0 p) (U 1 p)| ≤ B := by
  obtain ⟨C,hC,hcur⟩ := bound_perturbation g h he (fun p hp => (hz p hp).1)
  let K := 2*L+C+2
  have hK₁ : 1 ≤ K := by dsimp [K]; linarith
  have hK₂ : 2 ≤ K := by dsimp [K]; linarith
  have hCK : C ≤ K := by dsimp [K]; linarith
  refine ⟨K,hK₁,?_⟩
  intro r u hr hu hpt p hp
  dsimp only
  let w := field e z u
  let U := rotated z (reference g.frame e)
  let s := toContact (z p) (u.spinor (e p))
  have hr₀ := zero_lt_one.trans_le hr
  obtain ⟨_, hz₁, hm⟩ := hz p (ball_subset_closedBall hp)
  obtain ⟨hα,hβ⟩ := lengths g hz₁ hm u
  have hF := cyclic_curvature g h he hp hz₁ hm hu
  have hmix {i : Fin 3} (hi : i ≠ 0) :
      |curv w.A p (U (i+1) p) (U (i+2) p)| ≤ K * (1+r*‖w.α p‖*‖w.β p‖) := by
    rw [hF i]
    simp only [hi, ↓reduceIte, sub_zero]
    have hn : 0 ≤ r*‖w.α p‖*‖w.β p‖ := by positivity
    calc
      _ ≤ |r * moment i s| + |perturbation g h e z i p| := abs_add_le ..
      _ ≤ r * (2*‖s.1‖*‖s.2‖) + C := by
        rw [abs_mul, abs_of_nonneg hr₀.le]
        exact add_le_add (mul_le_mul_of_nonneg_left (moment_off_axis s i hi) hr₀.le) (hcur i p hp)
      _ ≤ _ := by
        change r*(2*‖w.α p‖*‖w.β p‖)+C ≤ _
        nlinarith only [hCK, mul_nonneg (sub_nonneg.mpr hK₂) hn]
  refine ⟨?_, ?_, ?_, hmix (i := 1) (by decide), hmix (i := 2) (by decide)⟩
  · rw [hα]
    apply (hpt (e p)).1.trans
    gcongr
    dsimp [K]; linarith
  · rw [hβ]
    apply (component_sizes hL hr (hpt (e p)).2).trans
    gcongr
    dsimp [K]; linarith
  · have hmag := hF 0
    change curv w.A p (U 1 p) (U 2 p) = _ at hmag
    rw [hmag, moment_axis]
    simp only [↓reduceIte]
    change |r*(‖w.α p‖^2-‖w.β p‖^2-1)+perturbation g h e z 0 p - _| ≤ K
    rw [add_sub_cancel_left]
    exact (hcur 0 p hp).trans hCK

end Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ChartCurvature
