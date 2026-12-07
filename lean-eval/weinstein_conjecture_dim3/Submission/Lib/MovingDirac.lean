-- Adapted from: here:o008
import Submission.Lib.SpinorFrame

/-! # The Dirac equation in a moving unitary spin frame -/

noncomputable section

namespace Submission.Lib.MovingDirac

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open scoped ContDiff Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Covariant derivative at one point, as a real-linear map in the direction. -/
def spinD (B : X →L[ℝ] ℝ) (s : X → Spinor) (p : X) : X →L[ℝ] Spinor :=
  fderiv ℝ s p + B.smulRight (Complex.I • s p)

theorem spinD_apply (B : X →L[ℝ] ℝ) (s : X → Spinor) (p v : X) :
    spinD B s p v = fderiv ℝ s p v + (Complex.I * (B v : ℂ)) • s p := by
  simp [spinD, mul_smul, smul_comm (B v) Complex.I]

theorem spinD_fromContact (B : X →L[ℝ] ℝ) {z s : X → Spinor} {p : X}
    (hz : DifferentiableAt ℝ z p) (hs : DifferentiableAt ℝ s p) (v : X) :
    spinD B (fun x => fromContact (z x) (s x)) p v =
      fromContact (z p) (spinD B s p v) + fromContact (fderiv ℝ z p v) (s p) := by
  rw [spinD_apply, spinD_apply, fderiv_fromContact hz hs, ← fromContactL_apply (z p) (_ + _),
    map_add, map_smul, fromContactL_apply, fromContactL_apply]
  abel

/-- The Levi-Civita spin-connection matrix in a reference orthonormal frame. -/
def spinCorrection (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (j : Fin 3) : Spinor →L[ℂ] Spinor :=
  ∑ k, ∑ l, (Γ j k l / 4) • (cliffL k).comp (cliffL l)

theorem spinCorrection_apply (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (j : Fin 3) (s : Spinor) :
    spinCorrection Γ j s = ∑ k, ∑ l, (Γ j k l / 4) • cliff k (cliff l s) := by
  simp [spinCorrection]

/-- The four zeroth-order coefficients of the spin Dirac operator are the entries
of this matrix. The derivatives of the moving frame are taken along the reference axes. -/
def residualMatrix (z : Spinor) (dz : Fin 3 → Spinor) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    Spinor →L[ℂ] Spinor :=
  -((toContactL z).comp (∑ j, (cliffL j).comp
    (fromContactL (dz j) + (spinCorrection Γ j).comp (fromContactL z))))

theorem residualMatrix_apply (z : Spinor) (dz : Fin 3 → Spinor) (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (s : Spinor) : residualMatrix z dz Γ s = -toContact z (∑ j, cliff j
      (fromContact (dz j) s + spinCorrection Γ j (fromContact z s))) := by
  simp only [residualMatrix, neg_apply, ContinuousLinearMap.comp_apply, sum_apply, add_apply,
    fromContactL_apply, toContactL_apply, cliffL_apply]

theorem principal_in_frame (z : Spinor) (D : X →L[ℝ] Spinor) (V : Fin 3 → X) :
    ∑ i, cliff i (D (∑ j, axes z i j • V j)) =
      toContact z (∑ j, cliff j (fromContact z (D (V j)))) := by
  calc
    _ = ∑ i, ∑ j, axes z i j • cliff i (D (V j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← cliffL_apply, map_sum, map_sum]
      simp only [map_smul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← cliffL_apply i (D (V j))]
      exact ((cliffL i).restrictScalars ℝ).map_smul _ _
    _ = _ := by
      rw [Finset.sum_comm, ← toContactL_apply, map_sum]
      simp only [toContactL_apply, rotate_cliff]

/-- Rotate the entire covariant Dirac equation. All derivatives of the solution
are in the principal part and the residual is complex-linear in its two local components. -/
theorem moving_frame_dirac {z s : X → Spinor} {p : X} (hz : DifferentiableAt ℝ z p)
    (hs : DifferentiableAt ℝ s p) (B : X →L[ℝ] ℝ) (V : Fin 3 → X)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (h : (∑ j, cliff j (spinD B (fun x => fromContact (z x) (s x)) p (V j) +
      spinCorrection Γ j (fromContact (z p) (s p)))) = 0) :
    (∑ i, cliff i (spinD B s p (∑ j, axes (z p) i j • V j))) =
      residualMatrix (z p) (fun j => fderiv ℝ z p (V j)) Γ (s p) := by
  let U (j : Fin 3) := fromContact (z p) (spinD B s p (V j))
  let T (j : Fin 3) := fromContact (fderiv ℝ z p (V j)) (s p) +
    spinCorrection Γ j (fromContact (z p) (s p))
  have he (j : Fin 3) : cliff j (spinD B (fun x => fromContact (z x) (s x)) p (V j) +
      spinCorrection Γ j (fromContact (z p) (s p))) = cliff j (U j) + cliff j (T j) := by
    rw [spinD_fromContact B hz hs, add_assoc]
    simpa only [cliffL_apply] using (cliffL j).map_add (U j) (T j)
  simp_rw [he] at h
  rw [Finset.sum_add_distrib] at h
  rw [principal_in_frame, residualMatrix_apply]
  change toContact (z p) (∑ j, cliff j (U j)) = -toContact (z p) (∑ j, cliff j (T j))
  rw [eq_neg_of_add_eq_zero_left h]
  exact (toContactL (z p)).map_neg _

/-- Entries of a complex-linear endomorphism of the two-dimensional spinor space. -/
def diracRow (A : Spinor →L[ℂ] Spinor) : Fin 4 → ℂ :=
  ![(A (1, 0)).1, (A (0, 1)).1, (A (1, 0)).2, (A (0, 1)).2]

theorem diracRow_apply (A : Spinor →L[ℂ] Spinor) (s : Spinor) : A s =
    (diracRow A 0 * s.1 + diracRow A 1 * s.2, diracRow A 2 * s.1 + diracRow A 3 * s.2) := by
  have h : s = s.1 • ((1, 0) : Spinor) + s.2 • ((0, 1) : Spinor) := by simp [Prod.smul_mk]
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  apply Prod.ext <;> simp [diracRow, mul_comm]


/-- The coefficient rows depend only on the background connection, coordinate
frame, and spin lift. -/
def chartRow (z : X → Spinor) (V : Fin 3 → X → X) (Γ : X → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (i : Fin 4) (p : X) : ℂ :=
  diracRow (residualMatrix (z p) (fun j => fderiv ℝ z p (V j p)) (Γ p)) i

private theorem smooth_cliff (j : Fin 3) : ContDiff ℝ ∞ (cliff j) := by
  rw [show cliff j = fun v => cliffL j v from funext fun v => (cliffL_apply j v).symm]
  exact ((cliffL j).restrictScalars ℝ).contDiff

private theorem fromContact_smoothAt {z s : X → Spinor} {p : X}
    (hz : ContDiffAt ℝ ∞ z p) (hs : ContDiffAt ℝ ∞ s p) :
    ContDiffAt ℝ ∞ (fun x => fromContact (z x) (s x)) p :=
  smooth_fromContact.contDiffAt.comp p (hz.prodMk hs)

private theorem toContact_smoothAt {z s : X → Spinor} {p : X}
    (hz : ContDiffAt ℝ ∞ z p) (hs : ContDiffAt ℝ ∞ s p) :
    ContDiffAt ℝ ∞ (fun x => toContact (z x) (s x)) p :=
  smooth_toContact.contDiffAt.comp p (hz.prodMk hs)

attribute [local fun_prop] fromContact_smoothAt toContact_smoothAt smooth_cliff

theorem chartRow_smoothAt {z : X → Spinor} {V : Fin 3 → X → X}
    {Γ : X → Fin 3 → Fin 3 → Fin 3 → ℝ} {p : X}
    (hz : ContDiffAt ℝ ∞ z p) (hV : ∀ j, ContDiffAt ℝ ∞ (V j) p)
    (hΓ : ∀ j k l, ContDiffAt ℝ ∞ (fun x => Γ x j k l) p) (i : Fin 4) :
    ContDiffAt ℝ ∞ (chartRow z V Γ i) p := by
  have hd (j : Fin 3) : ContDiffAt ℝ ∞ (fun x => fderiv ℝ z x (V j x)) p :=
    (hz.fderiv_right (m := ∞) (by simp)).clm_apply (hV j)
  have hmat (s : Spinor) : ContDiffAt ℝ ∞ (fun x =>
      residualMatrix (z x) (fun j => fderiv ℝ z x (V j x)) (Γ x) s) p := by
    simp_rw [residualMatrix_apply, spinCorrection_apply]
    fun_prop
  fin_cases i
  · exact (hmat (1, 0)).fst
  · exact (hmat (0, 1)).fst
  · exact (hmat (1, 0)).snd
  · exact (hmat (0, 1)).snd

open Submission.Lib.MonopoleVortices

theorem spinD_coordinates (A : X → X →L[ℝ] ℝ) {s : X → Spinor} {p : X}
    (hs : DifferentiableAt ℝ s p) (v : X) :
    spinD (A p) s p v =
      (cov A (fun x => (s x).1) p v, cov A (fun x => (s x).2) p v) := by
  rw [spinD_apply, cov, cov, hs.hasFDerivAt.fst.fderiv, hs.hasFDerivAt.snd.fderiv]
  rfl

/-- The two scalar rows, in the ordered axes derived from the unit spinor.
They are defined regardless of how the coordinate chart orients the transverse disk. -/
theorem chart_dirac_rows {z ψ : X → Spinor} (A : X → X →L[ℝ] ℝ)
    (V : Fin 3 → X → X) (Γ : X → Fin 3 → Fin 3 → Fin 3 → ℝ) {p : X}
    (hz : ContDiffAt ℝ ∞ z p) (hψ : ContDiffAt ℝ ∞ ψ p)
    (hu : ∀ᶠ x in 𝓝 p, realPair (z x) (z x) = 1)
    (h : (∑ j, cliff j (spinD (A p) ψ p (V j p) + spinCorrection (Γ p) j (ψ p))) = 0) :
    let s := fun x => toContact (z x) (ψ x)
    let U (i : Fin 3) := ∑ j, axes (z p) i j • V j p
    let dα := cov A (fun x => (s x).1) p
    let dβ := cov A (fun x => (s x).2) p
    let row := chartRow z V Γ
    (Complex.I * dα (U 0) - dβ (U 1) + Complex.I * dβ (U 2),
      dα (U 1) + Complex.I * dα (U 2) - Complex.I * dβ (U 0)) =
      (row 0 p * (s p).1 + row 1 p * (s p).2, row 2 p * (s p).1 + row 3 p * (s p).2) := by
  let s := fun x => toContact (z x) (ψ x)
  let U (i : Fin 3) := ∑ j, axes (z p) i j • V j p
  have hs : DifferentiableAt ℝ s p := (toContact_smoothAt hz hψ).differentiableAt (by simp)
  have heq : (fun x => fromContact (z x) (s x)) =ᶠ[𝓝 p] ψ :=
    hu.mono fun x hx => fromContact_toContact hx _
  have hder (v : X) : spinD (A p) (fun x => fromContact (z x) (s x)) p v = spinD (A p) ψ p v := by
    simp only [spinD_apply, heq.fderiv_eq, heq.self_of_nhds]
  have he := moving_frame_dirac (hz.differentiableAt (by simp)) hs (A p) (fun j => V j p) (Γ p)
    (by simpa only [hder, heq.self_of_nhds] using h)
  rw [diracRow_apply] at he
  change ∑ i, cliff i (spinD (A p) s p (U i)) = _ at he
  simp only [spinD_coordinates A hs, Fin.sum_univ_succ] at he
  norm_num [cliff, Prod.mk_add_mk] at he
  have ht (a b c : ℂ) : a - b + c = a + (-b + c) := by abel
  have hb (a b c : ℂ) : a + b - c = -c + (a + b) := by abel
  exact Prod.ext ((ht _ _ _).trans he.1) ((hb _ _ _).trans he.2)



open LeanEval.Geometry.WeinsteinConjecture3DProblem
open scoped Manifold

set_option backward.isDefEq.respectTransparency false in
/-- Pull the reference Dirac equation into a coordinate domain. The coordinate
vectors need only push to the original frame under the chart derivative. -/
theorem reference_dirac_in_chart {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] (f : Frame I M)
    (P : OneForm I (M := M)) {ψ : M → Spinor} {e : X → M} {p : X} (V : Fin 3 → X)
    (he : MDifferentiableAt 𝓘(ℝ, X) I e p) (hψ : MDifferentiableAt I 𝓘(ℝ, Spinor) ψ (e p))
    (hV : ∀ j, mfderiv 𝓘(ℝ, X) I e p (V j) = f.vec j (e p))
    (hD : f.dirac (f.components P) ψ (e p) = 0) :
    let B : X →L[ℝ] ℝ := (P (e p)).comp (mfderiv 𝓘(ℝ, X) I e p)
    let Γ := fun j k l => f.christoffel j k l (e p)
    (∑ j, cliff j (spinD B (ψ ∘ e) p (V j) + spinCorrection Γ j (ψ (e p)))) = 0 := by
  let B : X →L[ℝ] ℝ := (P (e p)).comp (mfderiv 𝓘(ℝ, X) I e p)
  have hB (j : Fin 3) : B (V j) = f.components P (e p) j := by
    rw [show B (V j) = P (e p) (mfderiv 𝓘(ℝ, X) I e p (V j)) from rfl, hV]
    rfl
  have hd (j : Fin 3) : fderiv ℝ (ψ ∘ e) p (V j) = f.deriv j ψ (e p) := by
    have hh := congrArg (fun T : X →L[ℝ] Spinor => T (V j)) (mfderiv_comp p hψ he)
    rw [mfderiv_eq_fderiv] at hh
    change (fderiv ℝ (ψ ∘ e) p) (V j) = mfderiv I 𝓘(ℝ, Spinor) ψ (e p) (mfderiv 𝓘(ℝ, X) I e p (V j)) at hh
    rwa [hV] at hh
  change (∑ j, cliff j (spinD B (ψ ∘ e) p (V j) + _)) = 0
  delta Frame.dirac at hD
  simpa only [spinD_apply, hB, hd, spinCorrection_apply, Function.comp_apply] using hD

end Submission.Lib.MovingDirac
