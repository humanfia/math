-- Adapted from this LOT tree, o041/x0078 at 6fc1e5e, CoulombBootstrap.lean.
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.CoulombSystem
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Bootstrap

/-! # Uniform chart estimates for the Coulomb monopole system above order two -/

noncomputable section

namespace Submission.Obl.Weinstein__coulombMonopoleChartBounds

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 8

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedMonopole Submission.Lib.FramedWeitzenbock Submission.Lib.ReebFlow
open Submission.Obl.Weinstein__hessianSpectralWindows
open HessianGradient MeasureTheory Set Metric
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (h : OneForm I (M := M))

/-- Bounds for the two quadratic terms and the field give the same order for the principal operator. -/
theorem coulomb_projected_principal_order (L : Variation →L[ℝ] Variation) {s : ℕ → ℝ} (hs : ∃ R : ℝ, ∀ n, |s n| ≤ R)
    {w : ℕ → Configuration I M} (hw : ∀ n, Solves g h (s n) (w n))
    (hd : ∀ n x, g.frame.divergence (g.frame.components (w n).potential) x = 0)
    (m : ℕ) (u : UniformOrder g.frame g.vol m (fun n => monopoleVariation g.frame (w n)))
    (hq : ∀ Q ∈ ({magneticQuadratic,diracQuadratic} : Set (Variation →L[ℝ] Variation →L[ℝ] Variation)),
      UniformOrder g.frame g.vol m (fun n x => L (Q (monopoleVariation g.frame (w n) x) (monopoleVariation g.frame (w n) x)))) :
    UniformOrder g.frame g.vol m (fun n x => L (framePrincipal g.frame (monopoleVariation g.frame (w n)) x)) := by
  let := framed_volume_finite g
  let := FiniteDimensional.completeSpace ℝ E
  let U n := monopoleVariation g.frame (w n)
  let S (V : ℕ → M → Variation) := (∀ n, ContMDiff I 𝓘(ℝ,Variation) ∞ (V n)) ∧ UniformOrder g.frame g.vol m V
  have add {V Z} (v : S V) (z : S Z) : S (fun n x => V n x + Z n x) :=
    ⟨fun n => (v.1 n).add (z.1 n), uniformOrder_add _ _ _ v.1 z.1 v.2 z.2⟩
  have scale {V} (v : S V) : S (fun n x => s n • V n x) :=
    ⟨fun n => (s n • ContinuousLinearMap.id ℝ Variation).contDiff.contMDiff.comp (v.1 n),uniformOrder_param_smul _ _ hs m v.1 v.2⟩
  have fixed {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) : S (fun _ => v) :=
    ⟨fun _ => hv,uniformOrder_fixed _ _ m v⟩
  have mapL {V} (v : S V) : S (fun n x => L (V n x)) :=
    ⟨fun n => L.contDiff.contMDiff.comp (v.1 n),uniformOrder_coefficient _ _ m (A := fun _ => L) contMDiff_const v.1 v.2⟩
  have uS n := monopoleVariation_smooth g.frame (hw n).1
  have quad Q (hQ : Q ∈ ({magneticQuadratic,diracQuadratic} : Set _)) : S (fun n x => L (Q (U n x) (U n x))) :=
    ⟨fun n => L.contDiff.contMDiff.comp ((Q.contDiff.contMDiff.comp (uS n)).clm_apply (uS n)), hq Q hQ⟩
  let F (x : M) : Variation := (-(g.frame.components a x),0,0)
  let G (x : M) : Variation := (g.frame.curl (g.frame.components h) x,0,0)
  have hF : ContMDiff I 𝓘(ℝ,Variation) ∞ F :=
    ((contMDiff_pi_module_iff.mpr fun j => contMDiff_oneForm_apply a (g.frame.vec j)).neg).prodMk_space contMDiff_const
  have hG : ContMDiff I 𝓘(ℝ,Variation) ∞ G :=
    (contMDiff_pi_module_iff.mpr fun j => ChartAxes.smooth_curl g.frame h j).prodMk_space contMDiff_const
  let A (x : M) := -frameCorrection g.frame x
  have hA : ContMDiff I 𝓘(ℝ,Variation →L[ℝ] Variation) ∞ A := (frameCorrection_smooth g.frame).neg
  have hAU : S (fun n x => A x (U n x)) := ⟨fun n => hA.clm_apply (uS n),uniformOrder_coefficient _ _ m hA uS u⟩
  have op := add (add (add (add (scale (quad magneticQuadratic (by simp))) (quad diracQuadratic (by simp))) (scale (mapL (fixed hF)))) (mapL (fixed hG))) (mapL hAU)
  have ident : (fun n x => L (framePrincipal g.frame (U n) x)) = fun n x =>
      s n • L (magneticQuadratic (U n x) (U n x)) + L (diracQuadratic (U n x) (U n x)) +
      s n • L (F x) + L (G x) + L (A x (U n x)) := by
    funext n x
    rw [coulomb_principal_eq g h (hw n) (hd n) x]
    simp only [map_add, map_smul, sub_eq_add_neg, A, neg_apply, map_neg]
    rfl
  change UniformOrder _ _ m (fun n x => L (framePrincipal g.frame (U n) x))
  rw [ident]
  exact op.2

/-- Bounds for the two quadratic terms and the field give the same order for the principal operator. -/
theorem coulomb_principal_order {s : ℕ → ℝ} (hs : ∃ R : ℝ, ∀ n, |s n| ≤ R)
    {w : ℕ → Configuration I M} (hw : ∀ n, Solves g h (s n) (w n))
    (hd : ∀ n x, g.frame.divergence (g.frame.components (w n).potential) x = 0)
    (m : ℕ) (u : UniformOrder g.frame g.vol m (fun n => monopoleVariation g.frame (w n)))
    (hq : ∀ Q ∈ ({magneticQuadratic,diracQuadratic} : Set (Variation →L[ℝ] Variation →L[ℝ] Variation)),
      UniformOrder g.frame g.vol m (fun n x => Q (monopoleVariation g.frame (w n) x) (monopoleVariation g.frame (w n) x))) :
    UniformOrder g.frame g.vol m (fun n => framePrincipal g.frame (monopoleVariation g.frame (w n))) :=
  coulomb_projected_principal_order g h (ContinuousLinearMap.id ℝ Variation) hs hw hd m u hq

/-- It suffices to bound the second Sobolev order of the extended variations. All higher
coordinate estimates then follow on the entire finite chart cover. -/
theorem coulomb_chart_bounds_of_order_two [T2Space M] [I.Boundaryless]
    {s : ℕ → ℝ} (hs : ∃ R : ℝ, ∀ n, |s n| ≤ R) {w : ℕ → Configuration I M}
    (hw : ∀ n, Solves g h (s n) (w n)) (hd : ∀ n x, g.frame.divergence (g.frame.components (w n).potential) x = 0)
    (em : ProductEmbeddings g.frame g.vol Variation) (u : UniformOrder g.frame g.vol 2 (fun n => monopoleVariation g.frame (w n)))
    (m : ℕ) : ∃ C : ℝ, ∀ n i x, x ∈ closedBall (0:BoxSpace) 1 →
      ‖iteratedFDeriv ℝ m (fun p => (g.frame.components (w n).potential (c.chart i p), (w n).spinor (c.chart i p))) x‖ ≤ C := by
  let := framed_volume_finite g
  let U n := monopoleVariation g.frame (w n)
  have uS n := monopoleVariation_smooth g.frame (hw n).1
  have hp (k : ℕ) (uk : UniformOrder g.frame g.vol (k+2) U) := coulomb_principal_order g h hs hw hd (k+2) uk
    (fun Q _ => uniformOrder_bilinear g.frame g.vol Q em em k uS uS uk uk)
  let π := formPart.prod spinPart
  choose C hC using fun i => projected_chart_bounds_of_bootstrap g U uS u hp em π i m
  obtain ⟨D,hD⟩ := Finite.bddAbove_range C
  exact ⟨D,fun n i x hx => (hC i n x hx).trans (hD (mem_range_self i))⟩

end Submission.Obl.Weinstein__coulombMonopoleChartBounds
