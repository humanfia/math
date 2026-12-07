-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianEnergyIdentity.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock SpectralBands
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

theorem fiberPair_comm (v w : Variation) : fiberPair v w = fiberPair w v := by
  simp only [fiberPair_apply,variationPair,← spinPair_value]
  simp only [mul_comm (v.1 _) (w.1 _),spinPair_comm v.2.1 w.2.1,mul_comm v.2.2 w.2.2]

def mixed (i j : Fin 3) (v w : Variation) : ℝ :=
  fiberPair v (hessianSymbolRow i (hessianSymbolRow j w))

theorem mixed_skew {i j : Fin 3} (hij : i ≠ j) (v w : Variation) :
    mixed i j w v = -mixed i j v w :=
  (fiberPair_comm w _).trans (row_pair_skew hij v w)

def gradientSquare (d : Fin 3 → Variation) : ℝ := ∑ i, fiberPair (d i) (d i)
def principal (d : Fin 3 → Variation) : Variation := ∑ i, hessianSymbolRow i (d i)

private theorem principal_square (d : Fin 3 → Variation) :
    fiberPair (principal d) (principal d) =
      gradientSquare d - 2 * ∑ i : Fin 3, mixed i (i+1) (d i) (d (i+1)) := by
  let v (i : Fin 3) := hessianSymbolRow i (d i)
  have h01 : fiberPair (v 1) (v 0) = fiberPair (v 0) (v 1) := fiberPair_comm _ _
  have h12 : fiberPair (v 2) (v 1) = fiberPair (v 1) (v 2) := fiberPair_comm _ _
  have h20 : fiberPair (v 0) (v 2) = fiberPair (v 2) (v 0) := fiberPair_comm _ _
  change fiberPair (∑ i, v i) (∑ i, v i) = _
  simp only [Fin.sum_univ_three,map_add,add_apply,h01,h12,h20,gradientSquare]
  have hh (i j : Fin 3) : fiberPair (v i) (v j) = -mixed i j (d i) (d j) := row_skew i _ _
  simp only [show ∀ i, fiberPair (v i) (v i) = fiberPair (d i) (d i) from fun i => row_isometry i _ _,
    hh]
  norm_num
  ring

/-- The first-order divergence flux accounting for all off-diagonal Clifford terms. -/
def flux (v : Variation) (d : Fin 3 → Variation) (i : Fin 3) : ℝ :=
  mixed i (i+1) v (d (i+1)) - mixed (i+2) i v (d (i+2))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  (f : Frame I M)

omit [IsManifold I ∞ M] in
private theorem mixed_smooth (i j : Fin 3) {v w : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y => mixed i j (v y) (w y)) :=
  (fiberPair.contDiff.contMDiff.comp hv).clm_apply
    ((hessianSymbolRow i).contDiff.contMDiff.comp ((hessianSymbolRow j).contDiff.contMDiff.comp hw))

private theorem deriv_mixed (P : OneForm I (M := M)) {v w : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (hw : ContMDiff I 𝓘(ℝ,Variation) ∞ w) (i j k : Fin 3) (x : M) :
    f.deriv k (fun y => mixed i j (v y) (w y)) x =
      mixed i j (nabla f P k v x) (w x) + mixed i j (v x) (nabla f P k w x) := by
  have h₁ : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun y => hessianSymbolRow j (w y)) :=
    (hessianSymbolRow j).contDiff.contMDiff.comp hw
  have h₂ : ContMDiff I 𝓘(ℝ,Variation) ∞ (fun y => hessianSymbolRow i (hessianSymbolRow j (w y))) :=
    (hessianSymbolRow i).contDiff.contMDiff.comp h₁
  simpa only [mixed,nabla_row f P h₁,nabla_row f P hw] using nabla_pair f P hv h₂ k x

theorem flux_smooth (P : OneForm I (M := M)) {v : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => flux (v x) (fun k => nabla f P k v x) i) :=
  (mixed_smooth i (i+1) hv (nabla_smooth f P hv (i+1))).sub
    (mixed_smooth (i+2) i hv (nabla_smooth f P hv (i+2)))

private theorem deriv_flux (P : OneForm I (M := M)) {v : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (i : Fin 3) (x : M) :
    let d := fun k => nabla f P k v
    f.deriv i (fun y => flux (v y) (fun k => d k y) i) x =
      (mixed i (i+1) (d i x) (d (i+1) x) + mixed i (i+1) (v x) (nabla f P i (d (i+1)) x)) -
      (mixed (i+2) i (d i x) (d (i+2) x) + mixed (i+2) i (v x) (nabla f P i (d (i+2)) x)) := by
  dsimp only
  let A := fun y => mixed i (i+1) (v y) (nabla f P (i+1) v y)
  let B := fun y => mixed (i+2) i (v y) (nabla f P (i+2) v y)
  have ha := mixed_smooth i (i+1) hv (nabla_smooth f P hv (i+1))
  have hb := mixed_smooth (i+2) i hv (nabla_smooth f P hv (i+2))
  have hx := ((ha.mdifferentiable (by simp) x).hasMFDerivAt.sub (hb.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
  have hx' := DFunLike.congr_fun hx (f.vec i x)
  change f.deriv i (fun y => A y - B y) x = f.deriv i A x - f.deriv i B x at hx'
  change f.deriv i (fun y => A y - B y) x = _
  rw [hx']
  dsimp only [A,B]
  rw [deriv_mixed f P hv (nabla_smooth f P hv _),deriv_mixed f P hv (nabla_smooth f P hv _)]

/-- The frame commutators contribute terms linear in the covariant gradient. -/
def frameError (x : M) (v : Variation) (d : Fin 3 → Variation) : ℝ :=
  (∑ i, ∑ k, f.christoffel i i k x * flux v d k) -
    ∑ i : Fin 3, mixed i (i+1) v (∑ k, f.bracket i (i+1) k x • d k)

/-- Only the curvature of the scalar unitary connection occurs in the remainder. -/
def curvatureError (v : Variation) (F : Fin 3 → ℝ) : ℝ :=
  -∑ i : Fin 3, F i * mixed i (i+1) v (phase v)

private theorem cyclic_divergence (v : Variation) (d : Fin 3 → Variation)
    (dd : Fin 3 → Fin 3 → Variation) :
    (∑ i : Fin 3, ((mixed i (i+1) (d i) (d (i+1)) + mixed i (i+1) v (dd i (i+1))) -
        (mixed (i+2) i (d i) (d (i+2)) + mixed (i+2) i v (dd i (i+2))))) =
      2 * (∑ i : Fin 3, mixed i (i+1) (d i) (d (i+1))) +
        ∑ i : Fin 3, mixed i (i+1) v (dd i (i+1) - dd (i+1) i) := by
  have hs (i j : Fin 3) (hij : i ≠ j) : mixed i j (d j) (d i) = -mixed i j (d i) (d j) :=
    mixed_skew hij _ _
  have hd (a b : Variation) (i j : Fin 3) :
      mixed i j v (a-b) = mixed i j v a - mixed i j v b := by simp [mixed]
  norm_num [Fin.sum_univ_three,hd]
  rw [hs 0 1 (by decide),hs 1 2 (by decide),hs 2 0 (by decide)]
  ring

theorem energy_density [FiniteDimensional ℝ E] [I.Boundaryless]
    {P : OneForm I (M := M)} {F : TwoForm I (M := M)} (hF : IsExteriorDerivative I P F)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    let d := fun k y => nabla f P k v y
    let dx := fun k => d k x
    let b := fun y i => flux (v y) (fun k => d k y) i
    gradientSquare dx = fiberPair (principal dx) (principal dx) + f.divergence b x +
      frameError f x (v x) dx + curvatureError (v x) (fun i => F x (f.vec i x) (f.vec (i+1) x)) := by
  dsimp only
  let d := fun k => nabla f P k v x
  let dd := fun i j => nabla f P i (nabla f P j v) x
  have hdiv := cyclic_divergence (v x) d dd
  have hcomm (i : Fin 3) : dd i (i+1) - dd (i+1) i =
      (∑ k, f.bracket i (i+1) k x • d k) + F x (f.vec i x) (f.vec (i+1) x) • phase (v x) :=
    nabla_commutator f hF hv i (i+1) x
  have hlin (i j : Fin 3) (z a b : Variation) (c : ℝ) :
      mixed i j z (a+c•b) = mixed i j z a + c*mixed i j z b := by simp [mixed]
  simp_rw [hcomm,hlin] at hdiv
  rw [Finset.sum_add_distrib] at hdiv
  rw [principal_square]
  delta Frame.divergence
  simp_rw [deriv_flux f P hv]
  rw [Finset.sum_sub_distrib]
  change _ = _ + ((_ : ℝ) - _) + frameError f x (v x) d + _
  dsimp only [frameError,curvatureError]
  change gradientSquare d = gradientSquare d - 2*(_) +
    ((∑ i : Fin 3, ((mixed i (i+1) (d i) (d (i+1)) + mixed i (i+1) (v x) (dd i (i+1))) -
    (mixed (i+2) i (d i) (d (i+2)) + mixed (i+2) i (v x) (dd i (i+2))))) - _) + _ + _
  rw [hdiv]
  ring

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGradient
