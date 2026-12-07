import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PerturbedSlice

/-! # The derivative in a fixed slice at a neighboring solution -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert

open Function Set Filter MeasureTheory UniformSpace
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve
open scoped Manifold ContDiff Topology RealInnerProductSpace

private theorem shift_fiber (b c : Fin 3 → ℝ) (s t : Spinor) (v : Variation) :
    let z : Variation := (c - b, t - s, 0)
    quadraticFiber z v + quadraticFiber v z +
      fiberEquiv (0,0,realPair (Complex.I • (t-s)) v.2.1) =
      fiberEquiv (hessianPotential c t v) - fiberEquiv (hessianPotential b s v) := by
  dsimp only
  rw [quadraticFiber_apply,quadraticFiber_apply,← fiberEquiv.map_add,← fiberEquiv.map_add,
    ← fiberEquiv.map_sub]
  apply congrArg fiberEquiv
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianPotential,cliff,realPair,Complex.add_re,Complex.mul_re,
      Complex.add_im, Complex.mul_im,Complex.sub_re,Complex.sub_im,smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;>
        norm_num [hessianPotential,cliff,Fin.sum_univ_three,Complex.add_re,Complex.mul_re,
          Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.sub_im,smul_eq_mul] <;> ring
    · norm_num [hessianPotential,realPair,Complex.add_re,Complex.mul_re,
        Complex.add_im,Complex.mul_im,Complex.sub_re,Complex.sub_im,smul_eq_mul]
      ring

private theorem scalar_orthogonal (z : ℝ) (v : Variation) (h : v.2.2 = 0) :
    inner ℝ (fiberEquiv (0,0,z)) (fiberEquiv v) = 0 := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  change inner ℝ (0 : EuclideanSpace ℝ (Fin 3)) _ + (inner ℝ (0 : WithLp 2 Spinor) _ + inner ℝ z v.2.2) = 0
  simp [h]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a h : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u w : Configuration I M} {r s : ℝ}

omit [FiniteDimensional ℝ E] [CompactSpace M] [BorelSpace M] [T2Space M] in
/-- The difference between the centered derivative and the new Hessian is
confined to the scalar gauge equation. -/
theorem shift_pair (v n : M → Variation) (x : M) (hn : (n x).2.2 = 0) :
    let ξ := displacement g r u s w x
    inner ℝ (fiberEquiv (hessian g r u 1 v x) + quadraticFiber ξ (v x) + quadraticFiber (v x) ξ)
      (fiberEquiv (n x)) = inner ℝ (fiberEquiv (hessian g s w 1 v x)) (fiberEquiv (n x)) := by
  dsimp only
  let S := Real.sqrt (2*r) • u.spinor x
  let T := Real.sqrt (2*s) • w.spinor x
  let b := g.frame.components u.potential x
  let c' := g.frame.components w.potential x
  let ξ := displacement g r u s w x
  let V := fiberEquiv (n x)
  let gauge := fiberEquiv (0,0,realPair (Complex.I • (T-S)) (v x).2.1)
  have eq := shift_fiber b c' S T (v x)
  change quadraticFiber ξ (v x) + quadraticFiber (v x) ξ + gauge = _ at eq
  have eqH : fiberEquiv (hessian g r u 1 v x) + (quadraticFiber ξ (v x) + quadraticFiber (v x) ξ) +
      gauge = fiberEquiv (hessian g s w 1 v x) := by
    rw [add_assoc _ _ gauge,eq,hessian_affine_path,hessian_affine_path g s w,
      one_smul,one_smul,map_add,map_add,hessian_at_zero,hessian_at_zero]
    dsimp only [b,c',S,T]
    abel
  have hp := congrArg (fun y => inner ℝ y V) eqH
  simpa only [inner_add_left,scalar_orthogonal _ _ hn,add_zero,add_assoc,gauge,V,ξ] using hp

variable [I.Boundaryless]

def stateDerivative (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (ξ : GraphHilbert.Space (operator g hu r 1)) :
    GraphHilbert.Space (operator g hu r 1) →L[ℝ] SectionL2 g :=
  let B := graphBilinear g hu r 1 quadraticFiber
  graphAction g hu r 1 + B ξ + B.flip ξ

theorem residual_hasFDerivAt (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (z : GraphHilbert.Space (operator g hu r 1) × ℝ) :
    HasFDerivAt (monopoleResidual g hu r)
      ((stateDerivative g hu z.1).coprod (couplingColumn g)) z := by
  let X := GraphHilbert.Space (operator g hu r 1)
  let B := graphBilinear g hu r 1 quadraticFiber
  let π := ContinuousLinearMap.fst ℝ X ℝ
  have hb := B.hasFDerivAt_of_bilinear (π.hasFDerivAt (x := z)) (π.hasFDerivAt (x := z))
  have hd := (parameterOperator g hu r).hasFDerivAt (x := z) |>.add hb
  apply hd.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  change (graphAction g hu r 1 v.1 + couplingColumn g v.2) +
      (B (π z) (π v) + B (π v) (π z)) =
    (graphAction g hu r 1 v.1 + B z.1 v.1 + B v.1 z.1) + couplingColumn g v.2
  dsimp [π]
  abel

set_option maxHeartbeats 1000000 in
/-- An actual smooth endpoint zero mode annihilates the state derivative in
the entire completed graph, even when the affine slice is centered elsewhere. -/
theorem stateDerivative_orthogonal [ConnectedSpace M] (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    (hw : Solves g h s w) (hirr : ∃ x, w.spinor x ≠ 0) (hs : 0 < s)
    {n : M → Variation} (hn : Eigen g s w 1 0 n)
    (v : GraphHilbert.Space (operator g hu r 1)) :
    let d := ofSmooth g (displacement_smooth (r := r) (s := s) g hu hw.1)
    inner ℝ (stateDerivative g hu (GraphHilbert.testGraph _ d) v)
      (physicalEquiv g (ofSmooth g hn.1 : L2 g)) = 0 := by
  let A := operator g hu r 1
  let A' := operator g hw.1 s 1
  let d := ofSmooth g (displacement_smooth (r := r) (s := s) g hu hw.1)
  let m := ofSmooth g hn.1
  let N := physicalEquiv g (m : L2 g)
  let D := stateDerivative g hu (GraphHilbert.testGraph A d)
  let B := graphBilinear g hu r 1 quadraticFiber
  have hA : A' m = 0 := by
    have hm := (mem_eigenspace_iff g hw.1 s 1 0 m).mpr hn
    simpa only [zero_smul] using Module.End.mem_eigenspace_iff.mp hm
  have hsc (x : M) : (n x).2.2 = 0 := InfinitesimalGauge.kernel_scalar_zero g hs hw hirr hn x
  apply (GraphHilbert.dense_testGraph A).induction_on (p := fun z => inner ℝ (D z) N = 0)
    v (isClosed_eq (D.continuous.inner continuous_const) continuous_const)
  intro z
  let z' := GraphHilbert.testGraph A z
  let d' := GraphHilbert.testGraph A d
  have ht : graphAction g hu r 1 z' = smoothAsLp g (A z) :=
    (graphAction_test g hu r 1 z).trans (physicalEquiv_coe g _)
  have hphys : inner ℝ (smoothAsLp g (A' z)) N = 0 := by
    change inner ℝ _ (physicalEquiv g (m : L2 g)) = _
    rw [← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,
      (operator_symmetric g hw.1 s 1) z m,hA,inner_zero_right]
  apply Eq.trans _ hphys
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hN : (fun x => N x) =ᵐ[g.vol] (fun x => fiberEquiv (n x)) := by
    dsimp only [N]; rw [physicalEquiv_coe]; exact smoothAsLp_ae g m
  change (fun x => inner ℝ ((graphAction g hu r 1 z' + B d' z' + B z' d') x) (N x)) =ᵐ[g.vol] _
  rw [ht]
  filter_upwards [hN,Lp.coeFn_add (smoothAsLp g (A z) + B d' z') (B z' d'),
    Lp.coeFn_add (smoothAsLp g (A z)) (B d' z'), smoothAsLp_ae g (A z), smoothAsLp_ae g (A' z),
    graphBilinear_test g hu r 1 quadraticFiber d z,graphBilinear_test g hu r 1 quadraticFiber z d]
      with x hx h₁ h₂ h₃ h₄ h₅ h₆
  simp only [Pi.add_apply] at h₁ h₂
  rw [h₁,h₂,hx,h₃,h₄]
  exact (congrArg (fun y => inner ℝ y (fiberEquiv (n x)))
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl h₅) h₆)).trans
      (shift_pair g (r := r) (s := s) (u := u) (w := w) (field g z) n x (hsc x))

end Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
