import Submission.Obl.Configuration__tetrahedronSignedAreaFormula.Charts

/-!
# Integrability on a finite cover by fractional coordinates

Expand the determinant of the composite differential by multilinearity in
its rows. Every summand is a continuous bounded coefficient times the
Jacobian of a square tuple of fractional coordinates.
-/

namespace Submission.Obl.Configuration__tetrahedronSignedAreaFormula

open Set MeasureTheory Matrix
open scoped ContDiff

noncomputable section

private theorem det_expand {N I : Type} [Fintype N] [DecidableEq N] [Fintype I]
    (A : Matrix N I ℝ) (B : Matrix I N ℝ) :
    (A * B).det = ∑ p : N → I, (∏ i, A i (p i)) * (Matrix.of fun i j ↦ B (p i) j).det := by
  classical
  let D := (Matrix.detRowAlternating (n := N) (R := ℝ)).toMultilinearMap
  have hm : A * B = fun i ↦ ∑ k, A i k • B k := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  change D (A * B) = _
  rw [hm, D.map_sum (fun i k ↦ A i k • B k)]
  exact Finset.sum_congr rfl fun p _ ↦ D.map_smul_univ (fun i ↦ A i (p i)) (fun i ↦ B (p i))

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem det_tuple_minor {c : Fin n → Fraction n} {x : Eucl n}
    (hd : ∀ i, (c i).denominator x ≠ 0) :
    (fderiv ℝ (Fraction.tuple c) x).det = (Matrix.of fun i j ↦
      fderiv ℝ (c i).val x (EuclideanSpace.basisFun (Fin n) ℝ j)).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let L := fderiv ℝ (Fraction.tuple c) x
  change LinearMap.det L.toLinearMap = _
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i j
  let ev := EuclideanSpace.proj (𝕜 := ℝ) (i := i)
  have he : fderiv ℝ (c i).val x = ev.comp L :=
    (ev.hasFDerivAt.comp x ((Fraction.smoothAt_tuple hd).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  rw [LinearMap.toMatrix_apply, Matrix.of_apply, he]
  exact EuclideanSpace.basisFun_repr (Fin n) ℝ _ _

private def coordinateDet (w : Fin n → F → F →L[ℝ] ℝ) (f : Eucl n → F) (x : Eucl n) :=
  (Matrix.of fun i j ↦ w i (f x) (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ j))).det

private theorem integral_patch {s : Set (Eucl n)} (hs : IsOpen s) {f : Eucl n → F}
    (hf : FractionPatch s f) (w : Fin n → F → F →L[ℝ] ℝ) (hw : ∀ i, Continuous (w i)) :
    IntegrableOn (coordinateDet w f) s := by
  classical
  obtain ⟨I,iI,c,K,h,hK,hd,hm,hc,he⟩ := hf
  let u := Fraction.coords c
  let b := Pi.basisFun ℝ I
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let A (y : I → ℝ) : Matrix (Fin n) I ℝ := fun i k ↦ w i (h y) (fderiv ℝ h y (b k))
  let B (x : Eucl n) : Matrix I (Fin n) ℝ := fun k j ↦ fderiv ℝ (c k).val x (e j)
  have hu (x : Eucl n) (hx : x ∈ s) : DifferentiableAt ℝ u x := differentiableAt_pi.mpr
    (fun k ↦ ((c k).smoothAt (hd x hx k)).differentiableAt (by simp))
  have hprod (x : Eucl n) (hx : x ∈ s) : coordinateDet w f x = (A (u x) * B x).det := by
    apply congrArg Matrix.det
    ext i j
    have hf' := (he.eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq (𝕜 := ℝ)
    change w i (f x) (fderiv ℝ f x (e j)) = _
    rw [he hx, hf', fderiv_comp x ((hc _ (hm hx)).differentiableAt one_ne_zero) (hu x hx)]
    change w i (h (u x)) (fderiv ℝ h (u x) (fderiv ℝ u x (e j))) = _
    rw [← b.sum_repr (fderiv ℝ u x (e j))]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    have heval := congrArg (fun L : Eucl n →L[ℝ] ℝ ↦ L (e j)) (fderiv_apply (hu x hx) k)
    change (fderiv ℝ (c k).val x) (e j) = (fderiv ℝ u x (e j)) k at heval
    simp [A, B, b, heval, mul_comm]
  let C (p : Fin n → I) (y : I → ℝ) := ∏ i, A y i (p i)
  have hC (p : Fin n → I) : ContinuousOn (C p) K := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    have ha (i : Fin n) : ContinuousAt (fun v ↦ A v i (p i)) y :=
      ((hw i).continuousAt.comp (hc y hy).continuousAt).clm_apply
        (((hc y hy).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const)
    dsimp only [C]
    fun_prop
  let J (p : Fin n → I) (x : Eucl n) := (fderiv ℝ (Fraction.tuple (c ∘ p)) x).det
  have hJ (p : Fin n → I) : IntegrableOn (J p) s := by
    let π (y : I → ℝ) : Eucl n := WithLp.toLp 2 fun i ↦ y (p i)
    have hπ : Continuous π := by dsimp only [π]; fun_prop
    exact Fraction.integrableOn_det_tuple hs (fun x hx i ↦ hd x hx (p i))
      (hK.image hπ) (fun x hx ↦ ⟨u x,hm hx,rfl⟩)
  have hsum (p : Fin n → I) : IntegrableOn (fun x ↦ C p (u x) * J p x) s := by
    obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hC p)
    exact (hJ p).bdd_mul ((hC p).comp
      (fun x hx ↦ (hu x hx).continuousAt.continuousWithinAt) hm |>.aestronglyMeasurable hs.measurableSet)
      ((ae_restrict_mem hs.measurableSet).mono fun _ hx ↦ hM _ (hm hx))
  have htotal : IntegrableOn (fun x ↦ ∑ p, C p (u x) * J p x) s :=
    integrable_finsetSum (f := fun p x ↦ C p (u x) * J p x) Finset.univ (fun p _ ↦ hsum p)
  apply htotal.congr_fun _ hs.measurableSet
  intro x hx
  rw [hprod x hx, det_expand]
  apply Finset.sum_congr rfl
  intro p _
  rw [show J p x = _ from det_tuple_minor (fun i ↦ hd x hx (p i))]
  rfl

/-- A top-degree determinant with continuous coefficients in the range is absolutely
integrable whenever the map has a finite cover by bounded fractional coordinates. -/
theorem FractionCover.integrableOn_det {s : Set (Eucl n)} (hs : IsOpen s) {f : Eucl n → F}
    (hf : FractionCover s f) (w : Fin n → F → F →L[ℝ] ℝ) (hw : ∀ i, Continuous (w i)) :
    IntegrableOn (fun x ↦ (Matrix.of fun i j ↦
      w i (f x) (fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ j))).det) s := by
  obtain ⟨A,iA,v,ho,hcov,hp⟩ := hf
  have h := integrableOn_finite_iUnion.mpr (fun a ↦ integral_patch (hs.inter (ho a)) (hp a) w hw)
  apply h.mono_set
  intro x hx
  obtain ⟨i,hi⟩ := hcov x hx
  exact mem_iUnion.mpr ⟨i,hx,hi⟩

end

end Submission.Obl.Configuration__tetrahedronSignedAreaFormula
