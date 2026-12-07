import Submission.Obl.Root.NoncriticalPartition
import Submission.Obl.Root.SubgradientMass

open Set MeasureTheory InnerProductSpace
open scoped ENNReal

namespace Submission.Obl.Root.WeakMongeAmpere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The absolutely continuous Jacobian contribution never exceeds the full
weighted subgradient-image mass. Only derivatives within the given set are needed. -/
theorem weighted_subgradient_area_lower
    {φ : E → ℝ} (hdom : FenchelReal.domain φ = univ)
    {F : E → E} {J : E → E →L[ℝ] E} {D s : Set E}
    (hD : MeasurableSet D) (hDs : D ⊆ s)
    (hd : ∀ x ∈ D, HasFDerivWithinAt F (J x) D x)
    (hJ : ∀ x ∈ D, (J x).det ≠ 0)
    (hsupport : ∀ x ∈ D, ∀ z, φ x+inner ℝ (F x) (z-x) ≤ φ z)
    (g : E → ℝ≥0∞) :
    (∫⁻ x in D, ENNReal.ofReal |(J x).det| * g (F x)) ≤
      volume.withDensity g (subgradientImage φ s) := by
  obtain ⟨t,htmeas,htdis,htcov,htsub,htinj⟩ := noncritical_injective_partition hD hd hJ
  let ν := volume.withDensity g
  let ψ := FenchelReal.conjugate φ
  have hψ : ConvexOn ℝ univ ψ := FenchelReal.conjugate_convex hdom
  have hdiff : ∀ᵐ y ∂ν, DifferentiableAt ℝ ψ y :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (Submission.Lib.Brenier.ConvexGradientLaw.ae_differentiable_convex hψ volume)
  have htder (n) : ∀ x ∈ t n, HasFDerivWithinAt F (J x) (t n) x :=
    fun x hx => (hd x (htsub n hx)).mono (htsub n)
  have himg (n) : MeasurableSet (F '' t n) :=
    measurable_image_of_fderivWithin (htmeas n) (htder n) (htinj n)
  have himgdis : Pairwise (fun i j => AEDisjoint ν (F '' t i) (F '' t j)) := by
    intro i j hij
    change ν (F '' t i ∩ F '' t j) = 0
    apply measure_mono_null _ (ae_iff.mp hdiff)
    rintro y ⟨⟨x,hx,rfl⟩,z,hz,hzy⟩ hdy
    have hxe : gradient ψ (F x) = x :=
      Submission.Lib.Brenier.ConvexGradientLaw.gradient_eq_of_support hdy
        (FenchelReal.support_conjugate hdom (hsupport x (htsub i hx)))
    have hze : gradient ψ (F z) = z :=
      Submission.Lib.Brenier.ConvexGradientLaw.gradient_eq_of_support (hzy.symm ▸ hdy)
        (FenchelReal.support_conjugate hdom (hsupport z (htsub j hz)))
    have hxz : x = z := by rw [hzy] at hze; exact hxe.symm.trans hze
    exact Set.disjoint_left.mp (htdis hij) hx (hxz.symm ▸ hz)
  have hpart (n) :
      (∫⁻ x in t n, ENNReal.ofReal |(J x).det| * g (F x)) = ν (F '' t n) := by
    rw [show ν = volume.withDensity g from rfl, withDensity_apply _ (himg n)]
    exact (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (htmeas n) (htder n) (htinj n) g).symm
  calc
    (∫⁻ x in D, ENNReal.ofReal |(J x).det| * g (F x)) =
        ∑' n, ∫⁻ x in t n, ENNReal.ofReal |(J x).det| * g (F x) := by
      rw [← htcov, lintegral_iUnion htmeas htdis]
    _ = ∑' n, ν (F '' t n) := by simp_rw [hpart]
    _ = ν (⋃ n, F '' t n) := (measure_iUnion₀ himgdis (fun n => (himg n).nullMeasurableSet)).symm
    _ ≤ ν (subgradientImage φ s) := by
      apply measure_mono
      rintro y ⟨_,⟨n,rfl⟩,x,hx,rfl⟩
      exact ⟨x,hDs (htsub n hx),hsupport x (htsub n hx)⟩

end Submission.Obl.Root.WeakMongeAmpere
