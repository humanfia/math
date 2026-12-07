import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.RegularDegree
import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.RadialProperness
import Submission.Obl.Surgery__sphericalTetrahedronSignedCount.RegularValues
import Submission.Obl.Configuration__tetrahedronSignedAreaFormula

/-!
# A common signed count for any direction map

The radial extension identifies the frozen spherical count with the
oriented count of an equal-dimensional Euclidean map. Compactness and
target paths imply one integer works almost everywhere.
-/

namespace Submission.Obl.Surgery__sphericalTetrahedronSignedCount

open Set Filter Topology MeasureTheory Function
open Submission.Lib.CubicalGraphStokes Submission.Lib.TetrahedronDegree Submission.Lib.TetrahedronIntegral
open Submission.Obl.Configuration__tetrahedronSignedAreaFormula
open scoped ContDiff

noncomputable section

private theorem fiberSum_eq_in_coordinates {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃L[ℝ] Coord n) {D T : Set X} (hD : IsOpen D) (hT : IsOpen T)
    {f : X → X} (hf : ∀ x ∈ D, ContDiffAt ℝ ∞ f x) (hproper : CompactOver D f T)
    {y₁ y₂ : X} (hj : JoinedIn T y₁ y₂)
    {s₁ s₂ : Finset X} (hm₁ : ∀ x, x ∈ s₁ ↔ x ∈ D ∧ f x = y₁)
    (hr₁ : ∀ x ∈ s₁, (fderiv ℝ f x).det ≠ 0)
    (hm₂ : ∀ x, x ∈ s₂ ↔ x ∈ D ∧ f x = y₂)
    (hr₂ : ∀ x ∈ s₂, (fderiv ℝ f x).det ≠ 0) : fiberSum f s₁ = fiberSum f s₂ := by
  classical
  let F := e ∘ f ∘ e.symm
  let D' := e.symm ⁻¹' D
  let T' := e.symm ⁻¹' T
  have hF (z) (hz : z ∈ D') : ContDiffAt ℝ ∞ F z :=
    e.contDiff.contDiffAt.comp z ((hf _ hz).comp z e.symm.contDiff.contDiffAt)
  have hP : CompactOver D' F T' := by
    intro K hK hKT
    have hc := hproper (hK.image e.symm.continuous) (by rintro _ ⟨x,hx,rfl⟩; exact hKT hx)
    convert hc.image e.continuous using 1
    ext z
    constructor
    · rintro ⟨hz,hw⟩
      exact ⟨e.symm z,⟨hz,F z,hw,e.symm_apply_apply _⟩,e.apply_symm_apply z⟩
    · rintro ⟨z,⟨hz,w,hw,he⟩,rfl⟩
      have he' : w = e (f z) := by rw [← he,e.apply_symm_apply]
      simpa [D',F,he'] using (show z ∈ D ∧ w ∈ K from ⟨hz,hw⟩)
  have hJ (z) (hz : z ∈ D) : (fderiv ℝ F (e z)).det = (fderiv ℝ f z).det := by
    have hg : HasFDerivAt f (fderiv ℝ f z) (e.symm (e z)) := by
      simpa only [e.symm_apply_apply] using ((hf _ hz).differentiableAt (by simp)).hasFDerivAt
    have h := e.hasFDerivAt.comp (e z) (hg.comp (e z) e.symm.hasFDerivAt)
    rw [show fderiv ℝ F (e z) = _ from h.fderiv]
    exact LinearMap.det_conj (fderiv ℝ f z).toLinearMap e.toLinearEquiv
  let t (s : Finset X) := s.map e.toEquiv.toEmbedding
  have HM (s : Finset X) (y : X) (hm : ∀ x, x ∈ s ↔ x ∈ D ∧ f x = y) :
      ∀ z, z ∈ t s ↔ z ∈ D' ∧ F z = e y := by
    intro z
    obtain ⟨z,rfl⟩ := e.surjective z
    simpa [t,D',F] using hm z
  have HR (s : Finset X) (y : X) (hm : ∀ x, x ∈ s ↔ x ∈ D ∧ f x = y)
      (hr : ∀ x ∈ s, (fderiv ℝ f x).det ≠ 0) : ∀ z ∈ t s, (fderiv ℝ F z).det ≠ 0 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact (hJ x ((hm x).mp hx).1) ▸ hr x hx
  have HS (s : Finset X) (y : X) (hm : ∀ x, x ∈ s ↔ x ∈ D ∧ f x = y) :
      fiberSum F (t s) = fiberSum f s := by
    unfold fiberSum t
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x hx
    change (if 0 < (fderiv ℝ F (e x)).det then (1 : ℤ) else -1) = _
    rw [hJ x ((hm x).mp hx).1]
  have hj' : JoinedIn T' (e y₁) (e y₂) := (hj.map e.continuous.continuousOn).mono
    (by rintro _ ⟨z,hz,rfl⟩; simpa [T'] using hz)
  have he := fiberSum_eq_of_joined (hD.preimage e.symm.continuous) (hT.preimage e.symm.continuous)
    hF hP hj' (HM _ _ hm₁) (HR _ _ hm₁ hr₁) (HM _ _ hm₂) (HR _ _ hm₂ hr₂)
  simpa only [HS _ _ hm₁,HS _ _ hm₂] using he

/-- The signed sum in the frozen outward sphere frames has an essentially
constant integer value for every smooth loop and every powered direction. -/
theorem exists_signedCount {p : SmoothLoop} (G : DirectionMap p) : ∃ k : ℤ, HasSignedCount G k := by
  classical
  obtain ⟨a,_,hj⟩ := ae_joined_radialTargets
  have hgeneric := hj.and (ae_finite_regular_fiber G)
  have hS : sphereMeasure univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero volume)
  have hμ : targetMeasure 6 univ ≠ 0 := by
    rw [targetMeasure,Measure.pi_univ]
    exact Finset.prod_ne_zero_iff.mpr (fun _ _ ↦ hS)
  have : NeBot (ae (targetMeasure 6)) := ae_neBot.mpr fun h ↦ hμ (by simp [h])
  obtain ⟨y₀,hj₀,s₀,hm₀,hr₀⟩ := hgeneric.exists
  let count (s : Finset Total) := ∑ z ∈ s, if 0 < jacobian G z then (1 : ℤ) else -1
  let r (_ : Fin 6) : ℝ := 1/2
  have hr (i) : r i ∈ Ioo 0 1 := by norm_num [r]
  obtain ⟨t₀,hmT₀,hrT₀,hsum₀⟩ := radial_signed_fiber G (count s₀) r hr y₀ s₀ hm₀ hr₀ rfl
  refine ⟨count s₀,?_⟩
  filter_upwards [hgeneric] with y h
  obtain ⟨hjy,s,hm,hs⟩ := h
  obtain ⟨t,hmT,hrT,hsum⟩ := radial_signed_fiber G (count s) r hr y s hm hs rfl
  refine ⟨s,hm,hs,?_⟩
  change count s = count s₀
  rw [← hsum,← hsum₀]
  let e : ThickSpace ≃L[ℝ] Coord 24 := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) finProdFinEquiv
  exact fiberSum_eq_in_coordinates e open_radialDomain isOpen_goodRadialTargets
    (fun x hx ↦ smoothAt_radialExtension G (Submission.Obl.Configuration__tetrahedronSignedAreaFormula.interior_subset hx.1))
    (fun {_} hK hKT ↦ isCompact_radial_preimage G hK hKT) (hjy.symm.trans hj₀) hmT hrT hmT₀ hrT₀

/-- In particular the remaining nonvanishing condition can be tested with the
integral of the actual powered map. -/
theorem nonzero_signedCount_iff {p : SmoothLoop} (G : DirectionMap p) :
    (∃ k : ℤ, k ≠ 0 ∧ HasSignedCount G k) ↔ pullbackIntegral G ≠ 0 := by
  constructor
  · rintro ⟨k,hk,h⟩
    rw [Submission.Configuration.tetrahedronSignedAreaFormula p G k h]
    exact_mod_cast hk
  · intro h
    obtain ⟨k,hk⟩ := exists_signedCount G
    refine ⟨k,?_,hk⟩
    intro he
    exact h (by rw [Submission.Configuration.tetrahedronSignedAreaFormula p G k hk,he,Int.cast_zero])

end

end Submission.Obl.Surgery__sphericalTetrahedronSignedCount
