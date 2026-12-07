import Submission.Lib.SliceHandle
import Submission.Lib.TraceGluing

-- Adapted from o011, x0019 at 59cdbca, Piccirillo__commonFusionOfSliceBraid/Projection.lean.
namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open Submission.Lib.KnotTrace LeanEval.KnotTheory MeasureTheory Function Set Filter
open scoped Topology

/-- A parametrized planar region in three-space is null. Apply the
equal-dimensional Sard estimate to the map constant in the third variable. -/
theorem null_planar_image {F : Plane → R3} {s : Set Plane}
    (hf : ∀ p ∈ s, DifferentiableAt ℝ F p) : volume (F '' s) = 0 := by
  let π : R3 →L[ℝ] Plane :=
    (EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  let G := F ∘ π
  have hπ : Surjective π := by
    rintro ⟨x,y⟩
    exact ⟨WithLp.toLp 2 ![x,y,0], rfl⟩
  have eq : F '' s = G '' (π ⁻¹' s) := by rw [image_comp, image_preimage_eq _ hπ]
  rw [eq]
  let e : R3 := WithLp.toLp 2 ![0,0,1]
  have hπe : π e = 0 := rfl
  have he : e ≠ 0 := by
    intro eq
    have := congrArg (fun v : R3 => v 2) eq
    exact one_ne_zero (this : (1 : ℝ) = 0)
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun p => fderiv ℝ F (π p) ∘L π)
    (fun x hx => ((hf _ hx).hasFDerivAt.comp x π.hasFDerivAt).hasFDerivWithinAt)
  intro p hp
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
  intro hz
  have hi := LinearMap.ker_eq_bot.mp hz
  exact he (hi (a₁ := e) (a₂ := 0) (by simp [hπe]))

/-- A single ambient shear, fixing the floor, separates every marked point
of an embedded disk from every other point in its spatial projection. -/
theorem shear_separating {J : Knot} (D : TransverseSliceDisk J) {C : Set Plane}
    (hC : C.Finite) (hsub : C ⊆ disk2) :
    ∃ A : TransverseSliceDisk J, (∀ p, (A.disk p).2 = (D.disk p).2) ∧
      ∀ p ∈ C, ∀ q ∈ disk2, (A.disk p).1 = (A.disk q).1 → p = q := by
  classical
  let X (p : Plane) := (D.disk p).1
  let h (p : Plane) := (D.disk p).2
  let bad (p q : Plane) := (h p - h q)⁻¹ • (X q - X p)
  let E (p : Plane) := bad p '' {q | h p ≠ h q}
  have null (p : Plane) : volume (E p) = 0 := by
    apply null_planar_image
    intro q hq
    exact (((differentiableAt_const _).sub (D.smooth.snd.differentiable (by decide) q)).inv
      (sub_ne_zero.mpr hq)).smul ((D.smooth.fst.differentiable (by decide) q).sub_const _)
  have nullC : volume (⋃ p : C, E p) = 0 := by
    let := hC.fintype
    exact measure_iUnion_null (fun p => null p)
  obtain ⟨v,hv⟩ : ∃ v : R3, v ∉ ⋃ p : C, E p := by
    by_contra! hall
    have e : (⋃ p : C, E p) = univ := eq_univ_of_forall hall
    rw [e] at nullC
    exact (isOpen_univ.measure_pos (μ := volume) (univ_nonempty : (univ : Set R3).Nonempty)).ne' nullC
  let S : FourSpace →L[ℝ] FourSpace :=
    ((ContinuousLinearMap.fst ℝ R3 ℝ) +
      (ContinuousLinearMap.snd ℝ R3 ℝ).smulRight v).prod (ContinuousLinearMap.snd ℝ R3 ℝ)
  have si : Injective S := by
    rintro ⟨x,t⟩ ⟨y,u⟩ eq
    obtain ⟨h₁,rfl⟩ := Prod.mk.inj eq
    exact Prod.ext (add_right_cancel h₁) rfl
  let A : TransverseSliceDisk J := {
    disk := S ∘ D.disk
    smooth := S.contDiff.comp D.smooth
    injOn := si.injOn.comp D.injOn (mapsTo_univ _ _)
    height_nonneg := D.height_nonneg
    height_zero := D.height_zero
    immersion := fun p hp => by
      rw [(S.hasFDerivAt.comp p (D.smooth.differentiable (by decide) p).hasFDerivAt).fderiv]
      exact si.comp (D.immersion p hp)
    boundary := by
      rw [← D.boundary]
      exact image_congr fun p hp => by
        change X p + h p • v = X p
        have hz : h p = 0 := (D.height_zero p (le_of_eq hp)).mpr hp
        rw [hz, zero_smul, add_zero]
    transverse := D.transverse
  }
  refine ⟨A, fun _ => rfl, ?_⟩
  intro p hp q hq heq
  change X p + h p • v = X q + h q • v at heq
  by_cases hh : h p = h q
  · rw [hh] at heq
    exact D.injOn (hsub hp) hq (Prod.ext (add_right_cancel heq) hh)
  · exfalso
    apply hv (mem_iUnion.mpr ⟨⟨p,hp⟩, q, hh, ?_⟩)
    have he : (h p - h q) • v = X q - X p := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (h p • v), heq, add_comm])
    change (h p - h q)⁻¹ • (X q - X p) = v
    rw [← he, inv_smul_smul₀ (sub_ne_zero.mpr hh)]

/-- If a regular projected point has a singleton fiber on the closed disk,
the same holds throughout a neighborhood of it. -/
theorem projected_patch {X : Plane → R3} (hs : ContDiff ℝ (⊤ : ℕ∞) X) {p : Plane}
    (hp : Injective (fderiv ℝ X p))
    (single : ∀ q ∈ disk2, X p = X q → p = q) :
    ∀ᶠ x in 𝓝 p, Injective (fderiv ℝ X x) ∧ ∀ q ∈ disk2, X x = X q → x = q := by
  obtain ⟨L, _, hL⟩ := Submission.Lib.TraceGluing.local_left_inverse hs.contDiffAt hp
  obtain ⟨U, hU, oU, pU⟩ := mem_nhds_iff.mp hL
  have hc := (Submission.Lib.SliceHandle.disk2_compact.diff oU).image hs.continuous
  have hxp : X p ∉ X '' (disk2 \ U) := by
    rintro ⟨q, ⟨hq, nq⟩, he⟩
    exact nq (single q hq he.symm ▸ pU)
  have hreg : IsOpen {x | Injective (fderiv ℝ X x)} :=
    ContinuousLinearMap.isOpen_injective.preimage (hs.continuous_fderiv (by decide))
  filter_upwards [hreg.mem_nhds hp, oU.mem_nhds pU,
    (hc.isClosed.isOpen_compl.preimage hs.continuous).mem_nhds hxp] with x hxr hxU hx
  refine ⟨hxr, ?_⟩
  intro q hq he
  have hqU : q ∈ U := by
    by_contra nq
    exact hx ⟨q, ⟨hq,nq⟩, he.symm⟩
  exact (hU hxU).symm.trans ((congrArg L he).trans (hU hqU))

/-- At a critical point of height, immersion of the original disk gives full
rank of its spatial projection. -/
theorem projection_regular_at_critical {J : Knot} (D : TransverseSliceDisk J)
    {p : Plane} (hp : p ∈ disk2) (critical : fderiv ℝ (fun x => (D.disk x).2) p = 0) :
    Injective (fderiv ℝ (fun x => (D.disk x).1) p) := by
  have dx := (D.smooth.fst.differentiable (by decide) p).hasFDerivAt
  have dh := (D.smooth.snd.differentiable (by decide) p).hasFDerivAt
  have df : fderiv ℝ D.disk p = _ := (dx.prodMk dh).fderiv
  intro v w vw
  apply D.immersion p hp
  rw [df]
  apply Prod.ext vw
  change fderiv ℝ (fun x => (D.disk x).2) p v = fderiv ℝ (fun x => (D.disk x).2) p w
  simp [critical]

/-- Arbitrary smooth changes of height supported over regular, spatially
separated patches preserve injectivity and immersion, even for large changes. -/
theorem embedded_after_height_change {J : Knot} (D : TransverseSliceDisk J) {U : Set Plane}
    {g : Plane → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (patch : ∀ x ∈ U, Injective (fderiv ℝ (fun y => (D.disk y).1) x) ∧
      ∀ q ∈ disk2, (D.disk x).1 = (D.disk q).1 → x = q)
    (hfix : ∀ x ∈ disk2, x ∉ U → g =ᶠ[𝓝 x] (fun y => (D.disk y).2)) :
    let F := fun x => ((D.disk x).1, g x)
    InjOn F disk2 ∧ ∀ x ∈ disk2, Injective (fderiv ℝ F x) := by
  classical
  intro F
  constructor
  · intro x hx y hy he
    have exy := congrArg Prod.fst he
    change (D.disk x).1 = (D.disk y).1 at exy
    by_cases xu : x ∈ U
    · exact (patch x xu).2 y hy exy
    by_cases yu : y ∈ U
    · exact ((patch y yu).2 x hx exy.symm).symm
    apply D.injOn hx hy
    apply Prod.ext exy
    exact (hfix x hx xu).eq_of_nhds.symm.trans ((congrArg Prod.snd he).trans (hfix y hy yu).eq_of_nhds)
  · intro x hx
    by_cases xu : x ∈ U
    · have dx := (D.smooth.fst.differentiable (by decide) x).hasFDerivAt
      have hdf : fderiv ℝ F x = _ := (dx.prodMk (hg.differentiable (by decide) x).hasFDerivAt).fderiv
      intro v w he
      rw [hdf] at he
      exact (patch x xu).1 (congrArg Prod.fst he)
    · have he : F =ᶠ[𝓝 x] D.disk := (hfix x hx xu).mono fun y hy => Prod.ext rfl hy
      rw [he.fderiv_eq]
      exact D.immersion x hx

end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
