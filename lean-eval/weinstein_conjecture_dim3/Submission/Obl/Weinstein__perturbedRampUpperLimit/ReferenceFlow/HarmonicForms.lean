-- Adapted from this LOT tree, o058/x0145 at c32e000, HarmonicForms.lean.
-- Adapted from this LOT tree, o028/x0135 at d61a626, HarmonicForms.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows
import Submission.Obl.Weinstein__boundedCoulombGauge.CoulombEstimate

/-! # The finite-dimensional space of harmonic connection coefficients -/

noncomputable section

namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Obl.Weinstein__hessianSpectralWindows
open VariationHilbert Set MeasureTheory
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

def referenceConfig (a : OneForm I (M := M)) : Configuration I M := by
  let (x : M) : ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))
  exact ⟨a,0,0⟩

private def connectionLift : C(M,Fin 3 → ℝ) →ₗ[ℝ] (M → Variation) where
  toFun b x := (b x,0,0)
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp

omit [IsManifold I ∞ M] [MeasurableSpace M] in
private theorem lift_smooth_iff (b : C(M,Fin 3 → ℝ)) :
    ContMDiff I 𝓘(ℝ,Variation) ∞ (connectionLift b) ↔ ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b :=
  ⟨fun h => (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)).contDiff.contMDiff.comp h,
    fun h => h.prodMk_space contMDiff_const⟩

private lemma lift_hessian (b : C(M,Fin 3 → ℝ)) (x : M) :
    hessian g 0 (referenceConfig a) 0 (connectionLift b) x =
      (g.frame.curl b x, 0, g.frame.divergence b x) := by
  rw [hessian_zero_spinor g 0 0 (referenceConfig a) (fun _ => rfl)]
  have hd (B : M → Fin 3 → ℝ) : g.frame.dirac B (fun _ => 0) x = 0 := by
    simpa only [zero_smul] using ContactSpinConnection.dirac_complex_smul g.frame B
      (s := fun _ => 0) contMDiff_const 0 x
  have hder (j : Fin 3) : g.frame.deriv j (fun _ => (0 : ℝ)) x = 0 := by
    rw [Frame.deriv, mfderiv_const]
    rfl
  change (fun j => g.frame.curl b x j - g.frame.deriv j (fun _ => (0 : ℝ)) x,
    g.frame.dirac _ (fun _ => 0) x, g.frame.divergence b x) = _
  simp only [hd,hder,sub_zero]

/-- Smooth real one-form coefficients with zero curl and zero divergence,
in their uniform norm on the compact manifold. -/
def harmonicSpace : Submodule ℝ C(M,Fin 3 → ℝ) :=
  (SpectralBands.eigenSpace g 0 (referenceConfig a) 0 0).comap connectionLift

theorem mem_harmonic (b : C(M,Fin 3 → ℝ)) : b ∈ harmonicSpace g ↔
    ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ b ∧
      (∀ x, g.frame.curl b x = 0) ∧ ∀ x, g.frame.divergence b x = 0 := by
  change Eigen g 0 (referenceConfig a) 0 0 (connectionLift b) ↔ _
  rw [Eigen, lift_smooth_iff]
  apply and_congr_right
  intro _
  simp only [lift_hessian,zero_smul]
  constructor
  · intro h
    exact ⟨fun x => congrArg Prod.fst (h x), fun x => congrArg (fun v : Variation => v.2.2) (h x)⟩
  · rintro ⟨hc,hd⟩ x
    rw [hc,hd]
    rfl

def harmonicPotential (b : harmonicSpace g) : OneForm I (M := M) :=
  ContactSpinConnection.oneFormOfComponents g.frame b.val
    (contMDiff_pi_module_iff.mp ((mem_harmonic g b.val).mp b.property).1)

theorem harmonic_components (b : harmonicSpace g) : g.frame.components (harmonicPotential g b) = b.val :=
  ContactSpinConnection.components_oneFormOfComponents g.frame _ _

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M]

/-- A smooth pure connection field in the measured domain of the reference Hessian. -/
def formDomain (B : C(M, Fin 3 → ℝ)) (hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B) : Domain g :=
  ofSmooth g ((lift_smooth_iff B).mpr hB)

def referenceHessian : Domain g →ₗ[ℝ] Domain g :=
  operator g (u := referenceConfig a) (contMDiff_const (c := (0 : Spinor))) 0 0

theorem referenceHessian_resolution : Nonempty (DiscreteSpectral.Resolution (referenceHessian g)) :=
  hessian_resolution_of_weak_eigen g (u := referenceConfig a) contMDiff_const 0 0
    (fun e _ h => weakEigen_smooth_rep g 0 (referenceConfig a) 0 e contMDiff_const h)

theorem referenceHessian_symmetric : (referenceHessian g).IsSymmetric :=
  operator_symmetric g (u := referenceConfig a) contMDiff_const 0 0

theorem referenceHessian_blocks (v : Domain g) (x : M) :
    field g (referenceHessian g v) x =
      (fun j => g.frame.curl (fun y => (field g v y).1) x j -
        g.frame.deriv j (fun y => (field g v y).2.2) x,
       g.frame.dirac (fun _ _ => 0) (fun y => (field g v y).2.1) x,
       g.frame.divergence (fun y => (field g v y).1) x) :=
  hessian_at_zero g 0 (referenceConfig a) (field g v) x

theorem referenceHessian_form (B : C(M,Fin 3 → ℝ)) (hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B) (x : M) :
    field g (referenceHessian g (formDomain g B hB)) x =
      (g.frame.curl B x,0,g.frame.divergence B x) :=
  lift_hessian g B x

theorem harmonic_iff_reference_zero (B : C(M,Fin 3 → ℝ)) (hB : ContMDiff I 𝓘(ℝ,Fin 3 → ℝ) ∞ B) :
    B ∈ harmonicSpace g ↔ referenceHessian g (formDomain g B hB) = 0 := by
  change Eigen g 0 (referenceConfig a) 0 0 (field g (formDomain g B hB)) ↔ _
  rw [← mem_eigenspace_iff g (u := referenceConfig a) contMDiff_const 0 0 0 (formDomain g B hB),
    Module.End.mem_eigenspace_iff,zero_smul]
  rfl

/-- Embed the harmonic connection field into the smooth domain of the physical Hessian. -/
def harmonicDomain : harmonicSpace g →ₗ[ℝ] Domain g where
  toFun b := ofSmooth g (v := connectionLift b.val)
    (show Eigen g 0 (referenceConfig a) 0 0 (connectionLift b.val) from b.property).1
  map_add' _ _ := (field_injective g) (map_add connectionLift _ _)
  map_smul' k b := (field_injective g) (map_smul connectionLift k b.val)

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] [BorelSpace M] in
theorem harmonicDomain_injective : Function.Injective (harmonicDomain g) := by
  intro b d h
  exact Subtype.ext (ContinuousMap.ext fun x =>
    congrArg (fun w : Domain g => (field g w x).1) h)

theorem referenceHessian_harmonic (b : harmonicSpace g) : referenceHessian g (harmonicDomain g b) = 0 :=
  (harmonic_iff_reference_zero g b.val ((mem_harmonic g b.val).mp b.property).1).mp b.property

theorem finite_harmonic : FiniteDimensional ℝ (harmonicSpace g) := by
  let cfg := referenceConfig a
  have hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ cfg.spinor := contMDiff_const
  let A := operator g hs 0 0
  obtain ⟨R⟩ := referenceHessian_resolution g
  let J : Set ℝ := {0}
  let S := DiscreteSpectral.band A J
  let : FiniteDimensional ℝ S := R.finite_band (operator_symmetric g hs 0 0)
    (R := 0) (fun e (he : e = 0) => by simp [he])
  let L := (harmonicDomain g).codRestrict S (fun b => Submodule.subset_span
    ⟨0,rfl,(field_injective g) (funext (show Eigen g 0 cfg 0 0 (connectionLift b.val) from b.property).2)⟩)
  exact FiniteDimensional.of_injective L fun _ _ h => harmonicDomain_injective g (congrArg Subtype.val h)

private def continuousFiber : harmonicSpace g →ₗ[ℝ] C(M,EuclideanSpace ℝ (Fin 3)) where
  toFun b := ⟨fun x => WithLp.toLp 2 (b.val x),
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp b.val.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def harmonicLp : harmonicSpace g →ₗ[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 g.vol := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  exact (ContinuousMap.toLp 2 g.vol ℝ).toLinearMap.comp (continuousFiber g)

omit [T2Space M] [I.Boundaryless] in
theorem harmonicLp_injective : Function.Injective (harmonicLp g) := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let := framed_volume_open_pos g
  intro b v he
  have h : continuousFiber g b = continuousFiber g v := ContinuousMap.toLp_injective g.vol he
  exact Subtype.ext (ContinuousMap.ext fun x => congrArg
    (fun w : C(M,EuclideanSpace ℝ (Fin 3)) => WithLp.ofLp (w x)) h)

omit [T2Space M] [I.Boundaryless] in
theorem norm_sq_L2 (b : harmonicSpace g) :
    ‖harmonicLp g b‖ ^ 2 = ∫ x, ∑ j, (b.val x j)^2 ∂g.vol := by
  let := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) g.vol (continuousFiber g b)] with x hx
  change inner ℝ ((ContinuousMap.toLp 2 g.vol ℝ (continuousFiber g b)) x)
    ((ContinuousMap.toLp 2 g.vol ℝ (continuousFiber g b)) x) = _
  rw [hx,real_inner_self_eq_norm_sq,PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  rfl

omit [T2Space M] [I.Boundaryless] in
theorem harmonic_norm_sq (b : harmonicSpace g) :
    ‖harmonicDomain g b‖ ^ 2 = ∫ x, ∑ j, (b.val x j)^2 ∂g.vol := by
  rw [norm_sq_eq]
  apply integral_congr_ae
  filter_upwards with x
  change SpectralBands.fiberPair ((b.val x,0,0) : Variation) (b.val x,0,0) = _
  simp [SpectralBands.fiberPair_self]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Picard
