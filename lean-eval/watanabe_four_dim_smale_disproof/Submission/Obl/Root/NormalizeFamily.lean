import Submission.Obl.Root.RadialExtension
import Mathlib.LinearAlgebra.UnitaryGroup

open scoped Manifold ContDiff Topology

noncomputable section

namespace Submission.Obl.Root

/-- An invertible linear map acts on directions by applying it and dividing by the norm. -/
def directionEquiv (A : Ambient ≃L[ℝ] Ambient) : Sphere ≃ Sphere where
  toFun p := direction (A p.val)
  invFun p := direction (A.symm p.val)
  left_inv p := by
    have hn : A p.val ≠ 0 := A.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere p)
    dsimp only
    rw [coe_direction hn, NormedSpace.normalize, map_smul, A.symm_apply_apply,
      direction_pos_smul (inv_pos.mpr (norm_pos_iff.mpr hn)) (ne_zero_of_mem_unit_sphere p),
      direction_unit]
  right_inv p := by
    have hn : A.symm p.val ≠ 0 := A.symm.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere p)
    dsimp only
    rw [coe_direction hn, NormedSpace.normalize, map_smul, A.apply_symm_apply,
      direction_pos_smul (inv_pos.mpr (norm_pos_iff.mpr hn)) (ne_zero_of_mem_unit_sphere p),
      direction_unit]

/-- The linear isomorphism given by differentiating the radial extension at `q`. -/
def radialDerivativeEquiv (e : Sphere ≃ Sphere) (he : ContMDiff (𝓡 4) (𝓡 4) ∞ e)
    (hi : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm) (q : Sphere) : Ambient ≃L[ℝ] Ambient :=
  let v := (q : Ambient)
  let A := fderiv ℝ (radialExtension e) v
  let B := fderiv ℝ (radialExtension e.symm) (radialExtension e v)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ Ambient :=
    fderiv_radialExtension_leftInverse he hi e.symm_apply_apply (ne_zero_of_mem_unit_sphere q)
  have hAB : A.comp B = ContinuousLinearMap.id ℝ Ambient := by
    have hv : radialExtension e.symm (radialExtension e v) = v := by
      change (radialExtension e.symm ∘ radialExtension e) v = v
      rw [← radialExtension_comp, e.symm_comp_self, radialExtension_id]
      rfl
    have h := fderiv_radialExtension_leftInverse hi he e.apply_symm_apply
      (radialExtension_ne_zero e (ne_zero_of_mem_unit_sphere q))
    rwa [hv] at h
  ContinuousLinearEquiv.equivOfInverse' A B hAB hBA

/-- Remove the action of the linear part of `e` on directions at `q`. -/
def normalizeEquiv (e : Sphere ≃ Sphere) (he : ContMDiff (𝓡 4) (𝓡 4) ∞ e)
    (hi : ContMDiff (𝓡 4) (𝓡 4) ∞ e.symm) (q : Sphere) : Sphere ≃ Sphere :=
  e.trans (directionEquiv (radialDerivativeEquiv e he hi q).symm)

theorem normalizeEquiv_of_eq_near_id {e : Sphere ≃ Sphere} {he hi} {q : Sphere}
    (h : (e : Sphere → Sphere) =ᶠ[𝓝 q] id) : normalizeEquiv e he hi q = e := by
  have hA : (radialDerivativeEquiv e he hi q : Ambient →L[ℝ] Ambient) =
      ContinuousLinearMap.id ℝ Ambient := by
    change fderiv ℝ (radialExtension e) q.val = _
    rw [fderiv_radialExtension_eq_of_eq_near h, radialExtension_id, fderiv_id]
  have hA' (v : Ambient) : radialDerivativeEquiv e he hi q v = v :=
    DFunLike.congr_fun hA v
  ext p : 1
  change direction ((radialDerivativeEquiv e he hi q).symm (e p).val) = e p
  rw [← hA' ((e p).val), ContinuousLinearEquiv.symm_apply_apply, direction_unit]

theorem normalizeEquiv_of_linear {e : Sphere ≃ Sphere} {he hi} {q : Sphere}
    (A : Ambient →L[ℝ] Ambient) (h : ∀ p, (e p : Ambient) = A p.val) :
    normalizeEquiv e he hi q = Equiv.refl Sphere := by
  have hA : (radialDerivativeEquiv e he hi q : Ambient →L[ℝ] Ambient) = A := by
    change fderiv ℝ (radialExtension e) q.val = _
    rw [radialExtension_eq_linear A h, A.fderiv]
  ext p : 1
  change direction ((radialDerivativeEquiv e he hi q).symm (e p).val) = p
  rw [h, ← hA, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply, direction_unit]

theorem normalizeEquiv_of_orthogonal {e : Sphere ≃ Sphere} {he hi} {q : Sphere}
    (A : Matrix.orthogonalGroup (Fin 5) ℝ)
    (h : ∀ p, (e p : Ambient).ofLp = Matrix.UnitaryGroup.toLinearEquiv A (p : Ambient).ofLp) :
    normalizeEquiv e he hi q = Equiv.refl Sphere := by
  apply normalizeEquiv_of_linear (A.val.toEuclideanLin.toContinuousLinearMap)
  intro p
  exact congrArg (WithLp.toLp 2) (h p)

theorem radialDerivativeEquiv_apply_pole {e : Sphere ≃ Sphere} {he hi} (q : Sphere) :
    radialDerivativeEquiv e he hi q q.val = (e q).val := by
  have hr (u : Ambient) :
      HasDerivAt (fun t : ℝ ↦ t • u) u 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const u
  have hd := (differentiableAt_radialExtension he (ne_zero_of_mem_unit_sphere q)).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq (x := (1 : ℝ)) (hr q.val) (one_smul ℝ q.val).symm
  apply h.unique
  apply (hr (e q).val).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds zero_lt_one] with t ht
  change ‖t • q.val‖ • ((e (direction (t • q.val))).val) = t • (e q).val
  rw [direction_pos_smul ht (ne_zero_of_mem_unit_sphere _), direction_unit, norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.le]

theorem normalizeEquiv_apply_pole {e : Sphere ≃ Sphere} {he hi} (q : Sphere) :
    normalizeEquiv e he hi q q = q := by
  change direction ((radialDerivativeEquiv e he hi q).symm (e q).val) = q
  rw [← radialDerivativeEquiv_apply_pole (he := he) (hi := hi) q,
    ContinuousLinearEquiv.symm_apply_apply, direction_unit]

/-- In ambient coordinates the correction before normalization is tangent to the identity. -/
theorem hasFDerivAt_correctedRadial {e : Sphere ≃ Sphere} {he hi} (q : Sphere) :
    HasFDerivAt ((radialDerivativeEquiv e he hi q).symm ∘ radialExtension e)
      (ContinuousLinearMap.id ℝ Ambient) q.val := by
  let A := radialDerivativeEquiv e he hi q
  have hd := (differentiableAt_radialExtension he (ne_zero_of_mem_unit_sphere q)).hasFDerivAt
  change HasFDerivAt (radialExtension e) (A : Ambient →L[ℝ] Ambient) q.val at hd
  simpa using A.symm.hasFDerivAt.comp q.val hd

theorem mfderiv_normalizeEquiv_pole {e : Sphere ≃ Sphere} {he hi} (q : Sphere) :
    mfderiv (𝓡 4) (𝓡 4) (normalizeEquiv e he hi q) q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
  let A := radialDerivativeEquiv e he hi q
  let G : Ambient → Ambient := A.symm ∘ radialExtension e
  let i : Sphere → Ambient := Subtype.val
  have hG : HasMFDerivAt (𝓡 5) (𝓡 5) G q.val (ContinuousLinearMap.id ℝ Ambient) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_correctedRadial q)
  have heq (p : Sphere) : radialExtension e p.val = (e p).val := by
    simp [radialExtension, direction_unit, norm_eq_of_mem_sphere]
  have hGq : G q.val = q.val := by
    change A.symm (radialExtension e q.val) = q.val
    rw [heq, ← radialDerivativeEquiv_apply_pole (he := he) (hi := hi) q]
    exact A.symm_apply_apply _
  let : Fact (Module.finrank ℝ Ambient = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hiq : MDifferentiableAt (𝓡 4) (𝓡 5) i q :=
    (contMDiff_coe_sphere (n := 4) (m := ∞) q).mdifferentiableAt (by simp)
  have hdq := (contMDiffAt_direction (ne_zero_of_mem_unit_sphere q)).mdifferentiableAt
    (by simp)
  have hNorm : (normalizeEquiv e he hi q : Sphere → Sphere) = (direction ∘ G) ∘ i := by
    funext p
    change direction (A.symm (e p).val) = direction (A.symm (radialExtension e p.val))
    rw [heq]
  have hdir : direction ∘ i = id := funext direction_unit
  rw [hNorm, mfderiv_comp q (hdq.comp_of_eq q.val hG.mdifferentiableAt hGq) hiq,
    mfderiv_comp_of_eq hdq hG.mdifferentiableAt hGq, hG.mfderiv]
  erw [hGq, ContinuousLinearMap.comp_id, ← mfderiv_comp q hdq hiq, hdir, mfderiv_id]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Type*} [TopologicalSpace L] {J : ModelWithCorners ℝ E L}
  {P : Type*} [TopologicalSpace P] [ChartedSpace L P]

theorem contMDiff_slice {f : P × Sphere → Sphere}
    (hf : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ f) (z : P) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (fun p ↦ f (z, p)) :=
  hf.comp (contMDiff_const.prodMk contMDiff_id)

variable [IsManifold J 1 P]

theorem contMDiff_normalizeEquiv (e : P → Sphere ≃ Sphere) (q : Sphere)
    (he : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ (fun z : P × Sphere ↦ e z.1 z.2))
    (hi : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ (fun z : P × Sphere ↦ (e z.1).symm z.2)) :
    let N z := normalizeEquiv (e z) (contMDiff_slice he z) (contMDiff_slice hi z) q
    ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ (fun z : P × Sphere ↦ N z.1 z.2) ∧
    ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞ (fun z : P × Sphere ↦ (N z.1).symm z.2) := by
  let A z := radialDerivativeEquiv (e z) (contMDiff_slice he z) (contMDiff_slice hi z) q
  have ha : ContMDiff J 𝓘(ℝ, Ambient →L[ℝ] Ambient) ∞
      (fun z ↦ (A z : Ambient →L[ℝ] Ambient)) :=
    contMDiff_fderiv_radialExtension he (g := fun _ ↦ q.val) contMDiff_const
      (fun _ ↦ ne_zero_of_mem_unit_sphere q)
  have hv (z : P) : radialExtension (e z) q.val = (e z q).val := by
    simp [radialExtension, direction_unit, norm_eq_of_mem_sphere]
  let : Fact (Module.finrank ℝ Ambient = 4 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe := contMDiff_coe_sphere (E := Ambient) (n := 4) (m := ∞)
  have hq : ContMDiff J (𝓡 5) ∞ (fun z ↦ radialExtension (e z) q.val) := by
    simp_rw [hv]
    exact hcoe.comp (he.comp (contMDiff_id.prodMk contMDiff_const))
  have hb : ContMDiff J 𝓘(ℝ, Ambient →L[ℝ] Ambient) ∞
      (fun z ↦ ((A z).symm : Ambient →L[ℝ] Ambient)) :=
    contMDiff_fderiv_radialExtension hi hq (fun z ↦ radialExtension_ne_zero _ (ne_zero_of_mem_unit_sphere q))
  constructor
  · intro z
    have hne : (A z.1).symm ((e z.1 z.2).val) ≠ 0 :=
      (A z.1).symm.map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere _)
    exact (contMDiffAt_direction hne).comp z
      (((hb.comp contMDiff_fst).clm_apply (hcoe.comp he)) z)
  · have hd : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
        (fun z : P × Sphere ↦ direction (A z.1 z.2.val)) := by
      intro z
      have hne : A z.1 z.2.val ≠ 0 := (A z.1).map_ne_zero_iff.mpr (ne_zero_of_mem_unit_sphere _)
      exact (contMDiffAt_direction hne).comp z
        (((ha.comp contMDiff_fst).clm_apply (hcoe.comp contMDiff_snd)) z)
    exact hi.comp (contMDiff_fst.prodMk hd)

end Submission.Obl.Root
