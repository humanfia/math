import Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames.CompletePlane
import Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames.FrameCoordinates

/-! # Comparing the immersed surface and the given tangent frames -/

namespace Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames

open Set Bundle Matrix Filter Topology CompletePlane Submission.Lib.TangentCircle
open scoped Manifold ContDiff

private abbrev R₂ := Fin 2 → ℝ
private abbrev R₃ := Fin 3 → ℝ
private noncomputable abbrev J := 𝓘(ℝ, R₂)

private theorem matrix_injective {n m : ℕ} {L : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ}
    (hL : Function.Injective L) : Function.Injective (LinearMap.toMatrix' L).mulVec := by
  simpa only [Function.Injective, LinearMap.toMatrix'_mulVec] using hL

private theorem frame_right_inverse {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : R₃ →ₗ[ℝ] V} (hb : Function.Bijective B) (v : V) : B (B.leftInverse v) = v := by
  obtain ⟨u, rfl⟩ := hb.2 v
  rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hb.1)]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [Fact (Module.finrank ℝ E = 3)]
variable {X : Type*} [TopologicalSpace X] [ChartedSpace R₂ X] [IsManifold J ∞ X]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 300000 in
/-- A monomorphism of the surface tangent bundle into Euclidean three-space gives compatible
Euclidean realizations of the ambient axial frames. -/
theorem compareSurfaceFrames (c : CircleCocycle I M) (hc : c.PresentsTangent)
    (f : X → M) (hf : ContMDiff J I ∞ f) (hfI : ∀ x, Function.Injective (mfderiv J I f x))
    (a : (x : X) → TangentSpace J x →ₗ[ℝ] R₃)
    (ha : Continuous (fun p : TangentBundle J X => a p.1 p.2)) (haI : ∀ x, Function.Injective (a x)) :
    ∃ L : Fin c.size → X → R₃ →ₗ[ℝ] R₃,
      (∀ i, ∀ x ∈ f ⁻¹' c.baseSet i, Function.Injective (L i x)) ∧
      (∀ i k, ContinuousOn (fun x => L i x (Pi.basisFun ℝ (Fin 3) k)) (f ⁻¹' c.baseSet i)) ∧
      ∀ i j, ∀ x ∈ f ⁻¹' (c.baseSet i ∩ c.baseSet j), ∀ v,
        L j x (axialRotation (c.change i j (f x)) v) = L i x v := by
  classical
  obtain ⟨B, hBi, hBs, hBrot⟩ := hc
  have hB (i : Fin c.size) (y : M) (hy : y ∈ c.baseSet i) : Function.Bijective (B i y) := by
    have hd : Module.finrank ℝ R₃ = Module.finrank ℝ (TangentSpace I y) := by
      change Module.finrank ℝ R₃ = Module.finrank ℝ E
      simp [R₃, Fact.out (p := Module.finrank ℝ E = 3)]
    have : FiniteDimensional ℝ (TangentSpace I y) := ‹FiniteDimensional ℝ E›
    exact ⟨hBi i y hy, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (hBi i y hy)⟩
  let D (x : X) := (mfderiv J I f x).toLinearMap
  let A (i : Fin c.size) (x : X) : Pair := LinearMap.toMatrix' (((B i (f x)).leftInverse).comp (D x))
  let P (x : X) : Pair := LinearMap.toMatrix' (a x)
  let C (i : Fin c.size) (x : X) := compare (A i x) (P x)
  have hAI (i : Fin c.size) (x : X) (hx : f x ∈ c.baseSet i) : Function.Injective (A i x).mulVec := by
    have hr := frame_right_inverse (hB i (f x) hx)
    have hinv : Function.Injective (B i (f x)).leftInverse := Function.LeftInverse.injective hr
    exact matrix_injective (hinv.comp (hfI x))
  have hPI (x : X) : Function.Injective (P x).mulVec := matrix_injective (n := 2) (m := 3) (L := a x) (haI x)
  refine ⟨fun i x => (C i x).mulVecLin, ?_, ?_, ?_⟩
  · intro i x hx
    change Function.Injective (C i x).mulVec
    exact (Matrix.mulVec_injective_iff_isUnit (A := C i x)).mpr
      (compare_unit (A := A i x) (P := P x) (hAI i x hx) (hPI x))
  · intro i k x hx
    apply ContinuousAt.continuousWithinAt
    let e := trivializationAt R₂ (TangentSpace J) x
    have he : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
    let Q (y : X) := LinearMap.toMatrix' (e.symmL ℝ y).toLinearMap
    have hQ {y : X} (hy : y ∈ e.baseSet) : IsUnit (Q y) := by
      apply Matrix.mulVec_injective_iff_isUnit.mp
      apply matrix_injective
      change Function.Injective (e.symmL ℝ y)
      rw [← e.symm_continuousLinearEquivAt_eq hy]
      exact (e.continuousLinearEquivAt ℝ y hy).symm.injective
    have hsection (u : R₂) :
        ContinuousAt (fun y => (⟨y, e.symmL ℝ y u⟩ : TangentBundle J X)) x := by
      have hE := e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds
        (show (x,u) ∈ e.baseSet ×ˢ univ from ⟨he, trivial⟩))
      apply (hE.comp (f := fun y : X => (y,u)) (continuousAt_id.prodMk continuousAt_const)).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds he] with y hy
      change (⟨y, e.symmL ℝ y u⟩ : TangentBundle J X) = ⟨y, e.symm y u⟩
      rw [e.symmL_apply hy]
    have hAQ : ContinuousAt (fun y => A i y * Q y) x := by
      apply continuousAt_pi.mpr
      intro l
      apply continuousAt_pi.mpr
      intro m
      let u : R₂ := Pi.single m (1 : ℝ)
      let V (y : X) : TangentBundle I M := tangentMap J I f ⟨y, e.symmL ℝ y u⟩
      have hV : ContinuousAt V x := (hf.continuous_tangentMap (by simp)).continuousAt.comp
        (f := fun y => (⟨y, e.symmL ℝ y u⟩ : TangentBundle J X)) (hsection u)
      have hco := continuousAt_frameCoordinates (c.isOpen_baseSet i) (B i) (hB i)
        (fun l => (hBs i l).continuousOn) (V x) hx
      have hv := continuousAt_pi.mp (hco.comp (f := V) hV) l
      simp only [A, Q, ← LinearMap.toMatrix'_comp, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
      convert! hv using 1
    have hPQ : ContinuousAt (fun y => P y * Q y) x := by
      apply continuousAt_pi.mpr
      intro l
      apply continuousAt_pi.mpr
      intro m
      let u : R₂ := Pi.single m (1 : ℝ)
      have hv := continuousAt_pi.mp (ha.continuousAt.comp
        (f := fun y => (⟨y, e.symmL ℝ y u⟩ : TangentBundle J X)) (hsection u)) l
      simp only [P, Q, ← LinearMap.toMatrix'_comp, LinearMap.toMatrix'_apply, LinearMap.comp_apply]
      convert! hv using 1
    have hinj : Function.Injective (A i x * Q x).mulVec := by
      simpa only [Function.Injective, Function.comp_apply, ← Matrix.mulVec_mulVec] using
        (hAI i x hx).comp (Matrix.mulVec_injective_iff_isUnit.mpr (hQ he))
    have hcomp := (continuousAt_compare (P := P x * Q x) hinj).comp
      (f := fun y => (A i y * Q y, P y * Q y)) (hAQ.prodMk hPQ)
    have hC : ContinuousAt (C i) x := by
      apply hcomp.congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds he] with y hy
      exact (compare_change_basis _ _ (hQ hy)).symm
    have hcol : Continuous (fun A : Triple => A.mulVec (Pi.basisFun ℝ (Fin 3) k)) :=
      continuous_id.matrix_mulVec continuous_const
    exact hcol.continuousAt.comp (f := C i) hC
  · intro i j x hx v
    let g := c.change i j (f x)
    have hg : ‖g‖ = 1 := c.norm_change i j (f x) hx
    have he : A j x = rotation g * A i x := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro u
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, CompletePlane.rotation_apply, A,
        LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
      apply hBi j (f x) hx.2
      change B j (f x) ((B j (f x)).leftInverse (D x u)) =
        B j (f x) (axialRotation (c.change i j (f x)) ((B i (f x)).leftInverse (D x u)))
      rw [frame_right_inverse (hB j (f x) hx.2), hBrot i j (f x) hx,
        frame_right_inverse (hB i (f x) hx.1)]
    change (C j x) *ᵥ axialRotation g v = (C i x) *ᵥ v
    rw [← CompletePlane.rotation_apply, Matrix.mulVec_mulVec]
    change (compare (A j x) (P x) * rotation g) *ᵥ v = _
    rw [he, compare_rotation _ _ hg]

end Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames
