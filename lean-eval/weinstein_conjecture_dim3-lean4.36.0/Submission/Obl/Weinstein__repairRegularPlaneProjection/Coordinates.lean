import Mathlib

/-! # Tangent coordinates over a smooth plane chart -/

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Submission.Obl.Weinstein__repairRegularPlaneProjection

noncomputable section

set_option linter.unusedSectionVars false
open scoped Matrix.Norms.Elementwise
open Bundle

abbrev Plane := Fin 2 → ℝ
abbrev Space := Fin 3 → ℝ
abbrev Four := Fin 4 → ℝ
abbrev J := 𝓘(ℝ, Plane)
abbrev C := 𝓘(ℝ, ℂ)

def complexCoord : Plane ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]
abbrev TX (X : Type*) [TopologicalSpace X] [ChartedSpace Plane X] := TangentBundle J X
abbrev Field (X : Type*) [TopologicalSpace X] [ChartedSpace Plane X] (n : ℕ) :=
  (x : X) → TangentSpace J x →ₗ[ℝ] (Fin n → ℝ)
abbrev evalField {n : ℕ} (B : Field X n) (p : TX X) := B p.1 p.2
abbrev DiskChart (X : Type*) [TopologicalSpace X] [ChartedSpace Plane X] :=
  PartialDiffeomorph J C X ℂ ∞

variable (c : DiskChart X)

/-- Read a surface velocity in a chart, recording two real fiber coordinates. -/
def readVelocity (p : TX X) : ℂ × Plane :=
  (c p.1, complexCoord.symm (mfderiv J C c p.1 p.2))

/-- From complex base and two real fiber coordinates back to the surface tangent bundle. -/
def writeVelocity (q : ℂ × Plane) : TX X :=
  tangentMap C J c.symm ⟨q.1, complexCoord q.2⟩

theorem readVelocity_smooth {p : TX X} (hp : p.1 ∈ c.source) :
    ContMDiffAt J.tangent 𝓘(ℝ, ℂ × Plane) ∞ (readVelocity c) p := by
  have hc := c.contMDiffOn_toFun.contMDiffAt (c.open_source.mem_nhds hp)
  have ht : ContMDiffAt J.tangent C.tangent ∞ (tangentMap J C c) p :=
    hc.contMDiffAt_tangentMap (by simp)
  have hs := (contMDiff_snd_tangentBundle_modelSpace ℂ C (n := ∞)).contMDiffAt.comp p ht
  exact (hc.comp p (Bundle.contMDiff_proj (TangentSpace J : X → Type _) (n := ∞)).contMDiffAt).prodMk_space
    (complexCoord.symm.contDiff.contMDiff.contMDiffAt.comp p hs)

theorem writeVelocity_smooth {q : ℂ × Plane} (hq : q.1 ∈ c.target) :
    ContMDiffAt 𝓘(ℝ, ℂ × Plane) J.tangent ∞ (writeVelocity c) q := by
  have hc := c.contMDiffOn_invFun.contMDiffAt (c.open_target.mem_nhds hq)
  let s (z : ℂ × Plane) : TangentBundle C ℂ := ⟨z.1, complexCoord z.2⟩
  have hs : ContMDiff 𝓘(ℝ, ℂ × Plane) C.tangent ∞ s := by
    intro z
    apply contMDiffAt_totalSpace_iff.mpr
    refine ⟨contDiff_fst.contMDiff.contMDiffAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    change ContMDiffAt 𝓘(ℝ, ℂ × Plane) C ∞ (complexCoord ∘ Prod.snd) z
    exact
      (complexCoord.contDiff.comp contDiff_snd).contMDiff.contMDiffAt (x := z)
  exact (hc.contMDiffAt_tangentMap (X := s q) (m := ∞) (by simp)).comp q (hs q)

theorem write_read {p : TX X} (hp : p.1 ∈ c.source) :
    writeVelocity c (readVelocity c p) = p := by
  have h := tangentMapWithin_congr (I := J) (I' := J) (f := c.symm ∘ c) (f₁ := id)
    (fun x hx => c.left_inv' hx) p hp
  have h₁ := c.mdifferentiableAt (by simp) hp
  have h₂ := c.symm.mdifferentiableAt (by simp) (c.map_source' hp)
  have hu := c.open_source.uniqueMDiffOn (I := J) p.1 hp
  rw [tangentMapWithin_eq_tangentMap hu (h₂.comp _ h₁),
    tangentMapWithin_eq_tangentMap hu mdifferentiableAt_id, tangentMap_id,
    tangentMap_comp_at p h₂ h₁] at h
  unfold writeVelocity readVelocity
  dsimp only
  let v : ℂ := mfderiv J C c p.1 p.2
  exact (congrArg (fun w : ℂ => tangentMap C J c.symm ⟨c p.1, w⟩)
    (complexCoord.apply_symm_apply v)).trans h

/-- Matrix representing an arbitrary fiberwise linear field in disk coordinates. -/
def coordMatrix {n : ℕ} (A : Field X n) (z : ℂ) : Matrix (Fin n) (Fin 2) ℝ :=
  LinearMap.toMatrix' ((A (c.symm z)).comp
    ((mfderiv C J c.symm z).toLinearMap.comp complexCoord.toLinearMap))

theorem coordMatrix_apply {n : ℕ} (A : Field X n) (q : ℂ × Plane) :
    (coordMatrix c A q.1).mulVec q.2 = evalField A (writeVelocity c q) :=
  LinearMap.toMatrix'_mulVec _ _

theorem coordMatrix_smooth {n : ℕ} {A : Field X n}
    (hA : ContMDiff J.tangent 𝓘(ℝ, Fin n → ℝ) ∞ (evalField A))
    {z : ℂ} (hz : z ∈ c.target) : ContDiffAt ℝ ∞ (coordMatrix c A) z := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  let s (w : ℂ) : ℂ × Plane := (w, Pi.single j 1)
  have he := (hA _).comp (s z) (writeVelocity_smooth c (q := s z) hz)
  exact contDiffAt_pi.mp (he.contDiffAt.comp z (contDiffAt_id.prodMk contDiffAt_const)) i

/-- A surjective total velocity derivative in the original bundle remains surjective
in disk coordinates. The chain rule and the local inverse identity suffice. -/
theorem coordMatrix_regular {n : ℕ} {A : Field X n}
    (hA : ContMDiff J.tangent 𝓘(ℝ, Fin n → ℝ) ∞ (evalField A))
    (p : TX X) (hp : p.1 ∈ c.source)
    (hr : Surjective (mfderiv J.tangent 𝓘(ℝ, Fin n → ℝ) (evalField A) p)) :
    Surjective (fderiv ℝ (fun q : ℂ × Plane => (coordMatrix c A q.1).mulVec q.2)
      (readVelocity c p)) := by
  let W := evalField A ∘ writeVelocity c
  have hW : ContMDiffAt 𝓘(ℝ, ℂ × Plane) 𝓘(ℝ, Fin n → ℝ) ∞ W (readVelocity c p) :=
    (hA _).comp _ (writeVelocity_smooth c (c.map_source' hp))
  have hbase : Continuous (fun q : TX X => q.1) := FiberBundle.continuous_proj _ _
  have he : evalField A =ᶠ[𝓝 p] W ∘ readVelocity c := by
    filter_upwards [hbase.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with q hq
    exact congrArg (evalField A) (write_read c hq).symm
  rw [he.mfderiv_eq, mfderiv_comp _ (hW.mdifferentiableAt (by simp))
    ((readVelocity_smooth c hp).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at hr
  simp_rw [show (fun q : ℂ × Plane => (coordMatrix c A q.1).mulVec q.2) = W from
    funext (coordMatrix_apply c A)]
  intro w
  obtain ⟨u, hu⟩ := hr w
  exact ⟨mfderiv J.tangent 𝓘(ℝ, ℂ × Plane) (readVelocity c) p u, hu⟩

end
end Submission.Obl.Weinstein__repairRegularPlaneProjection
