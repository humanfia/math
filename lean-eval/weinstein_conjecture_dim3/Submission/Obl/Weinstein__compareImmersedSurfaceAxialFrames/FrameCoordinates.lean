import Submission.Lib.TangentCircle

/-! # Continuity of coordinates in a moving tangent frame -/

namespace Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames

open Bundle Set Topology Filter
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M]

/-- Expressing a tangent vector in a continuous frame is continuous over the frame domain.
We only need continuity of the individual frame columns. -/
theorem continuousAt_frameCoordinates {U : Set M} (hU : IsOpen U)
    (B : (x : M) → (Fin 3 → ℝ) →ₗ[ℝ] TangentSpace I x)
    (hb : ∀ x ∈ U, Function.Bijective (B x))
    (hc : ∀ k, ContinuousOn (fun x => (⟨x, B x (Pi.basisFun ℝ (Fin 3) k)⟩ : TangentBundle I M)) U)
    (p : TangentBundle I M) (hp : p.1 ∈ U) :
    ContinuousAt (fun v : TangentBundle I M => (B v.1).leftInverse v.2) p := by
  let t := trivializationAt E (TangentSpace I) p.1
  have ht : p.1 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let C (x : M) : (Fin 3 → ℝ) →L[ℝ] E :=
    (t.continuousLinearMapAt ℝ x).comp ((B x).toContinuousLinearMap)
  have hcol (k : Fin 3) : ContinuousAt (fun x => C x (Pi.basisFun ℝ (Fin 3) k)) p.1 := by
    have hc' := (hc k).continuousAt (hU.mem_nhds hp)
    have h₁ := (t.continuousOn.continuousAt (t.open_source.mem_nhds (t.mem_source.mpr
      (show (⟨p.1, B p.1 (Pi.basisFun ℝ (Fin 3) k)⟩ : TangentBundle I M).1 ∈ t.baseSet from ht)))).comp (f := fun x => (⟨x, B x (Pi.basisFun ℝ (Fin 3) k)⟩ : TangentBundle I M)) hc'
    apply h₁.snd.congr_of_eventuallyEq
    filter_upwards [t.open_baseSet.mem_nhds ht] with x hx
    exact t.continuousLinearMapAt_apply_of_mem ℝ hx _
  have hC : ContinuousAt C p.1 := by
    rw [continuousAt_clm_apply]
    intro u
    let b := Pi.basisFun ℝ (Fin 3)
    have he (x : M) : C x u = ∑ i, (b.repr u i) • C x (b i) := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul]
    simp_rw [he, Fin.sum_univ_three]
    exact (((hcol 0).const_smul _).add ((hcol 1).const_smul _)).add ((hcol 2).const_smul _)
  have hi (x : M) (hx : x ∈ t.baseSet) (hu : x ∈ U) : (C x).IsInvertible := by
    let L := t.continuousLinearEquivAt ℝ x hx
    have hL : Function.Bijective (t.continuousLinearMapAt ℝ x) := by
      rw [← t.coe_continuousLinearEquivAt_eq hx]
      exact L.bijective
    have he : Function.Bijective (C x) := hL.comp (hb x hu)
    let e := (LinearEquiv.ofBijective (C x).toLinearMap he).toContinuousLinearEquiv
    exact ⟨e, rfl⟩
  have hproj : Continuous (fun v : TangentBundle I M => v.1) := FiberBundle.continuous_proj _ _
  have hT := t.continuousOn.continuousAt (t.open_source.mem_nhds (t.mem_source.mpr ht : p ∈ t.source))
  have hIC : ContinuousAt (fun v : TangentBundle I M => (C v.1).inverse) p :=
    ((hi p.1 ht hp).contDiffAt_map_inverse (n := 0)).continuousAt.comp (f := fun v : TangentBundle I M => C v.1)
      (hC.comp (f := fun v : TangentBundle I M => v.1) hproj.continuousAt)
  apply (hIC.clm_apply hT.snd).congr_of_eventuallyEq
  filter_upwards [hproj.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds ht),
    hproj.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with v hv hU'
  change (B v.1).leftInverse v.2 = (C v.1).inverse (t v).2
  symm
  apply (hi v.1 hv hU').inverse_apply_eq.mpr
  rw [← t.continuousLinearMapAt_apply_of_mem ℝ hv v.2]
  obtain ⟨u, hu⟩ := (hb v.1 hU').2 v.2
  change _ = t.continuousLinearMapAt ℝ v.1 (B v.1 ((B v.1).leftInverse v.2))
  rw [← hu, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hb v.1 hU').1)]

end Submission.Obl.Weinstein__compareImmersedSurfaceAxialFrames
