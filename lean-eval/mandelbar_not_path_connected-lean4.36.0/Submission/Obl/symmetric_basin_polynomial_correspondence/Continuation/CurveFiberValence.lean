import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveSurface
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.FiniteGermValence
import Submission.LeanPool.JacobianDiffgeo.Surface.Identity

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Ambient evaluation is injective on each normalization chart. -/
theorem PowerCurveModel.eval_injective_chart (M : PowerCurveModel) :
    InjOn (fun g : PowerCurveGerm => g.val.1) (range M.germ) := by
  rintro g ⟨s, rfl⟩ h ⟨t, rfl⟩ he
  have hst : (s : ℂ) = (t : ℂ) := M.injective_pair s.property t.property he
  exact congrArg M.germ (Subtype.ext hst)

/-- Distinct germs have neighborhoods whose ambient images can meet only
at the first germ's base point. -/
theorem PowerCurveGerm.isolated_ambient_intersection
    {g h : PowerCurveGerm} (hne : g ≠ h) :
    ∃ A ∈ 𝓝 g, ∃ B ∈ 𝓝 h,
      ∀ u ∈ A, ∀ v ∈ B, u.val.1 = v.val.1 → u.val.1 = g.val.1 := by
  by_cases hb : g.val.1 = h.val.1
  · obtain ⟨M, hM0, hMg⟩ := g.exists_centered_model
    obtain ⟨N, hN0, hNh⟩ := h.exists_centered_model
    have hval : M.eval 0 = N.eval 0 :=
      (congrArg (fun u : PowerCurveGerm => u.val.1) hMg).trans
        (hb.trans (congrArg (fun u : PowerCurveGerm => u.val.1) hNh).symm)
    have hdata : M.germData 0 ≠ N.germData 0 := by
      intro he
      exact hne (hMg.symm.trans ((Subtype.ext he).trans hNh))
    obtain ⟨δ, hδ, hδp⟩ := M.isolated_center_intersection N hM0 hN0 hval hdata
    let A : Set M.source := {t | (t : ℂ) ∈ ball 0 δ}
    let B : Set N.source := {t | (t : ℂ) ∈ ball 0 δ}
    have hAo : IsOpen A := isOpen_ball.preimage continuous_subtype_val
    have hBo : IsOpen B := isOpen_ball.preimage continuous_subtype_val
    refine ⟨M.germ '' A, (M.isOpenMap_germ A hAo).mem_nhds
      ⟨⟨0, hM0⟩, mem_ball_self hδ, hMg⟩,
      N.germ '' B, (N.isOpenMap_germ B hBo).mem_nhds
      ⟨⟨0, hN0⟩, mem_ball_self hδ, hNh⟩, ?_⟩
    rintro u ⟨s, hs, rfl⟩ v ⟨t, ht, rfl⟩ he
    have hs0 := (hδp s t (by simpa only [A, mem_ofPred_eq, mem_ball_zero_iff] using hs)
      (by simpa only [B, mem_ofPred_eq, mem_ball_zero_iff] using ht) he).1
    change M.eval s = g.val.1
    rw [hs0]
    exact congrArg (fun u : PowerCurveGerm => u.val.1) hMg
  · obtain ⟨A, B, hAo, hBo, hgA, hhB, hAB⟩ := t2_separation hb
    let ev : PowerCurveGerm → ℂ × ℂ := fun u => u.val.1
    refine ⟨ev ⁻¹' A, PowerCurveGerm.continuous_eval.continuousAt.preimage_mem_nhds (hAo.mem_nhds hgA),
      ev ⁻¹' B, PowerCurveGerm.continuous_eval.continuousAt.preimage_mem_nhds (hBo.mem_nhds hhB), ?_⟩
    intro u hu v hv he
    apply False.elim
    apply Set.disjoint_left.mp hAB hu
    change u.val.1 ∈ B
    rw [he]
    exact hv

/-- Ambient evaluation is nonconstant in every neighborhood of an open
subsurface, because it is locally injective and the surface has no isolated points. -/
theorem open_surface_eval_varies (S : TopologicalSpace.Opens PowerCurveGerm)
    (g : S) (W : Set S) (hW : W ∈ 𝓝 g) :
    ∃ v ∈ W, v.val.val.1 ≠ g.val.val.1 := by
  let M := g.val.representative.1
  let b := g.val.representative.2
  have hgb : M.germ b = g.val := g.val.representative_eq
  have hR : range M.germ ∈ 𝓝 g.val :=
    M.isOpenEmbedding_germ.isOpen_range.mem_nhds ⟨b, hgb⟩
  have hpre : (fun u : S => u.val) ⁻¹' range M.germ ∈ 𝓝 g :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hR
  have hev : ∀ᶠ v in 𝓝[≠] g, v ∈ W ∧ v.val ∈ range M.germ ∧ v ≠ g := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (inter_mem hW hpre),
      self_mem_nhdsWithin (s := ({g} : Set S)ᶜ)] with v hv hvne
    exact ⟨hv.1, hv.2, hvne⟩
  obtain ⟨v, hvW, hvR, hvne⟩ := hev.exists
  refine ⟨v, hvW, ?_⟩
  intro he
  exact hvne (Subtype.ext (M.eval_injective_chart hvR ⟨b, hgb⟩ he))

/-- An open self-map of an open normalized curve surface has no more
preimage germs than the degree bound of its ambient finite map. -/
theorem finite_valence_curve_surface (S : TopologicalSpace.Opens PowerCurveGerm)
    (h : S → S) (T : (ℂ × ℂ) → (ℂ × ℂ)) (D : ℕ)
    (ho : IsOpenMap h) (hcomm : ∀ x, T x.val.val.1 = (h x).val.val.1)
    (hfinite : ∀ y (K : Finset (ℂ × ℂ)), (∀ x ∈ K, T x = y) → K.card ≤ D) :
    ∀ y (K : Finset S), (∀ x ∈ K, h x = y) → K.card ≤ D := by
  apply finite_valence_of_open_lift h (fun x => x.val.val.1) (fun x => x.val.val.1)
    T D ho hcomm hfinite
  · intro x x' hne hsame
    obtain ⟨A, hA, B, hB, hAB⟩ := PowerCurveGerm.isolated_ambient_intersection
      (fun he => hne (Subtype.ext he))
    refine ⟨Subtype.val ⁻¹' A, continuous_subtype_val.continuousAt.preimage_mem_nhds hA,
      Subtype.val ⁻¹' B, continuous_subtype_val.continuousAt.preimage_mem_nhds hB, ?_⟩
    intro u hu v hv he
    rw [hAB u.val hu v.val hv he, hcomm]
  · exact open_surface_eval_varies S

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
