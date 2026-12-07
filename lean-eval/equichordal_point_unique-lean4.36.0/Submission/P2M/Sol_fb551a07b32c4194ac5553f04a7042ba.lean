import Submission.P2M.Context_59348d4c29194ad99165e66813ee5aa6
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_proper_scalar_family_bounded_stage
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_preconnected_transverse_fan_cover
                                                                                                 
                                                                                                

open Geometry.Equichordal Set Topology TopologicalSpace Filter Metric Function

theorem _root_.P2M_Sol_fb551a07b32c4194ac5553f04a7042ba.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {M : Type*} [TopologicalSpace M] [LocallyConnectedSpace M]
    (p : M → DirectLimit (BoundaryAnchoredHistory D) T.transition) (hp : Continuous p)
    (q : M → {z : ℂ // z ≠ 0}) (hq : IsProperMap q) (hqopen : IsOpenMap q)
    (hqfinite : ∀ z, (q ⁻¹' {z}).Finite)
    (hpq : ∀ m, T.parameter (p m) = (q m).val)
    (U : Opens {z : ℂ // z ≠ 0}) (hUconn : IsPreconnected (U : Set {z : ℂ // z ≠ 0}))
    (hUne : (U : Set {z : ℂ // z ≠ 0}).Nonempty)
    (hUbound : Bornology.IsBounded (Subtype.val '' (U : Set {z : ℂ // z ≠ 0}))) :
    ∃ n : ℕ,
      p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})) ⊆
        range (fun H : BoundaryAnchoredHistory D n =>
          (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)) ∧
      IsCompact (closure (p '' (q ⁻¹' (U : Set {z : ℂ // z ≠ 0})))) ∧
      ∃ G : Finset (ℂ → ℂ × ℂ),
        (∀ g ∈ G, AnalyticOnNhd ℂ g (ball (0 : ℂ) D.r) ∧
          (∃ k : ℤ, g 0 = (fanHalfCenter k, 0)) ∧
          ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt g (0, v) 0) ∧
        ∀ m : M, q m ∈ U → ‖(q m).val‖ < D.r →
          ∃ g ∈ G, T.phase (p m) = affineToCP2 (g (q m).val) := by
  classical
  obtain ⟨hfin, n, hn, hcompact⟩ := rawBoundaryTrajectory_proper_scalar_family_bounded_stage
    cfg D T p hp q hq hqopen hqfinite hpq U hUconn hUne hUbound
  let V : Set M := q ⁻¹' (U : Set {z : ℂ // z ≠ 0})
  have : Finite (ConnectedComponents V) := hfin
  let P : V → DirectLimit (BoundaryAnchoredHistory D) T.transition := p ∘ Subtype.val
  have hPc : Continuous P := hp.comp continuous_subtype_val
  choose a ha using (ConnectedComponents.surjective_coe :
    Surjective (ConnectedComponents.mk : V → ConnectedComponents V))
  have hdata (c : ConnectedComponents V) :
      ∃ k : ℕ, ∃ g : (Fin k → Bool) → ℂ → ℂ × ℂ,
        (∀ w, AnalyticOnNhd ℂ (g w) (ball (0 : ℂ) D.r) ∧
          g w 0 = (fanHalfCenter (fanWordIndex 0 (List.ofFn w)), 0) ∧
          ∃ v : ℂ, v ≠ 0 ∧ HasDerivAt (g w) (0, v) 0) ∧
        ∀ x ∈ P '' connectedComponent (a c), ‖T.parameter x‖ < D.r →
          ∃ w, T.phase x = affineToCP2 (g w (T.parameter x)) := by
    have hbound : Bornology.IsBounded (T.parameter '' (P '' connectedComponent (a c))) := by
      apply hUbound.subset
      rintro y ⟨w, ⟨m, hm, rfl⟩, rfl⟩
      exact ⟨q m.val, m.property, hpq m.val |>.symm⟩
    exact rawBoundaryTrajectory_preconnected_transverse_fan_cover cfg D T
      (P '' connectedComponent (a c))
      (isPreconnected_connectedComponent.image _ hPc.continuousOn) hbound
  choose N g hgj hgc using hdata
  let H : Set (ℂ → ℂ × ℂ) := ⋃ c : ConnectedComponents V, range (g c)
  have hH : H.Finite := finite_iUnion (fun c => finite_range (g c))
  refine ⟨n, hn, hcompact, hH.toFinset, ?_, ?_⟩
  · intro F hF
    obtain ⟨c, w, rfl⟩ := mem_iUnion.mp (hH.mem_toFinset.mp hF)
    obtain ⟨hga, hgzero, v, hv, hgv⟩ := hgj c w
    exact ⟨hga, ⟨fanWordIndex 0 (List.ofFn w), hgzero⟩, v, hv, hgv⟩
  · intro m hm hsmall
    let x : V := ⟨m, hm⟩
    let c : ConnectedComponents V := ConnectedComponents.mk x
    have hx : x ∈ connectedComponent (a c) :=
      ConnectedComponents.coe_eq_coe'.mp (ha c).symm
    obtain ⟨w, hw⟩ := hgc c (P x) (mem_image_of_mem P hx)
      (by simpa only [P, comp_apply, hpq] using hsmall)
    refine ⟨g c w, hH.mem_toFinset.mpr (mem_iUnion.mpr ⟨c, mem_range_self w⟩), ?_⟩
    simpa only [P, comp_apply, hpq] using hw

