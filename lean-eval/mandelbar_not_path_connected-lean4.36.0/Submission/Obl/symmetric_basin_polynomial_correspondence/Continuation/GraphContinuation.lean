import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveSurface
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveHolomorphicLift
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.CurveFiberValence

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Analytic data for the forward continuation of a graph, with the local
ramification bound supplied by injectivity of the critical orbit. -/
structure GraphContinuationData where
  F : ℂ → ℂ
  G : ℂ → ℂ
  E : ℂ → ℂ
  domain : Set ℂ
  open_domain : IsOpen domain
  point : ℂ
  point_mem : point ∈ domain
  differentiable_F : Differentiable ℂ F
  differentiable_G : Differentiable ℂ G
  analytic_E : AnalyticOnNhd ℂ E domain
  first_order : ∀ n : ℕ, ∀ t ∈ domain,
    analyticOrderAt (fun w => F^[n] w - F^[n] t) t = 1 ∨
      analyticOrderAt (fun w => F^[n] w - F^[n] t) t = 2

noncomputable def GraphContinuationData.family (D : GraphContinuationData)
    (n : ℕ) : SimpleAnalyticPair where
  first := D.F^[n]
  second := fun t => D.G^[n] (D.E t)
  domain := D.domain
  open_domain := D.open_domain
  basepoint := D.point
  base_mem := D.point_mem
  analytic_first := fun t _ => (D.differentiable_F.iterate n).analyticAt t
  analytic_second := fun t ht => ((D.differentiable_G.iterate n).analyticAt _).comp (D.analytic_E t ht)
  first_order := D.first_order n

noncomputable abbrev GraphContinuationData.surface (D : GraphContinuationData) :=
  pairSurface D.family

noncomputable def GraphContinuationData.datum (D : GraphContinuationData) (n : ℕ) (t : ℂ) :
    (ℂ × ℂ) × Filter (ℂ × ℂ) :=
  ((D.F^[n] t, D.G^[n] (D.E t)),
    Filter.map (fun w => (D.F^[n] w, D.G^[n] (D.E w))) (𝓝 t))

noncomputable def GraphContinuationData.rawAction (D : GraphContinuationData)
    (g : (ℂ × ℂ) × Filter (ℂ × ℂ)) : (ℂ × ℂ) × Filter (ℂ × ℂ) :=
  (Prod.map D.F D.G g.1, Filter.map (Prod.map D.F D.G) g.2)

theorem GraphContinuationData.datum_succ (D : GraphContinuationData) (n : ℕ) (t : ℂ) :
    D.datum (n + 1) t = D.rawAction (D.datum n t) := by
  apply Prod.ext
  · simp only [datum, rawAction, Prod.map_apply, iterate_succ_apply']
  · change Filter.map (fun w => (D.F^[n + 1] w, D.G^[n + 1] (D.E w))) (𝓝 t) =
      Filter.map (Prod.map D.F D.G) (Filter.map (fun w => (D.F^[n] w, D.G^[n] (D.E w))) (𝓝 t))
    rw [Filter.map_map]
    congr 1
    funext w
    simp only [comp_apply, Prod.map_apply, iterate_succ_apply']

theorem GraphContinuationData.family_lift_val (D : GraphContinuationData) (n : ℕ)
    {t : ℂ} (ht : t ∈ D.domain) : ((D.family n).lift t).val = D.datum n t :=
  (D.family n).lift_val ht

/-- Pushforward of a germ by the product polynomial, with its membership
in the next forward image built into the type. -/
noncomputable def GraphContinuationData.shiftedGerm (D : GraphContinuationData)
    (g : D.surface) : PowerCurveGerm :=
  ⟨D.rawAction g.val.val, by
    obtain ⟨n, t, ht, he⟩ := mem_iUnion.mp g.property
    have hd : D.datum n t = g.val.val := (D.family_lift_val n ht).symm.trans (congrArg Subtype.val he)
    obtain ⟨M, s, hs, hM⟩ := ((D.family (n + 1)).lift t).property
    exact ⟨M, s, hs, hM.trans ((D.family_lift_val (n + 1) ht).trans
      ((D.datum_succ n t).trans (congrArg D.rawAction hd)))⟩⟩

theorem GraphContinuationData.shiftedGerm_mem (D : GraphContinuationData) (g : D.surface) :
    D.shiftedGerm g ∈ D.surface := by
  obtain ⟨n, t, ht, he⟩ := mem_iUnion.mp g.property
  refine mem_iUnion.mpr ⟨n + 1, ⟨t, ht, ?_⟩⟩
  apply Subtype.ext
  change ((D.family (n + 1)).lift t).val = D.rawAction g.val.val
  rw [D.family_lift_val (n + 1) ht, D.datum_succ]
  exact congrArg D.rawAction ((D.family_lift_val n ht).symm.trans (congrArg Subtype.val he))

noncomputable def GraphContinuationData.shift (D : GraphContinuationData) : D.surface → D.surface :=
  fun g => ⟨D.shiftedGerm g, D.shiftedGerm_mem g⟩

noncomputable def GraphContinuationData.pointOf (D : GraphContinuationData) (n : ℕ)
    (t : ℂ) (ht : t ∈ D.domain) : D.surface :=
  ⟨(D.family n).lift t, mem_iUnion.mpr ⟨n, ⟨t, ht, rfl⟩⟩⟩

theorem GraphContinuationData.shift_pointOf (D : GraphContinuationData) (n : ℕ)
    (t : ℂ) (ht : t ∈ D.domain) : D.shift (D.pointOf n t ht) = D.pointOf (n + 1) t ht := by
  apply Subtype.ext
  apply Subtype.ext
  change D.rawAction ((D.family n).lift t).val = ((D.family (n + 1)).lift t).val
  rw [D.family_lift_val n ht, D.family_lift_val (n + 1) ht, D.datum_succ]

/-- The ambient coordinates of the induced map satisfy the two
semiconjugacy identities by construction. -/
theorem GraphContinuationData.shift_eval (D : GraphContinuationData) (g : D.surface) :
    (D.shift g).val.val.1 = Prod.map D.F D.G g.val.val.1 := rfl

noncomputable def GraphContinuationData.indexCover (D : GraphContinuationData) (k : ℕ → ℕ)
    (t : Σ n : ℕ, (D.family n).domain) : D.surface :=
  D.pointOf (k t.1) t.2 t.2.property

theorem GraphContinuationData.indexCover_continuous (D : GraphContinuationData) (k : ℕ → ℕ) :
    Continuous (D.indexCover k) := by
  apply Continuous.subtype_mk
  apply continuous_sigma
  intro n
  exact continuousOn_iff_continuous_domRestrict.mp (D.family (k n)).continuousOn_lift

theorem GraphContinuationData.indexCover_isOpenMap (D : GraphContinuationData) (k : ℕ → ℕ) :
    IsOpenMap (D.indexCover k) := by
  apply IsOpenMap.subtype_mk
  intro W hW
  have he : (fun t : Σ n : ℕ, (D.family n).domain => (D.family (k t.1)).lift t.2) '' W =
      ⋃ n, (D.family (k n)).lift '' (((↑) : (D.family n).domain → ℂ) ''
        ((fun t : (D.family n).domain => Sigma.mk n t) ⁻¹' W)) := by
    ext g
    constructor
    · rintro ⟨⟨n, t⟩, ht, rfl⟩
      exact mem_iUnion.mpr ⟨n, ⟨t, ⟨t, ht, rfl⟩, rfl⟩⟩
    · intro hg
      obtain ⟨n, t, ⟨w, hw, rfl⟩, he⟩ := mem_iUnion.mp hg
      exact ⟨⟨n, w⟩, hw, he⟩
  rw [he]
  apply isOpen_iUnion
  intro n
  apply (D.family (k n)).isOpen_image_lift
  · exact D.open_domain.isOpenMap_subtype_val _ ((isOpen_sigma_iff.mp hW) n)
  · rintro t ⟨w, hw, rfl⟩
    exact w.property

theorem GraphContinuationData.shift_comp_cover (D : GraphContinuationData) :
    D.shift ∘ pairSurfaceCover D.family = D.indexCover (fun n => n + 1) := by
  funext t
  exact D.shift_pointOf t.1 t.2 t.2.property

theorem GraphContinuationData.continuous_shift (D : GraphContinuationData) :
    Continuous D.shift := by
  have hQ : IsOpenQuotientMap (pairSurfaceCover D.family) :=
    ⟨pairSurfaceCover_surjective D.family, pairSurfaceCover_continuous D.family,
      pairSurfaceCover_isOpenMap D.family⟩
  apply hQ.isQuotientMap.continuous_iff.mpr
  rw [D.shift_comp_cover]
  exact D.indexCover_continuous _

theorem GraphContinuationData.isOpenMap_shift (D : GraphContinuationData) :
    IsOpenMap D.shift := by
  intro W hW
  have ho := D.indexCover_isOpenMap (fun n => n + 1)
    ((pairSurfaceCover D.family) ⁻¹' W) (hW.preimage (pairSurfaceCover_continuous D.family))
  have he : D.indexCover (fun n => n + 1) '' ((pairSurfaceCover D.family) ⁻¹' W) =
      D.shift '' W := by
    rw [← D.shift_comp_cover, Set.image_comp]
    congr 1
    exact (pairSurfaceCover_surjective D.family).image_preimage W
  rwa [he] at ho

theorem GraphContinuationData.contMDiff_eval (D : GraphContinuationData) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) ω (fun g : D.surface => g.val.val.1) :=
  PowerCurveGerm.contMDiff_eval.comp contMDiff_subtype_val

theorem GraphContinuationData.contMDiff_shiftedGerm (D : GraphContinuationData) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D.shiftedGerm := by
  intro g
  have hc : Continuous D.shiftedGerm := continuous_subtype_val.comp D.continuous_shift
  apply contMDiffAt_curveGerm_of_eval hc.continuousAt
  · have hF : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D.F := D.differentiable_F.contDiff.contMDiff
    have hp := (ContinuousLinearMap.fst ℂ ℂ ℂ).contDiff.contMDiff.comp D.contMDiff_eval
    exact (hF.comp hp) g
  · have hG : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D.G := D.differentiable_G.contDiff.contMDiff
    have hq := (ContinuousLinearMap.snd ℂ ℂ ℂ).contDiff.contMDiff.comp D.contMDiff_eval
    exact (hG.comp hq) g

theorem GraphContinuationData.contMDiff_shift (D : GraphContinuationData) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω D.shift := by
  intro g
  have hiff : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val ∘ D.shift) g ↔
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω D.shift g := by
    rw [ContMDiffAt, ContMDiffAt]
    exact ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..
  exact hiff.mp (D.contMDiff_shiftedGerm g)

theorem GraphContinuationData.finite_valence_shift (D : GraphContinuationData) (N : ℕ)
    (hfinite : ∀ y (K : Finset (ℂ × ℂ)),
      (∀ x ∈ K, Prod.map D.F D.G x = y) → K.card ≤ N) :
    ∀ y (K : Finset D.surface), (∀ x ∈ K, D.shift x = y) → K.card ≤ N :=
  finite_valence_curve_surface D.surface D.shift (Prod.map D.F D.G) N
    D.isOpenMap_shift (fun _ => rfl) hfinite

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
