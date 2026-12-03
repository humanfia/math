import Submission.Obl.E197__ordinary_rank_sections_reflection.RankKernels
import Submission.Lib.OrdinaryResidueCells
import Submission.Lib.PhaseFibreGeometry

namespace Submission.Obl.E197__ordinary_rank_sections_reflection

open MeasureTheory ProbabilityTheory Set Filter Function
open Submission.Lib.RankedDilation Submission.Lib.FibreRankSlices
open Submission.Lib.PhaseFibreGeometry Submission.Lib.OrdinaryResidueCells
open scoped ENNReal Submission.Lib.FibreRankSlices
noncomputable section

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
local instance : SecondCountableTopology (AddCircle (1:ℝ)) := EMetric.secondCountable_of_sigmaCompact _

local instance (m : Model) : SecondCountableTopology m.group := TopologicalSpace.Subtype.secondCountableTopology _
local instance (m : Model) : SecondCountableTopology (ordinaryKernel m) := TopologicalSpace.Subtype.secondCountableTopology _

abbrev groupMeasure (m : Model) : Measure m.group := m.haar.comap Subtype.val
abbrev liftBase (m : Model) (u : ℝ × m.group) : Base := (u.1, u.2)
abbrev projectBase (m : Model) : Base → Base := Prod.map id (ordinaryProjection m)
abbrev kernelInclusion (m : Model) (k : ordinaryKernel m) : m.group := ⟨k.1,k.2.1⟩
def move (m : Model) (p : (ℝ × m.group) × ordinaryKernel m) : ℝ × m.group :=
  (p.1.1, p.1.2 + kernelInclusion m p.2)

theorem measurable_move (m : Model) : Measurable (move m) := by
  have h : Continuous (kernelInclusion m) := continuous_subtype_val.subtype_mk _
  exact measurable_fst.fst.prodMk (measurable_fst.snd.add (h.measurable.comp measurable_snd))

theorem group_preserving {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    MeasurePreserving ((↑) : m.group → Phase) (groupMeasure m) m.haar :=
  ⟨measurable_subtype_coe, map_subtype_val_comap_haar hm⟩

theorem group_invariant {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    (groupMeasure m).IsAddHaarMeasure := by
  obtain ⟨_,_,hcl,_,hprob,hsupp,hinv,_⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hprob⟩
  exact isAddHaarMeasure_comap_subgroupCoe _ hcl _ hsupp hinv

theorem exists_kernel_haar {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e) :
    ∃ ν : Measure (ordinaryKernel m), ν.IsAddHaarMeasure ∧ IsProbabilityMeasure ν ∧
      MeasurePreserving (fun k : ordinaryKernel m ↦ k+k) ν ν := by
  let K := ordinaryKernel m
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isClosed_ordinaryKernel hm).isCompact
  let U : TopologicalSpace.PositiveCompacts K := ⟨⟨univ,isCompact_univ⟩,by simp⟩
  let ν := Measure.addHaarMeasure U
  let : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := U)⟩
  obtain ⟨u,hu,hd⟩ := exists_dense_flow hm
  let D : K →+ K := AddMonoidHom.id K + AddMonoidHom.id K
  have hD : Continuous D := continuous_id.add continuous_id
  have hs : Surjective D := by
    have hcl : IsClosed (range D) := (isCompact_range hD).isClosed
    intro k
    apply closure_minimal (s := range u) _ hcl (hd k)
    rintro _ ⟨t,rfl⟩
    exact ⟨u (t/2), by change u (t/2) + u (t/2) = u t; rw [← map_add]; congr 1; ring⟩
  exact ⟨ν,inferInstance,inferInstance,AddMonoidHom.measurePreserving hD hs rfl⟩

theorem layerRanks_project (P : Law) (m : Model) (c : Bool) :
    layerRanks (projectLaw m.ordinaryCoordinate P) c =
      (layerRanks P c).map (Prod.map (projectBase m) id) := by
  let g (u : Entry) := (projectBase m u.1,u.2)
  have hπ : Measurable (projectBase m) := measurable_id.prodMap (continuous_ordinaryProjection m).measurable
  have hg : Measurable g := (hπ.comp measurable_fst).prodMk measurable_snd
  have hcol : MeasurableSet {u : Entry | u.2.1 = c} := measurable_snd.fst (measurableSet_singleton _)
  change Measure.map _ (((P : Measure Entry).map g).restrict _) = _
  rw [Measure.restrict_map hg hcol, Measure.map_map (measurable_fst.prodMk measurable_snd.snd) hg,
    layerRanks, Measure.map_map (hπ.prodMap measurable_id) (measurable_fst.prodMk measurable_snd.snd)]
  rfl

/-- On the fibre of the ordinary projection the projected rank law is the Haar
average of the full rank kernels. The same Haar origin works for both colours. -/
theorem orbit_rankKernels {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Realizes e)
    (ν : Measure (ordinaryKernel m)) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν] :
    ∀ᵐ (v : m.group) ∂groupMeasure m, ∀ᵐ x ∂expMeasure 1, ∀ c : Bool,
      rankKernel (projectLaw m.ordinaryCoordinate m.law) c (x,ordinaryProjection m v) =
        ν.bind (fun k : ordinaryKernel m ↦ rankKernel m.law c (x,(v:Phase)+k)) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  let : IsProbabilityMeasure (groupMeasure m) := isProbabilityMeasure_comap_haar hm
  let : (groupMeasure m).IsAddHaarMeasure := group_invariant hm
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let : PolishSpace m.group := hm.2.2.1.polishSpace
  let μ := (expMeasure 1).prod (groupMeasure m)
  let f := projectBase m ∘ liftBase m
  let Q := projectLaw m.ordinaryCoordinate m.law
  have hlift : MeasurePreserving (liftBase m) μ (baseLaw m.haar) :=
    (MeasurePreserving.id _).prod (group_preserving hm)
  have hproj : MeasurePreserving (projectBase m) (baseLaw m.haar) (baseLaw m.ordinaryHaar) :=
    (MeasurePreserving.id _).prod ⟨(continuous_ordinaryProjection m).measurable,rfl⟩
  have hf : MeasurePreserving f μ (baseLaw m.ordinaryHaar) := hproj.comp hlift
  have hbase : (m.law : Measure Entry).fst = baseLaw m.haar := hm.2.2.2.2.2.2.2.2.2.2.1
  have hbQ : (Q : Measure Entry).fst = baseLaw m.ordinaryHaar := Submission.Lib.RetainedColourWeights.project_base hbase m.ordinaryCoordinate
  have hall (c : Bool) : ∀ᵐ z ∂μ, rankKernel Q c (f z) =
      ν.bind (fun k : ordinaryKernel m ↦ rankKernel m.law c (z.1,(z.2:Phase)+(k:Phase))) := by
    let κ := (rankKernel m.law c).comap (liftBase m) hlift.measurable
    let a := move m
    have ha : Measurable a := measurable_move m
    let k := averaged ν κ a ha
    let : IsFiniteKernel k := finite_averaged ν κ ha
    suffices hk : ∀ᵐ z ∂μ, k z = rankKernel Q c (f z) from hk.mono fun _ h ↦ h.symm
    apply ae_factor_kernel μ hf.measurable k _
    · intro z w heq
      have hreal : z.1 = w.1 := congrArg (Prod.fst (β := Phase)) heq
      have hphase : ordinaryProjection m z.2 = ordinaryProjection m w.2 := congrArg Prod.snd heq
      let v : ordinaryKernel m := ⟨(z.2:Phase)-w.2, m.group.sub_mem z.2.2 w.2.2,
        by change ordinaryProjection m _ = 0; rw [map_sub, hphase, sub_self]⟩
      ext1 B hB
      rw [averaged_apply ν κ ha z hB, averaged_apply ν κ ha w hB]
      have eq (t : ordinaryKernel m) : a (z,t) = a (w,v+t) := by
        refine Prod.ext hreal (Subtype.ext ?_)
        change (z.2:Phase)+t = w.2+((z.2:Phase)-w.2+(t:Phase))
        abel
      simp_rw [eq]
      exact (measurePreserving_add_left ν v).lintegral_comp ((κ.measurable_coe hB).comp (ha.comp measurable_prodMk_left))
    · intro S hS B hB
      have hfixed (t : ordinaryKernel m) (z) : f (a (z,t)) = f z := by
        refine Prod.ext ?_ ?_
        · rfl
        change ordinaryProjection m ((z.2:Phase)+t) = ordinaryProjection m z.2
        rw [map_add, show ordinaryProjection m t = 0 from t.2.2, add_zero]
      have hp (t : ordinaryKernel m) : MeasurePreserving (fun z ↦ a (z,t)) μ μ :=
        (MeasurePreserving.id _).prod (measurePreserving_add_right _ (kernelInclusion m t))
      have he (t : ordinaryKernel m) : ∫⁻ z in f ⁻¹' S, κ (a (z,t)) B ∂μ =
          ∫⁻ z in f ⁻¹' S, κ z B ∂μ := by
        have hset : (fun z ↦ a (z,t)) ⁻¹' (f ⁻¹' S) = f ⁻¹' S :=
          Set.ext fun z ↦ by change f (a (z,t)) ∈ S ↔ f z ∈ S; rw [hfixed]
        simpa only [hset] using (hp t).setLIntegral_comp_preimage (hf.measurable hS) (κ.measurable_coe hB)
      change ∫⁻ x in f ⁻¹' S, averaged ν κ a ha x B ∂μ = _
      simp_rw [averaged_apply ν κ ha _ hB]
      rw [lintegral_lintegral_swap (f := fun z t ↦ κ (a (z,t)) B) ((κ.measurable_coe hB).comp ha).aemeasurable]
      simp_rw [he]
      rw [lintegral_const, measure_univ, mul_one, hf.map_eq]
      have hrect := hlift.setLIntegral_comp_preimage (hproj.measurable hS) ((rankKernel m.law c).measurable_coe hB)
      change (∫⁻ z in (liftBase m) ⁻¹' ((projectBase m) ⁻¹' S), rankKernel m.law c (liftBase m z) B ∂μ) = _
      rw [hrect, rankKernel_rectangle hbase c (hproj.measurable hS) hB,
        rankKernel_rectangle hbQ c hS hB, show layerRanks Q c = _ from layerRanks_project m.law m c,
        Measure.map_apply (hproj.measurable.prodMap measurable_id) (hS.prod hB)]
      rfl
  exact Measure.ae_ae_of_ae_prod (p := fun vx : m.group × ℝ ↦
    ∀ c, rankKernel Q c (f vx.swap) = ν.bind (fun k : ordinaryKernel m ↦
      rankKernel m.law c (vx.2,(vx.1:Phase)+k)))
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_all_iff.mpr hall))

end
end Submission.Obl.E197__ordinary_rank_sections_reflection
