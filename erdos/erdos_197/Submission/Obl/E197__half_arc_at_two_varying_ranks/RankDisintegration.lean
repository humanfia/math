import Submission.Obl.E197__exists_flow_detecting_residue_arcs
import Submission.Lib.RetainedColourWeights

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks
open Submission.Lib.RankedDilation Submission.Lib.ResidueArcs
open Submission.Lib.RankInheritance
open Submission.Obl.E197__exists_flow_detecting_residue_arcs (ordinary_fibre_disintegration)
open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
noncomputable section

private abbrev Base := ℝ × Phase
private abbrev expLaw : Measure ℝ := expMeasure 1

private local instance : IsProbabilityMeasure expLaw := isProbabilityMeasure_expMeasure one_pos
private local instance (m : Model) : IsMarkovKernel (fibre m) := fibre_markov m
private local instance (P : Law) (c : Bool) : IsFiniteMeasure (layerRanks P c) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

private def baseProj (i : ℕ → ℕ) : Base → Base := Prod.map id (project i)
private theorem measurable_baseProj (i : ℕ → ℕ) : Measurable (baseProj i) :=
  measurable_id.prodMap (measurable_project i)

private def baseFibre (m : Model) : Kernel Base Base := Kernel.id ∥ₖ fibre m
private local instance (m : Model) : IsMarkovKernel (baseFibre m) := by delta baseFibre; infer_instance

private theorem baseFibre_apply (m : Model) (u : Base) :
    baseFibre m u = (fibre m u.2).map (Prod.mk u.1) := by
  rw [baseFibre, Kernel.parallelComp_apply, Kernel.id_apply, Measure.dirac_prod]

private theorem baseFibre_graph {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) :
    (expLaw.prod m.ordinaryHaar) ⊗ₘ baseFibre m =
      (expLaw.prod m.haar).map (fun u ↦ (baseProj m.ordinaryCoordinate u, u)) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have hπ := measurable_baseProj m.ordinaryCoordinate
  apply Measure.ext_of_lintegral _ 
  intro f hf
  have hgraph : Measurable (fun u ↦ (baseProj m.ordinaryCoordinate u, u)) := hπ.prodMk measurable_id
  rw [Measure.lintegral_compProd hf, lintegral_map hf hgraph,
    lintegral_prod _ hf.lintegral_kernel_prod_right'.aemeasurable,
    lintegral_prod (fun a ↦ f (baseProj m.ordinaryCoordinate a,a)) (hf.comp hgraph).aemeasurable]
  apply lintegral_congr
  intro x
  let g (sz : Phase × Phase) := f ((x,sz.1),(x,sz.2))
  have hg : Measurable g := hf.comp (by fun_prop)
  calc
    _ = ∫⁻ sz, g sz ∂(m.ordinaryHaar ⊗ₘ fibre m) := by
      rw [Measure.lintegral_compProd hg]
      apply lintegral_congr
      intro s
      rw [baseFibre_apply]
      exact lintegral_map (hf.comp measurable_prodMk_left) measurable_prodMk_left
    _ = _ := by
      rw [ordinary_fibre_disintegration hm,
        lintegral_map hg (show Measurable (fun z ↦ (project m.ordinaryCoordinate z, z)) from
          (measurable_project _).prodMk measurable_id)]
      rfl

theorem ae_ordinary_fibre_of_ae_base {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e)
    {P : Base → Prop} (h : ∀ᵐ b ∂expLaw.prod m.haar, P b) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expLaw, ∀ᵐ p ∂fibre m s, P (x,p) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  have hmap : MeasurePreserving Prod.snd ((expLaw.prod m.ordinaryHaar) ⊗ₘ baseFibre m) (expLaw.prod m.haar) := by
    refine ⟨measurable_snd, ?_⟩
    rw [baseFibre_graph hm, Measure.map_map measurable_snd (show Measurable (fun u ↦ (baseProj m.ordinaryCoordinate u, u)) from (measurable_baseProj _).prodMk measurable_id)]
    exact Measure.map_id
  have hb := Measure.ae_ae_of_ae_compProd (hmap.quasiMeasurePreserving.ae h)
  suffices hall : ∀ᵐ u ∂expLaw.prod m.ordinaryHaar, ∀ᵐ p ∂fibre m u.2, P (u.1,p) from
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hall)
  filter_upwards [hb] with u hu
  rw [baseFibre_apply] at hu
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable hu

private def clippedDensity {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure (A × B)) (β : Measure A) (u : A) := min (ρ.fst.rnDeriv β u) 1

private theorem measurable_clippedDensity {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (ρ : Measure (A × B)) (β : Measure A) : Measurable (clippedDensity ρ β) :=
  (Measure.measurable_rnDeriv _ _).min measurable_const

private def marked (ρ : Measure (Base × ℝ)) [IsFiniteMeasure ρ] (β : Measure Base) : Kernel Base ℝ :=
  ρ.condKernel.withDensity (fun u _ ↦ clippedDensity ρ β u)

private local instance (ρ : Measure (Base × ℝ)) [IsFiniteMeasure ρ] (β : Measure Base) :
    IsFiniteKernel (marked ρ β) :=
  Kernel.isFiniteKernel_withDensity_of_bounded _ ENNReal.one_ne_top (fun _ _ ↦ min_le_right _ _)

private theorem marked_apply (ρ : Measure (Base × ℝ)) [IsFiniteMeasure ρ] (β : Measure Base) (u : Base) :
    marked ρ β u = clippedDensity ρ β u • ρ.condKernel u := by
  change ρ.condKernel.withDensity _ u = _
  rw [Kernel.withDensity_apply _ (f := fun u (_ : ℝ) ↦ clippedDensity ρ β u) ((measurable_clippedDensity ρ β).comp measurable_fst), withDensity_const]

private theorem compProd_marked (ρ : Measure (Base × ℝ)) [IsFiniteMeasure ρ] (β : Measure Base)
    [IsFiniteMeasure β] (hle : ρ.fst ≤ β) : β ⊗ₘ marked ρ β = ρ := by
  have hwd : β.withDensity (clippedDensity ρ β) = ρ.fst := by
    refine Eq.trans ?_ (Measure.withDensity_rnDeriv_eq _ _ hle.absolutelyContinuous)
    apply withDensity_congr_ae
    exact (Measure.rnDeriv_le_one_of_le hle).mono (fun _ hx ↦ min_eq_left hx)
  change β ⊗ₘ ρ.condKernel.withDensity _ = _
  let : IsFiniteKernel (ρ.condKernel.withDensity (fun u (_ : ℝ) ↦ clippedDensity ρ β u)) := inferInstanceAs (IsFiniteKernel (marked ρ β))
  rw [Measure.compProd_withDensity (g := fun u (_ : ℝ) ↦ clippedDensity ρ β u) ((measurable_clippedDensity _ _).comp measurable_fst),
    ← Measure.withDensity_compProd (measurable_clippedDensity _ _), hwd, Measure.disintegrate]

private theorem fst_layerRanks_le (P : Law) (H : Measure Phase) (c : Bool)
    (hb : (P : Measure Entry).map Prod.fst = expLaw.prod H) : (layerRanks P c).fst ≤ expLaw.prod H := by
  change Measure.map Prod.fst (Measure.map _ _) ≤ _
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk measurable_snd.snd), ← hb]
  exact Measure.map_mono Measure.restrict_le_self measurable_fst

private theorem layerRanks_project (P : Law) (i : ℕ → ℕ) (c : Bool) :
    layerRanks (projectLaw i P) c = (layerRanks P c).map (Prod.map (baseProj i) id) := by
  have hc : MeasurableSet {u : Entry | u.2.1 = c} := measurable_snd.fst (measurableSet_singleton c)
  change Measure.map _ (((P : Measure Entry).map (projectEntry i)).restrict _) = _
  rw [Measure.restrict_map (measurable_projectEntry i) hc,
    Measure.map_map (measurable_fst.prodMk measurable_snd.snd) (measurable_projectEntry i)]
  symm
  exact Measure.map_map ((measurable_baseProj i).prodMap measurable_id) (measurable_fst.prodMk measurable_snd.snd)

private theorem compProd_comp_of_graph {μ ν : Measure Base} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Base → Base} (hf : Measurable f) (K : Kernel Base Base) [IsMarkovKernel K]
    (hd : ν ⊗ₘ K = μ.map (fun b ↦ (f b,b))) (L : Kernel Base ℝ) [IsFiniteKernel L] :
    ν ⊗ₘ (L ∘ₖ K) = (μ ⊗ₘ L).map (Prod.map f id) := by
  apply Measure.ext_of_lintegral _
  intro g hg
  let F (b : Base × Base) := ∫⁻ r, g (b.1,r) ∂L b.2
  have hF : Measurable F :=
    (show Measurable (fun br : (Base × Base) × ℝ ↦ g (br.1.1, br.2)) from
      hg.comp (measurable_fst.fst.prodMk measurable_snd)).lintegral_kernel_prod_right'
      (κ := L.comap Prod.snd measurable_snd)
  calc
    _ = ∫⁻ b, F b ∂ν ⊗ₘ K := by
      rw [Measure.lintegral_compProd hg, Measure.lintegral_compProd hF]
      exact lintegral_congr fun u ↦ Kernel.lintegral_comp _ _ _ (hg.comp measurable_prodMk_left)
    _ = _ := by
      rw [hd, lintegral_map hF (show Measurable (fun b ↦ (f b,b)) from hf.prodMk measurable_id), lintegral_map hg (hf.prodMap measurable_id),
        Measure.lintegral_compProd (show Measurable (fun a ↦ g (Prod.map f id a)) from hg.comp (hf.prodMap measurable_id))]
      rfl

private theorem marked_project {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) (c : Bool) :
    marked (layerRanks (projectLaw m.ordinaryCoordinate m.law) c) (expLaw.prod m.ordinaryHaar)
      =ᵐ[expLaw.prod m.ordinaryHaar] marked (layerRanks m.law c) (expLaw.prod m.haar) ∘ₖ baseFibre m := by
  obtain ⟨-, -, -, -, hmass, -, -, -, -, -, hbase, -⟩ := hm.1
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  apply Kernel.ae_eq_of_compProd_eq
  rw [compProd_marked _ _ (fst_layerRanks_le _ m.ordinaryHaar c (Submission.Lib.RetainedColourWeights.project_base hbase _)),
    compProd_comp_of_graph (measurable_baseProj _) _ (baseFibre_graph hm),
    compProd_marked _ _ (fst_layerRanks_le _ _ _ hbase), layerRanks_project]

/-- Constancy on the positive full-phase support implies constancy of the
conditional rank law at that ordinary residue and real layer. -/
theorem ae_layerCommon_of_fibre_const {e : Bool → ℕ → ℕ} {m : Model} (hm : m.Full e) (c : Bool)
    (r : Base → ℝ) (hdirac : ∀ᵐ u ∂expLaw.prod m.haar, 0 < weight m.law m.haar c u →
      (layerRanks m.law c).condKernel u = Measure.dirac (r u)) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ᵐ x ∂expLaw, ∀ v : ℝ,
      (∀ᵐ p ∂fibre m s, 0 < weight m.law m.haar c (x,p) → r (x,p) = v) →
      LayerCommon (projectLaw m.ordinaryCoordinate m.law) m.ordinaryHaar c (x,s) := by
  let : IsProbabilityMeasure m.haar := ⟨hm.1.2.2.2.2.1⟩
  let : IsFiniteMeasure m.ordinaryHaar := m.haar.isFiniteMeasure_map _
  let ρ := layerRanks m.law c
  let Q := projectLaw m.ordinaryCoordinate m.law
  let σ := layerRanks Q c
  let β := expLaw.prod m.haar
  let β' := expLaw.prod m.ordinaryHaar
  have hle := Measure.rnDeriv_le_one_of_le (fst_layerRanks_le _ _ c hm.1.2.2.2.2.2.2.2.2.2.2.1)
  have hgood : ∀ᵐ u ∂β, (ρ.fst.rnDeriv β u ≤ 1) ∧
      (0 < weight m.law m.haar c u → ρ.condKernel u = Measure.dirac (r u)) := hle.and hdirac
  filter_upwards [ae_ordinary_fibre_of_ae_base hm hgood,
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (marked_project hm c))]
    with s hs ht
  filter_upwards [hs, ht] with x hx hk
  intro v hv
  by_cases hz : weight Q m.ordinaryHaar c (x,s) = 0
  · exact Or.inl hz
  refine Or.inr ⟨v, ?_⟩
  have hpos : clippedDensity σ β' (x,s) ≠ 0 := by
    change min _ 1 ≠ 0
    apply (lt_min ?_ zero_lt_one).ne'
    exact pos_of_ne_zero (fun h ↦ hz (by change (σ.fst.rnDeriv β' (x,s)).toReal = 0; rw [h, ENNReal.toReal_zero]))
  let T : Set ℝ := {v}ᶜ
  have hT : MeasurableSet T := (measurableSet_singleton _).compl
  have hnull : (marked σ β' (x,s)) T = 0 := by
    change marked σ β' (x,s) = (marked ρ β ∘ₖ baseFibre m) (x,s) at hk
    rw [hk, Kernel.comp_apply' _ _ _ hT, baseFibre_apply,
      lintegral_map ((marked ρ β).measurable_coe hT) measurable_prodMk_left]
    apply lintegral_congr_ae (g := fun _ ↦ 0) ?_ |>.trans (by simp)
    filter_upwards [hx,hv] with p hp hpv
    rw [marked_apply, smul_apply, smul_eq_mul]
    let d := ρ.fst.rnDeriv β (x,p)
    by_cases hd : d = 0
    · simp [clippedDensity, ← show d = ρ.fst.rnDeriv β (x,p) from rfl, hd]
    · have hw : 0 < weight m.law m.haar c (x,p) :=
        ENNReal.toReal_pos hd (ne_top_of_le_ne_top ENNReal.one_ne_top hp.1)
      rw [hp.2 hw, hpv hw, Measure.dirac_apply' _ hT]
      simp [T]
  rw [marked_apply, smul_apply, smul_eq_mul] at hnull
  exact measure_eq_zero_iff_ae_notMem.mp ((mul_eq_zero.mp hnull).resolve_left hpos) |>.mono
    (fun z hz ↦ not_not.mp hz)

end
end Submission.Obl.E197__half_arc_at_two_varying_ranks
