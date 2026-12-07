import Submission.Lib.RankedDilation

namespace Submission.Obl.E197__exists_mixed_residues_of_invariant_means

open Filter MeasureTheory Set Submission.Lib.RankedDilation
open scoped ENNReal Topology
noncomputable section

local instance : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
  ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one

theorem measurable_project (i : ℕ → ℕ) : Measurable (project i) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (i j)

def projectEntry (i : ℕ → ℕ) (u : Entry) : Entry := ((u.1.1, project i u.1.2), u.2)

theorem measurable_projectEntry (i : ℕ → ℕ) : Measurable (projectEntry i) :=
  (measurable_fst.fst.prodMk ((measurable_project i).comp measurable_fst.snd)).prodMk measurable_snd

theorem map_phase_law {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    Measure.map (fun u : Entry ↦ u.1.2) (m.law : Measure Entry) = m.haar := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  change Measure.map (Prod.snd ∘ Prod.fst) _ = _
  rw [← Measure.map_map measurable_snd measurable_fst, hbase, Measure.map_snd_prod]
  simp

/-- Convolving the projected source Haar law with the target Haar law recovers each
of the two marginals, by translation invariance and surjectivity on the groups. -/
theorem map_haar_of_factor {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Realizes e) (hfactor : IsFactor d m i) :
    Measure.map (project i) d.haar = m.haar := by
  obtain ⟨_, _, _, _, hd1, hds, hdi, _⟩ := hd
  obtain ⟨_, _, _, _, hm1, hms, hmi, _⟩ := hm
  let : IsProbabilityMeasure d.haar := ⟨hd1⟩
  let : IsProbabilityMeasure m.haar := ⟨hm1⟩
  let f (p : Phase × Phase) := project i p.1 + p.2
  have hf : Measurable f := ((measurable_project i).comp measurable_fst).add measurable_snd
  ext B hB
  have left : (d.haar.prod m.haar) (f ⁻¹' B) = m.haar B := by
    rw [Measure.prod_apply (hf hB)]
    calc
      _ = ∫⁻ _ : Phase, m.haar B ∂d.haar := by
        apply lintegral_congr_ae
        filter_upwards [hds] with p hp
        have hpg : project i p ∈ (m.group : Set Phase) := by
          rw [← hfactor.1]
          exact mem_image_of_mem _ hp
        exact (Measure.map_apply (measurable_const_add (project i p)) hB).symm.trans
          (congrArg (fun μ : Measure Phase ↦ μ B) (hmi _ hpg))
      _ = _ := by simp
  rw [← left, Measure.prod_apply_symm (hf hB)]
  calc
    _ = ∫⁻ _ : Phase, d.haar.map (project i) B ∂m.haar := by simp
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hms] with q hq
      change q ∈ (m.group : Set Phase) at hq
      rw [← hfactor.1] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have eq := congrArg (fun μ : Measure Phase ↦ μ.map (project i)) (hdi p hp)
      change ((d.haar.map (fun q ↦ p + q)).map (project i)) = d.haar.map (project i) at eq
      rw [Measure.map_map (measurable_project i) (measurable_const_add p)] at eq
      rw [← eq, Measure.map_apply ((measurable_project i).comp (measurable_const_add p)) hB]
      congr 1
      ext z
      change project i (p + z) ∈ B ↔ project i z + project i p ∈ B
      rw [show project i (p + z) = project i p + project i z from rfl, add_comm]

theorem ordinaryHaar_eq_of_factor {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Realizes e) (hfactor : IsFactor d m i) :
    d.ordinaryHaar = m.ordinaryHaar := by
  change d.haar.map _ = m.haar.map _
  rw [← map_haar_of_factor hd hm hfactor, Measure.map_map (measurable_project _) (measurable_project _)]
  apply Measure.map_congr
  filter_upwards [hd.2.2.2.2.2.1] with p hp
  exact funext (hfactor.2.2 p hp)

theorem ordinaryLaw_eq_of_factor {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ}
    (hd : d.Realizes e) (hfactor : IsFactor d m i) :
    projectLaw d.ordinaryCoordinate d.law =
      projectLaw m.ordinaryCoordinate (projectLaw i d.law) := by
  apply Subtype.ext
  change Measure.map (projectEntry _) _ = Measure.map (projectEntry _) (Measure.map (projectEntry _) _)
  rw [Measure.map_map (measurable_projectEntry _) (measurable_projectEntry _)]
  apply Measure.map_congr
  have hs : ∀ᵐ u ∂(d.law : Measure Entry), u.1.2 ∈ d.group := by
    apply ae_of_ae_map (f := fun u : Entry ↦ u.1.2) measurable_fst.snd.aemeasurable
    rw [map_phase_law hd]
    exact hd.2.2.2.2.2.1
  filter_upwards [hs] with u hu
  change ((u.1.1, project d.ordinaryCoordinate u.1.2), u.2) = _
  rw [show project d.ordinaryCoordinate u.1.2 =
      project m.ordinaryCoordinate (project i u.1.2) from funext (hfactor.2.2 _ hu)]
  rfl

theorem ordinaryHaar_probability {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    IsProbabilityMeasure m.ordinaryHaar := by
  let : IsProbabilityMeasure m.haar := ⟨hm.2.2.2.2.1⟩
  change IsProbabilityMeasure (m.haar.map _)
  infer_instance

theorem ordinary_base {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e) :
    Measure.map Prod.fst (projectLaw m.ordinaryCoordinate m.law : Measure Entry) =
      (ProbabilityTheory.expMeasure 1).prod m.ordinaryHaar := by
  obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _⟩ := hm
  let : IsProbabilityMeasure m.haar := ⟨hmass⟩
  let i := m.ordinaryCoordinate
  change Measure.map Prod.fst ((m.law : Measure Entry).map (projectEntry i)) = _
  rw [Measure.map_map measurable_fst (measurable_projectEntry i)]
  change Measure.map (Prod.map id (project i) ∘ Prod.fst) _ = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_project i)) measurable_fst, hbase,
    ← Measure.map_prod_map _ _ measurable_id (measurable_project i), Measure.map_id]
  rfl

theorem state_ordinary_data {d m : Model} {e : Bool → ℕ → ℕ} {i : ℕ → ℕ} {P : Law}
    (hd : d.Realizes e) (hm : m.Realizes e) (hfactor : IsFactor d m i)
    (hP : projectLaw i d.law = P) (hw : d.WideBandExclusion) (hl : d.LayerExclusion) :
    let Q := projectLaw m.ordinaryCoordinate P
    (Measure.map Prod.fst (Q : Measure Entry) = (ProbabilityTheory.expMeasure 1).prod m.ordinaryHaar) ∧
    (∀ a b : ℝ, 0 < a → 8 * a < b →
      m.ordinaryHaar (common Q m.ordinaryHaar false (Ioo a b) ∩
        common Q m.ordinaryHaar true (Ioo a b)) = 0) ∧
    m.ordinaryHaar {s | ∀ᵐ x ∂ProbabilityTheory.expMeasure 1,
      ¬ LayerCommon Q m.ordinaryHaar false (x,s) ∧ ¬ LayerCommon Q m.ordinaryHaar true (x,s)} = 0 := by
  subst P
  dsimp only
  rw [← ordinaryHaar_eq_of_factor hd hm hfactor, ← ordinaryLaw_eq_of_factor hd hfactor]
  exact ⟨ordinary_base hd, hw, hl⟩

end
end Submission.Obl.E197__exists_mixed_residues_of_invariant_means
