import Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs.Residues
import Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs.Windows

namespace Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs

open Filter MeasureTheory Set
open scoped ENNReal Topology
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

noncomputable section

open Submission.Lib.RankInheritance in
theorem exists_rank_fields {m : Model} {I : Set ℝ} {A : Set Phase} (hA : MeasurableSet A)
    (hI : MeasurableSet I) (hgraphs : HasRankGraphs m I A) :
    ∃ R : Bool → Phase → ℝ, (∀ c, Measurable (R c)) ∧
      (∀ c v, m.ordinaryHaar (A ∩ R c ⁻¹' {v}) = 0) ∧
      ∀ᵐ u ∂(m.law : Measure Entry), u.1.1 ∈ I → project m.ordinaryCoordinate u.1.2 ∈ A →
        u.2.2 = R u.2.1 (project m.ordinaryCoordinate u.1.2) := by
  choose R hR hkernel hatom using hgraphs
  refine ⟨R, hR, ?_, ?_⟩
  · intro c v
    simpa only [Measure.map_apply (hR c) (measurableSet_singleton v),
      Measure.restrict_apply (hR c (measurableSet_singleton v)), inter_comm] using hatom c v
  · let P := projectLaw m.ordinaryCoordinate m.law
    have hc c : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I ∧ u.2.1 = c →
        u.1.2 ∈ A → u.2.2 = R c u.1.2 := by
      apply (ae_band_iff (Q := fun pr ↦ pr.1 ∈ A → pr.2 = R c pr.1)
        ((measurable_fst hA).imp (measurableSet_eq_fun measurable_snd
          ((hR c).comp measurable_fst))) hI).mpr
      apply Eventually.of_forall
      intro p
      by_cases hp : p ∈ A
      · exact (hkernel c p hp).mono fun _ he _ ↦ he
      · exact Eventually.of_forall fun _ hin ↦ (hp hin).elim
    have hall : ∀ᵐ u ∂(P : Measure Entry), u.1.1 ∈ I → u.1.2 ∈ A → u.2.2 = R u.2.1 u.1.2 :=
      (ae_all_iff.mpr hc).mono fun u hu hband ↦ hu u.2.1 ⟨hband, rfl⟩
    exact ae_of_ae_map (measurable_projectEntry m.ordinaryCoordinate).aemeasurable hall

/-- Band mass missed by a pair of windows on a single congruence class. -/
def missed (m : Model) (I : Set ℝ) (k : ℕ) (z : ZMod (k + 1)) (W : Bool → Set ℝ) : ℝ≥0∞ :=
  (m.law : Measure Entry) {u | u.1.1 ∈ I ∧ u.1.2 (m.ordinaryCoordinate k) =
    ZMod.toAddCircle z ∧ u.2.2 ∉ W u.2.1}

private theorem missed_le {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (L : ResidueProjection m) (I : Set ℝ) (k : ℕ) (z : ZMod (k + 1))
    (W : Bool → Set ℝ) (B : Set Phase) (hB : MeasurableSet B)
    (hgood : ∀ᵐ u ∂(m.law : Measure Entry), u.1.1 ∈ I → project m.ordinaryCoordinate u.1.2 ∈ B →
      u.2.2 ∈ W u.2.1) :
    missed m I k z W ≤ subHaar m ((L.label k ⁻¹' {z}) \ (ordinary m ⁻¹' B)) := by
  let v := fun u : Entry ↦ project m.ordinaryCoordinate u.1.2
  let C := (fun p : Phase ↦ p k) ⁻¹' {ZMod.toAddCircle z}
  have hset := ((measurable_pi_apply k) (measurableSet_singleton (ZMod.toAddCircle z))).diff hB
  have hv : MeasurePreserving v (m.law : Measure Entry) m.ordinaryHaar := by
    obtain ⟨_, _, _, _, hmass, _, _, _, _, _, hbase, _⟩ := hm
    let : IsProbabilityMeasure m.haar := ⟨hmass⟩
    exact (show MeasurePreserving (project m.ordinaryCoordinate) _ _ from
      ⟨Lib.RankInheritance.measurable_project _, rfl⟩).comp
        ⟨measurable_fst.snd, Lib.RankInheritance.phase_marginal_of_base hbase⟩
  calc
    missed m I k z W ≤ (m.law : Measure Entry) (v ⁻¹' (C \ B)) := by
      apply measure_mono_ae
      filter_upwards [hgood] with u hu hmiss
      exact ⟨hmiss.2.1, fun hin ↦ hmiss.2.2 (hu hmiss.1 hin)⟩
    _ = m.ordinaryHaar (C \ B) := hv.measure_preimage hset.nullMeasurableSet
    _ = subHaar m (ordinary m ⁻¹' (C \ B)) :=
      ((ordinary_preserving hm).measure_preimage hset.nullMeasurableSet).symm
    _ = _ := by
      congr 1
      ext p
      simp only [mem_preimage, Set.mem_sdiff, C, ordinary, project, mem_singleton_iff,
        ← L.coordinate, ZMod.toAddCircle_inj]

abbrev Bounds := Bool → ℚ × ℚ

private def box (A : Set Phase) (R : Bool → Phase → ℝ) (b : Bounds) : Set Phase :=
  A ∩ R false ⁻¹' interval (b false) ∩ R true ⁻¹' interval (b true)

/-- On a positive part of the domain, every rational box containing the two ranks
controls the band error at all sufficiently fine factorial stages. -/
theorem exists_density_domain {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    (L : ResidueProjection m) (I : Set ℝ) {A : Set Phase} (hA : MeasurableSet A)
    (hpos : 0 < m.ordinaryHaar A) (R : Bool → Phase → ℝ) (hR : ∀ c, Measurable (R c))
    (hgraph : ∀ᵐ u ∂(m.law : Measure Entry), u.1.1 ∈ I → project m.ordinaryCoordinate u.1.2 ∈ A →
      u.2.2 = R u.2.1 (project m.ordinaryCoordinate u.1.2))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ S : Set m.group, MeasurableSet S ∧ 0 < subHaar m S ∧ S ⊆ ordinary m ⁻¹' A ∧
      ∀ p ∈ S, ∀ b : Bounds, (∀ c, R c (ordinary m p) ∈ interval (b c)) →
        ∀ᶠ n in atTop, let k := stageIndex n
          missed m I k (L.label k p) (fun c ↦ interval (b c)) ≤ ENNReal.ofReal (θ / (k+1 : ℕ)) := by
  let μ := subHaar m
  let : IsProbabilityMeasure μ := Lib.OrdinaryResidueCells.isProbabilityMeasure_comap_haar hm
  have hproj := ordinary_preserving hm
  let fibre (n : ℕ) (p : m.group) := L.label (stageIndex n) ⁻¹' {L.label (stageIndex n) p}
  let good p := ∀ b : Bounds, ordinary m p ∈ box A R b →
    Tendsto (fun n ↦ μ.real (fibre n p ∩ ordinary m ⁻¹' box A R b) / μ.real (fibre n p))
      atTop (𝓝 (1 : ℝ))
  have hbmeas (b : Bounds) : MeasurableSet (box A R b) :=
    (hA.inter (hR false measurableSet_Ioo)).inter (hR true measurableSet_Ioo)
  obtain ⟨label, hcoord, _, _, hmass, hden⟩ :=
    Lib.OrdinaryResidueCells.exists_ordinary_residue_density hm (box A R) hbmeas
  have heq : label = L.label := by
    funext k
    ext p
    exact ZMod.toAddCircle_injective _ ((hcoord k p).trans (L.coordinate k p).symm)
  rw [heq] at hmass hden
  have hgood : ∀ᵐ p ∂μ, good p := hden
  obtain ⟨Z, hZ, hmZ, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hgood)
  refine ⟨ordinary m ⁻¹' A \ Z, (hproj.measurable hA).diff hmZ, ?_, sdiff_subset, ?_⟩
  · rwa [measure_sdiff_null hnull, hproj.measure_preimage hA.nullMeasurableSet]
  intro p hp b hb
  have hg : good p := not_not.mp fun h ↦ hp.2 (hZ h)
  have hmem : ordinary m p ∈ box A R b := ⟨⟨hp.1, hb false⟩, hb true⟩
  filter_upwards [(hg b hmem).eventually (Ioi_mem_nhds (sub_lt_self 1 hθ))] with n hn
  let k := stageIndex n
  let z := L.label k p
  apply (missed_le hm L I k z _ (box A R b) (hbmeas b) ?_).trans
  · apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    change μ.real (fibre n p \ ordinary m ⁻¹' box A R b) ≤ θ / (k+1 : ℕ)
    have hfibre : μ.real (fibre n p) = 1 / (k+1 : ℕ) := by
      change (subHaar m (L.label k ⁻¹' {z})).toReal = _
      rw [hmass, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast]
    have hcell : 0 < μ.real (fibre n p) := by rw [hfibre]; positivity
    have hfrac := (lt_div_iff₀ hcell).mp hn
    have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := fibre n p) (hproj.measurable (hbmeas b))
    calc
      _ ≤ θ * μ.real (fibre n p) := by linarith
      _ = _ := by rw [hfibre, ← mul_div_assoc, mul_one]
  · filter_upwards [hgraph] with u hu hI hbin
    rw [hu hI hbin.1.1]
    cases hc : u.2.1
    · exact hbin.1.2
    · exact hbin.2

end
end Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs
