import Submission.Obl.k4_profile_adapted_degree_reduction.Defs
import Submission.Lib.K4AffineMeshCaps.Saturation
import Submission.Lib.K4ListedExceptions.FrameCodes

namespace Submission.Obl.k4_profile_adapted_degree_reduction.CompactGridCensus

open Set MeasureTheory

noncomputable section

abbrev Observation := (Fin 3 → ℝ) × ℤ
abbrev Code := (Fin 3 → ℤ) × ℤ

local instance : IsLocallyFiniteMeasure (Measure.count : Measure ℤ) := by
  refine ⟨fun k => ⟨{k},?_,by simp⟩⟩
  exact (isOpen_discrete {k}).mem_nhds (mem_singleton k)

def code (mesh : ℝ) (o : Observation) : Code :=
  (Submission.Lib.K4AffineMeshCaps.baseMesh mesh o.1,o.2)

def cell (mesh : ℝ) (q : Code) : Set Observation :=
  Submission.Lib.K4AffineMeshCaps.meshBox mesh q.1 ×ˢ {q.2}

theorem mem_cell_iff (mesh : ℝ) (q : Code) (o : Observation) :
    o ∈ cell mesh q ↔ code mesh o = q := by
  rcases q with ⟨q,k⟩
  simp only [cell,code,Submission.Lib.K4AffineMeshCaps.meshBox,mem_prod,mem_ofPred_eq,
    mem_singleton_iff,Prod.mk.injEq]

theorem measurable_cell (mesh : ℝ) (q : Code) : MeasurableSet (cell mesh q) :=
  (Submission.Lib.K4AffineMeshCaps.measurableSet_meshBox mesh q.1).prod (measurableSet_singleton q.2)

theorem volume_cell {mesh : ℝ} (hm : 0 < mesh) (q : Code) :
    (volume.prod Measure.count) (cell mesh q) = ENNReal.ofReal (mesh^3) := by
  rw [cell,Measure.prod_prod,Submission.Lib.K4AffineMeshCaps.volume_meshBox hm]
  simp

/-- Compactness supplies a finite actual cell image, including all its
original integer hidden labels. This is only a finiteness argument. -/
theorem finite_code_image {K : Set Observation} (hK : IsCompact K)
    {mesh : ℝ} (hm : 0 < mesh) : (code mesh '' K).Finite := by
  classical
  obtain ⟨R,hR,hbound⟩ := (hK.image continuous_fst).isBounded.exists_pos_norm_le
  let Cgrid : ℕ := ⌈R/mesh⌉₊
  let box := Submission.Lib.K4ListedExceptions.integerCodeBox Cgrid (fun _ : Fin 3 => 0)
  have hC : R ≤ (Cgrid : ℝ)*mesh := (div_le_iff₀ hm).mp (Nat.le_ceil _)
  have hInt := (hK.image continuous_snd).finite_of_discrete
  apply (box.finite_toSet.prod hInt).subset
  rintro q ⟨o,ho,rfl⟩
  refine ⟨?_,⟨o,ho,rfl⟩⟩
  have hh := Submission.Lib.K4ListedExceptions.floor_code_mem_integerCodeBox Cgrid
    o.1 (fun _ : Fin 3 => 0) (fun _ => mesh) (fun _ => hm) (fun i => by
      simp only [sub_zero]
      exact ((norm_le_pi_norm o.1 i).trans (hbound o.1 ⟨o,ho,rfl⟩)).trans hC)
  change (fun i => ⌊o.1 i/mesh⌋) ∈ box
  simpa only [box,zero_div,Int.floor_zero] using hh

/-- Every sufficiently fine common grid covers a compact observed source
with cell volume arbitrarily close to its actual observed volume. -/
theorem compact_census {K : Set Observation} (hK : IsCompact K)
    {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∃ cells : Finset Code,
        (↑cells : Set Code) = code mesh '' K ∧
        ENNReal.ofReal ((cells.card : ℝ)*mesh^3) ≤ (volume.prod Measure.count) K+ε := by
  classical
  let μ : Measure Observation := volume.prod Measure.count
  obtain ⟨O,hKO,hOm,hO⟩ := K.exists_isOpen_lt_add (μ := μ) hK.measure_lt_top.ne hε
  obtain ⟨r,hr,hthick⟩ := hK.exists_thickening_subset_open hOm hKO
  refine ⟨r/2,by positivity,?_⟩
  intro mesh hm hsmall
  let hf := finite_code_image hK hm
  let cells := hf.toFinset
  have hsub : (⋃ q ∈ cells, cell mesh q) ⊆ O := by
    intro o ho
    obtain ⟨q,hq⟩ := mem_iUnion.mp ho
    obtain ⟨hqc,hoq⟩ := mem_iUnion.mp hq
    obtain ⟨w,hw,heq⟩ := hf.mem_toFinset.mp hqc
    have hcell := (mem_cell_iff mesh q o).mp hoq
    have hcoords : ∀ i, |o.1 i-w.1 i| ≤ mesh := by
      apply Submission.Lib.K4AffineMeshCaps.meshBox_coordinate_distance hm
      · exact congrArg Prod.fst hcell
      · exact congrArg Prod.fst heq
    have hbase : dist o.1 w.1 ≤ mesh := by
      rw [dist_pi_le_iff hm.le]
      intro i
      exact (Real.dist_eq _ _).symm ▸ hcoords i
    have hint : o.2 = w.2 := (congrArg Prod.snd hcell).trans (congrArg Prod.snd heq).symm
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨w,hw,?_⟩
    rw [Prod.dist_eq,hint,dist_self,max_eq_left dist_nonneg]
    exact hbase.trans_lt (by linarith)
  have hpair : (cells : Set Code).Pairwise (fun q q' => Disjoint (cell mesh q) (cell mesh q')) := by
    intro q _ q' _ hne
    apply disjoint_left.mpr
    intro o ho ho'
    exact hne (((mem_cell_iff mesh q o).mp ho).symm.trans ((mem_cell_iff mesh q' o).mp ho'))
  have hvol : μ (⋃ q ∈ cells, cell mesh q) = ENNReal.ofReal ((cells.card : ℝ)*mesh^3) := by
    rw [measure_biUnion_finset hpair (fun q _ => measurable_cell mesh q)]
    simp only [μ,volume_cell hm,Finset.sum_const,nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg cells.card),ENNReal.ofReal_natCast]
  refine ⟨cells,hf.coe_toFinset,?_⟩
  rw [← hvol]
  exact (measure_mono hsub).trans hO.le

end
end Submission.Obl.k4_profile_adapted_degree_reduction.CompactGridCensus
