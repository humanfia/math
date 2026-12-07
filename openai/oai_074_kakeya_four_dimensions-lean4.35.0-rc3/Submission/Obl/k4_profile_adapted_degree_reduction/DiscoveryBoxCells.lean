import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBox
import Submission.Lib.K4AffineMeshCaps.Saturation

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine.DiscoveryCells

open Set MeasureTheory

noncomputable section

def offset : Fin 3 → ℝ := ![1/3,1/2,1/2]

def unbox (K : ℝ) (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => nb_scale K i*(z i-offset i)

def lower (K mesh : ℝ) (code : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun i => offset i+mesh*(code i : ℝ)/nb_scale K i

/-- A small BOX cube inside the image of the ORIGINAL native mesh cell.
Its time side is shortened; this costs only the native box-size factor. -/
def cell (K mesh : ℝ) (code : Fin 3 → ℤ) : Set (Fin 3 → ℝ) :=
  univ.pi (fun i => Ico (lower K mesh code i) (lower K mesh code i+mesh/(6*K)))

def carrier (K mesh : ℝ) (cells : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℝ) :=
  ⋃ code ∈ cells, cell K mesh code

theorem scale_pos {K : ℝ} (hK : 0 < K) (i : Fin 3) : 0 < nb_scale K i := by
  fin_cases i <;> dsimp [nb_scale] <;> positivity

theorem boxMap_unbox {K : ℝ} (hK : 0 < K) (z : Fin 3 → ℝ) : boxMap K (unbox K z) = z := by
  ext i
  fin_cases i <;> simp [boxMap,unbox,nb_scale,offset] <;> field_simp <;> ring

theorem unbox_boxMap {K : ℝ} (hK : 0 < K) (z : Fin 3 → ℝ) : unbox K (boxMap K z) = z := by
  ext i
  fin_cases i <;> simp [boxMap,unbox,nb_scale,offset] <;> field_simp

theorem measurableSet_cell (K mesh : ℝ) (code : Fin 3 → ℤ) : MeasurableSet (cell K mesh code) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem measurableSet_carrier (K mesh : ℝ) (cells : Finset (Fin 3 → ℤ)) :
    MeasurableSet (carrier K mesh cells) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) (fun code _ => measurableSet_cell K mesh code)

/-- Every discovery point retains the code of its ORIGINAL native base
cell; the construction makes no new strip-cap partition. -/
theorem unbox_code_of_mem_cell {K mesh : ℝ} (hK : 1 ≤ K) (hm : 0 < mesh)
    {code : Fin 3 → ℤ} {z : Fin 3 → ℝ} (hz : z ∈ cell K mesh code) :
    (fun i => ⌊unbox K z i/mesh⌋) = code := by
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have htime : 3*(mesh/(6*K)) ≤ mesh := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 6*K)).mp
    field_simp
    nlinarith
  have hscale (i : Fin 3) : nb_scale K i*(mesh/(6*K)) ≤ mesh := by
    fin_cases i
    · exact htime
    · dsimp [nb_scale]
      rw [mul_div_cancel₀ _ (ne_of_gt (by positivity : 0 < 6*K))]
    · dsimp [nb_scale]
      rw [mul_div_cancel₀ _ (ne_of_gt (by positivity : 0 < 6*K))]
  ext i
  have hi := hz i (mem_univ i)
  have hs := scale_pos hK0 i
  have heq : unbox K z i = nb_scale K i*(z i-lower K mesh code i)+mesh*(code i : ℝ) := by
    dsimp [unbox,lower]
    field_simp
    ring
  apply Int.floor_eq_iff.mpr
  rw [le_div_iff₀ hm,div_lt_iff₀ hm,heq]
  constructor
  · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hi.1)]
  · have hh := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add.mpr hi.2) hs
    have hb := hscale i
    nlinarith

theorem cell_pairwiseDisjoint {K mesh : ℝ} (hK : 1 ≤ K) (hm : 0 < mesh) :
    Pairwise (fun q q' => Disjoint (cell K mesh q) (cell K mesh q')) := by
  intro q q' hne
  apply disjoint_left.mpr
  intro z hz hz'
  exact hne ((unbox_code_of_mem_cell hK hm hz).symm.trans (unbox_code_of_mem_cell hK hm hz'))

theorem volume_cell {K mesh : ℝ} (hK : 0 < K) (hm : 0 < mesh) (code : Fin 3 → ℤ) :
    volume (cell K mesh code) = ENNReal.ofReal ((mesh/(6*K))^3) := by
  rw [cell,Real.volume_pi_Ico]
  simp only [add_sub_cancel_left]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (div_pos hm (by positivity)).le)]
  simp only [Fin.prod_univ_three]
  congr 1
  ring

theorem volume_carrier {K mesh : ℝ} (hK : 1 ≤ K) (hm : 0 < mesh) (cells : Finset (Fin 3 → ℤ)) :
    volume (carrier K mesh cells) = ENNReal.ofReal ((cells.card : ℝ)*(mesh/(6*K))^3) := by
  rw [carrier,measure_biUnion_finset]
  · simp only [volume_cell (zero_lt_one.trans_le hK) hm,Finset.sum_const,nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  · intro q _ q' _ hne
    exact cell_pairwiseDisjoint hK hm hne
  · intro q _
    exact measurableSet_cell K mesh q

/-- Every box carrier point is within the ORIGINAL native mesh of every
original representative with its retained code. -/
theorem unbox_near_representative {K mesh : ℝ} (hK : 1 ≤ K) (hm : 0 < mesh)
    {code : Fin 3 → ℤ} {z anchor : Fin 3 → ℝ}
    (hz : z ∈ cell K mesh code) (ha : (fun i => ⌊anchor i/mesh⌋) = code) (i : Fin 3) :
    |unbox K z i-anchor i| ≤ mesh :=
  Submission.Lib.K4AffineMeshCaps.meshBox_coordinate_distance hm
    (unbox_code_of_mem_cell hK hm hz) ha i

/-- The carrier stays uniformly inside the engine box when its cells
come from actual old-clock events in the bounded native region. -/
theorem cell_subset_inner_box {K mesh : ℝ} (hK : 1 ≤ K) (hm : 0 < mesh) (hm4 : mesh ≤ 1/4)
    {code : Fin 3 → ℤ} {anchor : Fin 3 → ℝ}
    (ha : (fun i => ⌊anchor i/mesh⌋) = code) (ht : anchor 0 ∈ Icc (0 : ℝ) 1)
    (h1 : |anchor 1| ≤ K/2) (h2 : |anchor 2| ≤ K/2) :
    cell K mesh code ⊆ Icc (fun _ => (1:ℝ)/4) (fun _ => (3:ℝ)/4) := by
  intro z hz
  have hnear := unbox_near_representative hK hm hz ha
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have htime : -(1:ℝ)/4 ≤ unbox K z 0 ∧ unbox K z 0 ≤ 5/4 := by
    have hh := abs_le.mp (hnear 0)
    constructor <;> linarith [ht.1,ht.2]
  have htrans (i : Fin 3) (hi : |anchor i| ≤ K/2) : |unbox K z i| ≤ K := by
    calc
      _ = |(unbox K z i-anchor i)+anchor i| := by congr 1; ring
      _ ≤ |unbox K z i-anchor i|+|anchor i| := abs_add_le _ _
      _ ≤ mesh+K/2 := add_le_add (hnear i) hi
      _ ≤ K := by linarith
  have hcoord (i : Fin 3) : (1:ℝ)/4 ≤ z i ∧ z i ≤ 3/4 := by
    rw [← boxMap_unbox hK0 z]
    fin_cases i
    · dsimp [boxMap]
      constructor <;> linarith [htime.1,htime.2]
    · dsimp [boxMap]
      have hh := abs_le.mp (htrans 1 h1)
      have hlo : -(1:ℝ)/4 ≤ unbox K z 1/(6*K) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hhi : unbox K z 1/(6*K) ≤ (1:ℝ)/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      constructor <;> linarith
    · dsimp [boxMap]
      have hh := abs_le.mp (htrans 2 h2)
      have hlo : -(1:ℝ)/4 ≤ unbox K z 2/(6*K) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hhi : unbox K z 2/(6*K) ≤ (1:ℝ)/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      constructor <;> linarith
  exact ⟨fun i => (hcoord i).1,fun i => (hcoord i).2⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine.DiscoveryCells
