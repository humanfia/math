import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedClassData
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.FormattedPlankClasses
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FixedPreclassGeometry
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeCoarseCellTransport

/-! Exact original-source accounting for cells of the actual global shading. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Frame)
open Submission.Lib.K4XInterface (gy gx gv)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell measurable_actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
  (nativePlankStart nativePlankSpeed measurable_nativePlankStart measurable_nativePlankSpeed
   physicalStart physicalVelocity shadedClassSection taggedClassPiece
   measurableSet_taggedClassPiece trajectoryReference_class_piece)
open scoped ENNReal
set_option autoImplicit false
noncomputable section

/-- One actual coarse-cell event of one literal shaded class. -/
def shadedNativeCell {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) (E : Set ((Fin a.n × Trajectory) × ℝ)) (l : Fin a.n × ℤ)
    (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) : Set ((Fin a.n × Trajectory) × ℝ) :=
  (E ∩ {z | actualBaseCell D (nativePlankStart (originalPlankFrame p (a.original l.1)))
    (nativePlankSpeed (originalPlankFrame p (a.original l.1))) (z.1.2,z.2) = cell}) ∩
      taggedClassPiece a width l

def shadedPhysicalCell {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) (E : Set ((Fin a.n × Trajectory) × ℝ)) (l : Fin a.n × ℤ)
    (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) : Set Incidence :=
  (fun z => a.clockEncoding (l.1,z)) ⁻¹' shadedNativeCell a width E l D cell

theorem measurableSet_shadedNativeCell {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (l : Fin a.n × ℤ) (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) :
    MeasurableSet (shadedNativeCell a width E l D cell) := by
  let F := originalPlankFrame p (a.original l.1)
  have hc : Measurable (fun z : (Fin a.n × Trajectory) × ℝ =>
      actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) (z.1.2,z.2)) :=
    (measurable_actualBaseCell D _ _
      (measurable_nativePlankStart F) (measurable_nativePlankSpeed F)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  exact (hE.inter (hc (measurableSet_singleton cell))).inter
    (measurableSet_taggedClassPiece a width l)

theorem measurableSet_shadedPhysicalCell {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (l : Fin a.n × ℤ) (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) :
    MeasurableSet (shadedPhysicalCell a width E l D cell) :=
  (measurableSet_shadedNativeCell a width hE l D cell).preimage
    (a.clockEncoding.measurable.comp (measurable_const.prodMk measurable_id))

theorem clock_preimage_slice {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ρ : Measure (Fin a.n × Incidence)) (v : Fin a.n)
    {Z : Set ((Fin a.n × Trajectory) × ℝ)} (hZ : MeasurableSet Z)
    (htag : ∀ z ∈ Z, z.1.1 = v) :
    ρ (a.clockEncoding ⁻¹' Z) =
      sourceSlice ρ v ((fun z => a.clockEncoding (v,z)) ⁻¹' Z) := by
  have hpre : MeasurableSet ((fun z : Incidence => a.clockEncoding (v,z)) ⁻¹' Z) :=
    hZ.preimage (a.clockEncoding.measurable.comp
      (show Measurable (fun z : Incidence => (v,z)) from measurable_const.prodMk measurable_id))
  rw [sourceSlice_apply _ _ hpre]
  congr 1
  ext z
  constructor
  · intro hz
    have hv : z.1 = v := htag (a.clockEncoding z) hz
    refine ⟨hv,?_⟩
    change a.clockEncoding (v,z.2) ∈ Z
    rw [show (v,z.2) = z from Prod.ext hv.symm rfl]
    exact hz
  · rintro ⟨hv,hz⟩
    have hv' : z.1 = v := hv
    change a.clockEncoding (v,z.2) ∈ Z at hz
    change a.clockEncoding z ∈ Z
    rw [show z = (v,z.2) from Prod.ext hv' rfl]
    exact hz

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ α e : ℝ} {Mf Df : ℕ} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)

include ha in
theorem shadedNativeCell_mass [∀ w, IsFiniteMeasure (ν w)]
    (width flat : ℝ) {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1)
    (l : Fin a.n × ℤ) (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) :
    ENNReal.ofReal flat * ((a.trajectoryReference ω ν).prod volume)
      (shadedNativeCell a width E l D cell) =
      (ENNReal.ofReal (ω (p.world (a.original l.1))) *
        ENNReal.ofReal (originalClockLength p (a.original l.1))) *
      (((ENNReal.ofReal flat • ν (p.world (a.original l.1))).prod volume)
        (shadedClassSection a width E l ∩
          actualBaseCell D (nativePlankStart (originalPlankFrame p (a.original l.1)))
            (nativePlankSpeed (originalPlankFrame p (a.original l.1))) ⁻¹' {cell})) := by
  let F := originalPlankFrame p (a.original l.1)
  let X := E ∩ {z | actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) (z.1.2,z.2) = cell}
  have hX : MeasurableSet X := hE.inter
    (((measurable_actualBaseCell D _ _ (measurable_nativePlankStart F)
      (measurable_nativePlankSpeed F)).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) (measurableSet_singleton cell))
  have hx := trajectoryReference_class_piece ha (width := width) hX (fun z hz => hassigned z hz.1) l
  have heq : shadedClassSection a width X l = shadedClassSection a width E l ∩
      actualBaseCell D (nativePlankStart F) (nativePlankSpeed F) ⁻¹' {cell} := by
    ext z
    simp only [shadedClassSection,X,mem_ofPred_eq,mem_inter_iff,mem_preimage,mem_singleton_iff]
    tauto
  have hq : originalClockLength p (a.original l.1) = a.clockLength := by
    unfold originalClockLength AtlasData.clockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 l.1).1]
  change ENNReal.ofReal flat * ((a.trajectoryReference ω ν).prod volume)
    (X ∩ taggedClassPiece a width l) = _
  rw [hx,heq,hq,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul]
  ring

include ha in
theorem shadedNativeCell_le_source_slice [∀ w, IsFiniteMeasure (ν w)]
    (width flat : ℝ) {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1)
    (ρ : Measure (Fin a.n × Incidence))
    (hdom : ENNReal.ofReal flat • ((a.trajectoryReference ω ν).prod volume).restrict E ≤
      ρ.map a.clockEncoding)
    (l : Fin a.n × ℤ) (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) :
    (ENNReal.ofReal (ω (p.world (a.original l.1))) *
        ENNReal.ofReal (originalClockLength p (a.original l.1))) *
      (((ENNReal.ofReal flat • ν (p.world (a.original l.1))).prod volume)
        (shadedClassSection a width E l ∩
          actualBaseCell D (nativePlankStart (originalPlankFrame p (a.original l.1)))
            (nativePlankSpeed (originalPlankFrame p (a.original l.1))) ⁻¹' {cell})) ≤
      sourceSlice ρ l.1 (shadedPhysicalCell a width E l D cell) := by
  rw [← shadedNativeCell_mass ha width flat hE hassigned l D cell]
  have hm := measurableSet_shadedNativeCell a width hE l D cell
  have hh := hdom (shadedNativeCell a width E l D cell)
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hm,
    inter_eq_left.mpr (show shadedNativeCell a width E l D cell ⊆ E from fun _ hz => hz.1.1),Measure.map_apply a.clockEncoding.measurable hm,
    clock_preimage_slice a ρ l.1 hm (fun _ hz => hz.2.1)] at hh
  exact hh

include ha in
theorem shadedPhysicalCell_native_code {width : ℝ}
    {E : Set ((Fin a.n × Trajectory) × ℝ)} (l : Fin a.n × ℤ)
    (D : ℕ) (cell : ℕ × (Fin 2 → ℤ)) (z : Incidence)
    (hz : z ∈ shadedPhysicalCell a width E l D cell) (hzv : z ∈ a.counted l.1) :
    ∀ i : Fin 3, ⌊(D : ℝ) * (originalPlankFrame p (a.original l.1)).obsBase (basePoint z) i⌋ =
      integerPhysicalCell cell i := by
  let F := originalPlankFrame p (a.original l.1)
  have hq : 0 < F.q := originalClockLength_pos p _
  have ht : 0 ≤ (F.normInc z).2 := ha.counted_norm_time_nonneg l.1 z hzv
  have htime : (F.normInc z).2 = (a.clockEncoding (l.1,z)).2 := by
    change (z.2 - originalClockStart p (a.original l.1)) /
      originalClockLength p (a.original l.1) = (z.2 - a.clockStart l.1) / a.clockLength
    unfold originalClockStart originalClockLength AtlasData.clockStart AtlasData.clockLength
    rw [(ha.2.2.2.2.2.2.2.2.1 l.1).1]
  have hcell : actualBaseCell D physicalStart physicalVelocity (F.normInc z) = cell := by
    have hc := hz.1.2
    change actualBaseCell D (nativePlankStart F) (nativePlankSpeed F)
      (z.1,(a.clockEncoding (l.1,z)).2) = cell at hc
    rw [← htime] at hc
    apply Eq.trans ?_ hc
    unfold actualBaseCell physicalStart physicalVelocity nativePlankStart nativePlankSpeed
    simp only [gy,gx,gv,zero_mul,add_zero]
    rfl
  have hi := nativeIntegerCell_actualBaseCell D (F.normInc z) ht
  rw [hcell] at hi
  intro i
  have hh := congrFun hi i
  simpa only [nativeIntegerCell,basePoint_normInc F hq.ne'] using hh

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
