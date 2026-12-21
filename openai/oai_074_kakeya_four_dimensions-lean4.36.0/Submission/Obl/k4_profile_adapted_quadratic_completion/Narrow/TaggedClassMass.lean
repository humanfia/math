import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.AtlasClock
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassReferenceBudget
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.InterceptBounds

/-! Exact unconditioned mass accounting for classes of the genuine global shading. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def shadedClassSection {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    (E : Set ((Fin a.n × Trajectory) × ℝ)) (l : Fin a.n × ℤ) : Set Incidence :=
  {z | ((l.1,z.1),z.2) ∈ E ∧ a.interceptCode l.1 width z.1 = l.2}

def taggedClassPiece {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    (l : Fin a.n × ℤ) : Set ((Fin a.n × Trajectory) × ℝ) :=
  {z | z.1.1 = l.1 ∧ a.interceptCode l.1 width z.1.2 = l.2}

theorem measurableSet_shadedClassSection {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E) (l : Fin a.n × ℤ) :
    MeasurableSet (shadedClassSection a width E l) :=
  (hE.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).inter
    ((measurableSet_singleton l.2).preimage ((a.interceptCode_measurable l.1 width).comp measurable_fst))

theorem measurableSet_taggedClassPiece {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (width : ℝ) (l : Fin a.n × ℤ) : MeasurableSet (taggedClassPiece a width l) :=
  ((measurableSet_singleton l.1).preimage (measurable_fst.comp measurable_fst)).inter
    ((measurableSet_singleton l.2).preimage
      ((a.interceptCode_measurable l.1 width).comp (measurable_snd.comp measurable_fst)))

theorem taggedClassPiece_disjoint {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (width : ℝ)
    {l l' : Fin a.n × ℤ} (h : l ≠ l') : Disjoint (taggedClassPiece a width l) (taggedClassPiece a width l') := by
  apply disjoint_left.mpr
  intro z hz hz'
  apply h
  have hv : l.1 = l'.1 := hz.1.symm.trans hz'.1
  have hc : l.2 = l'.2 := hz.2.symm.trans (hv ▸ hz'.2)
  exact Prod.ext hv hc

theorem trajectoryReference_product_apply {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory) [∀ w, IsFiniteMeasure (ν w)]
    (E : Set ((Fin a.n × Trajectory) × ℝ)) (hE : MeasurableSet E) :
    ((a.trajectoryReference ω ν).prod volume) E =
      ∑ v : Fin a.n, (ENNReal.ofReal (ω (p.world (a.original v))) * ENNReal.ofReal a.clockLength) *
        (((ν (p.world (a.original v))).restrict (a.assigned v)).prod volume)
          ((fun z : Incidence => ((v,z.1),z.2)) ⁻¹' E) := by
  unfold AtlasData.trajectoryReference
  rw [Measure.prod_sum_left,Measure.sum_apply _ hE,tsum_fintype]
  apply Finset.sum_congr rfl
  intro v _
  rw [Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul]
  congr 1
  have htag : Measurable (fun l : Trajectory => (v,l)) := measurable_const.prodMk measurable_id
  have hh := Measure.map_prod_map (f := fun l : Trajectory => (v,l)) (g := id)
    ((ν (p.world (a.original v))).restrict (a.assigned v)) (volume : Measure ℝ) htag measurable_id
  rw [Measure.map_id] at hh
  rw [hh,Measure.map_apply (htag.prodMap measurable_id) hE]
  rfl

section Actual

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {N L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {m : ℕ} {s : ℕ → ℝ}
    {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df q α e H)
    [∀ w, IsFiniteMeasure (ν w)]

include ha in
theorem trajectoryReference_class_piece {width : ℝ}
    {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1) (l : Fin a.n × ℤ) :
    ((a.trajectoryReference ω ν).prod volume) (E ∩ taggedClassPiece a width l) =
      (ENNReal.ofReal (ω (p.world (a.original l.1))) * ENNReal.ofReal a.clockLength) *
        ((ν (p.world (a.original l.1))).prod volume) (shadedClassSection a width E l) := by
  classical
  rw [trajectoryReference_product_apply a ω ν _ (hE.inter (measurableSet_taggedClassPiece a width l))]
  rw [Finset.sum_eq_single l.1]
  · congr 1
    have hsection : (fun z : Incidence => ((l.1,z.1),z.2)) ⁻¹' (E ∩ taggedClassPiece a width l) =
        shadedClassSection a width E l := by ext z; simp [taggedClassPiece,shadedClassSection]
    rw [hsection,Measure.restrict_prod_eq_prod_univ]
    rw [Measure.restrict_apply (measurableSet_shadedClassSection a width hE l)]
    congr 1
    apply inter_eq_left.mpr
    intro z hz
    exact ⟨hassigned _ hz.1,mem_univ _⟩
  · intro v _ hv
    have he : (fun z : Incidence => ((v,z.1),z.2)) ⁻¹' (E ∩ taggedClassPiece a width l) = ∅ := by
      ext z
      simp only [mem_preimage,mem_inter_iff,taggedClassPiece,mem_setOf_eq,mem_empty_iff_false,iff_false]
      exact fun h => hv h.2.1
    rw [he,measure_empty,mul_zero]
  · simp

include ha in
theorem shaded_class_mass_partition {width θ : ℝ}
    {E : Set ((Fin a.n × Trajectory) × ℝ)} (hE : MeasurableSet E)
    (hassigned : ∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1)
    (Sl : Finset (Fin a.n × ℤ))
    (hSl : ∀ v l, l ∈ a.assigned v → (v,a.interceptCode v width l) ∈ Sl) :
    ENNReal.ofReal θ * ((a.trajectoryReference ω ν).prod volume) E =
      ∑ l ∈ Sl, (ENNReal.ofReal (ω (p.world (a.original l.1))) * ENNReal.ofReal a.clockLength) *
        ((ENNReal.ofReal θ • ν (p.world (a.original l.1))).prod volume)
          (shadedClassSection a width E l) := by
  classical
  have heq : E = ⋃ l ∈ Sl, E ∩ taggedClassPiece a width l := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion₂.mpr ⟨(z.1.1,a.interceptCode z.1.1 width z.1.2),hSl _ _ (hassigned z hz),hz,rfl,rfl⟩
    · intro hz
      obtain ⟨l,hl,hz⟩ := mem_iUnion₂.mp hz
      exact hz.1
  have hd : (Sl : Set (Fin a.n × ℤ)).Pairwise (fun l l' => Disjoint (E ∩ taggedClassPiece a width l)
      (E ∩ taggedClassPiece a width l')) := fun _ _ _ _ h =>
    (taggedClassPiece_disjoint a width h).mono inter_subset_right inter_subset_right
  have hm : ∀ l ∈ Sl, MeasurableSet (E ∩ taggedClassPiece a width l) :=
    fun l _ => hE.inter (measurableSet_taggedClassPiece a width l)
  have hmass : ((a.trajectoryReference ω ν).prod volume) E =
      ∑ l ∈ Sl, ((a.trajectoryReference ω ν).prod volume) (E ∩ taggedClassPiece a width l) := by
    calc _ = ((a.trajectoryReference ω ν).prod volume) (⋃ l ∈ Sl, E ∩ taggedClassPiece a width l) := congrArg _ heq
         _ = _ := measure_biUnion_finset hd hm
  rw [hmass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [trajectoryReference_class_piece ha hE hassigned l,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul]
  ring

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
