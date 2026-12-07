/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/AtlasClock.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/AtlasClock.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.SourcePreparation
import Submission.Obl.k4_horizontal_wide_interval_return.BlockRescale
import Submission.Obl.k4_quadratic_atlas_normalization.AssignmentMass

/-! Original atlas clocks and their finite, unconditioned trajectory reference. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def AtlasData.clockLength {W : ℕ} {p : OriginalPath W} (a : AtlasData p) : ℝ :=
  ((2 : ℝ) ^ p.T a.level)⁻¹

def AtlasData.clockStart {W : ℕ} {p : OriginalPath W} (a : AtlasData p) (b : Fin a.n) : ℝ :=
  (p.bin (a.original b) : ℝ) / (2 : ℝ) ^ p.T a.level

theorem AtlasData.clockLength_pos {W : ℕ} {p : OriginalPath W} (a : AtlasData p) :
    0 < a.clockLength := by unfold clockLength; positivity

/-- Rescale each original block, keeping its atlas label and trajectory. -/
def AtlasData.clockEncoding {W : ℕ} {p : OriginalPath W} (a : AtlasData p) :
    (Fin a.n × Incidence) ≃ᵐ ((Fin a.n × Trajectory) × ℝ) where
  toFun z := ((z.1,z.2.1),(z.2.2-a.clockStart z.1)/a.clockLength)
  invFun z := (z.1.1,(z.1.2,a.clockStart z.1.1+a.clockLength*z.2))
  left_inv := by
    rintro ⟨b,l,t⟩
    simp only [Prod.mk.injEq,true_and]
    field_simp [a.clockLength_pos.ne']
    ring
  right_inv := by
    rintro ⟨⟨b,l⟩,t⟩
    simp only [Prod.mk.injEq,true_and]
    field_simp [a.clockLength_pos.ne']
    ring
  measurable_toFun := by
    have hs : Measurable a.clockStart := measurable_of_countable _
    exact (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (((measurable_snd.comp measurable_snd).sub (hs.comp measurable_fst)).div_const _)
  measurable_invFun := by
    have hs : Measurable a.clockStart := measurable_of_countable _
    exact (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk
        ((hs.comp (measurable_fst.comp measurable_fst)).add (measurable_snd.const_mul _)))

/-- Each full original trajectory carries its world weight and original
block duration. No selected-source mass appears in this reference. -/
def AtlasData.trajectoryReference {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory) : Measure (Fin a.n × Trajectory) :=
  Measure.sum (fun b => (ENNReal.ofReal (ω (p.world (a.original b))) *
      ENNReal.ofReal a.clockLength) •
    Measure.map (fun l : Trajectory => (b,l)) ((ν (p.world (a.original b))).restrict (a.assigned b)))

section Valid

variable {W : ℕ} {p : OriginalPath W} {a : AtlasData p}
    {Nk L : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ}
    {m : ℕ} {s : ℕ → ℝ} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include ha in
theorem AtlasData.Valid.assigned_measurable (b : Fin a.n) : MeasurableSet (a.assigned b) :=
  (ha.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.1

variable {Mp Dp : ℕ} {κ₁ δ₀ σ : ℝ} {f : ℝ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)

include hp ha in
/-- Original world/block disjointness makes the unconditioned reference a
subprobability measure, regardless of the number of atlas fragments. -/
theorem AtlasData.Valid.trajectoryReference_mass
    (hν : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hω1 : ∑ w,ω w = 1) :
    a.trajectoryReference ω ν univ ≤ 1 := by
  classical
  let bin : Fin a.n → Fin (2 ^ p.T a.level) := fun b =>
    ⟨p.bin (a.original b), by
      have hh := hp.label_bin (a.original b)
      rwa [(ha.2.2.2.2.2.2.2.2.1 b).1] at hh⟩
  have hb := Submission.Obl.k4_quadratic_atlas_normalization.weighted_assignment_budget_ofReal
    ν ω (fun b => p.world (a.original b)) bin a.assigned hν hω hω1
    ha.assigned_measurable (fun b b' hne hw hj =>
      ha.2.2.2.2.2.2.1 b b' hne hw (congrArg Fin.val hj))
  simp only [Fintype.card_fin] at hb
  have heq : a.trajectoryReference ω ν univ = ENNReal.ofReal a.clockLength *
      ∑ b, ENNReal.ofReal (ω (p.world (a.original b))) * ν (p.world (a.original b)) (a.assigned b) := by
    unfold AtlasData.trajectoryReference
    rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have htag : Measurable (fun l : Trajectory => (b,l)) := measurable_const.prodMk measurable_id
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply htag MeasurableSet.univ,
      preimage_univ,Measure.restrict_apply_univ]
    ac_rfl
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal a.clockLength * (2 ^ p.T a.level : ℕ) := mul_le_mul' le_rfl hb
    _ = 1 := by
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul a.clockLength_pos.le]
      have hid : a.clockLength * (2 ^ p.T a.level : ℕ) = (1 : ℝ) := by
        push_cast
        exact inv_mul_cancel₀ (by positivity)
      rw [hid,ENNReal.ofReal_one]

include ha in
/-- The actual source, in unit block clocks, is dominated by the unchanged
trajectory reference times Lebesgue measure. -/
theorem AtlasData.Valid.clock_source_domination
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hH : ∀ w, MeasurableSet (H w)) :
    (a.originalSourceLaw ω ν H).map a.clockEncoding ≤ (a.trajectoryReference ω ν).prod volume := by
  have : ∀ w, IsProbabilityMeasure (ν w) := hν
  unfold AtlasData.originalSourceLaw AtlasData.trajectoryReference
  rw [Measure.map_sum a.clockEncoding.measurable.aemeasurable,Measure.prod_sum_left]
  simp_rw [Measure.sum_fintype]
  apply Finset.sum_le_sum
  intro b _
  let μ := (((ν (p.world (a.original b))).prod volume).restrict
    (a.counted b ∩ H (p.world (a.original b))))
  have hsupp : ∀ᵐ z ∂μ,z.1 ∈ a.assigned b := by
    filter_upwards [ae_restrict_mem ((ha.counted_measurable b).inter (hH _))] with z hz
    exact ((ha.2.2.2.2.2.2.2.2.1 b).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1).2.1
  have hres := Submission.Obl.k4_horizontal_wide_interval_return.map_blockRescale_le
    (ν (p.world (a.original b))) (ha.assigned_measurable b) (a.clockStart b) a.clockLength
    a.clockLength_pos μ 1 (by simpa using (Measure.restrict_le_self : μ ≤ _)) hsupp
  rw [one_mul] at hres
  let tag : Incidence → ((Fin a.n × Trajectory) × ℝ) := Prod.map (fun l => (b,l)) id
  have htag : Measurable tag := (measurable_const.prodMk measurable_id).prodMap measurable_id
  have horig : Measurable (fun z : Incidence => (b,z)) := measurable_const.prodMk measurable_id
  have hblock := Submission.Obl.k4_horizontal_wide_interval_return.measurable_blockRescale
    (α := Trajectory) (a.clockStart b) a.clockLength
  have hid : a.clockEncoding ∘ (fun z : Incidence => (b,z)) =
      tag ∘ Submission.Obl.k4_horizontal_wide_interval_return.blockRescale
        (a.clockStart b) a.clockLength := rfl
  rw [Measure.map_smul _ a.clockEncoding.measurable.aemeasurable,
    Measure.map_map a.clockEncoding.measurable horig,hid,← Measure.map_map htag hblock,
    Measure.prod_smul_left]
  apply (smul_le_smul_left _ (Measure.map_mono hres htag)).trans_eq
  rw [Measure.map_smul _ htag.aemeasurable,smul_smul]
  congr 1
  change (((ν (p.world (a.original b))).restrict (a.assigned b)).prod volume).map
      (Prod.map (fun l => (b,l)) id) = _
  have htagLine : Measurable (fun l : Trajectory => (b,l)) := measurable_const.prodMk measurable_id
  have hmap := Measure.map_prod_map (f := fun l : Trajectory => (b,l)) (g := id)
    ((ν (p.world (a.original b))).restrict (a.assigned b)) (volume : Measure ℝ)
    htagLine measurable_id
  simpa only [Measure.map_id] using hmap.symm

include ha in
theorem AtlasData.Valid.clock_source_supported (hH : ∀ w, MeasurableSet (H w)) :
    ∀ᵐ z ∂(a.originalSourceLaw ω ν H).map a.clockEncoding,z.2 ∈ Icc (0 : ℝ) 1 := by
  apply (ae_map_iff a.clockEncoding.measurable.aemeasurable
    (measurableSet_Icc.preimage measurable_snd)).mpr
  filter_upwards [ha.originalSourceLaw_supported hH] with z hz
  have ht := ((ha.2.2.2.2.2.2.2.2.1 z.1).2.1.2.2.2.2.2.2.2.2.2.2.1 z.2 hz.1).2.2.1
  change (z.2.2-a.clockStart z.1)/a.clockLength ∈ Icc (0 : ℝ) 1
  have hend : ((p.bin (a.original z.1) : ℝ)+1)/(2 : ℝ)^p.T a.level =
      a.clockStart z.1+a.clockLength := by unfold clockStart clockLength; ring
  constructor
  · exact div_nonneg (sub_nonneg.mpr ht.1) a.clockLength_pos.le
  · exact (div_le_one a.clockLength_pos).mpr (by rw [hend] at ht; linarith [ht.2])

end Valid

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
