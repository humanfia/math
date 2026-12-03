/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/OriginalGroupEvents.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1017, commit 12abe255e34030f9ba73e13c1fc4628338c19074.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/OriginalGroupEvents.lean.
   Only the concrete helper construction is reused; the refuted o283 theorem is not imported. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.InterceptBounds
import Submission.Obl.k4_finite_affine_parent_sources.SourceFloors

/-! Actual local groups, with their unchanged original packet and clock. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Obl.k4_finite_affine_parent_sources
open Submission.Obl.k4_finite_forest_width_selection
open scoped ENNReal

noncomputable section

def AtlasData.localGroupLines {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (v : Fin a.n) (b : Fin p.C) (width : ℝ) (g : ℤ) : Set Trajectory :=
  p.assigned b ∩ a.assigned v ∩ a.interceptCode v width ⁻¹' {g}

def AtlasData.localGroupEvent {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (H : Fin W → Set Incidence) (v : Fin a.n) (b : Fin p.C) (width : ℝ)
    (g : ℤ) : Set Incidence :=
  a.counted v ∩ p.counted b ∩ H (p.world b) ∩
    (fun z : Incidence => a.interceptCode v width z.1) ⁻¹' {g}

section Source

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df q α e H)

include hp ha in
theorem AtlasData.Valid.localGroupLines_measurable (v : Fin a.n)
    (b : Fin p.C) (width : ℝ) (g : ℤ) :
    MeasurableSet (a.localGroupLines v b width g) := by
  have hc := (ha.2.2.2.2.2.2.2.2.1 v).2.1
  exact ((hp.assigned_measurable b).inter hc.2.2.2.2.2.2.1).inter
    ((measurableSet_singleton g).preimage (a.interceptCode_measurable v width))

include hp ha in
theorem AtlasData.Valid.localGroupEvent_measurable (hH : ∀ w,MeasurableSet (H w))
    (v : Fin a.n) (b : Fin p.C) (width : ℝ) (g : ℤ) :
    MeasurableSet (a.localGroupEvent H v b width g) :=
  (((ha.counted_measurable v).inter (hp.counted_measurable b)).inter (hH _)).inter
    ((measurableSet_singleton g).preimage
      ((a.interceptCode_measurable v width).comp measurable_fst))

include hp ha in
theorem AtlasData.Valid.localGroupEvent_support (v : Fin a.n) (b : Fin p.C)
    (width : ℝ) (g : ℤ) {z : Incidence} (hz : z ∈ a.localGroupEvent H v b width g) :
    z ∈ H (p.world b) ∧ z.1 ∈ a.localGroupLines v b width g ∧
    z.2 ∈ Icc ((p.bin b : ℝ) / (2 : ℝ) ^ p.T (p.lev b))
      (((p.bin b : ℝ) + 1) / (2 : ℝ) ^ p.T (p.lev b)) := by
  have hb := hp.counted_support b z hz.1.1.2
  have hv := ((ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1.1.1).2.1
  exact ⟨hz.1.2,⟨⟨hb.2.1,hv⟩,hz.2⟩,hb.2.2.1⟩

include hp in
theorem original_prior_ne_zero (hNk : 0 < Nk) (b : Fin p.C) :
    ν (p.world b) (p.assigned b) ≠ 0 := by
  have hdet : 0 < |(p.frame b).det| := abs_pos.mpr (hp.chart b).1
  have hκ : 0 < p.κ := zero_lt_one.trans_le hp.one_le_slack
  have hfloor : 0 < ENNReal.ofReal
      (Nk ^ (-f (p.r (p.lev b))) * |(p.frame b).det| /
        ((2 : ℝ) ^ p.T (p.lev b) * p.κ)) := by
    apply ENNReal.ofReal_pos.mpr
    positivity
  have hpos := hfloor.trans_le (hp.saturation b).1
  intro hz
  have hzero : ((ν (p.world b)).prod volume) (p.counted b) = 0 := by
    apply measure_mono_null (t := p.packet b)
    · intro z hz
      exact ⟨(hp.counted_support b z hz).2.1,(hp.counted_support b z hz).2.2.1⟩
    · rw [PathData.packet,Measure.prod_prod,hz,zero_mul]
  rw [hzero] at hpos
  exact (lt_irrefl _ hpos)

include hp ha in
/-- Positive ACTUAL overlap fixes the old original ancestor. Endpoint-only
intersections have zero original product mass, so cannot choose the clock. -/
theorem AtlasData.Valid.original_ancestor_of_group_mass
    (v : Fin a.n) (b : Fin p.C)
    (hν : IsProbabilityMeasure (ν (p.world b)))
    (hw : p.world (a.original v) = p.world b) (hlev : a.level ≤ p.lev b)
    (width : ℝ) (g : ℤ)
    (hmass : ((ν (p.world b)).prod volume) (a.localGroupEvent H v b width g) ≠ 0) :
    forestAncestor p.lev p.par b a.level = a.original v := by
  have : IsProbabilityMeasure (ν (p.world b)) := hν
  let t₀ := (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level
  let t₁ := ((p.bin (a.original v) : ℝ)+1) / (2 : ℝ) ^ p.T a.level
  let Boundary : Set Incidence := univ ×ˢ ({t₀,t₁} : Set ℝ)
  have hnull : ((ν (p.world b)).prod volume) Boundary = 0 := by
    have hb : volume ({t₀,t₁} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
    simp [Boundary,Measure.prod_prod,hb]
  have hex : ∃ z ∈ a.localGroupEvent H v b width g,z.2 ∈ Ioo t₀ t₁ := by
    by_contra! hn
    apply hmass
    apply measure_mono_null (t := Boundary) ?_ hnull
    intro z hz
    have ht := ((ha.2.2.2.2.2.2.2.2.1 v).2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1.1.1).2.2.1
    have hnt := hn z hz
    change t₀ ≤ z.2 ∧ z.2 ≤ t₁ at ht
    refine ⟨mem_univ _,?_⟩
    simp only [mem_insert_iff,mem_singleton_iff]
    by_cases h0 : z.2 = t₀
    · exact Or.inl h0
    · right
      have hl : t₀ < z.2 := lt_of_le_of_ne ht.1 (Ne.symm h0)
      have hu : ¬ z.2 < t₁ := fun h => hnt ⟨hl,h⟩
      exact le_antisymm ht.2 (not_lt.mp hu)
  obtain ⟨z,hz,hzt⟩ := hex
  have hold := ha.2.2.2.2.2.2.2.2.1 v
  have hzA := (hold.2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1.1.1).2.1
  have hanc := hp.ancestor_eq_of_interior (b := b) (old := a.original v)
    (by rwa [hold.1]) hw.symm hz.1.1.2 (hold.2.2.1 hzA)
    (by simpa only [hold.1] using hzt)
  simpa only [hold.1] using hanc

end Source

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
