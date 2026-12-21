import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassLabelLists
import Submission.Lib.K4ObservedSourceShares

/-!
# S1: re-pinning intercept classes by their share of the world law

Labels are intercept classes `(v, code)` of one world. A label's OLD deep-tagged class is the set
of the fragment's counted events with that code that also lie in a level-`j` original packet. It
is a subset of x1059's `geometricInterceptClass`. Shares are conditional shares of these SETS
under the unchanged world law, at the class-query observation. Lists are the pointwise
`classLabelList`, so the accepted `share_pruning` applies with no measurability of the path's
lists.

* `world_class_share_pruning`: removing the low-share part of every old class costs at most
  `K θ μ(univ)`, with `K` the list bound.
* `old_class_observed_lower`: on its good observations (share `≥ θ`, world density `≥ β`), the old
  class has observed law at least `θ β` times `volume × count`.
* `current_class_cut_le`: any current source dominated by `ω` times an old class loses, when cut
  to that class's good observations, at most `ω` times the old class's low-share and
  low-density mass. The cut is readable from the observation, so no stale density is claimed.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open Submission.Lib.K4XInterface (coarsenObs depthIdx)
open Submission.Lib.K4AngularCharge (labelShare share_pruning)
open Submission.Lib.K4ObservedSourceShares (observationWeight goodObservations)
open scoped ENNReal

noncomputable section

/-- The old deep-tagged intercept class of a label, at level `j` of world `w`. -/
def oldDeepClass {W : ℕ} (p : OriginalPath W) (a : AtlasData p) (j : ℕ) (w : Fin W)
    (width : ℝ) (l : Fin a.n × ℤ) : Set Incidence :=
  a.counted l.1 ∩ {z | a.interceptCode l.1 width z.1 = l.2} ∩
    ⋃ b ∈ {b : Fin p.C | p.lev b = j ∧ p.world b = w}, p.counted b

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν E B m s Ξ Mf Df 2 α e H)

include hp ha in
theorem measurableSet_oldDeepClass (j : ℕ) (w : Fin W) (width : ℝ) (l : Fin a.n × ℤ) :
    MeasurableSet (oldDeepClass p a j w width l) := by
  classical
  refine ((ha.counted_measurable l.1).inter ?_).inter ?_
  · exact (measurableSet_singleton l.2).preimage
      ((a.interceptCode_measurable l.1 width).comp measurable_fst)
  · exact MeasurableSet.biUnion (Set.to_countable _) fun b _ => hp.counted_measurable b

include hp ha in
/-- **Share pruning of the old classes of one world.** All level-`j` packets of the world are
deep, `r_j ≤ r_c`, and the class query is at most four atlas bands. Then removing every old
class's low-share part costs at most `K θ μ(univ)`. Here `K` bounds `κ N^α (2Δ/width + 2)`. -/
theorem world_class_share_pruning (hNk : 1 ≤ Nk) (hα : 0 ≤ α) (j : ℕ) (w : Fin W)
    (hB : 0 < B w) {rc : ℝ} (hjc : ∀ b : Fin p.C, p.lev b = j → p.world b = w →
      p.r (p.lev b) ≤ rc ∧ a.deep Nk L α b)
    (hδc4 : delta Nk rc ≤ 4 * delta Nk (p.r a.level)) {width : ℝ} (hwid : 0 < width)
    (Sl : Finset (Fin a.n × ℤ)) (hSl : ∀ l ∈ Sl, p.world (a.original l.1) = w)
    (μ : Measure Incidence) [IsFiniteMeasure μ] (K : ℕ)
    (hK : p.κ * Nk ^ α * (2 * (Nk ^ α * delta Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^
      p.T a.level) / Real.log Nk)) + Nk ^ α * delta Nk rc) / width + 2) ≤ K)
    (θ : ℝ≥0∞) :
    ∑ l : Sl, μ (oldDeepClass p a j w width l ∩
        {z | labelShare μ (observation (B w) (delta Nk rc)) (oldDeepClass p a j w width l) z < θ}) ≤
      K * θ * μ univ := by
  classical
  set Δ := Nk ^ α * delta Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^ p.T a.level) /
    Real.log Nk)) + Nk ^ α * delta Nk rc with hΔ
  set n := depthIdx Nk rc - depthIdx Nk (p.r j) with hn
  have hNα : 1 ≤ Nk ^ α := Real.one_le_rpow hNk hα
  have hΔ0 : 0 ≤ Δ := by
    have hδrc := Submission.Lib.K4XInterface.gδ_pos Nk rc
    have hδlevel := Submission.Lib.K4XInterface.gδ_pos Nk (p.r a.level + e * (Real.log ((2 : ℝ) ^
      p.T a.level) / Real.log Nk))
    exact add_nonneg (mul_nonneg (zero_le_one.trans hNα) hδlevel.le)
      (mul_nonneg (zero_le_one.trans hNα) hδrc.le)
  let lst : Observation → Finset Sl := fun o =>
    (classLabelList p a Nk L α j n (B w) (delta Nk rc) width Δ w o).subtype (· ∈ Sl)
  have hobs : Measurable (observation (B w) (delta Nk rc)) :=
    Submission.Obl.k4_clean_cover_graph_atlas.measurable_obs _ _
  apply share_pruning μ (observation (B w) (delta Nk rc)) hobs
    (fun l : Sl => oldDeepClass p a j w width l)
    (fun l => measurableSet_oldDeepClass hp ha j w width l) lst
  · intro l z hz
    obtain ⟨⟨hzv, hcode⟩, hzb⟩ := hz
    simp only [mem_iUnion, mem_ofPred_eq] at hzb
    obtain ⟨b, ⟨hbj, hbw⟩, hzb⟩ := hzb
    obtain ⟨hrc, hdeep⟩ := hjc b hbj hbw
    have hw : p.world (a.original l.1.1) = p.world b := (hSl l.1 l.2).trans hbw.symm
    have hmem := mem_classLabelList hp ha hNk hα l.1.1 b hrc hw hdeep (hbw ▸ hB) hδc4 hwid z hzv hzb
    rw [hbj, hbw] at hmem
    have hcode' : a.interceptCode l.1.1 width z.1 = l.1.2 := hcode
    rw [hcode'] at hmem
    exact Finset.mem_subtype.mpr hmem
  · intro o
    have hcard := card_classLabelList_le p a j n (B w) (delta Nk rc) hwid hΔ0 w o
      (κ := p.κ) (M := Nk ^ α) (hp.list_bound j w _)
      (fun b => ha.originalMenus_card (by linarith) b) (by positivity)
    have h1 : ((lst o).card : ℝ) ≤ K := by
      calc ((lst o).card : ℝ) ≤ (classLabelList p a Nk L α j n (B w) (delta Nk rc) width Δ w o).card :=
            by
              rw [Finset.card_subtype]
              exact_mod_cast Finset.card_filter_le _ _
        _ ≤ _ := hcard
        _ ≤ K := hK
    exact_mod_cast h1

end Actual

/-- The conditional share of a set at an incidence is its observation weight at the incidence's
observation. -/
theorem labelShare_eq_observationWeight {X O : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace O] (μ : Measure X) [IsFiniteMeasure μ] (obs : X → O)
    (F : Set X) (z : X) :
    labelShare μ obs F z = observationWeight μ obs F (obs z) := rfl

/-- **Current cut.** A current source dominated by `ω` times an old class loses, when cut to the
old class's good observations, at most `ω` times the old class's low-share mass, plus its own mass
at observations of bad world density. -/
theorem current_class_cut_le {X O : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [Nonempty X] [MeasurableSpace O] [MeasurableEq O] (μ : Measure X) [IsFiniteMeasure μ]
    (obs : X → O) (hobs : Measurable obs) (F : Set X) (hF : MeasurableSet F)
    (g : O → ℝ≥0∞) (θ β ceiling ω : ℝ≥0∞)
    (c : Measure X) (hc : c ≤ ω • μ.restrict F) :
    c (obs ⁻¹' (goodObservations μ obs F g θ β ceiling)ᶜ) ≤
      ω * μ (F ∩ {z | labelShare μ obs F z < θ}) +
        c (obs ⁻¹' {o | g o < β ∨ ceiling < g o}) := by
  have hsub : obs ⁻¹' (goodObservations μ obs F g θ β ceiling)ᶜ ⊆
      {z | labelShare μ obs F z < θ} ∪ obs ⁻¹' {o | g o < β ∨ ceiling < g o} := by
    intro z hz
    simp only [mem_preimage, mem_compl_iff, goodObservations, mem_ofPred_eq, not_and_or,
      not_le] at hz
    rcases hz with h | h | h
    · left; exact h
    · right; exact Or.inl h
    · right; exact Or.inr h
  have hS : MeasurableSet {z | labelShare μ obs F z < θ} :=
    measurableSet_lt (Submission.Lib.K4AngularCharge.measurable_labelShare μ hobs hF)
      measurable_const
  calc c (obs ⁻¹' (goodObservations μ obs F g θ β ceiling)ᶜ)
      ≤ c ({z | labelShare μ obs F z < θ} ∪ obs ⁻¹' {o | g o < β ∨ ceiling < g o}) :=
        measure_mono hsub
    _ ≤ c {z | labelShare μ obs F z < θ} + c (obs ⁻¹' {o | g o < β ∨ ceiling < g o}) :=
        measure_union_le _ _
    _ ≤ ω * μ (F ∩ {z | labelShare μ obs F z < θ}) +
          c (obs ⁻¹' {o | g o < β ∨ ceiling < g o}) := by
        gcongr
        calc c {z | labelShare μ obs F z < θ} ≤ (ω • μ.restrict F) {z | labelShare μ obs F z < θ} :=
              hc _
          _ = ω * μ (F ∩ {z | labelShare μ obs F z < θ}) := by
              rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS, inter_comm]

/-- **Kept base floor.** On its good observations, an old class has base law at least `θ β` on the
footprint of those observations. This is the accepted `good_source_base_lower`, instantiated at the
class query. -/
theorem old_class_base_lower {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (μ : Measure X) [IsFiniteMeasure μ] (obs : X → Base × ℤ) (hobs : Measurable obs)
    (F : Set X) (hF : MeasurableSet F) (g : Base × ℤ → ℝ≥0∞) (hg : Measurable g)
    (hlaw : μ.map obs = (volume.prod Measure.count).withDensity g) (θ β ceiling : ℝ≥0∞) :
    (θ * β) • volume.restrict
        (Submission.Lib.K4ObservedSourceShares.codeFootprint (goodObservations μ obs F g θ β ceiling)) ≤
      (μ.restrict (F ∩ obs ⁻¹' goodObservations μ obs F g θ β ceiling)).map (fun z => (obs z).1) :=
  Submission.Lib.K4ObservedSourceShares.good_source_base_lower μ obs hobs F hF volume g hg hlaw
    θ β ceiling

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
