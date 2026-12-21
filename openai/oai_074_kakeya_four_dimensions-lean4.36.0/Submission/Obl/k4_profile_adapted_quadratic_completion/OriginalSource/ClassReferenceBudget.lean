import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeFormattedSource
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeOriginalFrames
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GeometricClassFlattening

/-!
# Full old geometric classes have one original clock-weighted mass budget

This budget permits whole-class source pruning before T1 without paying the number
of intercept labels. Every reference is the OLD full formatted class in the unchanged
original prior; the native law differs only by the original clock length.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open scoped ENNReal BigOperators

noncomputable section

def AtlasData.oldNativeClassLaw {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (ν : Fin W → Measure Trajectory) (width : ℝ) (label : Fin a.n × ℤ) : Measure Incidence :=
  let v := label.1
  let F := originalPlankFrame p (a.original v)
  ((((ν (p.world (a.original v))).restrict (a.assigned v)).map F.normTraj).prod volume).restrict
    (F.normEvent (a.assigned v) (a.geometricInterceptClass v width label.2))

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)

include ha in
theorem AtlasData.Valid.mono_H {H' : Fin W → Set Incidence} (hH : ∀ w, H w ⊆ H' w) :
    a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H' := by
  obtain ⟨hlev, hs₀, hs₁, hg₀, hg₁, hn, hdisj, hlists, hcharts, hadmit, hmass⟩ := ha
  refine ⟨hlev, hs₀, hs₁, hg₀, hg₁, hn, hdisj, hlists, hcharts, hadmit, hmass.trans ?_⟩
  apply Finset.sum_le_sum
  intro v hv
  exact mul_le_mul' le_rfl (measure_mono (fun z hz => ⟨hz.1, hH _ hz.2⟩))

include hp ha in
theorem AtlasData.Valid.originalSourceLaw_mass_le_one
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1) (hH : ∀ w, MeasurableSet (H w)) :
    a.originalSourceLaw ω ν H univ ≤ 1 := by
  let μ := (a.originalSourceLaw ω ν H).map a.clockEncoding
  let prior := a.trajectoryReference ω ν
  let Unit : Set ((Fin a.n × Trajectory) × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  have hprior : prior univ ≤ 1 := ha.trajectoryReference_mass hp hν hω hω1
  have : IsFiniteMeasure prior := ⟨hprior.trans_lt (by simp)⟩
  have hmass : a.originalSourceLaw ω ν H univ = μ Unit := by
    calc _ = μ univ := by
           rw [Measure.map_apply a.clockEncoding.measurable MeasurableSet.univ, preimage_univ]
         _ = μ Unit := by
           apply measure_congr
           filter_upwards [ha.clock_source_supported hH] with z hz
           exact (iff_true_intro (show z ∈ Unit from ⟨mem_univ _, hz⟩)).symm
  rw [hmass]
  calc μ Unit ≤ (prior.prod volume) Unit := ha.clock_source_domination hν hH Unit
       _ = prior univ := by simp [Unit, Measure.prod_prod, Real.volume_Icc]
       _ ≤ 1 := hprior

include hp ha in
/-- The OLD native class has exactly its original physical incidence mass divided by
the original clock. No selected-source or posterior mass enters this identity. -/
theorem AtlasData.Valid.oldNativeClassLaw_clock_mass (hν : ∀ w, IsProbabilityMeasure (ν w))
    (width : ℝ) (label : Fin a.n × ℤ) :
    ENNReal.ofReal a.clockLength * a.oldNativeClassLaw ν width label univ =
      ((ν (p.world (a.original label.1))).prod volume)
        (a.geometricInterceptClass label.1 width label.2) := by
  let v := label.1
  let F := originalPlankFrame p (a.original v)
  have hv := ha.2.2.2.2.2.2.2.2.1 v
  have : IsProbabilityMeasure (ν (p.world (a.original v))) := hν _
  have hκ : 0 < 4 * p.κ := by linarith [hp.one_le_slack]
  have hD : IsUnit F.D.det := by
    apply isUnit_iff_ne_zero.mpr
    change (((4 * p.κ) • p.frame (a.original v)).det) ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hκ.ne') (hp.chart _).1
  have hclock : F.t₀ = (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T a.level := by
    change (p.bin (a.original v) : ℝ) / (2 : ℝ) ^ p.T (p.lev (a.original v)) = _
    rw [hv.1]
  have hq : F.q = a.clockLength := by
    change ((2 : ℝ) ^ p.T (p.lev (a.original v)))⁻¹ = ((2 : ℝ) ^ p.T a.level)⁻¹
    rw [hv.1]
  have hsub : ∀ z ∈ a.geometricInterceptClass v width label.2,
      z.1 ∈ a.assigned v ∧ z.2 ∈ Icc F.t₀ (F.t₀ + F.q) := by
    intro z hz
    have hs := hv.2.1.2.2.2.2.2.2.2.2.2.2.1 z hz.1
    refine ⟨hs.2.1, ?_⟩
    rw [hclock, hq]
    convert hs.2.2.1 using 1 <;> dsimp [AtlasData.clockLength] <;> ring
  have hlaw := frame_original_incidence_law F (by rw [hq]; exact a.clockLength_pos) hD
    (ν (p.world (a.original v))) (ha.assigned_measurable v)
    (ha.geometricInterceptClass_measurable v width label.2) hsub
  have hh := congrArg (fun μ : Measure Incidence => μ univ) hlaw
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply F.measurable_normInc MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, hq] at hh
  rw [Measure.restrict_apply_univ] at hh
  rw [AtlasData.oldNativeClassLaw, Measure.restrict_apply_univ]
  exact hh

include hp ha in
/-- Any finite set of literal intercept labels shares a single full original-reference
budget. In particular whole-class lower-mass pruning costs no label cardinality. -/
theorem AtlasData.Valid.oldNativeClassLaw_budget
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1) (width : ℝ) (Sl : Finset (Fin a.n × ℤ)) :
    ∑ label : Sl, ENNReal.ofReal (ω (p.world (a.original label.val.1))) *
      ENNReal.ofReal a.clockLength * a.oldNativeClassLaw ν width label.val univ ≤ 1 := by
  classical
  let μ := a.originalSourceLaw ω ν (fun _ => univ)
  let E := fun label : Sl => {label.val.1} ×ˢ a.geometricInterceptClass label.val.1 width label.val.2
  have ha' := ha.mono_H (fun w => subset_univ (H w))
  have hmass : μ univ ≤ 1 := ha'.originalSourceLaw_mass_le_one hp hν hω hω1 (fun _ => MeasurableSet.univ)
  have hE (label : Sl) : MeasurableSet (E label) :=
    (measurableSet_singleton _).prod (ha.geometricInterceptClass_measurable _ _ _)
  have hdisj : Pairwise (fun i j : Sl => Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hv : i.val.1 = j.val.1 := (mem_singleton_iff.mp hzi.1).symm.trans (mem_singleton_iff.mp hzj.1)
    have hi := hzi.2.2
    have hj := hzj.2.2
    rw [hv] at hi
    exact hij (Subtype.ext (Prod.ext hv (hi.symm.trans hj)))
  have heq (label : Sl) : ENNReal.ofReal (ω (p.world (a.original label.val.1))) *
      ENNReal.ofReal a.clockLength * a.oldNativeClassLaw ν width label.val univ = μ (E label) := by
    rw [mul_assoc, ha.oldNativeClassLaw_clock_mass hp hν]
    rw [← sourceSlice_apply _ _ (ha.geometricInterceptClass_measurable _ _ _),
      a.originalSourceLaw_slice, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (ha.geometricInterceptClass_measurable _ _ _)]
    congr 1
    congr 1
    ext z
    simp only [AtlasData.geometricInterceptClass, mem_inter_iff, mem_univ, and_true]
    tauto
  simp_rw [heq]
  have hUnion : μ (⋃ label : Sl, E label) = ∑ label : Sl, μ (E label) := by
    simpa using measure_biUnion_finset (μ := μ) (s := (Finset.univ : Finset Sl))
      (fun i hi j hj hij => hdisj hij) (fun i hi => hE i)
  rw [← hUnion]
  exact (measure_mono (subset_univ _)).trans hmass

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
