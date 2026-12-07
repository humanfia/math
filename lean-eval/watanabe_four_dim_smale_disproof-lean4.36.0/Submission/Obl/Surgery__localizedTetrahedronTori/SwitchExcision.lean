-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/SwitchExcision.lean.
-- Adapted from LOT o003/x0008, 11ad1df, Submission/Obl/Disk__nontrivialFundamentalGroup/SwitchExcision.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.PermuteChambers
import Submission.Obl.Surgery__localizedTetrahedronTori.DensityTransport
import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeFlux

/-! # Excision using different chart identifications for the two stationary surgeries -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport

open Submission.Lib.TetrahedronIntegral Submission.Lib.TetrahedronLocalization Submission.Lib.TetrahedronTorus
open Set Function Filter Topology MeasureTheory
open Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open scoped ContDiff

noncomputable section

def visits (U : Regions) (i : Fin 4) : Set Total :=
  {z | ∃ j : Fin 4, (parameter z,vertex z j) ∈ U.piece i}

theorem measurable_visits (U : Regions) (i : Fin 4) : MeasurableSet (visits U i) := by
  change MeasurableSet {z : Total | ∃ j : Fin 4, (parameter z,vertex z j) ∈ U.piece i}
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  apply (U.measurable i).preimage
  suffices hc : Continuous (fun z : Total ↦ (parameter z,vertex z j)) from hc.measurable
  unfold parameter vertex
  fun_prop

def missingFirst (U : Regions) := configurations \ visits U 0

def missingSecond (U : Regions) := (configurations ∩ visits U 0) \ visits U 1

def bothStationary (U : Regions) := (configurations ∩ visits U 0) ∩ visits U 1

/-- A missing moving region removes its own base differential. -/
def MovingLocality (A : ThreeForm PolarChart) (U : Regions) : Prop :=
  ∀ (i : Fin 2) (z : PairChart), z.1 ∈ square → z.2.1 ≠ z.2.2 →
    avoids (U.piece (i.natAdd 2)) z → horizontal A i z

theorem both_integral_eq {A : ThreeForm PolarChart} {U : Regions} (hm : MovingLocality A U) :
    (∫ z in bothStationary U, density A z) = ∫ z in allPieces U.piece, density A z := by
  have hmeas := (measurableSet_configurations.inter (measurable_visits U 0)).inter (measurable_visits U 1)
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmeas
    (show allPieces U.piece ⊆ bothStationary U from fun z h ↦ ⟨⟨h.1,h.2 0⟩,h.2 1⟩)
  rintro z ⟨⟨⟨hz,h₀⟩,h₁⟩,hn⟩
  have miss : ∃ i : Fin 2, z ∉ visits U (i.natAdd 2) := by
    by_contra! h
    apply hn
    refine ⟨hz,fun j ↦ ?_⟩
    fin_cases j
    · exact h₀
    · exact h₁
    · exact h 0
    · exact h 1
  obtain ⟨i,hi⟩ := miss
  apply density_zero_of_horizontal A i
  intro e
  have he : (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 :=
    hz.2.ne (show (![0,0,0,1,1,2] e : Fin 4) ≠ ![1,2,3,2,3,3] e by fin_cases e <;> decide)
  exact hm i _ hz.1 he ⟨fun h ↦ hi ⟨_,h⟩,fun h ↦ hi ⟨_,h⟩⟩

theorem integral_decomposition {A : ThreeForm PolarChart} (hA : SymmetricOnSquare A) (U : Regions)
    (hi : IntegrableOn (density A) configurations) (hm : MovingLocality A U) :
    (∫ z in configurations, density A z) = 24 * (∫ z in chamber U.piece 1, density A z) +
      (∫ z in missingFirst U, density A z) + ∫ z in missingSecond U, density A z := by
  have h₀ := integral_inter_add_sdiff (measurable_visits U 0) hi
  have h₁ := integral_inter_add_sdiff (measurable_visits U 1)
    (hi.mono_set (inter_subset_left (s := configurations) (t := visits U 0)))
  change (∫ z in bothStationary U, density A z) + (∫ z in missingSecond U, density A z) = _ at h₁
  rw [both_integral_eq hm,integral_allPieces_symmetric hA U (hi.mono_set (fun _ hz ↦ hz.1))] at h₁
  change (∫ z in configurations ∩ visits U 0, density A z) + (∫ z in missingFirst U, density A z) = _ at h₀
  linarith only [h₀,h₁]

/-- A change of ambient fiber coordinates is needed only on the relevant
surgery complement. The map may be arbitrary on the replaced filling. -/
def changeVertices (f : Base × E → E) (z : Total) : Total :=
  packConfiguration (parameter z) (fun i ↦ f (parameter z,vertex z i))

def changePair (f : Base × E → E) (z : PairChart) : PairChart :=
  (z.1,f (z.1,z.2.1),f (z.1,z.2.2))

theorem change_commutes (f : Base × E → E) (i : Fin 6) :
    changePair f ∘ edgeProjection i = edgeProjection i ∘ changeVertices f := by
  funext z
  simp only [comp_apply,edgeProjection,changeVertices,changePair,parameter_packConfiguration,vertex_packConfiguration]

private theorem vertex_point (i : Fin 4) : Differentiable ℝ (fun z : Total ↦ (parameter z,vertex z i)) := by
  suffices h : ContDiff ℝ ∞ (fun z : Total ↦ (parameter z,vertex z i)) from h.differentiable (by simp)
  unfold vertex parameter
  fun_prop

theorem changeVertices_diff {f : Base × E → E} {z : Total} (h : ∀ i, DifferentiableAt ℝ f (parameter z,vertex z i)) :
    DifferentiableAt ℝ (changeVertices f) z := by
  let F (u : Total) := (parameter u,fun i : Fin 4 ↦ f (parameter u,vertex u i))
  change DifferentiableAt ℝ ((fun d : Base × (Fin 4 → E) ↦ packConfiguration d.1 d.2) ∘ F) z
  apply (smooth_packConfiguration.differentiable (by simp) (F z)).comp z
  dsimp only [F]
  apply DifferentiableAt.prodMk
  · exact (vertex_point 0 z).fst
  · exact differentiableAt_pi.mpr fun i ↦ (h i).comp z (vertex_point i z)

theorem changePair_diff {f : Base × E → E} {w : PairChart}
    (hx : DifferentiableAt ℝ f (w.1,w.2.1)) (hy : DifferentiableAt ℝ f (w.1,w.2.2)) :
    DifferentiableAt ℝ (changePair f) w :=
  differentiableAt_fst.prodMk ((hx.comp w (differentiableAt_fst.prodMk differentiableAt_snd.fst)).prodMk
    (hy.comp w (differentiableAt_fst.prodMk differentiableAt_snd.snd)))

/-- A chart of the common complement, applied diagonally on the four points. -/
structure ComplementChange (A B : ThreeForm PolarChart) (S T : Set Total) where
  map : Base × E → E
  diff : ∀ z ∈ S, ∀ i, DifferentiableAt ℝ map (parameter z,vertex z i)
  image : changeVertices map '' S = T
  injective : InjOn (changeVertices map) S
  orientation : ∀ z ∈ S, 0 ≤ (fderiv ℝ (changeVertices map) z).det
  pair_form : ∀ z ∈ S, ∀ e, interior A (edgeProjection e z) =
    pull (changePair map) (interior B) (edgeProjection e z)

theorem ComplementChange.integral_eq {A B : ThreeForm PolarChart} {S T : Set Total}
    (c : ComplementChange A B S T) (hS : MeasurableSet S) :
    (∫ z in S, density A z) = ∫ z in T, density B z := by
  have hf {z} (hz : z ∈ S) := changeVertices_diff (c.diff z hz)
  rw [← c.image,integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun _ hz ↦ (hf hz).hasFDerivAt.hasFDerivWithinAt) c.injective]
  apply setIntegral_congr_fun hS
  intro z hz
  change density A z = |(fderiv ℝ (changeVertices c.map) z).det| • density B (changeVertices c.map z)
  rw [abs_of_nonneg (c.orientation z hz),smul_eq_mul]
  apply DensityTransport.density_change
  intro e
  have hd : Differentiable ℝ (edgeProjection e) := by
    suffices hs : ContDiff ℝ ∞ (edgeProjection e) from hs.differentiable (by simp)
    unfold edgeProjection parameter vertex
    fun_prop
  have hχ : DifferentiableAt ℝ (changePair c.map) (edgeProjection e z) :=
    changePair_diff (c.diff z hz _) (c.diff z hz _)
  change (interior A (edgeProjection e z)).compContinuousLinearMap _ = _
  rw [c.pair_form z hz e]
  change pull (edgeProjection e) (pull (changePair c.map) (interior B)) z = _
  rw [pull_comp_at _ (hd z) hχ,change_commutes,← pull_comp_at _ (hf hz) (hd _)]
  rfl

theorem switch_integral_excision (A : Bool → Bool → ThreeForm PolarChart) (U : Bool → Bool → Regions)
    (hs : ∀ a b, SymmetricOnSquare (A a b)) (hi : ∀ a b, IntegrableOn (density (A a b)) configurations)
    (hm : ∀ a b, MovingLocality (A a b) (U a b))
    (h₀ : ∀ b, ComplementChange (A true b) (A false b) (missingFirst (U true b)) (missingFirst (U false b)))
    (h₁ : ∀ a, ComplementChange (A a true) (A a false) (missingSecond (U a true)) (missingSecond (U a false))) :
    switchSum (fun a b ↦ ∫ z in configurations, density (A a b) z) =
      24 * switchSum (fun a b ↦ ∫ z in chamber (U a b).piece 1, density (A a b) z) := by
  have first (b) := (h₀ b).integral_eq (measurableSet_configurations.diff (measurable_visits _ _))
  have second (a) := (h₁ a).integral_eq ((measurableSet_configurations.inter (measurable_visits _ _)).diff
    (measurable_visits _ _))
  simp only [switchSum,integral_decomposition (hs _ _) _ (hi _ _) (hm _ _),first,second]
  ring


end
end Submission.Obl.Surgery__localizedTetrahedronTori.SwitchSupport
