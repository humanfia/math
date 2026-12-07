-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/PhysicalLocality.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.InstalledForm
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalRegions

/-! Local pullback identities on pairs missing a surgery room.
They simultaneously compare all clock components and the derivative
of the twelve-term correction. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Set Filter Topology Function
open Submission.Lib TetrahedronIntegral
open Submission.Obl.Configuration__existsClutchingPropagator (pull_eq_of_value)
open scoped ContDiff Manifold
noncomputable section

variable {S : PhysicalSurgerySystem.System}
namespace Selection
variable (F : Selection S) (W : Weights S)

private theorem same_except {a b c d : Bool} {i : Fin 4} {z v : Source}
    (hx : input S a b z.2.1 ∉ S.disk.room i) (hy : input S a b z.2.2 ∉ S.disk.room i)
    (ex : input S a b z.2.1 = input S c d v.2.1) (ey : input S a b z.2.2 = input S c d v.2.2)
    (ht : ∀ j ≠ i, times a b z.1 j = times c d v.1 j) :
    F.physicalPair a b z = F.physicalPair c d v := by
  have he : times a b z.1 = Function.update (times c d v.1) i (times a b z.1 i) := by
    funext j
    by_cases h : j = i
    · subst j; rw [Function.update_self]
    · rw [Function.update_of_ne h,ht j h]
  rw [← F.room_eq i] at hx hy
  change F.rawSystem.pair (times a b z.1) (input S a b z.2.1,input S a b z.2.2) =
    F.rawSystem.pair (times c d v.1) (input S c d v.2.1,input S c d v.2.2)
  rw [he,F.rawSystem.avoids _ _ hx hy,ex,ey]

private theorem full_trace {a b c d : Bool} {i : Fin 4} {z : Source} {g : Source → Source}
    (hg : ContDiff ℝ ∞ g) (hz : z.2.1 ≠ z.2.2) (hv : (g z).2.1 ≠ (g z).2.2)
    (hx : input S a b z.2.1 ∉ S.disk.room i) (hy : input S a b z.2.2 ∉ S.disk.room i)
    (ex : ∀ᶠ u in 𝓝 z, input S a b u.2.1 = input S c d (g u).2.1)
    (ey : ∀ᶠ u in 𝓝 z, input S a b u.2.2 = input S c d (g u).2.2)
    (ht : ∀ u : Source, ∀ j ≠ i, times a b u.1 j = times c d (g u).1 j) :
    interior (F.installed W a b) z = pull g (interior (F.installed W c d)) z := by
  have px : Continuous (fun v : Source ↦ v.2.1) := continuous_fst.comp continuous_snd
  have py : Continuous (fun v : Source ↦ v.2.2) := continuous_snd.comp continuous_snd
  have hw (l : LinkedSpines.Leaf) : W.coefficient a b l ∘ id =ᶠ[𝓝 z] W.coefficient c d l ∘ g := by
    filter_upwards [ex,ey] with u ex ey
    simp only [comp_apply,id_eq,Weights.coefficient,Weights.valueAt,ex,ey]
  have he : F.physicalPair a b ∘ id =ᶠ[𝓝 z] F.physicalPair c d ∘ g := by
    filter_upwards [ex,ey,px.continuousAt.eventually (input_misses S hx),
      py.continuousAt.eventually (input_misses S hy)] with u ex ey mx my
    exact F.same_except mx my ex ey (ht u)
  have h := F.pairForm_natural W a b c d contDiff_id hg hw he
  rw [F.installed_interior W a b hz,pull_eq_of_value g (F.installed_interior W c d hv)]
  refine Eq.trans ?_ h
  simp only [pull,id_eq,fderiv_id]
  rfl

/-- The exterior switch map can have two different ambient completions
at the two endpoints, even for one edge. -/
theorem static_trace {a b c d : Bool} {i : Fin 4} (e : Equiv.Perm E)
    (undo : ∀ x, e ((change S a b).perm x) = (change S c d).perm x)
    (ht : ∀ q : Clocks, ∀ j ≠ i, times a b q j = times c d q j)
    {z : Source} (hz : z.2.1 ≠ z.2.2) (hx : input S a b z.2.1 ∉ S.disk.room i)
    (hy : input S a b z.2.2 ∉ S.disk.room i)
    {u v : E ≃ₘ[ℝ] E} (hu : e =ᶠ[𝓝 z.2.1] u) (hv : e =ᶠ[𝓝 z.2.2] v) :
    interior (F.installed W a b) z = pull (fun w : Source ↦ (w.1,e w.2.1,e w.2.2))
      (interior (F.installed W c d)) z := by
  let g (w : Source) : Source := (w.1,u w.2.1,v w.2.2)
  have px : Continuous (fun w : Source ↦ w.2.1) := continuous_fst.comp continuous_snd
  have py : Continuous (fun w : Source ↦ w.2.2) := continuous_snd.comp continuous_snd
  have eg : (fun w : Source ↦ (w.1,e w.2.1,e w.2.2)) =ᶠ[𝓝 z] g := by
    filter_upwards [hu.comp_tendsto px.continuousAt,hv.comp_tendsto py.continuousAt] with w ex ey
    exact congrArg₂ (fun x y ↦ (w.1,x,y)) ex ey
  rw [PairMapPolar.map_germ eg]
  apply F.full_trace W (i := i)
    (contDiff_fst.prodMk ((u.contDiff.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (v.contDiff.comp (contDiff_snd.comp contDiff_snd)))) hz _ hx hy _ _ (fun w ↦ ht w.1)
  · change u z.2.1 ≠ v z.2.2
    rw [← hu.self_of_nhds,← hv.self_of_nhds]
    exact e.injective.ne hz
  · filter_upwards [hu.comp_tendsto px.continuousAt] with w h
    change input S a b w.2.1 = input S c d (u w.2.1)
    simp only [comp_apply] at h
    rw [← h,input_undo S undo]
  · filter_upwards [hv.comp_tendsto py.continuousAt] with w h
    change input S a b w.2.2 = input S c d (v w.2.2)
    simp only [comp_apply] at h
    rw [← h,input_undo S undo]

end Selection

def forgetClock (i : Fin 2) : Source →L[ℝ] Source :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z ↦ (if i = 0 then (0,z.1.2) else (z.1.1,0),z.2)
    map_add' := by intro x y; by_cases h : i = 0 <;> simp [h]
    map_smul' := by intro r x; by_cases h : i = 0 <;> simp [h] }

namespace Selection

theorem moving_trace (F : Selection S) (W : Weights S) (a b : Bool) (i : Fin 2)
    {z : Source} (hz : z.2.1 ≠ z.2.2) (hx : input S a b z.2.1 ∉ S.disk.room (i.natAdd 2))
    (hy : input S a b z.2.2 ∉ S.disk.room (i.natAdd 2)) :
    interior (F.installed W a b) z = pull (forgetClock i) (interior (F.installed W a b)) z := by
  apply F.full_trace W (forgetClock i).contDiff hz hz hx hy (.of_forall (fun _ ↦ rfl)) (.of_forall (fun _ ↦ rfl))
  intro u j hj
  fin_cases i <;> fin_cases j <;> first | rfl | exact (hj rfl).elim

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
