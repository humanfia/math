import Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPhysicalPair
import Submission.Obl.Surgery__localizedTetrahedronTori.SwitchedDecks
import Submission.Obl.Surgery__localizedTetrahedronTori.SpatialCutoffs

/-! Four disjoint input weights shared by every smooth switched chart.
The finite thickening argument is adapted from the same tree, o003/x0014,
BarePageWeights.lean. Here the chambers are the nonlinear scaled physical
pages for which the six global target primitives have been constructed. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Set Filter Topology Function Metric
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

variable (S : PhysicalSurgerySystem.System)

structure Weights where
  value : Fin 4 → E → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (value i)
  compact : ∀ i, HasCompactSupport (value i)
  one : ∀ i x, x ∈ S.disk.room i → value i =ᶠ[𝓝 x] fun _ ↦ 1
  disjoint : Pairwise (fun i j ↦ Disjoint (tsupport (value i)) (tsupport (value j)))

theorem exists_weights : Nonempty (Weights S) := by
  let J := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  let : Nonempty J := ⟨⟨(0,1),by decide⟩⟩
  have sep (p : J) := (S.disk.rooms_disjoint p.val.1 p.val.2 p.prop).exists_cthickenings
    (S.disk.compact_room p.val.1) (S.disk.compact_room p.val.2).isClosed
  choose r hr hd using sep
  obtain ⟨k,hk⟩ := Finite.exists_min r
  have bump (i : Fin 4) := SpatialCutoffs.localize (S.disk.compact_room i)
    (isOpen_thickening (δ := r k)) (self_subset_thickening (hr k) _)
    (fun _ : E ↦ (1:ℝ)) (fun _ _ ↦ contDiffAt_const)
  choose v hs hv hc hp using bump
  refine ⟨⟨v,hs,hc,hp,?_⟩⟩
  intro i j hij
  let p : J := ⟨(i,j),hij⟩
  exact (hd p).mono ((hv i).trans ((thickening_subset_cthickening ..).trans (cthickening_mono (hk p) _)))
    ((hv j).trans ((thickening_subset_cthickening ..).trans (cthickening_mono (hk p) _)))

namespace Weights
variable {S} (W : Weights S)

theorem on_support {i : Fin 4} {x : E} (hx : x ∈ S.disk.room i) : x ∈ tsupport (W.value i) :=
  subset_closure (fun h ↦ zero_ne_one (h.symm.trans (W.one i x hx).self_of_nhds))

theorem raw_plateau (i k : Fin 4) {x : E} (hx : x ∈ S.disk.room k) :
    W.value i =ᶠ[𝓝 x] fun _ ↦ if i = k then 1 else 0 := by
  by_cases he : i = k
  · subst k; simpa using W.one i x hx
  · simpa only [he,ite_false,Pi.zero_def] using notMem_tsupport_iff_eventuallyEq.mp
      (fun h ↦ disjoint_left.mp (W.disjoint he) h (W.on_support hx))

def valueAt (a b : Bool) (i : Fin 4) := W.value i ∘ input S a b

theorem plateau (a b : Bool) (i k : Fin 4) {x : E} (hx : x ∈ S.disk.room k) :
    W.valueAt a b i =ᶠ[𝓝 ((change S a b).perm x)] fun _ ↦ if i = k then 1 else 0 := by
  by_cases ha : Active a b k
  · exact input_near S ha (fun u hu ↦ W.raw_plateau i k (x := u) hu) hx
  · exact ordinary_tendsto S (ordinary_at_room S ha hx) (W.raw_plateau i k hx)

theorem smooth_valueAt (a b : Bool) (i : Fin 4) : ContDiff ℝ ∞ (W.valueAt a b i) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨x,rfl⟩ := (change S a b).perm.surjective z
  by_cases ha : x ∈ (change S a b).body
  · obtain ⟨j,_,hj⟩ := (active_body S a b x).mp ha
    exact contDiffAt_const.congr_of_eventuallyEq (W.plateau a b i j hj)
  · obtain ⟨d,hd⟩ := input_regular S ha
    exact ((W.smooth i).comp d.contDiff).contDiffAt.congr_of_eventuallyEq (hd.fun_comp (W.value i))

theorem compact_valueAt (a b : Bool) (i : Fin 4) : HasCompactSupport (W.valueAt a b i) := by
  apply HasCompactSupport.of_support_subset_isCompact ((W.compact i).union (change S a b).compact_room)
  intro x hx
  by_cases h : x ∈ (change S a b).room
  · exact Or.inr h
  · apply Or.inl
    apply subset_closure
    change W.value i x ≠ 0
    change W.value i ((change S a b).perm.symm x) ≠ 0 at hx
    rwa [(change S a b).symm_fixed h] at hx

theorem zero_off (a b : Bool) (i : Fin 4) {x : E} (hx : x ∉ tsupport (W.value i)) :
    W.valueAt a b i =ᶠ[𝓝 ((change S a b).perm x)] 0 := by
  by_cases ha : x ∈ (change S a b).body
  · obtain ⟨j,_,hj⟩ := (active_body S a b x).mp ha
    have h : i ≠ j := fun e ↦ hx (e ▸ W.on_support hj)
    simpa only [h,ite_false,Pi.zero_def] using W.plateau a b i j hj
  · exact ordinary_tendsto S ha (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem disjoint_at (a b : Bool) {i j : Fin 4} (h : i ≠ j) :
    Disjoint (tsupport (W.valueAt a b i)) (tsupport (W.valueAt a b j)) := by
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,rfl⟩ := (change S a b).perm.surjective z
  by_cases hx : x ∈ tsupport (W.value i)
  · exact notMem_tsupport_iff_eventuallyEq.mpr (W.zero_off a b j (disjoint_left.mp (W.disjoint h) hx)) hz'
  · exact notMem_tsupport_iff_eventuallyEq.mpr (W.zero_off a b i hx) hz

theorem invariant {g : Equiv.Perm E} {j : Fin 4} (hg : ∀ x ∉ S.disk.room j, g x = x) (i : Fin 4) (x : E) :
    W.value i (g x) = W.value i x := by
  by_cases hx : x ∈ S.disk.room j
  · have hy : g x ∈ S.disk.room j := by
      by_contra h
      have e : g x = x := g.injective (hg (g x) h)
      exact h (e.symm ▸ hx)
    exact (W.raw_plateau i j hy).self_of_nhds.trans (W.raw_plateau i j hx).self_of_nhds.symm
  · rw [hg x hx]

theorem return_eq (a b : Bool) (i j : Fin 4) (hj : 1 < j.val) (x : E) :
    W.valueAt a b i (returnMap S a b j hj x) = W.valueAt a b i x := by
  simp only [valueAt,comp_apply,return_input]
  exact W.invariant (g := (Selection.deck S j).toEquiv) (fun _ h ↦ PhysicalDecks.fixed S hj h) i _

end Weights
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
