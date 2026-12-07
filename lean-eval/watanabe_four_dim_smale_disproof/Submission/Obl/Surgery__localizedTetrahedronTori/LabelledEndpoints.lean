-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/LabelledEndpoints.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.LabelledSites
import Submission.Obl.Surgery__localizedTetrahedronTori.SmoothPhysicalPair
import Submission.Obl.Surgery__localizedTetrahedronTori.VertexDirections

/-! On a labelled pair of rooms the companion's two flags are locally
constant. The spatial output can consequently be read from the prescribed
one-vertex motion on a neighborhood, including at a boundary point. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.LabelledEndpoints

open PhysicalSurgerySystem PhysicalKernels LabelledSites VertexFlags Set Filter Topology Function
open Submission.Lib.SurgeryVertex Submission.Lib.TetrahedronIntegral
open scoped ContDiff Manifold

noncomputable section

abbrev placement (S : System) (i : Fin 4) := chart S.stationary S.moving S.disk i

def slot (S : System) (a b : Bool) (i : Fin 4) : Page ≃ₘ[ℝ] E :=
  (placement S i).trans (gauge S a b i).map

private theorem partner {S : System} (F : Selection S) (a b : Bool) (i : Fin 4) (l : Leaf)
    {v : E} (hv : v ∈ neighbor S i (color l)) :
    F.observed a b i =ᶠ[𝓝 ((change S a b).perm v)] fun _ ↦ l.bits := by
  let c := color l
  have h (w : E) (hw : w ∈ neighbor S i c) := F.neighbor_germ S i c hw
  rw [← bits l]
  by_cases ha : Active a b (opposite i c)
  · exact input_near S ha h hv
  · exact ordinary_tendsto S (ordinary_at_room S ha hv) (h v hv)

private theorem controls_value {S : System} (F : Selection S) (a b : Bool) (i : Fin 4) (l : Leaf)
    (p : Page) {x y : E} (hx : seen S a b i x = placement S i p)
    (hy : F.observed a b i y = l.bits) :
    F.control a b i (x,y) =
      (1-(1-(F.flags i).mark (placement S i p))*(1-l.bits.1),
       1-(1-(F.flags i).peg (placement S i p))*(1-l.bits.2)) := by
  have hm := congrArg Prod.fst hy
  have hp := congrArg Prod.snd hy
  change (F.flags i).mark (seen S a b i y) = l.bits.1 at hm
  change (F.flags i).peg (seen S a b i y) = l.bits.2 at hp
  simp only [Selection.control,PairChoice.Flags.controls,PairChoice.eitherFlag,hx,hm,hp]

variable (P : Stationary) (M : Moving)
variable (F : Selection (VertexSystem.system P M))

def endpoint (a b : Bool) (i : Fin 4) (l : Leaf) (q : Clocks) (p : Page) : Page :=
  (p.1, if hi : i.val ≤ 1 then
    P.position (VertexFlags.stationary F i hi) (switchOn a b i) p l
  else M.position (VertexFlags.moving F i (Nat.lt_of_not_ge hi)) (localTime i q) p l)

private theorem output_value (a b : Bool) (i : Fin 4) (l : Leaf) (q : Clocks)
    (p : Page) {x y : E} (hroom : ∀ j ≠ i, input (VertexSystem.system P M) a b x ∉ (VertexSystem.system P M).disk.room j)
    (hs : readSite (VertexSystem.system P M) a b i (input (VertexSystem.system P M) a b x) = placement (VertexSystem.system P M) i p)
    (hn : F.observed a b i y = l.bits) (hp : p.1 ≤ 4/3) :
    F.output a b (q,x,y) = placement (VertexSystem.system P M) i (endpoint P M F a b i l q p) := by
  rw [F.isolated_output hroom]
  let e := placement (VertexSystem.system P M) i
  by_cases hi : i.val ≤ 1
  · simp only [endpoint,dif_pos hi]
    by_cases ha : Active a b i
    · have ht := (switchOn_iff a b i).mpr ha
      have hread : seen (VertexSystem.system P M) a b i x = e p := by simpa only [readSite,if_pos ha,seen,comp_apply,e] using hs
      have hctrl : F.control a b i (x,y) = (VertexFlags.stationary F i hi).controls p l :=
        controls_value F a b i l p hread hn
      rw [times,ht,active_motion (VertexSystem.system P M) hi,hctrl]
      change staticAmbient (VertexSystem.system P M) i _ (seen (VertexSystem.system P M) a b i x) = _
      rw [hread]
      change e ((VertexSystem.system P M).staticFamily.extDir true _ _ (e.symm (e p))) = _
      rw [e.symm_apply_apply]
      apply congrArg e
      apply Prod.ext
      · rfl
      · exact VertexSystem.stationary_position P _ hp l true
    · have ht : switchOn a b i = false := Bool.eq_false_iff.mpr (fun h ↦ ha ((switchOn_iff a b i).mp h))
      rw [times,ht,inactive_motion (VertexSystem.system P M) hi]
      simpa only [readSite,if_neg ha,Equiv.refl_apply,Stationary.position,Bool.false_eq_true,ite_false,Prod.eta] using hs
  · have hm := Nat.lt_of_not_ge hi
    have ha : ¬Active a b i := fun h ↦ hi (active_le h)
    have hin : input (VertexSystem.system P M) a b x = e p := by simpa only [readSite,if_neg ha,Equiv.refl_apply,e] using hs
    have hread : seen (VertexSystem.system P M) a b i x = e p := (moving_read (VertexSystem.system P M) hm _).trans hin
    have hc : F.control a b i (x,y) = (VertexFlags.moving F i hm).controls p l :=
      controls_value F a b i l p hread hn
    simp only [endpoint,dif_neg hi]
    rw [times,moving_motion (VertexSystem.system P M) hm,hc,hin]
    change e ((VertexSystem.system P M).moving.path _ (e.symm (e p))) = _
    rw [e.symm_apply_apply]
    apply congrArg e
    exact Prod.ext rfl (VertexSystem.moving_position M _ p l _)

/-- A single smooth germ for the endpoint on the entire paired site. -/
theorem output_germ {X : Type*} [TopologicalSpace X] (a b : Bool) (i j : Fin 4) (l : Leaf)
    (hj : opposite i (color l) = j) (q : X → Clocks) (p t : X → Page) (z : X)
    (cp : ContinuousAt p z) (ct : ContinuousAt t z)
    (hp : placement (VertexSystem.system P M) i (p z) ∈ (VertexSystem.system P M).disk.room i) (hh : (p z).1 < 4/3)
    (ht : placement (VertexSystem.system P M) j (t z) ∈ (VertexSystem.system P M).disk.room j) :
    (fun u ↦ F.output a b (q u,slot (VertexSystem.system P M) a b i (p u),slot (VertexSystem.system P M) a b j (t u))) =ᶠ[𝓝 z]
      (fun u ↦ placement (VertexSystem.system P M) i (endpoint P M F a b i l (q u) (p u))) := by
  obtain ⟨h₁,e₁⟩ := preimage_point (VertexSystem.system P M) a b i hp
  obtain ⟨h₂,e₂⟩ := preimage_point (VertexSystem.system P M) a b j ht
  have c₁ := (slot (VertexSystem.system P M) a b i).continuous.continuousAt.comp cp
  have c₂ := (slot (VertexSystem.system P M) a b j).continuous.continuousAt.comp ct
  change slot (VertexSystem.system P M) a b i (p z) = _ at e₁
  change slot (VertexSystem.system P M) a b j (t z) = _ at e₂
  have hnear := isolated_near (VertexSystem.system P M) (a := a) (b := b) h₁
  have hread := (gauge (VertexSystem.system P M) a b i).germ _ h₁
  have hn : _ ∈ neighbor (VertexSystem.system P M) i (color l) := (show _ ∈ (VertexSystem.system P M).disk.room j from h₂)
    |> (fun h ↦ by simpa only [neighbor,hj] using h)
  have hbits := partner F a b i l hn
  rw [← e₁] at hnear hread
  rw [← e₂] at hbits
  have cheight := (continuous_fst.continuousAt.comp cp).eventually_lt continuousAt_const hh
  filter_upwards [c₁ hnear,hread.comp_tendsto c₁,hbits.comp_tendsto c₂,cheight] with u hu hr hb height
  apply output_value P M F a b i l (q u) (p u) hu _ hb height.le
  exact hr.trans ((gauge (VertexSystem.system P M) a b i).map.symm_apply_apply _)

end
end Submission.Obl.Surgery__localizedTetrahedronTori.LabelledEndpoints
