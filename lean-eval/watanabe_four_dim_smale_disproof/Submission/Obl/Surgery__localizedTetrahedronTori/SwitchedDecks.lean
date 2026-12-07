import Submission.Obl.Surgery__localizedTetrahedronTori.RoomCompletion
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalDecks

/-! The physical deck diffeomorphisms of each actual switched chart.
The full jump coordinate and a disk-supported smooth completion give
literally the same conjugate of the endpoint. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly PhysicalSurgerySystem Set Filter Topology Function
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff
noncomputable section

variable (S : PhysicalSurgerySystem.System)

def nearMoving (a b : Bool) (i : Fin 4) (hi : 1 < i.val) :=
  (completed_room S a b i hi).some

def returnMap (a b : Bool) (i : Fin 4) (hi : 1 < i.val) : E ≃ₘ[ℝ] E :=
  let d := (nearMoving S a b i hi).diffeo
  (d.symm.trans (Selection.deck S i)).trans d

theorem return_conj (a b : Bool) (i : Fin 4) (hi : 1 < i.val) (x : E) :
    returnMap S a b i hi ((change S a b).perm x) = (change S a b).perm (Selection.deck S i x) := by
  let C := nearMoving S a b i hi
  let G := (change S a b).perm
  have d := Submission.Lib.StaticSurgeryCoordinates.conjugate_eq (Selection.deck S i).toEquiv G C.diffeo.toEquiv
    (P := S.disk.room i) (fun y hy ↦ PhysicalDecks.fixed S hi hy) (fun y hy ↦ (C.agree y hy).self_of_nhds)
  have h := DFunLike.congr_fun d.symm (G x)
  change C.diffeo (Selection.deck S i (C.diffeo.symm (G x))) = G (Selection.deck S i (G.symm (G x))) at h
  rw [Equiv.symm_apply_apply] at h
  exact h

theorem return_input (a b : Bool) (i : Fin 4) (hi : 1 < i.val) (x : E) :
    input S a b (returnMap S a b i hi x) = Selection.deck S i (input S a b x) := by
  obtain ⟨z,rfl⟩ := (change S a b).perm.surjective x
  rw [return_conj,input,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

theorem return_commute (a b : Bool) :
    Function.Commute (returnMap S a b 2 (by decide)) (returnMap S a b 3 (by decide)) := by
  intro z
  apply (input S a b).injective
  simp only [return_input]
  exact PhysicalDecks.commute S _

theorem nearMoving_fixed (a b : Bool) (i : Fin 4) (hi : 1 < i.val) {x : E} (hx : 1/2 ≤ ‖x‖) :
    (nearMoving S a b i hi).diffeo x = x :=
  (nearMoving S a b i hi).fixed (fun h ↦ (not_lt_of_ge hx) (change_bounded S a b h))

private def supportedIsotopy {g : E ≃ₘ[ℝ] E} (H : MonodromyIsotopy g) (d : E ≃ₘ[ℝ] E)
    (hf : ∀ y, 1/2 ≤ ‖y‖ → d y = y) : MonodromyIsotopy ((d.symm.trans g).trans d) := by
  refine ⟨conjugate d H.path,smooth_conjugate d H.smooth,?_,?_,?_,?_⟩
  · exact smooth_conjugate d (f := fun t ↦ (H.path t).symm) H.smooth_inv
  · ext1 x
    change d (H.path 0 (d.symm x)) = x
    rw [H.start]
    exact d.apply_symm_apply _
  · change (d.symm.trans (H.path 1)).trans d = _
    rw [H.finish]
  · obtain ⟨r,hr,h⟩ := H.collar
    refine ⟨max r (1/2),max_lt hr (by norm_num),?_⟩
    intro t ht x hx
    have hd := hf x ((le_max_right ..).trans hx.le)
    change d (H.path t (d.symm x)) = x
    have inv : d.symm x = x := d.symm_apply_eq.mpr hd.symm
    exact (congrArg (fun u ↦ d (H.path t u)) inv).trans ((congrArg d (h t ht x ((le_max_left ..).trans_lt hx))).trans hd)

def returnIsotopy (a b : Bool) (i : Fin 4) (hi : 1 < i.val) : MonodromyIsotopy (returnMap S a b i hi) :=
  supportedIsotopy (PhysicalDecks.isotopy S i hi) (nearMoving S a b i hi).diffeo
    (fun _ hx ↦ nearMoving_fixed S a b i hi hx)

theorem horizontal_times (a b : Bool) (s t : ℝ) :
    times a b (s,t) = Function.update (times a b (0,t)) 2 (false,s) := by
  funext i; fin_cases i <;> simp [times,localTime,switchOn,Function.update]

theorem vertical_times (a b : Bool) (s t : ℝ) :
    times a b (s,t) = Function.update (times a b (s,0)) 3 (false,t) := by
  funext i
  fin_cases i <;> simp [times,localTime,switchOn,Function.update]

namespace Selection
variable {S} (F : Selection S)

theorem physical_horizontal (a b : Bool) (t : ℝ) (x y : E) :
    F.physicalPair a b ((1,t),x,y) =
      F.physicalPair a b ((0,t),returnMap S a b 2 (by decide) x,returnMap S a b 2 (by decide) y) := by
  rw [physical_eq,physical_eq]
  simp only [Prod.map_apply,return_input]
  conv_lhs => rw [horizontal_times]
  conv_rhs => rw [horizontal_times]
  exact F.moving_seam _ 2 (by decide) false _

theorem physical_vertical (a b : Bool) (s : ℝ) (x y : E) :
    F.physicalPair a b ((s,1),x,y) =
      F.physicalPair a b ((s,0),returnMap S a b 3 (by decide) x,returnMap S a b 3 (by decide) y) := by
  rw [physical_eq,physical_eq]
  simp only [Prod.map_apply,return_input]
  conv_lhs => rw [vertical_times]
  conv_rhs => rw [vertical_times]
  exact F.moving_seam _ 3 (by decide) false _

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
