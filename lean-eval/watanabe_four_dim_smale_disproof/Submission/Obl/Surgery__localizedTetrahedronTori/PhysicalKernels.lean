import Submission.Obl.Surgery__localizedTetrahedronTori.RawKernel
import Submission.Obl.Surgery__localizedTetrahedronTori.StaticColors
import Submission.Obl.Surgery__localizedTetrahedronTori.MovingColors
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalSurgerySystem

/-! All four raw kernels are situated by the same scaled physical charts
as the six chord primitives. The Boolean is the stationary switch and the
real coordinate is the moving clock. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open PairChoice RawAssembly Set PhysicalSurgerySystem
open Submission.Lib.TetrahedronIntegral
open scoped Manifold ContDiff

noncomputable section
abbrev P := PhysicalPageCoordinates.P
abbrev Time := Bool × ℝ

def moving (K : CoherentDeletions.Motion) : Kernel Time P where
  toLeafRooms := K.coloredRooms
  read := Equiv.refl _
  demand_fixed _ _ _ := rfl
  complete _ := ⟨id,contDiff_id,fun _ _ ↦ rfl⟩
  motion w t := (K.path (w.1,w.2,t.2)).toEquiv
  free x hx := by
    rcases K.colored.exterior x hx with h | h
    · exact Or.inl fun _ _ ↦ h _
    · exact Or.inr h
  keeps c w h t x hx := hx.elim (K.colored.fixed_demand c (w.1,w.2,t.2) h x)
    (K.colored.fixed_outside c (w.1,w.2,t.2) h x)

def static {M : TypeIPush.Model} (L : StaticDeletions.Family M) : Kernel Time P where
  toLeafRooms := L.coloredRooms
  read := L.exterior
  demand_fixed := L.exterior_demand
  complete c := by
    let w := c.bits
    have hw : c.protects w.1 w.2 := by cases c <;> first | rfl | exact Or.inl rfl
    refine ⟨L.extMap w.1 w.2,(L.extMap w.1 w.2).contDiff,?_⟩
    intro x hx
    have h := L.raw_protects c (w.1,w.2,0) hw hx
    exact (L.extMap w.1 w.2).symm_apply_eq.mp h
  motion w t := if t.1 then L.raw (w.1,w.2,0) else Equiv.refl _
  free x hx := by
    by_cases hs : x ∈ L.slab
    · right
      change x ∉ L.body at hx
      rw [L.raw_body] at hx
      obtain ⟨c,h⟩ := not_forall.mp (fun hin ↦ hx ⟨hs,hin⟩)
      exact ⟨c,hs,(lt_of_not_ge h).le⟩
    · refine Or.inl fun w t ↦ ?_
      split_ifs
      · exact L.raw_outside_slab _ hs
      · rfl
  keeps c w hw t x hx := by
    split_ifs
    · rcases hx with h | h
      · exact L.raw_fix c (w.1,w.2,0) hw h.2
      · exact L.raw_protects c (w.1,w.2,0) hw h
    · rfl

variable (S : System)
def localKernel (i : Fin 4) : Kernel Time P :=
  if i.val ≤ 1 then static S.staticFamily else moving S.moving

def placed (i : Fin 4) : Kernel Time E :=
  (localKernel S i).transport (chart S.stationary S.moving S.disk i)

theorem body_eq (i : Fin 4) : (placed S i).body = S.disk.room i := by
  have h : (localKernel S i).body = original S.stationary S.staticFamily S.moving i := by
    unfold localKernel original
    split <;> rfl
  change chart _ _ _ i '' (localKernel S i).body = _
  rw [h,image_body]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
