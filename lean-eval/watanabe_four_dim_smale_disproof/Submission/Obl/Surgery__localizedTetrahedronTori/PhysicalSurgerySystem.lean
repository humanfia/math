import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPageCoordinates
import Submission.Obl.Surgery__localizedTetrahedronTori.StaticPairs
import Submission.Obl.Surgery__localizedTetrahedronTori.DiskPages

/-! A single system of smooth global four-disk coordinates for the two
stationary commutator surgeries and the two suspended point-pushes.
The entire physical bodies, as well as arbitrarily chosen compact
tracks, use the same scale as the six meridian primitives. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalSurgerySystem

open Submission.Lib.TetrahedronIntegral Set Metric PageRadial DrilledPages PageHeights
open SixSpatialEdges PhysicalPageCoordinates StaticDeletions DiskPages
open scoped ContDiff Manifold

noncomputable section

variable (M : TypeIPush.Model) (L : Family M) (K : CoherentDeletions.Motion)

def radius (i : Fin 4) := if i.val ≤ 1 then M.R else K.R
def radii (i : Fin 4) := if i.val ≤ 1 then ![M.r,M.r/2,M.r] else movingRadii K i

theorem positive (i : Fin 4) (j : Fin 3) : 0 < radii M K i j := by
  unfold radii
  split
  · fin_cases j <;> simp <;> linarith [M.positive]
  · exact radii_pos K i j

def original (i : Fin 4) : Set P := if i.val ≤ 1 then L.body else K.body
def track (i : Fin 4) : Set P := if i.val ≤ 1 then L.carrier else K.carrier

theorem compact_track (i : Fin 4) : IsCompact (track M L K i) := by
  unfold track
  split
  · exact L.compact_carrier
  · exact K.carrier_compact

private def leftCenter : TypeIPush.V := WithLp.toLp 2 (-1,0)
private def rightCenter : TypeIPush.V := WithLp.toLp 2 (1,0)

private theorem centers_static {i : Fin 4} (hi : i.val ≤ 1) :
    physical i = ![coordinates (0,leftCenter),coordinates (0,0),coordinates (0,rightCenter)] := by
  fin_cases i <;> first | (funext j; fin_cases j <;> ext k <;> fin_cases k <;> rfl) | (norm_num at hi)

theorem membership (i : Fin 4) (z : P) :
    coordinates z ∈ body i (radius M K) (radii M K) ↔ z ∈ original M L K i := by
  by_cases hi : i.val ≤ 1
  · have hz : coordinates z 3 = z.1 := rfl
    have h₁ : leftCenter.fst = -1 := rfl
    have h₂ : rightCenter.fst = 1 := rfl
    have he : (leaf i 0).1 = true ∧ (leaf i 1).1 = false ∧ (leaf i 2).1 = true := by
      fin_cases i <;> first | decide | (norm_num at hi)
    simp only [body,piece,mem_ofPred_eq,hz,keep_norm,ite_false,Bool.false_eq_true,forall_const,
      Fin.forall_fin_succ,Fin.forall_fin_zero,and_true,radius,radii,original,hi,ite_true,
      Family.body,mem_prod,TypeIPush.Model.region,centers_static hi,
      Matrix.cons_val_zero,Matrix.cons_val_succ,keep_sub_norm,
      Fin.succ_zero_eq_one,he.1,he.2.1,h₁,h₂,sub_zero]
    change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
    norm_num [he.2.2]
    tauto
  · have h2 : i = 2 ∨ i = 3 := by fin_cases i <;> norm_num at *
    simpa only [body,radius,radii,original,hi,ite_false] using moving_body K h2 z

/-- The radius at a single page is selected before applying the nonlinear
ambient chart. -/
def chart (D : Placement (radius M K) (radii M K)) (i : Fin 4) : P ≃ₘ[ℝ] E :=
  coordinates.toDiffeomorph.trans (D.chart i)

theorem image_body (D : Placement (radius M K) (radii M K)) (i : Fin 4) :
    chart M K D i '' original M L K i = D.room i := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨coordinates p,(membership M L K i p).mpr hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨z,rfl⟩ := coordinates.surjective p
    exact ⟨z,(membership M L K i z).mp hp,rfl⟩

structure System where
  stationary : TypeIPush.Model
  staticFamily : Family stationary
  moving : CoherentDeletions.Motion
  disk : Placement (radius stationary moving) (radii stationary moving)
  collar : ∀ i x, x ∈ track stationary staticFamily moving i → ‖chart stationary moving disk i x‖ < 1/2

theorem exists_system : Nonempty System := by
  obtain ⟨M,⟨L⟩⟩ := exists_family
  obtain ⟨K⟩ := CoherentDeletions.exists_motion
  obtain ⟨D,hD⟩ := exists_with (radius M K) (radii M K) (positive M K)
    (fun i ↦ coordinates '' track M L K i) (fun i ↦ (compact_track M L K i).image coordinates.continuous)
  exact ⟨⟨M,L,K,D,fun i x hx ↦ hD i (coordinates x) ⟨x,hx,rfl⟩⟩⟩

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalSurgerySystem
