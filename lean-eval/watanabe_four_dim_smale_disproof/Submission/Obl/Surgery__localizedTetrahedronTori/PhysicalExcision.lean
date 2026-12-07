-- Adapted from LOT o068/x0161, 64994e8, Submission/Obl/Surgery__framedTorusMomentProduct/PhysicalExcision.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalLocality
import Submission.Obl.Surgery__localizedTetrahedronTori.RegionTransport

/-! The four full physical graph integrals have precisely twenty-four
copies of their switched labelled chamber after the stationary
complements cancel and the missing moving-clock components vanish. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
open Set Filter Topology Function MeasureTheory SwitchSupport
open Submission.Lib TetrahedronIntegral TetrahedronTorus TetrahedronLocalization
open scoped ContDiff Manifold
noncomputable section

variable {S : PhysicalSurgerySystem.System}

private theorem related {a b c d : Bool} {e : Equiv.Perm E}
    (undo : ∀ x, e ((change S a b).perm x) = (change S c d).perm x) :
    RegionTransport.Relates e (regions S a b) (regions S c d) := by
  intro q x i
  rw [mem_piece,mem_piece,input_undo S undo]

private theorem outside_visit {a b : Bool} {i : Fin 4} {z : Total}
    (h : z ∉ visits (regions S a b) i) (j : Fin 4) : vertex z j ∉ roomAt S a b i :=
  fun hj ↦ h ⟨j,trivial,hj⟩

private theorem avoids_edge {a b : Bool} {i : Fin 4} {z : Total}
    (h : z ∉ visits (regions S a b) i) (e : Fin 6) :
    (edgeProjection e z).2.1 ∉ roomAt S a b i ∧ (edgeProjection e z).2.2 ∉ roomAt S a b i :=
  ⟨outside_visit h _,outside_visit h _⟩

private theorem distinct_edge {z : Total} (h : z ∈ configurations) (e : Fin 6) :
    (edgeProjection e z).2.1 ≠ (edgeProjection e z).2.2 :=
  h.2.ne (show (![0,0,0,1,1,2] e : Fin 4) ≠ ![1,2,3,2,3,3] e by fin_cases e <;> decide)

namespace Selection
variable (F : Selection S) (W : Weights S)

def first_complement (b : Bool) : ComplementChange (F.installed W true b) (F.installed W false b)
    (missingFirst (regions S true b)) (missingFirst (regions S false b)) := by
  apply RegionTransport.complement (first S true).perm.symm
    (RegionTransport.missing_first (related (undo_first S b))) _ _
  · intro z hz i
    exact first_germ S b (outside_visit hz.2 i)
  · intro z hz j
    obtain ⟨mx,my⟩ := avoids_edge hz.2 j
    obtain ⟨u,hu,_⟩ := first_germ S b mx
    obtain ⟨v,hv,_⟩ := first_germ S b my
    exact F.static_trace W (first S true).perm.symm (undo_first S b)
      (fun q k hk ↦ by simp only [times,switchOn,hk,ite_false])
      (distinct_edge hz.1 j) (mt (mem_roomAt S true b 0 _).mpr mx)
      (mt (mem_roomAt S true b 0 _).mpr my) hu hv

def second_complement (a : Bool) : ComplementChange (F.installed W a true) (F.installed W a false)
    (missingSecond (regions S a true)) (missingSecond (regions S a false)) := by
  apply RegionTransport.complement (second S true).perm.symm
    (RegionTransport.missing_second (related (undo_second S a))) _ _
  · intro z hz i
    exact second_germ S a (outside_visit hz.2 i)
  · intro z hz j
    obtain ⟨mx,my⟩ := avoids_edge hz.2 j
    obtain ⟨u,hu,_⟩ := second_germ S a mx
    obtain ⟨v,hv,_⟩ := second_germ S a my
    exact F.static_trace W (second S true).perm.symm (undo_second S a)
      (fun q k hk ↦ by simp only [times,switchOn,hk,ite_false])
      (distinct_edge hz.1.1 j) (mt (mem_roomAt S a true 1 _).mpr mx)
      (mt (mem_roomAt S a true 1 _).mpr my) hu hv

theorem moving_locality (a b : Bool) : MovingLocality (F.installed W a b) (regions S a b) := by
  intro i z _ hz avoid v j hj
  have hx := mt (mem_piece S a b (i.natAdd 2) z.1 z.2.1).mpr avoid.1
  have hy := mt (mem_piece S a b (i.natAdd 2) z.1 z.2.2).mpr avoid.2
  rw [F.moving_trace W a b i hz hx hy]
  change interior (F.installed W a b) (forgetClock i z)
    (fun k ↦ fderiv ℝ (forgetClock i) z (v k)) = 0
  apply ContinuousAlternatingMap.map_coord_zero (i := j)
  rw [(forgetClock i).fderiv,hj]
  fin_cases i <;> rfl

theorem excision :
    switchSum (fun a b ↦ ∫ z in configurations, density (F.installed W a b) z) =
      24 * switchSum (fun a b ↦ ∫ z in chamber (regions S a b).piece 1, density (F.installed W a b) z) :=
  switch_integral_excision (F.installed W) (regions S)
    (fun a b _ _ h ↦ F.installed_symmetric W a b h) (F.installed_integrable W) (F.moving_locality W)
    (F.first_complement W) (F.second_complement W)

end Selection
end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalKernels
