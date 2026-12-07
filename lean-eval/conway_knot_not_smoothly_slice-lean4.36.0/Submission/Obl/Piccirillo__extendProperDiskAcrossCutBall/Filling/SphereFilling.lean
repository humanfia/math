-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/SphereFilling.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.BicollarMap
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarSeparation
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CutBalls
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.SphereContainment
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.TwoFiberBall

/-! Fill a bicollared two-sphere in the open torus shell, with prescribed boundary values. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Function Topology LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

theorem euclidean_homeomorph_interior {A B : Set R3} (e : A ≃ₜ B) (x : A) (hx : x.val ∈ interior A) :
    (e x).val ∈ interior B := by
  let f := Subtype.val ∘ e
  obtain ⟨c,hs,he⟩ := Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel.open_chart
    (IsEmbedding.subtypeVal.comp e.isEmbedding : IsEmbedding f) isOpen_interior ⟨x.val,hx⟩ interior_subset
  have sub : c.target ⊆ B := by
    intro y hy
    let z := c.symm y
    have hza : z ∈ interior A := hs ▸ c.map_target hy
    have hz : c z = y := c.right_inv hy
    rw [← hz,he ⟨z,hza⟩]
    exact (e ⟨z,interior_subset hza⟩).property
  have hm := interior_maximal sub c.open_target (c.map_source (hs.symm ▸ hx))
  rwa [he ⟨x.val,hx⟩] at hm

private theorem mark_filling {B K : Set R3} (hb : IsOpen B) (hf : frontier B = K)
    (hr : interior (closure B) = B) (e : K ≃ₜ CellSphere R3) (d : CellDisk R3 ≃ₜ closure B) :
    ∃ H : CellDisk R3 ≃ₜ closure B, ∀ u : CellSphere R3,
      (H ⟨u.val,sphere_subset_closedBall u.property⟩).val = (e.symm u).val := by
  have hint (x : CellDisk R3) : x.val ∈ interior (CellDisk R3) ↔ (d x).val ∈ interior (closure B) :=
    ⟨euclidean_homeomorph_interior d x,fun h => by simpa using euclidean_homeomorph_interior d.symm (d x) h⟩
  have rim (x : CellDisk R3) : x.val ∈ sphere 0 1 ↔ (d x).val ∈ K := by
    rw [← frontier_closedBall (0 : R3) one_ne_zero,← hf,hb.frontier_eq,frontier,closure_closedBall]
    simp only [mem_sdiff,x.property,(d x).property,true_and]
    exact not_congr ((hint x).trans (by rw [hr]))
  let f (u : CellSphere R3) : K := ⟨(d ⟨u.val,sphere_subset_closedBall u.property⟩).val,
    (rim _).mp u.property⟩
  have fc : Continuous f := (continuous_subtype_val.comp (d.continuous.comp
    (continuous_inclusion sphere_subset_closedBall))).subtype_mk _
  have fi : Injective f := by
    intro u v h
    let i : CellSphere R3 → CellDisk R3 := inclusion sphere_subset_closedBall
    have hd : d (i u) = d (i v) := Subtype.ext (congrArg (fun a : K => a.val) h)
    exact Subtype.ext (congrArg (fun x : CellDisk R3 => x.val) (d.injective hd))
  have fs : Surjective f := by
    intro y
    let z : closure B := ⟨y.val,frontier_subset_closure (hf.symm ▸ y.property)⟩
    let x := d.symm z
    have eq : d x = z := d.apply_symm_apply z
    have hx := (rim x).mpr (show (d x).val ∈ K by rw [eq]; exact y.property)
    exact ⟨⟨x.val,hx⟩,Subtype.ext (congrArg (fun a : closure B => a.val) eq)⟩
  let r := (Equiv.ofBijective f ⟨fi,fs⟩).toHomeomorphOfContinuousClosed fc fc.isClosedMap
  let : Nonempty (CellSphere R3) := (isConnected_sphere Bicollar.rank_euclideanSpace_three
    (0 : R3) zero_le_one).nonempty.to_subtype
  obtain ⟨g,hg⟩ := extend_wall (e.symm.trans r.symm)
  refine ⟨g.trans d,fun u => ?_⟩
  have hx : g ⟨u.val,sphere_subset_closedBall u.property⟩ =
      ⟨(r.symm (e.symm u)).val,sphere_subset_closedBall (r.symm (e.symm u)).property⟩ :=
    Subtype.ext (hg u)
  change (d (g _)).val = _
  rw [hx]
  exact congrArg (fun x : K => x.val) (r.apply_symm_apply (e.symm u))

/-- The bounded side of a bicollared sphere is a closed ball, with any given
parametrization of its boundary sphere. -/
theorem bicollared_sphere_filling {K : Set R3} (e : K ≃ₜ CellSphere R3)
    (c : C(K × ℝ,R3)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : K, c (x,0) = x) :
    ∃ B : Set R3, IsOpen B ∧ IsCompact (closure B) ∧ frontier B = K ∧ interior (closure B) = B ∧
      ∃ H : CellDisk R3 ≃ₜ closure B, ∀ u : CellSphere R3,
        (H ⟨u.val,sphere_subset_closedBall u.property⟩).val = (e.symm u).val := by
  obtain ⟨B,ho,hk,hf,hr⟩ := bounded_bicollar_region e c hc hc0
  obtain ⟨f,hs,hfib,hpre⟩ := Bicollar.sphere_map K B ho hk hf ⟨e⟩ ⟨c,hc,hc0⟩
  obtain ⟨d⟩ := two_fiber_closed_ball f hs hfib
  let C := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (closure B)
  let D := (d.symm.trans (Homeomorph.setCongr hpre)).trans C.symm
  exact ⟨B,ho,hk,hf,hr,mark_filling ho hf hr e D⟩

/-- Actual ball parametrization in the shell between the model wall and a
connected inner obstacle containing the core. -/
theorem shell_sphere_filling {P K : Set R3} (hp : IsPreconnected P) (hcore : core ⊆ P)
    (hK : K ⊆ interior tube \ P) (e : K ≃ₜ CellSphere R3) (c : C(K × ℝ,R3))
    (hc : IsOpenEmbedding c) (hc0 : ∀ x : K, c (x,0) = x) :
    ∃ B : Set R3, IsOpen B ∧ frontier B = K ∧ interior (closure B) = B ∧ closure B ⊆ interior tube \ P ∧
      ∃ H : CellDisk R3 ≃ₜ closure B, ∀ u : CellSphere R3,
        (H ⟨u.val,sphere_subset_closedBall u.property⟩).val = (e.symm u).val := by
  obtain ⟨B,ho,hk,hf,hr,d,hd⟩ := bicollared_sphere_filling e c hc hc0
  exact ⟨B,ho,hf,hr,ball_inside_outer_shell hp hcore ho hk ⟨d.symm⟩ (hf ▸ hK),d,hd⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
