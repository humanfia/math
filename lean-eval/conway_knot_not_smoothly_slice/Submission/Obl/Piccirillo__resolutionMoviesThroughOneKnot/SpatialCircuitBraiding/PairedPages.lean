-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/PairedPages.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/PairedPages.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.CircuitCompression
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.PageTransport

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open Lib.DiskMeridians Lib.ClosedBraidTrace Lib.RibbonBoundary
open scoped unitInterval

noncomputable section

/-- A disjoint family of actual oriented spatial loops, each having an
increasing clock for the polar angle about the same axis. -/
structure ClockedLink (ι : Type*) where
  curve : ι → C(ℝ,R3)
  per : ∀ i, Periodic (curve i) 1
  simple : ∀ i j s t, curve i s = curve j t → i = j ∧ ∃ k : ℤ, s = t+k
  away : ∀ i t, planar (curve i t) ≠ 0
  clocks : ∀ i, ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ s, a (s+1) = a s+k) ∧
    ∀ s, phaseCircle (a s) = longitude (planar (curve i s))

def ClockedLink.points {ι : Type*} (L : ClockedLink ι) (t : ℝ) : Set ℂ :=
  {z | ∃ i r, longitude (planar (L.curve i r)) = phaseCircle t ∧ fiber (L.curve i r) = z}

/-- Restrict a function of unwrapped angular time to one full turn. -/
def oneTurn {X : Type*} [TopologicalSpace X] (F : C(ℝ,X)) (per : Periodic F 1) : Path (F 0) (F 0) where
  toFun t := F (t:ℝ)
  continuous_toFun := F.continuous.comp continuous_subtype_val
  source' := rfl
  target' := by simpa using per 0

/-- The entire periodic configuration and its oriented comparison with the
source. The scale is specified separately so that several readings can share it. -/
structure PeriodicReading {ι : Type*} (L : ClockedLink ι) (ε : ℝ) (n : ℕ) where
  pages : C(ℝ,Conf n)
  period : Periodic pages 1
  exact_points : ∀ t, ((pages t).val : Set ℂ) = (fun z => ε • z) '' L.points t
  disk : ∀ t, ∀ z ∈ ((pages t).val : Set ℂ), ‖z‖ < 1
  oriented : LinkIsotopic (fun i => ⇑(L.curve i)) (component (oneTurn pages period))

theorem periodic_reading {ι : Type*} [Fintype ι] (L : ClockedLink ι) (ε : ℝ) (H : TopAmbientIsotopy)
    (comp : ∀ i s,
      longitude (planar (H.H 1 (L.curve i s))) = longitude (planar (L.curve i s)) ∧ planar (H.H 1 (L.curve i s)) ≠ 0 ∧
      fiber (H.H 1 (L.curve i s)) = ε • fiber (L.curve i s) ∧ ‖fiber (H.H 1 (L.curve i s))‖ < 1) :
    ∃ n, Nonempty (PeriodicReading L ε n) := by
  obtain ⟨n,K,p,hd,iso,exactPage⟩ := circuit_pages_at_scale L.curve L.per L.simple L.clocks ε H comp
  let F : C(ℝ,Conf n) := (onCircle p).comp ⟨phaseCircle,phaseCircle_continuous⟩
  have per : Periodic F 1 := fun t => congrArg (onCircle p) (phaseCircle_eq.mpr ⟨1,by norm_num⟩)
  have atI (t : I) : F t = p t := onCircle_apply p t
  have entry (t : ℝ) : ∃ u : I, phaseCircle u = phaseCircle t ∧ F t = p u := by
    obtain ⟨u,eq⟩ := phaseCircle_surjective (phaseCircle t)
    exact ⟨u,eq,(congrArg (onCircle p) eq.symm).trans (atI u)⟩
  refine ⟨n,⟨⟨F,per,fun t => ?_,fun t z hz => ?_,iso.trans ?_⟩⟩⟩
  · obtain ⟨u,eq,m⟩ := entry t
    rw [m,exactPage,ClockedLink.points,eq]
  · obtain ⟨u,_,eq⟩ := entry t
    exact hd u z (eq ▸ hz)
  · apply linkIsotopic_of_page_image Lib.PolygonRounding.identityIsotopy
    intro t
    change id '' (point (t:ℝ) '' ((p t).val : Set ℂ)) = point (t:ℝ) '' ((F t).val : Set ℂ)
    rw [atI,image_id]

theorem configuration_cardinality {n m : ℕ} (K : Conf n) (L : Conf m)
    (h : (K.val : Set ℂ) = (L.val : Set ℂ)) : n = m := by
  let e := K.property.some.trans ((Equiv.cast (congrArg (fun S : Set ℂ => ↥S) h)).trans L.property.some.symm)
  simpa using Fintype.card_congr e

theorem PeriodicReading.eq_at {ι κ : Type*} {L : ClockedLink ι} {M : ClockedLink κ} {ε : ℝ} {n : ℕ}
    (F : PeriodicReading L ε n) (G : PeriodicReading M ε n) {t : ℝ} (h : L.points t = M.points t) :
    F.pages t = G.pages t := by
  apply Subtype.ext
  apply TopologicalSpace.Compacts.ext
  rw [F.exact_points,G.exact_points,h]

/-- Two resolutions sharing one whole page have the same strand number.
A page with two distinct local points writes this number as m+2. Both
resulting periodic families retain their actual oriented links and use
one positive uniform dilation on every page of both links. -/
theorem paired_circuit_pages {ι κ : Type*} [Fintype ι] [Fintype κ] (L : ClockedLink ι) (M : ClockedLink κ)
    (agrees : ∃ t, L.points t = M.points t)
    (two : ∃ t, ∃ z ∈ L.points t, ∃ w ∈ L.points t, z ≠ w) :
    ∃ (ε : ℝ) (m : ℕ), 0 < ε ∧ ε ≤ 1 ∧
      Nonempty (PeriodicReading L ε (m+2) × PeriodicReading M ε (m+2)) := by
  let S := ⋃ i, range (L.curve i)
  let T := ⋃ j, range (M.curve j)
  have off {x} (hx : x ∈ S ∪ T) : planar x ≠ 0 := by
    rcases hx with h|h
    · obtain ⟨i,s,rfl⟩ := mem_iUnion.mp h
      exact L.away i s
    · obtain ⟨j,s,rfl⟩ := mem_iUnion.mp h
      exact M.away j s
  obtain ⟨ε,H,pos,le,comp⟩ := compress_compact_link
    ((compact_circuit_carrier L.curve L.per).union (compact_circuit_carrier M.curve M.per)) (fun _ => off)
  obtain ⟨n,⟨F⟩⟩ := periodic_reading L ε H (fun i s => comp _ (Or.inl (mem_iUnion.mpr ⟨i,mem_range_self s⟩)))
  obtain ⟨n',⟨G⟩⟩ := periodic_reading M ε H (fun i s => comp _ (Or.inr (mem_iUnion.mpr ⟨i,mem_range_self s⟩)))
  obtain ⟨t,eq⟩ := agrees
  have nm := configuration_cardinality (F.pages t) (G.pages t) (by rw [F.exact_points,G.exact_points,eq])
  subst n'
  obtain ⟨r,z,hz,w,hw,ne⟩ := two
  let K := F.pages r
  have point {v : ℂ} (hv : v ∈ L.points r) : ε • v ∈ (K.val : Set ℂ) := by
    rw [show (K.val : Set ℂ) = _ from F.exact_points r]
    exact mem_image_of_mem _ hv
  let a := K.property.some.symm ⟨_,point hz⟩
  let b := K.property.some.symm ⟨_,point hw⟩
  have ab : a ≠ b := fun e => ne (smul_right_injective ℂ pos.ne' (congrArg Subtype.val (K.property.some.symm.injective e)))
  have h : 2 ≤ n := by
    by_contra! small
    apply ab
    apply Fin.ext
    have := a.isLt
    have := b.isLt
    omega
  obtain ⟨m,eq⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm] at eq
  subst n
  exact ⟨ε,m,pos,le,⟨F,G⟩⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
