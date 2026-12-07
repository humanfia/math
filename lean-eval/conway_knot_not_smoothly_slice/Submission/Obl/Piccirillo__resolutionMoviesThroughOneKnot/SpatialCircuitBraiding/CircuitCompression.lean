-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/CircuitCompression.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/CircuitCompression.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.CircuitPages
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.CircuitStrands
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.RadialCompression

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open Submission.Lib.DiskMeridians Submission.Lib.ClosedBraidTrace
open scoped unitInterval

noncomputable section

theorem compress_compact_link {S : Set R3} (hc : IsCompact S) (away : ∀ x ∈ S, planar x ≠ 0) :
    ∃ (ε : ℝ) (H : TopAmbientIsotopy), 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ S,
      longitude (planar (H.H 1 x)) = longitude (planar x) ∧ planar (H.H 1 x) ≠ 0 ∧
      fiber (H.H 1 x) = ε • fiber x ∧ ‖fiber (H.H 1 x)‖ < 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨1,Lib.PolygonRounding.identityIsotopy,zero_lt_one,le_rfl,by simp⟩
  obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn hS continuous_planar.norm.continuousOn
  obtain ⟨r,_,hmax⟩ := hc.exists_isMaxOn hS continuous_spatial_fiber.norm.continuousOn
  let ε := 1/(‖fiber r‖+1)
  have den : 0 < ‖fiber r‖+1 := by positivity
  have pos : 0 < ε := one_div_pos.mpr den
  have le : ε ≤ 1 := (div_le_one den).mpr (by linarith [norm_nonneg (fiber r)])
  obtain ⟨H,comp⟩ := compress_cylindrical_fibers (norm_pos_iff.mpr (away q hq)) pos le
  refine ⟨ε,H,pos,le,fun x hx => ?_⟩
  obtain ⟨hl,hn,he⟩ := comp x (hmin hx)
  refine ⟨hl,hn,he,?_⟩
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  change 1/(‖fiber r‖+1)*‖fiber x‖ < 1
  rw [one_div,inv_mul_eq_div,div_lt_one den]
  exact (hmax hx).trans_lt (lt_add_one _)

/-- The compact union of one full traversal of each curve contains its
entire periodic extension. -/
theorem compact_circuit_carrier {ι : Type*} [Finite ι] (u : ι → C(ℝ,R3)) (per : ∀ i, Periodic (u i) 1) :
    IsCompact (⋃ i, range (u i)) := by
  apply isCompact_iUnion
  intro i
  have eq : range (u i) = u i '' Icc 0 1 := by
    refine (range_subset_iff.mpr (fun s => ?_)).antisymm (image_subset_range _ _)
    refine ⟨Int.fract s,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
    have hp := (per i).int_mul ⌊s⌋ (Int.fract s)
    simpa only [mul_one,Int.fract_add_floor] using hp.symm
  rw [eq]
  exact isCompact_Icc.image (u i).continuous

/-- Read an entire circuit family with a prescribed ambient disk compression.
This lets several different resolutions use exactly the same fiber dilation. -/
theorem circuit_pages_at_scale {ι : Type*} [Fintype ι] (u : ι → C(ℝ,R3)) (per : ∀ i, Periodic (u i) 1)
    (simple : ∀ i j s t, u i s = u j t → i = j ∧ ∃ k : ℤ, s = t+k)
    (clock : ∀ i, ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ s, a (s+1) = a s+k) ∧
      ∀ s, phaseCircle (a s) = longitude (planar (u i s)))
    (ε : ℝ) (H : TopAmbientIsotopy) (comp : ∀ i s,
      longitude (planar (H.H 1 (u i s))) = longitude (planar (u i s)) ∧ planar (H.H 1 (u i s)) ≠ 0 ∧
      fiber (H.H 1 (u i s)) = ε • fiber (u i s) ∧ ‖fiber (H.H 1 (u i s))‖ < 1) :
    ∃ (n : ℕ) (K : Conf n) (p : Path K K), InDisk p ∧
      Lib.RibbonBoundary.LinkIsotopic (fun i => ⇑(u i)) (Lib.ClosedBraidTrace.component p) ∧
      ∀ t : I, ((p t).val : Set ℂ) =
        (fun z => ε • z) '' {z | ∃ i r, longitude (planar (u i r)) = phaseCircle t ∧ fiber (u i r) = z} := by
  let v (i : ι) : C(ℝ,R3) := ⟨H.H 1 ∘ u i,(H.continuous.uncurry_left 1).comp (u i).continuous⟩
  have inj : Injective (H.H 1) := LeftInverse.injective (H.inv_left 1)
  have dis (i j : ι) (s t : ℝ) (h : v i s = v j t) := simple i j s t (inj h)
  have vp (i : ι) : Periodic (v i) 1 := (per i).comp _
  have clk (i : ι) : ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ s, a (s+1) = a s+k) ∧
      ∀ s, phaseCircle (a s) = longitude (planar (v i s)) := by
    obtain ⟨k,a,hk,dr,h⟩ := clock i
    exact ⟨k,a,hk,dr,fun s => (h s).trans (comp i s).1.symm⟩
  obtain ⟨n,K,p,pages⟩ := configuration_of_circuits v vp dis
    (fun i s => (comp i s).2.1) (fun i => by obtain ⟨_,a,_,_,e⟩ := clk i; exact ⟨a,e⟩)
  have vi (i : ι) : InjOn (v i) (Ico 0 1) := by
    intro s hs t ht eq
    obtain ⟨_,k,h⟩ := dis i i s t eq
    have lo : (-1:ℝ) < k := by linarith [hs.1,ht.2]
    have hi : (k:ℝ) < 1 := by linarith [hs.2,ht.1]
    have lo' : (-1:ℤ) < k := by exact_mod_cast lo
    have hi' : k < (1:ℤ) := by exact_mod_cast hi
    simpa [show k = 0 by omega] using h
  have uv : Lib.RibbonBoundary.LinkIsotopic (fun i => ⇑(u i)) (fun i => ⇑(v i)) :=
    ⟨H,fun i => ⟨i,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩,
      fun i => ⟨i,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩⟩
  refine ⟨n,K,p,?_,uv.trans (oriented_circuit_pages v vp vi clk (fun t => (pages t).2)),?_⟩
  · intro t z hz
    obtain ⟨i,s,_,rfl⟩ := (pages t).1 ▸ hz
    exact (comp i s).2.2.2
  · intro t
    rw [(pages t).1]
    ext z
    constructor
    · rintro ⟨i,s,lon,rfl⟩
      obtain ⟨l,_,eq,_⟩ := comp i s
      exact ⟨_,⟨i,s,l.symm.trans lon,rfl⟩,eq.symm⟩
    · rintro ⟨w,⟨i,s,lon,rfl⟩,rfl⟩
      obtain ⟨l,_,eq,_⟩ := comp i s
      exact ⟨i,s,l.trans lon,eq⟩

/-- All source components and all their markings use the same positive
dilation of the transverse plane. The disk loop realizes the original
orientations and records the scaled intersections at each angle. -/
theorem compressed_circuit_pages {ι : Type*} [Fintype ι] (u : ι → C(ℝ,R3)) (per : ∀ i, Periodic (u i) 1)
    (simple : ∀ i j s t, u i s = u j t → i = j ∧ ∃ k : ℤ, s = t+k)
    (away : ∀ i t, planar (u i t) ≠ 0)
    (clock : ∀ i, ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ s, a (s+1) = a s+k) ∧
      ∀ s, phaseCircle (a s) = longitude (planar (u i s))) :
    ∃ (ε : ℝ) (n : ℕ) (K : Conf n) (p : Path K K), 0 < ε ∧ ε ≤ 1 ∧ InDisk p ∧
      Lib.RibbonBoundary.LinkIsotopic (fun i => ⇑(u i)) (Lib.ClosedBraidTrace.component p) ∧
      ∀ t : I, ((p t).val : Set ℂ) =
        (fun z => ε • z) '' {z | ∃ i r, longitude (planar (u i r)) = phaseCircle t ∧ fiber (u i r) = z} := by
  let S := ⋃ i, range (u i)
  have mem (i : ι) (t : ℝ) : u i t ∈ S := mem_iUnion.mpr ⟨i,mem_range_self t⟩
  have off : ∀ x ∈ S, planar x ≠ 0 := by
    intro x hx
    obtain ⟨i,⟨t,rfl⟩⟩ := mem_iUnion.mp hx
    exact away i t
  obtain ⟨ε,H,hε,hle,comp⟩ := compress_compact_link (compact_circuit_carrier u per) off
  obtain ⟨n,K,p,hd,iso,pages⟩ := circuit_pages_at_scale u per simple clock ε H (fun i s => comp _ (mem i s))
  exact ⟨ε,n,K,p,hε,hle,hd,iso,pages⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
