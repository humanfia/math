-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/CircuitPages.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/CircuitPages.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.CircuitClocks
import Submission.Lib.TransverseLinkPages
import Submission.Obl.Piccirillo__matchSplitRims.Parameters
import Submission.Lib.ClosedBraidTrace
import Submission.Lib.PolygonPresentations

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Submission.Lib.RelativeGraphBraiding
open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Submission.Lib.DiskMeridians Submission.Lib.ClosedBraidTrace Submission.Lib.OrientedPolygonMoves
open Submission.Obl.Piccirillo__matchSplitRims (polygon_simpleLoop)
open TubeCoords
open scoped unitInterval

noncomputable section

theorem continuous_spatial_fiber : Continuous fiber :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_planar.norm.sub continuous_const).prodMk (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

/-- The torus coordinates reconstruct a spatial point on its actual angular
page, even before a compact link has been compressed to the unit disk. -/
theorem point_on_page (t : ℝ) (x : R3) (hx : longitude (planar x) = phaseCircle t) :
    Lib.ClosedBraidTrace.point t (fiber x) = x := by
  have eq := radius_longitude (planar x)
  rw [hx,coe_phaseCircle] at eq
  have coords : (2+(fiber x).re) = ‖planar x‖ := by change 2+(‖planar x‖-2) = _; ring
  ext i
  fin_cases i
  · change (2+(fiber x).re) * (phase t).re = (planar x).re
    rw [coords]
    simpa using congrArg Complex.re eq
  · change (2+(fiber x).re) * (phase t).im = (planar x).im
    rw [coords]
    simpa using congrArg Complex.im eq
  · rfl

theorem spatial_fiber_injective {x y : R3}
    (lon : longitude (planar x) = longitude (planar y)) (rad : fiber x = fiber y) : x = y := by
  obtain ⟨t,ht⟩ := phaseCircle_surjective (longitude (planar x))
  change phaseCircle (t:ℝ) = _ at ht
  exact (point_on_page t x ht.symm).symm.trans ((congrArg (Lib.ClosedBraidTrace.point t) rad).trans
    (point_on_page t y (lon.symm.trans ht.symm)))

theorem equal_mod_period {T : Type*} {u : ℝ → T} (per : Periodic u 1)
    (hi : InjOn u (Ico (0:ℝ) 1)) {s t : ℝ} (eq : u s = u t) : ∃ k : ℤ, s = t+k := by
  have eqv (r : ℝ) : u r = u (Int.fract r) := by
    have e := per.zsmul ⌊r⌋ (Int.fract r)
    simpa only [zsmul_eq_mul,mul_one,add_comm (Int.fract r),Int.floor_add_fract] using e
  have same := hi ⟨Int.fract_nonneg s,Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t,Int.fract_lt_one t⟩
    ((eqv s).symm.trans (eq.trans (eqv t)))
  refine ⟨⌊s⌋-⌊t⌋,?_⟩
  push_cast
  linarith [Int.floor_add_fract s,Int.floor_add_fract t]

/-- The compact configuration on every page of an unparametrized circuit
family is precisely the full set of its spatial intersections with that page. -/
theorem configuration_of_circuits {ι : Type*} [Fintype ι] (u : ι → C(ℝ,R3))
    (period : ∀ i, Periodic (u i) 1)
    (simple : ∀ i j s t, u i s = u j t → i = j ∧ ∃ k : ℤ, s = t+k)
    (away : ∀ i s, planar (u i s) ≠ 0) (positive : ∀ i, Lib.TransverseLinkPages.Positive phaseCircle (fun s => longitude (planar (u i s)))) :
    ∃ (n : ℕ) (K : Conf n) (p : Path K K), ∀ t : I,
      ((p t).val : Set ℂ) = {z | ∃ i s, longitude (planar (u i s)) = phaseCircle t ∧ fiber (u i s) = z} ∧
      page p t = {x | ∃ i s, u i s = x ∧ longitude (planar x) = phaseCircle t} := by
  let v (i : ι) : C(ℝ,Circle × ℂ) :=
    ⟨fun s => (longitude (planar (u i s)),fiber (u i s)),
      (continuous_iff_continuousAt.mpr (fun s => (continuousAt_longitude (away i s)).comp
        (f := planar ∘ u i) (continuous_planar.comp (u i).continuous).continuousAt)).prodMk
          (continuous_spatial_fiber.comp (u i).continuous)⟩
  let M : Lib.TransverseLinkPages.Motion phaseCircle ι := {
    curve := fun i => (v i).comp ⟨Prod.snd,continuous_snd⟩
    period := fun i _ s => congrArg (fun x : R3 => (longitude (planar x),fiber x)) (period i s)
    embedded := fun _ i j s t eq => simple i j s t
      (spatial_fiber_injective (congrArg Prod.fst eq) (congrArg Prod.snd eq))
    positive := fun i _ => positive i }
  obtain ⟨n,F,exactPage⟩ := Lib.TransverseLinkPages.configurations ⟨covering_phaseCircle,phaseCircle_eq⟩ M
  let K := F (0,0)
  have ret : F (0,1) = K := by
    apply Subtype.ext
    apply TopologicalSpace.Compacts.ext
    rw [exactPage]
    change _ = ((F (0,0)).val : Set ℂ)
    rw [exactPage,show phaseCircle 1 = phaseCircle 0 from phaseCircle_eq.mpr ⟨1,by norm_num⟩]
  let p : Path K K := ⟨⟨fun t => F (0,(t:ℝ)),F.continuous.comp
    (continuous_const.prodMk continuous_subtype_val)⟩,rfl,ret⟩
  refine ⟨n,K,p,fun t => ?_⟩
  have eq : ((p t).val : Set ℂ) = {z | ∃ i s, longitude (planar (u i s)) = phaseCircle t ∧ fiber (u i s) = z} := by
    change ((F (0,(t:ℝ))).val : Set ℂ) = _
    rw [exactPage]
    ext z
    change (∃ i s, (longitude (planar (u i s)),fiber (u i s)) = (phaseCircle t,z)) ↔ _
    simp only [Prod.mk.injEq,mem_ofPred_eq]
  refine ⟨eq,?_⟩
  change Lib.ClosedBraidTrace.point (t:ℝ) '' ((p t).val : Set ℂ) = _
  rw [eq]
  ext x
  constructor
  · rintro ⟨z,⟨i,s,hs,rfl⟩,rfl⟩
    rw [point_on_page t _ hs]
    exact ⟨i,s,rfl,hs⟩
  · rintro ⟨i,s,rfl,hs⟩
    exact ⟨_,⟨i,s,hs,rfl⟩,point_on_page t _ hs⟩

/-- Read the actual angular pages of all of the link circuits carried by
one relative graph braiding. The same isotopy simultaneously treats them all. -/
theorem braid_circuit_pages {κ ι : Type*} [Finite κ] [Fintype ι] {a b : κ → R3} {V W : Set R3}
    (G : MarkedGraph a b V W) (P : ι → PLKnot) (simple : ∀ i, (P i).IsSimple)
    (disjoint : Pairwise (fun i j => Disjoint (P i).image (P j).image))
    (follows : ∀ i, Follows a b (P i)) :
    ∃ (Φ : TopAmbientIsotopy) (U : Set R3), IsOpen U ∧ W ⊆ U ∧ (∀ t : I, EqOn (Φ.H t) id U) ∧
      (∀ t : I, EqOn (Φ.H t) id V) ∧
      (∀ t : I, ∀ i, ForwardEdge (a i) (b i) → a i ∈ V → b i ∈ V → EqOn (Φ.H t) id (segment ℝ (a i) (b i))) ∧
      ∃ (n : ℕ) (K : Conf n) (p : Path K K), ∀ t : I, page p t =
        {x | ∃ i s, Φ.H 1 (loop (P i) s) = x ∧ longitude (planar x) = phaseCircle t} := by
  classical
  obtain ⟨Φ,U,hU,cover,fixU,fixV,stay,edges⟩ := braid_graph_clocks G
  have simpleP (i : ι) := polygon_simpleLoop (P i) (simple i)
  let u (i : ι) : C(ℝ,R3) := ⟨Φ.H 1 ∘ loop (P i),(Φ.continuous.uncurry_left 1).comp (simpleP i).cont⟩
  have inverse : LeftInverse (Φ.Hinv 1) (Φ.H 1) := Φ.inv_left 1
  have distinct (i j : ι) (s t : ℝ) (h : u i s = u j t) : i = j ∧ ∃ k : ℤ, s = t+k := by
    have eq : loop (P i) s = loop (P j) t := inverse.injective h
    have located (i : ι) (s : ℝ) : loop (P i) s ∈ (P i).image := by
      rw [Lib.PolygonPresentations.image_eq_range_curve]
      exact mem_range_self _
    rcases eq_or_ne i j with rfl | ne
    · exact ⟨rfl,equal_mod_period (simpleP i).per (simpleP i).inj eq⟩
    · exact (Set.disjoint_left.mp (disjoint ne) (located i s) (eq ▸ located j t)).elim
  have clocks (i : ι) := polygon_clock a b Φ edges (P i) (follows i)
  obtain ⟨n,K,p,all⟩ := configuration_of_circuits u (fun i => (simpleP i).per.comp _) distinct
    (fun i => (clocks i).1) (fun i => by obtain ⟨_,e,_,_,he⟩ := (clocks i).2; exact ⟨e,he⟩)
  exact ⟨Φ,U,hU,cover,fixU,fixV,stay,n,K,p,fun t => (all t).2⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
