-- Adapted from this LOT tree, o053/x0123, Assembly.lean and Solid.lean
-- (a0eb1c3) in Piccirillo__finitePLOfOrientedLinkPair.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.TubeOrientations
import Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Geometry LeanEval.KnotTheory Filter
open Lib.PolyhedralPairs Lib.OrientedPolygonMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier)
open scoped Topology Function Pointwise

/-- Restrict a finite family of disjoint neighborhoods to the interior of the ambient ball. -/
theorem separating_component_neighborhoods {L : Set PLKnot} (hL : IsLink L)
    {D : Set R3} (hLD : carrier L ⊆ interior D) :
    ∃ U : L → Set R3, (∀ P, IsOpen (U P) ∧ P.val.image ⊆ U P ∧ U P ⊆ interior D) ∧
      Pairwise (Disjoint on U) := by
  have : Finite L := hL.1.to_subtype
  have hd : Pairwise (Disjoint on fun P : L => 𝓝ˢ P.val.image) := by
    intro P Q hPQ
    exact disjoint_nhdsSet_nhdsSet (compact_polygon_image _).isClosed (compact_polygon_image _).isClosed
      (hL.2.2 P.property Q.property (fun H => hPQ (Subtype.ext H)))
  obtain ⟨V, hV, hdis⟩ := hd.exists_mem_filter_basis_of_disjoint
    (fun P : L => hasBasis_nhdsSet P.val.image)
  refine ⟨fun P => V P ∩ interior D, fun P => ⟨(hV P).1.inter isOpen_interior,
    subset_inter (hV P).2 ((subset_iUnion₂_of_subset P.val P.property Subset.rfl).trans hLD),
    inter_subset_right⟩, ?_⟩
  exact fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left

/-- Assemble simultaneous local replacements using their disjoint supports. All the maps
are global homeomorphisms, so composition supplies the inverse without any pasting at frontiers. -/
theorem patch_homeomorphs {X I : Type*} [TopologicalSpace X] [Finite I] (h : X ≃ₜ X)
    (U : I → Set X) (hd : Pairwise (Disjoint on U)) (g : I → X ≃ₜ X)
    (hout : ∀ i, EqOn (g i) h (U i)ᶜ) :
    ∃ k : X ≃ₜ X, (∀ i, EqOn k (g i) (U i)) ∧ EqOn k h (⋃ i, U i)ᶜ := by
  classical
  let := Fintype.ofFinite I
  have aux (T : Finset I) : ∃ k : X ≃ₜ X, (∀ i ∈ T, EqOn k (g i) (U i)) ∧
      EqOn k h (⋃ i ∈ T, U i)ᶜ := by
    induction T using Finset.induction_on with
    | empty => exact ⟨h, by simp, fun _ _ => rfl⟩
    | @insert j T hj ih =>
      obtain ⟨k, hin, hoff⟩ := ih
      let u := (g j).trans h.symm
      have hu {x : X} (hx : x ∉ U j) : u x = x := h.symm_apply_eq.mpr (hout j hx)
      have hnot {x : X} (hx : x ∈ U j) : x ∉ ⋃ i ∈ T, U i := by
        rintro hx'
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx'
        exact disjoint_left.mp (hd (i := i) (j := j) (fun H => hj (H ▸ hi))) hxi hx
      refine ⟨u.trans k, ?_, ?_⟩
      · intro i hi x hx
        rcases Finset.mem_insert.mp hi with rfl | hi
        · have huj : u x ∈ U i := by
            by_contra hy
            exact hy ((u.injective (hu hy)).symm ▸ hx)
          change k (u x) = g i x
          rw [hoff (hnot huj)]
          exact h.apply_symm_apply _
        · change k (u x) = g i x
          rw [hu (disjoint_left.mp (hd (i := i) (j := j) (fun H => hj (H ▸ hi))) hx)]
          exact hin i hi hx
      · intro x hx
        have hm (i : I) (hi : i ∈ insert j T) : x ∉ U i :=
          fun H => hx (mem_iUnion₂.mpr ⟨i, hi, H⟩)
        change k (u x) = h x
        rw [hu (hm _ (Finset.mem_insert_self ..))]
        apply hoff
        rintro H
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp H
        exact hm i (Finset.mem_insert_of_mem hi) hxi
  simpa using aux Finset.univ

/-- Enclose the entire support and both marked carriers strictly inside one tetrahedron. -/
theorem enclosing_solid {K : Set R3} (hK : IsCompact K) :
    ∃ b : AffineBasis (Fin 4) ℝ R3, K ⊆ interior (solid b) := by
  have hbasis := exists_mem_interior_convexHull_affineBasis
    (x := (0 : R3)) (s := univ) univ_mem
  have hd : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  rw [hd] at hbasis
  obtain ⟨b, hb, _⟩ := hbasis
  have hv := (NormedSpace.isVonNBounded_iff ℝ).mpr hK.isBounded
  obtain ⟨r, hr, h⟩ := (hv (isOpen_interior.mem_nhds hb)).exists_pos
  refine ⟨Units.mk0 r hr.ne' • b, ?_⟩
  simpa [solid, Pi.smul_def, range_smul, convexHull_smul, interior_smul₀ hr.ne',
    abs_of_pos hr] using h r (by simp [abs_of_pos hr])

/-- A compactly supported map restricts to the enclosing region and fixes its frontier. -/
theorem restrict_supported {D K : Set R3} (h : R3 ≃ₜ R3) (hKD : K ⊆ interior D)
    (hfix : EqOn h id Kᶜ) :
    ∃ k : D ≃ₜ D, FixesBoundary k ∧ ∀ x : D, (k x : R3) = h x := by
  have he' {x : R3} (hx : x ∉ D) : h x = x := hfix fun hxK => hx (interior_subset (hKD hxK))
  have hD : h '' D = D := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_contra hn
      exact hn ((h.injective (he' hn)).symm ▸ hx)
    · intro x hx
      refine ⟨h.symm x, ?_, h.apply_symm_apply _⟩
      by_contra hn
      exact hn (by rwa [← he' hn, h.apply_symm_apply])
  let k := (h.image D).trans (Homeomorph.setCongr hD)
  refine ⟨k, ?_, fun _ => rfl⟩
  intro x hx
  exact Subtype.ext (hfix (fun hmem => hx.2 (hKD hmem)))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
