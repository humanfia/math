-- Adapted from this LOT tree, o088/x0337 at 9084d9d, Submission/Obl/Piccirillo__plApproximationOnOpenSet/CellFilling.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CompactRegion

open LeanEval.KnotTheory Set
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralBoundary Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells

open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Compose changes supported in disjoint cell interiors. On the whole of each closed
cell, including its intersections with other cells, the result is its chosen change. -/
theorem combine_cell_changes {X ι : Type*} [TopologicalSpace X] (D : ι → Set X)
    (u : ι → (X ≃ₜ X)) (hmap : ∀ i, MapsTo (u i) (D i) (D i))
    (hfix : ∀ i, EqOn (u i) id (interior (D i))ᶜ)
    (hsep : ∀ i j, i ≠ j → Disjoint (D i) (interior (D j))) (I : Finset ι) :
    ∃ g : X ≃ₜ X, (∀ i ∈ I, EqOn g (u i) (D i)) ∧
      EqOn g id (⋃ i ∈ I, interior (D i))ᶜ := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl X, by simp, fun _ _ => rfl⟩
  | @insert i I hi ih =>
    obtain ⟨g, hg, hoff⟩ := ih
    refine ⟨(u i).trans g, ?_, ?_⟩
    · intro j hj x hx
      rcases Finset.mem_insert.mp hj with rfl | hj
      · apply hoff
        intro hm
        obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.mp hm
        exact (disjoint_left.mp (hsep j k (fun he => hi (he ▸ hk)))) (hmap j hx) hkx
      · have he := hfix i ((disjoint_left.mp (hsep j i (fun he => hi (he ▸ hj)))) hx)
        change g (u i x) = u j x
        rw [he]
        exact hg j hj hx
    · intro x hx
      have hn : x ∉ interior (D i) :=
        fun hy => hx (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self .., hy⟩)
      change g (u i x) = x
      rw [hfix i hn]
      apply hoff
      intro hm
      obtain ⟨j, hj, hjx⟩ := mem_iUnion₂.mp hm
      exact hx (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hjx⟩)

/-- Fill a finite family of closed cells independently, retaining the prescribed
ambient boundary correspondence and collecting all affine formulas of the fillings. -/
theorem fill_cells {ι : Type*} [Fintype ι] (D : ι → Set R3) (e : R3 ≃ₜ R3)
    (hc : ∀ i, IsClosed (D i))
    (hsep : ∀ i j, i ≠ j → Disjoint (D i) (interior (D j)))
    (d : ∀ i, D i ≃ₜ (e '' D i))
    (hb : ∀ i (x : D i), x.val ∈ frontier (D i) → (d i x).val = e x)
    (hd : ∀ i, HasAffineFormulas (d i) (D i)) :
    ∃ g : R3 ≃ₜ R3, EqOn g e (interior (⋃ i, D i))ᶜ ∧
      ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y ∈ ⋃ i, D i, ∃ L ∈ F, g y = L y := by
  classical
  let a (i : ι) := (d i).trans (e.image (D i)).symm
  have hfix (i : ι) (x : D i) (h : x.val ∈ frontier (D i)) : a i x = x := by
    apply (e.image (D i)).injective
    exact ((e.image (D i)).apply_symm_apply (d i x)).trans (Subtype.ext (hb i x h))
  choose u hun huf using fun i =>
    Submission.Lib.TorusChartGluing.extend_fixed_region (hc i) (a i) (hfix i)
  have hm (i : ι) : MapsTo (u i) (D i) (D i) :=
    fun x hx => hun i ⟨x, hx⟩ ▸ (a i ⟨x, hx⟩).2
  have hf (i : ι) : EqOn (u i) id (interior (D i))ᶜ := by
    intro x hx
    by_cases h : x ∈ D i
    · exact (hun i ⟨x, h⟩).trans (congrArg Subtype.val (hfix i ⟨x,h⟩ ⟨subset_closure h, hx⟩))
    · exact huf i h
  obtain ⟨v, hv, hvf⟩ := combine_cell_changes D u hm hf hsep Finset.univ
  choose F hF using hd
  refine ⟨v.trans e, ?_, Finset.univ.biUnion F, ?_⟩
  · intro x hx
    apply congrArg e (hvf ?_)
    intro h
    obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp h
    exact hx (interior_mono (subset_iUnion D j) hj)
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let x : D i := ⟨y, hi⟩
    obtain ⟨L, hl, he⟩ := hF i x hi
    refine ⟨L, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hl⟩, ?_⟩
    change e (v y) = L y
    rw [hv i (Finset.mem_univ i) hi, hun i x]
    exact (congrArg Subtype.val ((e.image (D i)).apply_symm_apply (d i x))).trans he

/-- Cellwise form of the open-set replacement. The two geometric inputs straighten
the two-skeleton relative to the outer boundary and fill a single polyhedral sphere,
respectively. -/
theorem approximation_of_skeleton_and_ball
    (skeleton : ∀ (K : Set R3) (h : R3 ≃ₜ R3), BoundaryMap K h →
      (∃ W : Set R3, frontier K ⊆ interior W ∧ AffineCoverOn h W) →
      ∃ (e : R3 ≃ₜ R3) (T : Finset (Fin 4 → R3)), EqOn e h (interior K)ᶜ ∧
        (⋃ t ∈ T, solid t) = K ∧
        (∀ t ∈ T, AffineIndependent ℝ t) ∧
        (∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (solid i) (interior (solid j))) ∧
        ∀ t ∈ T, ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, e x = L x)
    (ball : ∀ (t : Fin 4 → R3) (e : R3 ≃ₜ R3), AffineIndependent ℝ t →
      (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, e x = L x) →
      ∃ d : solid t ≃ₜ (e '' solid t),
        (∀ x : solid t, x.val ∈ frontier (solid t) → (d x).val = e x) ∧
        HasAffineFormulas d (solid t))
    (U A : Set R3) (h : R3 ≃ₜ R3) (ho : IsOpen U) (hc : IsCompact A)
    (hAU : A ⊆ U) (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V := by
  obtain ⟨K, hin, hU, hb, hW⟩ := exists_polyhedral_core h ho hc hAU hloc
  obtain ⟨e, T, hfix, hK, hind, hsep, hfaces⟩ := skeleton K h hb hW
  let D (i : T) := solid i.val
  have hD : (⋃ i, D i) = K := by simpa [D, iUnion_subtype] using hK
  choose d hbd hfd using fun i : T => ball i e (hind i i.2) (hfaces i i.2)
  obtain ⟨g, hg, F, hF⟩ := fill_cells D e
    (fun i => ((finite_range i.val).isCompact_convexHull ℝ).isClosed)
    (fun i j hij => hsep i i.2 j j.2 (fun he => hij (Subtype.ext he))) d hbd hfd
  rw [hD] at hg hF
  have hoff : EqOn g h Kᶜ := (hg.trans hfix).mono (compl_subset_compl.mpr interior_subset)
  exact ⟨g, K, hb.1, hU, hoff, local_covers_after_replacement ho h g hin hoff hloc F hF⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells
