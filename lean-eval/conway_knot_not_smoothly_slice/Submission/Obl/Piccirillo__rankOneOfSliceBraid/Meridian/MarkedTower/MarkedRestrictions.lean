-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/MarkedRestrictions.lean.
-- Adapted from o150/x0392 at 715ed45, MarkedRestrictions.lean.
import Submission.Lib.LiftedPolyhedra

open Set Topology
open Submission.Lib.LiftedPolyhedra.MarkedWeights

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

private theorem restricted_body {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset (Finset V)) (T : Finset V) :
    body (C.image (fun s => s ∩ T)) = body C ∩ face T := by
  classical
  ext w
  constructor
  · intro h
    obtain ⟨_,hF,hw⟩ := mem_iUnion₂.mp h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hF
    exact ⟨mem_iUnion₂.mpr ⟨s,hs,face_mono Finset.inter_subset_left hw⟩,
      face_mono Finset.inter_subset_right hw⟩
  · intro h
    obtain ⟨s,hs,hw⟩ := mem_iUnion₂.mp h.1
    refine mem_iUnion₂.mpr ⟨s ∩ T,Finset.mem_image_of_mem _ hs,hw.1,?_⟩
    intro i hi
    by_cases his : i ∈ s
    · exact h.2.2 i (fun it => hi (Finset.mem_inter.mpr ⟨his,it⟩))
    · exact hw.2 i his

/-- The same marked-weight superlevel is a collared neighborhood on every
induced subcomplex. Its relative frontier is the restriction of the weight
level, including on subcomplexes that meet an ambient wall. -/
theorem restrict_marked_neighborhood {Y V : Type*} [TopologicalSpace Y] [T2Space Y]
    [Fintype V] [DecidableEq V] {C : Finset (Finset V)} {S D A U : Set Y}
    (e : body C ≃ₜ D) (M T : Finset V) (aD : A ⊆ D)
    (mark : ∀ w : body C, w.val ∈ face M ↔ (e w).val ∈ S)
    (wall : ∀ w : body C, w.val ∈ face T ↔ (e w).val ∈ A)
    (inside : ∀ w : body C, 0 < mass M w.val → (e w).val ∈ U) :
    ∃ N : CollaredNeighborhood (Subtype.val ⁻¹' S : Set A) (Subtype.val ⁻¹' U),
      N.carrier = {y : A | 1/2 ≤ ambientMass e M y.val} ∧
      frontier N.carrier = {y : A | ambientMass e M y.val = 1/2} := by
  classical
  let B := C.image (fun s => s ∩ T)
  have hB : body B = body C ∩ face T := restricted_body C T
  have into : body B ⊆ body C := hB ▸ inter_subset_left
  have recog (w : body C) : w.val ∈ body B ↔ (e w).val ∈ A := by
    rw [hB]
    exact (and_iff_right w.property).trans (wall w)
  let f := slice e into aD recog
  let d : body B ≃ₜ (univ : Set A) := f.trans (Homeomorph.Set.univ A).symm
  have pos (w : body B) : (d w).val.val = (e ⟨w.val,into w.property⟩).val := rfl
  have markB (w : body B) : w.val ∈ face M ↔ (d w).val ∈ Subtype.val ⁻¹' S :=
    (mark ⟨w.val,into w.property⟩).trans (by rw [← pos w]; rfl)
  have star (w : body B) (p : 0 < mass M w.val) :
      (d w).val ∈ interior (univ : Set A) ∩ Subtype.val ⁻¹' U := by
    refine ⟨by simp,?_⟩
    change (d w).val.val ∈ U
    rw [pos]
    exact inside ⟨_,into w.property⟩ p
  obtain ⟨N,lev⟩ := collared_neighborhood_level d M _ _ (subset_univ _) markB star
  have law (y : A) : ambientMass d M y = ambientMass e M y.val := by
    obtain ⟨w,hw⟩ := d.surjective ⟨y,mem_univ _⟩
    have eq : (d w).val = y := congrArg Subtype.val hw
    rw [← eq,ambientMass_apply,pos,ambientMass_apply]
  refine ⟨N,?_,?_⟩
  · ext y
    rw [lev]
    change (1/2 ≤ ambientMass d M y) ↔ _
    rw [law]
    rfl
  · rw [lev,frontier_superlevel d M (by constructor <;> norm_num) (fun w _ => by simp)]
    ext y
    change (ambientMass d M y = 1/2) ↔ _
    rw [law]
    rfl

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
