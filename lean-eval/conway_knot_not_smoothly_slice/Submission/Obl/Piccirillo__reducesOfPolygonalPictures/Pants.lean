import Submission.Lib.KirbyPictures

namespace Submission.Obl.Piccirillo__reducesOfPolygonalPictures

open Set
open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures

theorem slide_of_pantsMap {r b g d : Loop} (h : PantsMap r b g d)
    (hbg : ZeroLink b g) (hbd : ZeroLink b d) (hgd : ZeroLink g d) : Slide r b g d := by
  obtain ⟨f, faces, cover, affine, inj, avoid, cuff₁, cuff₂, outer⟩ := h
  let G (x : Plane) := (x, f x)
  let patch (t : Fin 3 → Plane) : Patch := G ∘ t
  have hface (t) (ht : t ∈ faces) :
      convexHull ℚ (range (patch t)) = G '' convexHull ℚ (range t) := by
    obtain ⟨A, hA⟩ := affine t ht
    let B := (AffineMap.id ℚ Plane).prod A
    have hB : EqOn G B (convexHull ℚ (range t)) := fun _ hx => Prod.ext rfl (hA hx)
    rw [hB.image_eq, B.image_convexHull]
    congr 1
    rw [← (hB.mono (subset_convexHull ..)).image_eq, ← range_comp]
  have hg : {z | ∃ t ∈ faces.map patch, z ∈ convexHull ℚ (range t)} = G '' pants := by
    rw [← cover]
    ext z
    simp only [mem_image, mem_iUnion, mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hz⟩
      obtain ⟨x, hx, rfl⟩ := hface t ht ▸ hz
      exact ⟨x, ⟨t, ht, hx⟩, rfl⟩
    · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, (hface t ht).symm ▸ mem_image_of_mem G hx⟩
  have rim_subset (a b c d : ℚ) (hr : ∀ x ∈ rim a b c d, x ∈ pants) :
      Prod.snd '' ((G '' pants) ∩ Prod.fst ⁻¹' rim a b c d) = f '' rim a b c d := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨x, _, rfl⟩, hx⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨G x, ⟨mem_image_of_mem G (hr _ hx), hx⟩, rfl⟩
  refine ⟨faces.map patch, ?_⟩
  dsimp only
  rw [hg]
  refine ⟨by simp [image_image, G], ?_, ?_, by simpa [image_image, G] using avoid,
    (rim_subset _ _ _ _ ?_).trans cuff₁, (rim_subset _ _ _ _ ?_).trans cuff₂,
    (rim_subset _ _ _ _ ?_).trans outer, hbg, hbd, hgd⟩
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hxy
    exact congrArg G hxy
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact congrArg G (inj hx hy hxy)
  all_goals
    rintro ⟨x,y⟩ hx
    simp only [rim, pants, rectangle, inside, mem_sdiff, mem_prod, mem_Icc, mem_Ioo,
      mem_union] at hx ⊢
    grind

end Submission.Obl.Piccirillo__reducesOfPolygonalPictures
