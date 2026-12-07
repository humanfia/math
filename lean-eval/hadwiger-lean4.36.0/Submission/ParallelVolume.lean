import Submission.VolumeContinuity

open LeanEval.ConvexGeometry
open scoped NNReal Pointwise

namespace Submission

theorem segment_inter_of_mem_of_mem_of_convex_union {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C D : Set V} (hC : IsClosed C) (hD : IsClosed D)
    (hunion : Convex ℝ (C ∪ D)) {c d : V} (hc : c ∈ C) (hd : d ∈ D) :
    (segment ℝ c d ∩ (C ∩ D)).Nonempty := by
  apply (isPreconnected_closed_iff.mp (convex_segment c d).isPreconnected) C D hC hD
  · exact hunion.segment_subset (Or.inl hc) (Or.inr hd)
  · exact ⟨c, left_mem_segment ℝ c d, hc⟩
  · exact ⟨d, right_mem_segment ℝ c d, hd⟩

theorem add_inter_of_convex_union {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C D R : Set V} (hC : IsClosed C) (hD : IsClosed D)
    (hunion : Convex ℝ (C ∪ D)) (hR : Convex ℝ R) :
    (C ∩ D) + R = (C + R) ∩ (D + R) := by
  apply Set.Subset.antisymm
  · exact fun _ ⟨c, ⟨hcC, hcD⟩, r, hr, hcr⟩ ↦
      ⟨⟨c, hcC, r, hr, hcr⟩, ⟨c, hcD, r, hr, hcr⟩⟩
  · rintro x ⟨⟨c, hc, u, hu, hcu⟩, ⟨d, hd, v, hv, hdv⟩⟩
    obtain ⟨e, he_segment, heC, heD⟩ :=
      segment_inter_of_mem_of_mem_of_convex_union hC hD hunion hc hd
    obtain ⟨a, b, ha, hb, hab, he⟩ := he_segment
    let w := a • u + b • v
    have hw : w ∈ R := hR hu hv ha hb hab
    refine ⟨e, ⟨heC, heD⟩, w, hw, ?_⟩
    rw [← he]
    calc
      a • c + b • d + w = a • (c + u) + b • (d + v) := by module
      _ = a • x + b • x := by
        change c + u = x at hcu
        change d + v = x at hdv
        rw [hcu, hdv]
      _ = x := Convex.combo_self hab x

theorem add_union (V : Type*) [Add V] (C D R : Set V) :
    (C ∪ D) + R = (C + R) ∪ (D + R) := by
  ext x
  simp only [Set.mem_add, Set.mem_union]
  aesop

theorem parallelBody_union_inter {n : ℕ} (A B C D : ConvexBody (E n))
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n)))
    (r : ℝ≥0) :
    (Helpers.parallelBody A r : Set (E n)) =
        (Helpers.parallelBody C r : Set (E n)) ∪
          (Helpers.parallelBody D r : Set (E n)) ∧
      (Helpers.parallelBody B r : Set (E n)) =
        (Helpers.parallelBody C r : Set (E n)) ∩
          (Helpers.parallelBody D r : Set (E n)) := by
  let R : Set (E n) := r • (Helpers.unitBall n : Set (E n))
  have hR : Convex ℝ R := (Helpers.unitBall n).convex.smul _
  constructor
  · change (A : Set (E n)) + R =
      ((C : Set (E n)) + R) ∪ ((D : Set (E n)) + R)
    rw [hU, add_union]
  · change (B : Set (E n)) + R =
      ((C : Set (E n)) + R) ∩ ((D : Set (E n)) + R)
    rw [hI, add_inter_of_convex_union C.isClosed D.isClosed (hU ▸ A.convex) hR]

theorem parallelBodyVolume_additive {n : ℕ} (A B C D : ConvexBody (E n))
    (hU : (A : Set (E n)) = (C : Set (E n)) ∪ (D : Set (E n)))
    (hI : (B : Set (E n)) = (C : Set (E n)) ∩ (D : Set (E n)))
    (r : ℝ≥0) :
    Helpers.convexBodyVolume (Helpers.parallelBody A r) +
        Helpers.convexBodyVolume (Helpers.parallelBody B r) =
      Helpers.convexBodyVolume (Helpers.parallelBody C r) +
        Helpers.convexBodyVolume (Helpers.parallelBody D r) := by
  obtain ⟨hparallelU, hparallelI⟩ := parallelBody_union_inter A B C D hU hI r
  exact Helpers.convexBodyVolume_additive _ _ _ _ hparallelU hparallelI

end Submission
