import Mathlib

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The open star is described without choosing barycentric coordinates. -/
def star (K : SimplicialComplex ℝ E) (v : E) : Set K.space :=
  {x | ∀ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) → v ∈ s}

theorem finite_complex_compact (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    IsCompact K.space := by
  exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

theorem star_isOpen (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (v : E) :
    IsOpen (star K v) := by
  have hclosed : IsClosed (⋃ s ∈ {s ∈ K.faces | v ∉ s}, convexHull ℝ (s : Set E)) :=
    (hK.subset (by intro s hs; exact hs.1)).isClosed_biUnion
      fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have heq : star K v = Subtype.val ⁻¹'
      (⋃ s ∈ {s ∈ K.faces | v ∉ s}, convexHull ℝ (s : Set E))ᶜ := by
    ext x
    simp only [star, mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro h s hs hx
      exact hs.2 (h s hs.1 hx)
    · intro h s hs hx
      by_contra hv
      exact h s ⟨hs, hv⟩ hx
  rw [heq]
  exact hclosed.isOpen_compl.preimage continuous_subtype_val

/-- A point in a finite complex has a smallest carrier face. -/
theorem exists_carrier (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (x : K.space) :
    ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      ∀ t ∈ K.faces, (x : E) ∈ convexHull ℝ (t : Set E) → s ⊆ t := by
  classical
  obtain ⟨s₀, hs₀, hx₀⟩ := K.mem_space_iff.mp x.property
  obtain ⟨s, ⟨hs, hxs⟩, hmin⟩ :=
    Set.exists_min_image {s ∈ K.faces | (x : E) ∈ convexHull ℝ (s : Set E)}
      Finset.card (hK.subset (by intro s hs; exact hs.1)) ⟨s₀, hs₀, hx₀⟩
  refine ⟨s, hs, hxs, fun t ht hxt => ?_⟩
  have hxst : (x : E) ∈ convexHull ℝ ((s ∩ t : Finset E) : Set E) := by
    simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩
  have hne : (s ∩ t).Nonempty := by
    apply Finset.coe_nonempty.mp
    exact convexHull_nonempty_iff.mp ⟨_, hxst⟩
  have hst := K.down_closed hs Finset.inter_subset_left hne
  have heq : s ∩ t = s :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hmin _ ⟨hst, hxst⟩)
  exact heq ▸ Finset.inter_subset_right

theorem exists_star (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (x : K.space) :
    ∃ v ∈ K.vertices, x ∈ star K v := by
  obtain ⟨s, hs, hx, hmin⟩ := exists_carrier K hK x
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  refine ⟨v, ?_, fun t ht hxt => hmin t ht hxt hv⟩
  exact K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)

theorem sum_mem_convex {ι : Type*} [Fintype ι] {S : Set E} (hS : Convex ℝ S)
    {w : ι → ℝ} {z : ι → E} (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hz : ∀ i, w i ≠ 0 → z i ∈ S) : (∑ i, w i • z i) ∈ S := by
  simpa only [finsum_eq_sum_of_fintype] using
    hS.finsum_mem hw (by simpa only [finsum_eq_sum_of_fintype] using hsum) hz

/-- A convex combination of star labels and the original point lie in a common face. -/
theorem star_combination {ι : Type*} [Fintype ι]
    (K : SimplicialComplex ℝ E) (x : K.space) (z : ι → E) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (hz : ∀ i, w i ≠ 0 → x ∈ star K (z i)) :
    ∃ s ∈ K.faces, (x : E) ∈ convexHull ℝ (s : Set E) ∧
      (∑ i, w i • z i) ∈ convexHull ℝ (s : Set E) := by
  obtain ⟨s, hs, hx⟩ := K.mem_space_iff.mp x.property
  refine ⟨s, hs, hx, sum_mem_convex (convex_convexHull ℝ _) hw hsum ?_⟩
  exact fun i hi => subset_convexHull ℝ _ (hz i hi s hs hx)

end Submission.Obl.hs304_as_polyhedral_refinement
