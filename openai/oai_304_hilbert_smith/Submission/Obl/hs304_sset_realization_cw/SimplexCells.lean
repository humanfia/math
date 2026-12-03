import Submission.Obl.hs304_sset_realization_cw.SimplexBall
import Submission.Obl.hs304_sset_realization_cw.DiskCells
import Submission.Obl.hs304_sset_realization_cw.CompactEmbedding

noncomputable section

open Set Metric Topology Convexity

namespace Submission.Obl.hs304_sset_realization_cw

/-- Restrict the ball coordinates to strictly positive barycentric coordinates. -/
def simplexOpenBallHomeomorph (n : ℕ) :
    ball (0 : Fin n → ℝ) 1 ≃ₜ
      {t : StdSimplex ℝ (Fin (n + 1)) // ∀ i, 0 < t.weights i} where
  toFun x :=
    ⟨simplexBallHomeomorph n ⟨x.1, ball_subset_closedBall x.2⟩,
      (simplexBallHomeomorph_pos_iff n _).mp x.2⟩
  invFun t :=
    ⟨(simplexBallHomeomorph n).symm t.1,
      (simplexBallHomeomorph_pos_iff n _).mpr (by
        rw [(simplexBallHomeomorph n).apply_symm_apply]
        exact t.2)⟩
  left_inv x := by
    apply Subtype.ext
    exact congrArg (fun z : closedBall (0 : Fin n → ℝ) 1 ↦ z.1)
      ((simplexBallHomeomorph n).symm_apply_apply
      ⟨x.1, ball_subset_closedBall x.2⟩)
  right_inv t := by
    apply Subtype.ext
    exact (simplexBallHomeomorph n).apply_symm_apply t.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (simplexBallHomeomorph n).continuous.comp
      (continuous_subtype_val.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      ((simplexBallHomeomorph n).symm.continuous.comp continuous_subtype_val)

universe u

variable {Y : Type u} [TopologicalSpace Y] {A : ℕ → Type u}
variable (f : (n : ℕ) → A n → C(StdSimplex ℝ (Fin (n + 1)), Y))

/-- Change a simplex characteristic map into a disk characteristic map. -/
def simplexDiskMap (n : ℕ) (i : A n) : C(closedBall (0 : Fin n → ℝ) 1, Y) :=
  (f n i).comp ⟨simplexBallHomeomorph n, (simplexBallHomeomorph n).continuous⟩

lemma simplexDiskMap_range (n : ℕ) (i : A n) :
    Set.range (simplexDiskMap f n i) = Set.range (f n i) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨simplexBallHomeomorph n x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(simplexBallHomeomorph n).symm x, ?_⟩
    change f n i (simplexBallHomeomorph n ((simplexBallHomeomorph n).symm x)) = f n i x
    rw [(simplexBallHomeomorph n).apply_symm_apply]

lemma simplexDiskMap_openRange (n : ℕ) (i : A n) :
    Set.range (fun x : ball (0 : Fin n → ℝ) 1 ↦
      simplexDiskMap f n i ⟨x.1, ball_subset_closedBall x.2⟩) =
        f n i '' {p | ∀ j, 0 < p.weights j} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨simplexBallHomeomorph n ⟨x.1, ball_subset_closedBall x.2⟩,
      (simplexBallHomeomorph_pos_iff n _).mp x.2, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨(simplexOpenBallHomeomorph n).symm ⟨p, hp⟩, ?_⟩
    exact congrArg (fun t : {p : StdSimplex ℝ (Fin (n + 1)) // ∀ j, 0 < p.weights j} ↦
      f n i t.1) ((simplexOpenBallHomeomorph n).apply_symm_apply ⟨p, hp⟩)

/-- Transfer simplex-cell data to characteristic disks. -/
def diskCellPresentationOfSimplexMaps [T2Space Y]
    (hinj : ∀ n i, InjOn (f n i) {p | ∀ j, 0 < p.weights j})
    (hsat : ∀ n i, (f n i) ⁻¹' (f n i '' {p | ∀ j, 0 < p.weights j}) =
      {p | ∀ j, 0 < p.weights j})
    (hdisjoint : (univ : Set (Σ n, A n)).PairwiseDisjoint
      (fun ni ↦ f ni.1 ni.2 '' {p | ∀ j, 0 < p.weights j}))
    (hboundary : ∀ n i, ∃ I : (m : ℕ) → Finset (A m),
      MapsTo (f n i) {p | ∀ j, 0 < p.weights j}ᶜ
        (⋃ (m < n) (j ∈ I m), Set.range (f m j)))
    (hclosed : ∀ S : Set Y, (∀ n i, IsClosed ((f n i) ⁻¹' S)) → IsClosed S)
    (hcover : (⋃ n, ⋃ i, f n i '' {p | ∀ j, 0 < p.weights j}) = univ) :
    DiskCellPresentation Y A where
  characteristic := simplexDiskMap f
  embedding n i := by
    have he : IsEmbedding (fun p : {p : StdSimplex ℝ (Fin (n + 1)) //
        ∀ j, 0 < p.weights j} ↦ f n i p.1) :=
      isEmbedding_on_saturated (f n i).continuous (hinj n i) (hsat n i)
    exact he.comp (simplexOpenBallHomeomorph n).isEmbedding
  disjoint := by
    simp_rw [simplexDiskMap_openRange]
    exact hdisjoint
  boundary n i := by
    obtain ⟨I, hI⟩ := hboundary n i
    refine ⟨I, fun x hx ↦ ?_⟩
    simp_rw [simplexDiskMap_range]
    apply hI
    obtain ⟨j, hj⟩ := (simplexBallHomeomorph_boundary_iff n x).mp hx
    intro hp
    have h := hp j
    change 0 < (simplexBallHomeomorph n x).weights j at h
    rw [hj] at h
    exact (lt_self_iff_false 0).mp h
  closed S hS := by
    apply hclosed S
    intro n i
    have h := (hS n i).preimage (simplexBallHomeomorph n).symm.continuous
    have heq : (simplexBallHomeomorph n).symm ⁻¹' (simplexDiskMap f n i ⁻¹' S) =
        f n i ⁻¹' S := by
      ext p
      change f n i (simplexBallHomeomorph n ((simplexBallHomeomorph n).symm p)) ∈ S ↔
        f n i p ∈ S
      rw [(simplexBallHomeomorph n).apply_symm_apply]
    exact heq ▸ h
  cover := by
    simp_rw [simplexDiskMap_range]
    apply subset_antisymm (subset_univ _)
    rw [← hcover]
    exact iUnion_mono fun n ↦ iUnion_mono fun i ↦ image_subset_range _ _

end Submission.Obl.hs304_sset_realization_cw
