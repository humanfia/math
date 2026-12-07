import Submission.Obl.hs304_attached_high_disks_relative_compression.Avoidance
import Submission.Obl.hs304_attached_high_disks_relative_compression.Radial

noncomputable section

namespace Submission.Obl.hs304_attached_high_disks_relative_compression

open Set Topology

/-- Restrict the fixed subset of a relative homotopy. -/
theorem homotopicRel_mono {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    {g q : C(K, Y)} {A B : Set K} (hAB : A ⊆ B) (H : g.HomotopicRel q B) :
    g.HomotopicRel q A :=
  ⟨{toHomotopy := H.some.toHomotopy, prop' := fun t _x hx => H.some.eq_fst t (hAB hx)}⟩

namespace DiskAttachment

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
  (c : DiskAttachment f)

/-- Remove the finitely many open cells met by a cube. -/
theorem compress_finite_cells {k : ℕ} (hd : ∀ i, k < c.dim i)
    (S : Finset c.ι) (g : C(CubeSpace k, Y))
    (hs : ∀ x i, g x ∈ c.openCell i → i ∈ S) :
    ∃ q : C(CubeSpace k, Y), g.HomotopicRel q (g ⁻¹' Set.range f) ∧
      ∀ x, q x ∈ Set.range f := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨g, ContinuousMap.HomotopicRel.refl _, ?_⟩
    intro x
    obtain h | ⟨i, z, hz⟩ := c.cover (g x)
    · exact h
    · exact False.elim (Finset.notMem_empty i (hs x i ⟨z, hz⟩))
  | @insert i S hi ih =>
    obtain ⟨g₁, H₁, hcentre, hpoint₁⟩ := c.avoid_cell_center i (hd i) g
    obtain ⟨g₂, H₂, hcell, hpoint₂⟩ := c.remove_cell_of_avoids_center i g₁ hcentre
    have hs₂ : ∀ x j, g₂ x ∈ c.openCell j → j ∈ S := by
      intro x j hx
      have hji : j ≠ i := by rintro rfl; exact hcell x hx
      have hx₁ : g₁ x ∈ c.openCell j := by
        obtain heq | hbase := hpoint₂ x
        · exact heq ▸ hx
        · exact False.elim ((c.disjoint_openCell_base j).notMem_of_mem_left hx hbase)
      have hx₀ : g x ∈ c.openCell j := by
        obtain heq | hnew := hpoint₁ x
        · exact heq ▸ hx₁
        · exact False.elim (Set.disjoint_left.mp (c.disjoint_openCell hji) hx₁ hnew)
      exact (Finset.mem_insert.mp (hs x j hx₀)).resolve_left hji
    obtain ⟨q, H₃, hq⟩ := ih g₂ hs₂
    have hA₁ : g ⁻¹' Set.range f ⊆ g₁ ⁻¹' Set.range f := by
      intro x hx
      change g₁ x ∈ Set.range f
      rw [← H₁.fst_eq_snd hx]
      exact hx
    have H₁₂ := H₁.trans (homotopicRel_mono hA₁ H₂)
    have hA₂ : g ⁻¹' Set.range f ⊆ g₂ ⁻¹' Set.range f := by
      intro x hx
      change g₂ x ∈ Set.range f
      rw [← H₁₂.fst_eq_snd hx]
      exact hx
    exact ⟨q, H₁₂.trans (homotopicRel_mono hA₂ H₃), hq⟩

/-- Relative compression of a cube, with a lift through the embedded base. -/
theorem compress_cube {k : ℕ} (hd : ∀ i, k < c.dim i)
    (hf : IsEmbedding f) (g : C(CubeSpace k, Y)) :
    ∃ h : C(CubeSpace k, X), g.HomotopicRel (f.comp h) (g ⁻¹' Set.range f) := by
  classical
  have hfin := c.finite_cells_meeting_compact (isCompact_range g.continuous)
  let S : Finset c.ι := hfin.toFinset
  have hs : ∀ x i, g x ∈ c.openCell i → i ∈ S := by
    intro x i hx
    exact hfin.mem_toFinset.mpr ⟨g x, ⟨x, rfl⟩, hx⟩
  obtain ⟨q, H, hq⟩ := c.compress_finite_cells hd S g hs
  let hfun : CubeSpace k → X := fun x => (hq x).choose
  have hfeq : f ∘ hfun = q := funext (fun x => (hq x).choose_spec)
  have hcont : Continuous hfun := hf.isInducing.continuous_iff.mpr (hfeq ▸ q.continuous)
  let h : C(CubeSpace k, X) := ⟨hfun, hcont⟩
  have heq : f.comp h = q := ContinuousMap.ext (fun x => (hq x).choose_spec)
  exact ⟨h, heq ▸ H⟩

end DiskAttachment

end Submission.Obl.hs304_attached_high_disks_relative_compression
