import Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.ArrangementChains

-- Adapted from the mesh in o022, branch split/s012, Submission/Obl/Piccirillo__finitePLHomeomorphOfCompactPolygonPair/MeshCover.lean.

noncomputable section

open Set LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.CellTriangulation

open Classical

section
variable {T : Arrangement}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.cover, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cover.lean:29-108, lib 73afa41051ce.
/-- Every point of a tetrahedron lies in the hull of a chain inside its closed cell. -/
theorem cover (T : Arrangement) (x : R3) (hx : Bornology.IsBounded (Dc T x)) :
    ∃ S : Finset R3, IsChn T S ∧ (↑S : Set R3) ⊆ Dc T x ∧ x ∈ convexHull ℝ (↑S : Set R3) := by
  suffices h : ∀ n : ℕ, ∀ x : R3, Bornology.IsBounded (Dc T x) →
      (T.forms \ key T x).card = n →
      ∃ S : Finset R3, IsChn T S ∧ (↑S : Set R3) ⊆ Dc T x ∧ x ∈ convexHull ℝ (↑S : Set R3) by
    exact h _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  have hbC : rep T x ∈ Cc T x := rep_mem_Cc x
  have hbB : rep T x ∈ B T := rep_mem_B x
  by_cases hxb : x = rep T x
  · refine ⟨{rep T x}, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.coe_singleton]
      exact singleton_subset_iff.2 hbB
    · intro a ha c hc
      rw [Finset.mem_singleton] at ha hc
      subst ha
      subst hc
      exact Or.inl (self_mem_Dc _)
    · rw [Finset.coe_singleton]
      exact singleton_subset_iff.2 (Cc_subset_Dc x hbC)
    · rw [Finset.coe_singleton, convexHull_singleton]
      exact hxb
  · obtain ⟨μ, hμ1, hpD, hpC⟩ := exit_point hx hbC (self_mem_Cc x) hxb
    set b := rep T x with hb
    set p := b + μ • (x - b) with hp
    have hpt : Bornology.IsBounded (Dc T p) := hx.subset (Dc_subset_of_mem_Dc hpD)
    have hsub : key T x ⊆ key T p := by
      intro φ hφ
      obtain ⟨hφF, hφx⟩ := Finset.mem_filter.mp hφ
      exact Finset.mem_filter.mpr ⟨hφF, hpD φ hφF hφx⟩
    have hex : ∃ φ ∈ T.forms, ¬ (0 ≤ φ p ↔ 0 ≤ φ x) := by
      by_contra hcon
      push Not at hcon
      exact hpC hcon
    obtain ⟨φ, hφA, hφne⟩ := hex
    have hφp : 0 ≤ φ p := by
      by_contra h
      exact hφne ⟨fun h' => absurd h' h, fun h' => absurd (hpD φ hφA h') h⟩
    have hφx : ¬ 0 ≤ φ x := fun h => hφne ⟨fun _ => h, fun _ => hφp⟩
    have hlt : (T.forms \ key T p).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine ⟨Finset.sdiff_subset_sdiff (fun _ h => h) hsub, ?_⟩
      intro hh
      have hm : φ ∈ T.forms \ key T x :=
        Finset.mem_sdiff.mpr ⟨hφA, fun hi => hφx (Finset.mem_filter.mp hi).2⟩
      exact (Finset.mem_sdiff.mp (hh hm)).2 (Finset.mem_filter.mpr ⟨hφA, hφp⟩)
    obtain ⟨S', hS', hS'D, hpS'⟩ := ih _ hlt p hpt rfl
    have hDb : Dc T b = Dc T x := Dc_eq_of_mem_Cc hbC
    refine ⟨insert b S', ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hbB hS'.1
    · intro a ha c hc
      rcases Finset.mem_insert.1 ha with rfl | ha <;> rcases Finset.mem_insert.1 hc with rfl | hc
      · exact Or.inl (self_mem_Dc _)
      · right
        rw [hDb]
        exact Dc_subset_of_mem_Dc hpD (hS'D hc)
      · left
        rw [hDb]
        exact Dc_subset_of_mem_Dc hpD (hS'D ha)
      · exact hS'.2 a ha c hc
    · rw [Finset.coe_insert]
      exact insert_subset (Cc_subset_Dc x hbC)
        (fun s hs => Dc_subset_of_mem_Dc hpD (hS'D hs))
    · have hμ0 : 0 < μ := by linarith
      have hxeq : x = (1 - μ⁻¹) • b + μ⁻¹ • p := by
        rw [hp, smul_add, smul_smul, inv_mul_cancel₀ hμ0.ne', one_smul, sub_smul, one_smul]
        abel
      rw [hxeq]
      have h1 : b ∈ convexHull ℝ (↑(insert b S') : Set R3) :=
        subset_convexHull ℝ _ (by rw [Finset.coe_insert]; exact mem_insert _ _)
      have h2 : p ∈ convexHull ℝ (↑(insert b S') : Set R3) :=
        convexHull_mono (by rw [Finset.coe_insert]; exact subset_insert _ _) hpS'
      have hμi : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ1
      exact convex_convexHull ℝ _ h1 h2 (by linarith) (inv_nonneg.2 hμ0.le) (by ring)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_locally_finite_tetrahedra_triangulation.finite_finsets_subset, obligation o415, Submission/Obl/hs_locally_finite_tetrahedra_triangulation/Cover.lean:121-124, lib 73afa41051ce.
theorem finite_finsets_subset {A : Set R3} (hA : A.Finite) :
    {S : Finset R3 | (↑S : Set R3) ⊆ A}.Finite :=
  hA.toFinset.powerset.finite_toSet.subset (fun _ hS => Finset.mem_coe.2
    (Finset.mem_powerset.2 (fun _ hx => hA.mem_toFinset.2 (hS hx))))

end

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair.CellTriangulation
