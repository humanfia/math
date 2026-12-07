import Submission.Lib.ModTwoCompactSupports.Gluing

-- Adapted from: here:o035

/-! # Vanishing of relative homology above the local dimension -/

namespace Submission.Lib.ModTwoCompactSupports

open Set Filter Topology Function Metric
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains

variable {X : Type*} [TopologicalSpace X]

/-- Relative homology with support on K vanishes in degrees greater than d. -/
def VanishesAbove (K : Set X) (d : ℕ) := ∀ n ≥ d, RelativeVanishes K n

theorem vanishesAbove_empty (d : ℕ) : VanishesAbove (∅ : Set X) d := by
  intro n _ c _
  exact (le_sup_right : carried _ _ ≤ _) (carried_compl_iff_pointwise.mpr (by simp))

theorem vanishesAbove_union {K L : Set X} {d : ℕ} (hK : IsClosed K) (hL : IsClosed L)
    (h₁ : VanishesAbove K d) (h₂ : VanishesAbove L d) (h₁₂ : VanishesAbove (K ∩ L) d) :
    VanishesAbove (K ∪ L) d := by
  intro n hn c hc
  have hK' := carried_mono (compl_subset_compl.mpr (subset_union_left : K ⊆ K ∪ L)) _ hc
  have hL' := carried_mono (compl_subset_compl.mpr (subset_union_right : L ⊆ K ∪ L)) _ hc
  exact relBoundary_union hK hL (h₁₂ _ (by omega)) c (h₁ _ hn _ hK') (h₂ _ hn _ hL')

/-- Vanishing extends from an intersection-stable family of closed sets to its finite unions. -/
theorem vanishesAbove_biUnion {ι : Type*} (t : Finset ι) (K : ι → Set X) {B : Set (Set X)}
    (hm : ∀ i, K i ∈ B) (hc : ∀ S ∈ B, IsClosed S) (hi : ∀ S ∈ B, ∀ T ∈ B, S ∩ T ∈ B)
    {d : ℕ} (hv : ∀ S ∈ B, VanishesAbove S d) :
    VanishesAbove (⋃ i ∈ t, K i) d := by
  classical
  have aux (u : Finset ι) : IsClosed (⋃ i ∈ u, K i) ∧ VanishesAbove (⋃ i ∈ u, K i) d ∧
      ∀ S ∈ B, VanishesAbove (S ∩ ⋃ i ∈ u, K i) d := by
    induction u using Finset.induction_on with
    | empty => simp [vanishesAbove_empty]
    | insert a u ha ih =>
      rw [Finset.set_biUnion_insert]
      obtain ⟨hC, h, hI⟩ := ih
      have haC := hc _ (hm a)
      refine ⟨haC.union hC, vanishesAbove_union haC hC (hv _ (hm _)) h (hI _ (hm _)), ?_⟩
      intro S hS
      rw [inter_union_distrib_left]
      apply vanishesAbove_union ((hc _ hS).inter haC) ((hc _ hS).inter hC) (hv _ (hi _ hS _ (hm _))) (hI _ hS)
      rw [inter_inter_inter_comm, inter_self]
      simpa [inter_assoc] using hI _ (hi _ hS _ (hm a))
  exact (aux t).2.1

variable [T2Space X]

/-- If the neighborhood basis in O consists of compact sets with the intersection and
vanishing properties, then every compact subset of O has the same vanishing. For each
relative cycle one chooses the finite union inside the complement of its boundary. -/
theorem vanishesAbove_of_basis {O : Set X} (B : Set (Set X))
    (hb : ∀ x ∈ O, ∀ U ∈ 𝓝 x, ∃ S ∈ B, S ∈ 𝓝 x ∧ S ⊆ U)
    (hc : ∀ S ∈ B, IsCompact S) (hi : ∀ S ∈ B, ∀ T ∈ B, S ∩ T ∈ B)
    {d : ℕ} (hv : ∀ S ∈ B, VanishesAbove S d) {K : Set X} (hK : IsCompact K) (hKO : K ⊆ O) :
    VanishesAbove K d := by
  classical
  intro n hn c hcK
  let D := {x : X | bd X n c ∈ carried ({x}ᶜ : Set X) n}
  have hD : IsOpen D := isOpen_point_avoidance _
  have hKD : K ⊆ D := fun x hx => (carried_compl_iff_pointwise.mp hcK) x hx
  choose S hSB hSn hSD using fun x : K => hb x.1 (hKO x.2) D (hD.mem_nhds (hKD x.2))
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => interior (S x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (hSn ⟨x,hx⟩)⟩)
  let L := ⋃ i ∈ t, S i
  have hKL : K ⊆ L := ht.trans (iUnion₂_mono fun _ _ => interior_subset)
  have hLD : L ⊆ D := iUnion₂_subset fun i _ => hSD i
  have hVL := vanishesAbove_biUnion t S hSB (fun S h => (hc S h).isClosed) hi hv
  exact relBoundaries_anti hKL _ (hVL n hn c (carried_compl_iff_pointwise.mpr fun _ h => hLD h))

/-- Transfer vanishing on arbitrary chart-contained compacta to all compact sets. -/
theorem vanishesAbove_of_locally [LocallyCompactSpace X] (d : ℕ)
    (hlocal : ∀ x : X, ∃ O ∈ 𝓝 x, ∀ K : Set X, IsCompact K → K ⊆ O → VanishesAbove K d)
    {K : Set X} (hK : IsCompact K) : VanishesAbove K d := by
  classical
  let B := {S : Set X | IsCompact S ∧ ∀ T : Set X, IsCompact T → T ⊆ S → VanishesAbove T d}
  apply vanishesAbove_of_basis (O := univ) B _ (fun S hS => hS.1) _ (fun S hS => hS.2 S hS.1 Subset.rfl)
    hK (subset_univ _)
  · intro x _ U hxU
    obtain ⟨O, hxO, hO⟩ := hlocal x
    obtain ⟨W, hW, ho, hxW⟩ := mem_nhds_iff.mp (inter_mem hxU hxO)
    obtain ⟨C, hc, hxC, hCW⟩ := exists_compact_subset ho hxW
    exact ⟨C, ⟨hc, fun T hT hTC => hO _ hT (hTC.trans (hCW.trans (hW.trans inter_subset_right)))⟩,
      mem_interior_iff_mem_nhds.mp hxC, hCW.trans (hW.trans inter_subset_left)⟩
  · intro S hS T hT
    exact ⟨hS.1.inter_right hT.1.isClosed, fun R hR hRST => hS.2 _ hR (hRST.trans inter_subset_left)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Convex compact subsets of one chart suffice to test high-degree vanishing
for arbitrary compact supports in that chart. -/
theorem vanishesAbove_in_chart (e : OpenPartialHomeomorph X E) (d : ℕ)
    (hv : ∀ C : Set E, IsCompact C → Convex ℝ C → C ⊆ e.target → VanishesAbove (e.symm '' C) d)
    {K : Set X} (hK : IsCompact K) (hK' : K ⊆ e.source) : VanishesAbove K d := by
  classical
  let B := {S : Set X | ∃ C : Set E, IsCompact C ∧ Convex ℝ C ∧ C ⊆ e.target ∧ e.symm '' C = S}
  apply vanishesAbove_of_basis B _ _ _ _ hK hK'
  · intro x hx U hU
    have hxt := e.map_source hx
    have hU' : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
      (e.continuousAt_symm hxt) (by simpa only [e.left_inv hx] using hU)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds hxt) hU')
    let C := closedBall (e x) (r/2)
    have hC : C ⊆ e.target ∩ e.symm ⁻¹' U := (closedBall_subset_ball (by linarith : r/2 < r)).trans hball
    have hCt := hC.trans inter_subset_left
    refine ⟨e.symm '' C, ⟨C, isCompact_closedBall .., convex_closedBall .., hCt, rfl⟩, ?_,
      image_subset_iff.mpr (hC.trans inter_subset_right)⟩
    rw [e.symm_image_eq_source_inter_preimage hCt]
    exact inter_mem (e.open_source.mem_nhds hx) (e.continuousAt hx (closedBall_mem_nhds _ (by positivity)))
  · rintro _ ⟨C, hC, _, hCt, rfl⟩
    exact hC.image_of_continuousOn (e.symm.continuousOn.mono hCt)
  · rintro _ ⟨C, hC, hvC, hCt, rfl⟩ _ ⟨D, hD, hvD, hDt, rfl⟩
    exact ⟨C ∩ D, hC.inter_right hD.isClosed, hvC.inter hvD, inter_subset_left.trans hCt,
      e.symm.injOn.image_inter hCt hDt⟩
  · rintro _ ⟨C, hC, hvC, hCt, rfl⟩
    exact hv C hC hvC hCt

end Submission.Lib.ModTwoCompactSupports
