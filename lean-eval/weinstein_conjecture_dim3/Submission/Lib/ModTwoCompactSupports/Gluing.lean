import Submission.Lib.RelativeModTwoChains

-- Adapted from: here:o035

/-! # Gluing fillings over two closed sets by subdivision -/

namespace Submission.Lib.ModTwoCompactSupports

open Set Filter Function Topology
open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains Submission.Lib.ModTwoCech

open scoped Submission.Lib.ModTwoSingularChains.SimplexSet

noncomputable section

variable {X : Type*} [TopologicalSpace X]

private theorem homotopy_carried {S : Set X} {n : ℕ} {c : Chains X n} (hc : c ∈ carried S n)
    (k : ℕ) : subdivisionHomotopy X k n c ∈ carried S (n+1) := by
  rw [← range_induced_subtype] at hc ⊢
  obtain ⟨b, rfl⟩ := hc
  exact ⟨_, inducedChain_subdivisionHomotopy _ _ _ _⟩

private theorem exists_subdivision_carried_sup {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    {n : ℕ} {c : Chains X n} (hc : c ∈ carried (U ∪ V) n) :
    ∃ k, subdivision X k n c ∈ carried U n ⊔ carried V n := by
  classical
  let W := U ∪ V
  let W' : Fin 2 → Set W := ![Subtype.val ⁻¹' U, Subtype.val ⁻¹' V]
  let cover : Cover W := {
    size := 2, patch := W'
    isOpen_patch := fun i => by fin_cases i <;>
      first | exact hU.preimage continuous_subtype_val | exact hV.preimage continuous_subtype_val
    cover := fun x => x.2.elim (fun h => ⟨0,h⟩) (fun h => ⟨1,h⟩) }
  rw [← range_induced_subtype] at hc
  obtain ⟨b, rfl⟩ := hc
  obtain ⟨k, hk⟩ := (eventually_chain_small cover n b).exists
  refine ⟨k, ?_⟩
  rw [← inducedChain_subdivision]
  apply on_smallChains (P := (carried U n ⊔ carried V n).comap (inducedChain (subtypeMap W) n)) _ hk
  rintro σ ⟨i, hi⟩
  change inducedChain (subtypeMap W) n (simplexChain W n σ) ∈ carried U n ⊔ carried V n
  rw [inducedChain_simplex]
  fin_cases i
  · exact (le_sup_left : carried U n ≤ _) (Finsupp.single_mem_supported F 1 hi)
  · exact (le_sup_right : carried V n ≤ _) (Finsupp.single_mem_supported F 1 hi)

/-- Excision in chain form. Subdivide inside the union, and absorb the homotopy
of the already small boundary into the new small chain. -/
theorem excise_chain {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {n : ℕ}
    (c : Chains X (n+1)) (hc : c ∈ carried (U ∪ V) (n+1))
    (hd : bd X n c ∈ carried U n ⊔ carried V n) :
    ∃ b ∈ carried (U ∪ V) (n+2), c - bd X (n+1) b ∈ carried U (n+1) ⊔ carried V (n+1) := by
  obtain ⟨k, hk⟩ := exists_subdivision_carried_sup hU hV hc
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hd
  have hH : subdivisionHomotopy X k n (bd X n c) ∈ carried U (n+1) ⊔ carried V (n+1) := by
    rw [← huv, map_add]
    exact Submodule.add_mem_sup (homotopy_carried hu k) (homotopy_carried hv k)
  refine ⟨_, homotopy_carried hc k, ?_⟩
  have he := subdivisionHomotopy_boundary k n c
  have eq : c - bd X (n+1) (subdivisionHomotopy X k (n+1) c) =
      subdivision X k (n+1) c + subdivisionHomotopy X k n (bd X n c) := by
    linear_combination (norm := abel) -he
  rw [eq]
  exact Submodule.add_mem _ hk hH

theorem bd_of_relBoundary {K : Set X} {n : ℕ} {c : Chains X (n+1)}
    (hc : c ∈ relBoundaries K (n+1)) : bd X n c ∈ carried Kᶜ n := by
  obtain ⟨b, hb⟩ := mem_relBoundaries.mp hc
  simpa only [map_sub, bd_bd, sub_zero] using bd_carried hb

/-- Fillings on two closed sets glue if their difference bounds over the intersection.
The resulting filling induces the originally prescribed classes on both closed sets. -/
theorem glue_fillings {K L : Set X} (hK : IsClosed K) (hL : IsClosed L) {n : ℕ}
    (z : Chains X n) (p q : Chains X (n+1))
    (hp : z - bd X n p ∈ carried Kᶜ n) (hq : z - bd X n q ∈ carried Lᶜ n)
    (he : p - q ∈ relBoundaries (K ∩ L) (n+1)) :
    ∃ c : Chains X (n+1), z - bd X n c ∈ carried (K ∪ L)ᶜ n ∧
      c - p ∈ relBoundaries K (n+1) ∧ c - q ∈ relBoundaries L (n+1) := by
  obtain ⟨d, hd⟩ := mem_relBoundaries.mp he
  rw [compl_inter] at hd
  let e := p - q - bd X (n+1) d
  have he' : bd X n e = -(z - bd X n p) + (z - bd X n q) := by
    simp only [e, map_sub, bd_bd, sub_zero]; abel
  have hes : bd X n e ∈ carried Kᶜ n ⊔ carried Lᶜ n := by
    rw [he']
    exact Submodule.add_mem_sup ((carried Kᶜ n).neg_mem hp) hq
  obtain ⟨b, _, hb⟩ := excise_chain hK.isOpen_compl hL.isOpen_compl e hd hes
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hb
  let c := p - u
  have hpc : c - p ∈ relBoundaries K (n+1) := by
    apply (le_sup_right : carried Kᶜ _ ≤ _)
    simpa [c] using (carried Kᶜ (n+1)).neg_mem hu
  have hqc : c - q ∈ relBoundaries L (n+1) := by
    refine mem_relBoundaries.mpr ⟨d+b, ?_⟩
    have h : c - q - bd X (n+1) (d+b) = v := by
      dsimp [e] at huv
      dsimp [c]
      rw [map_add]
      linear_combination (norm := abel) -huv
    rw [h]
    exact hv
  refine ⟨c, ?_, hpc, hqc⟩
  rw [compl_union, carried_inter]
  constructor
  · have h := (carried Kᶜ n).sub_mem hp (bd_of_relBoundary hpc)
    rwa [map_sub, sub_sub_sub_cancel_right] at h
  · have h := (carried Lᶜ n).sub_mem hq (bd_of_relBoundary hqc)
    rwa [map_sub, sub_sub_sub_cancel_right] at h

/-- Vanishing of a positive-degree relative homology group of (X, X minus K). -/
def RelativeVanishes (K : Set X) (n : ℕ) : Prop :=
  ∀ c : Chains X (n+1), bd X n c ∈ carried Kᶜ n → c ∈ relBoundaries K (n+1)

/-- The relative Mayer–Vietoris sequence at the union, expressed as a boundary criterion. -/
theorem relBoundary_union {K L : Set X} (hK : IsClosed K) (hL : IsClosed L) {n : ℕ}
    (hvan : RelativeVanishes (K ∩ L) n) (z : Chains X n)
    (hp : z ∈ relBoundaries K n) (hq : z ∈ relBoundaries L n) : z ∈ relBoundaries (K ∪ L) n := by
  obtain ⟨p, hp⟩ := mem_relBoundaries.mp hp
  obtain ⟨q, hq⟩ := mem_relBoundaries.mp hq
  have h : bd X n (p - q) ∈ carried (K ∩ L)ᶜ n := by
    rw [compl_inter, map_sub, show bd X n p - bd X n q = (z-bd X n q) - (z-bd X n p) by abel]
    exact (carried _ n).sub_mem (carried_mono subset_union_right n hq) (carried_mono subset_union_left n hp)
  obtain ⟨c, hc, _⟩ := glue_fillings hK hL z p q hp hq (hvan _ h)
  exact mem_relBoundaries.mpr ⟨c, hc⟩

theorem carried_compl_iff_pointwise {K : Set X} {n : ℕ} {c : Chains X n} :
    c ∈ carried Kᶜ n ↔ ∀ x ∈ K, c ∈ carried ({x}ᶜ : Set X) n := by
  constructor
  · intro h x hx
    exact carried_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) _ h
  · intro h σ hσ t hmem
    exact h _ hmem hσ t rfl

/-- The support of a finite singular chain is closed in a Hausdorff space. -/
theorem isOpen_point_avoidance [T2Space X] {n : ℕ} (c : Chains X n) :
    IsOpen {x : X | c ∈ carried ({x}ᶜ : Set X) n} := by
  classical
  have he : {x : X | c ∈ carried ({x}ᶜ : Set X) n} = (⋃ σ ∈ c.support, range (⇑σ))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_carried, mem_compl_iff, mem_iUnion, mem_range, mem_singleton_iff, not_exists]
  rw [he]
  exact (c.support.finite_toSet.isClosed_biUnion (fun σ _ => (isCompact_range σ.continuous).isClosed)).isOpen_compl

theorem isOpen_point_relBoundary [T2Space X] {n : ℕ} (c : Chains X n) :
    IsOpen {x : X | c ∈ relBoundaries {x} n} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨b, hb⟩ := mem_relBoundaries.mp hx
  filter_upwards [(isOpen_point_avoidance _).eventually_mem hb] with y hy
  exact mem_relBoundaries.mpr ⟨b, hy⟩

/-- Induction over a compact set with compact intermediate pieces contained in that set. -/
theorem compact_union_induction {K : Set X} (hK : IsCompact K) (P : Set X → Prop)
    (he : P ∅)
    (hu : ∀ S T, IsCompact S → IsCompact T → S ⊆ K → T ⊆ K → P S → P T → P (S ∪ T))
    (hl : ∀ x ∈ K, ∃ L ∈ 𝓝[K] x, L ⊆ K ∧ IsCompact L ∧ P L) : P K := by
  let Q (s : Set X) := ∃ L : Set X, s ⊆ L ∧ L ⊆ K ∧ IsCompact L ∧ P L
  have h : Q K := by
    apply hK.induction_on (p := Q) ⟨∅, Subset.rfl, empty_subset _, isCompact_empty, he⟩
    · rintro S T hST ⟨L, hTL, hLK, hc, h⟩
      exact ⟨L, hST.trans hTL, hLK, hc, h⟩
    · rintro S T ⟨A, hSA, hAK, hcA, hA⟩ ⟨B, hTB, hBK, hcB, hB⟩
      exact ⟨_, union_subset_union hSA hTB, union_subset hAK hBK,
        hcA.union hcB, hu _ _ hcA hcB hAK hBK hA hB⟩
    · intro x hx
      obtain ⟨L, hn, hLK, hc, hP⟩ := hl x hx
      exact ⟨L, hn, L, Subset.rfl, hLK, hc, hP⟩
  obtain ⟨_, h₁, h₂, _, hP⟩ := h
  exact Subset.antisymm h₁ h₂ ▸ hP

variable [T2Space X] [LocallyCompactSpace X]

private theorem exists_compact_within_nhds {K W : Set X} (hK : IsCompact K) {x : X} (_hx : x ∈ K)
    (hW : W ∈ 𝓝[K] x) : ∃ L ∈ 𝓝[K] x, L ⊆ K ∧ IsCompact L ∧ L ⊆ W := by
  obtain ⟨W', hW', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
  obtain ⟨V, hVW', hV, hxV⟩ := mem_nhds_iff.mp hW'
  have hVW : V ∩ K ⊆ W := (inter_subset_inter hVW' Subset.rfl).trans hsub
  obtain ⟨C, hC, hxC, hCV⟩ := exists_compact_subset hV hxV
  refine ⟨C ∩ K, inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxC))
    self_mem_nhdsWithin, inter_subset_right, hC.inter_right hK.isClosed, ?_⟩
  exact (inter_subset_inter hCV Subset.rfl).trans hVW

/-- When relative homology in the next degree vanishes on compact sets, relative
boundaries on a compact set are detected by restriction to its points. -/
theorem relBoundary_of_pointwise {K : Set X} (hK : IsCompact K) {n : ℕ} (z : Chains X n)
    (hvan : ∀ L : Set X, IsCompact L → L ⊆ K → RelativeVanishes L n)
    (hz : ∀ x ∈ K, z ∈ relBoundaries {x} n) : z ∈ relBoundaries K n := by
  apply compact_union_induction hK (fun L => z ∈ relBoundaries L n)
  · exact (le_sup_right : carried _ _ ≤ _) (carried_compl_iff_pointwise.mpr (by simp))
  · intro S T hS hT hSK _ h₁ h₂
    exact relBoundary_union hS.isClosed hT.isClosed
      (hvan _ (hS.inter_right hT.isClosed) (inter_subset_left.trans hSK)) z h₁ h₂
  · intro x hx
    obtain ⟨b, hb⟩ := mem_relBoundaries.mp (hz x hx)
    obtain ⟨L, hn, hLK, hc, hL⟩ := exists_compact_within_nhds hK hx
      (mem_nhdsWithin_of_mem_nhds ((isOpen_point_avoidance _).mem_nhds hb))
    exact ⟨L, hn, hLK, hc, mem_relBoundaries.mpr ⟨b, carried_compl_iff_pointwise.mpr (fun _ hy => hL hy)⟩⟩

/-- Local fillings of a chain, with locally agreeing relative classes, glue to a single
filling modulo the complement of a compact set. The only dimension input is vanishing
of relative homology two degrees above the chain on compact subsets. -/
theorem compact_filling_descent {K : Set X} (hK : IsCompact K) {n : ℕ} (z : Chains X n)
    (t : X → Chains X (n+1))
    (hloc : ∀ x ∈ K, ∃ b : Chains X (n+1), ∀ᶠ y in 𝓝[K] x,
      z - bd X n b ∈ carried ({y}ᶜ : Set X) n ∧ b - t y ∈ relBoundaries {y} (n+1))
    (hvan : ∀ L : Set X, IsCompact L → L ⊆ K → RelativeVanishes L (n+1)) :
    ∃ b : Chains X (n+1), z - bd X n b ∈ carried Kᶜ n ∧
      ∀ x ∈ K, b - t x ∈ relBoundaries {x} (n+1) := by
  apply compact_union_induction hK (fun L => ∃ b : Chains X (n+1), z - bd X n b ∈ carried Lᶜ n ∧
    ∀ x ∈ L, b - t x ∈ relBoundaries {x} (n+1))
  · exact ⟨0, carried_compl_iff_pointwise.mpr (by simp), by simp⟩
  · rintro S T hS hT hSK _ ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
    have he : p - q ∈ relBoundaries (S ∩ T) (n+1) := by
      apply relBoundary_of_pointwise (hS.inter_right hT.isClosed) _
        (fun L hL hLS => hvan L hL (hLS.trans (inter_subset_left.trans hSK)))
      intro y hy
      have h := (relBoundaries {y} (n+1)).sub_mem (hp' y hy.1) (hq' y hy.2)
      rwa [sub_sub_sub_cancel_right] at h
    obtain ⟨b, hb, hbS, hbT⟩ := glue_fillings hS.isClosed hT.isClosed z p q hp hq he
    refine ⟨b, hb, fun y hy => ?_⟩
    rcases hy with hy | hy
    · have h := (relBoundaries {y} _).add_mem (relBoundaries_anti (singleton_subset_iff.mpr hy) _ hbS) (hp' y hy)
      simpa only [sub_add_sub_cancel] using h
    · have h := (relBoundaries {y} _).add_mem (relBoundaries_anti (singleton_subset_iff.mpr hy) _ hbT) (hq' y hy)
      simpa only [sub_add_sub_cancel] using h
  · intro x hx
    obtain ⟨b, hb⟩ := hloc x hx
    obtain ⟨L, hL, hLK, hcL, hsub⟩ := exists_compact_within_nhds hK hx hb
    exact ⟨L, hL, hLK, hcL, b, carried_compl_iff_pointwise.mpr (fun _ hy => (hsub hy).1),
      fun _ hy => (hsub hy).2⟩

end

end Submission.Lib.ModTwoCompactSupports
