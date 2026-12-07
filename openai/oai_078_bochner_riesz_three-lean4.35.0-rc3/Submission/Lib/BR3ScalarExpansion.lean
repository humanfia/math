import Submission.Lib.BR3ScalarExpansion.Part7

/-!
# Quantitative real scalar expansion

Adapted from: tree:wang_zahl_kakeya_dimH/o223

The scalar expansion theorem and its 199-declaration dependency closure were
inlined through the permitted LOT global search API. Each declaration retains
its returned attribution, including earlier provenance named by the source.
Owned namespaces were renamed. Missing classical scopes were made explicit.

The main result is
`Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP.arbitrary_scalar_expansion`.
-/

namespace Submission.Lib.BR3ScalarExpansion

export wz_nonconcentrated_dot_products (Covers CoverLower)
export wz_square_frostman_graph_projection.SP
  (RealFiniteFrostman SmallScalarProjection arbitrary_scalar_expansion)

-- The bin-count interface below was written for this tree's o005.


open wz_nonconcentrated_dot_products

/-- A real number lies in the radius-`δ` ball at the lower endpoint of its bin. -/
theorem dist_floor_bin_le {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    dist v (δ * (⌊v / δ⌋ : ℤ)) ≤ δ := by
  have hlo := (le_div_iff₀ hδ).mp (Int.floor_le (v / δ))
  have hhi := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (v / δ))
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

/-- Occupied bins supply a cover by the same number of radius-`δ` balls. -/
theorem exists_bin_cover {X : Type*} (F : Finset X) (f : X → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Fin (F.image (fun x => ⌊f x / δ⌋)).card → ℝ,
      Covers δ (f '' (F : Set X)) c := by
  classical
  let B := F.image (fun x => ⌊f x / δ⌋)
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  let c (j : Fin B.card) : ℝ := δ * ((e.symm j : B) : ℤ)
  refine ⟨c, ?_⟩
  intro v hv
  obtain ⟨x, hx, rfl⟩ := hv
  let b : B := ⟨⌊f x / δ⌋, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  apply Set.mem_iUnion.mpr
  refine ⟨e b, ?_⟩
  simpa only [Metric.mem_closedBall, c, Equiv.symm_apply_apply, b] using dist_floor_bin_le hδ (f x)

/-- Covering-number lower bounds imply lower bounds on occupied scale bins. -/
theorem CoverLower.bin_count {X : Type*} (F : Finset X) (f : X → ℝ)
    {δ N : ℝ} (hδ : 0 < δ) (h : CoverLower δ (f '' (F : Set X)) N) :
    N ≤ ((F.image (fun x => ⌊f x / δ⌋)).card : ℝ) := by
  classical
  obtain ⟨c, hc⟩ := exists_bin_cover F f hδ
  exact h _ c hc

/-- The reused scalar expansion theorem in the occupied-bin vocabulary. -/
theorem scalar_bin_expansion (ε b β : ℝ) (hε : 0 < ε) (hb : 0 < b) (hβ : 0 < β) :
    ∃ η δ₀ : ℝ, 0 < η ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ δ σ τ α C : ℝ, 0 < δ → δ ≤ δ₀ → b ≤ σ → β ≤ τ →
        0 ≤ α → α ≤ 1 - ε → 1 ≤ C → C ≤ δ ^ (-η) →
        ∀ A S : Finset ℝ, A.Nonempty → S.Nonempty →
          (∀ s ∈ S, s ∈ Set.Icc (0 : ℝ) 1) →
          wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C σ A →
          wz_square_frostman_graph_projection.SP.RealFiniteFrostman δ C τ S →
          (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → δ ≤ dist a a') →
          (A.card : ℝ) ≤ δ ^ (-α - η) →
          ∃ t ∈ S, δ ^ (-η) * (A.card : ℝ) ≤
            (((A ×ˢ A).image (fun p : ℝ × ℝ => ⌊(p.1 + t * p.2) / δ⌋)).card : ℝ) := by
  classical
  obtain ⟨η, D, hη, hD, hD1, h⟩ :=
    wz_square_frostman_graph_projection.SP.arbitrary_scalar_expansion ε b β hε hb hβ
  refine ⟨η, D, hη, hD, hD1, ?_⟩
  intro δ σ τ α C hδ hδD hσ hτ hα hαmax hC hCb A S hA hS hSb hAF hSF hsep hAc
  obtain ⟨t, ht, hcover⟩ := h δ σ τ α C hδ hδD hσ hτ hα hαmax hC hCb
    A S hA hS hSb hAF hSF hsep hAc
  exact ⟨t, ht, CoverLower.bin_count (A ×ˢ A)
    (fun p : ℝ × ℝ => p.1 + t * p.2) hδ hcover⟩


end Submission.Lib.BR3ScalarExpansion
