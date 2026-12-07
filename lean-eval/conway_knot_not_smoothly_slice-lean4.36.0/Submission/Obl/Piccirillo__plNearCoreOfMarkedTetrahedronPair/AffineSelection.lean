import Submission.Lib.PolyhedralPairs

/-! Continuous selections from finitely many affine formulas on convex cells. -/

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

open Set LeanEval.KnotTheory AffineMap

/-- On a connected space, a continuous selection cannot leave its initial branch if
every alternative either agrees with that branch everywhere or is disjoint from it. -/
theorem selection_eq_of_separated {X Y ι : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace X]
    (F : Finset ι) (g : ι → X → Y) (f : X → Y) (hf : Continuous f)
    (hg : ∀ i ∈ F, Continuous (g i)) (hsel : ∀ x, ∃ i ∈ F, f x = g i x)
    {i : ι} (hi : i ∈ F) {p : X} (hp : f p = g i p)
    (hsep : ∀ j ∈ F, g j = g i ∨ ∀ x, g j x ≠ g i x) : f = g i := by
  classical
  let Z (j : ι) := {x : X | f x = g j x}
  let rest := ⋃ j ∈ F.filter (fun j => g j ≠ g i), Z j
  have hclosed (j) (hj : j ∈ F) : IsClosed (Z j) := isClosed_eq hf (hg j hj)
  have hrest : IsClosed rest := (F.filter (fun j => g j ≠ g i)).finite_toSet.isClosed_biUnion fun j hj =>
    hclosed j (Finset.mem_filter.mp hj).1
  have hcover : univ ⊆ Z i ∪ rest := by
    intro x _
    obtain ⟨j, hj, hx⟩ := hsel x
    by_cases h : g j = g i
    · exact Or.inl (hx.trans (congrFun h x))
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h⟩, hx⟩)
  funext x
  by_contra hn
  have hxr : x ∈ rest := (hcover (mem_univ x)).resolve_left hn
  obtain ⟨y, _, hy, hyr⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (hclosed i hi) hrest hcover ⟨p, mem_univ _, hp⟩ ⟨x, mem_univ _, hxr⟩
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hyr
  obtain ⟨hjF, hne⟩ := Finset.mem_filter.mp hj
  exact (hsep j hjF).resolve_left hne y (hyj.symm.trans hy)

/-- The scalar forms whose signs determine all pointwise order comparisons between
coordinates of the candidate affine maps. -/
noncomputable def comparisonForms (F : Finset (R3 →ᵃ[ℝ] R3)) : Finset (R3 →ᵃ[ℝ] ℝ) := by
  classical
  exact (F ×ˢ F ×ˢ (Finset.univ : Finset (Fin 3))).image fun ⟨L, M, i⟩ =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap.comp M) -
    ((EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap.comp L)

/-- A continuous finite affine selection has a single affine formula throughout a convex
closed cell of the comparison arrangement. The center p may be anywhere in the open cell. -/
theorem selection_on_cell (F : Finset (R3 →ᵃ[ℝ] R3)) {C : Set R3} (hC : Convex ℝ C)
    (f : R3 → R3) (hf : ContinuousOn f C) (hsel : ∀ x ∈ C, ∃ L ∈ F, f x = L x)
    {p : R3} (hp : p ∈ C)
    (hcell : ∀ x ∈ C, ∀ φ ∈ comparisonForms F, 0 ≤ φ p → 0 ≤ φ x) :
    ∃ L ∈ F, EqOn f L C := by
  classical
  have horder (x) (hx : x ∈ C) (L) (hL : L ∈ F) (M) (hM : M ∈ F) (i : Fin 3)
      (h : L p i ≤ M p i) : L x i ≤ M x i := by
    let Q := (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.toAffineMap
    let φ := Q.comp M - Q.comp L
    have hφ : φ ∈ comparisonForms F := Finset.mem_image.mpr
      ⟨(L,M,i), Finset.mem_product.mpr ⟨hL, Finset.mem_product.mpr ⟨hM, Finset.mem_univ _⟩⟩, rfl⟩
    exact sub_nonneg.mp (hcell x hx φ hφ (sub_nonneg.mpr h))
  obtain ⟨L, hL, hpL⟩ := hsel p hp
  refine ⟨L, hL, ?_⟩
  intro x hx
  let P := (lineMap p x : ℝ →ᵃ[ℝ] R3)
  have hPC : MapsTo P (Icc 0 1) C := fun _ ht =>
    hC.segment_subset hp hx (lineMap_mem_segment ℝ p x ht)
  let J := Ico (0 : ℝ) 1
  let e : J → R3 := fun t => P t.1
  have he : Continuous e := P.continuous_of_finiteDimensional.comp continuous_subtype_val
  have heC (t : J) : e t ∈ C := hPC (Ico_subset_Icc_self t.2)
  let g (M : R3 →ᵃ[ℝ] R3) : J → R3 := M ∘ e
  have hsep : ∀ M ∈ F, g M = g L ∨ ∀ t, g M t ≠ g L t := by
    intro M hM
    by_cases h : M p = L p
    · left
      funext t
      apply PiLp.ext
      intro i
      have htt : M p i = L p i := congrArg (fun v : R3 => v i) h
      exact le_antisymm (horder _ (heC t) M hM L hL i htt.le)
        (horder _ (heC t) L hL M hM i htt.ge)
    · right
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, M p i ≠ L p i := not_forall.mp (h ∘ PiLp.ext)
      intro t ht
      have heq := congrArg (fun v : R3 => v i) ht
      change M (lineMap p x t.val) i = L (lineMap p x t.val) i at heq
      rw [M.apply_lineMap, L.apply_lineMap] at heq
      simp only [lineMap_apply_module, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul] at heq
      have hs : 0 < 1 - t.val := sub_pos.mpr t.2.2
      rcases hi.lt_or_gt with hlt | hlt
      · have hxlt := horder _ hx M hM L hL i hlt.le
        nlinarith [mul_pos hs (sub_pos.mpr hlt), mul_nonneg t.2.1 (sub_nonneg.mpr hxlt)]
      · have hxlt := horder _ hx L hL M hM i hlt.le
        nlinarith [mul_pos hs (sub_pos.mpr hlt), mul_nonneg t.2.1 (sub_nonneg.mpr hxlt)]
  let z : J := ⟨0, by exact ⟨le_rfl, zero_lt_one⟩⟩
  have hz : e z = p := lineMap_apply_zero ..
  have : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
  have heq := selection_eq_of_separated F g (f ∘ e) (hf.comp_continuous he heC)
    (fun M _ => M.continuous_of_finiteDimensional.comp he) (fun t => hsel _ (heC t)) hL
    (p := z) (show f (e z) = L (e z) by simpa only [hz] using hpL) hsep
  have hco : EqOn (f ∘ P) (L ∘ P) J := fun t ht => congrFun heq ⟨t, ht⟩
  have hcl := hco.of_subset_closure (hf.comp P.continuous_of_finiteDimensional.continuousOn hPC)
    (L.continuous_of_finiteDimensional.comp P.continuous_of_finiteDimensional).continuousOn
    Ico_subset_Icc_self (by rw [show closure J = Icc 0 1 from closure_Ico one_ne_zero.symm])
  simpa only [Function.comp_apply, P, lineMap_apply_one] using hcl (right_mem_Icc.mpr zero_le_one)

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair
