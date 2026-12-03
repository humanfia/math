import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.RootStraightening

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

noncomputable section

/-- A continuous real function on a preconnected space has constant strict
sign if whether it vanishes is independent of the point. -/
theorem positive_iff_of_constant_zero_set {B : Type*} [TopologicalSpace B]
    [PreconnectedSpace B] (g : B → ℝ) (hg : Continuous g)
    (hz : ∀ x y, g x = 0 ↔ g y = 0) (x y : B) :
    0 < g x ↔ 0 < g y := by
  have hpos (a b : B) (ha : 0 < g a) : 0 < g b := by
    by_contra hb
    obtain ⟨c, hc⟩ := intermediate_value_univ b a hg
      (show (0 : ℝ) ∈ Set.Icc (g b) (g a) from ⟨le_of_not_gt hb, ha.le⟩)
    exact ha.ne' ((hz c a).mp hc)
  exact ⟨hpos x y, hpos y x⟩

/-- An increasing family preserving all zero sections preserves every strict
sign test over a preconnected base. -/
theorem sign_invariant_of_zero_matching {B ι : Type} [TopologicalSpace B]
    [PreconnectedSpace B] (F : IncreasingRealFamily B) (b₀ : B)
    (g : ι → B × ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (hzero : ∀ i b t, g i (b, F.map b t) = 0 ↔ g i (b₀, t) = 0)
    (hbase : ∀ t, F.map b₀ t = t) :
    ∀ i b t, 0 < g i (b, F.map b t) ↔ 0 < g i (b₀, t) := by
  intro i b t
  have hc : Continuous (fun x : B => g i (x, F.map x t)) :=
    (hg i).comp (continuous_id.prodMk
      (F.continuous_map.comp (continuous_id.prodMk continuous_const)))
  have hz (x y : B) : g i (x, F.map x t) = 0 ↔ g i (y, F.map y t) = 0 :=
    (hzero i x t).trans (hzero i y t).symm
  simpa only [hbase] using
    positive_iff_of_constant_zero_set (fun x : B => g i (x, F.map x t)) hc hz b b₀

/-- A sign-invariant change of vertical coordinates gives an actual product
with the literal fibre, retaining the parameter exactly. -/
theorem product_of_sign_matching {B ι : Type} [TopologicalSpace B]
    (F : IncreasingRealFamily B) (b₀ : B)
    (g : ι → B × ℝ → ℝ)
    (hsgn : ∀ i b t, 0 < g i (b, F.map b t) ↔ 0 < g i (b₀, t))
    (S : Set (B × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S)) :
    ∃ e : S ≃ₜ (B × {t : ℝ // (b₀, t) ∈ S}), ∀ z, (e z).1 = z.val.1 := by
  have hm (b : B) (t : ℝ) : (b, F.map b t) ∈ S ↔ (b₀, t) ∈ S :=
    hS _ _ (fun i => hsgn i b t)
  let e : (B × {t : ℝ // (b₀, t) ∈ S}) ≃ₜ S :=
    { toFun z := ⟨(z.1, F.map z.1 z.2.val), (hm z.1 z.2.val).mpr z.2.property⟩
      invFun z := (z.val.1, ⟨(F.map z.val.1).symm z.val.2,
        (hm z.val.1 ((F.map z.val.1).symm z.val.2)).mp (by simp [z.property])⟩)
      left_inv z := by ext <;> simp
      right_inv z := by ext <;> simp
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_fst.prodMk
          (F.continuous_map.comp (continuous_fst.prodMk
            (continuous_subtype_val.comp continuous_snd)))
      continuous_invFun := by
        exact (continuous_fst.comp continuous_subtype_val).prodMk
          ((F.continuous_symm.comp continuous_subtype_val).subtype_mk _) }
  exact ⟨e.symm, fun _ => rfl⟩

/-- A finite list of ordered continuous zero sections, with fixed incidence
for each sign test, trivializes every Boolean combination of the tests.
This is the topological step for one cylindrical stack. -/
theorem product_of_ordered_zero_sections {B ι : Type} [TopologicalSpace B]
    [PreconnectedSpace B] (n : ℕ) (r : Fin n → B → ℝ)
    (hr : ∀ i, Continuous (r i)) (ho : ∀ x, StrictMono (fun i => r i x))
    (g : ι → B × ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (J : ι → Set (Fin n))
    (hzero : ∀ i b t, g i (b, t) = 0 ↔ ∃ j ∈ J i, t = r j b)
    (S : Set (B × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (b₀ : B) :
    ∃ e : S ≃ₜ (B × {t : ℝ // (b₀, t) ∈ S}), ∀ z, (e z).1 = z.val.1 := by
  obtain ⟨F, hF, hbase⟩ := IncreasingRealFamily.exists_matching_basepoint n r hr ho b₀
  have hz (i : ι) (b : B) (t : ℝ) :
      g i (b, F.map b t) = 0 ↔ g i (b₀, t) = 0 := by
    rw [hzero, hzero]
    constructor
    · rintro ⟨j, hj, ht⟩
      refine ⟨j, hj, (F.map b).injective ?_⟩
      exact ht.trans (hF b j).symm
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, hj, hF b j⟩
  exact product_of_sign_matching F b₀ g
    (sign_invariant_of_zero_matching F b₀ g hg hz hbase) S hS

/-- The stack theorem also allows tests that vanish identically. These occur
when ambient polynomial equations vanish on the whole relative base. -/
theorem product_of_ordered_zero_sections_or_zero {B ι : Type} [TopologicalSpace B]
    [PreconnectedSpace B] (n : ℕ) (r : Fin n → B → ℝ)
    (hr : ∀ i, Continuous (r i)) (ho : ∀ x, StrictMono (fun i => r i x))
    (g : ι → B × ℝ → ℝ) (hg : ∀ i, Continuous (g i))
    (J : ι → Set (Fin n))
    (hzero : ∀ i, (∀ b t, g i (b, t) = 0) ∨
      (∀ b t, g i (b, t) = 0 ↔ ∃ j ∈ J i, t = r j b))
    (S : Set (B × ℝ))
    (hS : ∀ z w, (∀ i, 0 < g i z ↔ 0 < g i w) → (z ∈ S ↔ w ∈ S))
    (b₀ : B) :
    ∃ e : S ≃ₜ (B × {t : ℝ // (b₀, t) ∈ S}), ∀ z, (e z).1 = z.val.1 := by
  obtain ⟨F, hF, hbase⟩ := IncreasingRealFamily.exists_matching_basepoint n r hr ho b₀
  have hz (i : ι) (b : B) (t : ℝ) :
      g i (b, F.map b t) = 0 ↔ g i (b₀, t) = 0 := by
    rcases hzero i with hi | hi
    · simp only [hi]
    · rw [hi, hi]
      constructor
      · rintro ⟨j, hj, ht⟩
        refine ⟨j, hj, (F.map b).injective ?_⟩
        exact ht.trans (hF b j).symm
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, hF b j⟩
  exact product_of_sign_matching F b₀ g
    (sign_invariant_of_zero_matching F b₀ g hg hz hbase) S hS

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
