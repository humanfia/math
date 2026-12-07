import Mathlib
import ChallengeDeps
import Submission.Lib.HS304BicomplexChains
set_option linter.unusedVariables false

/-!
# `Submission.hs304_rational_bicomplex_zero_vertical_homology`

If all vertical differentials (those of the complexes `K.X r`) of a first-quadrant rational
bicomplex vanish, the total differential only has its horizontal part, so the total complex in
degree `n` is the direct sum over `p ≤ n` of the rows `K.flip.X p` in degree `n - p`, and this
splitting is compatible with the differentials.

The proof is elementwise, with the total-chain coordinates of `Submission.Lib.HS304BicomplexChains`:
the row-`p` coordinates of a total cycle of degree `q` are cycles of the rows, which gives a
linear map `splitMap` from total cycles to the product of the row homologies. It is surjective
(sum the inclusions of chosen row cycles) and its kernel is the kernel of the class map of the
total complex (a family of row boundaries is the coordinate family of one total boundary).
-/

namespace Submission.Obl.hs304_rational_bicomplex_zero_vertical_homology

open CategoryTheory Limits Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (K : HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))

/-- Row `j` of the bicomplex: the complex `i ↦ (K.X i).X j` with the horizontal differential. -/
abbrev row (j : ℕ) : ChainComplex (ModuleCat.{0} ℚ) ℕ := K.flip.X j

variable {K}

/-- With zero vertical differentials, the `(i, j)` coordinate of a total boundary is the
horizontal differential of the `(i + 1, j)` coordinate. -/
lemma coordinate_total_d (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (n i j : ℕ) (h : i + j = n)
    (z : (total K).X (n + 1)) :
    coordinate K n i j (((total K).d (n + 1) n).hom z) =
      ((row K j).d (i + 1) i).hom (coordinate K (n + 1) (i + 1) j z) := by
  rw [coordinate_d K n i j h z, hK]
  simp

/-- The `(i, j)` coordinate of a total cycle of degree `i + j` is a cycle of row `j`. -/
lemma coordinate_cycle (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q i j : ℕ) (h : i + j = q)
    (z : Cycle (total K) q) :
    ((row K j).d i (i - 1)).hom (coordinate K q i j z.val) = 0 := by
  cases i with
  | zero =>
      rw [(row K j).shape 0 (0 - 1) (by simp)]
      rfl
  | succ i =>
      cases q with
      | zero => omega
      | succ n =>
          have hz : ((total K).d (n + 1) n).hom z.val = 0 := cycle_condition (total K) (n + 1) z
          change ((row K j).d (i + 1) i).hom (coordinate K (n + 1) (i + 1) j z.val) = 0
          rw [← coordinate_total_d hK n i j (by omega), hz, map_zero]

/-- The row-`j` coordinate of total cycles of degree `q`, landing in the cycles of row `j`
in degree `q - j`. -/
def rowCycle (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q j : ℕ) (hj : j ≤ q) :
    Cycle (total K) q →ₗ[ℚ] Cycle (row K j) (q - j) :=
  LinearMap.codRestrict _ ((coordinate K q (q - j) j).comp (Submodule.subtype _))
    (fun z => (mkCycle (row K j) (q - j) (coordinate K q (q - j) j z.val)
      (coordinate_cycle hK q (q - j) j (by omega) z)).property)

@[simp]
lemma rowCycle_val (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q j : ℕ) (hj : j ≤ q)
    (z : Cycle (total K) q) :
    (rowCycle hK q j hj z).val = coordinate K q (q - j) j z.val := rfl

/-- The splitting map from total cycles to the product of row homologies. -/
def splitMap (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q : ℕ) :
    Cycle (total K) q →ₗ[ℚ] ∀ p : Fin (q + 1), (row K p.val).homology (q - p.val) :=
  LinearMap.pi fun p =>
    (cycleClass (row K p.val) (q - p.val)).comp (rowCycle hK q p.val (by omega))

lemma splitMap_apply (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q : ℕ) (z : Cycle (total K) q)
    (p : Fin (q + 1)) :
    splitMap hK q z p = cycleClass (row K p.val) (q - p.val) (rowCycle hK q p.val (by omega) z) :=
  rfl

/-- Inclusion of row chains into total chains, summed over the diagonal of degree `n`. -/
def rowSum (n : ℕ) (b : ∀ p : Fin (n + 1), (row K p.val).X (n - p.val)) : (total K).X n :=
  ∑ p : Fin (n + 1), (K.ιTotal (ComplexShape.down ℕ) (n - p.val) p.val n
    (by dsimp [ComplexShape.π]; omega)).hom (b p)

lemma coordinate_rowSum (n : ℕ) (b : ∀ p : Fin (n + 1), (row K p.val).X (n - p.val))
    (p : Fin (n + 1)) : coordinate K n (n - p.val) p.val (rowSum n b) = b p := by
  rw [rowSum, map_sum, Finset.sum_eq_single p]
  · exact coordinate_inclusion K n _ _ _ _
  · intro r _ hrp
    apply coordinate_inclusion_ne
    intro h
    apply hrp
    exact Fin.ext h.2
  · intro hp
    exact (hp (Finset.mem_univ p)).elim

/-- With zero vertical differentials, the inclusion of a row cycle is a total cycle. -/
lemma total_d_inclusion_eq_zero (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (n i j : ℕ)
    (h : i + j = n) (x : (row K j).X i) (hx : ((row K j).d i (i - 1)).hom x = 0) :
    ((total K).d n (n - 1)).hom
      ((K.ιTotal (ComplexShape.down ℕ) i j n (by dsimp [ComplexShape.π]; omega)).hom x) = 0 := by
  cases n with
  | zero =>
      rw [(total K).shape 0 (0 - 1) (by simp)]
      rfl
  | succ m =>
      change ((total K).d (m + 1) m).hom _ = 0
      apply coordinate_ext K m
      intro a b
      rw [map_zero]
      by_cases hab : a + b = m
      · rw [coordinate_total_d hK m a b hab]
        by_cases hij : a + 1 = i ∧ b = j
        · obtain ⟨rfl, rfl⟩ := hij
          rw [coordinate_inclusion]
          exact hx
        · rw [coordinate_inclusion_ne K (m + 1) i j (a + 1) b _ (fun h' => hij ⟨h'.1.symm, h'.2.symm⟩),
            map_zero]
      · rw [coordinate_eq_zero_of_degree K m a b hab]
        rfl

lemma ker_cycleClass_eq_ker_splitMap (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q : ℕ) :
    LinearMap.ker (cycleClass (total K) q) = LinearMap.ker (splitMap hK q) := by
  ext z
  simp only [LinearMap.mem_ker]
  rw [cycleClass_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    funext p
    rw [Pi.zero_apply, splitMap_apply, cycleClass_eq_zero_iff]
    refine ⟨coordinate K (q + 1) (q - p.val + 1) p.val w, ?_⟩
    rw [rowCycle_val, ← hw, coordinate_total_d hK q (q - p.val) p.val (by omega)]
  · intro hz
    have hb : ∀ p : Fin (q + 1), ∃ b : (row K p.val).X (q - p.val + 1),
        ((row K p.val).d (q - p.val + 1) (q - p.val)).hom b =
          coordinate K q (q - p.val) p.val z.val := by
      intro p
      have h := congrFun hz p
      rw [Pi.zero_apply, splitMap_apply, cycleClass_eq_zero_iff] at h
      exact h
    choose b hb using hb
    refine ⟨∑ p : Fin (q + 1), (K.ιTotal (ComplexShape.down ℕ) (q - p.val + 1) p.val (q + 1)
      (by dsimp [ComplexShape.π]; omega)).hom (b p), ?_⟩
    apply coordinate_ext K q
    intro i j
    by_cases hij : i + j = q
    · obtain rfl : i = q - j := by omega
      have hj : j < q + 1 := by omega
      rw [coordinate_total_d hK q (q - j) j hij, map_sum, Finset.sum_eq_single ⟨j, hj⟩]
      · rw [coordinate_inclusion]
        exact hb ⟨j, hj⟩
      · intro r _ hr
        rw [coordinate_inclusion_ne]
        intro h'
        exact hr (Fin.ext h'.2)
      · intro h'
        exact (h' (Finset.mem_univ _)).elim
    · rw [coordinate_eq_zero_of_degree K q i j hij]
      rfl

lemma splitMap_surjective (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q : ℕ) :
    Function.Surjective (splitMap hK q) := by
  intro y
  have hc : ∀ p : Fin (q + 1), ∃ c : Cycle (row K p.val) (q - p.val),
      cycleClass (row K p.val) (q - p.val) c = y p :=
    fun p => cycleClass_surjective _ _ (y p)
  choose c hc using hc
  have hz : ((total K).d q (q - 1)).hom (rowSum q (fun p => (c p).val)) = 0 := by
    rw [rowSum, map_sum]
    apply Finset.sum_eq_zero
    intro p _
    exact total_d_inclusion_eq_zero hK q (q - p.val) p.val (by omega) _
      (cycle_condition _ _ (c p))
  refine ⟨mkCycle (total K) q _ hz, ?_⟩
  funext p
  rw [splitMap_apply, ← hc p]
  congr 1
  apply Subtype.ext
  rw [rowCycle_val]
  exact coordinate_rowSum q _ p

theorem homology_linearEquiv (hK : ∀ r i j : ℕ, (K.X r).d i j = 0) (q : ℕ) :
    Nonempty ((total K).homology q ≃ₗ[ℚ]
      ∀ p : Fin (q + 1), (row K p.val).homology (q - p.val)) :=
  ⟨((cycleClass (total K) q).quotKerEquivOfSurjective (cycleClass_surjective _ _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (ker_cycleClass_eq_ker_splitMap hK q) ≪≫ₗ
    (splitMap hK q).quotKerEquivOfSurjective (splitMap_surjective hK q)⟩

end

end Submission.Obl.hs304_rational_bicomplex_zero_vertical_homology

theorem Submission.hs304_rational_bicomplex_zero_vertical_homology : ∀ K : HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ), (∀ r i j : ℕ, (K.X r).d i j = 0) → ∀ q : ℕ, Nonempty (((HomologicalComplex₂.total K (ComplexShape.down ℕ)).homology q) ≃ₗ[ℚ] (∀ p : Fin (q + 1), ((HomologicalComplex₂.flip K).X p.val).homology (q - p.val))) :=
  fun _ hK q =>
    Submission.Obl.hs304_rational_bicomplex_zero_vertical_homology.homology_linearEquiv hK q
