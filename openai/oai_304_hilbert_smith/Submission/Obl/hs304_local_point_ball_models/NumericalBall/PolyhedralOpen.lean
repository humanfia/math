-- Adapted from this LOT tree, obligation o202, session x0838, commit 30efcdd305b0, Submission/Obl/hs304_closed_ball_costalk_vanishing/PolyhedralOpen.lean.
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.CompactConvex
import Submission.Obl.hs304_local_point_ball_models.NumericalBall.Exhaustion

/-!
Strict finite half-space intersections in a compact convex subspace have compact
convex exhaustions. This covers the orthants used in the support induction and a
closed ball with one boundary point removed.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_local_point_ball_models.NumericalBall

open CategoryTheory TopologicalSpace Opposite Topology
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- Strict linear regions in a convex embedded space are preconnected. -/
theorem finiteHalfspace_isPreconnected {X : TopCat.{0}} {N : ℕ}
    (φ : X → (Fin N → ℝ)) (hφ : IsEmbedding φ) (hconv : Convex ℝ (Set.range φ))
    {ι : Type} (a : ι → (Fin N → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (U : Set X) (hU : ∀ x : X, x ∈ U ↔ ∀ i, a i (φ x) < b i) :
    IsPreconnected U := by
  have heq : φ '' U = Set.range φ ∩ ⋂ i, (a i) ⁻¹' Set.Iio (b i) := by
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iio]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, (hU x).mp hx⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, (hU x).mpr hx, rfl⟩
  apply hφ.isInducing.isPreconnected_image.mp
  rw [heq]
  exact (hconv.inter (convex_iInter fun i =>
    (convex_Iio (b i)).linear_preimage (a i).toLinearMap)).isPreconnected

/-- Positive acyclicity of an open region cut out by finitely many strict linear
inequalities in a compact convex space. -/
theorem finiteHalfspace_openAcyclic {X : TopCat.{0}} [CompactSpace X]
    (I : InjectiveResolution (realConstant X)) {N : ℕ} (φ : X → (Fin N → ℝ))
    (hφ : IsEmbedding φ) (hconv : Convex ℝ (Set.range φ))
    {ι : Type} [Fintype ι] (a : ι → (Fin N → ℝ) →L[ℝ] ℝ) (b : ι → ℝ)
    (U : Opens X) (hU : ∀ x : X, x ∈ U ↔ ∀ i, a i (φ x) < b i)
    (p q : ℤ) (hpq : p + 1 = q) (hq : 1 ≤ q) :
    OpenAcyclic I.cochainComplex U p q := by
  classical
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδpos : ∀ m, 0 < δ m := fun m => by dsimp [δ]; positivity
  have hδmono : ∀ m k, m ≤ k → δ k ≤ δ m := by
    intro m k hmk
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hmk 1
  let C : ℕ → Set X := fun m => {x | ∀ i, a i (φ x) ≤ b i - δ m}
  let O : ℕ → Opens X := fun m =>
    ⟨{x | ∀ i, a i (φ x) < b i - δ m},
      by simpa only [Set.ofPred_forall, Function.comp_def] using
        (isOpen_iInter_of_finite fun i =>
          isOpen_lt ((a i).continuous.comp hφ.continuous)
            (continuous_const (y := b i - δ m)))⟩
  have hCclosed : ∀ m, IsClosed (C m) := by
    intro m
    simpa only [C, Set.ofPred_forall, Function.comp_def] using
      (isClosed_iInter fun i =>
        isClosed_le ((a i).continuous.comp hφ.continuous)
          (continuous_const (y := b i - δ m)))
  have hCconvex : ∀ m, Convex ℝ (φ '' C m) := by
    intro m
    have heq : φ '' C m = Set.range φ ∩ ⋂ i, (a i) ⁻¹' Set.Iic (b i - δ m) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_iInter,
        Set.mem_preimage, Set.mem_Iic]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, hx, rfl⟩
    rw [heq]
    exact hconv.inter (convex_iInter fun i =>
      (convex_Iic (b i - δ m)).linear_preimage (a i).toLinearMap)
  apply openAcyclic_of_exhaustion (constantResolution_flasque I) (constantResolution_unit I)
    U C O
  · intro m x hx i
    exact le_of_lt (hx i)
  · intro m x hx
    apply (hU x).mpr
    intro i
    exact lt_of_le_of_lt (hx i) (by linarith [hδpos m])
  · intro m x hx i
    exact (hx i).trans (sub_le_sub_left (hδmono m (m + 1) (by omega)) _)
  · intro x hx
    have hgap : ∀ i, 0 < b i - a i (φ x) := fun i => sub_pos.mpr ((hU x).mp hx i)
    choose m hm using fun i => exists_nat_one_div_lt (hgap i)
    let k := Finset.univ.sup m
    apply Opens.mem_iSup.mpr
    refine ⟨k, ?_⟩
    intro i
    have hmk : m i ≤ k := Finset.le_sup (Finset.mem_univ i)
    have hd := (hδmono (m i) k hmk).trans_lt (hm i)
    change a i (φ x) < b i - δ k
    linarith
  · intro m
    exact hφ.isInducing.isPreconnected_image.mp (hCconvex m).isPreconnected
  · intro m p q hpq hq
    exact nearAcyclic_of_convex (constantResolution_flasque I) (constantResolution_unit I)
      φ hφ (hCclosed m).isCompact (hCconvex m) p q hpq hq
  · exact hpq
  · exact hq

end

end Submission.Obl.hs304_local_point_ball_models.NumericalBall
