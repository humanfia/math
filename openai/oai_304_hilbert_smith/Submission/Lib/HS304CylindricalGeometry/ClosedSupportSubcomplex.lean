-- Adapted from: here:o223
import Submission.Lib.HS304SimplicialLocalProducts.SimplexCombinations

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Convexity Topology Filter
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve

noncomputable section

/-- A closed union of open coefficient faces contains every boundary face
of each of its points. -/
theorem closed_support_invariant_downward {I : Type} [Fintype I]
    (K : PreAbstractSimplicialComplex I) (S : Set (realization K)) (hS : IsClosed S)
    (hinv : ∀ x y : realization K, x.val.weights.support = y.val.weights.support →
      (x ∈ S ↔ y ∈ S))
    (x : realization K) (hx : x ∈ S) (y : realization K)
    (hyx : y.val.weights.support ⊆ x.val.weights.support) : y ∈ S := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht₀ (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht₁ (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hsupp (n : ℕ) :
      (blend y.val x.val (t n) (ht₀ n).le (ht₁ n)).weights.support = x.val.weights.support :=
    support_blend hyx rfl (t n) (ht₀ n) (ht₁ n)
  let z : ℕ → realization K := fun n =>
    ⟨blend y.val x.val (t n) (ht₀ n).le (ht₁ n), by
      change (blend y.val x.val (t n) (ht₀ n).le (ht₁ n)).weights.support ∈ K.faces
      rw [hsupp]
      exact x.property⟩
  have hz (n : ℕ) : z n ∈ S := (hinv (z n) x (hsupp n)).mpr hx
  have hlim : Tendsto z atTop (𝓝 y) := by
    rw [tendsto_subtype_rng,
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ I).tendsto_nhds_iff]
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const
      (y.val.weights i)).add (ht.mul_const (x.val.weights i))
    simpa only [Function.comp_def, z, blend_weights, sub_zero, one_mul, zero_mul,
      add_zero] using hh
  exact hS.mem_of_tendsto hlim (Filter.Eventually.of_forall hz)

/-- A closed subset of a finite coefficient polyhedron whose membership
depends only on its open face is exactly a subcomplex realization. -/
theorem exists_subcomplex_of_closed_support_invariant {I : Type} [Fintype I]
    (K : PreAbstractSimplicialComplex I) (S : Set (realization K)) (hS : IsClosed S)
    (hinv : ∀ x y : realization K, x.val.weights.support = y.val.weights.support →
      (x ∈ S ↔ y ∈ S)) :
    ∃ D : PreAbstractSimplicialComplex I,
      D.faces ⊆ K.faces ∧ ∀ x : realization K, x ∈ S ↔ x.val ∈ realization D := by
  classical
  let D : PreAbstractSimplicialComplex I :=
    { faces := {s | ∃ x : realization K, x ∈ S ∧ x.val.weights.support = s}
      isRelLowerSet_faces := by
        rintro s ⟨x, hx, rfl⟩
        refine ⟨x.val.support_weights_nonempty, ?_⟩
        intro t htx ht
        let y : StdSimplex ℝ I := StdSimplex.subBarycenter t ht
        have hys : y.weights.support = t := support_subBarycenter t ht
        have hyK : y ∈ realization K := by
          change y.weights.support ∈ K.faces
          rw [hys]
          exact (K.isRelLowerSet_faces x.property).2 htx ht
        refine ⟨⟨y, hyK⟩, ?_, hys⟩
        apply closed_support_invariant_downward K S hS hinv x hx ⟨y, hyK⟩
        simpa only [hys] using htx }
  refine ⟨D, ?_, ?_⟩
  · rintro s ⟨x, _, rfl⟩
    exact x.property
  · intro x
    change x ∈ S ↔ ∃ y : realization K, y ∈ S ∧ y.val.weights.support = x.val.weights.support
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      exact (hinv y x heq).mp hy

/-- The same closed union of open faces over every parameter is a constant
subcomplex, with the parameter preserved literally. -/
theorem exists_subcomplex_of_closed_parameter_support_invariant
    {B I : Type} [TopologicalSpace B] [Nonempty B] [Fintype I]
    (K : PreAbstractSimplicialComplex I) (S : Set (B × realization K)) (hS : IsClosed S)
    (hinv : ∀ (b c : B) (x y : realization K),
      x.val.weights.support = y.val.weights.support → ((b, x) ∈ S ↔ (c, y) ∈ S)) :
    ∃ D : PreAbstractSimplicialComplex I,
      D.faces ⊆ K.faces ∧
      ∀ (b : B) (x : realization K), (b, x) ∈ S ↔ x.val ∈ realization D := by
  classical
  let b₀ : B := Classical.choice ‹Nonempty B›
  let S₀ : Set (realization K) := {x | (b₀, x) ∈ S}
  have hS₀ : IsClosed S₀ := hS.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨D, hDK, hD⟩ := exists_subcomplex_of_closed_support_invariant K S₀ hS₀
    (fun x y h => hinv b₀ b₀ x y h)
  exact ⟨D, hDK, fun b x => (hinv b b₀ x x rfl).trans (hD x)⟩

end

end Submission.Lib.HS304CylindricalGeometry
