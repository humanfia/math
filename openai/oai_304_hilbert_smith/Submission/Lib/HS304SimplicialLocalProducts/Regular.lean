-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts.Basic
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Preorder.Finite

/-!
# The dense open union of facet interiors

For every finite abstract simplicial complex, points whose nonzero barycentric
coordinates span a maximal face form an open dense subset of its actual
coefficient realization. This needs no purity or manifold assumption.
-/

namespace Submission.Lib.HS304SimplicialLocalProducts

open Convexity Topology Filter

noncomputable section

variable {I : Type*} [Fintype I]

/-- The union of the relative interiors of maximal faces. -/
def regular (K : PreAbstractSimplicialComplex I) : Set (realization K) :=
  {x | Maximal (fun s => s ∈ K.faces) x.val.weights.support}

omit [Fintype I] in
/-- Positive coefficients of a face barycenter have exactly that face's support. -/
theorem support_subBarycenter (s : Finset I) (hs : s.Nonempty) :
    (StdSimplex.subBarycenter (K := ℝ) s hs).weights.support = s := by
  classical
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  ext i
  simp [StdSimplex.weights_subBarycenter, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.single_apply, hc]

omit [Fintype I] in
/-- A convex interpolation in coefficient coordinates. -/
def blend (x y : StdSimplex ℝ I) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    StdSimplex ℝ I :=
  convexCombPair (1 - t) t (sub_nonneg.mpr ht₁) ht₀ (by ring) x y

@[simp]
theorem blend_weights (x y : StdSimplex ℝ I) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (i : I) :
    (blend x y t ht₀ ht₁).weights i = (1 - t) * x.weights i + t * y.weights i := by
  simp [blend, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, smul_eq_mul]

/-- Moving a positive distance toward a point in a facet interior reaches
that interior, even when the original point lies in its boundary. -/
theorem support_blend {x y : StdSimplex ℝ I} {s : Finset I}
    (hx : x.weights.support ⊆ s) (hy : y.weights.support = s)
    (t : ℝ) (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (blend x y t ht₀.le ht₁).weights.support = s := by
  classical
  ext i
  constructor
  · intro hi
    by_contra his
    have hxi : x.weights i = 0 := Finsupp.notMem_support_iff.mp (fun h => his (hx h))
    have hyi : y.weights i = 0 := Finsupp.notMem_support_iff.mp (by simpa [hy] using his)
    have hzero : (blend x y t ht₀.le ht₁).weights i = 0 := by
      simp [hxi, hyi]
    exact (Finsupp.mem_support_iff.mp hi) hzero
  · intro hi
    apply Finsupp.mem_support_iff.mpr
    apply ne_of_gt
    have hyi : 0 < y.weights i := lt_of_le_of_ne (y.weights_nonneg i)
      (Ne.symm (Finsupp.mem_support_iff.mp (hy.symm ▸ hi)))
    rw [blend_weights]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht₁) (x.weights_nonneg i)) (mul_pos ht₀ hyi)

omit [Fintype I] in
/-- Each facet interior is open relative to the whole finite complex. -/
theorem isOpen_regular (K : PreAbstractSimplicialComplex I) : IsOpen (regular K) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  let s := x.val.weights.support
  let U : Set (realization K) := {y | ∀ i ∈ s, 0 < y.val.weights i}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro y hy
    have hsy : s ⊆ y.val.weights.support := by
      intro i hi
      exact Finsupp.mem_support_iff.mpr (hy i hi).ne'
    have heq : s = y.val.weights.support := hx.eq_of_le y.property hsy
    change Maximal (fun s => s ∈ K.faces) y.val.weights.support
    rw [← heq]
    exact hx
  · have hU : U = ⋂ i ∈ s, {y : realization K | 0 < y.val.weights i} := by
      ext y
      simp [U]
    rw [hU]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
      ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val)
  · intro i hi
    exact lt_of_le_of_ne (x.val.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))

/-- Facet interiors are dense: interpolate toward the barycenter of a
maximal face containing the original support. -/
theorem dense_regular (K : PreAbstractSimplicialComplex I) : Dense (regular K) := by
  classical
  intro x
  obtain ⟨s, hxs, hs⟩ := (Set.toFinite K.faces).exists_le_maximal x.property
  let y : StdSimplex ℝ I := StdSimplex.subBarycenter s (K.isRelLowerSet_faces hs.1).1
  have hys : y.weights.support = s := support_subBarycenter s _
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht₀ (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht₁ (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  have hsupport (n : ℕ) : (blend x.val y (t n) (ht₀ n).le (ht₁ n)).weights.support = s :=
    support_blend hxs hys (t n) (ht₀ n) (ht₁ n)
  let z : ℕ → realization K := fun n =>
    ⟨blend x.val y (t n) (ht₀ n).le (ht₁ n), by
      change (blend x.val y (t n) (ht₀ n).le (ht₁ n)).weights.support ∈ K.faces
      rw [hsupport]
      exact hs.1⟩
  have hlim : Tendsto z atTop (𝓝 x) := by
    rw [tendsto_subtype_rng,
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ I).tendsto_nhds_iff]
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const (x.val.weights i)).add
      (ht.mul_const (y.weights i))
    simpa [z, Function.comp_def] using h
  apply mem_closure_of_tendsto hlim
  exact Filter.Eventually.of_forall fun n => by
    change Maximal (fun s => s ∈ K.faces) (z n).val.weights.support
    change Maximal (fun s => s ∈ K.faces)
      (blend x.val y (t n) (ht₀ n).le (ht₁ n)).weights.support
    rw [hsupport]
    exact hs

end

end Submission.Lib.HS304SimplicialLocalProducts
