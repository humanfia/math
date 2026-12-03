-- Adapted from: here:o028
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic

/-!
# Trivializing a finite simplicial map over an open simplex

A vertex map pushes barycentric coordinates forward by summing on each fibre.
Rescaling each source coordinate by the ratio of the new and old target
coordinates gives the actual product trivialization over the positive target
simplex. The rescaling preserves support, so the same formula restricts to
every subcomplex of the standard simplex.
-/

namespace Submission.Lib.HS304SimplicialLocalProducts

open Convexity

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Strictly positive barycentric coordinates. -/
abbrev PositiveSimplex (J : Type*) := {y : StdSimplex ℝ J // ∀ j, 0 < y.weights j}

omit [Fintype J] in
/-- The image of barycentric coordinates under a map of vertices. -/
theorem map_weights (f : I → J) (x : StdSimplex ℝ I) (j : J) :
    (x.map f).weights j = ∑ i with f i = j, x.weights i := by
  classical
  simp only [StdSimplex.weights_map, Finsupp.mapDomain_fintype,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply,
    Finset.sum_filter]

/-- The finite sum can be grouped by its target vertex. -/
theorem sum_fibres (f : I → J) (a : I → ℝ) :
    (∑ j, ∑ i with f i = j, a i) = ∑ i, a i := by
  classical
  exact Finset.sum_fiberwise Finset.univ f a

/-- Change the target barycentric coordinates, retaining the distribution
within each fibre of the vertex map. -/
def reweight (f : I → J) (x : StdSimplex ℝ I)
    (hx : ∀ j, 0 < (x.map f).weights j) (y : StdSimplex ℝ J) : StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm
    (fun i => x.weights i * y.weights (f i) / (x.map f).weights (f i))
  nonneg i := by
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    exact div_nonneg (mul_nonneg (x.weights_nonneg i) (y.weights_nonneg (f i)))
      (hx (f i)).le
  total := by
    classical
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← sum_fibres f]
    calc
      (∑ j, ∑ i with f i = j,
          x.weights i * y.weights (f i) / (x.map f).weights (f i)) =
          ∑ j, y.weights j := by
        apply Finset.sum_congr rfl
        intro j _
        calc
          (∑ i with f i = j,
              x.weights i * y.weights (f i) / (x.map f).weights (f i)) =
              (∑ i with f i = j, x.weights i) * y.weights j /
                (x.map f).weights j := by
            rw [Finset.sum_mul, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro i hi
            rw [(Finset.mem_filter.mp hi).2]
          _ = y.weights j := by
            rw [← map_weights]
            exact mul_div_cancel_left₀ _ (hx j).ne'
      _ = 1 := y.total_of_fintype

@[simp]
theorem reweight_weights (f : I → J) (x : StdSimplex ℝ I)
    (hx : ∀ j, 0 < (x.map f).weights j) (y : StdSimplex ℝ J) (i : I) :
    (reweight f x hx y).weights i =
      x.weights i * y.weights (f i) / (x.map f).weights (f i) := by
  rfl

/-- Rescaling sends the source point to the prescribed target point. -/
@[simp]
theorem map_reweight (f : I → J) (x : StdSimplex ℝ I)
    (hx : ∀ j, 0 < (x.map f).weights j) (y : StdSimplex ℝ J) :
    (reweight f x hx y).map f = y := by
  classical
  ext j
  rw [map_weights]
  calc
    (∑ i with f i = j, (reweight f x hx y).weights i) =
        (∑ i with f i = j, x.weights i) * y.weights j / (x.map f).weights j := by
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [reweight_weights, (Finset.mem_filter.mp hi).2]
    _ = y.weights j := by
      rw [← map_weights]
      exact mul_div_cancel_left₀ _ (hx j).ne'

/-- A positive target leaves precisely the original nonzero coordinates. -/
theorem reweight_support (f : I → J) (x : StdSimplex ℝ I)
    (hx : ∀ j, 0 < (x.map f).weights j) (y : PositiveSimplex J) :
    (reweight f x hx y.val).weights.support = x.weights.support := by
  classical
  ext i
  simp only [Finsupp.mem_support_iff, reweight_weights, ne_eq, div_eq_zero_iff,
    mul_eq_zero, (hx (f i)).ne', (y.property (f i)).ne', or_false]

/-- Reweighting twice forgets the intermediate target. -/
theorem reweight_reweight (f : I → J) (x : StdSimplex ℝ I)
    (hx : ∀ j, 0 < (x.map f).weights j) (y : PositiveSimplex J)
    (z : StdSimplex ℝ J) :
    reweight f (reweight f x hx y.val)
      (by simpa using y.property) z = reweight f x hx z := by
  ext i
  simp only [reweight_weights, map_reweight]
  field_simp [(y.property (f i)).ne', (hx (f i)).ne']

/-- Reweighting to the original image is the identity. -/
@[simp]
theorem reweight_map (f : I → J) (x : StdSimplex ℝ I)
    (hx : ∀ j, 0 < (x.map f).weights j) :
    reweight f x hx (x.map f) = x := by
  ext i
  exact mul_div_cancel_right₀ _ (hx (f i)).ne'

/-- The rescaling formula is continuous in both the source and target. -/
theorem continuous_reweight {Z : Type*} [TopologicalSpace Z]
    (f : I → J) (x : Z → StdSimplex ℝ I) (hxc : Continuous x)
    (hx : ∀ z j, 0 < ((x z).map f).weights j)
    (y : Z → StdSimplex ℝ J) (hyc : Continuous y) :
    Continuous (fun z => reweight f (x z) (hx z) (y z)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ I).continuous_iff]
  apply continuous_pi
  intro i
  exact ((StdSimplex.continuous_weights_apply ℝ i).comp hxc |>.mul
    ((StdSimplex.continuous_weights_apply ℝ (f i)).comp hyc)).div
    ((StdSimplex.continuous_weights_apply ℝ (f i)).comp
      ((StdSimplex.continuous_map ℝ f).comp hxc))
    (fun z => (hx z (f i)).ne')

/-- The part of a coefficient realization lying over the positive simplex. -/
abbrev PositivePreimage (f : I → J) (C : Set (StdSimplex ℝ I)) :=
  {x : StdSimplex ℝ I // x ∈ C ∧ ∀ j, 0 < (x.map f).weights j}

/-- A fibre inside the same coefficient realization. -/
abbrev Fibre (f : I → J) (C : Set (StdSimplex ℝ I)) (b : PositiveSimplex J) :=
  {x : StdSimplex ℝ I // x ∈ C ∧ x.map f = b.val}

/-- Product trivialization of a vertex map over the open target simplex.
Only support preservation is required of the source, so this applies to the
coefficient realization of every finite simplicial complex. -/
def trivialization (f : I → J) (C : Set (StdSimplex ℝ I))
    (hC : ∀ x y : StdSimplex ℝ I,
      x.weights.support = y.weights.support → x ∈ C → y ∈ C)
    (b : PositiveSimplex J) :
    PositivePreimage f C ≃ₜ Fibre f C b × PositiveSimplex J where
  toFun x :=
    (⟨reweight f x.val x.property.2 b.val,
      hC _ _ (reweight_support f x.val x.property.2 b).symm x.property.1,
      map_reweight f x.val x.property.2 b.val⟩,
    ⟨x.val.map f, x.property.2⟩)
  invFun u :=
    ⟨reweight f u.1.val (by simpa [u.1.property.2] using b.property) u.2.val,
      hC _ _ (reweight_support f u.1.val
        (by simpa [u.1.property.2] using b.property) u.2).symm u.1.property.1,
      by simpa using u.2.property⟩
  left_inv x := by
    apply Subtype.ext
    exact (reweight_reweight f x.val x.property.2 b (x.val.map f)).trans
      (reweight_map f x.val x.property.2)
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      change reweight f (reweight f u.1.val
        (by simpa [u.1.property.2] using b.property) u.2.val)
        (by simpa using u.2.property) b.val = u.1.val
      rw [reweight_reweight]
      simpa only [u.1.property.2] using reweight_map f u.1.val
        (by simpa [u.1.property.2] using b.property)
    · apply Subtype.ext
      exact map_reweight f u.1.val
        (by simpa [u.1.property.2] using b.property) u.2.val
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_reweight f (fun x : PositivePreimage f C => x.val)
        continuous_subtype_val (fun x => x.property.2) (fun _ => b.val) continuous_const
    · apply Continuous.subtype_mk
      exact (StdSimplex.continuous_map ℝ f).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_reweight f (fun u : Fibre f C b × PositiveSimplex J => u.1.val)
      (continuous_subtype_val.comp continuous_fst)
      (fun u => by simpa [u.1.property.2] using b.property)
      (fun u => u.2.val) (continuous_subtype_val.comp continuous_snd)

/-- The product homeomorphism commutes with the simplicial map. -/
@[simp]
theorem trivialization_snd (f : I → J) (C : Set (StdSimplex ℝ I))
    (hC : ∀ x y : StdSimplex ℝ I,
      x.weights.support = y.weights.support → x ∈ C → y ∈ C)
    (b : PositiveSimplex J) (x : PositivePreimage f C) :
    ((trivialization f C hC b x).2).val = x.val.map f := rfl

/-- Coefficient realization of an actual finite abstract simplicial complex. -/
def realization (K : PreAbstractSimplicialComplex I) : Set (StdSimplex ℝ I) :=
  {x | x.weights.support ∈ K.faces}

omit [Fintype I] in
/-- Rescaling restricts to every abstract subcomplex. -/
theorem realization_supportInvariant (K : PreAbstractSimplicialComplex I)
    (x y : StdSimplex ℝ I) (h : x.weights.support = y.weights.support) :
    x ∈ realization K → y ∈ realization K := by
  change x.weights.support ∈ K.faces → y.weights.support ∈ K.faces
  rw [h]
  exact id

/-- The actual finite-complex trivialization over an open target simplex. -/
def complexTrivialization (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : PositiveSimplex J) :
    PositivePreimage f (realization K) ≃ₜ
      Fibre f (realization K) b × PositiveSimplex J :=
  trivialization f (realization K) (realization_supportInvariant K) b

omit [Fintype I] in
/-- Points supported in a fixed face form a closed set. -/
theorem isClosed_supported (s : Finset I) :
    IsClosed {x : StdSimplex ℝ I | x.weights.support ⊆ s} := by
  classical
  have h : {x : StdSimplex ℝ I | x.weights.support ⊆ s} =
      ⋂ i, ⋂ (_ : i ∉ s), {x | x.weights i = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx i hi
      by_contra hz
      exact hi (hx (by simpa using hz))
    · intro hx i hi
      by_contra his
      exact (Finsupp.mem_support_iff.mp hi) (hx i his)
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const

omit [Fintype I] in
/-- A complex is the finite union of its closed coefficient simplices. -/
theorem realization_eq_union (K : PreAbstractSimplicialComplex I) :
    realization K = ⋃ s ∈ K.faces, {x : StdSimplex ℝ I | x.weights.support ⊆ s} := by
  ext x
  simp only [realization, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    exact ⟨x.weights.support, hx, Finset.Subset.refl _⟩
  · rintro ⟨s, hs, hxs⟩
    exact (K.isRelLowerSet_faces hs).2 hxs x.support_weights_nonempty

/-- The realization of a finite-vertex abstract complex is closed. -/
theorem isClosed_realization (K : PreAbstractSimplicialComplex I) :
    IsClosed (realization K) := by
  rw [realization_eq_union]
  exact (Set.toFinite K.faces).isClosed_biUnion fun s _ => isClosed_supported s

omit [DecidableEq J] in
/-- Its actual fibre over a target point is compact. -/
theorem isCompact_fibre (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : PositiveSimplex J) :
    IsCompact {x : StdSimplex ℝ I | x ∈ realization K ∧ x.map f = b.val} :=
  letI : T2Space (StdSimplex ℝ J) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ J).t2Space
  ((isClosed_realization K).inter
    (isClosed_eq (StdSimplex.continuous_map ℝ f) continuous_const)).isCompact

end

end Submission.Lib.HS304SimplicialLocalProducts
