-- Adapted from: here:o028
import Submission.Lib.HS304SimplicialLocalProducts
import Submission.Lib.HS304TestTopology.ContractibleBasis
import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Contractible open neighbourhoods in actual simplicial fibres

Inside a small convex coordinate neighbourhood, require the old nonzero
coordinates to stay positive. Every resulting point can then be interpolated
to the centre without introducing a new source vertex. These neighbourhoods
are open, contractible, and form a basis.
-/

namespace Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve

open Convexity Topology Filter
open Submission.Lib.HS304SimplicialLocalProducts
open Submission.Lib.HS304SimplicialLocalProducts.FibreNerve
open Submission.Lib.HS304TestTopology

noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The actual embedding of a fibre into its finite coefficient space. -/
def coefficients {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) : I → ℝ := x.val.weights

theorem isEmbedding_coefficients {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) : IsEmbedding (coefficients f K b) :=
  (StdSimplex.isEmbedding_toFun_comp_weights ℝ I).comp .subtypeVal

/-- A coordinate neighbourhood together with the open star of the centre's
source support. -/
def star {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) (U : Set (I → ℝ)) :
    Set (FaceFibre f (realization K) b) :=
  {y | (∀ i ∈ x.val.weights.support, 0 < y.val.weights i) ∧ coefficients f K b y ∈ U}

theorem star_self {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) {U : Set (I → ℝ)}
    (hx : coefficients f K b x ∈ U) : x ∈ star f K b x U := by
  refine ⟨fun i hi => ?_, hx⟩
  exact lt_of_le_of_ne (x.val.weights_nonneg i) (Ne.symm (Finsupp.mem_support_iff.mp hi))

theorem star_isOpen {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) {U : Set (I → ℝ)}
    (hU : IsOpen U) : IsOpen (star f K b x U) := by
  have heq : star f K b x U =
      (⋂ i ∈ x.val.weights.support, {y : FaceFibre f (realization K) b | 0 < y.val.weights i}) ∩
        (coefficients f K b) ⁻¹' U := by
    ext y
    simp [star]
  rw [heq]
  exact (isOpen_biInter_finset fun i _ => isOpen_lt continuous_const
    ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_subtype_val)).inter
      (hU.preimage (isEmbedding_coefficients f K b).continuous)

/-- Interpolation to a fixed fibre point, when its source support is
contained in that of the moving point. -/
def segment {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x y : FaceFibre f (realization K) b)
    (hxy : x.val.weights.support ⊆ y.val.weights.support) (t : unitInterval) :
    FaceFibre f (realization K) b :=
  ⟨blend y.val x.val t (unitInterval.nonneg t) (unitInterval.le_one t),
    by
      apply (K.isRelLowerSet_faces y.property.1).2
      · exact (blend_support_subset y.val x.val t _ _).trans
          (Finset.union_subset (Finset.Subset.refl _) hxy)
      · exact (blend y.val x.val t _ _).support_weights_nonempty,
    map_blend f _ _ b.val y.property.2 x.property.2 t _ _⟩

theorem continuous_segment {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) {Z : Type*} [TopologicalSpace Z]
    (x : FaceFibre f (realization K) b) (y : Z → FaceFibre f (realization K) b)
    (hy : Continuous y) (hxy : ∀ z, x.val.weights.support ⊆ (y z).val.weights.support)
    (t : Z → unitInterval) (ht : Continuous t) :
    Continuous (fun z => segment f K b x (y z) (hxy z) (t z)) := by
  apply Continuous.subtype_mk
  exact continuous_blend (fun z => (y z).val) (fun _ => x.val)
    (continuous_subtype_val.comp hy) continuous_const t ht

/-- Interpolation keeps the star condition and any convex ambient
coordinate neighbourhood. -/
theorem segment_mem_star {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x y : FaceFibre f (realization K) b) {U : Set (I → ℝ)}
    (hU : Convex ℝ U) (hx : coefficients f K b x ∈ U)
    (hy : y ∈ star f K b x U) (t : unitInterval) :
    segment f K b x y
      (fun i hi => Finsupp.mem_support_iff.mpr (hy.1 i hi).ne') t ∈ star f K b x U := by
  constructor
  · intro i hi
    change 0 < (blend y.val x.val t (unitInterval.nonneg t) (unitInterval.le_one t)).weights i
    rw [blend_weights]
    have hxi := (star_self f K b x hx).1 i hi
    by_cases ht : (t : ℝ) = 1
    · simpa only [ht, sub_self, zero_mul, one_mul, zero_add] using hxi
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne (unitInterval.le_one t) ht)) (hy.1 i hi))
        (mul_nonneg (unitInterval.nonneg t) (x.val.weights_nonneg i))
  · have heq : coefficients f K b (segment f K b x y
        (fun i hi => Finsupp.mem_support_iff.mpr (hy.1 i hi).ne') t) =
        (1 - (t : ℝ)) • coefficients f K b y + (t : ℝ) • coefficients f K b x := by
      ext i
      simp [coefficients, segment, blend_weights, Pi.smul_apply, smul_eq_mul]
    rw [heq]
    exact hU hy.2 hx (sub_nonneg.mpr (unitInterval.le_one t)) (unitInterval.nonneg t) (by ring)

/-- Each such convex star neighbourhood is contractible as a subspace. -/
theorem contractible_star {s : Finset J} (f : I → J) (K : PreAbstractSimplicialComplex I)
    (b : FaceInterior s) (x : FaceFibre f (realization K) b) {U : Set (I → ℝ)}
    (hU : Convex ℝ U) (hx : coefficients f K b x ∈ U) :
    ContractibleSpace (star f K b x U) := by
  let x₀ : star f K b x U := ⟨x, star_self f K b x hx⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id (star f K b x U))
      (ContinuousMap.const _ x₀) :=
    { toFun := fun u =>
        ⟨segment f K b x u.2.val
          (fun i hi => Finsupp.mem_support_iff.mpr (u.2.property.1 i hi).ne') u.1,
          segment_mem_star f K b x u.2.val hU hx u.2.property u.1⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_segment f K b x
          (fun u : unitInterval × star f K b x U => u.2.val)
          (continuous_subtype_val.comp continuous_snd)
          (fun u i hi => Finsupp.mem_support_iff.mpr (u.2.property.1 i hi).ne')
          (fun u => u.1) continuous_fst
      map_zero_left := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        exact blend_zero _ _ (by norm_num) (by norm_num)
      map_one_left := by
        intro y
        apply Subtype.ext
        apply Subtype.ext
        exact blend_one _ _ (by norm_num) (by norm_num) }
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨x₀, ⟨H⟩⟩

/-- Actual simplicial fibres have a basis of OPEN contractible neighbourhoods. -/
theorem fibre_hasContractibleOpenBasis {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    HasContractibleOpenBasis (FaceFibre f (realization K) b) := by
  intro x U hU hxU
  obtain ⟨V, hV, hpre⟩ := (isEmbedding_coefficients f K b).isInducing.isOpen_iff.mp hU
  have hxV : coefficients f K b x ∈ V := by
    change x ∈ (coefficients f K b) ⁻¹' V
    rwa [hpre]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV (coefficients f K b x) hxV
  refine ⟨star f K b x (Metric.ball (coefficients f K b x) r),
    star_isOpen f K b x Metric.isOpen_ball,
    star_self f K b x (Metric.mem_ball_self hr), ?_,
    contractible_star f K b x (convex_ball _ _) (Metric.mem_ball_self hr)⟩
  intro y hy
  rw [← hpre]
  exact hball hy.2

/-- In particular the fibre is strongly locally contractible. -/
theorem stronglyLocallyContractible_fibre {s : Finset J} (f : I → J)
    (K : PreAbstractSimplicialComplex I) (b : FaceInterior s) :
    StronglyLocallyContractibleSpace (FaceFibre f (realization K) b) where
  contractible_basis x := by
    rw [Filter.hasBasis_self]
    intro U hU
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, hWo, hxW, hWV, hWc⟩ := fibre_hasContractibleOpenBasis f K b x V hVo hxV
    exact ⟨W, hWo.mem_nhds hxW, hWc, hWV.trans hVU⟩

end

end Submission.Lib.HS304SimplicialFibreGeometry.FibreNerve
