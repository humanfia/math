-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.BarycentricInjectivity
import Submission.Lib.HS304CylindricalGeometry.BarycentricSurjectivity
import Submission.Lib.HS304CylindricalGeometry.StaircaseBoundary

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace BarycentricFaces

variable {n : ℕ}

/-- Barycentric subdivision is an actual homeomorphism of coefficient
realizations, simultaneously compatible with all base subcomplexes. -/
def homeomorph (K : PreAbstractSimplicialComplex (Fin n)) :
    realization (complex K) ≃ₜ realization K := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  have : CompactSpace (realization (complex K)) :=
    compactSpace_coefficient_realization _ (Set.toFinite _)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (map K) ⟨map_injective K, map_surjective K⟩) (map K).continuous

theorem homeomorph_mem_subcomplex (K D : PreAbstractSimplicialComplex (Fin n))
    (w : realization (complex K)) :
    (homeomorph K w).val ∈ realization D ↔ w.val ∈ realization (complex D) :=
  map_mem_subcomplex K D w

def numbering (n : ℕ) : Face n ≃ Fin (Fintype.card (Face n)) := Fintype.equivFin _

def numberedComplex (K : PreAbstractSimplicialComplex (Fin n)) :
    PreAbstractSimplicialComplex (Fin (Fintype.card (Face n))) :=
  (complex K).map (numbering n)

def activeLabels (D : PreAbstractSimplicialComplex (Fin n)) :
    Finset (Fin (Fintype.card (Face n))) := by
  classical
  exact Finset.univ.filter fun i => ((numbering n).symm i).val ∉ D.faces

def numberedHomeomorph (K : PreAbstractSimplicialComplex (Fin n)) :
    realization K ≃ₜ realization (numberedComplex K) :=
  (homeomorph K).symm.trans
    (Submission.Lib.HS304SimplicialFibreGeometry.reindexHomeomorph (numbering n) (complex K))

theorem height_numbered_eq_zero (D : PreAbstractSimplicialComplex (Fin n))
    (w : StdSimplex ℝ (Face n)) :
    StaircaseBand.height (activeLabels D) (w.map (numbering n)) = 0 ↔
      ∀ s ∈ w.weights.support, s.val ∈ D.faces := by
  classical
  unfold StaircaseBand.height
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => (w.map (numbering n)).weights_nonneg i)]
  have hweights (i : Fin (Fintype.card (Face n))) :
      (w.map (numbering n)).weights i = w.weights ((numbering n).symm i) := by
    exact Finsupp.mapDomain_equiv_apply w.weights i
  constructor
  · intro hz s hs
    by_contra hsD
    have hi : numbering n s ∈ activeLabels D := by simp [activeLabels, hsD]
    have hh := hz (numbering n s) hi
    rw [hweights, Equiv.symm_apply_apply] at hh
    exact (Finsupp.mem_support_iff.mp hs) hh
  · intro hD i hi
    rw [hweights]
    by_contra hiw
    have hmem := hD ((numbering n).symm i) (Finsupp.mem_support_iff.mpr hiw)
    exact (Finset.mem_filter.mp hi).2 hmem

/-- Every subcomplex becomes a full vertex subcomplex after one common
barycentric refinement; its complement is the positive-height label set. -/
theorem numberedHomeomorph_zero_height (K D : PreAbstractSimplicialComplex (Fin n))
    (x : realization K) :
    x.val ∈ realization D ↔
      StaircaseBand.height (activeLabels D) (numberedHomeomorph K x).val = 0 := by
  let w := (homeomorph K).symm x
  have hD : x.val ∈ realization D ↔ w.val ∈ realization (complex D) := by
    simpa only [w, Homeomorph.apply_symm_apply] using homeomorph_mem_subcomplex K D w
  change x.val ∈ realization D ↔
    StaircaseBand.height (activeLabels D) (w.val.map (numbering n)) = 0
  rw [hD, height_numbered_eq_zero]
  exact ⟨fun h => h.2.1, fun h => ⟨w.property.1, h, w.property.2.2⟩⟩

end BarycentricFaces

end

end Submission.Lib.HS304CylindricalGeometry
