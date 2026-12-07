module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-! # Finiteness from an open cover

In positive degree, the middle group in the Mayer–Vietoris sequence is an extension
of the kernel of the preceding-degree overlap map by the cokernel of the current one.
-/

namespace Submission.Obl.Sphere__orientationFiberLowHomology

open Mathoverflow1973.SingularMayerVietoris

/-- The finiteness criterion for a segment of an exact sequence of abelian groups. -/
public theorem finite_of_exact_segment
    {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E]
    [Module ℤ A] [Module ℤ B] [Module ℤ C] [Module ℤ D] [Module ℤ E]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : C →ₗ[ℤ] D) (i : D →ₗ[ℤ] E)
    (hfg : f.range = g.ker) (hgh : g.range = h.ker) (hhi : h.range = i.ker)
    (hQ : Finite (B ⧸ f.range)) (hK : Finite i.ker) : Finite C := by
  rw [hfg] at hQ
  have hg := Finite.of_equiv _ g.quotKerEquivRange.toEquiv
  rw [hgh] at hg
  rw [← hhi] at hK
  exact h.toAddMonoidHom.finite_iff_finite_ker_range.mpr ⟨hg, hK⟩

/-- The two maps out of an overlap act on a class with opposite signs. -/
public noncomputable def overlapMap {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ) :
    SingularHomology (U ∩ V : Set X) n →ₗ[ℤ] SingularHomology U n × SingularHomology V n :=
  leftHomologyMap U V n

public theorem overlapMap_apply {X : Type} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (a : SingularHomology (U ∩ V : Set X) n) :
    overlapMap U V n a =
      (singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)) n a,
       -singularHomologyMap (ContinuousMap.inclusion (Set.inter_subset_right : U ∩ V ⊆ V)) n a) :=
  leftHomologyMap_apply U V n a

/-- The kernel in degree `n` and cokernel in degree `n+1` control total homology. -/
public theorem finite_homology_of_cover {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = Set.univ) (n : ℕ)
    (hQ : Finite ((SingularHomology U (n + 1) × SingularHomology V (n + 1)) ⧸
      (overlapMap U V (n + 1)).range))
    (hK : Finite (overlapMap U V n).ker) : Finite (SingularHomology X (n + 1)) := by
  exact finite_of_exact_segment _ _ _ _ (exact_at_pair U V hU hV hcover (n + 1))
    (exact_at_ambient U V hU hV hcover n) (exact_at_intersection U V hU hV hcover n) hQ hK

end Submission.Obl.Sphere__orientationFiberLowHomology
