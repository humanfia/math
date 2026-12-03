-- Adapted from: here:o028
import Submission.Seed.HSPort.hs_newman.EmbeddedOrientation
import Mathlib.Data.Int.Order.Units
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Squares preserve the coherent local orientation

On a connected space with coherent rank-one integral local homology, a
homeomorphism has one unit orientation multiplier. Its square therefore
acts trivially on the local orientation. This applies to the actual
Euclidean local coordinates of the seed library.
-/

namespace Submission.Lib.HS304TestTopology

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open Submission.Seed.HSPort.hs_newman.Cyclic.Relative

private theorem integerLinearEquiv_apply_one_isUnit (f : ℤ ≃ₗ[ℤ] ℤ) : IsUnit (f 1) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨f.symm 1, ?_⟩
  simpa only [smul_eq_mul, mul_one, one_mul, LinearEquiv.apply_symm_apply, mul_comm]
    using (f.map_smul (f.symm 1) (1 : ℤ)).symm

/-- An arbitrary square homeomorphism preserves a coherent integral
rank-one local orientation on a connected space. -/
theorem homeomorph_square_preserves_localOrientation {X : Type} [TopologicalSpace X]
    [T2Space X] [PreconnectedSpace X] {n : ℕ}
    (e : ∀ x : X, homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] ℤ)
    (he : LocallyRepresented (fun x => (e x).symm 1)) (g : X ≃ₜ X) :
    pushLocalFamily (g.trans g) (fun x => (e x).symm 1) = fun x => (e x).symm 1 := by
  let o : LocalFamily X n := fun x => (e x).symm 1
  have hlc := isLocallyConstant_local_coordinate e he (pushLocalFamily g o)
    (locallyRepresented_push he g)
  apply (pushLocalFamily_eq_iff _ _).mpr
  intro x
  let a : ℤ := e (g x) (homeomorphPointEquiv g x n (o x))
  have hfac (y : X) : homeomorphPointEquiv g y n (o y) = a • o (g y) := by
    apply (e (g y)).injective
    have h := hlc.apply_eq_of_preconnectedSpace (g y) (g x)
    rw [pushLocalFamily_apply_image, pushLocalFamily_apply_image] at h
    simpa only [o, map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]
      using h
  let f : ℤ ≃ₗ[ℤ] ℤ := ((e x).symm.trans (homeomorphPointEquiv g x n)).trans (e (g x))
  have ha : IsUnit a := integerLinearEquiv_apply_one_isUnit f
  have hc := congrArg (fun k => k (o x)) (homeomorphPointEquiv_mul g g x n)
  change homeomorphPointEquiv g (g x) n (homeomorphPointEquiv g x n (o x)) =
    homeomorphPointEquiv (g * g) x n (o x) at hc
  change homeomorphPointEquiv (g * g) x n (o x) = o (g (g x))
  rw [← hc, hfac x, map_zsmul, hfac (g x), smul_smul,
    Int.isUnit_mul_self ha, one_smul]

/-- The actual coherent Euclidean local orientation is preserved by every
square homeomorphism of the embedded connected domain. -/
theorem square_preserves_embeddedEuclideanOrientation {X : Type} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [PreconnectedSpace X]
    (n : ℕ) (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i)
    (g : X ≃ₜ X) :
    pushLocalFamily (g.trans g)
        (fun x => (Submission.Seed.HSPort.hs_newman.Relative.embeddedEuclideanCoordinate n i hi x).symm 1) =
      fun x => (Submission.Seed.HSPort.hs_newman.Relative.embeddedEuclideanCoordinate n i hi x).symm 1 :=
  homeomorph_square_preserves_localOrientation _
    (Submission.Seed.HSPort.hs_newman.Relative.embeddedEuclideanCoordinate_locallyRepresented n i hi) g

/-- The square-root hypothesis on an action makes every group element
preserve the actual coherent local orientation of the embedded domain. -/
theorem square_action_preserves_embeddedEuclideanOrientation {G X : Type} [AddGroup G]
    [TopologicalSpace X] [AddAction G X] [ContinuousConstVAdd G X]
    [T2Space X] [LocallyCompactSpace X] [PreconnectedSpace X]
    (n : ℕ) (i : C(X, EuclideanSpace ℝ (Fin (n + 2)))) (hi : IsOpenEmbedding i)
    (hsquare : ∀ a : G, ∃ r : X ≃ₜ X, ∀ x : X, r (r x) = a +ᵥ x) (a : G) :
    pushLocalFamily (Homeomorph.vadd (α := X) a)
        (fun x => (Submission.Seed.HSPort.hs_newman.Relative.embeddedEuclideanCoordinate n i hi x).symm 1) =
      fun x => (Submission.Seed.HSPort.hs_newman.Relative.embeddedEuclideanCoordinate n i hi x).symm 1 := by
  obtain ⟨r, hr⟩ := hsquare a
  have h : r.trans r = Homeomorph.vadd (α := X) a := Homeomorph.ext hr
  rw [← h]
  exact square_preserves_embeddedEuclideanOrientation n i hi r

end Submission.Lib.HS304TestTopology
