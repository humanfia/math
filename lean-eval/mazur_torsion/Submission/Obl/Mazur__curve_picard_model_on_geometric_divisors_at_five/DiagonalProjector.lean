import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.EtaleEquality
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open scoped TensorProduct
universe u
noncomputable section
variable {X Y : Scheme.{u}}
theorem indicator (X : Scheme.{u}) [IsAffine X] (U : Set X) (hU : IsClopen U) :
    ∃ e : Γ(X,⊤), IsIdempotentElem e ∧ U = (X.basicOpen e).1 := by
  obtain ⟨e,he,hs⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (hU.preimage X.isoSpec.inv.continuous)
  refine ⟨e,he,?_⟩
  rw [← Scheme.toSpecΓ_preimage_basicOpen]
  ext x
  change x ∈ U ↔ X.isoSpec.hom x ∈ (PrimeSpectrum.basicOpen e).1
  change X.isoSpec.inv ⁻¹' U = (PrimeSpectrum.basicOpen e).1 at hs
  rw [← hs]
  change _ ↔ X.isoSpec.inv (X.isoSpec.hom x) ∈ U
  rw [← Scheme.Hom.comp_apply, X.isoSpec.hom_inv_id]
  rfl
theorem indicator_injective (X : Scheme.{u}) [IsAffine X] {a b : Γ(X,⊤)}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) (h : X.basicOpen a = X.basicOpen b) : a = b := by
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ha hb
  apply Opens.ext
  apply (Set.preimage_injective.mpr X.isoSpec.hom.homeomorph.surjective)
  exact congrArg (fun U : X.Opens => U.1)
    (((X.toSpecΓ_preimage_basicOpen a).trans h).trans (X.toSpecΓ_preimage_basicOpen b).symm)
variable {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
    [IsAffine X] [IsAffine Y] [Etale q] [IsFinite q]
theorem diagonal_coefficients (free : A.GeometricFree) :
    ∃ (n : ℕ) (a b : Fin n → Γ(Y,⊤)), A.SplitsDiagonal a b := by
  classical
  let P := pullback q q
  let π := pullback.fst q q
  let ρ := pullback.snd q q
  let δ := pullback.diagonal q
  have hD : IsClopen (Set.range δ) := ⟨δ.isClosedEmbedding.isClosed_range,δ.opensRange.isOpen⟩
  obtain ⟨e,he,hs⟩ := indicator P _ hD
  have hg (g : G) : (A.graph g).appTop e = if g = 1 then 1 else 0 := by
    have hi := he.map (A.graph g).appTop.hom
    have pre : Y.basicOpen ((A.graph g).appTop.hom e) = A.graph g ⁻¹ᵁ P.basicOpen e :=
      (Scheme.preimage_basicOpen (A.graph g) e).symm
    split_ifs with h
    · apply indicator_injective Y hi IsIdempotentElem.one
      rw [Scheme.basicOpen_one, pre]
      apply top_unique
      intro y _
      change A.graph g y ∈ (P.basicOpen e).1
      rw [← hs, h, A.graph_one]; exact ⟨y,rfl⟩
    · apply indicator_injective Y hi IsIdempotentElem.zero
      rw [Scheme.basicOpen_zero, pre]
      apply bot_unique
      intro y hy
      exact A.graph_avoids_diagonal free h y (hs ▸ hy)
  let R := Γ(X,⊤)
  let B := Γ(Y,⊤)
  let := q.appTop.hom.toAlgebra
  let h₁ := CommRingCat.isPushout_tensorProduct R B B
  let h₂ := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback q q)
  let E := h₁.isoIsPushout _ _ h₂
  obtain ⟨n,a,b,ab⟩ := TensorProduct.exists_sum_tmul_eq (E.inv e)
  have h₃ (x : B) : E.hom (x ⊗ₜ[R] 1) = π.appTop x :=
    congr($(h₁.inl_isoIsPushout_hom _ _ h₂) x)
  have h₄ (x : B) : E.hom (1 ⊗ₜ[R] x) = ρ.appTop x :=
    congr($(h₁.inr_isoIsPushout_hom _ _ h₂) x)
  have sum : ∑ i, π.appTop (a i) * ρ.appTop (b i) = e := by
    have hv (x y : B) : E.hom (x ⊗ₜ[R] y) = π.appTop x * ρ.appTop y := by
      rw [← h₃, ← h₄, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have h := congrArg E.hom ab
    simpa only [E.inv_hom_id_apply, E.hom_inv_id_apply, map_sum, hv] using h.symm
  refine ⟨n,a,b,fun g => ?_⟩
  have ev₁ (x : B) : (A.graph g).appTop (π.appTop x) = x :=
    congr($(congrArg Scheme.Hom.appTop (pullback.lift_fst (𝟙 Y) (A.hom g) _)) x)
  have ev₂ (x : B) : (A.graph g).appTop (ρ.appTop x) = (A.hom g).appTop x :=
    congr($(congrArg Scheme.Hom.appTop (pullback.lift_snd (𝟙 Y) (A.hom g) _)) x)
  simpa only [map_sum, map_mul, ev₁,ev₂,hg] using congrArg (A.graph g).appTop sum
theorem finiteTorsor_of_geometric [Fintype G] [Surjective q] (trans : A.GeometricTransitive)
    (free : A.GeometricFree) : A.FiniteTorsor where
  finite := inferInstance
  etale := inferInstance
  surjective := inferInstance
  transitive := A.locallyTransitive_of_geometric trans
  splitting := A.diagonal_coefficients free
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
