import Submission.InvolutionOrbitSum
import Submission.StableLatticeGroupAlgebra

namespace Submission

open scoped BigOperators

noncomputable section

universe u v

attribute [local instance] Fintype.ofFinite

local instance involutionBrauerQuotientDecidableEq {α : Type*} : DecidableEq α :=
  Classical.decEq α
local instance involutionBrauerQuotientDecidable (P : Prop) : Decidable P :=
  Classical.propDecidable P

theorem representationGroupAlgebraActionOf_apply_eq_sum
    {R V : Type u} {G : Type v} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (x : MonoidAlgebra R G) (v : V) :
    representationGroupAlgebraActionOf ρ x v =
      ∑ g : G, x.coeff g • ρ g v := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
      simp only [MonoidAlgebra.of_apply, representationGroupAlgebraActionOf,
        Representation.asAlgebraHom_single, one_smul,
        MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_smul, one_smul, zero_smul, Fintype.sum_ite_eq]
  | add left right hleft hright =>
      rw [map_add, LinearMap.add_apply, hleft, hright]
      simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul,
        Finset.sum_add_distrib]
  | smul r element helement =>
      rw [map_smul, LinearMap.smul_apply]
      rw [helement, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g _
      exact (mul_smul r (element.coeff g) (ρ g v)).symm

theorem monoidAlgebra_coeff_conj_eq_of_commute_single
    {R G : Type*} [CommRing R] [Group G] (t : G)
    (x : MonoidAlgebra R G)
    (hx : MonoidAlgebra.single t 1 * x = x * MonoidAlgebra.single t 1)
    (g : G) :
    x.coeff (t * g * t⁻¹) = x.coeff g := by
  have h := congrArg
    (fun z : MonoidAlgebra R G ↦ z.coeff (t * g)) hx
  simpa [MonoidAlgebra.coeff_single_mul_apply,
    MonoidAlgebra.coeff_mul_single_apply, mul_assoc] using h.symm

theorem representationGroupAlgebraAction_eq_fixed_add_relativeTrace
    {R V : Type u} {G : Type v} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (ht2 : t * t = 1)
    (x : MonoidAlgebra R G)
    (hx : MonoidAlgebra.single t 1 * x = x * MonoidAlgebra.single t 1)
    (v : V) (hv : ρ t v = v) :
    ∃ w : V,
      representationGroupAlgebraActionOf ρ x v =
        (∑ g ∈ Finset.univ.filter (fun g ↦ t * g * t⁻¹ = g),
          x.coeff g • ρ g v) + w + ρ t w := by
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  let σ : G → G := fun g ↦ t * g * t⁻¹
  have hσ : Function.Involutive σ := by
    intro g
    dsimp only [σ]
    rw [htinv]
    calc
      t * (t * g * t) * t = (t * t) * g * (t * t) := by group
      _ = g := by rw [ht2, one_mul, mul_one]
  let T : V →ₗ[R] V := ρ t
  let f : G → V := fun g ↦ x.coeff g • ρ g v
  have hf (g : G) : f (σ g) = T (f g) := by
    dsimp only [f, σ, T]
    rw [monoidAlgebra_coeff_conj_eq_of_commute_single t x hx g]
    rw [map_smul]
    congr 1
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    rw [htinv, hv]
  obtain ⟨w, hw⟩ := sum_eq_fixed_add_one_add_of_involution σ hσ T f hf
  refine ⟨w, ?_⟩
  rw [representationGroupAlgebraActionOf_apply_eq_sum]
  simpa [σ, T, f] using hw

noncomputable def involutionCentralizerRestriction
    {R G : Type*} [CommRing R] [Group G] (t : G) :
    MonoidAlgebra R G →ₗ[R]
      MonoidAlgebra R (Subgroup.centralizer ({t} : Set G)) where
  toFun x := MonoidAlgebra.comapDomain
    (Subgroup.centralizer ({t} : Set G)).subtype
    (Subgroup.centralizer ({t} : Set G)).subtype_injective x
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

@[simp]
theorem involutionCentralizerRestriction_coeff
    {R G : Type*} [CommRing R] [Group G] (t : G)
    (x : MonoidAlgebra R G)
    (c : Subgroup.centralizer ({t} : Set G)) :
    (involutionCentralizerRestriction t x).coeff c = x.coeff (c : G) := by
  simp [involutionCentralizerRestriction]

theorem centralizerRestriction_action_eq_conjugationFixed_sum
    {R V : Type u} {G : Type v} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (ht2 : t * t = 1)
    (x : MonoidAlgebra R G) (v : V) :
    representationGroupAlgebraActionOf
        (ρ.comp (Subgroup.centralizer ({t} : Set G)).subtype)
        (involutionCentralizerRestriction t x) v =
      ∑ g ∈ Finset.univ.filter (fun g ↦ t * g * t⁻¹ = g),
        x.coeff g • ρ g v := by
  have htinv : t⁻¹ = t := (eq_inv_of_mul_eq_one_left ht2).symm
  rw [representationGroupAlgebraActionOf_apply_eq_sum]
  have hfixed (g : G) :
      t * g * t⁻¹ = g ↔ g ∈ Subgroup.centralizer ({t} : Set G) := by
    rw [(Subgroup.mem_centralizer_singleton_iff.trans (commute_iff_eq _ _)), htinv]
    constructor
    · intro h
      calc
        g * t = (t * g * t) * t := by rw [h]
        _ = t * g := by rw [mul_assoc, ht2, mul_one]
    · intro h
      calc
        t * g * t = (g * t) * t := by rw [h]
        _ = g := by rw [mul_assoc, ht2, mul_one]
  rw [Finset.sum_subtype
    (Finset.univ.filter (fun g : G ↦ t * g * t⁻¹ = g))]
  · rfl
  · intro g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hfixed g

theorem representationGroupAlgebraAction_eq_centralizerRestriction_add_relativeTrace
    {R V : Type u} {G : Type v} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup V] [Module R V]
    (ρ : Representation R G V) (t : G) (ht2 : t * t = 1)
    (x : MonoidAlgebra R G)
    (hx : MonoidAlgebra.single t 1 * x = x * MonoidAlgebra.single t 1)
    (v : V) (hv : ρ t v = v) :
    ∃ w : V,
      representationGroupAlgebraActionOf ρ x v =
        representationGroupAlgebraActionOf
          (ρ.comp (Subgroup.centralizer ({t} : Set G)).subtype)
          (involutionCentralizerRestriction t x) v + w + ρ t w := by
  obtain ⟨w, hw⟩ := representationGroupAlgebraAction_eq_fixed_add_relativeTrace
    ρ t ht2 x hx v hv
  refine ⟨w, ?_⟩
  rw [centralizerRestriction_action_eq_conjugationFixed_sum ρ t ht2 x v]
  exact hw

end

end Submission
