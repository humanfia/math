import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFiltration
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
variable {R V G B : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup B]
/-- Stability under the additional linear operators on a module. -/
def StableUnder (σ : G → V →ₗ[R] V) (W : Submodule R V) : Prop :=
  ∀ g x, x ∈ W → σ g x ∈ W
/-- Act by a scalar and a family of linear operators on a stable submodule. -/
def scalarAndOperators (σ : G → V →ₗ[R] V) (y : R) (W : Submodule R V)
    (hw : StableUnder σ W) : Option G → AddMonoid.End W
  | none => Module.toAddMonoidEnd R W y
  | some g => ((σ g).restrict (hw g)).toAddMonoidHom
/-- The image of the scalar ring acts without nontrivial zero divisors
on this module. For a finite module, each nonzero scalar action is bijective. -/
def HasFieldScalarImage (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] : Prop :=
  ∀ t : R, (∀ w : V, t • w = 0) ∨ Function.Injective (fun w : V ↦ t • w)
/-- Inside a finite stable submodule carrying a fixed cyclic subquotient,
there is a stable submodule with the same constituent and field scalar image. -/
theorem exists_scalar_piece (σ : G → V →ₗ[R] V) (y : R) {ℓ : ℕ} (b : B)
    (hb : (addOrderOf b).Prime) (W₀ : Submodule R V) [Finite W₀] (hw₀ : StableUnder σ W₀)
    (h₀ : HasFixedCyclicSubquotient (scalarAndOperators σ y W₀ hw₀) ℓ b) :
    ∃ (W : Submodule R V) (hw : StableUnder σ W), W ≤ W₀ ∧ Finite W ∧ HasFieldScalarImage R W ∧
      HasFixedCyclicSubquotient (scalarAndOperators σ y W hw) ℓ b := by
  classical
  let good (W : Submodule R V) : Prop := W ≤ W₀ ∧ ∃ hw : StableUnder σ W,
    HasFixedCyclicSubquotient (scalarAndOperators σ y W hw) ℓ b
  let P (n : ℕ) : Prop := ∃ W : Submodule R V, good W ∧ Nat.card W = n
  have hex : ∃ n, P n := ⟨_, W₀, ⟨le_rfl, hw₀, h₀⟩, rfl⟩
  obtain ⟨W, ⟨hle, hw, h⟩, hcard⟩ := Nat.find_spec hex
  have : Finite W := Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)
  refine ⟨W, hw, hle, inferInstance, ?_, h⟩
  intro t
  by_contra! hbad
  obtain ⟨⟨w, hwt⟩, hinj⟩ := hbad
  let δ : V →ₗ[R] V := t • LinearMap.id
  let K := W ⊓ LinearMap.ker δ
  let N := W.map δ
  have hK : K ≤ W := inf_le_left
  have hN : N ≤ W := by rintro _ ⟨x, hx, rfl⟩; exact W.smul_mem t hx
  have hk : StableUnder σ K := by
    intro g x hx
    refine ⟨hw g x hx.1, ?_⟩
    change t • σ g x = 0
    rw [← map_smul, (show t • x = 0 from hx.2), map_zero]
  have hn : StableUnder σ N := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨σ g x, hw g x hx, ((σ g).map_smul t x).symm⟩
  let j := (Submodule.inclusion hK).toAddMonoidHom
  let q := (δ.restrict (p := W) (q := N) (fun x hx ↦ ⟨x, hx, rfl⟩)).toAddMonoidHom
  have hj : Function.Injective j := Submodule.inclusion_injective hK
  have hq : Function.Surjective q := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have he : q.ker = j.range := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨x.val, x.property, congrArg Subtype.val (AddMonoidHom.mem_ker.mp hx)⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.property.2
  have hcases := fixedCyclicSubquotient_exact (scalarAndOperators σ y K hk)
    (scalarAndOperators σ y W hw) (scalarAndOperators σ y N hn) j q hj he
    (by rintro (_ | g) x <;> rfl)
    (by rintro (_ | g) x
        · exact Subtype.ext (smul_comm t y x.val)
        · exact Subtype.ext ((σ g).map_smul t x.val).symm)
    b hb h
  let := Fintype.ofFinite W
  rcases hcases with h | h
  · have : Finite K := Finite.of_injective j hj
    apply Nat.find_min hex (m := Nat.card K) _ ⟨K, ⟨hK.trans hle, hk, h⟩, rfl⟩
    let := Fintype.ofFinite K
    rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective j hj
    intro hj'
    obtain ⟨k, rfl⟩ := hj' w
    exact hwt (Subtype.ext k.property.2)
  · have : Finite N := Finite.of_surjective q hq
    apply Nat.find_min hex (m := Nat.card N) _ ⟨N, ⟨hN.trans hle, hn, h⟩, rfl⟩
    let := Fintype.ofFinite N
    rw [← hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_surjective_not_injective q hq
    intro eq
    apply hinj
    exact fun a b hab ↦ eq (Subtype.ext (congrArg (fun w : W ↦ w.val) hab))
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
