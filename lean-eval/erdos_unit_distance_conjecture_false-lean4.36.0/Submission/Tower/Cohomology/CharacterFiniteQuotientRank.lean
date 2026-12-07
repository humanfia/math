import Submission.Tower.Cohomology.RationalCharacterFiniteDescent
import Mathlib.FieldTheory.Finiteness

namespace Submission.Tower.CharacterFiniteQuotientRank

set_option linter.style.haveILetI false

open LocallyConstantCochains
open LocallyConstantHOne
open FiniteQuotientCharacterDescent
open RationalEndpointCoordinates
open RationalCoefficientSequence

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- Postcompose a locally constant character with an additive homomorphism. -/
noncomputable def characterPostcomp (f : A →+ B) :
    Character G A →ₗ[ℤ] Character G B where
  toFun χ :=
    ⟨LocallyConstant.map f χ.cochain, by
      change d G B 1 (LocallyConstant.map f χ.cochain) = 0
      apply Cochain.ext
      intro q
      rw [show q = ![q 0, q 1] by
        ext i
        fin_cases i <;> rfl]
      rw [d_one_apply]
      change f (χ.cochain ![q 1]) - f (χ.cochain ![q 0 * q 1]) +
          f (χ.cochain ![q 0]) = 0
      rw [χ.map_mul, map_add]
      abel⟩
  map_add' _ _ := by
    apply Subtype.ext
    apply Cochain.ext
    intro q
    change f (_ + _) = f _ + f _
    exact map_add f _ _
  map_smul' n χ := by
    apply Subtype.ext
    apply Cochain.ext
    intro q
    change f (n • χ.cochain q) = n • f (χ.cochain q)
    exact map_zsmul f _ _

@[simp]
theorem characterPostcomp_cochain_apply (f : A →+ B)
    (χ : Character G A) (q : Fin 1 → G) :
    (characterPostcomp G f χ).cochain q = f (χ.cochain q) := rfl

/-- A finite family of characters, packaged as one product-valued
character so that it descends through one common quotient. -/
noncomputable def characterPi {I : Type} [Finite I]
    (χ : I → Character G A) : Character G (I → A) :=
  ⟨LocallyConstant.unflip (fun i => (χ i).cochain), by
    change d G (I → A) 1
      (LocallyConstant.unflip (fun i => (χ i).cochain)) = 0
    apply Cochain.ext
    intro q
    rw [show q = ![q 0, q 1] by
      ext j
      fin_cases j <;> rfl]
    funext i
    rw [d_one_apply]
    change (χ i).cochain ![q 1] - (χ i).cochain ![q 0 * q 1] +
        (χ i).cochain ![q 0] = 0
    rw [(χ i).map_mul]
    abel⟩

@[simp]
theorem characterPi_cochain_apply {I : Type} [Finite I]
    (χ : I → Character G A) (q : Fin 1 → G) (i : I) :
    (characterPi G χ).cochain q i = (χ i).cochain q := rfl

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Every finite family in `X(G)/3X(G)` is the image of a family from one
common finite quotient. -/
theorem modThree_family_exists_common_finite_descent
    {I : Type} [Finite I]
    (x : I → ModN (Character G RatModInt) 3) :
    ∃ (N : OpenNormalSubgroup G)
      (y : I → ModN (Character (G ⧸ (N : Subgroup G)) RatModInt) 3),
      ∀ i,
        modThreeMap
            (characterPullback G RatModInt (G ⧸ (N : Subgroup G))
              (quotientHom G N) (continuous_quotientHom G N)).toAddMonoidHom
            (y i) = x i := by
  classical
  choose χ hχ using fun i =>
    Submodule.mkQ_surjective
      (LinearMap.range
        (LinearMap.lsmul ℤ (Character G RatModInt) (3 : ℤ))) (x i)
  let χpi : Character G (I → RatModInt) := characterPi G χ
  obtain ⟨D⟩ := exists_descent G (I → RatModInt) χpi
  let Q := G ⧸ (D.N : Subgroup G)
  let χbar : I → Character Q RatModInt := fun i =>
    characterPostcomp Q (Pi.evalAddMonoidHom (fun _ : I => RatModInt) i)
      D.quotientCharacter
  refine ⟨D.N, fun i => ModN.mkQ 3 (χbar i), ?_⟩
  intro i
  rw [modThreeMap_mkQ]
  have hpull :
      characterPullback G RatModInt Q (quotientHom G D.N)
          (continuous_quotientHom G D.N) (χbar i) = χ i := by
    apply Subtype.ext
    apply Cochain.ext
    intro q
    have h := congrArg
      (fun ψ : Character G (I → RatModInt) => ψ.cochain q i)
      D.pullback_character
    exact h
  exact (congrArg (ModN.mkQ 3) hpull).trans (hχ i)

/-- A uniform rank bound on the mod-three character spaces of all finite
quotients. -/
def FiniteQuotientModThreeRankBound (b : ℕ) : Prop :=
  ∀ N : OpenNormalSubgroup G,
    Module.rank (ZMod 3)
        (ModN (Character (G ⧸ (N : Subgroup G)) RatModInt) 3) ≤ b

/-- A uniform finite-quotient rank bound passes to the global profinite
character space. -/
theorem global_modThree_character_rank_le (b : ℕ)
    (hstage : FiniteQuotientModThreeRankBound G b) :
    Module.rank (ZMod 3) (ModN (Character G RatModInt) 3) ≤ b := by
  by_contra hle
  have hlt : (b : Cardinal) <
      Module.rank (ZMod 3) (ModN (Character G RatModInt) 3) :=
    lt_of_not_ge hle
  have hsuc : (b + 1 : ℕ) ≤
      Module.rank (ZMod 3) (ModN (Character G RatModInt) 3) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      Cardinal.natCast_add_one_le_iff.mpr hlt
  obtain ⟨x, hx⟩ := (natCast_le_rank_iff).mp hsuc
  obtain ⟨N, y, hyx⟩ :=
    modThree_family_exists_common_finite_descent G x
  let f :
      ModN (Character (G ⧸ (N : Subgroup G)) RatModInt) 3 →ₗ[ZMod 3]
        ModN (Character G RatModInt) 3 :=
    modThreeMap
      (characterPullback G RatModInt (G ⧸ (N : Subgroup G))
        (quotientHom G N) (continuous_quotientHom G N)).toAddMonoidHom
  have hy : LinearIndependent (ZMod 3) y := by
    apply LinearIndependent.of_comp f
    have hcomp : f ∘ y = x := by
      funext i
      exact hyx i
    rw [hcomp]
    exact hx
  have hsucStage : (b + 1 : ℕ) ≤
      Module.rank (ZMod 3)
        (ModN (Character (G ⧸ (N : Subgroup G)) RatModInt) 3) :=
    (natCast_le_rank_iff).mpr ⟨y, hy⟩
  have himpossible : ((b + 1 : ℕ) : Cardinal) ≤ (b : Cardinal) :=
    hsucStage.trans (hstage N)
  have himpossible' : (b : Cardinal) + 1 ≤ (b : Cardinal) := by
    simpa only [Nat.cast_add, Nat.cast_one] using himpossible
  exact (lt_irrefl (b : Cardinal))
    (Cardinal.natCast_add_one_le_iff.mp himpossible')

/-- The global quotient is finite-dimensional under the uniform stage
bound. -/
theorem global_modThree_character_finite (b : ℕ)
    (hstage : FiniteQuotientModThreeRankBound G b) :
    FiniteDimensional (ZMod 3) (ModN (Character G RatModInt) 3) := by
  apply Module.rank_lt_aleph0_iff.mp
  exact (global_modThree_character_rank_le G b hstage).trans_lt
    Cardinal.natCast_lt_aleph0

/-- Numerical form of the global finite-dimensional bound. -/
theorem global_modThree_character_finrank_le (b : ℕ)
    (hstage : FiniteQuotientModThreeRankBound G b) :
    Module.finrank (ZMod 3) (ModN (Character G RatModInt) 3) ≤ b :=
  Module.finrank_le_of_rank_le
    (global_modThree_character_rank_le G b hstage)

/-- The dual endpoint has the same finite dimension and bound. -/
theorem dual_global_modThree_character_bounds (b : ℕ)
    (hstage : FiniteQuotientModThreeRankBound G b) :
    FiniteDimensional (ZMod 3)
        (Module.Dual (ZMod 3) (ModN (Character G RatModInt) 3)) ∧
      Module.finrank (ZMod 3)
          (Module.Dual (ZMod 3) (ModN (Character G RatModInt) 3)) ≤ b := by
  letI : FiniteDimensional (ZMod 3) (ModN (Character G RatModInt) 3) :=
    global_modThree_character_finite G b hstage
  constructor
  · infer_instance
  · rw [Subspace.dual_finrank_eq]
    exact global_modThree_character_finrank_le G b hstage

end Submission.Tower.CharacterFiniteQuotientRank
