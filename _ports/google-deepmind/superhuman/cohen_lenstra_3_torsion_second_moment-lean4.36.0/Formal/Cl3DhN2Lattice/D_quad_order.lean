/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- For each nonnegative integer `D`, `quadOrder D` is the quadratic order subring
`𝒪_{-D} = ℤ[(D + i√D)/2]` of `ℂ`. -/
def quadOrder (D : ℕ) : Subring ℂ :=
  Subring.closure {((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2}

theorem star_mem_quadOrder (D : ℕ) {x : ℂ} (hx : x ∈ quadOrder D) :
    starRingEnd ℂ x ∈ quadOrder D := by
  have hle : quadOrder D ≤ Subring.comap (starRingEnd ℂ) (quadOrder D) := by
    rw [quadOrder, Subring.closure_le, Set.singleton_subset_iff]
    change starRingEnd ℂ (((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) ∈ quadOrder D
    have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    have hR : starRingEnd ℂ (Real.sqrt D : ℂ) = (Real.sqrt D : ℂ) := by simp
    have hω : starRingEnd ℂ (((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2) =
        (D : ℂ) - ((D : ℂ) + Complex.I * (Real.sqrt D : ℂ)) / 2 := by
      rw [map_div₀, map_add, map_natCast, map_mul, map_ofNat, hI, hR]
      ring
    rw [hω]
    exact sub_mem (natCast_mem (quadOrder D) D)
      (Subring.subset_closure (Set.mem_singleton _))
  exact hle hx

/-- Complex conjugation restricted to the quadratic order `𝒪_{-D}`. -/
def orderConj (D : ℕ) : quadOrder D ≃+* quadOrder D where
  toFun x := ⟨starRingEnd ℂ x, star_mem_quadOrder D x.2⟩
  invFun x := ⟨starRingEnd ℂ x, star_mem_quadOrder D x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))

theorem star_mem_quadField (D : ℕ) {x : ℂ} (hx : x ∈ quadField D) :
    starRingEnd ℂ x ∈ quadField D := by
  let F : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | starRingEnd ℂ z ∈ quadField D}
      add_mem' := by
        intro a b ha hb
        change starRingEnd ℂ (a + b) ∈ quadField D
        rw [map_add]
        exact add_mem ha hb
      zero_mem' := by
        change starRingEnd ℂ 0 ∈ quadField D
        rw [map_zero]
        exact zero_mem (quadField D)
      mul_mem' := by
        intro a b ha hb
        change starRingEnd ℂ (a * b) ∈ quadField D
        rw [map_mul]
        exact mul_mem ha hb
      one_mem' := by
        change starRingEnd ℂ 1 ∈ quadField D
        rw [map_one]
        exact one_mem (quadField D)
      inv_mem' := by
        intro a ha
        change starRingEnd ℂ a⁻¹ ∈ quadField D
        rw [map_inv₀]
        exact inv_mem ha
      algebraMap_mem' := fun q => by
        change starRingEnd ℂ (algebraMap ℚ ℂ q) ∈ quadField D
        have hq : starRingEnd ℂ (algebraMap ℚ ℂ q) = algebraMap ℚ ℂ q := by simp
        rw [hq]
        exact algebraMap_mem (quadField D) q }
  have hle : quadField D ≤ F := by
    rw [quadField, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    change starRingEnd ℂ (Complex.I * (Real.sqrt D : ℂ)) ∈ quadField D
    have hI : starRingEnd ℂ Complex.I = -Complex.I := by simp
    have hR : starRingEnd ℂ (Real.sqrt D : ℂ) = (Real.sqrt D : ℂ) := by simp
    rw [map_mul, hI, hR, neg_mul]
    exact neg_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
  exact hle hx

/-- Complex conjugation restricted to the quadratic field `K_{-D} = ℚ(i√D)`. -/
def quadFieldConj (D : ℕ) : quadField D ≃+* quadField D where
  toFun x := ⟨starRingEnd ℂ x, star_mem_quadField D x.2⟩
  invFun x := ⟨starRingEnd ℂ x, star_mem_quadField D x.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv x := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (map_mul (starRingEnd ℂ) (x : ℂ) (y : ℂ))
  map_add' x y := Subtype.ext (map_add (starRingEnd ℂ) (x : ℂ) (y : ℂ))

theorem maxOrderConj_exists (D : ℕ) (x : quadInt D) :
    ∃ y : quadInt D,
      algebraMap (quadInt D) (quadField D) y =
        quadFieldConj D (algebraMap (quadInt D) (quadField D) x) := by
  have hiff : ∀ {z : quadField D},
      IsIntegral ℤ z ↔ ∃ y : quadInt D, algebraMap (quadInt D) (quadField D) y = z :=
    fun {_} => IsIntegralClosure.isIntegral_iff
  have hx : IsIntegral ℤ (algebraMap (quadInt D) (quadField D) x) :=
    hiff.mpr ⟨x, rfl⟩
  exact hiff.mp (IsIntegral.map (quadFieldConj D).toRingHom.toIntAlgHom hx)

private def maxOrderConjAux (D : ℕ) (x : quadInt D) : quadInt D :=
  (maxOrderConj_exists D x).choose

private theorem maxOrderConjAux_spec (D : ℕ) (x : quadInt D) :
    algebraMap (quadInt D) (quadField D) (maxOrderConjAux D x) =
      quadFieldConj D (algebraMap (quadInt D) (quadField D) x) :=
  (maxOrderConj_exists D x).choose_spec

/-- Complex conjugation restricted to the maximal order `𝒪_{K_{-D}}`. -/
def maxOrderConj (D : ℕ) : quadInt D ≃+* quadInt D where
  toFun := maxOrderConjAux D
  invFun := maxOrderConjAux D
  left_inv x := by
    apply IsFractionRing.injective (quadInt D) (quadField D)
    rw [maxOrderConjAux_spec, maxOrderConjAux_spec]
    exact Subtype.ext (by simp [quadFieldConj])
  right_inv x := by
    apply IsFractionRing.injective (quadInt D) (quadField D)
    rw [maxOrderConjAux_spec, maxOrderConjAux_spec]
    exact Subtype.ext (by simp [quadFieldConj])
  map_mul' x y := by
    apply IsFractionRing.injective (quadInt D) (quadField D)
    rw [map_mul, maxOrderConjAux_spec, maxOrderConjAux_spec, maxOrderConjAux_spec,
      map_mul, map_mul]
  map_add' x y := by
    apply IsFractionRing.injective (quadInt D) (quadField D)
    rw [map_add, maxOrderConjAux_spec, maxOrderConjAux_spec, maxOrderConjAux_spec,
      map_add, map_add]

@[simp]
theorem algebraMap_maxOrderConj (D : ℕ) (x : quadInt D) :
    algebraMap (quadInt D) (quadField D) (maxOrderConj D x) =
      quadFieldConj D (algebraMap (quadInt D) (quadField D) x) :=
  maxOrderConjAux_spec D x

/-- The norm `N(𝔞) = [𝒪_{-D} : 𝔞]` of an integral ideal `𝔞` of `𝒪_{-D}`. -/
def idealNorm (D : ℕ) (I : Ideal (quadOrder D)) : ℕ :=
  Nat.card (quadOrder D ⧸ I)

/-- An integral ideal `𝔞` of `𝒪_{-D}` is primitive if `𝔞 ⊄ m 𝒪_{-D}` for every integer `m > 1`. -/
def IsPrimitiveIdeal (D : ℕ) (I : Ideal (quadOrder D)) : Prop :=
  ∀ m : ℕ, 1 < m → ¬ I ≤ Ideal.span {(m : quadOrder D)}

/-- An integral ideal `𝔞` of `𝒪_{-D}` is coprime to `f` if `𝔞 ≠ (0)` and `gcd(N(𝔞), f) = 1`. -/
def IsCoprimeIdeal (D : ℕ) (I : Ideal (quadOrder D)) (f : ℕ) : Prop :=
  I ≠ ⊥ ∧ Nat.Coprime (idealNorm D I) f

/-- The norm `N(𝔞) = [𝒪_{K_{-D}} : 𝔞]` of an integral ideal `𝔞` of `𝒪_{K_{-D}}`. -/
def maxIdealNorm (D : ℕ) (I : Ideal (quadInt D)) : ℕ :=
  Nat.card (quadInt D ⧸ I)

/-- An integral ideal `𝔞` of `𝒪_{K_{-D}}` is primitive if `𝔞 ⊄ m 𝒪_{K_{-D}}` for every
integer `m > 1`. -/
def IsPrimitiveMaxIdeal (D : ℕ) (I : Ideal (quadInt D)) : Prop :=
  ∀ m : ℕ, 1 < m → ¬ I ≤ Ideal.span {(m : quadInt D)}

/-- An integral ideal `𝔞` of `𝒪_{K_{-D}}` is coprime to `f` if `𝔞 ≠ (0)` and
`gcd(N(𝔞), f) = 1`. -/
def IsCoprimeMaxIdeal (D : ℕ) (I : Ideal (quadInt D)) (f : ℕ) : Prop :=
  I ≠ ⊥ ∧ Nat.Coprime (maxIdealNorm D I) f

/-- The Picard group `Pic(𝒪_{-D})` of invertible fractional ideals of `𝒪_{-D}` modulo principal
fractional ideals. -/
abbrev picOrder (D : ℕ) :=
  ClassGroup (quadOrder D)

/-- The `3`-torsion subgroup `Pic(𝒪_{-D})[3] = {c ∈ Pic(𝒪_{-D}) : c ^ 3 = 1}` of `Pic(𝒪_{-D})`. -/
def pic3Subgroup (D : ℕ) : Subgroup (picOrder D) where
  carrier := {c | c ^ 3 = 1}
  one_mem' := show (1 : picOrder D) ^ 3 = 1 from one_pow 3
  mul_mem' := fun {a b} ha hb => by
    change a ^ 3 = 1 at ha
    change b ^ 3 = 1 at hb
    change (a * b) ^ 3 = 1
    rw [mul_pow, ha, hb, one_mul]
  inv_mem' := fun {a} ha => by
    change a ^ 3 = 1 at ha
    change a⁻¹ ^ 3 = 1
    rw [inv_pow, ha, inv_one]

/-- An integral ideal `𝔞` of `𝒪_{-D}` is invertible and represents `c ∈ Pic(𝒪_{-D})` if its image
in `Frac(𝒪_{-D})` coincides with an invertible fractional ideal of class `c`. -/
def RepresentsPicClass (D : ℕ) (I : Ideal (quadOrder D)) (c : picOrder D) : Prop :=
  ∃ u : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ,
    (u : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) =
      (I : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) ∧
    ClassGroup.mk (FractionRing (quadOrder D)) u = c

/-- An integral ideal `𝔞` of `𝒪_{-D}` is invertible if it represents some class in
`Pic(𝒪_{-D})`. -/
def IsInvertibleIdeal (D : ℕ) (I : Ideal (quadOrder D)) : Prop :=
  ∃ c : picOrder D, RepresentsPicClass D I c

/-- An integral ideal `𝔞` of `𝒪_{K_{-D}}` represents `c ∈ Cl(K_{-D})` if its image in
`Frac(𝒪_{K_{-D}})` coincides with an invertible fractional ideal of class `c`. -/
def RepresentsMaxClass (D : ℕ) (I : Ideal (quadInt D)) (c : ClassGroup (quadInt D)) : Prop :=
  ∃ u : (FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D)))ˣ,
    (u : FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) =
      (I : FractionalIdeal (nonZeroDivisors (quadInt D)) (FractionRing (quadInt D))) ∧
    ClassGroup.mk (FractionRing (quadInt D)) u = c

/-- The canonical ring homomorphism `ℤ/fℤ → 𝒪_{K_{-D₀}} / f 𝒪_{K_{-D₀}}`. -/
def conductorZModRingHom (D₀ f : ℕ) :
    ZMod f →+* (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)}) :=
  (Ideal.Quotient.lift (Ideal.span {(f : ℤ)})
    ((Ideal.Quotient.mk (Ideal.span {(f : quadInt D₀)})).comp (Int.castRingHom (quadInt D₀)))
    (by
      intro a ha
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.mp ha
      change Ideal.Quotient.mk (Ideal.span {(f : quadInt D₀)})
        (((f : ℤ) * k : ℤ) : quadInt D₀) = 0
      rw [Int.cast_mul, Int.cast_natCast, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton]
      exact dvd_mul_right _ _)).comp
    (Int.quotientSpanNatEquivZMod f).symm.toRingHom

/-- The induced unit-group homomorphism `(ℤ/fℤ)ˣ → (𝒪_{K_{-D₀}} / f 𝒪_{K_{-D₀}})ˣ`. -/
def conductorZModMap (D₀ f : ℕ) :
    (ZMod f)ˣ →* (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ :=
  Units.map (conductorZModRingHom D₀ f).toMonoidHom

/-- The abelian conductor quotient group
`G_f(D₀) = (𝒪_{K_{-D₀}} / f 𝒪_{K_{-D₀}})ˣ / im((ℤ/fℤ)ˣ)`. -/
abbrev conductorQuotGroup (D₀ f : ℕ) :=
  (quadInt D₀ ⧸ Ideal.span {(f : quadInt D₀)})ˣ ⧸ (conductorZModMap D₀ f).range

/-- A pair `(𝔞₁, 𝔞₂)` of integral ideals of `𝒪_{K_{-D}}` is degenerate if at least one of
`𝔞₁² a̅₂`, `a̅₁ 𝔞₂²`, `𝔞₁ 𝔞₂` is generated by a rational integer. -/
def IsDegeneratePair (D : ℕ) (I₁ I₂ : Ideal (quadInt D)) : Prop :=
  (∃ m : ℤ, I₁ ^ 2 * Ideal.map (maxOrderConj D).toRingHom I₂ = Ideal.span {(m : quadInt D)}) ∨
  (∃ m : ℤ, Ideal.map (maxOrderConj D).toRingHom I₁ * I₂ ^ 2 = Ideal.span {(m : quadInt D)}) ∨
  (∃ m : ℤ, I₁ * I₂ = Ideal.span {(m : quadInt D)})

end Cl3DhN2Lattice
end
