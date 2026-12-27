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
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.L_quad_field_basis
import Formal.Cl3DhN2Lattice.L_quad_order_basis
import Formal.Cl3DhN2Lattice.L_norm_eq_index
import Formal.Cl3DhN2Lattice.L_prime_splitting
import Formal.Cl3DhN2Lattice.L_cox_coprime_equiv
import Formal.Cl3DhN2Lattice.D_Dp

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma ideal_add_span_nat_eq_top_iff {R : Type*} [CommRing R] (I : Ideal R) (f : ℕ) :
    I + Ideal.span {(f : R)} = ⊤ ↔ ∃ a ∈ I, ∃ b : R, a + (f : R) * b = 1 := by
  constructor
  · intro h
    have h1 : (1 : R) ∈ I + Ideal.span {(f : R)} := by
      rw [h]
      trivial
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp h1
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hc
    exact ⟨a, ha, b, hac⟩
  · rintro ⟨a, ha, b, hab⟩
    refine Ideal.eq_top_of_isUnit_mem _ ?_ isUnit_one
    rw [← hab]
    exact Submodule.add_mem_sup ha (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)

private lemma ideal_map_invol_mem_iff {R : Type*} [CommRing R] (e : R ≃+* R)
    (he : ∀ x, e (e x) = x) (I : Ideal R) (x : R) :
    x ∈ Ideal.map e.toRingHom I ↔ e x ∈ I := by
  rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e (e y) ∈ I
    rw [he]
    exact hy
  · intro hx
    exact ⟨e x, hx, he x⟩

private lemma card_quotient_map_ringEquiv {R : Type*} [CommRing R] (e : R ≃+* R) (I : Ideal R) :
    Nat.card (R ⧸ Ideal.map e.toRingHom I) = Nat.card (R ⧸ I) := by
  let q : (R ⧸ I) →+* (R ⧸ Ideal.map e.toRingHom I) :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk (Ideal.map e.toRingHom I)).comp e.toRingHom)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem e.toRingHom hx))
  have hbij : Function.Bijective q := by
    constructor
    · intro x y hxy
      induction x using Quotient.inductionOn' with
      | _ x =>
        induction y using Quotient.inductionOn' with
        | _ y =>
          change Ideal.Quotient.mk (Ideal.map e.toRingHom I) (e x) =
            Ideal.Quotient.mk (Ideal.map e.toRingHom I) (e y) at hxy
          rw [Ideal.Quotient.eq, ← map_sub] at hxy
          obtain ⟨z, hz, hze⟩ :=
            (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hxy
          have hsub : x - y = z := e.injective hze.symm
          exact Ideal.Quotient.eq.mpr (hsub ▸ hz)
    · intro y
      induction y using Quotient.inductionOn' with
      | _ y =>
        refine ⟨Ideal.Quotient.mk I (e.symm y), ?_⟩
        change Ideal.Quotient.mk (Ideal.map e.toRingHom I) (e (e.symm y)) =
          Ideal.Quotient.mk (Ideal.map e.toRingHom I) y
        rw [e.apply_symm_apply]
  exact (Nat.card_congr (Equiv.ofBijective q hbij)).symm

private lemma map_nonZeroDivisors_ringEquiv {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R'] (e : R ≃+* R') :
    Submonoid.map e.toMonoidHom (nonZeroDivisors R) = nonZeroDivisors R' := by
  ext y
  simp only [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact fun h => hx (e.injective (h.trans (map_zero e).symm))
  · intro hy
    refine ⟨e.symm y, fun h => hy ?_, e.apply_symm_apply y⟩
    have := congrArg e h
    simpa using this

private def mapFractionalIdeal {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r))
    (J : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :
    FractionalIdeal (nonZeroDivisors R') (FractionRing R') where
  val :=
    { carrier := eFrac '' (J : Set (FractionRing R))
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, J.val.add_mem hx hy, map_add eFrac x y⟩
      zero_mem' := ⟨0, J.val.zero_mem, map_zero eFrac⟩
      smul_mem' := by
        rintro r' _ ⟨x, hx, rfl⟩
        refine ⟨e.symm r' • x, J.val.smul_mem (e.symm r') hx, ?_⟩
        simp only [Algebra.smul_def, map_mul, heFrac, e.apply_symm_apply] }
  property := by
    obtain ⟨a, ha, hJ⟩ := J.isFractional
    refine ⟨e a, ?_, ?_⟩
    · rw [mem_nonZeroDivisors_iff_ne_zero] at ha ⊢
      exact fun h => ha (e.injective (by simpa using h))
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨b, hb⟩ := hJ x hx
      refine ⟨e b, ?_⟩
      simp only [Algebra.smul_def] at hb ⊢
      rw [← heFrac b, ← heFrac a, ← map_mul, hb]

private lemma mem_mapFractionalIdeal {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r))
    (J : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
    (y : FractionRing R') :
    y ∈ mapFractionalIdeal e eFrac heFrac J ↔ ∃ x ∈ J, eFrac x = y :=
  Iff.rfl

private lemma mapFractionalIdeal_mono {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r))
    {J₁ J₂ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)}
    (h : J₁ ≤ J₂) :
    mapFractionalIdeal e eFrac heFrac J₁ ≤ mapFractionalIdeal e eFrac heFrac J₂ := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

private lemma mul_le_mapFractionalIdeal {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r))
    (J₁ J₂ : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :
    mapFractionalIdeal e eFrac heFrac J₁ * mapFractionalIdeal e eFrac heFrac J₂ ≤
      mapFractionalIdeal e eFrac heFrac (J₁ * J₂) := by
  rw [FractionalIdeal.mul_le]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x * y, FractionalIdeal.mul_mem_mul hx hy, map_mul eFrac x y⟩

private def mapFractionalIdealEquiv {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r)) :
    FractionalIdeal (nonZeroDivisors R) (FractionRing R) ≃*
      FractionalIdeal (nonZeroDivisors R') (FractionRing R') :=
  have heFrac_symm : ∀ r' : R', eFrac.symm (algebraMap R' (FractionRing R') r') =
      algebraMap R (FractionRing R) (e.symm r') := by
    intro r'
    apply eFrac.injective
    rw [eFrac.apply_symm_apply, heFrac, e.apply_symm_apply]
  have hleft : ∀ J : FractionalIdeal (nonZeroDivisors R) (FractionRing R),
      mapFractionalIdeal e.symm eFrac.symm heFrac_symm
        (mapFractionalIdeal e eFrac heFrac J) = J := by
    intro J
    ext x
    simp only [mem_mapFractionalIdeal]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨eFrac x, ⟨x, hx, rfl⟩, eFrac.symm_apply_apply x⟩
  have hright : ∀ J' : FractionalIdeal (nonZeroDivisors R') (FractionRing R'),
      mapFractionalIdeal e eFrac heFrac
        (mapFractionalIdeal e.symm eFrac.symm heFrac_symm J') = J' := by
    intro J'
    ext y
    simp only [mem_mapFractionalIdeal]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨eFrac.symm y, ⟨y, hy, rfl⟩, eFrac.apply_symm_apply y⟩
  { toFun := mapFractionalIdeal e eFrac heFrac
    invFun := mapFractionalIdeal e.symm eFrac.symm heFrac_symm
    left_inv := hleft
    right_inv := hright
    map_mul' := fun J₁ J₂ => by
      apply le_antisymm
      · have h1 : J₁ * J₂ ≤
            mapFractionalIdeal e.symm eFrac.symm heFrac_symm
              (mapFractionalIdeal e eFrac heFrac J₁ * mapFractionalIdeal e eFrac heFrac J₂) := by
          calc J₁ * J₂
              = mapFractionalIdeal e.symm eFrac.symm heFrac_symm
                  (mapFractionalIdeal e eFrac heFrac J₁) *
                mapFractionalIdeal e.symm eFrac.symm heFrac_symm
                  (mapFractionalIdeal e eFrac heFrac J₂) := by
                    rw [hleft, hleft]
            _ ≤ mapFractionalIdeal e.symm eFrac.symm heFrac_symm
                  (mapFractionalIdeal e eFrac heFrac J₁ *
                    mapFractionalIdeal e eFrac heFrac J₂) :=
                  mul_le_mapFractionalIdeal e.symm eFrac.symm heFrac_symm _ _
        calc mapFractionalIdeal e eFrac heFrac (J₁ * J₂)
            ≤ mapFractionalIdeal e eFrac heFrac
                (mapFractionalIdeal e.symm eFrac.symm heFrac_symm
                  (mapFractionalIdeal e eFrac heFrac J₁ *
                    mapFractionalIdeal e eFrac heFrac J₂)) :=
                mapFractionalIdeal_mono e eFrac heFrac h1
          _ = mapFractionalIdeal e eFrac heFrac J₁ *
                mapFractionalIdeal e eFrac heFrac J₂ := hright _
      · exact mul_le_mapFractionalIdeal e eFrac heFrac J₁ J₂ }

private lemma mapFractionalIdealEquiv_coeIdeal {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r))
    (I : Ideal R) :
    mapFractionalIdealEquiv e eFrac heFrac
        (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      (Ideal.map e.toRingHom I : FractionalIdeal (nonZeroDivisors R') (FractionRing R')) := by
  ext y
  change (∃ x ∈ (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)), eFrac x = y) ↔
    y ∈ (Ideal.map e.toRingHom I : FractionalIdeal (nonZeroDivisors R') (FractionRing R'))
  simp only [FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨e r, Ideal.mem_map_of_mem e.toRingHom hr, (heFrac r).symm⟩
  · rintro ⟨r', hr', rfl⟩
    obtain ⟨r, hr, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hr'
    exact ⟨algebraMap R (FractionRing R) r, ⟨r, hr, rfl⟩, heFrac r⟩

private lemma mapFractionalIdealEquiv_spanSingleton {R R' : Type*} [CommRing R] [CommRing R']
    [IsDomain R] [IsDomain R']
    (e : R ≃+* R')
    (eFrac : FractionRing R ≃+* FractionRing R')
    (heFrac : ∀ r : R, eFrac (algebraMap R (FractionRing R) r) =
      algebraMap R' (FractionRing R') (e r))
    (x : FractionRing R) :
    mapFractionalIdealEquiv e eFrac heFrac
        (FractionalIdeal.spanSingleton (nonZeroDivisors R) x) =
      FractionalIdeal.spanSingleton (nonZeroDivisors R') (eFrac x) := by
  ext y
  change (∃ z ∈ FractionalIdeal.spanSingleton (nonZeroDivisors R) x, eFrac z = y) ↔
    y ∈ FractionalIdeal.spanSingleton (nonZeroDivisors R') (eFrac x)
  simp only [FractionalIdeal.mem_spanSingleton, Algebra.smul_def]
  constructor
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨e r, by rw [map_mul, heFrac]⟩
  · rintro ⟨r', rfl⟩
    refine ⟨algebraMap R (FractionRing R) (e.symm r') * x, ⟨e.symm r', rfl⟩, ?_⟩
    rw [map_mul, heFrac, e.apply_symm_apply]

private lemma classGroup_mk_eq_quotient_mk {R : Type*} [CommRing R] [IsDomain R]
    (u : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ) :
    ClassGroup.mk (FractionRing R) u = QuotientGroup.mk u := by
  simp only [ClassGroup.mk, FractionalIdeal.canonicalEquiv_self]
  congr 1

theorem cox_ideal_ext_contr_bijection
    (D D₀ f : ℕ) (hD : IsNegDisc D) (hD₀ : IsNegFundDisc D₀) (hf : 1 ≤ f)
    (hfac : D = f ^ 2 * D₀) :
    ∃ ι : quadOrder D →+* quadInt D₀,
      (∀ x : quadOrder D,
        ((algebraMap (quadInt D₀) (quadField D₀) (ι x) : quadField D₀) : ℂ) = (x : ℂ)) ∧
      ((∀ I : Ideal (quadOrder D), IsCoprimeIdeal D I f →
          IsCoprimeMaxIdeal D₀ (Ideal.map ι I) f ∧
          Ideal.comap ι (Ideal.map ι I) = I ∧
          Ideal.map ι (Ideal.map (orderConj D).toRingHom I) =
            Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map ι I) ∧
          maxIdealNorm D₀ (Ideal.map ι I) = idealNorm D I) ∧
        (∀ J : Ideal (quadInt D₀), IsCoprimeMaxIdeal D₀ J f →
          IsCoprimeIdeal D (Ideal.comap ι J) f ∧
          Ideal.map ι (Ideal.comap ι J) = J ∧
          Ideal.comap ι (Ideal.map (maxOrderConj D₀).toRingHom J) =
            Ideal.map (orderConj D).toRingHom (Ideal.comap ι J) ∧
          idealNorm D (Ideal.comap ι J) = maxIdealNorm D₀ J) ∧
        (∀ I₁ I₂ : Ideal (quadOrder D), IsCoprimeIdeal D I₁ f → IsCoprimeIdeal D I₂ f →
          IsCoprimeIdeal D (I₁ * I₂) f ∧
          Ideal.map ι (I₁ * I₂) = Ideal.map ι I₁ * Ideal.map ι I₂) ∧
        (∀ J₁ J₂ : Ideal (quadInt D₀), IsCoprimeMaxIdeal D₀ J₁ f → IsCoprimeMaxIdeal D₀ J₂ f →
          IsCoprimeMaxIdeal D₀ (J₁ * J₂) f ∧
          Ideal.comap ι (J₁ * J₂) = Ideal.comap ι J₁ * Ideal.comap ι J₂)) ∧
      (∀ I : Ideal (quadOrder D), IsCoprimeIdeal D I f →
        I * Ideal.map (orderConj D).toRingHom I = Ideal.span {(idealNorm D I : quadOrder D)} ∧
        IsInvertibleIdeal D I ∧
        ∃ u : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ,
          u.val =
            (I : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) ∧
          u.inv =
            FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
              ((idealNorm D I : FractionRing (quadOrder D))⁻¹) *
            (Ideal.map (orderConj D).toRingHom I :
              FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))) ∧
      (∀ ξ : quadOrder D, Nat.Coprime (idealNorm D (Ideal.span {ξ})) f →
        Ideal.comap ι (Ideal.span {ι ξ}) = Ideal.span {ξ}) ∧
      (f = 1 →
        ∃ e : quadOrder D₀ ≃+* quadInt D₀,
          (∀ x : quadOrder D₀,
            ((algebraMap (quadInt D₀) (quadField D₀) (e x) : quadField D₀) : ℂ) = (x : ℂ)) ∧
          ∃! φ : picOrder D₀ ≃* ClassGroup (quadInt D₀),
            ∀ (I : Ideal (quadOrder D₀)) (c : picOrder D₀),
              RepresentsPicClass D₀ I c ↔
                RepresentsMaxClass D₀ (Ideal.map e.toRingHom I) (φ c)) := by
  have hD₀_pos : 1 ≤ D₀ := by
    by_contra h
    have h0 : D₀ = 0 := by omega
    rw [h0, mul_zero] at hfac
    exact absurd hfac (ne_of_gt hD.1)
  obtain ⟨e₀, he₀⟩ := (quadField_ringOfIntegers_eq.2.1 D₀ hD₀).1
  have hmem := quadOrder_mem_iff D f D₀ hD hD₀ hf hfac
  have hcond : (quadOrder D : Set ℂ) =
      {z : ℂ | ∃ (m : ℤ) (α : quadInt D₀),
        z = (m : ℂ) + (f : ℂ) *
          ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)} :=
    hmem.1.2.1
  have hsub_int : (quadOrder D : Set ℂ) ⊆
      {z : ℂ | ∃ α : quadInt D₀,
        z = ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)} :=
    hmem.1.2.2.2
  have hsub : quadOrder D ≤ quadOrder D₀ := by
    intro z hz
    obtain ⟨α, rfl⟩ := hsub_int hz
    have h1 := he₀ (e₀.symm α)
    rw [e₀.apply_symm_apply] at h1
    rw [h1]
    exact (e₀.symm α).2
  let ι : quadOrder D →+* quadInt D₀ := e₀.toRingHom.comp (Subring.inclusion hsub)
  have hι : ∀ x : quadOrder D,
      ((algebraMap (quadInt D₀) (quadField D₀) (ι x) : quadField D₀) : ℂ) = (x : ℂ) := by
    intro x
    exact he₀ ⟨x.1, hsub x.2⟩
  let cInt : quadInt D₀ →+* ℂ :=
    (quadField D₀).subtype.comp (algebraMap (quadInt D₀) (quadField D₀))
  have hcInt_inj : Function.Injective cInt := fun x y hxy =>
    IsFractionRing.injective (quadInt D₀) (quadField D₀) (Subtype.ext hxy)
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    apply Subtype.ext
    rw [← hι x, ← hι y, hxy]
  have hf_mem : ∀ α : quadInt D₀, ∃ x : quadOrder D, ι x = (f : quadInt D₀) * α := by
    intro α
    have hz : (f : ℂ) * ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ) ∈
        quadOrder D := by
      change _ ∈ (quadOrder D : Set ℂ)
      rw [hcond]
      exact ⟨0, α, by simp⟩
    refine ⟨⟨_, hz⟩, ?_⟩
    apply hcInt_inj
    change ((algebraMap (quadInt D₀) (quadField D₀) (ι ⟨_, hz⟩) : quadField D₀) : ℂ) =
      cInt ((f : quadInt D₀) * α)
    rw [hι, map_mul, map_natCast]
    rfl
  have hι_conj : ∀ x : quadOrder D, ι (orderConj D x) = maxOrderConj D₀ (ι x) := by
    intro x
    apply hcInt_inj
    change ((algebraMap (quadInt D₀) (quadField D₀) (ι (orderConj D x)) : quadField D₀) : ℂ) =
      ((algebraMap (quadInt D₀) (quadField D₀) (maxOrderConj D₀ (ι x)) : quadField D₀) : ℂ)
    rw [hι, algebraMap_maxOrderConj]
    change starRingEnd ℂ (x : ℂ) =
      starRingEnd ℂ ((algebraMap (quadInt D₀) (quadField D₀) (ι x) : quadField D₀) : ℂ)
    rw [hι]
  have hι_conj_hom : ι.comp (orderConj D).toRingHom = (maxOrderConj D₀).toRingHom.comp ι :=
    RingHom.ext hι_conj
  have horderConj_invol : ∀ x : quadOrder D, orderConj D (orderConj D x) = x := fun x =>
    Subtype.ext (by simp [orderConj])
  have hmaxOrderConj_invol : ∀ α : quadInt D₀, maxOrderConj D₀ (maxOrderConj D₀ α) = α := by
    intro α
    apply hcInt_inj
    change ((algebraMap (quadInt D₀) (quadField D₀)
        (maxOrderConj D₀ (maxOrderConj D₀ α)) : quadField D₀) : ℂ) =
      ((algebraMap (quadInt D₀) (quadField D₀) α : quadField D₀) : ℂ)
    rw [algebraMap_maxOrderConj, algebraMap_maxOrderConj]
    change starRingEnd ℂ (starRingEnd ℂ _) = _
    simp
  have hcop_iff_ord := (ideal_coprime_norm_iff_comaximal f hf).1 D hD
  have hcop_iff_max := (ideal_coprime_norm_iff_comaximal f hf).2 D₀ hD₀_pos
  have hf_ne_zero : (f : quadInt D₀) ≠ 0 := by
    intro h
    have h1 := congrArg cInt h
    rw [map_natCast, map_zero] at h1
    have : f = 0 := Nat.cast_eq_zero.mp h1
    omega
  -- Contraction properties for coprime ideals J of quadInt D₀
  have hcontr : ∀ J : Ideal (quadInt D₀), IsCoprimeMaxIdeal D₀ J f →
      IsCoprimeIdeal D (Ideal.comap ι J) f ∧
      Ideal.map ι (Ideal.comap ι J) = J ∧
      Ideal.comap ι (Ideal.map (maxOrderConj D₀).toRingHom J) =
        Ideal.map (orderConj D).toRingHom (Ideal.comap ι J) ∧
      idealNorm D (Ideal.comap ι J) = maxIdealNorm D₀ J := by
    intro J ⟨hJ_ne, hJ_cop⟩
    have hI_ne : Ideal.comap ι J ≠ ⊥ := by
      obtain ⟨α, hαJ, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
      obtain ⟨x, hx⟩ := hf_mem α
      have hxI : x ∈ Ideal.comap ι J := by
        change ι x ∈ J
        rw [hx]
        exact J.mul_mem_left (f : quadInt D₀) hαJ
      have hx0 : x ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hx
        exact mul_ne_zero hf_ne_zero hα0 hx.symm
      exact fun hbot => hx0 (by rwa [hbot, Submodule.mem_bot] at hxI)
    have hJ_top : J + Ideal.span {(f : quadInt D₀)} = ⊤ :=
      (hcop_iff_max J hJ_ne).mp hJ_cop
    obtain ⟨α, hαJ, β, hαβ⟩ := (ideal_add_span_nat_eq_top_iff J f).mp hJ_top
    let q : (quadOrder D ⧸ Ideal.comap ι J) →+* (quadInt D₀ ⧸ J) :=
      Ideal.Quotient.lift (Ideal.comap ι J) ((Ideal.Quotient.mk J).comp ι)
        (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    have hq_bij : Function.Bijective q := by
      constructor
      · intro x y hxy
        induction x using Quotient.inductionOn' with
        | _ x =>
          induction y using Quotient.inductionOn' with
          | _ y =>
            change Ideal.Quotient.mk J (ι x) = Ideal.Quotient.mk J (ι y) at hxy
            rw [Ideal.Quotient.eq, ← map_sub] at hxy
            exact Ideal.Quotient.eq.mpr hxy
      · intro y
        induction y using Quotient.inductionOn' with
        | _ y =>
          obtain ⟨x, hx⟩ := hf_mem (y * β)
          refine ⟨Ideal.Quotient.mk (Ideal.comap ι J) x, ?_⟩
          change Ideal.Quotient.mk J (ι x) = Ideal.Quotient.mk J y
          rw [Ideal.Quotient.eq, hx]
          have hsub_eq : (f : quadInt D₀) * (y * β) - y = -(y * α) := by
            calc (f : quadInt D₀) * (y * β) - y
                = y * ((f : quadInt D₀) * β - 1) := by ring
              _ = y * (-α) := by
                    congr 1
                    linear_combination hαβ
              _ = -(y * α) := by ring
          rw [hsub_eq]
          exact J.neg_mem (J.mul_mem_left y hαJ)
    have hnorm : idealNorm D (Ideal.comap ι J) = maxIdealNorm D₀ J :=
      Nat.card_congr (Equiv.ofBijective q hq_bij)
    have hI_cop : IsCoprimeIdeal D (Ideal.comap ι J) f :=
      ⟨hI_ne, hnorm ▸ hJ_cop⟩
    have hmap_comap : Ideal.map ι (Ideal.comap ι J) = J := by
      apply le_antisymm Ideal.map_comap_le
      have hI_top : Ideal.comap ι J + Ideal.span {(f : quadOrder D)} = ⊤ :=
        (hcop_iff_ord (Ideal.comap ι J) hI_ne).mp hI_cop.2
      obtain ⟨a, haI, b, hab⟩ := (ideal_add_span_nat_eq_top_iff (Ideal.comap ι J) f).mp hI_top
      intro z hzJ
      obtain ⟨y, hy⟩ := hf_mem z
      have hyI : y ∈ Ideal.comap ι J := by
        change ι y ∈ J
        rw [hy]
        exact J.mul_mem_left (f : quadInt D₀) hzJ
      have h1 : ι a + (f : quadInt D₀) * ι b = 1 := by
        have := congrArg ι hab
        simpa [map_add, map_mul, map_natCast, map_one] using this
      have hz_eq : z = z * ι a + ι b * ι y := by
        calc z = 1 * z := (one_mul z).symm
          _ = (ι a + (f : quadInt D₀) * ι b) * z := by rw [h1]
          _ = z * ι a + ι b * ((f : quadInt D₀) * z) := by ring
          _ = z * ι a + ι b * ι y := by rw [← hy]
      rw [hz_eq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ z (Ideal.mem_map_of_mem ι haI))
        (Ideal.mul_mem_left _ (ι b) (Ideal.mem_map_of_mem ι hyI))
    have hconj_eq : Ideal.comap ι (Ideal.map (maxOrderConj D₀).toRingHom J) =
        Ideal.map (orderConj D).toRingHom (Ideal.comap ι J) := by
      ext x
      change ι x ∈ Ideal.map (maxOrderConj D₀).toRingHom J ↔
        x ∈ Ideal.map (orderConj D).toRingHom (Ideal.comap ι J)
      rw [ideal_map_invol_mem_iff (maxOrderConj D₀) hmaxOrderConj_invol J (ι x),
        ideal_map_invol_mem_iff (orderConj D) horderConj_invol (Ideal.comap ι J) x,
        ← hι_conj x]
      rfl
    exact ⟨hI_cop, hmap_comap, hconj_eq, hnorm⟩
  -- Extension properties for coprime ideals I of quadOrder D
  have hext : ∀ I : Ideal (quadOrder D), IsCoprimeIdeal D I f →
      IsCoprimeMaxIdeal D₀ (Ideal.map ι I) f ∧
      Ideal.comap ι (Ideal.map ι I) = I ∧
      Ideal.map ι (Ideal.map (orderConj D).toRingHom I) =
        Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map ι I) ∧
      maxIdealNorm D₀ (Ideal.map ι I) = idealNorm D I := by
    intro I ⟨hI_ne, hI_cop⟩
    have hJ_ne : Ideal.map ι I ≠ ⊥ := by
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_ne
      have hxJ : ι x ∈ Ideal.map ι I := Ideal.mem_map_of_mem ι hxI
      have hιx0 : ι x ≠ 0 := fun h => hx0 (hι_inj (by simpa using h))
      exact fun hbot => hιx0 (by rwa [hbot, Submodule.mem_bot] at hxJ)
    have hI_top : I + Ideal.span {(f : quadOrder D)} = ⊤ :=
      (hcop_iff_ord I hI_ne).mp hI_cop
    obtain ⟨a, haI, b, hab⟩ := (ideal_add_span_nat_eq_top_iff I f).mp hI_top
    have hJ_top : Ideal.map ι I + Ideal.span {(f : quadInt D₀)} = ⊤ := by
      rw [ideal_add_span_nat_eq_top_iff]
      refine ⟨ι a, Ideal.mem_map_of_mem ι haI, ι b, ?_⟩
      have := congrArg ι hab
      simpa [map_add, map_mul, map_natCast, map_one] using this
    have hJ_cop : IsCoprimeMaxIdeal D₀ (Ideal.map ι I) f :=
      ⟨hJ_ne, (hcop_iff_max (Ideal.map ι I) hJ_ne).mpr hJ_top⟩
    have hcomap_map : Ideal.comap ι (Ideal.map ι I) = I := by
      apply le_antisymm _ Ideal.le_comap_map
      have haux : ∀ z ∈ Ideal.map ι I,
          ∀ (r : quadInt D₀) (w : quadOrder D),
            ι w = (f : quadInt D₀) * (r * z) → w ∈ I := by
        intro z hz
        rw [Ideal.map] at hz
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨y, hyI, rfl⟩ r w hw
          obtain ⟨u, hu⟩ := hf_mem r
          have hwu : ι w = ι (u * y) := by
            rw [hw, map_mul, hu]
            ring
          rw [hι_inj hwu]
          exact I.mul_mem_left u hyI
        · intro r w hw
          simp only [mul_zero] at hw
          have : w = 0 := hι_inj (by simpa using hw)
          rw [this]
          exact I.zero_mem
        · intro z₁ z₂ _ _ ih₁ ih₂ r w hw
          obtain ⟨w₁, hw₁⟩ := hf_mem (r * z₁)
          obtain ⟨w₂, hw₂⟩ := hf_mem (r * z₂)
          have h1 : w₁ ∈ I := ih₁ r w₁ hw₁
          have h2 : w₂ ∈ I := ih₂ r w₂ hw₂
          have hsum : ι w = ι (w₁ + w₂) := by
            rw [hw, map_add, hw₁, hw₂]
            ring
          rw [hι_inj hsum]
          exact I.add_mem h1 h2
        · intro c z _ ih r w hw
          refine ih (r * c) w ?_
          change ι w = (f : quadInt D₀) * (r * (c * z)) at hw
          rw [hw]
          ring
      intro x hx
      have hfx : (f : quadOrder D) * x ∈ I :=
        haux (ι x) hx 1 ((f : quadOrder D) * x) (by simp [map_mul, map_natCast])
      have hx_eq : x = x * a + b * ((f : quadOrder D) * x) := by
        calc x = 1 * x := (one_mul x).symm
          _ = (a + (f : quadOrder D) * b) * x := by rw [hab]
          _ = x * a + b * ((f : quadOrder D) * x) := by ring
      rw [hx_eq]
      exact I.add_mem (I.mul_mem_left x haI) (I.mul_mem_left b hfx)
    have hconj_eq : Ideal.map ι (Ideal.map (orderConj D).toRingHom I) =
        Ideal.map (maxOrderConj D₀).toRingHom (Ideal.map ι I) := by
      rw [Ideal.map_map, Ideal.map_map, hι_conj_hom]
    have hnorm : maxIdealNorm D₀ (Ideal.map ι I) = idealNorm D I := by
      have h := (hcontr (Ideal.map ι I) hJ_cop).2.2.2
      rw [hcomap_map] at h
      exact h.symm
    exact ⟨hJ_cop, hcomap_map, hconj_eq, hnorm⟩
  -- Multiplicativity for extension
  have hext_mul : ∀ I₁ I₂ : Ideal (quadOrder D),
      IsCoprimeIdeal D I₁ f → IsCoprimeIdeal D I₂ f →
      IsCoprimeIdeal D (I₁ * I₂) f ∧
      Ideal.map ι (I₁ * I₂) = Ideal.map ι I₁ * Ideal.map ι I₂ := by
    intro I₁ I₂ ⟨h1_ne, h1_cop⟩ ⟨h2_ne, h2_cop⟩
    refine ⟨⟨?_, ?_⟩, Ideal.map_mul ι I₁ I₂⟩
    · obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1_ne
      obtain ⟨x₂, hx₂, hx₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2_ne
      have hmem12 : x₁ * x₂ ∈ I₁ * I₂ := Ideal.mul_mem_mul hx₁ hx₂
      exact fun hbot => mul_ne_zero hx₁0 hx₂0 (by rwa [hbot, Submodule.mem_bot] at hmem12)
    · have hmul_ne : I₁ * I₂ ≠ ⊥ := by
        obtain ⟨x₁, hx₁, hx₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1_ne
        obtain ⟨x₂, hx₂, hx₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2_ne
        have hmem12 : x₁ * x₂ ∈ I₁ * I₂ := Ideal.mul_mem_mul hx₁ hx₂
        exact fun hbot => mul_ne_zero hx₁0 hx₂0 (by rwa [hbot, Submodule.mem_bot] at hmem12)
      rw [hcop_iff_ord (I₁ * I₂) hmul_ne, ideal_add_span_nat_eq_top_iff]
      obtain ⟨a₁, ha₁, b₁, hab₁⟩ :=
        (ideal_add_span_nat_eq_top_iff I₁ f).mp ((hcop_iff_ord I₁ h1_ne).mp h1_cop)
      obtain ⟨a₂, ha₂, b₂, hab₂⟩ :=
        (ideal_add_span_nat_eq_top_iff I₂ f).mp ((hcop_iff_ord I₂ h2_ne).mp h2_cop)
      refine ⟨a₁ * a₂, Ideal.mul_mem_mul ha₁ ha₂,
        b₁ * a₂ + a₁ * b₂ + (f : quadOrder D) * b₁ * b₂, ?_⟩
      calc a₁ * a₂ + (f : quadOrder D) * (b₁ * a₂ + a₁ * b₂ + (f : quadOrder D) * b₁ * b₂)
          = (a₁ + (f : quadOrder D) * b₁) * (a₂ + (f : quadOrder D) * b₂) := by ring
        _ = 1 * 1 := by rw [hab₁, hab₂]
        _ = 1 := one_mul 1
  -- Multiplicativity for contraction
  have hcontr_mul : ∀ J₁ J₂ : Ideal (quadInt D₀),
      IsCoprimeMaxIdeal D₀ J₁ f → IsCoprimeMaxIdeal D₀ J₂ f →
      IsCoprimeMaxIdeal D₀ (J₁ * J₂) f ∧
      Ideal.comap ι (J₁ * J₂) = Ideal.comap ι J₁ * Ideal.comap ι J₂ := by
    intro J₁ J₂ hJ₁ hJ₂
    have hmul_ne : J₁ * J₂ ≠ ⊥ := by
      obtain ⟨α₁, hα₁, hα₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ₁.1
      obtain ⟨α₂, hα₂, hα₂0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ₂.1
      have hmem12 : α₁ * α₂ ∈ J₁ * J₂ := Ideal.mul_mem_mul hα₁ hα₂
      exact fun hbot => mul_ne_zero hα₁0 hα₂0 (by rwa [hbot, Submodule.mem_bot] at hmem12)
    have hnorm_mul : maxIdealNorm D₀ (J₁ * J₂) = maxIdealNorm D₀ J₁ * maxIdealNorm D₀ J₂ :=
      (quadInt_prime_splitting D₀ hD₀).2.2.1.2 J₁ J₂ hJ₁.1 hJ₂.1
    refine ⟨⟨hmul_ne, by rw [hnorm_mul]; exact hJ₁.2.mul_left hJ₂.2⟩, ?_⟩
    obtain ⟨hI₁, hmap₁, _, _⟩ := hcontr J₁ hJ₁
    obtain ⟨hI₂, hmap₂, _, _⟩ := hcontr J₂ hJ₂
    obtain ⟨hI₁₂, hmap₁₂⟩ := hext_mul (Ideal.comap ι J₁) (Ideal.comap ι J₂) hI₁ hI₂
    rw [hmap₁, hmap₂] at hmap₁₂
    rw [← hmap₁₂]
    exact (hext (Ideal.comap ι J₁ * Ideal.comap ι J₂) hI₁₂).2.1
  -- Part 2: I * conj(I) = (N(I)) and invertibility
  have hpart2 : ∀ I : Ideal (quadOrder D), IsCoprimeIdeal D I f →
      I * Ideal.map (orderConj D).toRingHom I = Ideal.span {(idealNorm D I : quadOrder D)} ∧
      IsInvertibleIdeal D I ∧
      ∃ u : (FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D)))ˣ,
        u.val =
          (I : FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) ∧
        u.inv =
          FractionalIdeal.spanSingleton (nonZeroDivisors (quadOrder D))
            ((idealNorm D I : FractionRing (quadOrder D))⁻¹) *
          (Ideal.map (orderConj D).toRingHom I :
            FractionalIdeal (nonZeroDivisors (quadOrder D)) (FractionRing (quadOrder D))) := by
    intro I hI
    obtain ⟨hJ_cop, _, hconj_ext, hnorm_ext⟩ := hext I hI
    have hIbar_ne : Ideal.map (orderConj D).toRingHom I ≠ ⊥ := by
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI.1
      have hx' : orderConj D x ∈ Ideal.map (orderConj D).toRingHom I :=
        Ideal.mem_map_of_mem (orderConj D).toRingHom hxI
      have hne' : orderConj D x ≠ 0 :=
        fun h => hx0 ((orderConj D).injective (by simpa using h))
      exact fun hbot => hne' (by rwa [hbot, Submodule.mem_bot] at hx')
    have hIbar_norm : idealNorm D (Ideal.map (orderConj D).toRingHom I) = idealNorm D I :=
      card_quotient_map_ringEquiv (orderConj D) I
    have hIbar_cop : IsCoprimeIdeal D (Ideal.map (orderConj D).toRingHom I) f :=
      ⟨hIbar_ne, hIbar_norm ▸ hI.2⟩
    have hprod_cop : IsCoprimeIdeal D (I * Ideal.map (orderConj D).toRingHom I) f :=
      (hext_mul I (Ideal.map (orderConj D).toRingHom I) hI hIbar_cop).1
    have hN_pos : 0 < idealNorm D I :=
      ((quadOrder_norm_eq_index D hD).2.2.2 I hI.1).2
    have hspan_ne : Ideal.span {(idealNorm D I : quadOrder D)} ≠ ⊥ := by
      intro hbot
      have hmemN : (idealNorm D I : quadOrder D) ∈ Ideal.span {(idealNorm D I : quadOrder D)} :=
        Ideal.subset_span (Set.mem_singleton _)
      rw [hbot, Submodule.mem_bot] at hmemN
      have h0 : idealNorm D I = 0 := Nat.cast_eq_zero.mp hmemN
      omega
    have hspan_norm :
        idealNorm D (Ideal.span {(idealNorm D I : quadOrder D)}) = (idealNorm D I) ^ 2 :=
      (quadOrder_norm_eq_index D hD).2.2.1 (idealNorm D I) hN_pos
    have hspan_cop : IsCoprimeIdeal D (Ideal.span {(idealNorm D I : quadOrder D)}) f :=
      ⟨hspan_ne, by rw [hspan_norm]; exact hI.2.pow_left 2⟩
    have hmap_eq : Ideal.map ι (I * Ideal.map (orderConj D).toRingHom I) =
        Ideal.map ι (Ideal.span {(idealNorm D I : quadOrder D)}) := by
      rw [Ideal.map_mul, hconj_ext,
        (quadInt_prime_splitting D₀ hD₀).2.2.2.1 (Ideal.map ι I) hJ_cop.1,
        hnorm_ext, Ideal.map_span, Set.image_singleton, map_natCast]
    have hmul_eq : I * Ideal.map (orderConj D).toRingHom I =
        Ideal.span {(idealNorm D I : quadOrder D)} := by
      have h1 := (hext (I * Ideal.map (orderConj D).toRingHom I) hprod_cop).2.1
      have h2 := (hext (Ideal.span {(idealNorm D I : quadOrder D)}) hspan_cop).2.1
      rw [← h1, hmap_eq, h2]
    let S := nonZeroDivisors (quadOrder D)
    let K := FractionRing (quadOrder D)
    let val_fi : FractionalIdeal S K := (I : FractionalIdeal S K)
    let inv_fi : FractionalIdeal S K :=
      FractionalIdeal.spanSingleton S ((idealNorm D I : K)⁻¹) *
        (Ideal.map (orderConj D).toRingHom I : FractionalIdeal S K)
    have hN_ne_K : (idealNorm D I : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)
    have hval_inv : val_fi * inv_fi = 1 := by
      dsimp only [val_fi, inv_fi]
      rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul, hmul_eq,
        FractionalIdeal.coeIdeal_span_singleton, map_natCast,
        FractionalIdeal.spanSingleton_mul_spanSingleton,
        inv_mul_cancel₀ hN_ne_K, FractionalIdeal.spanSingleton_one]
    let u : (FractionalIdeal S K)ˣ :=
      ⟨val_fi, inv_fi, hval_inv, mul_comm inv_fi val_fi ▸ hval_inv⟩
    exact ⟨hmul_eq, ⟨ClassGroup.mk K u, u, rfl, rfl⟩, u, rfl, rfl⟩
  -- Part 3: Principal ideal contraction
  have hpart3 : ∀ ξ : quadOrder D, Nat.Coprime (idealNorm D (Ideal.span {ξ})) f →
      Ideal.comap ι (Ideal.span {ι ξ}) = Ideal.span {ξ} := by
    intro ξ hcop
    by_cases hξ : ξ = 0
    · subst hξ
      rw [map_zero, Ideal.span_singleton_zero, Ideal.span_singleton_zero]
      ext x
      change ι x = 0 ↔ x = 0
      exact ⟨fun h => hι_inj (by simpa using h), fun h => by simp [h]⟩
    · have hsp_ne : Ideal.span {ξ} ≠ ⊥ := by
        intro hbot
        have hmemξ : ξ ∈ Ideal.span {ξ} := Ideal.subset_span (Set.mem_singleton _)
        rw [hbot, Submodule.mem_bot] at hmemξ
        exact hξ hmemξ
      have h := (hext (Ideal.span {ξ}) ⟨hsp_ne, hcop⟩).2.1
      rw [Ideal.map_span, Set.image_singleton] at h
      exact h
  -- Part 4: Canonical Picard-class group isomorphism when f = 1
  have hpart4 : f = 1 →
      ∃ e : quadOrder D₀ ≃+* quadInt D₀,
        (∀ x : quadOrder D₀,
          ((algebraMap (quadInt D₀) (quadField D₀) (e x) : quadField D₀) : ℂ) = (x : ℂ)) ∧
        ∃! φ : picOrder D₀ ≃* ClassGroup (quadInt D₀),
          ∀ (I : Ideal (quadOrder D₀)) (c : picOrder D₀),
            RepresentsPicClass D₀ I c ↔
              RepresentsMaxClass D₀ (Ideal.map e.toRingHom I) (φ c) := by
    intro _
    refine ⟨e₀, he₀, ?_⟩
    let S₀ := nonZeroDivisors (quadOrder D₀)
    let K₀ := FractionRing (quadOrder D₀)
    let S₁ := nonZeroDivisors (quadInt D₀)
    let K₁ := FractionRing (quadInt D₀)
    let eFrac : K₀ ≃+* K₁ :=
      IsLocalization.ringEquivOfRingEquiv K₀ K₁ e₀ (map_nonZeroDivisors_ringEquiv e₀)
    have heFrac : ∀ r : quadOrder D₀,
        eFrac (algebraMap (quadOrder D₀) K₀ r) = algebraMap (quadInt D₀) K₁ (e₀ r) :=
      fun r => IsLocalization.ringEquivOfRingEquiv_eq _ r
    let eFI := mapFractionalIdealEquiv e₀ eFrac heFrac
    let eUnits : (FractionalIdeal S₀ K₀)ˣ ≃* (FractionalIdeal S₁ K₁)ˣ :=
      Units.mapEquiv eFI
    have heUnits_princ :
        (toPrincipalIdeal (quadOrder D₀) K₀).range.map eUnits.toMonoidHom =
        (toPrincipalIdeal (quadInt D₀) K₁).range := by
      ext v
      simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.toMonoidHom_eq_coe,
        MonoidHom.coe_coe]
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨Units.map eFrac.toMonoidHom x, ?_⟩
        apply Units.ext
        show (toPrincipalIdeal (quadInt D₀) K₁ (Units.map eFrac.toMonoidHom x) :
            FractionalIdeal S₁ K₁) =
          eFI (toPrincipalIdeal (quadOrder D₀) K₀ x : FractionalIdeal S₀ K₀)
        rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, mapFractionalIdealEquiv_spanSingleton]
        rfl
      · rintro ⟨x', rfl⟩
        refine ⟨toPrincipalIdeal (quadOrder D₀) K₀ (Units.map eFrac.symm.toMonoidHom x'),
          ⟨Units.map eFrac.symm.toMonoidHom x', rfl⟩, ?_⟩
        apply Units.ext
        show eFI (toPrincipalIdeal (quadOrder D₀) K₀ (Units.map eFrac.symm.toMonoidHom x') :
            FractionalIdeal S₀ K₀) =
          (toPrincipalIdeal (quadInt D₀) K₁ x' : FractionalIdeal S₁ K₁)
        rw [coe_toPrincipalIdeal, coe_toPrincipalIdeal, mapFractionalIdealEquiv_spanSingleton]
        change FractionalIdeal.spanSingleton S₁ (eFrac (eFrac.symm (x' : K₁))) =
          FractionalIdeal.spanSingleton S₁ (x' : K₁)
        rw [eFrac.apply_symm_apply]
    let φ : picOrder D₀ ≃* ClassGroup (quadInt D₀) :=
      QuotientGroup.congr
        (toPrincipalIdeal (quadOrder D₀) K₀).range
        (toPrincipalIdeal (quadInt D₀) K₁).range
        eUnits heUnits_princ
    have hφ_mk : ∀ u : (FractionalIdeal S₀ K₀)ˣ,
        φ (ClassGroup.mk K₀ u) = ClassGroup.mk K₁ (eUnits u) := by
      intro u
      change φ (ClassGroup.mk (FractionRing (quadOrder D₀)) u) =
        ClassGroup.mk (FractionRing (quadInt D₀)) (eUnits u)
      rw [classGroup_mk_eq_quotient_mk u, classGroup_mk_eq_quotient_mk (eUnits u)]
      rfl
    have hφ_spec : ∀ (I : Ideal (quadOrder D₀)) (c : picOrder D₀),
        RepresentsPicClass D₀ I c ↔
          RepresentsMaxClass D₀ (Ideal.map e₀.toRingHom I) (φ c) := by
      intro I c
      constructor
      · rintro ⟨u, huI, rfl⟩
        refine ⟨eUnits u, ?_, (hφ_mk u).symm⟩
        change eFI u.val = _
        rw [huI, mapFractionalIdealEquiv_coeIdeal]
      · rintro ⟨v, hvI, hvc⟩
        refine ⟨eUnits.symm v, ?_, ?_⟩
        · change eFI.symm v.val = _
          rw [hvI, ← mapFractionalIdealEquiv_coeIdeal e₀ eFrac heFrac I, eFI.symm_apply_apply]
        · apply φ.injective
          rw [hφ_mk, eUnits.apply_symm_apply, hvc]
    refine ⟨φ, hφ_spec, ?_⟩
    intro ψ hψ
    ext c
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨a, ha, hu_frac⟩ := u.val.isFractional
    have ha0 : algebraMap (quadOrder D₀) K₀ a ≠ 0 := by
      intro h
      have h0 : a = 0 := IsFractionRing.injective (quadOrder D₀) K₀ (by simpa using h)
      exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) h0
    let ua := toPrincipalIdeal (quadOrder D₀) K₀
      (Units.mk0 (algebraMap (quadOrder D₀) K₀ a) ha0)
    let u' := ua * u
    have hu'_le_one : u'.val ≤ 1 := by
      change (ua * u).val ≤ 1
      rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.mul_le]
      intro z hz x hx
      rw [FractionalIdeal.mem_spanSingleton] at hz
      obtain ⟨r, rfl⟩ := hz
      obtain ⟨b, hb⟩ := hu_frac x hx
      rw [Algebra.smul_def] at hb
      rw [← FractionalIdeal.spanSingleton_one, FractionalIdeal.mem_spanSingleton]
      refine ⟨r * b, ?_⟩
      rw [Algebra.smul_def, mul_one, Algebra.smul_def, Units.val_mk0, map_mul]
      calc algebraMap (quadOrder D₀) K₀ r * algebraMap (quadOrder D₀) K₀ b
          = algebraMap (quadOrder D₀) K₀ r * (algebraMap (quadOrder D₀) K₀ a * x) := by rw [hb]
        _ = algebraMap (quadOrder D₀) K₀ r * algebraMap (quadOrder D₀) K₀ a * x := by ring
    let I : Ideal (quadOrder D₀) :=
      { carrier := {r : quadOrder D₀ | algebraMap (quadOrder D₀) K₀ r ∈ u'.val}
        add_mem' := fun {r₁ r₂} h₁ h₂ => by
          change algebraMap (quadOrder D₀) K₀ (r₁ + r₂) ∈ u'.val
          rw [map_add]
          exact u'.val.val.add_mem h₁ h₂
        zero_mem' := by
          change algebraMap (quadOrder D₀) K₀ 0 ∈ u'.val
          rw [map_zero]
          exact u'.val.val.zero_mem
        smul_mem' := fun r {s} hs => by
          change algebraMap (quadOrder D₀) K₀ (r * s) ∈ u'.val
          rw [map_mul, ← Algebra.smul_def]
          exact u'.val.val.smul_mem r hs }
    have hI_eq : u'.val = (I : FractionalIdeal S₀ K₀) := by
      ext y
      rw [FractionalIdeal.mem_coeIdeal]
      constructor
      · intro hy
        have hy1 : y ∈ (1 : FractionalIdeal S₀ K₀) := hu'_le_one hy
        rw [← FractionalIdeal.spanSingleton_one, FractionalIdeal.mem_spanSingleton] at hy1
        obtain ⟨r, rfl⟩ := hy1
        simp only [Algebra.smul_def, mul_one] at hy ⊢
        exact ⟨r, hy, rfl⟩
      · rintro ⟨r, hr, rfl⟩
        exact hr
    have hu'_mk : ClassGroup.mk K₀ u' = QuotientGroup.mk u := by
      change ClassGroup.mk (FractionRing (quadOrder D₀)) u' = QuotientGroup.mk u
      rw [classGroup_mk_eq_quotient_mk u']
      change QuotientGroup.mk (ua * u) = QuotientGroup.mk u
      rw [QuotientGroup.mk_mul]
      have hua : (QuotientGroup.mk ua : picOrder D₀) = 1 :=
        (QuotientGroup.eq_one_iff ua).mpr ⟨_, rfl⟩
      rw [hua, one_mul]
    have hrep : RepresentsPicClass D₀ I (QuotientGroup.mk u) :=
      ⟨u', hI_eq, hu'_mk⟩
    obtain ⟨v₁, hv₁I, hv₁c⟩ := (hψ I (QuotientGroup.mk u)).mp hrep
    obtain ⟨v₂, hv₂I, hv₂c⟩ := (hφ_spec I (QuotientGroup.mk u)).mp hrep
    have hv_eq : v₁ = v₂ := Units.ext (hv₁I.trans hv₂I.symm)
    rw [← hv₁c, ← hv₂c, hv_eq]
  exact ⟨ι, hι, ⟨hext, hcontr, hext_mul, hcontr_mul⟩, hpart2, hpart3, hpart4⟩

end Cl3DhN2Lattice
end
