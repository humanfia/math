-- Adapted from: here:o019
-- Rational averaging of locally constant orbit sections (session x0051).
import Mathlib
import Submission.Seed.HSPort.HilbertSmith.Padic

/-!
# Rational averaging of locally constant functions on p-adic orbits

This supplies the sectionwise retraction of the constant-rational sheaf unit.
The construction uses uniform finite cyclic averages, so its values stay rational.
-/

namespace Submission.Lib.HS304RationalOrbitAverage

open Set Filter Topology
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

/-- A locally constant function on a compact parameter space varies locally
constantly as a whole function when its other parameter varies. -/
theorem locallyConstant_parameter {K X A : Type*} [TopologicalSpace K]
    [CompactSpace K] [TopologicalSpace X] {F : K × X → A}
    (hF : IsLocallyConstant F) : IsLocallyConstant (fun x : X => fun k : K => F (k, x)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ k ∈ (Set.univ : Set K), F (k, y) = F (k, x) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun k _ => ?_
    have h₁ := (hF.comp_continuous continuous_swap).eventually_eq (x, k)
    have h₂ := (hF.comp_continuous
      (show Continuous (fun q : X × K => (q.2, x)) from
        continuous_snd.prodMk continuous_const)).eventually_eq (x, k)
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    exact hy₁.trans hy₂.symm
  filter_upwards [h] with y hy
  exact funext fun k => hy k (Set.mem_univ k)

/-- Every locally constant function on `ℤ_p` is invariant under one of the
standard open subgroups. -/
theorem exists_padic_period {A : Type*} (f : LocallyConstant (PadicInt p) A) :
    ∃ k : ℕ, ∀ (a x : PadicInt p), f ((p : PadicInt p) ^ k * a + x) = f x := by
  have h : ∀ᶠ a in 𝓝 (0 : PadicInt p), ∀ x : PadicInt p, f (a + x) = f x := by
    have hF := locallyConstant_parameter
      (f.isLocallyConstant.comp_continuous
        (show Continuous (fun q : PadicInt p × PadicInt p => q.2 + q.1) by fun_prop))
    have he := hF.eventually_eq (0 : PadicInt p)
    filter_upwards [he] with a ha x
    simpa using congrFun ha x
  obtain ⟨k, hk⟩ := Submission.Seed.HSPort.HilbertSmith.exists_pow_forall_of_eventually h
  exact ⟨k, hk⟩

/-- Locally constant functions on `ℤ_p` factor through finite cyclic quotients. -/
theorem exists_factor_toZModPow {A : Type*} (f : LocallyConstant (PadicInt p) A) :
    ∃ (k : ℕ) (g : ZMod (p ^ k) → A),
      ∀ x : PadicInt p, f x = g (PadicInt.toZModPow k x) := by
  classical
  obtain ⟨k, hk⟩ := exists_padic_period f
  have hq := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k)
  refine ⟨k, fun j => f (hq j).choose, fun x => ?_⟩
  have hz : PadicInt.toZModPow k ((hq (PadicInt.toZModPow k x)).choose - x) = 0 := by
    rw [map_sub, (hq (PadicInt.toZModPow k x)).choose_spec, sub_self]
  have hm : (hq (PadicInt.toZModPow k x)).choose - x ∈
      (Ideal.span {(p : PadicInt p) ^ k} : Ideal (PadicInt p)) := by
    rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker]
  obtain ⟨a, ha⟩ := (Submission.Seed.HSPort.HilbertSmith.mem_span_pow_iff k _).mp hm
  have he := hk a x
  rw [ha, sub_add_cancel] at he
  exact he.symm

section FiniteMean

variable {A B : Type*} [AddGroup A] [AddGroup B] [Fintype A] [Fintype B]

/-- Uniform averages are compatible with surjective finite group homomorphisms. -/
theorem finite_expect_comp_surjective (q : A →+ B) (hq : Function.Surjective q)
    (f : B → ℚ) : (𝔼 a : A, f (q a)) = 𝔼 b : B, f b := by
  classical
  have ht (b : B) : (𝔼 a : A, f (q a + b)) = 𝔼 a : A, f (q a) := by
    obtain ⟨a, rfl⟩ := hq b
    simpa only [← map_add] using Fintype.expect_equiv (Equiv.addRight a)
      (fun x : A => f (q (x + a))) (fun x : A => f (q x)) (fun _ => rfl)
  calc
    (𝔼 a : A, f (q a)) = 𝔼 b : B, 𝔼 a : A, f (q a + b) := by simp only [ht, Fintype.expect_const]
    _ = 𝔼 a : A, 𝔼 b : B, f (q a + b) := Finset.expect_comm _ _ _
    _ = 𝔼 b : B, f b := by
      simp only [show ∀ a : A, (𝔼 b : B, f (q a + b)) = 𝔼 b : B, f b from
        fun a => Fintype.expect_equiv (Equiv.addLeft (q a))
          (fun b : B => f (q a + b)) f (fun _ => rfl), Fintype.expect_const]

end FiniteMean

local instance pow_neZero (k : ℕ) : NeZero (p ^ k) :=
  ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

/-- The average of a function through a finite quotient does not depend on the quotient. -/
theorem finite_quotient_average_eq {f : PadicInt p → ℚ} {k l : ℕ}
    {g : ZMod (p ^ k) → ℚ} {h : ZMod (p ^ l) → ℚ}
    (hg : ∀ x, f x = g (PadicInt.toZModPow k x))
    (hh : ∀ x, f x = h (PadicInt.toZModPow l x)) :
    (𝔼 j : ZMod (p ^ k), g j) = 𝔼 j : ZMod (p ^ l), h j := by
  classical
  let m := max k l
  let qk : ZMod (p ^ m) →+* ZMod (p ^ k) :=
    ZMod.castHom (pow_dvd_pow p (le_max_left k l)) _
  let ql : ZMod (p ^ m) →+* ZMod (p ^ l) :=
    ZMod.castHom (pow_dvd_pow p (le_max_right k l)) _
  have hkg (x : PadicInt p) : qk (PadicInt.toZModPow m x) = PadicInt.toZModPow k x := by
    exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow k m (le_max_left k l)) x
  have hlh (x : PadicInt p) : ql (PadicInt.toZModPow m x) = PadicInt.toZModPow l x := by
    exact RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow l m (le_max_right k l)) x
  have he (j : ZMod (p ^ m)) : g (qk j) = h (ql j) := by
    obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) m) j
    rw [hkg, hlh, ← hg x, ← hh x]
  calc
    (𝔼 j : ZMod (p ^ k), g j) = 𝔼 j : ZMod (p ^ m), g (qk j) :=
      (finite_expect_comp_surjective qk.toAddMonoidHom (ZMod.ringHom_surjective qk) g).symm
    _ = 𝔼 j : ZMod (p ^ m), h (ql j) := by simp only [he]
    _ = 𝔼 j : ZMod (p ^ l), h j :=
      finite_expect_comp_surjective ql.toAddMonoidHom (ZMod.ringHom_surjective ql) h

/-- Rational Haar averaging on locally constant functions, computed at any finite quotient. -/
noncomputable def padicMean (f : LocallyConstant (PadicInt p) ℚ) : ℚ :=
  let h := exists_factor_toZModPow f
  𝔼 j : ZMod (p ^ h.choose), h.choose_spec.choose j

/-- Any finite quotient through which the function factors computes its mean. -/
theorem padicMean_eq (f : LocallyConstant (PadicInt p) ℚ) {k : ℕ}
    {g : ZMod (p ^ k) → ℚ} (hg : ∀ x, f x = g (PadicInt.toZModPow k x)) :
    padicMean f = 𝔼 j : ZMod (p ^ k), g j := by
  unfold padicMean
  exact finite_quotient_average_eq (exists_factor_toZModPow f).choose_spec.choose_spec hg

@[simp]
theorem padicMean_const (r : ℚ) : padicMean (LocallyConstant.const (PadicInt p) r) = r := by
  rw [padicMean_eq _ (k := 0) (g := fun _ => r) (fun _ => rfl)]
  exact Fintype.expect_const r

@[simp]
theorem padicMean_add (f g : LocallyConstant (PadicInt p) ℚ) :
    padicMean (f + g) = padicMean f + padicMean g := by
  let fg : LocallyConstant (PadicInt p) (ℚ × ℚ) :=
    ⟨fun x => (f x, g x), f.isLocallyConstant.prodMk g.isLocallyConstant⟩
  obtain ⟨k, h, hh⟩ := exists_factor_toZModPow fg
  have hf (x : PadicInt p) : f x = (h (PadicInt.toZModPow k x)).1 :=
    congrArg Prod.fst (hh x)
  have hg (x : PadicInt p) : g x = (h (PadicInt.toZModPow k x)).2 :=
    congrArg Prod.snd (hh x)
  have hfg (x : PadicInt p) : (f + g) x =
      (h (PadicInt.toZModPow k x)).1 + (h (PadicInt.toZModPow k x)).2 := by
    exact congrArg₂ (· + ·) (hf x) (hg x)
  rw [padicMean_eq (f + g) (k := k) (g := fun j => (h j).1 + (h j).2) hfg,
    padicMean_eq f (k := k) (g := fun j => (h j).1) hf,
    padicMean_eq g (k := k) (g := fun j => (h j).2) hg]
  exact Finset.expect_add_distrib _ _ _

@[simp]
theorem padicMean_smul (r : ℚ) (f : LocallyConstant (PadicInt p) ℚ) :
    padicMean (r • f) = r • padicMean f := by
  obtain ⟨k, g, hg⟩ := exists_factor_toZModPow f
  have hs (x : PadicInt p) : (r • f) x = r • g (PadicInt.toZModPow k x) := by
    exact congrArg (r • ·) (hg x)
  rw [padicMean_eq (r • f) (k := k) (g := fun j => r • g j) hs, padicMean_eq f hg]
  exact (Finset.smul_expect _ _ _).symm

/-- Rational averaging is a linear functional. -/
noncomputable def padicMeanLinear : LocallyConstant (PadicInt p) ℚ →ₗ[ℚ] ℚ where
  toFun := padicMean
  map_add' := padicMean_add
  map_smul' := padicMean_smul

/-- Translation preserves the rational mean. -/
theorem padicMean_add_right (f : LocallyConstant (PadicInt p) ℚ) (a : PadicInt p) :
    padicMean (f.comap ⟨fun x => x + a, by fun_prop⟩) = padicMean f := by
  obtain ⟨k, g, hg⟩ := exists_factor_toZModPow f
  have hs (x : PadicInt p) :
      f.comap ⟨fun x => x + a, by fun_prop⟩ x =
        g (PadicInt.toZModPow k x + PadicInt.toZModPow k a) := by
    change f (x + a) = _
    simpa only [map_add] using hg (x + a)
  rw [padicMean_eq _ (k := k) (g := fun j => g (j + PadicInt.toZModPow k a)) hs,
    padicMean_eq f hg]
  exact Fintype.expect_equiv (Equiv.addRight (PadicInt.toZModPow k a))
    _ _ (fun _ => rfl)

section OrbitMean

variable {X : Type*} [TopologicalSpace X] [AddAction (PadicInt p) X]
  [ContinuousVAdd (PadicInt p) X]

/-- Restriction of a locally constant function to an orbit parameterization. -/
noncomputable def orbitFunction (f : LocallyConstant X ℚ) (x : X) : LocallyConstant (PadicInt p) ℚ :=
  f.comap ⟨fun a => a +ᵥ x, by fun_prop⟩

theorem orbitFunction_locallyConstant (f : LocallyConstant X ℚ) :
    IsLocallyConstant (orbitFunction (p := p) f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have H := locallyConstant_parameter
    (f.isLocallyConstant.comp_continuous
      (show Continuous (fun q : PadicInt p × X => q.1 +ᵥ q.2) by fun_prop))
  filter_upwards [H.eventually_eq x] with y hy
  exact LocallyConstant.ext fun a => congrFun hy a

/-- The average along a p-adic orbit is locally constant, even for a noncompact source. -/
noncomputable def orbitMean (f : LocallyConstant X ℚ) : LocallyConstant X ℚ where
  toFun x := padicMean (orbitFunction (p := p) f x)
  isLocallyConstant := (orbitFunction_locallyConstant (p := p) f).comp padicMean

/-- The mean is invariant under the original action. -/
theorem orbitMean_invariant (f : LocallyConstant X ℚ) (a : PadicInt p) (x : X) :
    orbitMean (p := p) f (a +ᵥ x) = orbitMean (p := p) f x := by
  have he : orbitFunction (p := p) f (a +ᵥ x) =
      (orbitFunction (p := p) f x).comap ⟨fun b => b + a, by fun_prop⟩ := by
    apply LocallyConstant.ext
    intro b
    exact congrArg f (add_vadd b a x).symm
  change padicMean _ = padicMean _
  rw [he, padicMean_add_right]

@[simp]
theorem orbitMean_add (f g : LocallyConstant X ℚ) :
    orbitMean (p := p) (f + g) = orbitMean (p := p) f + orbitMean (p := p) g := by
  apply LocallyConstant.ext
  intro x
  change padicMean (orbitFunction (p := p) f x + orbitFunction (p := p) g x) =
    padicMean (orbitFunction (p := p) f x) + padicMean (orbitFunction (p := p) g x)
  exact padicMean_add _ _

@[simp]
theorem orbitMean_smul (r : ℚ) (f : LocallyConstant X ℚ) :
    orbitMean (p := p) (r • f) = r • orbitMean (p := p) f := by
  apply LocallyConstant.ext
  intro x
  change padicMean (r • orbitFunction (p := p) f x) = r • padicMean (orbitFunction (p := p) f x)
  exact padicMean_smul _ _

/-- Averaging fixes all functions that were constant along orbits. -/
theorem orbitMean_of_invariant (f : LocallyConstant X ℚ)
    (hf : ∀ (a : PadicInt p) (x : X), f (a +ᵥ x) = f x) : orbitMean (p := p) f = f := by
  apply LocallyConstant.ext
  intro x
  have he : orbitFunction (p := p) f x = LocallyConstant.const (PadicInt p) (f x) :=
    LocallyConstant.ext fun a => hf a x
  change padicMean _ = f x
  rw [he, padicMean_const]

/-- The descended rational average on the orbit space. -/
noncomputable def quotientMean (f : LocallyConstant X ℚ) :
    LocallyConstant (Quotient (AddAction.orbitRel (PadicInt p) X)) ℚ := by
  let h : ∀ x y : X, AddAction.orbitRel (PadicInt p) X x y → orbitMean (p := p) f x = orbitMean (p := p) f y := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := AddAction.mem_orbit_iff.mp hxy
    exact orbitMean_invariant f a y
  refine ⟨Quotient.lift (orbitMean (p := p) f) h, fun s => ?_⟩
  exact isQuotientMap_quotient_mk'.isOpen_preimage.mp ((orbitMean (p := p) f).isLocallyConstant s)

@[simp]
theorem quotientMean_mk (f : LocallyConstant X ℚ) (x : X) :
    quotientMean (p := p) f (Quotient.mk'' x) = orbitMean (p := p) f x := rfl

/-- The quotient pullback is split by rational averaging. -/
theorem quotientMean_pullback
    (f : LocallyConstant (Quotient (AddAction.orbitRel (PadicInt p) X)) ℚ) :
    quotientMean (p := p) (f.comap ⟨Quotient.mk'', continuous_quot_mk⟩) = f := by
  apply LocallyConstant.ext
  intro y
  induction y using Quotient.inductionOn with
  | h x =>
    rw [quotientMean_mk]
    have hi : ∀ (a : PadicInt p) (z : X),
        f.comap ⟨Quotient.mk'', continuous_quot_mk⟩ (a +ᵥ z) =
          f.comap ⟨Quotient.mk'', continuous_quot_mk⟩ z := by
      intro a z
      change f (Quotient.mk'' (a +ᵥ z)) = f (Quotient.mk'' z)
      congr 1
      exact Quotient.sound (AddAction.mem_orbit_iff.mpr ⟨a, rfl⟩)
    rw [orbitMean_of_invariant (p := p) _ hi]
    rfl

/-- Averaging commutes with equivariant pullback, in particular with restriction
along inclusions of invariant subspaces. -/
theorem orbitMean_natural {Y : Type*} [TopologicalSpace Y] [AddAction (PadicInt p) Y]
    [ContinuousVAdd (PadicInt p) Y] (q : C(X, Y))
    (hq : ∀ (a : PadicInt p) (x : X), q (a +ᵥ x) = a +ᵥ q x)
    (f : LocallyConstant Y ℚ) :
    orbitMean (p := p) (f.comap q) = (orbitMean (p := p) f).comap q := by
  apply LocallyConstant.ext
  intro x
  change padicMean _ = padicMean _
  congr 1
  apply LocallyConstant.ext
  intro a
  exact congrArg f (hq a x)

@[simp]
theorem quotientMean_add (f g : LocallyConstant X ℚ) :
    quotientMean (p := p) (f + g) = quotientMean (p := p) f + quotientMean (p := p) g := by
  apply LocallyConstant.ext
  intro y
  induction y using Quotient.inductionOn with
  | h x => simp only [quotientMean_mk, orbitMean_add, LocallyConstant.add_apply]

@[simp]
theorem quotientMean_smul (r : ℚ) (f : LocallyConstant X ℚ) :
    quotientMean (p := p) (r • f) = r • quotientMean (p := p) f := by
  apply LocallyConstant.ext
  intro y
  induction y using Quotient.inductionOn with
  | h x => simp only [quotientMean_mk, orbitMean_smul, LocallyConstant.smul_apply]

/-- The sectionwise rational averaging operator is linear. -/
noncomputable def quotientMeanLinear : LocallyConstant X ℚ →ₗ[ℚ]
    LocallyConstant (Quotient (AddAction.orbitRel (PadicInt p) X)) ℚ where
  toFun := quotientMean (p := p)
  map_add' := quotientMean_add
  map_smul' := quotientMean_smul

/-- Pullback of locally constant rational functions along an orbit map has a
linear retraction. -/
theorem quotientMeanLinear_retraction :
    (quotientMeanLinear (p := p) (X := X)).comp
      (LocallyConstant.comapₗ ℚ
        (⟨Quotient.mk'', continuous_quot_mk⟩ :
          C(X, Quotient (AddAction.orbitRel (PadicInt p) X)))) = LinearMap.id := by
  apply LinearMap.ext
  exact quotientMean_pullback

end OrbitMean

end Submission.Lib.HS304RationalOrbitAverage


/-!
# Rational averaging on every open part of an orbit space

The operators below split pullback of locally constant rational functions and
commute with restriction. This is the sectionwise constant-sheaf retraction
used in the rational orbit argument.
-/

namespace Submission.Lib.HS304RationalOrbitAverage

open Set Topology TopologicalSpace

variable {p : ℕ} [Fact p.Prime]
variable {X : Type*} [TopologicalSpace X] [AddAction (PadicInt p) X]
  [ContinuousVAdd (PadicInt p) X]

/-- Descend an orbit average along any quotient presentation of the orbit space. -/
noncomputable def descendMean {Y : Type*} [TopologicalSpace Y] (q : C(X, Y))
    (hq : IsQuotientMap q)
    (hfib : ∀ x y, q x = q y → AddAction.orbitRel (PadicInt p) X x y)
    (f : LocallyConstant X ℚ) : LocallyConstant Y ℚ := by
  have hm : Function.FactorsThrough (orbitMean (p := p) f) q := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := AddAction.mem_orbit_iff.mp (hfib x y hxy)
    exact orbitMean_invariant f a y
  let v : C(Y, ℚ) := hq.lift (orbitMean (p := p) f).toContinuousMap hm
  have hv (x : X) : v (q x) = orbitMean (p := p) f x :=
    ContinuousMap.congr_fun (hq.lift_comp (orbitMean (p := p) f).toContinuousMap hm) x
  refine ⟨v, fun s => hq.isOpen_preimage.mp ?_⟩
  convert! (orbitMean (p := p) f).isLocallyConstant s using 1
  ext x
  simp only [Set.mem_preimage, hv]
  rfl

@[simp]
theorem descendMean_apply {Y : Type*} [TopologicalSpace Y] (q : C(X, Y))
    (hq : IsQuotientMap q)
    (hfib : ∀ x y, q x = q y → AddAction.orbitRel (PadicInt p) X x y)
    (f : LocallyConstant X ℚ) (x : X) :
    descendMean q hq hfib f (q x) = orbitMean (p := p) f x := by
  exact ContinuousMap.congr_fun (hq.lift_comp _ _) x

/-- The preimage of a subset of the orbit space is an invariant subspace. -/
def orbitPreimage (U : Set (Quotient (AddAction.orbitRel (PadicInt p) X))) :
    SubAddAction (PadicInt p) X where
  carrier := Quotient.mk'' ⁻¹' U
  vadd_mem' a x hx := by
    change Quotient.mk'' (a +ᵥ x) ∈ U
    have he : Quotient.mk'' (a +ᵥ x) = (Quotient.mk'' x : Quotient (AddAction.orbitRel (PadicInt p) X)) :=
      Quotient.sound (AddAction.mem_orbit_iff.mpr ⟨a, rfl⟩)
    rw [he]
    exact hx

/-- The orbit projection restricted to the preimage of a subset. -/
noncomputable def sectionProjection (U : Set (Quotient (AddAction.orbitRel (PadicInt p) X))) :
    C(orbitPreimage (p := p) (X := X) U, U) :=
  ⟨U.restrictPreimage Quotient.mk'', continuous_quot_mk.restrictPreimage⟩

theorem sectionProjection_quotient
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))) :
    IsQuotientMap (sectionProjection (p := p) (X := X) (U : Set _)) :=
  isQuotientMap_quotient_mk'.restrictPreimage_isOpen U.isOpen

theorem sectionProjection_fiber
    (U : Set (Quotient (AddAction.orbitRel (PadicInt p) X)))
    (x y : orbitPreimage (p := p) (X := X) U) (hxy : sectionProjection (p := p) (X := X) U x = sectionProjection (p := p) (X := X) U y) :
    AddAction.orbitRel (PadicInt p) (orbitPreimage (p := p) (X := X) U) x y := by
  have h : (Quotient.mk'' (x : X) : Quotient (AddAction.orbitRel (PadicInt p) X)) =
      Quotient.mk'' (y : X) := congrArg Subtype.val hxy
  obtain ⟨a, ha⟩ := AddAction.mem_orbit_iff.mp (Quotient.exact h)
  exact AddAction.mem_orbit_iff.mpr ⟨a, Subtype.ext ha⟩

/-- Average a rational section above an open subset of the orbit space. -/
noncomputable def sectionMean
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))) :
    LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℚ → LocallyConstant U ℚ :=
  descendMean (p := p) (sectionProjection (p := p) (X := X) (U : Set _)) (sectionProjection_quotient (p := p) (X := X) U)
    (sectionProjection_fiber (p := p) (X := X) (U : Set _))

@[simp]
theorem sectionMean_apply
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X)))
    (f : LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℚ)
    (x : orbitPreimage (p := p) (X := X) (U : Set _)) :
    sectionMean U f (sectionProjection (p := p) (X := X) (U : Set _) x) = orbitMean (p := p) f x :=
  descendMean_apply (p := p) _ _ _ _ _

@[simp]
theorem sectionMean_add
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X)))
    (f g : LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℚ) :
    sectionMean U (f + g) = sectionMean U f + sectionMean U g := by
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, rfl⟩ := (sectionProjection_quotient (p := p) (X := X) U).surjective y
  simp only [sectionMean_apply, orbitMean_add, LocallyConstant.add_apply]

@[simp]
theorem sectionMean_smul
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))) (r : ℚ)
    (f : LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℚ) :
    sectionMean U (r • f) = r • sectionMean U f := by
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, rfl⟩ := (sectionProjection_quotient (p := p) (X := X) U).surjective y
  simp only [sectionMean_apply, orbitMean_smul, LocallyConstant.smul_apply]

/-- Linear rational averaging on each open subset. -/
noncomputable def sectionMeanLinear
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))) :
    LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℚ →ₗ[ℚ] LocallyConstant U ℚ where
  toFun := sectionMean U
  map_add' := sectionMean_add U
  map_smul' := sectionMean_smul U

/-- The sectionwise mean retracts the constant-sheaf unit. -/
theorem sectionMean_pullback
    (U : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))) (f : LocallyConstant U ℚ) :
    sectionMean U (f.comap (sectionProjection (p := p) (X := X) (U : Set _))) = f := by
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, rfl⟩ := (sectionProjection_quotient (p := p) (X := X) U).surjective y
  rw [sectionMean_apply]
  have hi : ∀ (a : PadicInt p) (z : orbitPreimage (p := p) (X := X) (U : Set _)),
      f.comap (sectionProjection (p := p) (X := X) (U : Set _)) (a +ᵥ z) =
        f.comap (sectionProjection (p := p) (X := X) (U : Set _)) z := by
    intro a z
    apply congrArg f
    apply Subtype.ext
    exact Quotient.sound (AddAction.mem_orbit_iff.mpr ⟨a, rfl⟩)
  rw [orbitMean_of_invariant (p := p) _ hi]
  rfl

/-- Inclusion above an inclusion of open subsets of the orbit space. -/
def sectionInclusion
    {U V : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))} (h : V ≤ U) :
    C(orbitPreimage (p := p) (X := X) (V : Set _), orbitPreimage (p := p) (X := X) (U : Set _)) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The corresponding inclusion in the orbit space. -/
def baseInclusion
    {U V : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))} (h : V ≤ U) : C(V, U) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The sectionwise averaging maps commute with every restriction. -/
theorem sectionMean_restrict
    {U V : Opens (Quotient (AddAction.orbitRel (PadicInt p) X))} (h : V ≤ U)
    (f : LocallyConstant (orbitPreimage (p := p) (X := X) (U : Set _)) ℚ) :
    sectionMean V (f.comap (sectionInclusion h)) = (sectionMean U f).comap (baseInclusion h) := by
  apply LocallyConstant.ext
  intro y
  obtain ⟨x, rfl⟩ := (sectionProjection_quotient (p := p) (X := X) V).surjective y
  change sectionMean V (f.comap (sectionInclusion h)) (sectionProjection (p := p) (X := X) (V : Set _) x) =
    sectionMean U f (sectionProjection (p := p) (X := X) (U : Set _) (sectionInclusion h x))
  rw [sectionMean_apply, sectionMean_apply]
  exact LocallyConstant.congr_fun (orbitMean_natural (p := p) (sectionInclusion h)
    (fun _ _ => rfl) f) x

end Submission.Lib.HS304RationalOrbitAverage


/-! # A concrete interface for a rational constant-sheaf retraction -/

namespace Submission.Lib.HS304RationalOrbitAverage

open TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Restriction of a continuous map above an open subset of its target. -/
def openProjection (q : C(X, Y)) (U : Opens Y) : C(q ⁻¹' (U : Set Y), U) :=
  ⟨U.carrier.restrictPreimage q, q.continuous.restrictPreimage⟩

/-- Restriction in the target of a continuous map. -/
def targetRestriction {U V : Opens Y} (h : V ≤ U) : C(V, U) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- Restriction in the source, above an inclusion of open target sets. -/
def sourceRestriction (q : C(X, Y)) {U V : Opens Y} (h : V ≤ U) :
    C(q ⁻¹' (V : Set Y), q ⁻¹' (U : Set Y)) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- A rational sectionwise retraction of pullback, natural on all open sets.
This is explicit locally constant section data, with no derived or Cech assertion. -/
structure RationalSectionRetraction (q : C(X, Y)) where
  average : ∀ U : Opens Y, LocallyConstant (q ⁻¹' (U : Set Y)) ℚ →ₗ[ℚ] LocallyConstant U ℚ
  pullback : ∀ (U : Opens Y) (f : LocallyConstant U ℚ),
    average U (f.comap (openProjection q U)) = f
  naturality : ∀ (U V : Opens Y) (h : V ≤ U)
    (f : LocallyConstant (q ⁻¹' (U : Set Y)) ℚ),
    average V (f.comap (sourceRestriction q h)) =
      (average U f).comap (targetRestriction h)

/-- The orbit projection of any continuous p-adic action has a rational
constant-sheaf retraction. Compactness of the acted-on space is not required. -/
noncomputable def rationalOrbitSectionRetraction {p : ℕ} [Fact p.Prime]
    [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X] :
    RationalSectionRetraction
      (⟨Quotient.mk'', continuous_quot_mk⟩ : C(X, Quotient (AddAction.orbitRel (PadicInt p) X))) where
  average U := sectionMeanLinear (p := p) (X := X) U
  pullback U f := sectionMean_pullback U f
  naturality U V h f := sectionMean_restrict h f

end Submission.Lib.HS304RationalOrbitAverage
