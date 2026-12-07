import Mathlib
import Submission.CompactBirthConfiguration
import Submission.ZeroFramedConfiguration

/-!
# Harmonizing spatially flat background values

The separated-support calculus requires local presentations to share one
literal nonzero value at spatial infinity.  A bridge presentation naturally
has background `-y`, whereas the compact birth and saddle models use the last
standard basis vector.  This file removes that inessential mismatch by
postcomposing defining maps with a continuous linear automorphism of the
codomain.

Postcomposition by an automorphism does not alter the zero fiber or its sign
label.  It transports `FlatOutside` and `SpatialFlatOutside` from `c` to
`e c`.  Finally, a scaling followed by the Householder reflection supplied by
`Submodule.reflection_sub` gives an explicit continuous linear equivalence
taking any prescribed nonzero vector to any other one.
-/

noncomputable section

namespace Submission

open Set Function Metric
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ## Postcomposition of framed level sets -/

namespace FramedLevelSet

/-- Postcompose the defining map of a framed level set by a continuous linear
automorphism of its codomain.  The zero fiber is unchanged. -/
def codomainEquiv (X : FramedLevelSet n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    FramedLevelSet n where
  g x := e (X.g x)
  smooth := e.contDiff.comp X.smooth
  fiber_bounded := by
    apply X.fiber_bounded.subset
    intro x hx
    exact e.injective (by simpa using hx)
  regular := by
    intro x hx
    have hx0 : X.g x = 0 := e.injective (by simpa using hx)
    have hX : HasFDerivAt X.g (fderiv ℝ X.g x) x :=
      (X.smooth.differentiable infty_ne_zero x).hasFDerivAt
    have he : HasFDerivAt (e : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) e.toContinuousLinearMap (X.g x) :=
      e.toContinuousLinearMap.hasFDerivAt
    have hderiv : fderiv ℝ (fun y => e (X.g y)) x =
        e.toContinuousLinearMap.comp (fderiv ℝ X.g x) := by
      change fderiv ℝ ((e : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) ∘ X.g) x = _
      exact (he.comp x hX).fderiv
    rw [hderiv]
    exact e.surjective.comp (X.regular x hx0)

@[simp] theorem codomainEquiv_g (X : FramedLevelSet n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (X.codomainEquiv e).g x = e (X.g x) :=
  rfl

@[simp] theorem mem_fiber_codomainEquiv (X : FramedLevelSet n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ (X.codomainEquiv e).fiber ↔ x ∈ X.fiber := by
  change e (X.g x) = 0 ↔ X.g x = 0
  exact e.map_eq_zero_iff

theorem fiber_codomainEquiv (X : FramedLevelSet n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (X.codomainEquiv e).fiber = X.fiber := by
  ext x
  exact X.mem_fiber_codomainEquiv e

/-- Exact flatness is transported by the codomain equivalence. -/
theorem FlatOutside.codomainEquiv {X : FramedLevelSet n}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : X.FlatOutside c p R)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (X.codomainEquiv e).FlatOutside (e c) p R := by
  intro x hx
  simp only [codomainEquiv_g]
  rw [h x hx]

end FramedLevelSet

/-! ## The unchanged sign label -/

namespace FiberSign

/-- The same pointwise sign label on the unchanged zero fiber. -/
def codomainEquiv {X : FramedLevelSet n} (S : FiberSign X)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    FiberSign (X.codomainEquiv e) where
  toFun := S.toFun
  continuous := S.continuous
  nonzero := by
    intro x hx
    exact S.nonzero x ((X.mem_fiber_codomainEquiv e).mp hx)

@[simp] theorem codomainEquiv_apply {X : FramedLevelSet n} (S : FiberSign X)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    S.codomainEquiv e x = S x :=
  rfl

theorem positivePart_codomainEquiv {X : FramedLevelSet n} (S : FiberSign X)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (S.codomainEquiv e).positivePart = S.positivePart := by
  ext x
  simp only [positivePart, mem_setOf_eq, codomainEquiv_apply,
    X.mem_fiber_codomainEquiv e]

theorem negativePart_codomainEquiv {X : FramedLevelSet n} (S : FiberSign X)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (S.codomainEquiv e).negativePart = S.negativePart := by
  ext x
  simp only [negativePart, mem_setOf_eq, codomainEquiv_apply,
    X.mem_fiber_codomainEquiv e]

end FiberSign

/-! ## Postcomposition of framed cobordisms -/

namespace FramedLevelCobordism

/-- Postcompose a framed level cobordism, including both collar presentations,
by a continuous linear automorphism of the codomain. -/
def codomainEquiv (C : FramedLevelCobordism n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    FramedLevelCobordism n where
  X₀ := C.X₀.codomainEquiv e
  X₁ := C.X₁.codomainEquiv e
  G v := e (C.G v)
  smooth := e.contDiff.comp C.smooth
  spatial_bounded := by
    obtain ⟨R, hR⟩ := C.spatial_bounded
    refine ⟨R, ?_⟩
    intro v hv
    apply hR v
    exact e.injective (by simpa using hv)
  regular := by
    intro v hv
    have hv0 : C.G v = 0 := e.injective (by simpa using hv)
    have hC : HasFDerivAt C.G (fderiv ℝ C.G v) v :=
      (C.smooth.differentiable infty_ne_zero v).hasFDerivAt
    have he : HasFDerivAt (e : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) e.toContinuousLinearMap (C.G v) :=
      e.toContinuousLinearMap.hasFDerivAt
    have hderiv : fderiv ℝ (fun w => e (C.G w)) v =
        e.toContinuousLinearMap.comp (fderiv ℝ C.G v) := by
      change fderiv ℝ ((e : EuclideanSpace ℝ (Fin n) →
        EuclideanSpace ℝ (Fin n)) ∘ C.G) v = _
      exact (he.comp v hC).fderiv
    rw [hderiv]
    exact e.surjective.comp (C.regular v hv0)
  collar_zero := by
    intro x t ht
    simp only [FramedLevelSet.codomainEquiv_g]
    rw [C.collar_zero x t ht]
  collar_one := by
    intro x t ht
    simp only [FramedLevelSet.codomainEquiv_g]
    rw [C.collar_one x t ht]

@[simp] theorem codomainEquiv_G (C : FramedLevelCobordism n)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    (C.codomainEquiv e).G v = e (C.G v) :=
  rfl

/-- Spatial flatness is transported from `c` to `e c`. -/
theorem SpatialFlatOutside.codomainEquiv {C : FramedLevelCobordism n}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : C.SpatialFlatOutside c p R)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (C.codomainEquiv e).SpatialFlatOutside (e c) p R := by
  intro v hv
  simp only [codomainEquiv_G]
  rw [h v hv]

end FramedLevelCobordism

namespace SignedFramedLevelCobordism

variable {X₀ X₁ : FramedLevelSet n} {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}

/-- Postcompose a signed cobordism.  Its label function is literally unchanged. -/
def codomainEquiv (C : SignedFramedLevelCobordism S₀ S₁)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    SignedFramedLevelCobordism (S₀.codomainEquiv e) (S₁.codomainEquiv e) where
  cobordism := C.cobordism.codomainEquiv e
  source_eq := congrArg (fun X : FramedLevelSet n => X.codomainEquiv e) C.source_eq
  target_eq := congrArg (fun X : FramedLevelSet n => X.codomainEquiv e) C.target_eq
  toFun := C.toFun
  continuous := C.continuous
  nonzero := by
    intro v hv
    apply C.nonzero v
    exact e.injective (by simpa using hv)
  collar_zero := C.collar_zero
  collar_one := C.collar_one

@[simp] theorem codomainEquiv_apply
    (C : SignedFramedLevelCobordism S₀ S₁)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin (n + 1 + 1))) :
    C.codomainEquiv e v = C v :=
  rfl

theorem SpatialFlatOutside.codomainEquiv
    {C : SignedFramedLevelCobordism S₀ S₁}
    {c : EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (h : C.SpatialFlatOutside c p R)
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (C.codomainEquiv e).SpatialFlatOutside (e c) p R :=
  FramedLevelCobordism.SpatialFlatOutside.codomainEquiv h e

end SignedFramedLevelCobordism

/-! ## A continuous linear equivalence between two nonzero vectors -/

section NonzeroBackgroundEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive scalar which adjusts the norm of `c₁` to that of `c₂`. -/
def backgroundScale (c₁ c₂ : E) : ℝ := ‖c₂‖ / ‖c₁‖

omit [InnerProductSpace ℝ E] in
theorem backgroundScale_ne_zero {c₁ c₂ : E} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    backgroundScale c₁ c₂ ≠ 0 :=
  div_ne_zero (norm_ne_zero_iff.mpr h₂) (norm_ne_zero_iff.mpr h₁)

theorem norm_backgroundScale_smul {c₁ c₂ : E} (h₁ : c₁ ≠ 0) :
    ‖backgroundScale c₁ c₂ • c₁‖ = ‖c₂‖ := by
  rw [norm_smul, Real.norm_eq_abs, backgroundScale, abs_of_nonneg
    (div_nonneg (norm_nonneg c₂) (norm_nonneg c₁)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h₁)]

/-- A basis-free automorphism taking `c₁` to `c₂`.  First scale `c₁` to
the norm of `c₂`, then reflect through the hyperplane perpendicular to their
difference. -/
def backgroundEquiv (c₁ c₂ : E) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) : E ≃L[ℝ] E :=
  let a : ℝˣ := Units.mk0 (backgroundScale c₁ c₂) (backgroundScale_ne_zero h₁ h₂)
  let scale : E ≃L[ℝ] E := a • (1 : E ≃L[ℝ] E)
  let reflect : E ≃L[ℝ] E :=
    (Submodule.reflection (ℝ ∙ (scale c₁ - c₂))ᗮ).toContinuousLinearEquiv
  scale.trans reflect

theorem backgroundEquiv_apply (c₁ c₂ : E) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    backgroundEquiv c₁ c₂ h₁ h₂ c₁ = c₂ := by
  let a : ℝˣ := Units.mk0 (backgroundScale c₁ c₂) (backgroundScale_ne_zero h₁ h₂)
  let scale : E ≃L[ℝ] E := a • (1 : E ≃L[ℝ] E)
  have hscale : scale c₁ = backgroundScale c₁ c₂ • c₁ := by
    change (a : ℝ) • c₁ = backgroundScale c₁ c₂ • c₁
    rfl
  change Submodule.reflection (ℝ ∙ (scale c₁ - c₂))ᗮ (scale c₁) = c₂
  apply Submodule.reflection_sub
  rw [hscale]
  exact norm_backgroundScale_smul h₁

end NonzeroBackgroundEquiv

/-! ## The class-zero model on the compact-birth background -/

namespace ZeroFramedConfiguration

variable (m : ℕ)

/-- The codomain automorphism carrying the bridge's native `-y` background to
the last-coordinate background shared by compact births in this dimension. -/
def toCompactBirthBackground :
    EuclideanSpace ℝ (Fin (m + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  backgroundEquiv (bridge m).flatBackground (CompactBirth.background (m + 1))
    (flatBackground_ne_zero m) (CompactBirth.background_ne_zero (m + 1))

@[simp] theorem toCompactBirthBackground_apply_native :
    toCompactBirthBackground m (bridge m).flatBackground =
      CompactBirth.background (m + 1) :=
  backgroundEquiv_apply _ _ _ _

/-- The class-zero bridge presentation, now literally using the common compact
birth background. -/
abbrev harmonizedX : FramedLevelSet (m + 2) :=
  (X m).codomainEquiv (toCompactBirthBackground m)

/-- Its unchanged north/south sign label. -/
abbrev harmonizedSign : FiberSign (harmonizedX m) :=
  (sign m).codomainEquiv (toCompactBirthBackground m)

theorem harmonized_fiber : (harmonizedX m).fiber = (X m).fiber :=
  FramedLevelSet.fiber_codomainEquiv _ _

theorem harmonized_positivePart :
    (harmonizedSign m).positivePart = (sign m).positivePart :=
  FiberSign.positivePart_codomainEquiv _ _

theorem harmonized_negativePart :
    (harmonizedSign m).negativePart = (sign m).negativePart :=
  FiberSign.negativePart_codomainEquiv _ _

/-- The desired exact common-background statement. -/
theorem harmonized_flatOutside :
    (harmonizedX m).FlatOutside (CompactBirth.background (m + 1)) 0
      (m + 4 : ℝ) := by
  simpa using (flatOutside_native m).codomainEquiv (toCompactBirthBackground m)

end ZeroFramedConfiguration

end Submission
