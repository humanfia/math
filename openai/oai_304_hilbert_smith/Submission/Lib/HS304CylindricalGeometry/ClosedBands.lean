-- Adapted from: here:o223
-- Shared geometry helpers by sessions x0803, x0870, x0961, x1010 and x1009.
-- Namespace and local module imports changed for the independent library.
import Submission.Lib.HS304CylindricalGeometry.QuotientModels
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set Topology

noncomputable section

/-- A family of closed real intervals, allowing its two endpoints to meet. -/
def closedBand {X : Type*} (l u : X → ℝ) : Set (X × ℝ) :=
  {z | l z.1 ≤ z.2 ∧ z.2 ≤ u z.1}

/-- The natural interval parameterization of a closed band. -/
def closedBandParam {X : Type*} [TopologicalSpace X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) : C(X × unitInterval, closedBand l u) where
  toFun z := ⟨(z.1, l z.1 + z.2.val * (u z.1 - l z.1)), by
    have ha := z.2.property.1
    have hb := z.2.property.2
    have hc := hlu z.1
    constructor <;> dsimp <;> nlinarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.prodMk
      ((l.continuous.comp continuous_fst).add
        ((continuous_subtype_val.comp continuous_snd).mul
          ((u.continuous.comp continuous_fst).sub (l.continuous.comp continuous_fst))))

/-- The parameterization covers singleton intervals as well as nondegenerate ones. -/
theorem closedBandParam_surjective {X : Type*} [TopologicalSpace X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) :
    Function.Surjective (closedBandParam l u hlu) := by
  rintro ⟨⟨x, t⟩, ht⟩
  have ht₀ : l x ≤ t := ht.1
  have ht₁ : t ≤ u x := ht.2
  by_cases heq : l x = u x
  · have ht : t = l x := le_antisymm (heq ▸ ht₁) ht₀
    refine ⟨(x, 0), ?_⟩
    apply Subtype.ext
    dsimp [closedBandParam]
    simp [ht]
  · have hpos : 0 < u x - l x := sub_pos.mpr (lt_of_le_of_ne (hlu x) heq)
    let a : unitInterval := ⟨(t - l x) / (u x - l x),
      div_nonneg (sub_nonneg.mpr ht₀) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right ht₁ _)⟩
    refine ⟨(x, a), ?_⟩
    apply Subtype.ext
    change (x, l x + ((t - l x) / (u x - l x)) * (u x - l x)) = (x, t)
    apply Prod.ext
    · rfl
    · dsimp
      rw [div_mul_cancel₀ _ (ne_of_gt hpos)]
      ring

/-- The closed-band parameterization is proper over every Hausdorff base.
The base need not be compact. -/
theorem closedBandParam_isProperMap {X : Type*} [TopologicalSpace X] [T2Space X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) :
    IsProperMap (closedBandParam l u hlu) := by
  apply isProperMap_of_comp_of_t2 (closedBandParam l u hlu).continuous
    (continuous_fst.comp continuous_subtype_val)
  exact isProperMap_fst_of_compactSpace

theorem closedBandParam_isQuotientMap {X : Type*} [TopologicalSpace X] [T2Space X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) :
    IsQuotientMap (closedBandParam l u hlu) :=
  (closedBandParam_isProperMap l u hlu).isClosedMap.isQuotientMap
    (closedBandParam l u hlu).continuous (closedBandParam_surjective l u hlu)

/-- Exactly the intervals whose endpoints meet are collapsed. -/
theorem closedBandParam_eq_iff {X : Type*} [TopologicalSpace X]
    (l u : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x)
    (x y : X × unitInterval) :
    closedBandParam l u hlu x = closedBandParam l u hlu y ↔
      x.1 = y.1 ∧ (x.2 = y.2 ∨ l x.1 = u x.1) := by
  rcases x with ⟨x, a⟩
  rcases y with ⟨y, b⟩
  constructor
  · intro h
    have hxy : x = y := congrArg (fun z => z.val.1) h
    subst y
    refine ⟨rfl, ?_⟩
    have ht : (a : ℝ) * (u x - l x) = (b : ℝ) * (u x - l x) := by
      have hh := congrArg (fun z => z.val.2) h
      dsimp [closedBandParam] at hh
      linarith
    rcases mul_eq_mul_right_iff.mp ht with hab | hab
    · exact Or.inl (Subtype.ext hab)
    · exact Or.inr (sub_eq_zero.mp hab).symm
  · rintro ⟨hxy, hab | hab⟩ <;> dsimp only [Prod.fst, Prod.snd] at hxy hab <;> subst y
    · subst b
      rfl
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · dsimp [closedBandParam]
        rw [hab, sub_self]
        simp

/-- Changing continuous interval endpoints without changing where they meet
preserves the actual band up to a homeomorphism over its base. -/
def closedBandHomeomorph {X : Type*} [TopologicalSpace X] [T2Space X]
    (l u l' u' : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) (hlu' : ∀ x, l' x ≤ u' x)
    (hzero : ∀ x, l x = u x ↔ l' x = u' x) :
    closedBand l u ≃ₜ closedBand l' u' :=
  quotientPresentationHomeomorph (closedBandParam l u hlu) (closedBandParam l' u' hlu')
    (closedBandParam_isQuotientMap l u hlu) (closedBandParam_isQuotientMap l' u' hlu')
    (by
      intro a b
      rw [closedBandParam_eq_iff, closedBandParam_eq_iff, hzero])

@[simp]
theorem closedBandHomeomorph_param {X : Type*} [TopologicalSpace X] [T2Space X]
    (l u l' u' : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) (hlu' : ∀ x, l' x ≤ u' x)
    (hzero : ∀ x, l x = u x ↔ l' x = u' x) (z : X × unitInterval) :
    closedBandHomeomorph l u l' u' hlu hlu' hzero (closedBandParam l u hlu z) =
      closedBandParam l' u' hlu' z :=
  quotientPresentationHomeomorph_apply _ _ _ _ _ z

@[simp]
theorem closedBandHomeomorph_fst {X : Type*} [TopologicalSpace X] [T2Space X]
    (l u l' u' : C(X, ℝ)) (hlu : ∀ x, l x ≤ u x) (hlu' : ∀ x, l' x ≤ u' x)
    (hzero : ∀ x, l x = u x ↔ l' x = u' x) (z : closedBand l u) :
    (closedBandHomeomorph l u l' u' hlu hlu' hzero z).val.1 = z.val.1 := by
  obtain ⟨a, rfl⟩ := closedBandParam_surjective l u hlu z
  rw [closedBandHomeomorph_param]
  rfl

end

end Submission.Lib.HS304CylindricalGeometry
