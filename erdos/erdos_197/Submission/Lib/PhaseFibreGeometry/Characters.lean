-- Adapted from: here:o017
import Submission.Lib.PhaseFlows

namespace Submission.Lib.PhaseFibreGeometry

open Submission.Lib.RankedDilation
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

abbrev Coeff := ℕ →₀ ℤ
abbrev Torus := AddCircle (1 : ℝ)

/-- Evaluation of finite integer combinations, additive in both arguments. -/
def evalChar : Coeff →+ Phase →+ Torus where
  toFun γ :=
    { toFun := characterValue γ
      map_zero' := by simp [characterValue, Finsupp.sum]
      map_add' := Submission.Lib.PhaseFlows.characterValue_add_phase γ }
  map_zero' := by ext p; simp [characterValue]
  map_add' := by
    intro a b
    ext p
    exact Finsupp.sum_add_index' (h := fun i (n : ℤ) ↦ n • p i)
      (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)

theorem evalChar_single (i : ℕ) (n : ℤ) (p : Phase) :
    evalChar (Finsupp.single i n) p = n • p i :=
  Finsupp.sum_single_index (h := fun j (z : ℤ) ↦ z • p j) (zero_zsmul _)

theorem continuous_evalChar (γ : Coeff) : Continuous (evalChar γ) :=
  Submission.Lib.PhaseFlows.continuous_characterValue γ

private def wave (z : Torus) : ℂ := z.toCircle

private theorem wave_inj : Function.Injective wave :=
  Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)

private theorem wave_zero : wave 0 = 1 := by simp [wave]
private theorem wave_add (z w : Torus) : wave (z+w) = wave z * wave w := by
  simp only [wave, AddCircle.toCircle_add, Circle.coe_mul]
private theorem wave_neg (z : Torus) : wave (-z) = star (wave z) := by
  simp only [wave, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.star_def]
private theorem continuous_wave : Continuous wave :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private def mode {X : Type*} [TopologicalSpace X] (ι : C(X, Phase)) (a : Coeff) : C(X, ℂ) :=
  ⟨fun x ↦ wave (evalChar a (ι x)), continuous_wave.comp ((continuous_evalChar a).comp ι.continuous)⟩

-- The approximation argument specializes the workspace's PhasePolynomial.lean
-- to compact subspaces of the phase product.
private theorem dense_span_modes {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (ι : C(X, Phase)) (hι : Function.Injective ι) :
    Dense (Submodule.span ℂ (range (mode ι)) : Set C(X, ℂ)) := by
  have hzero : mode ι 0 = 1 := by ext x; exact (by simp [mode, wave_zero])
  have hadd (a b : Coeff) : mode ι (a+b) = mode ι a * mode ι b := by
    ext x; simp only [mode, ContinuousMap.coe_mk, map_add, AddMonoidHom.add_apply, wave_add,
      ContinuousMap.mul_apply]
  have hneg (a : Coeff) : mode ι (-a) = star (mode ι a) := by
    ext x; simp only [mode, ContinuousMap.coe_mk, map_neg, AddMonoidHom.neg_apply, wave_neg,
      ContinuousMap.star_apply]
  let A : StarSubalgebra ℂ C(X, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (range (mode ι))
      star_mem' := by
        change Algebra.adjoin ℂ _ ≤ star (Algebra.adjoin ℂ _)
        apply Algebra.adjoin_le
        rintro _ ⟨a, rfl⟩
        exact Algebra.subset_adjoin ⟨-a, hneg a⟩ }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hι.ne hxy)
    let a := Finsupp.single i (1 : ℤ)
    refine ⟨_, ⟨mode ι a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, fun h ↦ hi ?_⟩
    exact (by simpa only [a, evalChar_single, one_zsmul] using wave_inj h)
  have hspan : A.toSubalgebra.toSubmodule = Submodule.span ℂ (range (mode ι)) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine subset_trans (fun f hf ↦ Submonoid.closure_induction (fun _ ↦ id)
      ⟨0, hzero⟩ ?_ hf) Submodule.subset_span
    rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a+b, hadd a b⟩
  rw [← hspan, dense_iff_closure_eq]
  exact congrArg SetLike.coe (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    A hsep)

private def mean {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] : C(X, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ x, f x ∂μ
      map_add' := fun f g ↦ integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f ↦ integral_const_mul c (fun x ↦ f x) }
    1 (fun f ↦ by
      rw [one_mul]
      change ‖∫ x, f x ∂μ‖ ≤ ‖f‖
      simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
        (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f)))

private theorem integral_wave_eq_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (h : G →+ Torus) (hn : h ≠ 0) :
    (∫ x, wave (h x) ∂μ) = 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hn
  let I := ∫ x, wave (h x) ∂μ
  have heq : wave (h a) * I = I := by
    calc
      _ = ∫ x, wave (h (a + x)) ∂μ := by simp only [map_add, wave_add, integral_const_mul, I]
      _ = I := (measurePreserving_add_left μ a).integral_comp (MeasurableEquiv.addLeft a).measurableEmbedding (fun x ↦ wave (h x))
  have hmul : (wave (h a) - 1) * I = 0 := by rw [sub_mul, one_mul, heq, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (fun hw ↦ ha (wave_inj (hw.trans wave_zero.symm))))

/-- A continuous circle character on a closed subgroup of the phase product
is the restriction of an ambient finite integer combination. -/
theorem exists_character_extension (H : AddSubgroup Phase) (hH : IsClosed (H : Set Phase))
    (h : H →+ Torus) (hh : Continuous h) :
    ∃ γ : Coeff, ∀ p : H, characterValue γ p = h p := by
  classical
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  let μ : Measure H := Measure.addHaarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self (K₀ := ⊤)⟩
  let ι : C(H, Phase) := ⟨Subtype.val, continuous_subtype_val⟩
  let u : C(H, ℂ) := ⟨fun x ↦ wave (-h x), continuous_wave.comp hh.neg⟩
  let L : C(H, ℂ) →L[ℂ] ℂ := (mean μ).comp (ContinuousLinearMap.mul ℂ C(H, ℂ) u)
  by_contra! hn
  have hmode (a : Coeff) : mode ι a ∈ L.ker := by
    let d := (evalChar a).comp H.subtype - h
    have hne : d ≠ 0 := by
      obtain ⟨p, hp⟩ := hn a
      exact fun he ↦ hp (sub_eq_zero.mp (DFunLike.congr_fun he p))
    change (∫ x : H, wave (-h x) * wave (evalChar a x) ∂μ) = 0
    simpa only [d, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply,
      sub_eq_neg_add, AddMonoidHom.add_apply, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, wave_add] using
      integral_wave_eq_zero μ d hne
  have hle := Submodule.span_le.mpr (show range (mode ι) ⊆ (L.ker : Set C(H, ℂ)) from
    range_subset_iff.mpr hmode)
  have hall := L.isClosed_ker.closure_subset_iff.mpr hle
  let v : C(H, ℂ) := ⟨fun x ↦ wave (h x), continuous_wave.comp hh⟩
  have hv := hall (dense_span_modes ι Subtype.val_injective v)
  change (∫ x : H, wave (-h x) * wave (h x) ∂μ) = 0 at hv
  simp only [← wave_add, neg_add_cancel, wave_zero, integral_const, probReal_univ, one_smul, one_ne_zero] at hv


end
end Submission.Lib.PhaseFibreGeometry
