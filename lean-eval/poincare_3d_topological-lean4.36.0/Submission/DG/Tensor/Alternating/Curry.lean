-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Tensor/Alternating/Shuffle/Split.lean, DifferentialGeometry/Tensor/Alternating/Shuffle/Decomposition.lean, DifferentialGeometry/Tensor/Alternating/Reindexing/Domain.lean, DifferentialGeometry/Tensor/Multilinear/Flip.lean, DifferentialGeometry/Tensor/Alternating/Flip.lean, DifferentialGeometry/Tensor/Alternating/Curry.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.GroupTheory.Perm.Option
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Group
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Cases
import Submission.DG.Tensor.Alternating.Composition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Tensor/Alternating/Shuffle/Split.lean ======
section


namespace DifferentialGeometry.ShuffleSplit

attribute [local instance] Fintype.ofFinite Classical.propDecidable

variable {α₀ : Type*} {β : Type*}

def optionSumEquiv : Option α₀ ⊕ β ≃ Option (α₀ ⊕ β) where
  toFun := fun x => match x with
    | Sum.inl none => none
    | Sum.inl (some a) => some (Sum.inl a)
    | Sum.inr b => some (Sum.inr b)
  invFun := fun x => match x with
    | none => Sum.inl none
    | some (Sum.inl a) => Sum.inl (some a)
    | some (Sum.inr b) => Sum.inr b
  left_inv := by intro x; rcases x with ((_ | a) | b) <;> rfl
  right_inv := by intro x; rcases x with (_ | (a | b)) <;> rfl

@[simp] theorem optionSumEquiv_inl_none :
    optionSumEquiv (Sum.inl (none : Option α₀) : Option α₀ ⊕ β) = none := rfl

@[simp] theorem optionSumEquiv_inl_some (a : α₀) :
    optionSumEquiv (Sum.inl (some a) : Option α₀ ⊕ β) = some (Sum.inl a) := rfl

@[simp] theorem optionSumEquiv_inr (b : β) :
    optionSumEquiv (Sum.inr b : Option α₀ ⊕ β) = some (Sum.inr b) := rfl

@[simp] theorem optionSumEquiv_symm_none :
    optionSumEquiv.symm (none : Option (α₀ ⊕ β)) = Sum.inl none := rfl

@[simp] theorem optionSumEquiv_symm_some_inl (a : α₀) :
    optionSumEquiv.symm (some (Sum.inl a) : Option (α₀ ⊕ β)) =
      Sum.inl (some a) := rfl

@[simp] theorem optionSumEquiv_symm_some_inr (b : β) :
    optionSumEquiv.symm (some (Sum.inr b) : Option (α₀ ⊕ β)) = Sum.inr b := rfl

theorem preimage_inl_none_side_well_defined
    {σ : Equiv.Perm (Option α₀ ⊕ β)}
    (τ_l : Equiv.Perm (Option α₀)) (τ_r : Equiv.Perm β) :
    (∃ k, σ⁻¹ (Sum.inl none) = Sum.inl k) ↔
    (∃ k, (σ * Equiv.Perm.sumCongr τ_l τ_r)⁻¹ (Sum.inl none) = Sum.inl k) := by
  constructor <;> intro ⟨k, hk⟩
  · refine ⟨τ_l⁻¹ k, ?_⟩
    simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.Perm.sumCongr_inv, Equiv.sumCongr_apply, hk, Sum.map_inl]
  · rcases h : σ⁻¹ (Sum.inl (none : Option α₀)) with j | j
    · exact ⟨j, rfl⟩
    · exfalso
      have : (σ * Equiv.Perm.sumCongr τ_l τ_r)⁻¹ (Sum.inl none) =
          Sum.inr (τ_r⁻¹ j) := by
        simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.Perm.sumCongr_inv, Equiv.sumCongr_apply, h, Sum.map_inr]
      rw [hk] at this; exact absurd this (by simp)

theorem preimage_inl_none_side_well_defined_of_mem_range
    {σ : Equiv.Perm (Option α₀ ⊕ β)}
    (τ : (Equiv.Perm.sumCongrHom (Option α₀) β).range) :
    (∃ k, σ⁻¹ (Sum.inl none) = Sum.inl k) ↔
    (∃ k, (σ * ↑τ)⁻¹ (Sum.inl none) = Sum.inl k) := by
  obtain ⟨⟨τ_l, τ_r⟩, hτ⟩ := τ.prop
  have : (↑τ : Equiv.Perm _) = Equiv.Perm.sumCongr τ_l τ_r := by
    rw [← hτ]; rfl
  rw [this]
  exact preimage_inl_none_side_well_defined (σ := σ) τ_l τ_r

theorem optionCongr_removeNone_of_fix_none {α : Type*}
    (σ : Equiv.Perm (Option α)) (h : σ none = none) :
    (Equiv.removeNone σ).optionCongr = σ := by
  rw [map_equiv_removeNone, h]
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]

theorem removeNone_inv_mul {α : Type*}
    (σ₁ σ₂ : Equiv.Perm (Option α))
    (h₁ : σ₁ none = none) (h₂ : σ₂ none = none) :
    Equiv.removeNone (σ₁⁻¹ * σ₂) =
      (Equiv.removeNone σ₁)⁻¹ * Equiv.removeNone σ₂ := by
  apply Equiv.optionCongr_injective
  have h12 : (σ₁⁻¹ * σ₂) none = none := by simp [Equiv.Perm.coe_mul, h₁, h₂]
  have h_lhs := optionCongr_removeNone_of_fix_none _ h12
  have h_oc : ∀ (σ : Equiv.Perm (Option α)) (hσ : σ none = none) (b : α),
      some (Equiv.removeNone σ b) = σ (some b) := by
    intro σ hσ b
    have h := congr_fun (congr_arg DFunLike.coe
      (optionCongr_removeNone_of_fix_none σ hσ)) (some b)
    simp only [Equiv.optionCongr_apply] at h; exact h
  have h_rhs : ((Equiv.removeNone σ₁)⁻¹ * Equiv.removeNone σ₂).optionCongr =
      σ₁⁻¹ * σ₂ := by
    apply Equiv.Perm.ext; intro x; cases x with
    | none =>
      simp only [Equiv.optionCongr_apply, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.Perm.inv_def]
      show Option.map _ none = _
      simpa [h₂] using (σ₁.symm_apply_eq.mpr h₁.symm).symm
    | some a =>
      simp only [Equiv.optionCongr_apply, Equiv.Perm.coe_mul,
        Function.comp_apply, Equiv.Perm.inv_def]
      change some ((Equiv.removeNone σ₁).symm ((Equiv.removeNone σ₂) a)) =
        σ₁.symm (σ₂ (some a))
      rw [← h_oc σ₂ h₂ a]
      have : ∀ c, some ((Equiv.removeNone σ₁).symm c) = σ₁.symm (some c) := by
        intro c
        apply σ₁.injective
        rw [Equiv.apply_symm_apply, ← h_oc σ₁ h₁, Equiv.apply_symm_apply]
      exact this _
  exact h_lhs.trans h_rhs.symm

theorem removeNone_sign {α : Type*} [DecidableEq α] [Fintype α]
    (σ : Equiv.Perm (Option α)) (h : σ none = none) :
    Equiv.Perm.sign (Equiv.removeNone σ) = Equiv.Perm.sign σ := by
  conv_rhs => rw [← optionCongr_removeNone_of_fix_none σ h]
  exact (Equiv.optionCongr_sign _).symm

theorem permCongr_sign {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    Equiv.Perm.sign (Equiv.permCongr e σ) = Equiv.Perm.sign σ := by
  exact Equiv.Perm.sign_permCongr _ _

theorem permCongr_inv_mul {α β : Type*}
    (e : α ≃ β) (σ₁ σ₂ : Equiv.Perm α) :
    Equiv.permCongr e (σ₁⁻¹ * σ₂) =
      (Equiv.permCongr e σ₁)⁻¹ * Equiv.permCongr e σ₂ := by
  have h_inv : (Equiv.permCongr e σ₁ : Equiv.Perm _)⁻¹ =
      Equiv.permCongr e σ₁⁻¹ := by
    ext y
    change (Equiv.permCongr e σ₁).symm y = e (σ₁⁻¹ (e.symm y))
    simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
  ext x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
    h_inv, Equiv.symm_apply_apply]

end DifferentialGeometry.ShuffleSplit
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Shuffle/Split.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Shuffle/Decomposition.lean ======
section

open DifferentialGeometry

namespace ContinuousAlternatingMap

variable {m n : ℕ}

theorem shuffle_side_well_defined
    {σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1))}
    (τ : (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range) :
    (∃ k, σ⁻¹ (Sum.inl 0) = Sum.inl k) ↔
    (∃ k, ((σ * ↑τ)⁻¹ (Sum.inl 0)) = Sum.inl k) := by
  obtain ⟨⟨τ_l, τ_r⟩, hτ⟩ := τ.prop
  constructor <;> intro ⟨k, hk⟩
  · refine ⟨τ_l⁻¹ k, ?_⟩
    have : (↑τ : Equiv.Perm _) = Equiv.Perm.sumCongrHom _ _ (τ_l, τ_r) := hτ.symm
    simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply,
      this, Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_inv,
      Equiv.sumCongr_apply, hk, Sum.map_inl]
  · rcases h : σ⁻¹ (Sum.inl (0 : Fin (m + 1))) with j | j
    · exact ⟨j, rfl⟩
    · exfalso
      have : (σ * ↑τ)⁻¹ (Sum.inl 0) = Sum.inr (τ_r⁻¹ j) := by
        simp only [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, h,
          show (↑τ : Equiv.Perm _) = Equiv.Perm.sumCongrHom _ _ (τ_l, τ_r)
            from hτ.symm,
          Equiv.Perm.sumCongrHom_apply, Equiv.Perm.sumCongr_inv,
          Equiv.sumCongr_apply, Sum.map_inr]
      rw [hk] at this; simp at this

theorem shuffle_side_well_defined_right
    {σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1))}
    (τ : (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range) :
    (∃ k, σ⁻¹ (Sum.inl 0) = Sum.inr k) ↔
    (∃ k, ((σ * ↑τ)⁻¹ (Sum.inl 0)) = Sum.inr k) := by
  constructor <;> intro ⟨k, hk⟩
  · rcases h : (σ * ↑τ)⁻¹ (Sum.inl 0) with j | j
    · have := (shuffle_side_well_defined (σ := σ) τ).mpr ⟨j, h⟩
      obtain ⟨j', hj'⟩ := this; rw [hk] at hj'; exact absurd hj' (by simp)
    · exact ⟨j, h.symm ▸ rfl⟩
  · rcases h : σ⁻¹ (Sum.inl 0) with j | j
    · have := (shuffle_side_well_defined (σ := σ) τ).mp ⟨j, h⟩
      obtain ⟨j', hj'⟩ := this; rw [hk] at hj'; exact absurd hj' (by simp)
    · exact ⟨j, h.symm ▸ rfl⟩

noncomputable def finSuccSumOptionEquiv {m n : ℕ} :
    Fin (m + 1) ⊕ Fin (n + 1) ≃ Option (Fin m ⊕ Fin (n + 1)) :=
  (Equiv.sumCongr (finSuccEquiv' 0) (Equiv.refl _)).trans ShuffleSplit.optionSumEquiv

@[simp] theorem finSuccSumOptionEquiv_inl_zero {m n : ℕ} :
    (finSuccSumOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _)
      (Sum.inl (0 : Fin (m + 1))) = none := by
  simp [finSuccSumOptionEquiv]

@[simp] theorem finSuccSumOptionEquiv_symm_none {m n : ℕ} :
    (finSuccSumOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm none =
      Sum.inl 0 := by
  simp [finSuccSumOptionEquiv]

def normalizeLeft (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (k : Fin (m + 1)) :
    Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)) :=
  σ * Equiv.Perm.sumCongr (Equiv.swap 0 k) 1

theorem normalizeLeft_fixes (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (k : Fin (m + 1)) (hk : σ⁻¹ (Sum.inl 0) = Sum.inl k) :
    normalizeLeft σ k (Sum.inl 0) = Sum.inl 0 := by
  simp only [normalizeLeft, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.swap_apply_left]
  rw [← hk]; simp

theorem normalizeLeft_coset (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (k : Fin (m + 1)) :
    Quotient.mk'' (normalizeLeft σ k) =
      (Quotient.mk'' σ : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1))) := by
  symm; apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  refine ⟨⟨(Equiv.swap 0 k)⁻¹, 1⟩, ?_⟩
  simp [normalizeLeft, Equiv.Perm.sumCongrHom_apply]

noncomputable def restrictComplement
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1))) :
    Equiv.Perm (Fin m ⊕ Fin (n + 1)) :=
  Equiv.removeNone (Equiv.permCongr finSuccSumOptionEquiv σ)

theorem restrictComplement_sign
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hfix : σ (Sum.inl 0) = Sum.inl 0) :
    Equiv.Perm.sign (restrictComplement σ) = Equiv.Perm.sign σ := by
  unfold restrictComplement
  rw [ShuffleSplit.removeNone_sign, Equiv.Perm.sign_permCongr]
  change finSuccSumOptionEquiv (σ (finSuccSumOptionEquiv.symm none)) = none
  rw [finSuccSumOptionEquiv_symm_none, hfix, finSuccSumOptionEquiv_inl_zero]

theorem restrictComplement_sumCongr_mem
    (τ_l : Equiv.Perm (Fin (m + 1))) (τ_r : Equiv.Perm (Fin (n + 1)))
    (hτ_fix : τ_l 0 = 0) :
    restrictComplement (Equiv.Perm.sumCongr τ_l τ_r) ∈
      (Equiv.Perm.sumCongrHom (Fin m) (Fin (n + 1))).range := by
  apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  intro x ⟨a, ha⟩; subst ha
  set σ_opt := Equiv.permCongr finSuccSumOptionEquiv (Equiv.Perm.sumCongr τ_l τ_r)
  have h_fix : σ_opt none = none := by simp [σ_opt, Equiv.permCongr_apply, hτ_fix]
  have h_oc := ShuffleSplit.optionCongr_removeNone_of_fix_none σ_opt h_fix
  suffices h : ∃ a', σ_opt (some (Sum.inl a)) = some (Sum.inl a') by
    obtain ⟨a', ha'⟩ := h
    have h_eq := congr_fun (congr_arg DFunLike.coe h_oc) (some (Sum.inl a))
    simp only [Equiv.optionCongr_apply, Option.map_some] at h_eq
    change restrictComplement _ (Sum.inl a) ∈ _
    unfold restrictComplement
    rw [show Equiv.removeNone (Equiv.permCongr finSuccSumOptionEquiv
      (Equiv.Perm.sumCongr τ_l τ_r)) = Equiv.removeNone σ_opt from rfl]
    rw [ha'] at h_eq
    exact ⟨a', ((Option.some_injective _) h_eq.symm)⟩
  have h_ne : τ_l (Fin.succAbove 0 a) ≠ 0 := by
    intro h_eq
    exact Fin.succAbove_ne 0 a (τ_l.injective (h_eq.trans hτ_fix.symm))
  obtain ⟨a', ha'⟩ : ∃ a', finSuccEquiv' (0 : Fin (m + 1))
      (τ_l (Fin.succAbove 0 a)) = some a' := by
    rcases h : finSuccEquiv' (0 : Fin (m + 1)) (τ_l (Fin.succAbove 0 a)) with _ | a'
    · exact absurd ((finSuccEquiv' 0).injective
        (h.trans (finSuccEquiv'_at 0).symm)) h_ne
    · exact ⟨a', rfl⟩
  refine ⟨a', ?_⟩
  change (finSuccSumOptionEquiv (Equiv.Perm.sumCongr τ_l τ_r
    (finSuccSumOptionEquiv.symm (some (Sum.inl a))))) = some (Sum.inl a')
  change ShuffleSplit.optionSumEquiv
    (Sum.map (finSuccEquiv' 0) id
      (Sum.map τ_l τ_r
        (Sum.map (finSuccEquiv' 0).symm id
          (Sum.inl (some a))))) = some (Sum.inl a')
  simp only [Sum.map_inl]
  rw [show (finSuccEquiv' (0 : Fin (m + 1))).symm (some a) = Fin.succAbove 0 a from
    (finSuccEquiv'_succAbove 0 a ▸ (finSuccEquiv' 0).symm_apply_apply _).symm,
    ha']; rfl

noncomputable def shuffleLeftRestrictRepresentative
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inl k) :
    Equiv.Perm (Fin m ⊕ Fin (n + 1)) :=
  let k := hσ.choose
  restrictComplement (normalizeLeft σ k)

theorem shuffleLeftRestrictRepresentative_respects_leftRel
    (σ₁ σ₂ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ₁ : ∃ k, σ₁⁻¹ (Sum.inl 0) = Sum.inl k)
    (hσ₂ : ∃ k, σ₂⁻¹ (Sum.inl 0) = Sum.inl k)
    (h_rel : QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range σ₁ σ₂) :
    QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin m) (Fin (n + 1))).range
        (shuffleLeftRestrictRepresentative σ₁ hσ₁) (shuffleLeftRestrictRepresentative σ₂ hσ₂) := by
  set k₁ := hσ₁.choose; set hk₁ := hσ₁.choose_spec
  set k₂ := hσ₂.choose; set hk₂ := hσ₂.choose_spec
  set n1 := normalizeLeft σ₁ k₁
  set n2 := normalizeLeft σ₂ k₂
  have hn1 := normalizeLeft_fixes σ₁ k₁ hk₁
  have hn2 := normalizeLeft_fixes σ₂ k₂ hk₂
  have h_n_rel : QuotientGroup.leftRel
      (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range n1 n2 := by
    rw [QuotientGroup.leftRel_apply]
    rw [QuotientGroup.leftRel_apply] at h_rel
    obtain ⟨⟨τ_l, τ_r⟩, hτ⟩ := h_rel
    refine ⟨⟨(Equiv.swap 0 k₁)⁻¹ * τ_l * Equiv.swap 0 k₂, τ_r⟩, ?_⟩
    simp only [Equiv.Perm.sumCongrHom_apply]
    change Equiv.Perm.sumCongr ((Equiv.swap 0 k₁)⁻¹ * τ_l * Equiv.swap 0 k₂)
      τ_r = n1⁻¹ * n2
    have hτ_eq : Equiv.Perm.sumCongr τ_l τ_r = σ₁⁻¹ * σ₂ := by
      change (Equiv.Perm.sumCongrHom _ _ (τ_l, τ_r) : Equiv.Perm _) = _; exact hτ
    symm
    calc n1⁻¹ * n2
        = (Equiv.Perm.sumCongr (Equiv.swap 0 k₁) 1)⁻¹ * σ₁⁻¹ *
            (σ₂ * Equiv.Perm.sumCongr (Equiv.swap 0 k₂) 1) := by
          simp [n1, n2, normalizeLeft]
      _ = Equiv.Perm.sumCongr (Equiv.swap 0 k₁)⁻¹ 1 *
            Equiv.Perm.sumCongr τ_l τ_r *
            Equiv.Perm.sumCongr (Equiv.swap 0 k₂) 1 := by
          rw [Equiv.Perm.sumCongr_inv, inv_one, hτ_eq]; group
      _ = Equiv.Perm.sumCongr ((Equiv.swap 0 k₁)⁻¹ * τ_l * Equiv.swap 0 k₂) τ_r := by
          rw [Equiv.Perm.sumCongr_mul, Equiv.Perm.sumCongr_mul]; simp
  rw [QuotientGroup.leftRel_apply] at h_n_rel ⊢
  obtain ⟨⟨τ_l, τ_r⟩, hτ⟩ := h_n_rel
  have hτ_eq : (Equiv.Perm.sumCongr τ_l τ_r : Equiv.Perm _) = n1⁻¹ * n2 := by
    change (Equiv.Perm.sumCongrHom _ _ (τ_l, τ_r) : Equiv.Perm _) = _; exact hτ
  have hn12 : (n1⁻¹ * n2) (Sum.inl 0) = Sum.inl 0 := by
    change n1.symm (n2 (Sum.inl 0)) = _
    rw [hn2]; exact n1.symm_apply_eq.mpr hn1.symm
  have hτ_fix : τ_l 0 = 0 := by
    have : Equiv.Perm.sumCongr τ_l τ_r (Sum.inl 0) = Sum.inl 0 := hτ_eq ▸ hn12
    simpa using this
  have h_n1_none : Equiv.permCongr finSuccSumOptionEquiv n1 none = none := by
    change finSuccSumOptionEquiv (n1 (finSuccSumOptionEquiv.symm none)) = none
    rw [finSuccSumOptionEquiv_symm_none, hn1, finSuccSumOptionEquiv_inl_zero]
  have h_n2_none : Equiv.permCongr finSuccSumOptionEquiv n2 none = none := by
    change finSuccSumOptionEquiv (n2 (finSuccSumOptionEquiv.symm none)) = none
    rw [finSuccSumOptionEquiv_symm_none, hn2, finSuccSumOptionEquiv_inl_zero]
  have h_rc_mul : (restrictComplement n1)⁻¹ * restrictComplement n2 =
      restrictComplement (n1⁻¹ * n2) := by
    unfold restrictComplement
    rw [ShuffleSplit.permCongr_inv_mul (finSuccSumOptionEquiv) n1 n2,
      ShuffleSplit.removeNone_inv_mul _ _ h_n1_none h_n2_none]
  change (restrictComplement n1)⁻¹ * restrictComplement n2 ∈ _
  rw [h_rc_mul]
  have : restrictComplement (n1⁻¹ * n2) =
      restrictComplement (Equiv.Perm.sumCongr τ_l τ_r) := by
    congr 1; exact hτ_eq.symm
  rw [this]
  exact restrictComplement_sumCongr_mem τ_l τ_r hτ_fix

noncomputable def shuffleLeftExtendRepresentative
    (σ' : Equiv.Perm (Fin m ⊕ Fin (n + 1))) :
    Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)) :=
  Equiv.permCongr finSuccSumOptionEquiv.symm σ'.optionCongr

theorem shuffleLeftExtendRepresentative_fixes (σ' : Equiv.Perm (Fin m ⊕ Fin (n + 1))) :
    shuffleLeftExtendRepresentative σ' (Sum.inl 0) = Sum.inl 0 := by
  unfold shuffleLeftExtendRepresentative
  simp [Equiv.permCongr_apply, finSuccSumOptionEquiv, ShuffleSplit.optionSumEquiv,
    Equiv.optionCongr_apply]

theorem shuffleLeftExtendRepresentative_isLeft (σ' : Equiv.Perm (Fin m ⊕ Fin (n + 1))) :
    ∃ k, (shuffleLeftExtendRepresentative σ')⁻¹ (Sum.inl 0) = Sum.inl k :=
  ⟨0, by rw [← shuffleLeftExtendRepresentative_fixes σ']; exact (shuffleLeftExtendRepresentative σ').symm_apply_apply _⟩

theorem restrictComplement_shuffleLeftExtendRepresentative
    (σ' : Equiv.Perm (Fin m ⊕ Fin (n + 1))) :
    restrictComplement (shuffleLeftExtendRepresentative σ') = σ' := by
  simp only [restrictComplement, shuffleLeftExtendRepresentative]
  have : Equiv.permCongr finSuccSumOptionEquiv
      (Equiv.permCongr finSuccSumOptionEquiv.symm σ'.optionCongr) =
      σ'.optionCongr := by
    ext x; simp [Equiv.permCongr_apply]
  rw [this]
  exact Equiv.removeNone_optionCongr σ'

theorem shuffleLeftExtendRepresentative_restrictComplement
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hfix : σ (Sum.inl 0) = Sum.inl 0) :
    shuffleLeftExtendRepresentative (restrictComplement σ) = σ := by
  have h_fixes_none :
      (Equiv.permCongr finSuccSumOptionEquiv σ) none = none := by
    simp [Equiv.permCongr_apply, hfix]
  simp only [shuffleLeftExtendRepresentative, restrictComplement]
  have h_round : (Equiv.removeNone
      (Equiv.permCongr finSuccSumOptionEquiv σ)).optionCongr =
      Equiv.permCongr finSuccSumOptionEquiv σ := by
    rw [map_equiv_removeNone, h_fixes_none]
    rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  ext x; simp [Equiv.permCongr_apply, h_round]

noncomputable def liftPermSucc (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.permCongr (finSuccEquiv' 0).symm τ.optionCongr

theorem shuffleLeftExtendRepresentative_respects_leftRel
    (s1 s2 : Equiv.Perm (Fin m ⊕ Fin (n + 1)))
    (h_rel : QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin m) (Fin (n + 1))).range s1 s2) :
    QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range
        (shuffleLeftExtendRepresentative s1) (shuffleLeftExtendRepresentative s2) := by
  rw [QuotientGroup.leftRel_apply] at h_rel ⊢
  obtain ⟨⟨tl, tr⟩, htau⟩ := h_rel
  suffices h_mem : shuffleLeftExtendRepresentative (Equiv.Perm.sumCongr tl tr) ∈
      (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range by
    convert h_mem using 1
    have h_sc : (Equiv.Perm.sumCongrHom _ _ (tl, tr) : Equiv.Perm _) = s1⁻¹ * s2 := htau
    rw [show Equiv.Perm.sumCongr tl tr = s1⁻¹ * s2 from h_sc]
    ext x
    unfold shuffleLeftExtendRepresentative
    apply finSuccSumOptionEquiv.injective
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
      Equiv.apply_symm_apply, Equiv.optionCongr_apply]
    change finSuccSumOptionEquiv
      ((Equiv.permCongr finSuccSumOptionEquiv.symm s1.optionCongr)⁻¹
        (finSuccSumOptionEquiv.symm (Option.map s2 (finSuccSumOptionEquiv x)))) =
      Option.map (fun x => s1⁻¹ (s2 x)) (finSuccSumOptionEquiv x)
    have h_inv_apply : forall z,
        ((Equiv.permCongr finSuccSumOptionEquiv.symm
          s1.optionCongr) : Equiv.Perm _)⁻¹ z =
        (Equiv.permCongr finSuccSumOptionEquiv.symm
          s1⁻¹.optionCongr) z := by
      intro z
      have : ((Equiv.permCongr finSuccSumOptionEquiv.symm
          s1.optionCongr) : Equiv.Perm _)⁻¹ =
        Equiv.permCongr finSuccSumOptionEquiv.symm s1⁻¹.optionCongr := by
        ext w
        simp only [Equiv.Perm.inv_def, Equiv.permCongr_apply]
        rw [Equiv.optionCongr_symm]; rfl
      rw [this]
    rw [h_inv_apply]
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply,
      Equiv.optionCongr_apply, Equiv.symm_symm,
      Option.map_map, Function.comp_def]
  refine ⟨(liftPermSucc tl, tr), ?_⟩
  simp only [Equiv.Perm.sumCongrHom_apply]
  ext (a | b)
  · simp only [shuffleLeftExtendRepresentative, Equiv.permCongr_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.optionCongr_apply, liftPermSucc]
    simp only [finSuccSumOptionEquiv, ShuffleSplit.optionSumEquiv,
      Equiv.symm_trans_apply]
    rcases h : (finSuccEquiv' (0 : Fin (m + 1))) a with _ | a' <;> simp [h]
  · simp [shuffleLeftExtendRepresentative, Equiv.permCongr_apply, Equiv.sumCongr_apply,
      Equiv.optionCongr_apply, finSuccSumOptionEquiv, ShuffleSplit.optionSumEquiv]

theorem shuffleLeftRestrictRepresentative_extendRepresentative
    (σ' : Equiv.Perm (Fin m ⊕ Fin (n + 1))) :
    shuffleLeftRestrictRepresentative (shuffleLeftExtendRepresentative σ') (shuffleLeftExtendRepresentative_isLeft σ') = σ' := by
  set hσ := shuffleLeftExtendRepresentative_isLeft σ'
  have h_inv_zero : (shuffleLeftExtendRepresentative σ')⁻¹ (Sum.inl 0) = Sum.inl 0 := by
    rw [← shuffleLeftExtendRepresentative_fixes σ']
    exact (shuffleLeftExtendRepresentative σ').symm_apply_apply _
  have hk_eq : hσ.choose = (0 : Fin (m + 1)) :=
    Sum.inl.inj (hσ.choose_spec.symm.trans h_inv_zero)
  change restrictComplement
    (normalizeLeft (shuffleLeftExtendRepresentative σ') hσ.choose) = σ'
  have : normalizeLeft (shuffleLeftExtendRepresentative σ') hσ.choose =
      shuffleLeftExtendRepresentative σ' := by
    unfold normalizeLeft; rw [hk_eq]; ext (a | b) <;> simp
  simp only [this]
  exact restrictComplement_shuffleLeftExtendRepresentative σ'

theorem shuffleLeftExtendRepresentative_restrictRepresentative_rel
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inl k) :
    QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range
        (shuffleLeftExtendRepresentative (shuffleLeftRestrictRepresentative σ hσ)) σ := by
  set k := hσ.choose
  set hk := hσ.choose_spec
  rw [show shuffleLeftRestrictRepresentative σ hσ =
    restrictComplement (normalizeLeft σ k) from rfl]
  rw [shuffleLeftExtendRepresentative_restrictComplement _ (normalizeLeft_fixes σ k hk)]
  rw [QuotientGroup.leftRel_apply]
  refine ⟨⟨(Equiv.swap 0 k)⁻¹, 1⟩, ?_⟩
  simp [normalizeLeft, Equiv.Perm.sumCongrHom_apply]

noncomputable def shuffleLeftRestrict :
    {σ : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1)) //
      ∀ τ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)),
        Quotient.mk'' τ = σ → ∃ k, τ⁻¹ (Sum.inl 0) = Sum.inl k} ≃
    Equiv.Perm.ModSumCongr (Fin m) (Fin (n + 1)) where
  toFun := fun ⟨q, hq⟩ =>
    Quotient.mk'' (shuffleLeftRestrictRepresentative q.out (hq _ (Quotient.out_eq q)))
  invFun := fun q =>
    ⟨Quotient.mk'' (shuffleLeftExtendRepresentative q.out), fun τ hτ => by
      have h_rel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hτ)
      have h_inv : (shuffleLeftExtendRepresentative q.out)⁻¹ * τ ∈
          (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range := by
        rw [show (shuffleLeftExtendRepresentative q.out)⁻¹ * τ = (τ⁻¹ * shuffleLeftExtendRepresentative q.out)⁻¹
          from by group]
        exact Subgroup.inv_mem _ h_rel
      rw [show τ = shuffleLeftExtendRepresentative q.out * ((shuffleLeftExtendRepresentative q.out)⁻¹ * τ)
        from by group]
      exact (shuffle_side_well_defined
        (σ := shuffleLeftExtendRepresentative q.out) ⟨_, h_inv⟩).mp
        (shuffleLeftExtendRepresentative_isLeft q.out)⟩
  left_inv := fun ⟨q, hq⟩ => by
    ext
    have h1 : (Quotient.mk'' (shuffleLeftRestrictRepresentative q.out
        (hq _ (Quotient.out_eq q))) :
        Equiv.Perm.ModSumCongr (Fin m) (Fin (n + 1))) =
      Quotient.mk'' (Quotient.mk'' (shuffleLeftRestrictRepresentative q.out
        (hq _ (Quotient.out_eq q)))).out :=
      (Quotient.out_eq _).symm
    calc Quotient.mk'' (shuffleLeftExtendRepresentative (Quotient.mk''
            (shuffleLeftRestrictRepresentative q.out (hq _ (Quotient.out_eq q)))).out)
        = Quotient.mk'' (shuffleLeftExtendRepresentative
            (shuffleLeftRestrictRepresentative q.out (hq _ (Quotient.out_eq q)))) :=
          Quotient.sound' (shuffleLeftExtendRepresentative_respects_leftRel _ _
            (Quotient.exact' h1.symm))
      _ = Quotient.mk'' q.out :=
          Quotient.sound' (shuffleLeftExtendRepresentative_restrictRepresentative_rel q.out _)
      _ = q := Quotient.out_eq q
  right_inv := fun q => by
    have h1 : (Quotient.mk'' (shuffleLeftExtendRepresentative q.out) :
        Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1))) =
      Quotient.mk'' (Quotient.mk'' (shuffleLeftExtendRepresentative q.out)).out :=
      (Quotient.out_eq _).symm
    calc Quotient.mk'' (shuffleLeftRestrictRepresentative
            (Quotient.mk'' (shuffleLeftExtendRepresentative q.out)).out _)
        = Quotient.mk'' (shuffleLeftRestrictRepresentative (shuffleLeftExtendRepresentative q.out)
            (shuffleLeftExtendRepresentative_isLeft q.out)) :=
          Quotient.sound' (shuffleLeftRestrictRepresentative_respects_leftRel _ _ _ _
            (Quotient.exact' h1.symm))
      _ = Quotient.mk'' q.out := by rw [shuffleLeftRestrictRepresentative_extendRepresentative]
      _ = q := Quotient.out_eq q

theorem shuffleLeftRestrict_subtype_of_inv
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inl k)
    (τ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hτ : (Quotient.mk'' τ : Equiv.Perm.ModSumCongr _ _) = Quotient.mk'' σ) :
    ∃ k, τ⁻¹ (Sum.inl 0) = Sum.inl k := by
  have h_rel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hτ)
  rcases h_rel with ⟨⟨tl, tr⟩, htl_tr⟩
  have h_eq : σ = τ * (Equiv.Perm.sumCongrHom _ _ (tl, tr)) := by
    rw [htl_tr]; group
  rw [h_eq] at hσ
  exact (shuffle_side_well_defined (σ := τ) ⟨_, ⟨(tl, tr), rfl⟩⟩).mpr hσ

@[simp] theorem finSuccSumOptionEquiv_symm_some
    (z : Fin m ⊕ Fin (n + 1)) :
    (finSuccSumOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm (some z) =
      Sum.map Fin.succ id z := by
  rcases z with a | b
  · simp [finSuccSumOptionEquiv, ShuffleSplit.optionSumEquiv]
  · simp [finSuccSumOptionEquiv, ShuffleSplit.optionSumEquiv]

theorem restrictComplement_lift
    (ν : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hν : ν (Sum.inl 0) = Sum.inl 0)
    (y : Fin m ⊕ Fin (n + 1)) :
    Sum.map Fin.succ id (restrictComplement ν y) =
      ν (Sum.map Fin.succ id y) := by
  unfold restrictComplement
  set σ := Equiv.permCongr finSuccSumOptionEquiv ν with hσ_def
  have h_fix : σ none = none := by
    change finSuccSumOptionEquiv (ν (finSuccSumOptionEquiv.symm none)) = none
    rw [finSuccSumOptionEquiv_symm_none, hν, finSuccSumOptionEquiv_inl_zero]
  have h_some_y : ∃ x, σ (some y) = some x := by
    rcases h : σ (some y) with _ | x
    · exact absurd (σ.injective (h.trans h_fix.symm)) (Option.some_ne_none _)
    · exact ⟨x, rfl⟩
  have h_some : some ((Equiv.removeNone σ) y) = σ (some y) :=
    Equiv.removeNone_some _ h_some_y
  have h_unfold : σ (some y) =
      finSuccSumOptionEquiv (ν (finSuccSumOptionEquiv.symm (some y))) := rfl
  rw [h_unfold, finSuccSumOptionEquiv_symm_some] at h_some
  have h_inv := congr_arg finSuccSumOptionEquiv.symm h_some
  rw [Equiv.symm_apply_apply, finSuccSumOptionEquiv_symm_some] at h_inv
  exact h_inv

noncomputable def finSumSuccOptionEquiv {m n : ℕ} :
    Fin (m + 1) ⊕ Fin (n + 1) ≃ Option (Fin (m + 1) ⊕ Fin n) :=
  (Equiv.sumComm _ _).trans <|
    (finSuccSumOptionEquiv (m := n) (n := m)).trans <|
      Equiv.optionCongr (Equiv.sumComm _ _)

@[simp] theorem finSumSuccOptionEquiv_inr_zero {m n : ℕ} :
    (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _)
      (Sum.inr (0 : Fin (n + 1))) = none := by
  simp [finSumSuccOptionEquiv, Equiv.sumComm]

@[simp] theorem finSumSuccOptionEquiv_symm_none {m n : ℕ} :
    (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm none =
      Sum.inr 0 := by
  apply (finSumSuccOptionEquiv (m := m) (n := n)).injective; simp

@[simp] theorem finSumSuccOptionEquiv_inl {m n : ℕ} (a : Fin (m + 1)) :
    (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _) (Sum.inl a) =
      some (Sum.inl a) := by
  simp [finSumSuccOptionEquiv, Equiv.sumComm, finSuccSumOptionEquiv,
    ShuffleSplit.optionSumEquiv]

@[simp] theorem finSumSuccOptionEquiv_inr_succ {m n : ℕ}
    (b : Fin n) :
    (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _)
      (Sum.inr b.succ) = some (Sum.inr b) := by
  have h : (finSuccEquiv' (0 : Fin (n + 1))) b.succ = some b :=
    finSuccEquiv'_above (Fin.zero_le _)
  simp [finSumSuccOptionEquiv, Equiv.sumComm, finSuccSumOptionEquiv,
    ShuffleSplit.optionSumEquiv, h]

@[simp] theorem finSumSuccOptionEquiv_symm_some_inl {m n : ℕ}
    (a : Fin (m + 1)) :
    (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm
      (some (Sum.inl a)) = Sum.inl a := by
  apply (finSumSuccOptionEquiv (m := m) (n := n)).injective
  rw [Equiv.apply_symm_apply]; exact (finSumSuccOptionEquiv_inl a).symm

@[simp] theorem finSumSuccOptionEquiv_symm_some_inr {m n : ℕ}
    (b : Fin n) :
    (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm
      (some (Sum.inr b)) = Sum.inr b.succ := by
  apply (finSumSuccOptionEquiv (m := m) (n := n)).injective
  rw [Equiv.apply_symm_apply]; exact (finSumSuccOptionEquiv_inr_succ b).symm

def normalizeRight (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (k : Fin (n + 1)) :
    Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)) :=
  Equiv.swap (Sum.inl 0) (Sum.inr 0) *
    σ * Equiv.Perm.sumCongr 1 (Equiv.swap 0 k)

theorem normalizeRight_fixes (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (k : Fin (n + 1)) (hk : σ⁻¹ (Sum.inl 0) = Sum.inr k) :
    normalizeRight σ k (Sum.inr 0) = Sum.inr 0 := by
  simp only [normalizeRight, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.swap_apply_left]
  rw [← hk]; simp

noncomputable def restrictComplementRight
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1))) :
    Equiv.Perm (Fin (m + 1) ⊕ Fin n) :=
  Equiv.removeNone (Equiv.permCongr finSumSuccOptionEquiv σ)

theorem restrictComplementRight_sign
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hfix : σ (Sum.inr 0) = Sum.inr 0) :
    Equiv.Perm.sign (restrictComplementRight σ) = Equiv.Perm.sign σ := by
  unfold restrictComplementRight
  rw [ShuffleSplit.removeNone_sign, Equiv.Perm.sign_permCongr]
  change finSumSuccOptionEquiv (σ (finSumSuccOptionEquiv.symm none)) = none
  rw [finSumSuccOptionEquiv_symm_none, hfix, finSumSuccOptionEquiv_inr_zero]

theorem restrictComplementRight_lift
    (ν : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hν : ν (Sum.inr 0) = Sum.inr 0)
    (y : Fin (m + 1) ⊕ Fin n) :
    Sum.map id Fin.succ (restrictComplementRight ν y) =
      ν (Sum.map id Fin.succ y) := by
  unfold restrictComplementRight
  set σ := Equiv.permCongr finSumSuccOptionEquiv ν with hσ_def
  have h_fix : σ none = none := by
    change finSumSuccOptionEquiv (ν (finSumSuccOptionEquiv.symm none)) = none
    rw [finSumSuccOptionEquiv_symm_none, hν, finSumSuccOptionEquiv_inr_zero]
  have h_some_y : ∃ x, σ (some y) = some x := by
    rcases h : σ (some y) with _ | x
    · exact absurd (σ.injective (h.trans h_fix.symm)) (Option.some_ne_none _)
    · exact ⟨x, rfl⟩
  have h_some : some ((Equiv.removeNone σ) y) = σ (some y) :=
    Equiv.removeNone_some _ h_some_y
  have h_lift : (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm (some y) =
      Sum.map id Fin.succ y := by
    rcases y with a | b
    · exact finSumSuccOptionEquiv_symm_some_inl a
    · exact finSumSuccOptionEquiv_symm_some_inr b
  have h_unfold : σ (some y) =
      finSumSuccOptionEquiv (ν (finSumSuccOptionEquiv.symm (some y))) := rfl
  rw [h_lift] at h_unfold
  rw [h_unfold] at h_some
  have h_inv := congr_arg finSumSuccOptionEquiv.symm h_some
  rw [Equiv.symm_apply_apply] at h_inv
  have h_lift_rn : (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm
      (some (Equiv.removeNone σ y)) = Sum.map id Fin.succ (Equiv.removeNone σ y) := by
    rcases h : (Equiv.removeNone σ y) with a | b
    · exact finSumSuccOptionEquiv_symm_some_inl a
    · exact finSumSuccOptionEquiv_symm_some_inr b
  rw [h_lift_rn] at h_inv
  exact h_inv

noncomputable def shuffleRightRestrictRepresentative
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inr k) :
    Equiv.Perm (Fin (m + 1) ⊕ Fin n) :=
  let k := hσ.choose
  restrictComplementRight (normalizeRight σ k)

noncomputable def shuffleRightExtendRepresentative
    (σ' : Equiv.Perm (Fin (m + 1) ⊕ Fin n)) :
    Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)) :=
  Equiv.swap (Sum.inl 0) (Sum.inr 0) *
    Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr

theorem shuffleRightExtendRepresentative_isRight (σ' : Equiv.Perm (Fin (m + 1) ⊕ Fin n)) :
    ∃ k, (shuffleRightExtendRepresentative σ')⁻¹ (Sum.inl 0) = Sum.inr k := by
  refine ⟨0, ?_⟩
  unfold shuffleRightExtendRepresentative
  rw [mul_inv_rev]
  change (Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr)⁻¹
      ((Equiv.swap (Sum.inl 0) (Sum.inr 0))⁻¹ (Sum.inl 0)) = Sum.inr 0
  rw [Equiv.swap_inv, Equiv.swap_apply_left]
  change (Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr).symm
    (Sum.inr 0) = Sum.inr 0
  change finSumSuccOptionEquiv.symm (σ'.optionCongr.symm
    (finSumSuccOptionEquiv (Sum.inr 0))) = Sum.inr 0
  rw [finSumSuccOptionEquiv_inr_zero]
  rw [show σ'.optionCongr.symm none = (none : Option (Fin (m + 1) ⊕ Fin n)) from by
    rw [← Equiv.optionCongr_symm]; rfl]
  exact finSumSuccOptionEquiv_symm_none

theorem restrictComplementRight_sumCongr_mem
    (τ_l : Equiv.Perm (Fin (m + 1))) (τ_r : Equiv.Perm (Fin (n + 1)))
    (hτ_fix : τ_r 0 = 0) :
    restrictComplementRight (Equiv.Perm.sumCongr τ_l τ_r) ∈
      (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin n)).range := by
  apply Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  intro x ⟨a, ha⟩; subst ha
  set σ_opt := Equiv.permCongr finSumSuccOptionEquiv
    (Equiv.Perm.sumCongr τ_l τ_r)
  have h_fix : σ_opt none = none := by
    simp [σ_opt, Equiv.permCongr_apply, hτ_fix]
  have h_oc := ShuffleSplit.optionCongr_removeNone_of_fix_none σ_opt h_fix
  suffices h : ∃ a', σ_opt (some (Sum.inl a)) = some (Sum.inl a') by
    obtain ⟨a', ha'⟩ := h
    have h_eq := congr_fun (congr_arg DFunLike.coe h_oc) (some (Sum.inl a))
    simp only [Equiv.optionCongr_apply, Option.map_some] at h_eq
    change restrictComplementRight _ (Sum.inl a) ∈ _
    unfold restrictComplementRight
    rw [show Equiv.removeNone (Equiv.permCongr finSumSuccOptionEquiv
      (Equiv.Perm.sumCongr τ_l τ_r)) = Equiv.removeNone σ_opt from rfl]
    rw [ha'] at h_eq
    exact ⟨a', ((Option.some_injective _) h_eq.symm)⟩
  refine ⟨τ_l a, ?_⟩
  have h_fwd : (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _)
      (Sum.inl a) = some (Sum.inl a) := by
    simp [finSumSuccOptionEquiv, Equiv.sumComm, finSuccSumOptionEquiv,
      ShuffleSplit.optionSumEquiv, Equiv.optionCongr_apply]
  have h_bwd : (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _).symm
      (some (Sum.inl a)) = Sum.inl a :=
    (finSumSuccOptionEquiv).injective (by rw [h_fwd]; exact (h_fwd).symm.symm)
  have h_fwd_τ : (finSumSuccOptionEquiv : Fin (m + 1) ⊕ Fin (n + 1) ≃ _)
      (Sum.inl (τ_l a)) = some (Sum.inl (τ_l a)) := by
    simp [finSumSuccOptionEquiv, Equiv.sumComm, finSuccSumOptionEquiv,
      ShuffleSplit.optionSumEquiv, Equiv.optionCongr_apply]
  change (Equiv.permCongr finSumSuccOptionEquiv (Equiv.Perm.sumCongr τ_l τ_r))
    (some (Sum.inl a)) = some (Sum.inl (τ_l a))
  rw [Equiv.permCongr_apply, h_bwd]
  simp only [Equiv.sumCongr_apply, Sum.map_inl]
  exact h_fwd_τ

theorem shuffleRightRestrictRepresentative_respects_leftRel
    (σ₁ σ₂ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ₁ : ∃ k, σ₁⁻¹ (Sum.inl 0) = Sum.inr k)
    (hσ₂ : ∃ k, σ₂⁻¹ (Sum.inl 0) = Sum.inr k)
    (h_rel : QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range σ₁ σ₂) :
    QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin n)).range
        (shuffleRightRestrictRepresentative σ₁ hσ₁) (shuffleRightRestrictRepresentative σ₂ hσ₂) := by
  set k₁ := hσ₁.choose; set hk₁ := hσ₁.choose_spec
  set k₂ := hσ₂.choose; set hk₂ := hσ₂.choose_spec
  set n1 := normalizeRight σ₁ k₁
  set n2 := normalizeRight σ₂ k₂
  have hn1 := normalizeRight_fixes σ₁ k₁ hk₁
  have hn2 := normalizeRight_fixes σ₂ k₂ hk₂
  have h_n_rel : QuotientGroup.leftRel
      (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range n1 n2 := by
    rw [QuotientGroup.leftRel_apply]
    rw [QuotientGroup.leftRel_apply] at h_rel
    obtain ⟨⟨τ_l, τ_r⟩, hτ⟩ := h_rel
    refine ⟨⟨τ_l, (Equiv.swap 0 k₁)⁻¹ * τ_r * Equiv.swap 0 k₂⟩, ?_⟩
    simp only [Equiv.Perm.sumCongrHom_apply]
    change Equiv.Perm.sumCongr τ_l
      ((Equiv.swap 0 k₁)⁻¹ * τ_r * Equiv.swap 0 k₂) = n1⁻¹ * n2
    have hτ_eq : Equiv.Perm.sumCongr τ_l τ_r = σ₁⁻¹ * σ₂ := by
      change (Equiv.Perm.sumCongrHom _ _ (τ_l, τ_r) : Equiv.Perm _) = _; exact hτ
    symm
    calc n1⁻¹ * n2
        = (Equiv.swap (Sum.inl (0 : Fin (m + 1)))
              (Sum.inr (0 : Fin (n + 1))) *
            σ₁ * Equiv.Perm.sumCongr 1 (Equiv.swap 0 k₁))⁻¹ *
          (Equiv.swap (Sum.inl 0) (Sum.inr 0) *
            σ₂ * Equiv.Perm.sumCongr 1 (Equiv.swap 0 k₂)) := by
          simp [n1, n2, normalizeRight]
      _ = (Equiv.Perm.sumCongr 1 (Equiv.swap 0 k₁))⁻¹ * σ₁⁻¹ *
            (σ₂ * Equiv.Perm.sumCongr 1 (Equiv.swap 0 k₂)) := by
          group
      _ = Equiv.Perm.sumCongr 1 (Equiv.swap 0 k₁)⁻¹ *
            Equiv.Perm.sumCongr τ_l τ_r *
            Equiv.Perm.sumCongr 1 (Equiv.swap 0 k₂) := by
          rw [Equiv.Perm.sumCongr_inv, inv_one, hτ_eq]; group
      _ = Equiv.Perm.sumCongr τ_l ((Equiv.swap 0 k₁)⁻¹ * τ_r * Equiv.swap 0 k₂) := by
          rw [Equiv.Perm.sumCongr_mul, Equiv.Perm.sumCongr_mul]; simp
  rw [QuotientGroup.leftRel_apply] at h_n_rel ⊢
  obtain ⟨⟨τ_l, τ_r⟩, hτ⟩ := h_n_rel
  have hτ_eq : (Equiv.Perm.sumCongr τ_l τ_r : Equiv.Perm _) = n1⁻¹ * n2 := by
    change (Equiv.Perm.sumCongrHom _ _ (τ_l, τ_r) : Equiv.Perm _) = _; exact hτ
  have hn12 : (n1⁻¹ * n2) (Sum.inr 0) = Sum.inr 0 := by
    change n1.symm (n2 (Sum.inr 0)) = _
    rw [hn2]; exact n1.symm_apply_eq.mpr hn1.symm
  have hτ_fix : τ_r 0 = 0 := by
    have : Equiv.Perm.sumCongr τ_l τ_r (Sum.inr 0) = Sum.inr 0 := hτ_eq ▸ hn12
    simpa using this
  have h_n1_none : Equiv.permCongr finSumSuccOptionEquiv n1 none = none := by
    change finSumSuccOptionEquiv (n1 (finSumSuccOptionEquiv.symm none)) = none
    rw [finSumSuccOptionEquiv_symm_none, hn1, finSumSuccOptionEquiv_inr_zero]
  have h_n2_none : Equiv.permCongr finSumSuccOptionEquiv n2 none = none := by
    change finSumSuccOptionEquiv (n2 (finSumSuccOptionEquiv.symm none)) = none
    rw [finSumSuccOptionEquiv_symm_none, hn2, finSumSuccOptionEquiv_inr_zero]
  have h_rc_mul : (restrictComplementRight n1)⁻¹ *
      restrictComplementRight n2 =
      restrictComplementRight (n1⁻¹ * n2) := by
    unfold restrictComplementRight
    rw [ShuffleSplit.permCongr_inv_mul (finSumSuccOptionEquiv) n1 n2,
      ShuffleSplit.removeNone_inv_mul _ _ h_n1_none h_n2_none]
  change (restrictComplementRight n1)⁻¹ *
    restrictComplementRight n2 ∈ _
  rw [h_rc_mul]
  have : restrictComplementRight (n1⁻¹ * n2) =
      restrictComplementRight (Equiv.Perm.sumCongr τ_l τ_r) := by
    congr 1; exact hτ_eq.symm
  rw [this]
  exact restrictComplementRight_sumCongr_mem τ_l τ_r hτ_fix

noncomputable def liftPermSuccR (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.permCongr (finSuccEquiv' 0).symm τ.optionCongr

theorem shuffleRightExtendRepresentative_respects_leftRel
    (σ₁' σ₂' : Equiv.Perm (Fin (m + 1) ⊕ Fin n))
    (h_rel : QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin n)).range σ₁' σ₂') :
    QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range
        (shuffleRightExtendRepresentative σ₁') (shuffleRightExtendRepresentative σ₂') := by
  rw [QuotientGroup.leftRel_apply] at h_rel ⊢
  obtain ⟨⟨tl, tr⟩, htau⟩ := h_rel
  have h_swap_cancel : (shuffleRightExtendRepresentative σ₁')⁻¹ * shuffleRightExtendRepresentative σ₂' =
      (Equiv.permCongr finSumSuccOptionEquiv.symm σ₁'.optionCongr)⁻¹ *
      (Equiv.permCongr finSumSuccOptionEquiv.symm σ₂'.optionCongr) := by
    unfold shuffleRightExtendRepresentative
    group
  rw [h_swap_cancel]
  suffices h_mem : (Equiv.permCongr finSumSuccOptionEquiv.symm
      (Equiv.Perm.sumCongr tl tr).optionCongr) ∈
      (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range by
    convert h_mem using 1
    have h_sc : (Equiv.Perm.sumCongrHom _ _ (tl, tr) : Equiv.Perm _) = σ₁'⁻¹ * σ₂' := htau
    rw [show Equiv.Perm.sumCongr tl tr = σ₁'⁻¹ * σ₂' from h_sc]
    ext x
    apply finSumSuccOptionEquiv.injective
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply,
      Equiv.apply_symm_apply, Equiv.optionCongr_apply]
    change finSumSuccOptionEquiv
      ((Equiv.permCongr finSumSuccOptionEquiv.symm σ₁'.optionCongr)⁻¹
        (finSumSuccOptionEquiv.symm (Option.map σ₂' (finSumSuccOptionEquiv x)))) =
      Option.map (fun x => σ₁'⁻¹ (σ₂' x)) (finSumSuccOptionEquiv x)
    have h_inv_apply : forall z,
        ((Equiv.permCongr finSumSuccOptionEquiv.symm
          σ₁'.optionCongr) : Equiv.Perm _)⁻¹ z =
        (Equiv.permCongr finSumSuccOptionEquiv.symm
          σ₁'⁻¹.optionCongr) z := by
      intro z
      have : ((Equiv.permCongr finSumSuccOptionEquiv.symm
          σ₁'.optionCongr) : Equiv.Perm _)⁻¹ =
        Equiv.permCongr finSumSuccOptionEquiv.symm σ₁'⁻¹.optionCongr := by
        ext w
        simp only [Equiv.Perm.inv_def, Equiv.permCongr_apply]
        rw [Equiv.optionCongr_symm]; rfl
      rw [this]
    rw [h_inv_apply]
    simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply,
      Equiv.optionCongr_apply, Equiv.symm_symm,
      Option.map_map, Function.comp_def]
  refine ⟨(tl, liftPermSuccR tr), ?_⟩
  simp only [Equiv.Perm.sumCongrHom_apply]
  ext x
  rw [Equiv.permCongr_apply]
  cases x with
  | inl a =>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_symm,
      finSumSuccOptionEquiv_inl, Equiv.optionCongr_apply, Option.map_some,
      finSumSuccOptionEquiv_symm_some_inl]
  | inr b =>
    rcases h : (finSuccEquiv' (0 : Fin (n + 1))) b with _ | b'
    · have hb : b = 0 := (finSuccEquiv' (0 : Fin (n + 1))).injective
        (h.trans (finSuccEquiv'_at 0).symm)
      subst hb
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_symm,
        finSumSuccOptionEquiv_inr_zero, Equiv.optionCongr_apply, Option.map_none,
        finSumSuccOptionEquiv_symm_none, liftPermSuccR,
        Equiv.permCongr_apply]
      simp
    · have hb : b = b'.succ := by
        have h1 : (finSuccEquiv' (0 : Fin (n + 1))) b'.succ = some b' :=
          finSuccEquiv'_above (Fin.zero_le _)
        exact (finSuccEquiv' (0 : Fin (n + 1))).injective (h.trans h1.symm)
      subst hb
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.symm_symm,
        finSumSuccOptionEquiv_inr_succ, Equiv.optionCongr_apply, Option.map_some,
        finSumSuccOptionEquiv_symm_some_inr, liftPermSuccR,
        Equiv.permCongr_apply]
      have h1 : (finSuccEquiv' (0 : Fin (n + 1))) b'.succ = some b' :=
        finSuccEquiv'_above (Fin.zero_le _)
      rw [h1]
      simp

theorem restrictComplementRight_shuffleRightExtendRepresentative
    (σ' : Equiv.Perm (Fin (m + 1) ⊕ Fin n)) :
    restrictComplementRight
      (Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr) = σ' := by
  simp only [restrictComplementRight]
  have : Equiv.permCongr finSumSuccOptionEquiv
      (Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr) =
      σ'.optionCongr := by ext x; simp [Equiv.permCongr_apply]
  rw [this]; exact Equiv.removeNone_optionCongr σ'

theorem shuffleRightRestrictRepresentative_extendRepresentative
    (σ' : Equiv.Perm (Fin (m + 1) ⊕ Fin n)) :
    shuffleRightRestrictRepresentative (shuffleRightExtendRepresentative σ') (shuffleRightExtendRepresentative_isRight σ') = σ' := by
  set hσ := shuffleRightExtendRepresentative_isRight σ'
  have h_inv_zero : (shuffleRightExtendRepresentative σ')⁻¹ (Sum.inl 0) = Sum.inr 0 := by
    unfold shuffleRightExtendRepresentative
    rw [mul_inv_rev]
    change (Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr)⁻¹
        ((Equiv.swap (Sum.inl 0) (Sum.inr 0))⁻¹ (Sum.inl 0)) = Sum.inr 0
    rw [Equiv.swap_inv, Equiv.swap_apply_left]
    change (Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr).symm
      (Sum.inr 0) = Sum.inr 0
    change finSumSuccOptionEquiv.symm (σ'.optionCongr.symm
      (finSumSuccOptionEquiv (Sum.inr 0))) = Sum.inr 0
    rw [finSumSuccOptionEquiv_inr_zero]
    rw [show σ'.optionCongr.symm none = (none : Option (Fin (m + 1) ⊕ Fin n)) from by
      rw [← Equiv.optionCongr_symm]; rfl]
    exact finSumSuccOptionEquiv_symm_none
  have hk_eq : hσ.choose = (0 : Fin (n + 1)) :=
    Sum.inr.inj (hσ.choose_spec.symm.trans h_inv_zero)
  change restrictComplementRight
    (normalizeRight (shuffleRightExtendRepresentative σ') hσ.choose) = σ'
  have h_norm : normalizeRight (shuffleRightExtendRepresentative σ') hσ.choose =
      Equiv.permCongr finSumSuccOptionEquiv.symm σ'.optionCongr := by
    unfold normalizeRight
    rw [hk_eq]
    unfold shuffleRightExtendRepresentative
    have h_swap_zero : Equiv.swap (0 : Fin (n + 1)) 0 = 1 := Equiv.swap_self 0
    rw [h_swap_zero]
    simp only [Equiv.Perm.sumCongr_one, mul_one]
    rw [← mul_assoc,
      show Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr (0 : Fin (n + 1))) *
        Equiv.swap (Sum.inl 0) (Sum.inr 0) = 1 from Equiv.swap_mul_self _ _,
      one_mul]
  simp only [h_norm]
  exact restrictComplementRight_shuffleRightExtendRepresentative σ'

theorem shuffleRightExtendRepresentative_restrictComplementRight
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hfix : σ (Sum.inr 0) = Sum.inr 0) :
    shuffleRightExtendRepresentative (restrictComplementRight σ) =
      Equiv.swap (Sum.inl 0) (Sum.inr 0) * σ := by
  unfold shuffleRightExtendRepresentative restrictComplementRight
  have h_fixes_none :
      (Equiv.permCongr finSumSuccOptionEquiv σ) none = none := by
    simp [Equiv.permCongr_apply, hfix]
  have h_round : (Equiv.removeNone
      (Equiv.permCongr finSumSuccOptionEquiv σ)).optionCongr =
      Equiv.permCongr finSumSuccOptionEquiv σ := by
    rw [map_equiv_removeNone, h_fixes_none]
    rw [Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
  rw [h_round]
  have h_cancel : Equiv.permCongr finSumSuccOptionEquiv.symm
      (Equiv.permCongr finSumSuccOptionEquiv σ) = σ := by
    ext x; simp [Equiv.permCongr_apply]
  rw [h_cancel]

theorem shuffleRightExtendRepresentative_restrictRepresentative_rel
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inr k) :
    QuotientGroup.leftRel
        (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range
        (shuffleRightExtendRepresentative (shuffleRightRestrictRepresentative σ hσ)) σ := by
  set k := hσ.choose
  set hk := hσ.choose_spec
  rw [show shuffleRightRestrictRepresentative σ hσ =
    restrictComplementRight (normalizeRight σ k) from rfl]
  rw [shuffleRightExtendRepresentative_restrictComplementRight _ (normalizeRight_fixes σ k hk)]
  rw [QuotientGroup.leftRel_apply]
  refine ⟨⟨1, (Equiv.swap 0 k)⁻¹⟩, ?_⟩
  simp only [Equiv.Perm.sumCongrHom_apply]
  unfold normalizeRight
  have h_swap_inv : (Equiv.swap (Sum.inl (0 : Fin (m + 1)))
      (Sum.inr (0 : Fin (n + 1))))⁻¹ =
      Equiv.swap (Sum.inl 0) (Sum.inr 0) := Equiv.swap_inv _ _
  simp only [mul_inv_rev, h_swap_inv, Equiv.Perm.sumCongr_inv, inv_one]
  conv_rhs => rw [show ∀ (A B : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1))),
    A * (σ⁻¹ * Equiv.swap (Sum.inl 0) (Sum.inr 0)) *
      Equiv.swap (Sum.inl 0) (Sum.inr 0) * B =
    A * σ⁻¹ *
      (Equiv.swap (Sum.inl 0) (Sum.inr 0) *
        Equiv.swap (Sum.inl 0) (Sum.inr 0)) * B from by intros; group]
  rw [show Equiv.swap (Sum.inl (0 : Fin (m + 1)))
      (Sum.inr (0 : Fin (n + 1))) *
      Equiv.swap (Sum.inl 0) (Sum.inr 0) = 1 from Equiv.swap_mul_self _ _]
  group

noncomputable def shuffleRightRestrict :
    {σ : Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1)) //
      ∀ τ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)),
        Quotient.mk'' τ = σ → ∃ k, τ⁻¹ (Sum.inl 0) = Sum.inr k} ≃
    Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n) where
  toFun := fun ⟨q, hq⟩ =>
    Quotient.mk'' (shuffleRightRestrictRepresentative q.out (hq _ (Quotient.out_eq q)))
  invFun := fun q =>
    ⟨Quotient.mk'' (shuffleRightExtendRepresentative q.out), fun τ hτ => by
      have h_rel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hτ)
      have h_inv : (shuffleRightExtendRepresentative q.out)⁻¹ * τ ∈
          (Equiv.Perm.sumCongrHom (Fin (m + 1)) (Fin (n + 1))).range := by
        rw [show (shuffleRightExtendRepresentative q.out)⁻¹ * τ =
          (τ⁻¹ * shuffleRightExtendRepresentative q.out)⁻¹ from by group]
        exact Subgroup.inv_mem _ h_rel
      rw [show τ = shuffleRightExtendRepresentative q.out *
        ((shuffleRightExtendRepresentative q.out)⁻¹ * τ) from by group]
      exact (shuffle_side_well_defined_right
        (σ := shuffleRightExtendRepresentative q.out) ⟨_, h_inv⟩).mp
        (shuffleRightExtendRepresentative_isRight q.out)⟩
  left_inv := fun ⟨q, hq⟩ => by
    ext
    have h1 := (Quotient.out_eq (Quotient.mk'' (shuffleRightRestrictRepresentative q.out
        (hq _ (Quotient.out_eq q))) :
        Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n))).symm
    calc Quotient.mk'' (shuffleRightExtendRepresentative (Quotient.mk''
            (shuffleRightRestrictRepresentative q.out (hq _ (Quotient.out_eq q)))).out)
        = Quotient.mk'' (shuffleRightExtendRepresentative
            (shuffleRightRestrictRepresentative q.out (hq _ (Quotient.out_eq q)))) :=
          Quotient.sound' (shuffleRightExtendRepresentative_respects_leftRel _ _ (Quotient.exact' h1.symm))
      _ = Quotient.mk'' q.out :=
          Quotient.sound' (shuffleRightExtendRepresentative_restrictRepresentative_rel q.out _)
      _ = q := Quotient.out_eq q
  right_inv := fun q => by
    have h1 := (Quotient.out_eq (Quotient.mk'' (shuffleRightExtendRepresentative q.out) :
        Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1)))).symm
    calc Quotient.mk'' (shuffleRightRestrictRepresentative
            (Quotient.mk'' (shuffleRightExtendRepresentative q.out)).out _)
        = Quotient.mk'' (shuffleRightRestrictRepresentative (shuffleRightExtendRepresentative q.out)
            (shuffleRightExtendRepresentative_isRight q.out)) :=
          Quotient.sound' (shuffleRightRestrictRepresentative_respects_leftRel _ _ _ _
            (Quotient.exact' h1.symm))
      _ = Quotient.mk'' q.out := by rw [shuffleRightRestrictRepresentative_extendRepresentative]
      _ = q := Quotient.out_eq q

theorem shuffleRightRestrict_subtype_of_inv
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inr k)
    (τ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hτ : (Quotient.mk'' τ : Equiv.Perm.ModSumCongr _ _) = Quotient.mk'' σ) :
    ∃ k, τ⁻¹ (Sum.inl 0) = Sum.inr k := by
  have h_rel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hτ)
  rcases h_rel with ⟨⟨tl, tr⟩, htl_tr⟩
  have h_eq : σ = τ * (Equiv.Perm.sumCongrHom _ _ (tl, tr)) := by
    rw [htl_tr]; group
  rw [h_eq] at hσ
  exact (shuffle_side_well_defined_right (σ := τ) ⟨_, ⟨(tl, tr), rfl⟩⟩).mpr hσ

end ContinuousAlternatingMap
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Shuffle/Decomposition.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Reindexing/Domain.lean ======
section


noncomputable section

namespace ContinuousAlternatingMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {ι ι' : Type*}

def domDomCongr (σ : ι ≃ ι') (f : M [⋀^ι]→L[𝕜] N) : M [⋀^ι']→L[𝕜] N :=
  { f.toContinuousMultilinearMap.domDomCongr σ with
    toFun := fun v => f (v ∘ σ)
    map_eq_zero_of_eq' := fun v i j hv hij =>
      f.map_eq_zero_of_eq (v ∘ σ) (i := σ.symm i) (j := σ.symm j)
        (by simpa using hv) (σ.symm.injective.ne hij) }

@[simp]
theorem domDomCongr_apply (σ : ι ≃ ι') (f : M [⋀^ι]→L[𝕜] N) (v : ι' → M) :
    (domDomCongr σ f) v = f (v ∘ σ) :=
  rfl

@[simp]
theorem domDomCongr_refl (f : M [⋀^ι]→L[𝕜] N) :
    domDomCongr (Equiv.refl ι) f = f :=
  rfl

variable {m n : ℕ}

theorem domDomCongr_add (e : Fin m ≃ Fin n)
    (f g : M [⋀^Fin m]→L[𝕜] N) :
    domDomCongr e (f + g) = domDomCongr e f + domDomCongr e g := by
  ext x; simp [domDomCongr_apply, add_apply]

theorem domDomCongr_smul {ι ι' : Type*} (c : 𝕜) (e : ι ≃ ι')
    (f : M [⋀^ι]→L[𝕜] N) :
    domDomCongr e (c • f) = c • domDomCongr e f := by
  ext v
  simp [domDomCongr_apply]

theorem domDomCongr_trans {ι ι' ι'' : Type*} (e₁ : ι ≃ ι') (e₂ : ι' ≃ ι'')
    (f : M [⋀^ι]→L[𝕜] N) :
    (f.domDomCongr e₁).domDomCongr e₂ = f.domDomCongr (e₁.trans e₂) := by
  ext v
  rfl

theorem domDomCongr_sum {ι : Type*}
    (e : Fin m ≃ Fin n) (s : Finset ι) (f : ι → M [⋀^Fin m]→L[𝕜] N) :
    domDomCongr e (∑ i ∈ s, f i) = ∑ i ∈ s, domDomCongr e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [domDomCongr_apply]
  | insert _ _ hni ih =>
    rw [Finset.sum_insert hni, domDomCongr_add, ih, Finset.sum_insert hni]

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

theorem alternatization_domDomCongr
    (e : ι₁ ≃ ι₂) (T : MultilinearMap (RingHom.id 𝕜) (fun _ : ι₁ => M) N) :
    MultilinearMap.alternatization (T.domDomCongr e) =
      (MultilinearMap.alternatization T).domDomCongr e := by
  ext v; simp only [MultilinearMap.alternatization_apply, AlternatingMap.domDomCongr_apply,
    MultilinearMap.domDomCongr_apply]
  rw [← Equiv.sum_comp (Equiv.permCongr e)]; congr 1; ext σ
  simp only [Equiv.Perm.sign_permCongr, Function.comp]
  congr 2; funext i; simp [Equiv.permCongr_apply]

end ContinuousAlternatingMap
end
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Reindexing/Domain.lean ======

-- ====== begin DifferentialGeometry/Tensor/Multilinear/Flip.lean ======
section


noncomputable section Flip

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {ι : Type*} [Fintype ι]
  {E : ι → Type*} [(i : ι) → SeminormedAddCommGroup (E i)] [(i : ι) → NormedSpace 𝕜 (E i)]
  {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
  {G' : Type*} [SeminormedAddCommGroup G'] [NormedSpace 𝕜 G']

def LinearIsometryEquiv.flipMultilinear :
    (G →L[𝕜] ContinuousMultilinearMap 𝕜 E G') ≃ₗᵢ[𝕜]
      (ContinuousMultilinearMap 𝕜 E (G →L[𝕜] G')) where
  toFun := ContinuousLinearMap.flipMultilinear
  invFun := (ContinuousLinearMap.flipMultilinearEquiv 𝕜 E G G').invFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := congrFun rfl
  right_inv := congrFun rfl
  norm_map' f := le_antisymm
    (ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ calc
        ‖f.flipMultilinear m x‖ = ‖f x m‖ := rfl
        _ ≤ ‖f x‖ * ∏ i, ‖m i‖ := (f x).le_opNorm m
        _ ≤ (‖f‖ * ‖x‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right (f.le_opNorm x) (by positivity)
        _ = ‖f‖ * (∏ i, ‖m i‖) * ‖x‖ := by ring)
    (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
      ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ calc
        ‖f x m‖ = ‖f.flipMultilinear m x‖ := rfl
        _ ≤ ‖f.flipMultilinear m‖ * ‖x‖ := (f.flipMultilinear m).le_opNorm x
        _ ≤ (‖f.flipMultilinear‖ * ∏ i, ‖m i‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (f.flipMultilinear.le_opNorm m) (by positivity)
        _ = ‖f.flipMultilinear‖ * ‖x‖ * ∏ i, ‖m i‖ := by ring)

namespace ContinuousMultilinearMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {ι : Type*} [Fintype ι]
  {ι' : Type*} [Fintype ι']

def flipMultilinear (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M)
    (ContinuousMultilinearMap 𝕜 (fun _ : ι' ↦ M') N)) :
    ContinuousMultilinearMap 𝕜 (fun _ : ι' ↦ M') (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :=
  MultilinearMap.mkContinuous
    { toFun := fun m =>
        MultilinearMap.mkContinuous
          { toFun := fun m' => f m' m
            map_update_add' := fun m' i x y ↦ by
              change (f (Function.update m' i (x + y))) m
                = (f (Function.update m' i x)) m + (f (Function.update m' i y)) m
              rw [ContinuousMultilinearMap.map_update_add, add_apply]
            map_update_smul' := fun m' i c x ↦ by
              change (f (Function.update m' i (c • x))) m = c • (f (Function.update m' i x)) m
              rw [ContinuousMultilinearMap.map_update_smul, smul_apply] }
          (‖f‖ * ∏ i, ‖m i‖) (fun m' ↦ calc
            ‖f m' m‖ ≤ ‖f m'‖ * ∏ i, ‖m i‖ := (f m').le_opNorm m
            _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right (f.le_opNorm m')
              (by positivity)
            _ = (‖f‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)
      map_update_add' := fun m i x y
        ↦ by ext m'; exact ContinuousMultilinearMap.map_update_add (f m') m i x y
      map_update_smul' := fun m i c x
        ↦ by ext m'; exact ContinuousMultilinearMap.map_update_smul (f m') m i c x }
    ‖f‖ (fun m ↦ ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (norm_nonneg f) (by positivity)) fun m' ↦ calc
        ‖f m' m‖ ≤ ‖f m'‖ * ∏ i, ‖m i‖ := (f m').le_opNorm m
        _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right
          (f.le_opNorm m') (by positivity)
        _ = (‖f‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)

theorem flipMultilinear_apply (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M)
    (ContinuousMultilinearMap 𝕜 (fun _ : ι' ↦ M') N)) (m : ι → M) (m' : ι' → M') :
    f.flipMultilinear m' m = f m m' :=
  rfl

end ContinuousMultilinearMap
end Flip
end
-- ====== end DifferentialGeometry/Tensor/Multilinear/Flip.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Flip.lean ======
section


open ContinuousAlternatingMap

noncomputable section Flip

namespace ContinuousLinearMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {ι : Type*} [Fintype ι]
  {ι' : Type*} [Fintype ι']

def _root_.LinearIsometryEquiv.flipAlternating :
    (M' →L[𝕜] (M [⋀^ι]→L[𝕜] N)) ≃ₗᵢ[𝕜] (M [⋀^ι]→L[𝕜] (M' →L[𝕜] N)) where
  toFun := ContinuousLinearMap.flipAlternating
  invFun f :=
    LinearMap.mkContinuous
      { toFun := fun m ↦ ContinuousAlternatingMap.mk
          (LinearIsometryEquiv.flipMultilinear.symm f.toContinuousMultilinearMap m)
          (fun v i j h₁ h₂ ↦ by
            change (f v) m = 0
            rw [f.map_eq_zero_of_eq _ h₁ h₂, zero_apply])
        map_add' := fun x y ↦ by ext; exact ContinuousLinearMap.map_add _ _ _
        map_smul' := fun c x ↦ by ext; exact ContinuousLinearMap.map_smul _ _ _ }
      ‖f‖ (fun x ↦ ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m ↦ calc
        ‖f m x‖ ≤ ‖f m‖ * ‖x‖ := (f m).le_opNorm x
        _ ≤ (‖f‖ * ∏ i, ‖m i‖) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (f.le_opNorm m) (by positivity)
        _ = ‖f‖ * ‖x‖ * ∏ i, ‖m i‖ := mul_right_comm ..)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv := congrFun rfl
  right_inv := congrFun rfl
  norm_map' := fun f => by
    with_reducible_and_instances
      change ‖f.flipAlternating‖ = ‖f‖
      rw [show ‖f.flipAlternating‖ =
        ‖f.flipAlternating.toContinuousMultilinearMap‖ from rfl]
      rw [← LinearIsometryEquiv.flipMultilinear.symm.norm_map
        f.flipAlternating.toContinuousMultilinearMap]
      let f' := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM 𝕜).comp f
      have hmap : LinearIsometryEquiv.flipMultilinear.symm
          f.flipAlternating.toContinuousMultilinearMap = f' := by
        rw [show f.flipAlternating.toContinuousMultilinearMap =
          LinearIsometryEquiv.flipMultilinear f' by
            unfold ContinuousLinearMap.flipAlternating LinearIsometryEquiv.flipMultilinear f'
            rfl]
        rw [LinearIsometryEquiv.symm_apply_apply]
      rw [hmap]
      apply le_antisymm
      · exact ContinuousLinearMap.opNorm_le_bound f' (norm_nonneg f) fun x => by
          rw [show ‖f' x‖ = ‖f x‖ from rfl]
          exact f.le_opNorm x
      · exact ContinuousLinearMap.opNorm_le_bound f (norm_nonneg f') fun x => by
          rw [show ‖f x‖ = ‖f' x‖ from rfl]
          exact f'.le_opNorm x

end ContinuousLinearMap

namespace ContinuousMultilinearMap

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {ι : Type*} [Fintype ι]
  {ι' : Type*} [Fintype ι']

def flipAlternating (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) (M' [⋀^ι']→L[𝕜] N)) :
    M' [⋀^ι']→L[𝕜] (ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) N) :=
  AlternatingMap.mkContinuous
    { toFun := fun m =>
        MultilinearMap.mkContinuous
          { toFun := fun m' => f m' m
            map_update_add' := fun m' i x y ↦ by
              change (f (Function.update m' i (x + y))) m
                = (f (Function.update m' i x)) m + (f (Function.update m' i y)) m
              rw [ContinuousMultilinearMap.map_update_add, ContinuousAlternatingMap.add_apply]
            map_update_smul' := fun m' i c x ↦ by
              change (f (Function.update m' i (c • x))) m = c • (f (Function.update m' i x)) m
              rw [ContinuousMultilinearMap.map_update_smul, ContinuousAlternatingMap.smul_apply] }
          (‖f‖ * ∏ i, ‖m i‖) (fun m' ↦ calc
            ‖f m' m‖ ≤ ‖f m'‖ * ∏ i, ‖m i‖ := (f m').le_opNorm m
            _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right (f.le_opNorm m')
              (by positivity)
            _ = (‖f‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)
      map_update_add' := fun m i x y
        ↦ by ext m'; exact ContinuousAlternatingMap.map_update_add (f m') m i x y
      map_update_smul' := fun m i c x
        ↦ by ext m'; exact ContinuousAlternatingMap.map_update_smul (f m') m i c x
      map_eq_zero_of_eq' := fun m i j h₁ h₂ ↦ by ext m'; exact (f m').map_eq_zero_of_eq m h₁ h₂ }
    ‖f‖ (fun m ↦ ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg f)
        (by positivity)) fun m' ↦ calc
      ‖f m' m‖ ≤ ‖f m'‖ * ∏ i, ‖m i‖ := (f m').le_opNorm m
      _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right (f.le_opNorm m')
        (by positivity)
      _ = (‖f‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)

theorem flipAlternating_apply (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ M) (M' [⋀^ι']→L[𝕜] N))
    (m : ι → M) (m' : ι' → M') : flipAlternating f m' m = f m m' :=
  rfl

end ContinuousMultilinearMap

namespace ContinuousAlternatingMap
variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
  {N' : Type*} [NormedAddCommGroup N'] [NormedSpace 𝕜 N']
  {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
  {ι ι' : Type*}

variable
  {M' : Type*} [NormedAddCommGroup M'] [NormedSpace 𝕜 M']
  [Fintype ι] [Fintype ι']

def flipAlternating (f : M [⋀^ι]→L[𝕜] (M' [⋀^ι']→L[𝕜] N)) :
    M' [⋀^ι']→L[𝕜] M [⋀^ι]→L[𝕜] N :=
  AlternatingMap.mkContinuous
    { toFun := fun m =>
        AlternatingMap.mkContinuous
          { toFun := fun m' => f m' m
            map_update_add' := fun m' i x y ↦ by
              change (f (Function.update m' i (x + y))) m
                = (f (Function.update m' i x)) m + (f (Function.update m' i y)) m
              rw [ContinuousAlternatingMap.map_update_add, ContinuousAlternatingMap.add_apply]
            map_update_smul' := fun m' i c x ↦ by
              change (f (Function.update m' i (c • x))) m = c • (f (Function.update m' i x)) m
              rw [ContinuousAlternatingMap.map_update_smul, ContinuousAlternatingMap.smul_apply]
            map_eq_zero_of_eq' := fun m' i j h₁ h₂ ↦ by
              change (f m') m = 0
              rw [f.map_eq_zero_of_eq _ h₁ h₂]
              rfl }
          (‖f‖ * ∏ i, ‖m i‖) (fun m' ↦ calc
            ‖f m' m‖ ≤ ‖f m'‖ * ∏ i, ‖m i‖ := (f m').le_opNorm m
            _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right (f.le_opNorm m')
              (by positivity)
            _ = (‖f‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)
      map_update_add' := fun m i x y
        ↦ by ext m'; exact ContinuousAlternatingMap.map_update_add (f m') m i x y
      map_update_smul' := fun m i c x
        ↦ by ext m'; exact ContinuousAlternatingMap.map_update_smul (f m') m i c x
      map_eq_zero_of_eq' := fun m i j h₁ h₂ ↦ by ext m'; exact (f m').map_eq_zero_of_eq m h₁ h₂ }
    ‖f‖ (fun m ↦ ContinuousAlternatingMap.opNorm_le_bound _
      (mul_nonneg (norm_nonneg f) (by positivity)) fun m' ↦ calc
        ‖f m' m‖ ≤ ‖f m'‖ * ∏ i, ‖m i‖ := (f m').le_opNorm m
        _ ≤ (‖f‖ * ∏ i, ‖m' i‖) * ∏ i, ‖m i‖ := mul_le_mul_of_nonneg_right (f.le_opNorm m')
          (by positivity)
        _ = (‖f‖ * ∏ i, ‖m i‖) * ∏ i, ‖m' i‖ := by ring)

theorem flipAlternating_apply (f : M [⋀^ι]→L[𝕜] (M' [⋀^ι']→L[𝕜] N))
    (m : ι → M) (m' : ι' → M') : flipAlternating f m' m = f m m' :=
  rfl

end ContinuousAlternatingMap
end Flip
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Flip.lean ======

-- ====== begin DifferentialGeometry/Tensor/Alternating/Curry.lean ======
section


namespace ContinuousAlternatingMap

noncomputable section curry

variable {𝕜 E F G ι ι' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [Fintype ι] [Fintype ι']
  {m n : ℕ}

def uncurryFin (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) : E [⋀^Fin (n + 1)]→L[𝕜] F :=
  AlternatingMap.mkContinuous (.alternatizeUncurryFin <| toAlternatingMapLinear ∘ₗ f)
    ((n + 1) * ‖f‖) fun v ↦ calc
      _ = ‖∑ k, (-1) ^ k.val • f (v k) (k.removeNth v)‖ := by
        simp [AlternatingMap.alternatizeUncurryFin_apply]
      _ ≤ ∑ k, ‖f‖ * ‖v k‖ * ∏ j, ‖v (k.succAbove j)‖ := by
        refine norm_sum_le_of_le _ fun k _ ↦ ?_
        rw [norm_isUnit_zsmul _ (.pow _ isUnit_one.neg)]
        exact (f (v k)).le_of_opNorm_le (f.le_opNorm _) _
      _ = _ := by
        simp [mul_assoc, ← Fin.prod_univ_succAbove (‖v ·‖)]

lemma toAlternatingMap_uncurryFin (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    (uncurryFin f).toAlternatingMap = .alternatizeUncurryFin (toAlternatingMapLinear ∘ₗ f) :=
  rfl

theorem norm_uncurryFin_le (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    ‖uncurryFin f‖ ≤ (n + 1) * ‖f‖ :=
  AlternatingMap.mkContinuous_norm_le _ (by positivity) _

theorem uncurryFin_apply (f : E →L[𝕜] (E [⋀^Fin n]→L[𝕜] F)) (v : Fin (n + 1) → E) :
    uncurryFin f v = ∑ k, (-1) ^ k.val • f (v k) (k.removeNth v) :=
  AlternatingMap.alternatizeUncurryFin_apply ..

theorem uncurryFin_add (f g : E →L[𝕜] (E [⋀^Fin n]→L[𝕜] F)) :
    uncurryFin (f + g) = uncurryFin f + uncurryFin g := by
  ext v
  simp [uncurryFin_apply, Finset.sum_add_distrib]

theorem uncurryFin_smul {M : Type*} [Monoid M] [DistribMulAction M F] [ContinuousConstSMul M F]
    [SMulCommClass 𝕜 M F] (c : M) (f : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    uncurryFin (c • f) = c • uncurryFin f := by
  ext v
  simp [uncurryFin_apply, smul_comm _ c, Finset.smul_sum]

@[simps! apply]
def uncurryFinCLM :
    (E →L[𝕜] E [⋀^Fin n]→L[𝕜] F) →L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] F :=
  LinearMap.mkContinuous
    { toFun := uncurryFin (𝕜 := 𝕜) (E := E) (F := F) (n := n)
      map_add' := by exact uncurryFin_add
      map_smul' := by exact uncurryFin_smul }
    (n + 1) norm_uncurryFin_le

theorem uncurryFin_uncurryFinCLM_comp_of_symmetric {f : E →L[𝕜] E →L[𝕜] E [⋀^Fin n]→L[𝕜] F}
    (hf : ∀ x y, f x y = f y x) :
    uncurryFin (uncurryFinCLM.comp f) = 0 := by
  let g := LinearMap.compr₂ f.toLinearMap₁₂ toAlternatingMapLinear
  have g_symm : ∀ x y, g x y = g y x := by
    intro x y
    have : g x y = (f x y).toAlternatingMap := rfl
    aesop
  let h₀ := AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_of_symmetric (g_symm)
  exact toAlternatingMap_injective h₀

def curryFin (f : E [⋀^Fin (n + 1)]→L[𝕜] F) : E →L[𝕜] E [⋀^Fin n]→L[𝕜] F :=
  f.curryLeft

theorem curryFin_apply (f : E [⋀^Fin (n + 1)]→L[𝕜] F) (x : E) (m : Fin n → E) :
    curryFin f x m = f (Fin.cons x m) :=
  rfl

theorem norm_curryFin_le (f : E [⋀^Fin (n + 1)]→L[𝕜] F) :
    ‖curryFin f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  refine ContinuousAlternatingMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun m => ?_)
  rw [curryFin_apply]
  exact f.1.norm_map_cons_le x m

theorem curryFin_add (f g : E [⋀^Fin (n + 1)]→L[𝕜] F) :
    curryFin (f + g) = curryFin f + curryFin g := by
  ext e v
  simp [curryFin_apply]

theorem curryFin_smul {M : Type*} [Monoid M] [DistribMulAction M F] [ContinuousConstSMul M F]
    [SMulCommClass 𝕜 M F] (c : M) (f : E [⋀^Fin (n + 1)]→L[𝕜] F) :
    curryFin (c • f) = c • curryFin f := by
  ext e v
  simp [curryFin_apply]

theorem uncurryFin_curryFin (f : E [⋀^Fin (n + 1)]→L[𝕜] F) :
    uncurryFin (curryFin f) = (n + 1 : ℕ) • f := by
  apply toAlternatingMap_injective
  rw [toAlternatingMap_uncurryFin]
  have h : toAlternatingMapLinear ∘ₗ (curryFin f).toLinearMap =
      AlternatingMap.curryLeft f.toAlternatingMap := by
    ext x m; rfl
  rw [h, AlternatingMap.alternatizeUncurryFin_curryLeft]
  rfl

def curryFinRight
    (F : E [⋀^Fin (m + 1)]→L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] G) (x : E) :
    E [⋀^Fin (m + 1)]→L[𝕜] E [⋀^Fin n]→L[𝕜] G :=
  let g : (E [⋀^Fin (n + 1)]→L[𝕜] G) →L[𝕜] (E [⋀^Fin n]→L[𝕜] G) :=
    LinearMap.mkContinuous
      { toFun := fun f => curryFin f x
        map_add' := fun f₁ f₂ => by rw [curryFin_add]; rfl
        map_smul' := fun c f => by rw [curryFin_smul]; rfl }
      ‖x‖
      (fun f => by
        change ‖curryFin f x‖ ≤ ‖x‖ * ‖f‖
        calc ‖curryFin f x‖
            ≤ ‖curryFin f‖ * ‖x‖ := (curryFin f).le_opNorm x
          _ ≤ ‖f‖ * ‖x‖ := by
              exact mul_le_mul_of_nonneg_right (norm_curryFin_le f) (norm_nonneg _)
          _ = ‖x‖ * ‖f‖ := by ring)
  g.compContinuousAlternatingMap F

@[simp] theorem curryFinRight_apply
    (F : E [⋀^Fin (m + 1)]→L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] G)
    (x : E) (v : Fin (m + 1) → E) (w : Fin n → E) :
    curryFinRight F x v w = F v (Fin.cons x w) := by
  change curryFin (F v) x w = F v (Fin.cons x w)
  rw [curryFin_apply]

variable [DecidableEq ι] [DecidableEq ι']

def uncurrySum.summand (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F) (σ : Equiv.Perm.ModSumCongr ι ι') :
    ContinuousMultilinearMap 𝕜 (fun _ : ι ⊕ ι' => E) F :=
  Quotient.liftOn' σ
    (fun σ =>
      Equiv.Perm.sign σ •
        (ContinuousMultilinearMap.uncurrySum
          (f.toContinuousMultilinearMap.flipAlternating.toContinuousMultilinearMap.flipMultilinear)
            : ContinuousMultilinearMap 𝕜 (fun _ => E) (F)).domDomCongr σ)
    fun σ₁ σ₂ H => by
      rw [QuotientGroup.leftRel_apply] at H
      obtain ⟨⟨sl, sr⟩, h⟩ := H
      ext v
      simp only [_root_.smul_apply, ContinuousMultilinearMap.domDomCongr_apply,
        ContinuousMultilinearMap.uncurrySum_apply]
      replace h := inv_mul_eq_iff_eq_mul.mp h.symm
      have : Equiv.Perm.sign (σ₁ * Equiv.Perm.sumCongrHom _ _ (sl, sr))
        = Equiv.Perm.sign σ₁ * (Equiv.Perm.sign sl * Equiv.Perm.sign sr) := by simp
      rw [h, this, mul_smul, mul_smul, smul_left_cancel_iff, smul_comm]
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      erw [← (f.flipAlternating
        ((fun i ↦ v (σ₁ (Sum.map (⇑sl) (⇑sr) i))) ∘ Sum.inr)).map_congr_perm fun i => v (σ₁ _)]
      simp only [AlternatingMap.coe_mk, ContinuousMultilinearMap.coe_coe,
        coe_toContinuousMultilinearMap]
      erw [← (f fun i ↦ v (σ₁ (Sum.inl i))).map_congr_perm fun i => v (σ₁ _)]
      simp [ContinuousMultilinearMap.flipAlternating]
      rfl

theorem uncurrySum.summand_quot_mk
    (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F) (σ : Equiv.Perm (ι ⊕ ι')) :
    uncurrySum.summand f (Quot.mk
    (⇑(QuotientGroup.leftRel (Equiv.Perm.sumCongrHom ι ι').range)) σ) = Equiv.Perm.sign σ •
    (ContinuousMultilinearMap.uncurrySum
    (f.toContinuousMultilinearMap.flipAlternating.toContinuousMultilinearMap.flipMultilinear)
      : ContinuousMultilinearMap 𝕜 (fun _ => E) F).domDomCongr σ :=
  rfl

theorem uncurrySum.summand_quotient_mk
    (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F) (σ : Equiv.Perm (ι ⊕ ι')) :
    uncurrySum.summand f (Quotient.mk'' σ) = Equiv.Perm.sign σ •
    (ContinuousMultilinearMap.uncurrySum
    (f.toContinuousMultilinearMap.flipAlternating.toContinuousMultilinearMap.flipMultilinear)
      : ContinuousMultilinearMap 𝕜 (fun _ => E) F).domDomCongr σ :=
  rfl

theorem uncurrySum_summand_eval
    (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F)
    (σ : Equiv.Perm (ι ⊕ ι')) (v : ι ⊕ ι' → E) :
    uncurrySum.summand f (Quotient.mk'' σ) v =
      Equiv.Perm.sign σ • f (fun i => v (σ (Sum.inl i))) (fun i => v (σ (Sum.inr i))) := by
  rw [uncurrySum.summand_quotient_mk]
  rfl

theorem uncurrySum.summand_add_swap_smul_eq_zero (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F)
    (σ : Equiv.Perm.ModSumCongr ι ι') {v : ι ⊕ ι' → E}
    {i j : ι ⊕ ι'} (hv : v i = v j) (hij : i ≠ j) :
    uncurrySum.summand f σ v + uncurrySum.summand f (Equiv.swap i j • σ) v = 0 := by
  refine Quotient.inductionOn' σ fun σ => ?_
  change uncurrySum.summand f (Quotient.mk'' σ) v +
    uncurrySum.summand f (Quotient.mk'' (Equiv.swap i j * σ)) v = 0
  rw [uncurrySum_summand_eval, uncurrySum_summand_eval,
    Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  have hleft : (fun k : ι => v ((Equiv.swap i j * σ) (Sum.inl k))) =
      fun k : ι => v (σ (Sum.inl k)) := by
    funext k
    exact Equiv.apply_swap_eq_self hv (σ (Sum.inl k))
  have hright : (fun k : ι' => v ((Equiv.swap i j * σ) (Sum.inr k))) =
      fun k : ι' => v (σ (Sum.inr k)) := by
    funext k
    exact Equiv.apply_swap_eq_self hv (σ (Sum.inr k))
  rw [hleft, hright]
  rw [mul_smul, Units.neg_smul, one_smul]
  exact add_neg_cancel
    (Equiv.Perm.sign σ • f (fun k => v (σ (Sum.inl k))) (fun k => v (σ (Sum.inr k))))

theorem uncurrySum.summand_eq_zero_of_smul_invariant (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F)
    (σ : Equiv.Perm.ModSumCongr ι ι') {v : ι ⊕ ι' → E}
    {i j : ι ⊕ ι'} (hv : v i = v j) (hij : i ≠ j) :
    Equiv.swap i j • σ = σ → uncurrySum.summand f σ v = 0 := by
  refine Quotient.inductionOn' σ fun σ => ?_
  intro hσ
  rw [uncurrySum_summand_eval]
  rcases hi : σ⁻¹ i with val | val <;> rcases hj : σ⁻¹ j with val_1 | val_1 <;>
    rw [Equiv.Perm.inv_eq_iff_eq] at hi hj <;> subst hi hj <;> revert val val_1
  case inl.inr =>
    intro i' j' _ _ hσ
    obtain ⟨⟨sl, sr⟩, hσ⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hσ)
    replace hσ := Equiv.congr_fun hσ (Sum.inl i')
    dsimp only at hσ
    rw [smul_eq_mul, ← Equiv.mul_swap_eq_swap_mul, mul_inv_rev, Equiv.swap_inv,
      inv_mul_cancel_right] at hσ
    simp at hσ
  case inr.inl =>
    intro i' j' _ _ hσ
    obtain ⟨⟨sl, sr⟩, hσ⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' hσ)
    replace hσ := Equiv.congr_fun hσ (Sum.inr i')
    dsimp only at hσ
    rw [smul_eq_mul, ← Equiv.mul_swap_eq_swap_mul, mul_inv_rev, Equiv.swap_inv,
      inv_mul_cancel_right] at hσ
    simp at hσ
  case inr.inr =>
    intro i' j' hv hij _
    have hz := (f (fun i => v (σ (Sum.inl i)))).map_eq_zero_of_eq
      (fun i => v (σ (Sum.inr i))) hv fun hij' =>
        hij (congrArg (fun i => σ (Sum.inr i)) hij')
    rw [hz]
    exact smul_zero _
  case inl.inl =>
    intro i' j' hv hij _
    have hz := f.map_eq_zero_of_eq (fun i => v (σ (Sum.inl i))) hv fun hij' =>
        hij (congrArg (fun i => σ (Sum.inl i)) hij')
    rw [hz]
    change Equiv.Perm.sign σ • (0 : F) = 0
    exact smul_zero _

def uncurrySum (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F) : E [⋀^ι ⊕ ι']→L[𝕜] F :=
    { ∑ σ : Equiv.Perm.ModSumCongr ι ι', uncurrySum.summand f σ with
    toFun := fun v => (⇑(∑ σ : Equiv.Perm.ModSumCongr ι ι', uncurrySum.summand f σ)) v
    map_eq_zero_of_eq' := fun v i j hv hij => by
      rw [_root_.sum_apply]
      exact
        Finset.sum_involution (fun σ _ => Equiv.swap i j • σ)
          (fun σ _ => uncurrySum.summand_add_swap_smul_eq_zero f σ hv hij)
          (fun σ _ => mt <| uncurrySum.summand_eq_zero_of_smul_invariant f σ hv hij)
          (fun σ _ => Finset.mem_univ _) fun σ _ =>
          Equiv.swap_smul_involutive i j σ }

theorem uncurrySum_coe (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F) :
    ((uncurrySum f).toContinuousMultilinearMap : ContinuousMultilinearMap 𝕜 (fun _ => E) F) =
      ∑ σ : Equiv.Perm.ModSumCongr ι ι', uncurrySum.summand f σ :=
  ContinuousMultilinearMap.ext fun _ => rfl

theorem uncurrySum_apply (f : E [⋀^ι]→L[𝕜] E [⋀^ι']→L[𝕜] F) (m : ι ⊕ ι' → E) :
    uncurrySum f m = (∑ σ : Equiv.Perm.ModSumCongr ι ι', uncurrySum.summand f σ) m :=
  rfl

def uncurryFinAdd (f : E [⋀^Fin m]→L[𝕜] E [⋀^Fin n]→L[𝕜] F) :
    E [⋀^Fin (m + n)]→L[𝕜] F :=
  ContinuousAlternatingMap.domDomCongr finSumFinEquiv (uncurrySum f)

variable [DecidableEq ι] [DecidableEq ι']

open scoped TensorProduct

theorem lift_comp_domCoprod_eq_uncurrySum
    {N N' N'' : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N]
    [NormedAddCommGroup N'] [NormedSpace 𝕜 N'] [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']
    (g : E [⋀^Fin m]→L[𝕜] N) (h : E [⋀^Fin n]→L[𝕜] N')
    (f : N →L[𝕜] N' →L[𝕜] N'')
    (φ : N ⊗[𝕜] N' →ₗ[𝕜] N'') (hφ : ∀ a b, φ (a ⊗ₜ[𝕜] b) = f a b) :
    φ.compAlternatingMap (g.toAlternatingMap.domCoprod h.toAlternatingMap) =
      (uncurrySum (f.compContinuousAlternatingMap₂ g h)).toAlternatingMap := by
  ext w; simp only [LinearMap.compAlternatingMap_apply, coe_toAlternatingMap]
  change φ ((g.toAlternatingMap.domCoprod h.toAlternatingMap) w) =
    (uncurrySum (f.compContinuousAlternatingMap₂ g h)) w
  rw [uncurrySum_apply, _root_.sum_apply,
    AlternatingMap.domCoprod_apply, _root_.sum_apply, _root_.map_sum φ]
  apply Finset.sum_congr rfl; intro q _
  induction q using Quotient.inductionOn' with | h σ =>
  simp only [AlternatingMap.domCoprod.summand_mk'', uncurrySum.summand_quotient_mk,
    _root_.smul_apply, MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply,
    ContinuousMultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.uncurrySum_apply,
    Function.comp_def]
  simp only [ContinuousMultilinearMap.flipMultilinear_apply,
    coe_toContinuousMultilinearMap, ContinuousMultilinearMap.flipAlternating_apply,
    ContinuousLinearMap.compContinuousAlternatingMap₂_apply]
  rw [LinearMap.map_smul_of_tower φ, hφ]; rfl

variable {N'' : Type*} [NormedAddCommGroup N''] [NormedSpace 𝕜 N'']

theorem summand_left_match
    (F : E [⋀^Fin (m + 1)]→L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] N'')
    (x : E) (w : Fin (m + 1) ⊕ Fin (n + 1) → E) (hw : w (Sum.inl 0) = x)
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inl k)
    (σ' : Equiv.Perm (Fin m ⊕ Fin (n + 1)))
    (hσ' : Quotient.mk'' σ' = shuffleLeftRestrict
      ⟨Quotient.mk'' σ, shuffleLeftRestrict_subtype_of_inv σ hσ⟩) :
    uncurrySum.summand F (Quotient.mk'' σ) w =
      uncurrySum.summand (curryFin F x) (Quotient.mk'' σ') (w ∘ Sum.map Fin.succ id) := by
  have h_coset : (Quotient.mk'' σ' :
      Equiv.Perm.ModSumCongr (Fin m) (Fin (n + 1))) =
      Quotient.mk'' (shuffleLeftRestrictRepresentative σ hσ) := by
    rw [hσ']
    change Quotient.mk'' (shuffleLeftRestrictRepresentative (Quotient.out (Quotient.mk'' σ)) _) =
      Quotient.mk'' (shuffleLeftRestrictRepresentative σ hσ)
    apply Quotient.sound'
    apply shuffleLeftRestrictRepresentative_respects_leftRel
    rw [QuotientGroup.leftRel_apply]
    have h_eq : (Quotient.mk'' (Quotient.out (Quotient.mk'' σ)) :
      Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1))) = Quotient.mk'' σ :=
      Quotient.out_eq _
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact' h_eq)
  rw [h_coset]
  set k := hσ.choose
  set hk := hσ.choose_spec
  set σ_can := shuffleLeftRestrictRepresentative σ hσ
  have h_sign : Equiv.Perm.sign σ_can =
      Equiv.Perm.sign σ * Equiv.Perm.sign (Equiv.swap 0 k) := by
    change Equiv.Perm.sign (shuffleLeftRestrictRepresentative σ hσ) = _
    unfold shuffleLeftRestrictRepresentative
    rw [restrictComplement_sign _ (normalizeLeft_fixes σ k hk)]
    unfold normalizeLeft
    rw [Equiv.Perm.sign_mul]
    congr 1
    rw [Equiv.Perm.sign_sumCongr]; simp
  rw [uncurrySum_summand_eval, uncurrySum_summand_eval]
  set ν := normalizeLeft σ k
  have hν_fix : ν (Sum.inl 0) = Sum.inl 0 := normalizeLeft_fixes σ k hk
  have hσ_can_eq : σ_can = restrictComplement ν := rfl
  have hν_inl : ∀ a : Fin (m + 1), ν (Sum.inl a) = σ (Sum.inl ((Equiv.swap 0 k) a)) := by
    intro a; rfl
  have hν_inr : ∀ b : Fin (n + 1), ν (Sum.inr b) = σ (Sum.inr b) := by
    intro b; rfl
  have hw'_inl : ∀ j : Fin m, (w ∘ Sum.map Fin.succ id) (σ_can (Sum.inl j)) =
      w (ν (Sum.inl j.succ)) := by
    intro j
    change w (Sum.map Fin.succ id (σ_can (Sum.inl j))) = w (ν (Sum.inl j.succ))
    rw [hσ_can_eq, restrictComplement_lift ν hν_fix (Sum.inl j)]
    rfl
  have hw'_inr : ∀ b : Fin (n + 1), (w ∘ Sum.map Fin.succ id) (σ_can (Sum.inr b)) =
      w (ν (Sum.inr b)) := by
    intro b
    change w (Sum.map Fin.succ id (σ_can (Sum.inr b))) = w (ν (Sum.inr b))
    rw [hσ_can_eq, restrictComplement_lift ν hν_fix (Sum.inr b)]
    rfl
  have h_inr_eq : (fun i => w (σ (Sum.inr i))) =
      (fun i => (w ∘ Sum.map Fin.succ id) (σ_can (Sum.inr i))) := by
    funext b; rw [hw'_inr, hν_inr]
  have h_first_eq : ((fun i => w (σ (Sum.inl i))) ∘ (Equiv.swap (0 : Fin (m + 1)) k)) =
      Fin.cons x (fun j => (w ∘ Sum.map Fin.succ id) (σ_can (Sum.inl j))) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero]
      rw [show σ (Sum.inl k) = Sum.inl (0 : Fin (m + 1)) from ?_, hw]
      have := hk; rw [← Equiv.eq_symm_apply] at this; exact this.symm
    · intro j
      simp only [Function.comp_apply, Fin.cons_succ]
      rw [hσ_can_eq, restrictComplement_lift ν hν_fix (Sum.inl j),
          show Sum.map Fin.succ id (Sum.inl j : Fin m ⊕ Fin (n + 1)) =
            Sum.inl j.succ from rfl, hν_inl]
  have h_alt : (F ((fun i => w (σ (Sum.inl i))) ∘ (Equiv.swap (0 : Fin (m + 1)) k)) :
      E [⋀^Fin (n + 1)]→L[𝕜] N'') =
      Equiv.Perm.sign (Equiv.swap (0 : Fin (m + 1)) k) • F (fun i => w (σ (Sum.inl i))) := by
    have := F.toAlternatingMap.map_perm (fun i => w (σ (Sum.inl i)))
      (Equiv.swap (0 : Fin (m + 1)) k)
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at this
    exact this
  rw [h_inr_eq]
  rw [show (curryFin F x) (fun j => (w ∘ Sum.map Fin.succ id) (σ_can (Sum.inl j))) =
      F (Fin.cons x (fun j => (w ∘ Sum.map Fin.succ id) (σ_can (Sum.inl j)))) from rfl]
  rw [← h_first_eq]
  rw [h_alt]
  rw [h_sign]
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [smul_smul, mul_assoc, Int.units_mul_self, mul_one]

theorem summand_right_match
    (F : E [⋀^Fin (m + 1)]→L[𝕜] E [⋀^Fin (n + 1)]→L[𝕜] N'')
    (x : E) (w : Fin (m + 1) ⊕ Fin (n + 1) → E) (hw : w (Sum.inl 0) = x)
    (σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (n + 1)))
    (hσ : ∃ k, σ⁻¹ (Sum.inl 0) = Sum.inr k)
    (σ' : Equiv.Perm (Fin (m + 1) ⊕ Fin n))
    (hσ' : Quotient.mk'' σ' =
      shuffleRightRestrict ⟨Quotient.mk'' σ,
        shuffleRightRestrict_subtype_of_inv σ hσ⟩) :
    uncurrySum.summand F (Quotient.mk'' σ) w =
      -(uncurrySum.summand (curryFinRight F x) (Quotient.mk'' σ')
        (fun y => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
          (Sum.map id Fin.succ y)))) := by
  have h_coset : (Quotient.mk'' σ' :
      Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin n)) =
      Quotient.mk'' (shuffleRightRestrictRepresentative σ hσ) := by
    rw [hσ']
    change Quotient.mk'' (shuffleRightRestrictRepresentative (Quotient.out (Quotient.mk'' σ)) _) =
      Quotient.mk'' (shuffleRightRestrictRepresentative σ hσ)
    apply Quotient.sound'
    apply shuffleRightRestrictRepresentative_respects_leftRel
    rw [QuotientGroup.leftRel_apply]
    have h_eq : (Quotient.mk'' (Quotient.out (Quotient.mk'' σ)) :
      Equiv.Perm.ModSumCongr (Fin (m + 1)) (Fin (n + 1))) = Quotient.mk'' σ :=
      Quotient.out_eq _
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact' h_eq)
  rw [h_coset]
  set k := hσ.choose
  set hk := hσ.choose_spec
  set σ_can := shuffleRightRestrictRepresentative σ hσ
  have h_sign : Equiv.Perm.sign σ_can =
      -Equiv.Perm.sign σ * Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) k) := by
    change Equiv.Perm.sign (shuffleRightRestrictRepresentative σ hσ) = _
    unfold shuffleRightRestrictRepresentative
    rw [restrictComplementRight_sign _ (normalizeRight_fixes σ k hk)]
    unfold normalizeRight
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_swap (show (Sum.inl (0 : Fin (m + 1)) : Fin (m + 1) ⊕ Fin (n + 1)) ≠
        Sum.inr 0 from by simp)]
    simp
  set ν := normalizeRight σ k
  have hν_fix : ν (Sum.inr 0) = Sum.inr 0 := normalizeRight_fixes σ k hk
  have hσ_can_eq : σ_can = restrictComplementRight ν := rfl
  have hν_inl : ∀ a : Fin (m + 1),
      ν (Sum.inl a) =
        Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0) (σ (Sum.inl a)) := by
    intro a; rfl
  have hν_inr : ∀ b : Fin (n + 1),
      ν (Sum.inr b) =
        Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
          (σ (Sum.inr ((Equiv.swap (0 : Fin (n + 1)) k) b))) := by
    intro b; rfl
  have hw_R_inl : ∀ j : Fin (m + 1),
      w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inl j)))) =
      w (σ (Sum.inl j)) := by
    intro j
    rw [hσ_can_eq, restrictComplementRight_lift ν hν_fix (Sum.inl j)]
    change w (Equiv.swap _ _ (ν (Sum.inl j))) = _
    rw [hν_inl, Equiv.swap_apply_self]
  have hw_R_inr : ∀ j : Fin n,
      w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inr j)))) =
      w (σ (Sum.inr ((Equiv.swap (0 : Fin (n + 1)) k) j.succ))) := by
    intro j
    rw [hσ_can_eq, restrictComplementRight_lift ν hν_fix (Sum.inr j)]
    change w (Equiv.swap _ _ (ν (Sum.inr j.succ))) = _
    rw [hν_inr, Equiv.swap_apply_self]
  rw [uncurrySum_summand_eval, uncurrySum_summand_eval]
  have h_first_eq : (fun i => w (σ (Sum.inl i))) =
      (fun i => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inl i))))) := by
    funext i; rw [hw_R_inl]
  have h_second_eq : ((fun i => w (σ (Sum.inr i))) ∘ (Equiv.swap (0 : Fin (n + 1)) k)) =
      Fin.cons x (fun j => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inr j))))) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Fin.cons_zero]
      rw [show σ (Sum.inr k) = Sum.inl (0 : Fin (m + 1)) from ?_, hw]
      have := hk; rw [← Equiv.eq_symm_apply] at this; exact this.symm
    · intro j
      simp only [Function.comp_apply, Fin.cons_succ]
      rw [hw_R_inr]
  have h_alt : (F (fun i => w (σ (Sum.inl i))) :
      E [⋀^Fin (n + 1)]→L[𝕜] N'')
      ((fun i => w (σ (Sum.inr i))) ∘ (Equiv.swap (0 : Fin (n + 1)) k)) =
      Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) k) •
        (F (fun i => w (σ (Sum.inl i)))) (fun i => w (σ (Sum.inr i))) := by
    have := (F (fun i => w (σ (Sum.inl i)))).toAlternatingMap.map_perm
      (fun i => w (σ (Sum.inr i))) (Equiv.swap (0 : Fin (n + 1)) k)
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at this
    exact this
  change Equiv.Perm.sign σ • F _ _ = -(Equiv.Perm.sign σ_can • _)
  rw [show ((curryFinRight F x)
      (fun i => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inl i)))) :
        Fin (m + 1) → E) :
      E [⋀^Fin n]→L[𝕜] N'')
      (fun i => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inr i))))) =
    F (fun i => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inl i)))))
      (Fin.cons x (fun i => w (Equiv.swap (Sum.inl (0 : Fin (m + 1))) (Sum.inr 0)
        (Sum.map id Fin.succ (σ_can (Sum.inr i)))))) from rfl]
  rw [← h_first_eq, ← h_second_eq, h_alt, h_sign]
  rw [smul_smul]
  rw [show (-Equiv.Perm.sign σ * Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) k)) *
      Equiv.Perm.sign (Equiv.swap (0 : Fin (n + 1)) k) = -Equiv.Perm.sign σ from by
    rw [mul_assoc, Int.units_mul_self, mul_one]]
  rw [show (-Equiv.Perm.sign σ : ℤˣ) • (F (fun i => w (σ (Sum.inl i)))
      : E [⋀^Fin (n + 1)]→L[𝕜] N'') (fun i => w (σ (Sum.inr i))) =
    -(Equiv.Perm.sign σ • (F (fun i => w (σ (Sum.inl i))))
      (fun i => w (σ (Sum.inr i)))) from by
    rw [Units.neg_smul]]
  rw [neg_neg]

theorem curryFin_sum_smul_clm {κ : Type*} {p : ℕ}
    (s : Finset κ) (c : κ → 𝕜)
    (f : κ → E [⋀^Fin (p + 1)]→L[𝕜] F) :
    curryFin (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • curryFin (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    ext y v; simp [curryFin_apply]
  | insert _ _ hni ih =>
    rw [Finset.sum_insert hni, curryFin_add, curryFin_smul, ih, Finset.sum_insert hni]

theorem curryFin_sum_smul {κ : Type*} {p : ℕ}
    (s : Finset κ) (c : κ → 𝕜)
    (f : κ → E [⋀^Fin (p + 1)]→L[𝕜] F) (x : E) :
    curryFin (∑ i ∈ s, c i • f i) x = ∑ i ∈ s, c i • curryFin (f i) x := by
  have := congr_fun (congr_arg DFunLike.coe (curryFin_sum_smul_clm s c f)) x
  simpa only [_root_.sum_apply, _root_.smul_apply] using this

end curry
end ContinuousAlternatingMap
end
-- ====== end DifferentialGeometry/Tensor/Alternating/Curry.lean ======
