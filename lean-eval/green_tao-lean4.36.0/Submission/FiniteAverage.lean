import Mathlib

open scoped BigOperators

namespace Submission.FiniteAverage

noncomputable def typeAverage {α : Type*} [Fintype α] (_hα : 0 < Fintype.card α)
    (f : α → ℝ) : ℝ :=
  (Fintype.card α : ℝ)⁻¹ * ∑ x, f x

noncomputable def average {N : ℕ} (_hN : 0 < N) (f : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ x, f x

noncomputable def productAverage {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (f : Fin N → Fin M → ℝ) : ℝ :=
  average hN fun x => average hM fun y => f x y

noncomputable def zmodAverage {N : ℕ} (hN : 0 < N) (f : ZMod N → ℝ) : ℝ :=
  letI : NeZero N := ⟨hN.ne'⟩
  typeAverage Fintype.card_pos f

noncomputable def zmodProductAverage {N : ℕ} (hN : 0 < N)
    (f : ZMod N → ZMod N → ℝ) : ℝ :=
  zmodAverage hN fun x => zmodAverage hN fun y => f x y

noncomputable def configurationAverage {arity N : ℕ} (hN : 0 < N)
    (f : (Fin arity → ZMod N) → ℝ) : ℝ :=
  letI : NeZero N := ⟨hN.ne'⟩
  typeAverage Fintype.card_pos f

@[simp] lemma typeAverage_zero {α : Type*} [Fintype α] (hα : 0 < Fintype.card α) :
    typeAverage hα (fun _ : α => 0) = 0 := by
  simp [typeAverage]

@[simp] lemma typeAverage_const {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (c : ℝ) : typeAverage hα (fun _ : α => c) = c := by
  simp [typeAverage, hα.ne']

lemma typeAverage_nonneg {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ typeAverage hα f := by
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

lemma typeAverage_mono {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {f g : α → ℝ} (hfg : ∀ x, f x ≤ g x) : typeAverage hα f ≤ typeAverage hα g := by
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => hfg x) (by positivity)

lemma typeAverage_mul_sq_le {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (f g : α → ℝ) :
    typeAverage hα (fun value => f value * g value) ^ 2 ≤
      typeAverage hα (fun value => f value ^ 2) *
        typeAverage hα (fun value => g value ^ 2) := by
  calc
    typeAverage hα (fun value => f value * g value) ^ 2 =
        ((Fintype.card α : ℝ)⁻¹) ^ 2 *
          (∑ value, f value * g value) ^ 2 := by
      simp only [typeAverage]
      ring
    _ ≤ ((Fintype.card α : ℝ)⁻¹) ^ 2 *
        ((∑ value, f value ^ 2) * ∑ value, g value ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g) (sq_nonneg _)
    _ = typeAverage hα (fun value => f value ^ 2) *
        typeAverage hα (fun value => g value ^ 2) := by
      simp only [typeAverage]
      ring

lemma typeAverage_weighted_mul_sq_le {α : Type*} [Fintype α]
    (hα : 0 < Fintype.card α) (weight factor body : α → ℝ)
    (hWeight : ∀ value, 0 ≤ weight value)
    (hFactor : ∀ value, |factor value| ≤ weight value) :
    typeAverage hα (fun value => factor value * body value) ^ 2 ≤
      typeAverage hα weight *
        typeAverage hα (fun value => weight value * body value ^ 2) := by
  have hSum := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun value => factor value * body value)
    (f := weight) (g := fun value => weight value * body value ^ 2)
    (fun value _ => hWeight value)
    (fun value _ => mul_nonneg (hWeight value) (sq_nonneg _))
    (fun value _ => by
      have hFactorSq : factor value ^ 2 ≤ weight value ^ 2 := by
        rw [sq_le_sq]
        simpa [abs_of_nonneg (hWeight value)] using hFactor value
      calc
        (factor value * body value) ^ 2 =
            factor value ^ 2 * body value ^ 2 := by ring
        _ ≤ weight value ^ 2 * body value ^ 2 :=
          mul_le_mul_of_nonneg_right hFactorSq (sq_nonneg _)
        _ = weight value * (weight value * body value ^ 2) := by ring)
  calc
    typeAverage hα (fun value => factor value * body value) ^ 2 =
        ((Fintype.card α : ℝ)⁻¹) ^ 2 *
          (∑ value, factor value * body value) ^ 2 := by
      simp only [typeAverage]
      ring
    _ ≤ ((Fintype.card α : ℝ)⁻¹) ^ 2 *
        ((∑ value, weight value) *
          ∑ value, weight value * body value ^ 2) :=
      mul_le_mul_of_nonneg_left hSum (sq_nonneg _)
    _ = typeAverage hα weight *
        typeAverage hα (fun value => weight value * body value ^ 2) := by
      simp only [typeAverage]
      ring

lemma typeAverage_add {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (f g : α → ℝ) :
    typeAverage hα (fun x => f x + g x) = typeAverage hα f + typeAverage hα g := by
  simp [typeAverage, Finset.sum_add_distrib, mul_add]

lemma typeAverage_sub {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (f g : α → ℝ) :
    typeAverage hα (fun x => f x - g x) = typeAverage hα f - typeAverage hα g := by
  simp [typeAverage, Finset.sum_sub_distrib, mul_sub]

lemma typeAverage_smul {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (c : ℝ) (f : α → ℝ) :
    typeAverage hα (fun x => c * f x) = c * typeAverage hα f := by
  rw [typeAverage, typeAverage, ← Finset.mul_sum]
  ring

lemma typeAverage_equiv {α β : Type*} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β) (equiv : α ≃ β)
    (f : β → ℝ) :
    typeAverage hα (fun x => f (equiv x)) = typeAverage hβ f := by
  simp only [typeAverage]
  rw [Fintype.card_congr equiv, equiv.sum_comp]

lemma typeAverage_product {α β : Type*} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β) (f : α → β → ℝ) :
    typeAverage (by simpa using Nat.mul_pos hα hβ) (fun point : α × β => f point.1 point.2) =
      typeAverage hα fun first => typeAverage hβ fun second => f first second := by
  simp only [typeAverage, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  rw [← Finset.mul_sum]
  field_simp

lemma configurationAverage_equiv {firstArity secondArity N : ℕ} (hN : 0 < N)
    (equiv : (Fin firstArity → ZMod N) ≃ (Fin secondArity → ZMod N))
    (f : (Fin secondArity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => f (equiv point)) = configurationAverage hN f := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_equiv Fintype.card_pos Fintype.card_pos equiv f

lemma configurationAverage_translate {arity N : ℕ} (hN : 0 < N)
    (shift : Fin arity → ZMod N) (f : (Fin arity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => f fun index => point index + shift index) =
      configurationAverage hN f := by
  let translate : (Fin arity → ZMod N) ≃ (Fin arity → ZMod N) := {
    toFun := fun point index => point index + shift index
    invFun := fun point index => point index - shift index
    left_inv := fun point => by funext index; exact add_sub_cancel_right _ _
    right_inv := fun point => by funext index; exact sub_add_cancel _ _ }
  exact configurationAverage_equiv hN translate f

lemma configurationAverage_nonzero_scale {arity N : ℕ} [Fact N.Prime] (hN : 0 < N)
    (scalar : ZMod N) (hScalar : scalar ≠ 0) (f : (Fin arity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => f fun index => scalar * point index) =
      configurationAverage hN f := by
  let scale : (Fin arity → ZMod N) ≃ (Fin arity → ZMod N) := {
    toFun := fun point index => scalar * point index
    invFun := fun point index => scalar⁻¹ * point index
    left_inv := fun point => by funext index; simp [hScalar]
    right_inv := fun point => by funext index; simp [hScalar] }
  exact configurationAverage_equiv hN scale f

lemma configurationAverage_add {arity N : ℕ} (hN : 0 < N)
    (f g : (Fin arity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => f point + g point) =
      configurationAverage hN f + configurationAverage hN g := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_add Fintype.card_pos f g

lemma configurationAverage_sub {arity N : ℕ} (hN : 0 < N)
    (f g : (Fin arity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => f point - g point) =
      configurationAverage hN f - configurationAverage hN g := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_sub Fintype.card_pos f g

lemma configurationAverage_mono {arity N : ℕ} (hN : 0 < N)
    {f g : (Fin arity → ZMod N) → ℝ} (hfg : ∀ point, f point ≤ g point) :
    configurationAverage hN f ≤ configurationAverage hN g := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_mono Fintype.card_pos hfg

@[simp] lemma configurationAverage_const {arity N : ℕ} (hN : 0 < N) (c : ℝ) :
    configurationAverage (arity := arity) hN (fun _ => c) = c := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_const Fintype.card_pos c

lemma configurationAverage_nonneg {arity N : ℕ} (hN : 0 < N)
    {f : (Fin arity → ZMod N) → ℝ} (hf : ∀ point, 0 ≤ f point) :
    0 ≤ configurationAverage hN f := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_nonneg Fintype.card_pos hf

lemma configurationAverage_smul {arity N : ℕ} (hN : 0 < N) (c : ℝ)
    (f : (Fin arity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => c * f point) = c * configurationAverage hN f := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_smul Fintype.card_pos c f

lemma configurationAverage_mul_sq_le {arity N : ℕ} (hN : 0 < N)
    (f g : (Fin arity → ZMod N) → ℝ) :
    configurationAverage hN (fun point => f point * g point) ^ 2 ≤
      configurationAverage hN (fun point => f point ^ 2) *
        configurationAverage hN (fun point => g point ^ 2) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_mul_sq_le Fintype.card_pos f g

lemma configurationAverage_fubini {arity N : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] (hN : 0 < N) (hα : 0 < Fintype.card α)
    (hβ : 0 < Fintype.card β)
    (equiv : (Fin arity → ZMod N) ≃ α × β) (f : α → β → ℝ) :
    configurationAverage hN (fun point => f (equiv point).1 (equiv point).2) =
      typeAverage hα fun first => typeAverage hβ fun second => f first second := by
  letI : NeZero N := ⟨hN.ne'⟩
  let hProduct : 0 < Fintype.card (α × β) := by
    simpa only [Fintype.card_prod] using Nat.mul_pos hα hβ
  calc
    configurationAverage hN (fun point => f (equiv point).1 (equiv point).2) =
        typeAverage hProduct (fun point : α × β => f point.1 point.2) := by
          simpa only [configurationAverage] using
            typeAverage_equiv Fintype.card_pos hProduct equiv
              (fun point : α × β => f point.1 point.2)
    _ = typeAverage hα fun first => typeAverage hβ fun second => f first second :=
      typeAverage_product hα hβ f

lemma configurationAverage_fubini_mul {arity N : ℕ} {α β : Type*}
    [Fintype α] [Fintype β] (hN : 0 < N) (hα : 0 < Fintype.card α)
    (hβ : 0 < Fintype.card β)
    (equiv : (Fin arity → ZMod N) ≃ α × β)
    (factor : α → ℝ) (body : α → β → ℝ) :
    configurationAverage hN
        (fun point => factor (equiv point).1 * body (equiv point).1 (equiv point).2) =
      typeAverage hα (fun first => factor first * typeAverage hβ (body first)) := by
  rw [configurationAverage_fubini hN hα hβ equiv
    (fun first second => factor first * body first second)]
  apply congrArg (typeAverage hα)
  funext first
  rw [← typeAverage_smul]

lemma typeAverage_independentProduct {α β : Type*} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (f : α → ℝ) (g : β → ℝ) :
    typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hα hβ)
        (fun point : α × β => f point.1 * g point.2) =
      typeAverage hα f * typeAverage hβ g := by
  let hProduct : 0 < Fintype.card (α × β) := by
    simpa only [Fintype.card_prod] using Nat.mul_pos hα hβ
  change typeAverage hProduct (fun point : α × β => f point.1 * g point.2) = _
  calc
    typeAverage hProduct (fun point : α × β => f point.1 * g point.2) =
        typeAverage hα (fun first => typeAverage hβ (fun second => f first * g second)) :=
      by simpa only [] using (typeAverage_product hα hβ
        (fun first second => f first * g second))
    _ = typeAverage hα (fun first => f first * typeAverage hβ g) := by
      congr 1
      funext first
      rw [← typeAverage_smul]
    _ = typeAverage hα f * typeAverage hβ g := by
      rw [show (fun first => f first * typeAverage hβ g) =
          (fun first => typeAverage hβ g * f first) by
        funext first
        ring, typeAverage_smul]
      ring

lemma typeAverage_sq_eq_independentPair {α : Type*} [Fintype α]
    (hα : 0 < Fintype.card α) (f : α → ℝ) :
    typeAverage hα f ^ 2 =
      typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hα hα)
        (fun point : α × α => f point.1 * f point.2) := by
  rw [typeAverage_independentProduct hα hα]
  ring

theorem typeAverage_fiber_cauchy {α β : Type*} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (weight : α → ℝ) (body : α → β → ℝ) :
    typeAverage hα (fun first => weight first * typeAverage hβ (body first)) ^ 2 ≤
      typeAverage hα (fun first => weight first ^ 2) *
        typeAverage hα (fun first =>
          typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hβ hβ)
            (fun pair : β × β => body first pair.1 * body first pair.2)) := by
  calc
    typeAverage hα (fun first => weight first * typeAverage hβ (body first)) ^ 2 ≤
        typeAverage hα (fun first => weight first ^ 2) *
          typeAverage hα (fun first => typeAverage hβ (body first) ^ 2) :=
      typeAverage_mul_sq_le hα weight (fun first => typeAverage hβ (body first))
    _ = typeAverage hα (fun first => weight first ^ 2) *
        typeAverage hα (fun first =>
          typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hβ hβ)
            (fun pair : β × β => body first pair.1 * body first pair.2)) := by
      congr 1
      apply congrArg (typeAverage hα)
      funext first
      exact typeAverage_sq_eq_independentPair hβ (body first)

theorem typeAverage_weighted_fiber_cauchy {α β : Type*} [Fintype α] [Fintype β]
    (hα : 0 < Fintype.card α) (hβ : 0 < Fintype.card β)
    (weight factor : α → ℝ) (body : α → β → ℝ)
    (hWeight : ∀ value, 0 ≤ weight value)
    (hFactor : ∀ value, |factor value| ≤ weight value) :
    typeAverage hα (fun first => factor first * typeAverage hβ (body first)) ^ 2 ≤
      typeAverage hα weight *
        typeAverage hα (fun first => weight first *
          typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hβ hβ)
            (fun pair : β × β => body first pair.1 * body first pair.2)) := by
  calc
    typeAverage hα (fun first => factor first * typeAverage hβ (body first)) ^ 2 ≤
        typeAverage hα weight *
          typeAverage hα (fun first => weight first * typeAverage hβ (body first) ^ 2) :=
      typeAverage_weighted_mul_sq_le hα weight factor
        (fun first => typeAverage hβ (body first)) hWeight hFactor
    _ = typeAverage hα weight *
        typeAverage hα (fun first => weight first *
          typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hβ hβ)
            (fun pair : β × β => body first pair.1 * body first pair.2)) := by
      congr 1
      apply congrArg (typeAverage hα)
      funext first
      rw [typeAverage_sq_eq_independentPair hβ]

theorem zmodAverage_fiber_cauchy {N : ℕ} (hN : 0 < N) {β : Type*} [Fintype β]
    (hβ : 0 < Fintype.card β) (weight : ZMod N → ℝ)
    (body : ZMod N → β → ℝ) :
    zmodAverage hN (fun first => weight first * typeAverage hβ (body first)) ^ 2 ≤
      zmodAverage hN (fun first => weight first ^ 2) *
        zmodAverage hN (fun first =>
          typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hβ hβ)
            (fun pair : β × β => body first pair.1 * body first pair.2)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_fiber_cauchy Fintype.card_pos hβ weight body

theorem zmodAverage_weighted_fiber_cauchy {N : ℕ} (hN : 0 < N)
    {β : Type*} [Fintype β] (hβ : 0 < Fintype.card β)
    (weight factor : ZMod N → ℝ) (body : ZMod N → β → ℝ)
    (hWeight : ∀ value, 0 ≤ weight value)
    (hFactor : ∀ value, |factor value| ≤ weight value) :
    zmodAverage hN (fun first => factor first * typeAverage hβ (body first)) ^ 2 ≤
      zmodAverage hN weight *
        zmodAverage hN (fun first => weight first *
          typeAverage (by simpa only [Fintype.card_prod] using Nat.mul_pos hβ hβ)
            (fun pair : β × β => body first pair.1 * body first pair.2)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_weighted_fiber_cauchy Fintype.card_pos hβ weight factor body
    hWeight hFactor

lemma configurationAverage_succ_fubini {arity N : ℕ} (hN : 0 < N)
    (f : (Fin (arity + 1) → ZMod N) → ℝ) :
    configurationAverage hN f =
      zmodAverage hN fun first =>
        configurationAverage hN fun remaining => f (Fin.cons first remaining) := by
  letI : NeZero N := ⟨hN.ne'⟩
  let equivalence : (Fin (arity + 1) → ZMod N) ≃
      ZMod N × (Fin arity → ZMod N) := (Fin.consEquiv fun _ => ZMod N).symm
  have hFubini := configurationAverage_fubini hN
    (α := ZMod N) (β := Fin arity → ZMod N)
    Fintype.card_pos Fintype.card_pos equivalence
    (fun first remaining => f (Fin.cons first remaining))
  simpa [equivalence, zmodAverage, configurationAverage] using hFubini

@[simp] lemma average_zero {N : ℕ} (hN : 0 < N) :
    average hN (fun _ : Fin N => 0) = 0 := by
  simp [average]

@[simp] lemma average_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    average hN (fun _ : Fin N => c) = c := by
  simp [average, hN.ne']

lemma average_nonneg {N : ℕ} {f : Fin N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ hN : 0 < N, 0 ≤ average hN f := by
  intro hN
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => hf x)

lemma average_mono {N : ℕ} {f g : Fin N → ℝ} (hfg : ∀ x, f x ≤ g x) :
    ∀ hN : 0 < N, average hN f ≤ average hN g := by
  intro hN
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => hfg x) (by positivity)

lemma average_add {N : ℕ} (hN : 0 < N) (f g : Fin N → ℝ) :
    average hN (fun x => f x + g x) = average hN f + average hN g := by
  simp [average, Finset.sum_add_distrib, mul_add]

lemma average_sub {N : ℕ} (hN : 0 < N) (f g : Fin N → ℝ) :
    average hN (fun x => f x - g x) = average hN f - average hN g := by
  simp [average, Finset.sum_sub_distrib, mul_sub]

lemma average_smul {N : ℕ} (hN : 0 < N) (c : ℝ) (f : Fin N → ℝ) :
    average hN (fun x => c * f x) = c * average hN f := by
  rw [average, average, ← Finset.mul_sum]
  ring

@[simp] lemma productAverage_eq_iterated {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    (f : Fin N → Fin M → ℝ) :
    productAverage hN hM f = average hN fun x => average hM fun y => f x y := rfl

@[simp] lemma productAverage_const {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (c : ℝ) :
    productAverage hN hM (fun _ : Fin N => fun _ : Fin M => c) = c := by
  simp [productAverage, average_const]

lemma productAverage_nonneg {N M : ℕ} {f : Fin N → Fin M → ℝ}
    (hN : 0 < N) (hM : 0 < M) (hf : ∀ x y, 0 ≤ f x y) :
    0 ≤ productAverage hN hM f := by
  exact average_nonneg (fun x => average_nonneg (fun y => hf x y) hM) hN

lemma productAverage_mono {N M : ℕ} {f g : Fin N → Fin M → ℝ}
    (hN : 0 < N) (hM : 0 < M) (hfg : ∀ x y, f x y ≤ g x y) :
    productAverage hN hM f ≤ productAverage hN hM g := by
  exact average_mono (fun x => average_mono (fun y => hfg x y) hM) hN

@[simp] lemma zmodAverage_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    zmodAverage hN (fun _ => c) = c := by
  simp [zmodAverage, typeAverage_const]

lemma zmodAverage_nonneg {N : ℕ} (hN : 0 < N) {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ zmodAverage hN f := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_nonneg Fintype.card_pos hf

lemma zmodAverage_mono {N : ℕ} (hN : 0 < N) {f g : ZMod N → ℝ}
    (hfg : ∀ x, f x ≤ g x) : zmodAverage hN f ≤ zmodAverage hN g := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_mono Fintype.card_pos hfg

lemma zmodAverage_add {N : ℕ} (hN : 0 < N) (f g : ZMod N → ℝ) :
    zmodAverage hN (fun x => f x + g x) = zmodAverage hN f + zmodAverage hN g := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_add Fintype.card_pos f g

lemma zmodAverage_sub {N : ℕ} (hN : 0 < N) (f g : ZMod N → ℝ) :
    zmodAverage hN (fun x => f x - g x) = zmodAverage hN f - zmodAverage hN g := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_sub Fintype.card_pos f g

lemma zmodAverage_smul {N : ℕ} (hN : 0 < N) (c : ℝ) (f : ZMod N → ℝ) :
    zmodAverage hN (fun x => c * f x) = c * zmodAverage hN f := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_smul Fintype.card_pos c f

lemma zmodAverage_equiv {N : ℕ} (hN : 0 < N) (equiv : ZMod N ≃ ZMod N)
    (f : ZMod N → ℝ) :
    zmodAverage hN (fun x => f (equiv x)) = zmodAverage hN f := by
  letI : NeZero N := ⟨hN.ne'⟩
  exact typeAverage_equiv Fintype.card_pos Fintype.card_pos equiv f

lemma zmodAverage_translate {N : ℕ} (hN : 0 < N) (shift : ZMod N)
    (f : ZMod N → ℝ) :
    zmodAverage hN (fun x => f (x + shift)) = zmodAverage hN f := by
  let translate : ZMod N ≃ ZMod N := {
    toFun := fun x => x + shift
    invFun := fun x => x - shift
    left_inv := fun x => add_sub_cancel_right x shift
    right_inv := fun x => sub_add_cancel x shift }
  exact zmodAverage_equiv hN translate f

lemma zmodAverage_nonzero_scale {N : ℕ} [Fact N.Prime] (hN : 0 < N)
    (scalar : ZMod N) (hScalar : scalar ≠ 0) (f : ZMod N → ℝ) :
    zmodAverage hN (fun x => f (scalar * x)) = zmodAverage hN f := by
  let scale : ZMod N ≃ ZMod N := {
    toFun := fun x => scalar * x
    invFun := fun x => scalar⁻¹ * x
    left_inv := fun x => by simp [hScalar]
    right_inv := fun x => by simp [hScalar] }
  exact zmodAverage_equiv hN scale f

@[simp] lemma zmodProductAverage_eq_iterated {N : ℕ} (hN : 0 < N)
    (f : ZMod N → ZMod N → ℝ) :
    zmodProductAverage hN f = zmodAverage hN fun x => zmodAverage hN fun y => f x y := rfl

end Submission.FiniteAverage
