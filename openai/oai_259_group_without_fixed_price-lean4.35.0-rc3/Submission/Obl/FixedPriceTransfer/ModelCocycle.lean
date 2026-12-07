import Submission.Obl.FixedPriceTransfer.Cocycle
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.List.OfFn

namespace Submission.Obl.FixedPriceTransfer

open scoped RightCocycle

variable {V : Type*}

/-- The defining relator based at a source of a finite exact model. -/
def modelRelator (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) : FreeGroup V :=
  (List.ofFn (fun i : Fin 100 => FreeGroup.of (rightMove σ v (u i)))).prod

abbrev ModelGroup (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) :=
  PresentedGroup (Set.range (modelRelator u σ))

/-- The row as a list in the presented group. -/
def modelRow (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) : List (ModelGroup u σ) :=
  List.ofFn (fun i : Fin 100 => PresentedGroup.of (rightMove σ v (u i)))

theorem modelRow_prod (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) :
    (modelRow u σ v).prod = 1 := by
  have h := PresentedGroup.one_of_mem (rels := Set.range (modelRelator u σ))
    (Set.mem_range_self v)
  simpa only [modelRelator, modelRow, map_list_prod, List.map_ofFn, Function.comp_def,
    PresentedGroup.of] using h

/-- Ordered prefixes of a defining row, including the empty prefix. -/
def modelPrefix (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) (i : ℕ) : ModelGroup u σ :=
  ((modelRow u σ v).take i).prod

@[simp] theorem modelPrefix_zero (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) :
    modelPrefix u σ v 0 = 1 := by simp [modelPrefix]

theorem modelPrefix_succ (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) (i : Fin 100) :
    modelPrefix u σ v (i.val + 1) = modelPrefix u σ v i.val *
      PresentedGroup.of (rightMove σ v (u i)) := by
  unfold modelPrefix
  rw [List.prod_take_succ _ _ (by simpa only [modelRow, List.length_ofFn] using i.isLt)]
  simp only [modelRow, List.getElem_ofFn]

@[simp] theorem modelPrefix_full (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) :
    modelPrefix u σ v 100 = 1 := by
  unfold modelPrefix
  rw [← show (modelRow u σ v).length = 100 from List.length_ofFn,
    List.take_length]
  exact modelRow_prod u σ v

/-- Values of the cocycle on the alternative free basis `a,u₁,...,u₉₉`. -/
def modelBasisValue (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (i : Fin 100) (v : V) : ModelGroup u σ :=
  if i = 0 then PresentedGroup.of v else modelPrefix u σ v i.val

/-- The cocycle whose `a`-values are the generators of the presented group. -/
def modelCocycle (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) : RightCocycle σ (ModelGroup u σ) :=
  liftCocycle σ (modelBasisValue u σ)

@[simp] theorem modelCocycle_a (u : Fin 100 → FreeGroup (Fin 100))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) :
    modelCocycle u σ v (FreeGroup.of 0) = PresentedGroup.of v := by
  simp [modelCocycle, modelBasisValue]

theorem modelCocycle_u (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) (i : Fin 100) :
    modelCocycle u σ v (u i) = modelPrefix u σ v i.val := by
  by_cases hi : i = 0
  · subst i
    simp [hu]
  · have hui : u i = FreeGroup.of i := by simp [hu, hi]
    rw [hui]
    simp [modelCocycle, modelBasisValue, hi]

/-- The terminal word `w=u₉₉ a` contributes a complete defining row. -/
theorem modelCocycle_w (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) :
    modelCocycle u σ v (u 99 * FreeGroup.of 0) = 1 := by
  rw [RightCocycle.mul, modelCocycle_u u hu, modelCocycle_a]
  simpa using (modelPrefix_succ u σ v (99 : Fin 100)).symm.trans
    (modelPrefix_full u σ v)

/-- The recursive gap words have trivial cocycle value. -/
theorem modelCocycle_gap (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) (v : V) (i : Fin 99) :
    modelCocycle u σ v ((FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ) = 1 := by
  have h (z : V) : modelCocycle u σ z (u i.castSucc * FreeGroup.of 0) =
      modelCocycle u σ z (u i.succ) := by
    rw [RightCocycle.mul, modelCocycle_u u hu, modelCocycle_a,
      modelCocycle_u u hu]
    exact (modelPrefix_succ u σ z i.castSucc).symm
  simpa [mul_inv_rev] using
    (modelCocycle u σ).inv_mul_eq_one_of_eq h v

/-- The cocycle vanishes on the entire subgroup `J`, at every source. -/
theorem modelCocycle_J (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (J : Subgroup (FreeGroup (Fin 100)))
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))))
    (σ : FreeGroup (Fin 100) →* Equiv.Perm V) {j : FreeGroup (Fin 100)} (hj : j ∈ J)
    (v : V) : modelCocycle u σ v j = 1 := by
  have hle : J ≤ (modelCocycle u σ).trivialSubgroup := by
    rw [hJ, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => exact modelCocycle_w u hu σ
    | cast i =>
      intro v
      simpa only [Fin.lastCases_castSucc] using modelCocycle_gap u hu σ v i
  exact hle hj v

/-- Proposition 5.1's finite-model cocycle, in its unbundled form. -/
theorem modelCocycle_exists (u : Fin 100 → FreeGroup (Fin 100))
    (hu : u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i))
    (J : Subgroup (FreeGroup (Fin 100)))
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))))
    (n : ℕ) (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) :
    ∃ θ : Fin n → FreeGroup (Fin 100) → ModelGroup u σ,
      (∀ v, θ v 1 = 1) ∧
      (∀ v g h, θ v (g * h) = θ v g * θ (σ g⁻¹ v) h) ∧
      (∀ v, θ v (FreeGroup.of 0) = PresentedGroup.of v) ∧
      (∀ v (j : J), θ v j = 1) := by
  exact ⟨(modelCocycle u σ).toFun, (modelCocycle u σ).one,
    (modelCocycle u σ).mul, modelCocycle_a u σ,
    fun v j => modelCocycle_J u hu J hJ σ j.property v⟩

end Submission.Obl.FixedPriceTransfer
