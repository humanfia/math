import Submission.Obl.FixedPriceConstruction.Amalgam

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.FixedPriceConstruction

open Monoid

section General

variable {A C : Type*} [Group A] [Group C]

def factorHeight (J : Subgroup A) (f : A →* C) : (i : Bool) → Factor J i →* C
  | false => f
  | true => (f.comp J.subtype).comp (MonoidHom.fst J (Multiplicative ℤ))

/-- Every homomorphism on the left factor extends, sending the stable letter to one. -/
def extendHeight (J : Subgroup A) (f : A →* C) : Amalgam J →* C :=
  PushoutI.lift (factorHeight J f) (f.comp J.subtype) (by
    intro i
    cases i <;> ext j <;> rfl)

theorem extendHeight_iota (J : Subgroup A) (f : A →* C) (a : A) :
    extendHeight J f (iota J a) = f a := by
  exact PushoutI.lift_of (φ := factorMap J) (factorHeight J f) (f.comp J.subtype)
    (by intro i; cases i <;> ext j <;> rfl) (i := false) a

theorem extendHeight_stableLetter (J : Subgroup A) (f : A →* C) :
    extendHeight J f (stableLetter J) = 1 := by
  change extendHeight J f (PushoutI.of (φ := factorMap J) true _) = 1
  rw [extendHeight, PushoutI.lift_of]
  exact f.map_one

def factorExponent (J : Subgroup A) : (i : Bool) → Factor J i →* Multiplicative ℤ
  | false => 1
  | true => MonoidHom.snd J (Multiplicative ℤ)

/-- The exponent of the stable letter. -/
def stableExponent (J : Subgroup A) : Amalgam J →* Multiplicative ℤ :=
  PushoutI.lift (factorExponent J) 1 (by
    intro i
    cases i <;> ext j <;> rfl)

theorem stableExponent_stableLetter (J : Subgroup A) :
    stableExponent J (stableLetter J) = Multiplicative.ofAdd 1 :=
  PushoutI.lift_of _ _ _ _

theorem stableLetter_zpow_injective (J : Subgroup A) :
    Function.Injective (fun n : ℤ => stableLetter J ^ n) := by
  intro m n h
  have hh := congrArg (fun x => Multiplicative.toAdd (stableExponent J x)) h
  simpa [stableExponent_stableLetter] using hh

end General

abbrev Ambient := FreeGroup (Fin 100)

/-- The height in the free basis `a,u₁,...,u₉₉`. -/
def ambientHeight : Ambient →* Multiplicative ℤ :=
  FreeGroup.lift (fun i : Fin 100 => Multiplicative.ofAdd (if i = 0 then 1 else (i : ℤ)))

theorem ambientHeight_a : ambientHeight (FreeGroup.of 0) = Multiplicative.ofAdd 1 := by
  simp [ambientHeight]

theorem ambientHeight_u (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (i : Fin 100) :
    ambientHeight (u i) = Multiplicative.ofAdd (i : ℤ) := by
  subst u
  by_cases hi : i = 0
  · subst i
    simp
  · simp [hi, ambientHeight]

theorem ambientHeight_b (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (i : Fin 99) :
    ambientHeight ((FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ) = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [map_mul, map_inv, ambientHeight_a, ambientHeight_u u hu, toAdd_mul,
    toAdd_inv, toAdd_ofAdd, toAdd_one, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
    Nat.cast_one]
  omega

theorem ambientHeight_w (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) :
    ambientHeight (u 99 * FreeGroup.of 0) = Multiplicative.ofAdd 100 := by
  apply Multiplicative.toAdd.injective
  simp only [map_mul, ambientHeight_u u hu, ambientHeight_a, toAdd_mul, toAdd_ofAdd]
  rfl

theorem lastCases_range {α : Type*} {n : ℕ} (v : α) (f : Fin n → α) :
    Set.range (Fin.lastCases v f) = Set.insert v (Set.range f) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Or.inl Fin.lastCases_last
    · exact Or.inr ⟨j, (Fin.lastCases_castSucc (motive := fun _ => α)
        (last := v) (cast := f) j).symm⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, Fin.lastCases_last⟩
    · exact ⟨j.castSucc, Fin.lastCases_castSucc j⟩

/-- The displayed generator `w` belongs to the frozen subgroup. -/
theorem w_mem_subgroup (u : Fin 100 → Ambient) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    u 99 * FreeGroup.of 0 ∈ J := by
  rw [hJ]
  apply Subgroup.subset_closure
  exact ⟨Fin.last 99, Fin.lastCases_last⟩

theorem b_mem_subgroup (u : Fin 100 → Ambient) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))))
    (i : Fin 99) :
    (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ ∈ J := by
  rw [hJ]
  exact Subgroup.subset_closure ⟨i.castSucc, Fin.lastCases_castSucc i⟩

theorem a_subgroup_generate (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    Subgroup.closure (Set.insert (FreeGroup.of 0) (J : Set Ambient)) = ⊤ := by
  let C := Subgroup.closure (Set.insert (FreeGroup.of 0) (J : Set Ambient))
  have ha : FreeGroup.of 0 ∈ C := Subgroup.subset_closure (Set.mem_insert _ _)
  have hJC : J ≤ C := fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
  have huC (i : Fin 100) : u i ∈ C := by
    induction i using Fin.induction with
    | zero => simpa [hu] using C.one_mem
    | succ i ih =>
      have heq : u i.succ = u i.castSucc * FreeGroup.of 0 *
          ((FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ) := by
        simp [mul_assoc]
      rw [heq]
      exact C.mul_mem (C.mul_mem ih ha) (hJC (b_mem_subgroup u J hJ i))
  apply top_unique
  rw [← FreeGroup.closure_range_of (Fin 100)]
  apply (Subgroup.closure_le _).mpr
  rintro x ⟨i, rfl⟩
  change FreeGroup.of i ∈ C
  by_cases hi : i = 0
  · simpa only [hi] using ha
  · simpa only [hu, if_neg hi] using huC i

theorem a_rightFactor_generate (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    Subgroup.closure (Set.insert (iota J (FreeGroup.of 0))
      (rightFactor J : Set (Amalgam J))) = ⊤ := by
  let C := Subgroup.closure (Set.insert (iota J (FreeGroup.of 0))
    (rightFactor J : Set (Amalgam J)))
  have hB : rightFactor J ≤ C := fun x hx =>
    Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
  have hA : leftFactor J ≤ C := by
    rw [leftFactor, MonoidHom.range_eq_map, ← a_subgroup_generate u hu J hJ,
      MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro x ⟨y, hy, rfl⟩
    rcases hy with rfl | hy
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact hB ⟨(⟨y, hy⟩, 1), rightInclusion_pair_one J ⟨y, hy⟩⟩
  apply top_unique
  rw [← factors_generate J]
  exact (Subgroup.closure_le _).mpr (Set.union_subset hA hB)

theorem explicit_generators_generate (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    Subgroup.closure (Set.insert (iota J (FreeGroup.of 0))
      (Set.insert (stableLetter J) (Set.insert (iota J (u 99 * FreeGroup.of 0))
        (Set.range (fun i : Fin 99 =>
          iota J ((FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))))) = ⊤ := by
  let S := Set.insert (iota J (FreeGroup.of 0))
    (Set.insert (stableLetter J) (Set.insert (iota J (u 99 * FreeGroup.of 0))
      (Set.range (fun i : Fin 99 =>
        iota J ((FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))))
  let C := Subgroup.closure S
  have ha : iota J (FreeGroup.of 0) ∈ C := Subgroup.subset_closure (Or.inl rfl)
  have ht : stableLetter J ∈ C := Subgroup.subset_closure (Or.inr (Or.inl rfl))
  have hw : iota J (u 99 * FreeGroup.of 0) ∈ C :=
    Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
  have hb (i : Fin 99) :
      iota J ((FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ) ∈ C :=
    Subgroup.subset_closure (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))
  have hH : edgeGroup J ≤ C := by
    change J.map (iota J) ≤ C
    rw [congrArg (fun K : Subgroup Ambient => K.map (iota J)) hJ,
      MonoidHom.map_closure, lastCases_range]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | ⟨i, rfl⟩
    · exact hw
    · exact hb i
  have hB : rightFactor J ≤ C := by
    rw [rightFactor_eq_closure]
    exact (Subgroup.closure_le _).mpr (by rintro x (rfl | hx); exact ht; exact hH hx)
  apply top_unique
  rw [← a_rightFactor_generate u hu J hJ]
  exact (Subgroup.closure_le _).mpr (by rintro x (rfl | hx); exact ha; exact hB hx)

theorem subgroup_infinite (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    Infinite J := by
  let w : J := ⟨u 99 * FreeGroup.of 0, w_mem_subgroup u J hJ⟩
  apply Infinite.of_injective (fun n : ℕ => w ^ n)
  intro m n h
  have hh := congrArg (fun x : J => Multiplicative.toAdd (ambientHeight (x : Ambient))) h
  have hw : ambientHeight (w : Ambient) = Multiplicative.ofAdd 100 := ambientHeight_w u hu
  simp only [Subgroup.coe_pow, map_pow, hw, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hh
  exact_mod_cast (mul_right_cancel₀ (by decide : (100 : ℤ) ≠ 0) hh)

theorem edgeGroup_infinite (u : Fin 100 → Ambient)
    (hu : u = fun i => if i = 0 then 1 else FreeGroup.of i) (J : Subgroup Ambient)
    (hJ : J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0)
      (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)))) :
    Infinite (edgeGroup J) := by
  letI := subgroup_infinite u hu J hJ
  apply Infinite.of_injective (fun j : J =>
    (⟨iota J (j : Ambient), ⟨j, j.property, rfl⟩⟩ : edgeGroup J))
  intro j k h
  apply Subtype.ext
  exact iota_injective J (congrArg Subtype.val h)

end Submission.Obl.FixedPriceConstruction
