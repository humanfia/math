/-
Copyright (c) 2026 Boris Alexeev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Boris Alexeev
-/
import Mathlib

/-!
# Total-chain coordinates and column filtrations for first-quadrant module bicomplexes

Adapted from: lean-pool:HopfProblem

The generic cycle-class API adapts the private ModuleHomology API in
LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris.lean. The total-coordinate,
finite-diagonal reconstruction, differential and column-filtration development
was written here for the bicomplex finite-generation and collapse arguments.
-/

namespace Submission.Lib.HS304BicomplexChains

open CategoryTheory Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {R : Type} [CommRing R]

abbrev Bicomplex :=
  HomologicalComplex₂ (ModuleCat.{0} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

abbrev total (K : Bicomplex (R := R)) := K.total (ComplexShape.down ℕ)

abbrev columnHomology (K : Bicomplex (R := R)) (q : ℕ) :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj K

abbrev secondPage (K : Bicomplex (R := R)) (p q : ℕ) :=
  (columnHomology K q).homology p

/- The elementary cycle-class API below is adapted from the private
`SingularMayerVietoris.ModuleHomology` declarations in
LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris.lean (lines 2179--2289),
generalized from integers to the coefficient ring R. -/

abbrev Cycle (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :=
  LinearMap.ker (K.d n ((ComplexShape.down ℕ).next n)).hom

lemma cycle_condition (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (z : Cycle K n) :
    (K.d n (n - 1)).hom z.val = 0 := by
  have hn : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
  rw [← hn]
  exact z.property

def mkCycle (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (z : K.X n) (hz : (K.d n (n - 1)).hom z = 0) : Cycle K n :=
  ⟨z, by
    change (K.d n ((ComplexShape.down ℕ).next n)).hom z = 0
    have hn : (ComplexShape.down ℕ).next n = n - 1 := by cases n <;> simp
    rwa [hn]⟩

def shortCycleClass (S : ShortComplex (ModuleCat.{0} R)) :
    S.g.hom.ker →ₗ[R] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp S.moduleCatToCycles.range.mkQ

lemma shortCycleClass_surjective (S : ShortComplex (ModuleCat.{0} R)) :
    Function.Surjective (shortCycleClass S) :=
  ((ModuleCat.epi_iff_surjective S.moduleCatHomologyIso.inv).mp inferInstance).comp
    S.moduleCatToCycles.range.mkQ_surjective

lemma shortCycleClass_eq_zero_iff (S : ShortComplex (ModuleCat.{0} R))
    (z : S.g.hom.ker) :
    shortCycleClass S z = 0 ↔ ∃ b : S.X₁, S.f.hom b = z.val := by
  have hinj : Function.Injective S.moduleCatHomologyIso.inv :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  constructor
  · intro hz
    have hq : S.moduleCatToCycles.range.mkQ z = 0 :=
      hinj (hz.trans S.moduleCatHomologyIso.inv.hom.map_zero.symm)
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    exact ⟨b, congrArg Subtype.val hb⟩
  · rintro ⟨b, hb⟩
    have hz : z ∈ S.moduleCatToCycles.range := ⟨b, Subtype.ext hb⟩
    have hq := (Submodule.Quotient.mk_eq_zero _).mpr hz
    exact (congrArg S.moduleCatHomologyIso.inv.hom hq).trans
      S.moduleCatHomologyIso.inv.hom.map_zero

def cycleClass (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Cycle K n →ₗ[R] K.homology n := shortCycleClass (K.sc n)

lemma cycleClass_surjective (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    Function.Surjective (cycleClass K n) := shortCycleClass_surjective (K.sc n)

lemma cycleClass_eq_zero_iff (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (z : Cycle K n) :
    cycleClass K n z = 0 ↔ ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = z.val := by
  refine (shortCycleClass_eq_zero_iff (K.sc n) z).trans ?_
  change (∃ b : K.X ((ComplexShape.down ℕ).prev n),
    (K.d ((ComplexShape.down ℕ).prev n) n).hom b = z.val) ↔ _
  rw [ChainComplex.prev]

lemma cycleClass_eq_iff (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)
    (z w : Cycle K n) : cycleClass K n z = cycleClass K n w ↔
      ∃ b : K.X (n + 1), (K.d (n + 1) n).hom b = z.val - w.val := by
  simpa only [map_sub, sub_eq_zero, Submodule.coe_sub] using
    cycleClass_eq_zero_iff K n (z - w)

def boundaryCycle (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (b : K.X (n + 1)) :
    Cycle K n :=
  mkCycle K n ((K.d (n + 1) n).hom b)
    (congrArg (fun f : K.X (n + 1) ⟶ K.X (n - 1) => f.hom b)
      (K.d_comp_d (n + 1) n (n - 1)))

def mapCycles {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (n : ℕ) :
    Cycle K n →ₗ[R] Cycle L n :=
  ((K.sc n).moduleCatCyclesIso.inv ≫
    ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) ≫
    (L.sc n).moduleCatCyclesIso.hom).hom

lemma mapCycles_val {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L) (n : ℕ)
    (z : Cycle K n) : (mapCycles f n z).val = (f.f n).hom z.val := by
  have hcat :
      (K.sc n).moduleCatCyclesIso.inv ≫
        ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) ≫
        (L.sc n).moduleCatCyclesIso.hom ≫ (L.sc n).moduleCatLeftHomologyData.i =
      (K.sc n).moduleCatLeftHomologyData.i ≫
        ((HomologicalComplex.shortComplexFunctor _ _ n).map f).τ₂ := by
    rw [(L.sc n).moduleCatCyclesIso_hom_i, ShortComplex.cyclesMap_i,
      (K.sc n).moduleCatCyclesIso_inv_iCycles_assoc]
  exact congrArg (fun g => g.hom z) hcat

lemma homologyMap_cycleClass {K L : ChainComplex (ModuleCat.{0} R) ℕ} (f : K ⟶ L)
    (n : ℕ) (z : Cycle K n) :
    (HomologicalComplex.homologyMap f n).hom (cycleClass K n z) =
      cycleClass L n (mapCycles f n z) := by
  have hcat :
      (K.sc n).moduleCatLeftHomologyData.π ≫ (K.sc n).moduleCatHomologyIso.inv ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) =
      ((K.sc n).moduleCatCyclesIso.inv ≫
        ShortComplex.cyclesMap ((HomologicalComplex.shortComplexFunctor _ _ n).map f) ≫
        (L.sc n).moduleCatCyclesIso.hom) ≫
        (L.sc n).moduleCatLeftHomologyData.π ≫ (L.sc n).moduleCatHomologyIso.inv := by
    simp only [Category.assoc, ← (K.sc n).moduleCatCyclesIso_inv_π_assoc,
      ← (L.sc n).moduleCatCyclesIso_inv_π, Iso.hom_inv_id_assoc]
    rw [ShortComplex.homologyπ_naturality]
  exact congrArg (fun g => g.hom z) hcat

/-- Projection from the total complex to a particular summand. It is defined
also away from the total-degree diagonal, where it is zero. -/
def coordinate (K : Bicomplex (R := R)) (n p q : ℕ) :
    (total K).X n →ₗ[R] (K.X p).X q :=
  (K.totalDesc (c₁₂ := ComplexShape.down ℕ) (i₁₂ := n) (fun i j _ =>
    if h : i = p ∧ j = q then eqToHom (by rcases h with ⟨rfl, rfl⟩; rfl) else 0)).hom

lemma coordinate_inclusion (K : Bicomplex (R := R)) (n i j : ℕ) (hij : i + j = n)
    (a : (K.X i).X j) :
    coordinate K n i j ((K.ιTotal (ComplexShape.down ℕ) i j n hij).hom a) = a := by
  change ((K.ιTotal (ComplexShape.down ℕ) i j n hij ≫
    K.totalDesc (fun i' j' _ => if h : i' = i ∧ j' = j then
      eqToHom (by rcases h with ⟨rfl, rfl⟩; rfl) else 0)).hom a) = a
  rw [K.ι_totalDesc]
  simp

lemma coordinate_inclusion_ne (K : Bicomplex (R := R)) (n i j p q : ℕ)
    (hij : i + j = n) (hne : ¬(i = p ∧ j = q)) (a : (K.X i).X j) :
    coordinate K n p q ((K.ιTotal (ComplexShape.down ℕ) i j n hij).hom a) = 0 := by
  change ((K.ιTotal (ComplexShape.down ℕ) i j n hij ≫
    K.totalDesc (fun i' j' _ => if h : i' = p ∧ j' = q then
      eqToHom (by rcases h with ⟨rfl, rfl⟩; rfl) else 0)).hom a) = 0
  rw [K.ι_totalDesc]
  simp [hne]

abbrev Diagonal (n : ℕ) := {ij : ℕ × ℕ // ij.1 + ij.2 = n}

def diagonalEquivFin (n : ℕ) : Diagonal n ≃ Fin (n + 1) where
  toFun a := ⟨a.val.1, by have := a.property; omega⟩
  invFun i := ⟨(i.val, n - i.val), by have := i.isLt; omega⟩
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have := a.property; dsimp; omega
  right_inv i := by apply Fin.ext; rfl

local instance diagonalFintype (n : ℕ) : Fintype (Diagonal n) :=
  Fintype.ofEquiv (Fin (n + 1)) (diagonalEquivFin n).symm

def totalReconstruction (K : Bicomplex (R := R)) (n : ℕ) :
    (total K).X n →ₗ[R] (total K).X n :=
  ∑ a : Diagonal n,
    (K.ιTotal (ComplexShape.down ℕ) a.val.1 a.val.2 n a.property).hom.comp
      (coordinate K n a.val.1 a.val.2)


lemma totalReconstruction_eq_id (K : Bicomplex (R := R)) (n : ℕ) :
    totalReconstruction K n = LinearMap.id := by
  have hcat : ModuleCat.ofHom (totalReconstruction K n) = 𝟙 ((total K).X n) := by
    apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℕ)
    intro i j hij
    apply ModuleCat.hom_ext
    ext z
    change totalReconstruction K n
      ((K.ιTotal (ComplexShape.down ℕ) i j n hij).hom z) =
        (K.ιTotal (ComplexShape.down ℕ) i j n hij).hom z
    simp only [totalReconstruction, LinearMap.sum_apply, LinearMap.comp_apply]
    let a : Diagonal n := ⟨(i, j), hij⟩
    rw [Finset.sum_eq_single a]
    · dsimp [a]
      rw [coordinate_inclusion]
    · intro b hb hba
      have hne : ¬ (i = b.val.1 ∧ j = b.val.2) := by
        intro h
        apply hba
        apply Subtype.ext
        exact (Prod.ext h.1 h.2).symm
      rw [coordinate_inclusion_ne K n i j b.val.1 b.val.2 hij hne, map_zero]
    · intro ha
      exact (ha (Finset.mem_univ a)).elim
  exact congrArg ModuleCat.Hom.hom hcat

lemma coordinate_ext (K : Bicomplex (R := R)) (n : ℕ) {a b : (total K).X n}
    (h : ∀ p q : ℕ, coordinate K n p q a = coordinate K n p q b) : a = b := by
  have hh := congrArg (fun f : (total K).X n →ₗ[R] (total K).X n => f a - f b)
    (totalReconstruction_eq_id K n)
  apply sub_eq_zero.mp
  simpa [totalReconstruction, h] using hh.symm

lemma coordinate_eq_zero_of_degree (K : Bicomplex (R := R)) (n p q : ℕ)
    (hne : p + q ≠ n) : coordinate K n p q = 0 := by
  apply ModuleCat.hom_ext_iff.mp
  apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℕ)
  intro i j hij
  apply ModuleCat.hom_ext
  ext z
  change coordinate K n p q ((K.ιTotal (ComplexShape.down ℕ) i j n hij).hom z) = 0
  apply coordinate_inclusion_ne
  rintro ⟨rfl, rfl⟩
  exact hne hij

lemma total_d_inclusion_succ_succ (K : Bicomplex (R := R)) (i j n : ℕ)
    (h : (i + 1) + (j + 1) = n + 1) :
    K.ιTotal (ComplexShape.down ℕ) (i + 1) (j + 1) (n + 1) h ≫
        (total K).d (n + 1) n =
      (K.d (i + 1) i).f (j + 1) ≫
        K.ιTotal (ComplexShape.down ℕ) i (j + 1) n (by dsimp [ComplexShape.π]; omega) +
      ((-1 : ℤˣ) ^ (i + 1)) • ((K.X (i + 1)).d (j + 1) j ≫
        K.ιTotal (ComplexShape.down ℕ) (i + 1) j n (by dsimp [ComplexShape.π]; omega)) := by
  change _ ≫ (K.D₁ _ _ _ + K.D₂ _ _ _) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)
      (j + 1) n (by dsimp [ComplexShape.π]; omega),
    K.d₂_eq (ComplexShape.down ℕ) (i + 1)
      (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl) n (by dsimp [ComplexShape.π]; omega)]
  change (1 : ℤˣ) • _ + ((-1 : ℤˣ) ^ (i + 1)) • _ = _
  rw [one_smul]

lemma total_d_inclusion_zero_succ (K : Bicomplex (R := R)) (j n : ℕ)
    (h : 0 + (j + 1) = n + 1) :
    K.ιTotal (ComplexShape.down ℕ) 0 (j + 1) (n + 1) h ≫
        (total K).d (n + 1) n =
      (K.X 0).d (j + 1) j ≫ K.ιTotal (ComplexShape.down ℕ) 0 j n (by dsimp [ComplexShape.π]; omega) := by
  change _ ≫ (K.D₁ _ _ _ + K.D₂ _ _ _) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₁_eq_zero (ComplexShape.down ℕ) 0 (j + 1) n (by simp),
    K.d₂_eq (ComplexShape.down ℕ) 0
      (show (ComplexShape.down ℕ).Rel (j + 1) j from rfl) n (by dsimp [ComplexShape.π]; omega)]
  change 0 + (1 : ℤˣ) • _ = _
  simp

lemma total_d_inclusion_succ_zero (K : Bicomplex (R := R)) (i n : ℕ)
    (h : (i + 1) + 0 = n + 1) :
    K.ιTotal (ComplexShape.down ℕ) (i + 1) 0 (n + 1) h ≫
        (total K).d (n + 1) n =
      (K.d (i + 1) i).f 0 ≫ K.ιTotal (ComplexShape.down ℕ) i 0 n (by dsimp [ComplexShape.π]; omega) := by
  change _ ≫ (K.D₁ _ _ _ + K.D₂ _ _ _) = _
  rw [Preadditive.comp_add, K.ι_D₁, K.ι_D₂,
    K.d₂_eq_zero (ComplexShape.down ℕ) (i + 1) 0 n (by simp),
    K.d₁_eq (ComplexShape.down ℕ) (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)
      0 n (by dsimp [ComplexShape.π]; omega)]
  change (1 : ℤˣ) • _ + 0 = _
  simp

lemma coordinate_d (K : Bicomplex (R := R)) (n p q : ℕ) (hpq : p + q = n)
    (z : (total K).X (n + 1)) :
    coordinate K n p q (((total K).d (n + 1) n).hom z) =
      ((K.d (p + 1) p).f q).hom (coordinate K (n + 1) (p + 1) q z) +
      ((-1 : ℤˣ) ^ p) • ((K.X p).d (q + 1) q).hom
        (coordinate K (n + 1) p (q + 1) z) := by
  have hmap : (coordinate K n p q).comp ((total K).d (n + 1) n).hom =
      ((K.d (p + 1) p).f q).hom.comp (coordinate K (n + 1) (p + 1) q) +
      ((-1 : ℤˣ) ^ p) • (((K.X p).d (q + 1) q).hom.comp
        (coordinate K (n + 1) p (q + 1))) := by
    apply ModuleCat.hom_ext_iff.mp
    apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℕ)
    intro i j hij
    apply ModuleCat.hom_ext
    ext a
    change coordinate K n p q
        (((total K).d (n + 1) n).hom
          ((K.ιTotal (ComplexShape.down ℕ) i j (n + 1) hij).hom a)) =
      ((K.d (p + 1) p).f q).hom
          (coordinate K (n + 1) (p + 1) q
            ((K.ιTotal (ComplexShape.down ℕ) i j (n + 1) hij).hom a)) +
      ((-1 : ℤˣ) ^ p) • ((K.X p).d (q + 1) q).hom
          (coordinate K (n + 1) p (q + 1)
            ((K.ιTotal (ComplexShape.down ℕ) i j (n + 1) hij).hom a))
    change i + j = n + 1 at hij
    cases i with
    | zero =>
        cases j with
        | zero => omega
        | succ j =>
            have hd := congrArg (fun f => f.hom a)
              (total_d_inclusion_zero_succ K j n hij)
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hd
            rw [hd]
            cases p with
            | zero =>
                have hq : q = j := by omega
                subst q
                simp (disch := omega) [coordinate_inclusion, coordinate_inclusion_ne]
            | succ p =>
                simp (disch := omega) [coordinate_inclusion_ne]
    | succ i =>
        cases j with
        | zero =>
            have hd := congrArg (fun f => f.hom a)
              (total_d_inclusion_succ_zero K i n hij)
            simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hd
            rw [hd]
            by_cases hq : q = 0
            · subst q
              have hp : p = i := by omega
              subst p
              simp (disch := omega) [coordinate_inclusion, coordinate_inclusion_ne]
            · simp (disch := omega) [coordinate_inclusion_ne]
        | succ j =>
            have hd := congrArg (fun f => f.hom a)
              (total_d_inclusion_succ_succ K i j n hij)
            simp only [ModuleCat.hom_add, LinearMap.add_apply, Units.smul_def,
              ModuleCat.hom_zsmul, LinearMap.smul_apply,
              ModuleCat.hom_comp, LinearMap.comp_apply] at hd
            rw [hd]
            by_cases hp : p = i
            · subst p
              have hq : q = j + 1 := by omega
              subst q
              simp (disch := omega) [coordinate_inclusion, coordinate_inclusion_ne]
            · by_cases hp' : p = i + 1
              · subst p
                have hq : q = j := by omega
                subst q
                simp (disch := omega) [Units.smul_def, coordinate_inclusion, coordinate_inclusion_ne]
              · simp (disch := omega) [coordinate_inclusion_ne]
  exact LinearMap.congr_fun hmap z

/-- Total chains supported in the columns strictly below r. -/
def columnBound (K : Bicomplex (R := R)) (n r : ℕ) : Submodule R ((total K).X n) where
  carrier := {z | ∀ p q : ℕ, r ≤ p → coordinate K n p q z = 0}
  zero_mem' := by intro p q hp; exact map_zero _
  add_mem' := by
    intro z w hz hw p q hp
    rw [map_add, hz p q hp, hw p q hp, zero_add]
  smul_mem' := by
    intro a z hz p q hp
    rw [map_smul, hz p q hp, smul_zero]

lemma columnBound_mono (K : Bicomplex (R := R)) (n : ℕ) : Monotone (columnBound K n) := by
  intro r s hrs z hz p q hsp
  exact hz p q (hrs.trans hsp)

lemma columnBound_zero (K : Bicomplex (R := R)) (n : ℕ) : columnBound K n 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro z hz
  rw [Submodule.mem_bot]
  apply coordinate_ext K n
  intro p q
  exact (hz p q (Nat.zero_le p)).trans (map_zero _).symm

lemma columnBound_top (K : Bicomplex (R := R)) (n : ℕ) :
    columnBound K n (n + 1) = ⊤ := by
  apply top_unique
  intro z hz p q hp
  rw [coordinate_eq_zero_of_degree K n p q (by omega)]
  rfl

lemma columnBound_d (K : Bicomplex (R := R)) (n r : ℕ)
    (z : (total K).X (n + 1)) (hz : z ∈ columnBound K (n + 1) r) :
    ((total K).d (n + 1) n).hom z ∈ columnBound K n r := by
  intro p q hp
  by_cases hpq : p + q = n
  · rw [coordinate_d K n p q hpq, hz (p + 1) q (by omega), hz p (q + 1) hp]
    simp
  · rw [coordinate_eq_zero_of_degree K n p q hpq]
    rfl

end

end Submission.Lib.HS304BicomplexChains
