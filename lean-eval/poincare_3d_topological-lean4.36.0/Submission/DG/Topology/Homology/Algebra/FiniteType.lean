-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/Algebra/EulerCharacteristic.lean, DifferentialGeometry/Topology/Homology/Algebra/ExactSequenceEuler.lean, DifferentialGeometry/Topology/Homology/Algebra/FiniteType.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Homology.EulerCharacteristic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Abelian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/EulerCharacteristic.lean ======
section


set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace DifferentialGeometry.ShortComplex

variable {k : Type u} [Field k] (S : CategoryTheory.ShortComplex (ModuleCat.{v} k))


theorem finiteDimensional_homology [FiniteDimensional k S.X₂] :
    FiniteDimensional k S.homology := by
  have : FiniteDimensional k S.moduleCatLeftHomologyData.H := by
    change FiniteDimensional k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles)
    infer_instance
  exact S.moduleCatHomologyIso.symm.toLinearEquiv.finiteDimensional


theorem finrank_eq_homology_add_range [FiniteDimensional k S.X₂] :
    Module.finrank k S.X₂ = Module.finrank k S.homology +
      Module.finrank k (LinearMap.range S.f.hom) + Module.finrank k (LinearMap.range S.g.hom) := by
  have hmap : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
      LinearMap.range S.f.hom := by
    rw [← LinearMap.range_comp]
    rfl
  have hdim := Submodule.finrank_map_subtype_eq (LinearMap.ker S.g.hom)
    (LinearMap.range S.moduleCatToCycles)
  rw [hmap] at hdim
  have hquot := (LinearMap.range S.moduleCatToCycles).finrank_quotient_add_finrank
  have hhom := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  change Module.finrank k S.homology =
    Module.finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) at hhom
  have hrank := S.g.hom.finrank_range_add_finrank_ker
  omega

end DifferentialGeometry.ShortComplex

namespace DifferentialGeometry.HomologicalComplex

variable {k : Type u} [Field k]

private theorem finrank_range_eq_zero {A B : ModuleCat.{v} k} {f : A ⟶ B} (hf : f = 0) :
    Module.finrank k (LinearMap.range f.hom) = 0 := by
  subst f
  change Module.finrank k (LinearMap.range (0 : A →ₗ[k] B)) = 0
  have : Subsingleton (LinearMap.range (0 : A →ₗ[k] B)) := by
    rw [LinearMap.range_zero]
    infer_instance
  exact Module.finrank_zero_of_subsingleton


theorem finiteDimensional_homology {ι : Type*} {c : ComplexShape ι}
    (K : _root_.HomologicalComplex (ModuleCat.{v} k) c) (i : ι)
    [FiniteDimensional k (K.X i)] : FiniteDimensional k (K.homology i) := by
  have : FiniteDimensional k (K.sc i).X₂ := by
    change FiniteDimensional k (K.X i)
    infer_instance
  exact DifferentialGeometry.ShortComplex.finiteDimensional_homology (K.sc i)

private theorem alternating_sum_telescope (a h r : ℕ → ℤ)
    (hzero : a 0 = h 0 + r 0)
    (hsucc : ∀ n, a (n + 1) = h (n + 1) + r (n + 1) + r n) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * a n =
      (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * h n) + (-1 : ℤ) ^ N * r N := by
  induction N with
  | zero => simpa using hzero
  | succ N ih =>
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [hsucc, pow_succ]
    ring

variable (K : ChainComplex (ModuleCat.{v} k) ℕ) [∀ n : ℕ, FiniteDimensional k (K.X n)]

private theorem finrank_zero :
    Module.finrank k (K.X 0) = Module.finrank k (K.homology 0) +
      Module.finrank k (LinearMap.range (K.d 1 0).hom) := by
  have : FiniteDimensional k (K.sc' 1 0 0).X₂ := by
    change FiniteDimensional k (K.X 0)
    infer_instance
  have h := DifferentialGeometry.ShortComplex.finrank_eq_homology_add_range (K.sc' 1 0 0)
  have hiso := (CategoryTheory.ShortComplex.homologyMapIso
    (K.isoSc' 1 0 0 (by simp) _root_.ChainComplex.next_nat_zero)).toLinearEquiv.finrank_eq
  change Module.finrank k (K.homology 0) = Module.finrank k (K.sc' 1 0 0).homology at hiso
  change Module.finrank k (K.X 0) = Module.finrank k (K.sc' 1 0 0).homology +
    Module.finrank k (LinearMap.range (K.d 1 0).hom) +
    Module.finrank k (LinearMap.range (K.d 0 0).hom) at h
  rw [← hiso] at h
  have hzero : K.d 0 0 = 0 := K.shape _ _ (by decide)
  have hzrank := finrank_range_eq_zero hzero
  omega

private theorem finrank_succ (n : ℕ) :
    Module.finrank k (K.X (n + 1)) = Module.finrank k (K.homology (n + 1)) +
      Module.finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
      Module.finrank k (LinearMap.range (K.d (n + 1) n).hom) := by
  have : FiniteDimensional k (K.sc' (n + 2) (n + 1) n).X₂ := by
    change FiniteDimensional k (K.X (n + 1))
    infer_instance
  have h := DifferentialGeometry.ShortComplex.finrank_eq_homology_add_range (K.sc' (n + 2) (n + 1) n)
  have hiso := (CategoryTheory.ShortComplex.homologyMapIso
    (K.isoSc' (n + 2) (n + 1) n (by simp [Nat.add_assoc])
      (_root_.ChainComplex.next_nat_succ n))).toLinearEquiv.finrank_eq
  change Module.finrank k (K.homology (n + 1)) =
    Module.finrank k (K.sc' (n + 2) (n + 1) n).homology at hiso
  change Module.finrank k (K.X (n + 1)) = Module.finrank k (K.sc' (n + 2) (n + 1) n).homology +
    Module.finrank k (LinearMap.range (K.d (n + 2) (n + 1)).hom) +
    Module.finrank k (LinearMap.range (K.d (n + 1) n).hom) at h
  rwa [← hiso] at h

theorem sum_finrank_eq_sum_homology_add_range (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (K.X n) =
      (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (K.homology n)) +
        (-1 : ℤ) ^ N * Module.finrank k (LinearMap.range (K.d (N + 1) N).hom) := by
  apply alternating_sum_telescope
  · exact_mod_cast finrank_zero K
  · intro n
    exact_mod_cast finrank_succ K n

theorem eulerChar_eq_homologyEulerChar
    (hbounded : ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (K.X n)) :
    K.eulerChar = K.homologyEulerChar := by
  obtain ⟨N, hN⟩ := hbounded
  have hchain : GradedObject.finrankSupport K.X ⊆ Finset.range (N + 1) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have := ModuleCat.subsingleton_of_isZero (hN n (by simpa [Finset.mem_range] using hn))
    exact Module.finrank_zero_of_subsingleton
  have hhomology : GradedObject.finrankSupport (fun n ↦ K.homology n) ⊆
      Finset.range (N + 1) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have hz := (_root_.HomologicalComplex.ExactAt.of_isZero
      (hN n (by simpa [Finset.mem_range] using hn))).isZero_homology
    have := ModuleCat.subsingleton_of_isZero hz
    exact Module.finrank_zero_of_subsingleton
  rw [_root_.HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset
      K (Finset.range (N + 1)) hchain,
    _root_.HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      K (Finset.range (N + 1)) hhomology]
  have hd : K.d (N + 1) N = 0 := (hN (N + 1) (Nat.lt_succ_self N)).eq_of_src _ _
  have hzrank := finrank_range_eq_zero hd
  simpa [ComplexShape.χ, hzrank] using sum_finrank_eq_sum_homology_add_range K N

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/EulerCharacteristic.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/ExactSequenceEuler.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace DifferentialGeometry.ShortComplex

variable {k : Type u} [Field k]

theorem finrank_eq_range_add_range (S : CategoryTheory.ShortComplex (ModuleCat.{v} k))
    [FiniteDimensional k S.X₂] (hS : S.Exact) :
    Module.finrank k S.X₂ = Module.finrank k (LinearMap.range S.f.hom) +
      Module.finrank k (LinearMap.range S.g.hom) := by
  have heq := S.moduleCat_exact_iff_range_eq_ker.mp hS
  rw [heq]
  exact S.g.hom.finrank_range_add_finrank_ker.symm.trans (add_comm _ _)

end DifferentialGeometry.ShortComplex

namespace DifferentialGeometry.HomologicalComplex

variable {k : Type u} [Field k]
  (S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{v} k) ℕ)) (hS : S.ShortExact)
  [∀ n : ℕ, FiniteDimensional k (S.X₁.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₂.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₃.homology n)]

private def connectingRank (n : ℕ) : ℤ :=
  Module.finrank k (LinearMap.range (hS.δ (n + 1) n rfl).hom)

include hS

omit [∀ n : ℕ, FiniteDimensional k (S.X₂.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₃.homology n)] in
private theorem homology_rank_one (n : ℕ) :
    (Module.finrank k (S.X₁.homology n) : ℤ) = connectingRank S hS n +
      Module.finrank k (LinearMap.range (_root_.HomologicalComplex.homologyMap S.f n).hom) := by
  unfold connectingRank
  exact_mod_cast DifferentialGeometry.ShortComplex.finrank_eq_range_add_range _ (hS.homology_exact₁ (n + 1) n rfl)

omit [∀ n : ℕ, FiniteDimensional k (S.X₁.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₃.homology n)] in
private theorem homology_rank_two (n : ℕ) :
    (Module.finrank k (S.X₂.homology n) : ℤ) =
      Module.finrank k (LinearMap.range (_root_.HomologicalComplex.homologyMap S.f n).hom) +
        Module.finrank k (LinearMap.range (_root_.HomologicalComplex.homologyMap S.g n).hom) := by
  exact_mod_cast DifferentialGeometry.ShortComplex.finrank_eq_range_add_range _ (hS.homology_exact₂ n)

omit [∀ n : ℕ, FiniteDimensional k (S.X₁.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₂.homology n)] in
private theorem homology_rank_three (n : ℕ) :
    (Module.finrank k (S.X₃.homology (n + 1)) : ℤ) =
      Module.finrank k (LinearMap.range (_root_.HomologicalComplex.homologyMap S.g (n + 1)).hom) +
        connectingRank S hS n := by
  unfold connectingRank
  exact_mod_cast DifferentialGeometry.ShortComplex.finrank_eq_range_add_range _ (hS.homology_exact₃ (n + 1) n rfl)

omit [∀ n : ℕ, FiniteDimensional k (S.X₁.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₂.homology n)]
  [∀ n : ℕ, FiniteDimensional k (S.X₃.homology n)] in
private theorem homology_rank_three_zero :
    Module.finrank k (S.X₃.homology 0) =
      Module.finrank k (LinearMap.range (_root_.HomologicalComplex.homologyMap S.g 0).hom) := by
  have := hS.epi_g
  have := _root_.HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by
    intro j
    change ¬ j + 1 = 0
    omega)
  rw [LinearMap.range_eq_top.mpr (ModuleCat.epi_iff_surjective _ |>.mp inferInstance),
    finrank_top]

omit [∀ n : ℕ, FiniteDimensional k (S.X₃.homology n)] in
private theorem homology_euler_summand_zero :
    (Module.finrank k (S.X₁.homology 0) : ℤ) - Module.finrank k (S.X₂.homology 0) +
      Module.finrank k (S.X₃.homology 0) = connectingRank S hS 0 := by
  rw [homology_rank_one S hS, homology_rank_two S hS, homology_rank_three_zero S hS]
  ring

private theorem homology_euler_summand_succ (n : ℕ) :
    (Module.finrank k (S.X₁.homology (n + 1)) : ℤ) - Module.finrank k (S.X₂.homology (n + 1)) +
      Module.finrank k (S.X₃.homology (n + 1)) = connectingRank S hS (n + 1) + connectingRank S hS n := by
  rw [homology_rank_one S hS, homology_rank_two S hS, homology_rank_three S hS]
  ring

theorem sum_homology_finrank_exactSequence (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (S.X₁.homology n)) -
      (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (S.X₂.homology n)) +
        (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * Module.finrank k (S.X₃.homology n)) =
          (-1 : ℤ) ^ N * Module.finrank k (LinearMap.range (hS.δ (N + 1) N rfl).hom) := by
  have hh : ∀ N : ℕ,
      (∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n *
        ((Module.finrank k (S.X₁.homology n) : ℤ) - Module.finrank k (S.X₂.homology n) +
          Module.finrank k (S.X₃.homology n))) = (-1 : ℤ) ^ N * connectingRank S hS N := by
    intro N
    induction N with
    | zero => simpa using homology_euler_summand_zero S hS
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, homology_euler_summand_succ S hS, pow_succ]
      ring
  simpa only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    connectingRank] using hh N

theorem homologyEulerChar_additive
    (h₁ : ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (S.X₁.homology n))
    (h₂ : ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (S.X₂.homology n))
    (h₃ : ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (S.X₃.homology n)) :
    S.X₂.homologyEulerChar = S.X₁.homologyEulerChar + S.X₃.homologyEulerChar := by
  obtain ⟨N₁, h₁⟩ := h₁
  obtain ⟨N₂, h₂⟩ := h₂
  obtain ⟨N₃, h₃⟩ := h₃
  let N := max N₁ (max N₂ N₃)
  have hbound (K : ChainComplex (ModuleCat.{v} k) ℕ)
      (hK : ∀ n : ℕ, N < n → IsZero (K.homology n)) :
      GradedObject.finrankSupport (fun n ↦ K.homology n) ⊆ Finset.range (N + 1) := by
    rw [GradedObject.finrankSupport_subset_iff]
    intro n hn
    have := ModuleCat.subsingleton_of_isZero (hK n (by simpa [Finset.mem_range] using hn))
    exact Module.finrank_zero_of_subsingleton
  have hN₁ : N₁ ≤ N := le_max_left _ _
  have hN₂ : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN₃ : N₃ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  rw [_root_.HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      S.X₁ _ (hbound S.X₁ (fun n hn ↦ h₁ n (lt_of_le_of_lt hN₁ hn))),
    _root_.HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      S.X₂ _ (hbound S.X₂ (fun n hn ↦ h₂ n (lt_of_le_of_lt hN₂ hn))),
    _root_.HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset
      S.X₃ _ (hbound S.X₃ (fun n hn ↦ h₃ n (lt_of_le_of_lt hN₃ hn)))]
  have hz : hS.δ (N + 1) N rfl = 0 :=
    (h₃ (N + 1) (lt_of_le_of_lt hN₃ (Nat.lt_succ_self N))).eq_of_src _ _
  have hzero : Module.finrank k (LinearMap.range (hS.δ (N + 1) N rfl).hom) = 0 := by
    rw [hz]
    change Module.finrank k (LinearMap.range (0 : S.X₃.homology (N + 1) →ₗ[k]
      S.X₁.homology N)) = 0
    rw [LinearMap.range_zero]
    exact Module.finrank_zero_of_subsingleton
  have h := sum_homology_finrank_exactSequence S hS N
  rw [hzero, Nat.cast_zero, mul_zero] at h
  simp [ComplexShape.χ]
  linarith

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/ExactSequenceEuler.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/Algebra/FiniteType.lean ======
section


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
noncomputable section
universe u v

namespace DifferentialGeometry.ShortComplex
variable {k : Type u} [Field k]


theorem finiteDimensional_of_exact (S : CategoryTheory.ShortComplex (ModuleCat.{v} k))
    (hS : S.Exact) [FiniteDimensional k S.X₁] [FiniteDimensional k S.X₃] :
    FiniteDimensional k S.X₂ := by
  have hker : FiniteDimensional k (LinearMap.ker S.g.hom) := by
    rw [← S.moduleCat_exact_iff_range_eq_ker.mp hS]
    infer_instance
  have ht : FiniteDimensional k (Submodule.comap S.g.hom (⊤ : Submodule k S.X₃)) :=
    inferInstance
  rw [Submodule.comap_top] at ht
  exact (Submodule.topEquiv : (⊤ : Submodule k S.X₂) ≃ₗ[k] S.X₂).finiteDimensional

end DifferentialGeometry.ShortComplex

namespace DifferentialGeometry.HomologicalComplex
variable {k : Type u} [Field k]


def finiteHomologyType (K : ChainComplex (ModuleCat.{v} k) ℕ) : Prop :=
  (∀ n : ℕ, FiniteDimensional k (K.homology n)) ∧
    ∃ N : ℕ, ∀ n : ℕ, N < n → IsZero (K.homology n)

variable (S : CategoryTheory.ShortComplex (ChainComplex (ModuleCat.{v} k) ℕ))
  (hS : S.ShortExact)

include hS


theorem finiteHomologyType_middle
    (h₁ : finiteHomologyType S.X₁) (h₃ : finiteHomologyType S.X₃) :
    finiteHomologyType S.X₂ := by
  constructor
  · intro n
    have := h₁.1 n
    have := h₃.1 n
    exact DifferentialGeometry.ShortComplex.finiteDimensional_of_exact _ (hS.homology_exact₂ n)
  · obtain ⟨N₁, h₁⟩ := h₁.2
    obtain ⟨N₃, h₃⟩ := h₃.2
    refine ⟨max N₁ N₃, fun n hn ↦ ?_⟩
    exact (hS.homology_exact₂ n).isZero_of_both_isZero
      (h₁ n (lt_of_le_of_lt (le_max_left _ _) hn))
      (h₃ n (lt_of_le_of_lt (le_max_right _ _) hn))


theorem finiteHomologyType_first
    (h₂ : finiteHomologyType S.X₂) (h₃ : finiteHomologyType S.X₃) :
    finiteHomologyType S.X₁ := by
  constructor
  · intro n
    have := h₂.1 n
    have := h₃.1 (n + 1)
    exact DifferentialGeometry.ShortComplex.finiteDimensional_of_exact _ (hS.homology_exact₁ (n + 1) n rfl)
  · obtain ⟨N₂, h₂⟩ := h₂.2
    obtain ⟨N₃, h₃⟩ := h₃.2
    refine ⟨max N₂ N₃, fun n hn ↦ ?_⟩
    exact (hS.homology_exact₁ (n + 1) n rfl).isZero_of_both_isZero
      (h₃ (n + 1) (lt_of_le_of_lt (le_max_right _ _) (hn.trans (Nat.lt_succ_self n))))
      (h₂ n (lt_of_le_of_lt (le_max_left _ _) hn))


theorem finiteHomologyType_last
    (h₁ : finiteHomologyType S.X₁) (h₂ : finiteHomologyType S.X₂) :
    finiteHomologyType S.X₃ := by
  constructor
  · intro n
    cases n with
    | zero =>
      have := h₂.1 0
      have := hS.epi_g
      have := _root_.HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by
        intro j
        change ¬ j + 1 = 0
        omega)
      exact Module.Finite.of_surjective (_root_.HomologicalComplex.homologyMap S.g 0).hom
        (ModuleCat.epi_iff_surjective _ |>.mp inferInstance)
    | succ n =>
      have := h₁.1 n
      have := h₂.1 (n + 1)
      exact DifferentialGeometry.ShortComplex.finiteDimensional_of_exact _ (hS.homology_exact₃ (n + 1) n rfl)
  · obtain ⟨N₁, h₁⟩ := h₁.2
    obtain ⟨N₂, h₂⟩ := h₂.2
    refine ⟨max N₁ N₂ + 1, fun n hn ↦ ?_⟩
    cases n with
    | zero => omega
    | succ n =>
      exact (hS.homology_exact₃ (n + 1) n rfl).isZero_of_both_isZero
        (h₂ (n + 1) (by omega)) (h₁ n (by omega))

end DifferentialGeometry.HomologicalComplex
end
end
-- ====== end DifferentialGeometry/Topology/Homology/Algebra/FiniteType.lean ======
