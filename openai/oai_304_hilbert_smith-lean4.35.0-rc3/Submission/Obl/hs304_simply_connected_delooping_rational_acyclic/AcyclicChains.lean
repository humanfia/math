import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.AugmentedChains
import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.HomotopyAcyclic
import Submission.Lib.HS304BicomplexChains

/-! Fillers for rational singular cycles in the simplexwise path-fibration
pullbacks. -/

noncomputable section

namespace Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

open CategoryTheory AlgebraicTopology
open Submission.Lib.HS304BicomplexChains
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Every positive-dimensional cycle bounds when its homology group vanishes. -/
theorem cycle_bounds (X : Type) [TopologicalSpace X] (n : ℕ)
    [Subsingleton ((chains X).homology (n + 1))]
    (c : Chains X (n + 1)) (hc : boundary X n c = 0) :
    ∃ b : Chains X (n + 2), boundary X (n + 1) b = c := by
  let z := mkCycle (chains X) (n + 1) c (by simpa using hc)
  exact (cycleClass_eq_zero_iff (chains X) (n + 1) z).mp (Subsingleton.elim _ _)

/-- Positive homology of a contractible space vanishes. -/
theorem contractible_rationalHomology (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) : Subsingleton (RationalHomology X (n + 1)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let i : C(PUnit, X) := ContinuousMap.const _ x
  let r : C(X, PUnit) := ContinuousMap.const _ PUnit.unit
  letI : Subsingleton (RationalHomology PUnit (n + 1)) :=
    ModuleCat.subsingleton_of_isZero
      (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{0} ℚ) (n + 1) (ModuleCat.of ℚ ℚ) (TopCat.of PUnit) (by omega))
  exact rationalHomology_subsingleton_of_dominated i r ⟨H.symm⟩ (n + 1)

/-- The augmented singular complex of a simplexwise homotopy fiber is exact. -/
theorem homotopyFiber_augmentedExact {X K : Type} [TopologicalSpace X]
    [TopologicalSpace K] [ContractibleSpace K] [SimplyConnectedSpace X]
    (f : C(K, X)) (x : X)
    (h : ∀ n : ℕ, Subsingleton (RationalHomology (Path x x) (n + 1)))
    (n : ℕ) (c : Chains (HomotopyFiber.Fiber f x) n)
    (hc : IsAugmentedCycle (HomotopyFiber.Fiber f x) n c) :
    ∃ b : Chains (HomotopyFiber.Fiber f x) (n + 1),
      boundary (HomotopyFiber.Fiber f x) n b = c := by
  cases n with
  | zero =>
    letI := homotopyFiber_pathConnected f x
    exact zero_cycle_bounds _ c (by simpa only [IsAugmentedCycle] using hc)
  | succ n =>
    letI : Subsingleton ((chains (HomotopyFiber.Fiber f x)).homology (n + 1)) :=
      homotopyFiber_rationalAcyclic f x h n
    exact cycle_bounds _ n c (by simpa only [IsAugmentedCycle] using hc)

/-- A split projection from an acyclic path connected space onto a
contractible space has an acyclic kernel on rational singular chains. -/
theorem kernel_cycle_bounds {E K : Type} [TopologicalSpace E] [TopologicalSpace K]
    [PathConnectedSpace E] [ContractibleSpace K]
    (π : C(E, K)) (s : C(K, E)) (hs : π.comp s = ContinuousMap.id K)
    (hE : ∀ q : ℕ, Subsingleton (RationalHomology E (q + 1)))
    (n : ℕ) (c : Chains E n)
    (hc : ((chains E).d n (n - 1)).hom c = 0)
    (hπ : (chainMap π).f n c = 0) :
    ∃ b : Chains E (n + 1), boundary E n b = c ∧ (chainMap π).f (n + 1) b = 0 := by
  have hfill : ∃ b : Chains E (n + 1), boundary E n b = c := by
    cases n with
    | zero =>
      apply zero_cycle_bounds E c
      have hh := LinearMap.congr_fun (augmentation_natural π) c
      change augmentation K ((chainMap π).f 0 c) = augmentation E c at hh
      rw [hπ, map_zero] at hh
      exact hh.symm
    | succ n =>
      letI : Subsingleton ((chains E).homology (n + 1)) := hE n
      exact cycle_bounds E n c (by simpa using hc)
  obtain ⟨b, hb⟩ := hfill
  have hbπ : boundary K n ((chainMap π).f (n + 1) b) = 0 := by
    rw [boundary_chainMap_apply, hb, hπ]
  letI : Subsingleton ((chains K).homology (n + 1)) := contractible_rationalHomology K n
  obtain ⟨a, ha⟩ := cycle_bounds K n ((chainMap π).f (n + 1) b) hbπ
  have hps (m : ℕ) (z : Chains K m) :
      (chainMap π).f m ((chainMap s).f m z) = z := by
    rw [chainMap_comp_apply, hs, chainMap_id]
    rfl
  refine ⟨b - boundary E (n + 1) ((chainMap s).f (n + 2) a), ?_, ?_⟩
  · rw [map_sub, hb]
    have hd := LinearMap.congr_fun (boundary_boundary E n) ((chainMap s).f (n + 2) a)
    exact sub_eq_self.mpr hd
  · rw [map_sub, ← boundary_chainMap_apply, hps, ha, sub_self]

/-- Specialization to a singular simplex. -/
theorem simplexFiber_kernel_cycle_bounds {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X)
    (h : ∀ q : ℕ, Subsingleton (RationalHomology (Path x x) (q + 1)))
    (m : ℕ) (σ : C(Simplex m, X))
    (n : ℕ) (c : Chains (HomotopyFiber.Fiber σ x) n)
    (hc : ((chains (HomotopyFiber.Fiber σ x)).d n (n - 1)).hom c = 0)
    (hπ : (chainMap (HomotopyFiber.projection σ x)).f n c = 0) :
    ∃ b : Chains (HomotopyFiber.Fiber σ x) (n + 1),
      boundary _ n b = c ∧
        (chainMap (HomotopyFiber.projection σ x)).f (n + 1) b = 0 := by
  letI := simplex_contractible m
  letI := homotopyFiber_pathConnected σ x
  obtain ⟨s, hs⟩ := homotopyFiber_projection_section σ x
  exact kernel_cycle_bounds (HomotopyFiber.projection σ x) s hs
    (homotopyFiber_rationalAcyclic σ x h) n c hc hπ

/-- Lift a prescribed chain while keeping a prescribed cycle as its boundary. -/
theorem simplexFiber_lift_boundary {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X)
    (h : ∀ q : ℕ, Subsingleton (RationalHomology (Path x x) (q + 1)))
    (m : ℕ) (σ : C(Simplex m, X)) (n : ℕ)
    (a : Chains (Simplex m) (n + 1))
    (c : Chains (HomotopyFiber.Fiber σ x) n)
    (hc : ((chains (HomotopyFiber.Fiber σ x)).d n (n - 1)).hom c = 0)
    (hπ : (chainMap (HomotopyFiber.projection σ x)).f n c = boundary (Simplex m) n a) :
    ∃ b : Chains (HomotopyFiber.Fiber σ x) (n + 1),
      boundary _ n b = c ∧
        (chainMap (HomotopyFiber.projection σ x)).f (n + 1) b = a := by
  letI := simplex_contractible m
  let π := HomotopyFiber.projection σ x
  obtain ⟨s, hs⟩ := homotopyFiber_projection_section σ x
  let b₀ : Chains (HomotopyFiber.Fiber σ x) (n + 1) := (chainMap s).f (n + 1) a
  have hproj : (chainMap π).f (n + 1) b₀ = a := by
    dsimp only [b₀, π]
    rw [chainMap_comp_apply, hs, chainMap_id]
    rfl
  have hcycle : ((chains (HomotopyFiber.Fiber σ x)).d n (n - 1)).hom
      (c - boundary _ n b₀) = 0 := by
    rw [map_sub, hc]
    have hd := congrArg (fun t => t.hom b₀)
      ((chains (HomotopyFiber.Fiber σ x)).d_comp_d (n + 1) n (n - 1))
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, zero_sub, neg_zero] using congrArg Neg.neg hd
  have hkernel : (chainMap π).f n (c - boundary _ n b₀) = 0 := by
    rw [map_sub, hπ, ← boundary_chainMap_apply, hproj, sub_self]
  obtain ⟨b₁, hb₁, hπb₁⟩ := simplexFiber_kernel_cycle_bounds x h m σ n
    (c - boundary _ n b₀) hcycle hkernel
  refine ⟨b₀ + b₁, ?_, ?_⟩
  · rw [map_add, hb₁]
    abel
  · rw [map_add, hproj, hπb₁, add_zero]

end Submission.Obl.hs304_simply_connected_delooping_rational_acyclic
