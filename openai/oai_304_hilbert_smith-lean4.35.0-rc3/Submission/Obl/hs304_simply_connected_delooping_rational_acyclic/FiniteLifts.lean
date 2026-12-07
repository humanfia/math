import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.AcyclicChains
import Submission.Obl.hs304_simply_connected_delooping_rational_acyclic.LocalLifts

/-! Finite compatible collections of lifted fundamental simplex chains. -/

noncomputable section

namespace Submission.Obl.hs304_simply_connected_delooping_rational_acyclic

open CategoryTheory
open Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Type} [TopologicalSpace X] (x : X)

structure FiniteLift (N : ℕ) where
  u : ∀ (k : ℕ), k ≤ N → ∀ σ : C(Simplex k, X), Chains (HomotopyFiber.Fiber σ x) k
  projection : ∀ (k : ℕ) (hk : k ≤ N) (σ : C(Simplex k, X)),
    (chainMap (HomotopyFiber.projection σ x)).f k (u k hk σ) =
      simplex (ContinuousMap.id (Simplex k))
  boundary : ∀ (k : ℕ) (hk : k + 1 ≤ N) (σ : C(Simplex (k + 1), X)),
    boundary _ k (u (k + 1) hk σ) =
      localLift x k (u k (by omega)) σ
        (boundary (Simplex (k + 1)) k (simplex (ContinuousMap.id (Simplex (k + 1)))))

theorem finiteLift_zero [PathConnectedSpace X] : Nonempty (FiniteLift x 0) := by
  letI := simplex_contractible 0
  have hex (σ : C(Simplex 0, X)) :
      ∃ b : Chains (HomotopyFiber.Fiber σ x) 0,
        (chainMap (HomotopyFiber.projection σ x)).f 0 b =
          simplex (ContinuousMap.id (Simplex 0)) := by
    obtain ⟨s, hs⟩ := homotopyFiber_projection_section σ x
    refine ⟨(chainMap s).f 0 (simplex (ContinuousMap.id (Simplex 0))), ?_⟩
    rw [chainMap_comp_apply, hs, chainMap_id]
    rfl
  let u : ∀ k : ℕ, k ≤ 0 → ∀ σ : C(Simplex k, X), Chains (HomotopyFiber.Fiber σ x) k :=
    fun k hk => by
      have h : k = 0 := by omega
      subst k
      exact fun σ => (hex σ).choose
  refine ⟨{ u := u, projection := ?_, boundary := ?_ }⟩
  · intro k hk σ
    have h : k = 0 := by omega
    subst k
    exact (hex σ).choose_spec
  · intro k hk
    omega

theorem finiteLift_extend {N : ℕ} (S : FiniteLift x N)
    (v : ∀ σ : C(Simplex (N + 1), X), Chains (HomotopyFiber.Fiber σ x) (N + 1))
    (hvπ : ∀ σ, (chainMap (HomotopyFiber.projection σ x)).f (N + 1) (v σ) =
      simplex (ContinuousMap.id (Simplex (N + 1))))
    (hvδ : ∀ σ, boundary _ N (v σ) =
      localLift x N (S.u N le_rfl) σ
        (boundary (Simplex (N + 1)) N (simplex (ContinuousMap.id (Simplex (N + 1)))))) :
    Nonempty (FiniteLift x (N + 1)) := by
  let u : ∀ k : ℕ, k ≤ N + 1 → ∀ σ : C(Simplex k, X),
      Chains (HomotopyFiber.Fiber σ x) k := fun k hk =>
    if h : k = N + 1 then by subst k; exact v else S.u k (by omega)
  have hu (k : ℕ) (hk : k ≤ N) : u k (by omega) = S.u k hk := by
    dsimp only [u]
    rw [dif_neg (by omega)]
  have htop : u (N + 1) le_rfl = v := by
    dsimp only [u]
    rw [dif_pos rfl]
  refine ⟨{ u := u, projection := ?_, boundary := ?_ }⟩
  · intro k hk σ
    by_cases h : k = N + 1
    · subst k
      rw [htop]
      exact hvπ σ
    · rw [hu k (by omega)]
      exact S.projection k (by omega) σ
  · intro k hk σ
    by_cases h : k = N
    · subst k
      rw [htop, hu N le_rfl]
      exact hvδ σ
    · rw [hu (k + 1) (by omega), hu k (by omega)]
      exact S.boundary k (by omega) σ

theorem finiteLift_exists [SimplyConnectedSpace X]
    (h : ∀ q : ℕ, Subsingleton (RationalHomology (Path x x) (q + 1)))
    (N : ℕ) : Nonempty (FiniteLift x N) := by
  induction N with
  | zero => exact finiteLift_zero x
  | succ N ih =>
    obtain ⟨S⟩ := ih
    let u := S.u N le_rfl
    let a := simplex (ContinuousMap.id (Simplex (N + 1)))
    let c (σ : C(Simplex (N + 1), X)) :=
      localLift x N u σ (boundary (Simplex (N + 1)) N a)
    have hc (σ : C(Simplex (N + 1), X)) :
        ((chains (HomotopyFiber.Fiber σ x)).d N (N - 1)).hom (c σ) = 0 := by
      cases N with
      | zero =>
        rw [(chains (HomotopyFiber.Fiber σ x)).shape 0 0 (by simp)]
        rfl
      | succ n =>
        change boundary _ n (localLift x (n + 1) (S.u (n + 1) le_rfl) σ
          (boundary (Simplex (n + 2)) (n + 1) a)) = 0
        rw [localLift_boundary x n (S.u n (by omega)) (S.u (n + 1) le_rfl)
          (S.boundary n le_rfl)]
        have hd : boundary (Simplex (n + 2)) n
            (boundary (Simplex (n + 2)) (n + 1) a) = 0 :=
          LinearMap.congr_fun (boundary_boundary (Simplex (n + 2)) n) a
        rw [hd, map_zero]
    have hp (σ : C(Simplex (N + 1), X)) :
        (chainMap (HomotopyFiber.projection σ x)).f N (c σ) =
          boundary (Simplex (N + 1)) N a :=
      localLift_projection x N u (S.projection N le_rfl) σ _
    have hex (σ : C(Simplex (N + 1), X)) :
        ∃ b : Chains (HomotopyFiber.Fiber σ x) (N + 1),
          boundary _ N b = c σ ∧
            (chainMap (HomotopyFiber.projection σ x)).f (N + 1) b = a :=
      simplexFiber_lift_boundary x h (N + 1) σ N a (c σ) (hc σ) (hp σ)
    exact finiteLift_extend x S (fun σ => (hex σ).choose)
      (fun σ => (hex σ).choose_spec.2) (fun σ => (hex σ).choose_spec.1)

/-- Lift a positive-dimensional cycle to the contractible based path space,
fill it there, and project its bounding chain back down. -/
theorem positive_cycle_bounds [SimplyConnectedSpace X]
    (h : ∀ q : ℕ, Subsingleton (RationalHomology (Path x x) (q + 1)))
    (q : ℕ) (c : Chains X (q + 1)) (hc : boundary X q c = 0) :
    ∃ b : Chains X (q + 2), boundary X (q + 1) b = c := by
  obtain ⟨S⟩ := finiteLift_exists x h (q + 1)
  let P := HomotopyFiber.Fiber (ContinuousMap.id X) x
  let z : Chains P (q + 1) :=
    localLift x (q + 1) (S.u (q + 1) le_rfl) (ContinuousMap.id X) c
  have hz : boundary P q z = 0 := by
    dsimp only [z]
    rw [localLift_boundary x q (S.u q (by omega)) (S.u (q + 1) le_rfl)
      (S.boundary q le_rfl), hc, map_zero]
  letI : ContractibleSpace P := HomotopyFiber.contractibleSpace_pathFiber x
  letI : Subsingleton ((chains P).homology (q + 1)) := contractible_rationalHomology P q
  obtain ⟨b, hb⟩ := cycle_bounds P q z hz
  let π := HomotopyFiber.projection (ContinuousMap.id X) x
  refine ⟨(chainMap π).f (q + 2) b, ?_⟩
  rw [boundary_chainMap_apply, hb]
  exact localLift_projection x (q + 1) (S.u (q + 1) le_rfl)
    (S.projection (q + 1) le_rfl) (ContinuousMap.id X) c

/-- The rational singular homology conclusion, at every positive degree. -/
theorem delooping_rationalAcyclic [SimplyConnectedSpace X]
    (h : ∀ q : ℕ, Subsingleton (RationalHomology (Path x x) (q + 1)))
    (q : ℕ) : Subsingleton (RationalHomology X (q + 1)) := by
  have hzero (a : (chains X).homology (q + 1)) : a = 0 := by
    obtain ⟨z, rfl⟩ := cycleClass_surjective (chains X) (q + 1) a
    obtain ⟨b, hb⟩ := positive_cycle_bounds x h q z.val
      (by simpa using cycle_condition (chains X) (q + 1) z)
    exact (cycleClass_eq_zero_iff (chains X) (q + 1) z).mpr ⟨b, hb⟩
  exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Submission.Obl.hs304_simply_connected_delooping_rational_acyclic
