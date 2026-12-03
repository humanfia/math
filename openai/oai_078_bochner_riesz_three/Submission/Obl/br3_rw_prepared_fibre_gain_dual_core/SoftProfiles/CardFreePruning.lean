/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CardFreePruning.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreeJoint
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.GridInterface

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- Forward pruning with no cardinality caps or point-prefix allowance.
The output retains three quarters of the edges and bounds the ORIGINAL
supporting-point sets at every occupied coarse scale. -/
theorem forward_pruning_q {s d t ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hε : 0 < ε) (hR : RWBound s d t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => q k z = q k x)).card =
            (P.filter (fun z => q k z = q k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => q k z = q k l)).card =
            ((T y).filter (fun z => q k z = q k l')).card) →
      ∃ G : Plane → Finset Plane, (∀ x ∈ P, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
            ρ ^ (-ε) * r ^ (s + t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ,
          (((T x₀).image (q k)).card : ℝ) *
              (∑ x ∈ P, (((G x).filter (fun l => q k l = b)).card : ℝ)) ≤
            ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (-t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ρ ≤ 1 / (2 : ℝ) ^ (N * k) → ∀ l ∈ P.biUnion G,
          ((P.filter (fun x => ∃ v ∈ T x, q k v = q k l)).card : ℝ) ≤
            ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (-t) * P.card) := by
  classical
  obtain ⟨η, hη, hη1, hprune⟩ := forward_pruning hs hs2 hd hd2 ht hε hR
  refine ⟨η, hη, hη1, ?_⟩
  intro N hN
  obtain ⟨D, hD, hDprop⟩ := hprune N hN
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hregP hregT
  have hiff := grid_mesh_eq_iff_q N q hq
  have hregP' := hregP
  simp only [← hiff] at hregP'
  have hregT' := hregT
  simp only [← hiff] at hregT'
  obtain ⟨G, hGT, hmass, hball, hcell, hsource⟩ :=
    hDprop ρ hρ hρD hρ1 n hscale hprev P m T hcfg hregP' hregT'
  refine ⟨G, (fun x _ => hGT x), hmass, hball, ?_, ?_⟩
  · intro k hk x₀ hx₀ b
    simpa only [grid_mesh_image_card N q hq, grid_mesh_eq_q_label N q hq, mesh_rpow_eq] using
      hcell k hk x₀ hx₀ ((piFinTwoEquiv (fun _ => ℤ)) b)
  · intro k hk hρk l hl
    have heq : P.filter (fun x => ∃ v ∈ T x, q k v = q k l) =
        tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l) := by
      ext x
      simp only [mem_filter, mem_tubeSupport, hiff]
    rw [heq, ← mesh_rpow_eq N k t]
    exact hsource k hk hρk l hl


/-- The joint pruning in an arbitrary supplied dyadic grid. Neither sparse
cardinality cap is needed. In addition to the three prepared estimates,
retained coarse cells control their ORIGINAL supporting-point sets. -/
theorem joint_pruning_q {s d t ε : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (hε : 0 < ε) (hR : RWBound s d t) :
    ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => q k z = q k x)).card =
            (P.filter (fun z => q k z = q k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => q k z = q k l)).card =
            ((T y).filter (fun z => q k z = q k l')).card) →
        (∀ k : ℕ, k ≤ n → ((P.image (q k)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d) →
      ∃ G : Plane → Finset Plane, (∀ x ∈ P, G x ⊆ T x) ∧
        ((P.card : ℝ) * m) / 2 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
            ρ ^ (-ε) * r ^ (s + t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : Fin 2 → ℤ,
          (((T x₀).image (q k)).card : ℝ) *
              (∑ x ∈ P, (((G x).filter (fun l => q k l = b)).card : ℝ)) ≤
            ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (-t) * P.card * m) ∧
        (∀ (b : Fin 2 → ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          ((P.filter (fun x => (∃ l ∈ G x, q n l = b) ∧ dist x z ≤ r)).card : ℝ) ≤
            ρ ^ (-ε) * r ^ (d - t) * ρ ^ t * P.card) ∧
        (∀ k : ℕ, k ≤ n → ρ ≤ 1 / (2 : ℝ) ^ (N * k) → ∀ l ∈ P.biUnion G,
          ((P.filter (fun x => ∃ v ∈ T x, q k v = q k l)).card : ℝ) ≤
            ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (-t) * P.card) := by
  classical
  obtain ⟨ψ, η, hψ, hη, hprune⟩ := joint_pruning hs hs1 hd hd2 ht hσ hε hR
  refine ⟨ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨D, hD, hDprop⟩ := hprune N hN
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hregP hregT hpop
  have hiff := grid_mesh_eq_iff_q N q hq
  have hregP' := hregP
  simp only [← hiff] at hregP'
  have hregT' := hregT
  simp only [← hiff] at hregT'
  have hpop' : ∀ k : ℕ, k ≤ n →
      ((P.image (grid (mesh N k))).card : ℝ) ≤ ρ ^ (-ψ) * (mesh N k) ^ (-d) := by
    intro k hk
    simpa only [grid_mesh_image_card N q hq, mesh_rpow_eq, neg_neg] using hpop k hk
  obtain ⟨G, hGT, hmass, hball, hcell, hreverse, hsource⟩ :=
    hDprop ρ hρ hρD hρ1 n hscale hprev P m T hcfg hregP' hregT' hpop'
  refine ⟨G, hGT, hmass, hball, ?_, ?_, ?_⟩
  · intro k hk x₀ hx₀ b
    simpa only [grid_mesh_image_card N q hq, grid_mesh_eq_q_label N q hq, mesh_rpow_eq] using
      hcell k hk x₀ hx₀ ((piFinTwoEquiv (fun _ => ℤ)) b)
  · intro b z r hr hr1
    simpa only [grid_mesh_eq_q_label N q hq] using
      hreverse ((piFinTwoEquiv (fun _ => ℤ)) b) z r hr hr1
  · intro k hk hρk l hl
    have heq : P.filter (fun x => ∃ v ∈ T x, q k v = q k l) =
        tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l) := by
      ext x
      simp only [mem_filter, mem_tubeSupport, hiff]
    rw [heq, ← mesh_rpow_eq N k t]
    exact hsource k hk hρk l hl

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree
