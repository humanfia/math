/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CardFreeJoint.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreeForward
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreeReverse
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.IntersectPruning

set_option maxHeartbeats 800000

/-
Generalized from accepted o203, Joint.lean. The forward and reverse inputs
here remove both sparse cardinality bounds; the forward input also supplies
original supporting-point bounds, inherited by the final intersection.
-/
namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree

open Submission.Obl.br3_rw_sharp_joint_reverse_pruning
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)


/-- Intersect the forward pruning with the pullback of the terminal reverse
pruning, charging every retained estimate to the original populations. -/
theorem joint_pruning {s d t eps : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hσ : 0 ≤ d - t) (heps : 0 < eps) (hR : RWBound s d t) :
    ∃ ψ η : ℝ, 0 < ψ ∧ 0 < η ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, mesh N n ≤ ρ / 4 → ρ / 4 < mesh N (n - 1) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) x)).card =
            (P.filter (fun z => grid (mesh N k) z = grid (mesh N k) y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => grid (mesh N k) z = grid (mesh N k) l)).card =
            ((T y).filter (fun z => grid (mesh N k) z = grid (mesh N k) l')).card) →
        (∀ k : ℕ, k ≤ n → ((P.image (grid (mesh N k))).card : ℝ) ≤
          ρ ^ (-ψ) * (mesh N k) ^ (-d)) →
      ∃ G : Plane → Finset Plane, (∀ x ∈ P, G x ⊆ T x) ∧
        ((P.card : ℝ) * m) / 2 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
            ρ ^ (-eps) * r ^ (s + t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : ℤ × ℤ,
          (((T x₀).image (grid (mesh N k))).card : ℝ) *
              (∑ x ∈ P, (((G x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) ≤
            ρ ^ (-eps) * (mesh N k) ^ t * P.card * m) ∧
        (∀ (b : ℤ × ℤ) (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          ((P.filter (fun x => (∃ l ∈ G x, grid (mesh N n) l = b) ∧ dist x z ≤ r)).card : ℝ) ≤
            ρ ^ (-eps) * r ^ (d - t) * ρ ^ t * P.card) ∧
        (∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → ∀ l ∈ P.biUnion G,
          ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
            ρ ^ (-eps) * (mesh N k) ^ t * P.card) := by
  classical
  obtain ⟨ηF, hηF, hηF1, hforward⟩ := forward_pruning hs (by linarith) hd hd2 ht heps hR
  obtain ⟨ψ, ηR, hψ, hηR, hηR1, hreverse⟩ :=
    reverse_terminal_pruning hs hs1 hd hd2 ht hσ heps hR
  let η := min ηF ηR
  have hη : 0 < η := lt_min hηF hηR
  refine ⟨ψ, η, hψ, hη, ?_⟩
  intro N hN
  obtain ⟨DF, hDF, hF⟩ := hforward N hN
  obtain ⟨DR, hDR, hR'⟩ := hreverse N hN
  refine ⟨min DF DR, lt_min hDF hDR, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hcfg hregP hregT hpop
  have hηF' : η ≤ ηF := min_le_left _ _
  have hηR' : η ≤ ηR := min_le_right _ _
  have hC_F := cfg_mono_tolerance hρ hρ1.le hηF' hcfg
  have hC_R := cfg_mono_tolerance hρ hρ1.le hηR' hcfg
  obtain ⟨A, hAT, hAmass, hAball, hAcell, hAsource⟩ := hF ρ hρ (lt_of_lt_of_le hρD (min_le_left _ _))
    hρ1 n hscale hprev P m T hC_F hregP hregT
  obtain ⟨B, hBT, hBmass, hBball⟩ := hR' ρ hρ (lt_of_lt_of_le hρD (min_le_right _ _))
    hρ1 n hscale hprev P m T hC_R hregP hregT hpop
  let f := gridRep (P.biUnion T) (mesh N n)
  let G := intersectImage A B f
  have hGA : ∀ x, G x ⊆ A x := fun x => filter_subset _ _
  have hGT : ∀ x ∈ P, G x ⊆ T x := fun x _ => (hGA x).trans (hAT x)
  have hsep := fun x hx => (hcfg.2.2.2.2.2 x hx).2.2.1
  have hinj : ∀ x ∈ P, Set.InjOn f (T x) := by
    intro x hx
    exact Duality.gridRep_injOn_of_separated (mesh_pos N n) (by linarith)
      (T x) (P.biUnion T) (subset_biUnion_of_mem T hx) (hsep x hx)
  have hmass : ((P.card : ℝ) * m) / 2 ≤ ∑ x ∈ P, ((G x).card : ℝ) := by
    have hI := intersectImage_mass P T A B f
      (a := 3 / 4) (b := 3 / 4)
      (fun x hx => (hcfg.2.2.2.2.2 x hx).1) hinj (fun x _ => hAT x) hBT
      (by nlinarith [hAmass]) (by nlinarith [hBmass])
    convert hI using 1 <;> ring
  refine ⟨G, hGT, hmass, ?_, ?_, ?_, ?_⟩
  · intro z r hr hr1
    calc
      _ ≤ ∑ x ∈ P, (((A x).filter (fun l => dist l z ≤ r)).card : ℝ) := by
        apply sum_le_sum
        intro x hx
        exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (hGA x)))
      _ ≤ _ := hAball z r hr hr1
  · intro k hk x₀ hx₀ b
    calc
      _ ≤ (((T x₀).image (grid (mesh N k))).card : ℝ) *
          (∑ x ∈ P, (((A x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        apply sum_le_sum
        intro x hx
        exact Nat.cast_le.mpr (card_le_card
          (filter_subset_filter (fun l => grid (mesh N k) l = b) (hGA x)))
      _ ≤ _ := hAcell k hk x₀ hx₀ b
  · intro b z r hr hr1
    have hr0 : 0 < r := hρ.trans_le hr
    by_cases hocc : ∃ x ∈ P, ∃ l ∈ G x, grid (mesh N n) l = b
    · obtain ⟨x₀, hx₀, l₀, hl₀, hlb⟩ := hocc
      have hsub : P.filter (fun x => (∃ l ∈ G x, grid (mesh N n) l = b) ∧ dist x z ≤ r) ⊆
          (P.filter (fun x => f l₀ ∈ B x)).filter (fun x => dist x z ≤ r) := by
        intro x hx
        obtain ⟨hxP, ⟨l, hl, hlgrid⟩, hdist⟩ := mem_filter.mp hx
        have heq : f l = f l₀ := by
          dsimp [f, gridRep]
          rw [hlgrid, hlb]
        have hB : f l ∈ B x := (mem_filter.mp hl).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxP, heq ▸ hB⟩, hdist⟩
      exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hBball (f l₀) z r hr hr1)
    · have hempty : P.filter (fun x => (∃ l ∈ G x, grid (mesh N n) l = b) ∧ dist x z ≤ r) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hmem
        exact hocc ⟨x, hx, hmem.1⟩
      rw [hempty, card_empty, Nat.cast_zero]
      positivity

  · intro k hkn hρk l hl
    have hlA : l ∈ P.biUnion A := by
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
      exact mem_biUnion.mpr ⟨x, hx, hGA x hl⟩
    exact hAsource k hkn hρk l hlA

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree
