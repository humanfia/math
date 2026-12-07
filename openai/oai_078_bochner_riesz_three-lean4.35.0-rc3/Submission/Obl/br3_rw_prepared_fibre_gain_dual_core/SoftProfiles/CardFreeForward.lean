/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/CardFreeForward.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.GoodSupport
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.WeightedCells

set_option maxHeartbeats 1600000

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree

/- The pruning architecture extends accepted o203, Forward.lean. The
fine-scale estimate here uses geometric multiplicity and a containing
coarse cell in place of the source's sparse pencil cardinality bound. -/

open Finset
open scoped BigOperators
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning
open Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Pruning
open Submission.Obl.br3_rw_multiscale_of_expansion
  (mesh mesh_pos mesh_mono mesh_succ exists_mesh_near)

/-- Forward pruning without any upper cardinality restriction. At fine
scales geometric packing replaces the sparse pencil cardinality cap.
The coefficients depending on the block length are paid only by D(N). -/
theorem forward_pruning {s d t ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hε : 0 < ε) (hR : RWBound s d t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ N : ℕ, 0 < N →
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
      ∃ G : Plane → Finset Plane, (∀ x, G x ⊆ T x) ∧
        3 * (P.card : ℝ) * m / 4 ≤ (∑ x ∈ P, ((G x).card : ℝ)) ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (∑ x ∈ P, (((G x).filter (fun l => dist l z ≤ r)).card : ℝ)) ≤
            ρ ^ (-ε) * r ^ (s + t) * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P, ∀ b : ℤ × ℤ,
          (((T x₀).image (grid (mesh N k))).card : ℝ) *
              (∑ x ∈ P, (((G x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) ≤
            ρ ^ (-ε) * (mesh N k) ^ t * P.card * m) ∧
        (∀ k : ℕ, k ≤ n → ρ ≤ mesh N k → ∀ l ∈ P.biUnion G,
          ((tubeSupport P T (grid (mesh N k)) (grid (mesh N k) l)).card : ℝ) ≤
            ρ ^ (-ε) * (mesh N k) ^ t * P.card) := by
  classical
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨ζ, η₀, hζ, hη₀, _, hζdim, hprune⟩ :=
    point_population_with_good_cells hs hs2 hd hd2 (add_nonneg hs ht) he hR
  have hζt : ζ * t ≤ e := by
    nlinarith [mul_nonneg hζ.le hs, mul_nonneg hζ.le ht]
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  refine ⟨η, hη, min_le_right _ _, ?_⟩
  intro N hN
  obtain ⟨D₀, hD₀, hDprop⟩ := hprune N hN
  let C := 400 * (4 * ((2 : ℝ) ^ N) ^ 2) ^ t
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨D₁, hD₁, hsmall⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (show 0 < ε / 2 by positivity) hC
  refine ⟨min D₀ D₁, lt_min hD₀ hD₁, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev P m T hcfg hregP hregT
  have hcfge := cfg_mono_tolerance hρ hρ1.le (min_le_left η₀ 1) hcfg
  obtain ⟨G, hGT, hmass, hball, hgood⟩ :=
    hDprop ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1 n hscale hprev P m T hcfge hregP hregT
  have hsource {j : ℕ} (hjn : j ≤ n) (hρj : ρ ≤ mesh N j)
      {l : Plane} (hl : l ∈ P.biUnion G) :
      ((tubeSupport P T (grid (mesh N j)) (grid (mesh N j) l)).card : ℝ) ≤
        ρ ^ (-e) * (mesh N j) ^ t * P.card :=
    original_support_of_good_cells hρ hρ1 ht he hζt (fun x _ => hGT x) hgood hjn hρj hl
  have hpoweps : ρ ^ (-e) ≤ ρ ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e]; linarith)
  have hcoef : C * ρ ^ (-e) ≤ ρ ^ (-ε) := by
    have hp : ρ ^ (-e) ≤ ρ ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by dsimp [e]; linarith)
    calc
      _ ≤ C * ρ ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hp hC.le
      _ = (C * ρ ^ (ε / 2)) * ρ ^ (-ε) := by
        have hp' : ρ ^ (-(ε / 2)) = ρ ^ (ε / 2) * ρ ^ (-ε) := by
          rw [← Real.rpow_add hρ]
          congr 1
          ring
        rw [hp']
        ring
      _ ≤ 1 * ρ ^ (-ε) :=
        mul_le_mul_of_nonneg_right (hsmall ρ hρ (hρD.trans_le (min_le_right _ _))) (by positivity)
      _ = _ := one_mul _
  refine ⟨G, hGT, hmass, ?_, ?_, ?_⟩
  · intro z r hr hr1
    have hr0 : 0 ≤ r := hρ.le.trans hr
    exact (hball z r hr hr1).trans (by gcongr)
  · intro k hkn x₀ hx₀ b
    have hk := mesh_pos N k
    by_cases hb : b ∈ (P.biUnion G).image (grid (mesh N k))
    · obtain ⟨l₀, hl₀, hlb⟩ := mem_image.mp hb
      by_cases hρk : ρ ≤ mesh N k
      · have hraw := weighted_cell_mass_le_support (grid (mesh N k)) hcfg.1
          hcfg.2.2.2.2.1 (fun x hx => (hcfg.2.2.2.2.2 x hx).1)
          (hregT k hkn) (fun x _ => hGT x) hx₀ b
        have hsupport := hsource hkn hρk hl₀
        rw [hlb] at hsupport
        exact hraw.trans ((mul_le_mul_of_nonneg_right hsupport (Nat.cast_nonneg _)).trans
          (by gcongr))
      · obtain ⟨j, _, hjn, hρj, hjρ⟩ := exists_mesh_near N 0 n (Nat.zero_le n) ρ
          (by linarith) (by simpa only [mesh, Nat.mul_zero, pow_zero, div_one] using hρ1.le)
        have hjk : j ≤ k := by
          by_contra hnot
          have hkj : k ≤ j := by omega
          exact hρk (hρj.trans (mesh_mono N hkj))
        have hnest {x y : Plane} (h : grid (mesh N k) x = grid (mesh N k) y) :
            grid (mesh N j) x = grid (mesh N j) y := by
          let q := Submission.Obl.br3_rw_regularize.blockGrid N
          have hq : ∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋ := fun _ _ _ => rfl
          exact (grid_mesh_eq_iff_q N q hq j x y).mpr
            (Submission.Obl.br3_rw_regularize.blockGrid_nesting N j k hjk x y
              ((grid_mesh_eq_iff_q N q hq k x y).mp h))
        have hsub : tubeSupport P T (grid (mesh N k)) b ⊆
            tubeSupport P T (grid (mesh N j)) (grid (mesh N j) l₀) := by
          intro x hx
          obtain ⟨hxP, v, hv, hvb⟩ := mem_tubeSupport.mp hx
          exact mem_tubeSupport.mpr ⟨hxP, v, hv, hnest (hvb.trans hlb.symm)⟩
        have hmasscell := retained_cell_mass_le (grid (mesh N k)) b
          (fun x _ => hGT x) (M := 400) (by
            intro x hx
            have hxP : x ∈ P := (mem_filter.mp hx).1
            exact grid_cell_card_le_of_separated hk (T x)
              (fun u hu v hv hne => (le_of_not_ge hρk).trans
                ((hcfg.2.2.2.2.2 x hxP).2.2.1 u hu v hv hne)) b)
        have hsupport := (Nat.cast_le.mpr (card_le_card hsub)).trans (hsource hjn hρj hl₀)
        have hF : (((T x₀).image (grid (mesh N k))).card : ℝ) ≤ m := by
          exact_mod_cast card_image_le.trans_eq (hcfg.2.2.2.2.2 x₀ hx₀).1
        have hn : 0 < n := by
          by_contra hnot
          have hn0 : n = 0 := by omega
          simp only [hn0, mesh, Nat.mul_zero, pow_zero, div_one] at hscale
          linarith
        have hpred : mesh N (n - 1) = (2 : ℝ) ^ N * mesh N n := by
          simpa only [Nat.sub_add_cancel hn] using mesh_succ N (n - 1)
        have hρmesh : ρ ≤ (4 * (2 : ℝ) ^ N) * mesh N k := by
          rw [hpred] at hprev
          have hmul := mul_le_mul_of_nonneg_left (mesh_mono N hkn)
            (show 0 ≤ 4 * (2 : ℝ) ^ N by positivity)
          nlinarith only [hprev, hmul]
        have hjmesh : mesh N j ≤ (4 * ((2 : ℝ) ^ N) ^ 2) * mesh N k := by
          have hh := mul_le_mul_of_nonneg_left hρmesh (show 0 ≤ (2 : ℝ) ^ N by positivity)
          nlinarith only [hjρ, hh]
        have hjpow : (mesh N j) ^ t ≤
            (4 * ((2 : ℝ) ^ N) ^ 2) ^ t * (mesh N k) ^ t := by
          calc
            _ ≤ ((4 * ((2 : ℝ) ^ N) ^ 2) * mesh N k) ^ t :=
              Real.rpow_le_rpow (mesh_pos N j).le hjmesh ht
            _ = _ := Real.mul_rpow (by positivity) hk.le
        calc
          _ ≤ (m : ℝ) * (((tubeSupport P T (grid (mesh N k)) b).card : ℝ) * 400) :=
            mul_le_mul hF hmasscell (sum_nonneg (fun _ _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
          _ ≤ (m : ℝ) * ((ρ ^ (-e) * (mesh N j) ^ t * P.card) * 400) := by gcongr
          _ ≤ (m : ℝ) * ((ρ ^ (-e) *
              ((4 * ((2 : ℝ) ^ N) ^ 2) ^ t * (mesh N k) ^ t) * P.card) * 400) := by gcongr
          _ = (C * ρ ^ (-e)) * (mesh N k) ^ t * P.card * m := by dsimp [C]; ring
          _ ≤ _ := by gcongr
    · have hzero x (hx : x ∈ P) :
          (G x).filter (fun l => grid (mesh N k) l = b) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro l hl hlgrid
        exact hb (mem_image.mpr ⟨l, mem_biUnion.mpr ⟨x, hx, hl⟩, hlgrid⟩)
      have hsumzero : (∑ x ∈ P,
          (((G x).filter (fun l => grid (mesh N k) l = b)).card : ℝ)) = 0 := by
        apply sum_eq_zero
        intro x hx
        rw [hzero x hx, card_empty, Nat.cast_zero]
      rw [hsumzero, mul_zero]
      positivity
  · intro k hkn hρk l hl
    exact (hsource hkn hρk hl).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpoweps (Real.rpow_nonneg (mesh_pos N k).le _))
        (Nat.cast_nonneg _))

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFree
