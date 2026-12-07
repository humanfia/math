-- Adapted from: here:o163
-- Own code of x0596, developed in Submission/Obl/br3_eps_regular_pin_chart/JointRefinement.lean.
import Submission.Lib.BR3AffineGain.Furstenberg.Bush.Part32

/-!
# Joint balancing with actual fine-fiber retention

The partitions may record unrelated point cells, fine lines, coarse tubes and
their joint labels. Fine-line degree selection first keeps whole original
clouds. Simultaneous balancing then gives a quantitative retention inside
EVERY surviving fine-line cloud, as well as total incidence retention.
-/

namespace Submission.Lib.BR3CloudSelection

open Finset
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_tower_balanced_refinement
  (Balanced leafFiber leafFiber_pos leafFiber_card_le weighted_color)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.High
  (fiber_ge_of_balanced fiber_le_of_balanced)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_high.Multiscale
  (regularize_finite_partitions_power)
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_nsp_full_counted_hierarchy
  (regularization_color_budget)

/-- Balanced source and retained fine fibers turn global retention into a
lower bound on the retained fraction of each surviving original cloud. -/
theorem balanced_retention_per_fiber {X L : Type*} [DecidableEq X] [DecidableEq L]
    {H S : Finset X} {f : X → L} {θ A₀ A₁ : ℝ}
    (hSH : S ⊆ H) (hθ : 0 ≤ θ) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hH : Balanced H f A₀) (hS : Balanced S f A₁)
    (hret : θ * (H.card : ℝ) ≤ S.card) {x : X} (hx : x ∈ S) :
    θ * ((H.filter (fun y => f y = f x)).card : ℝ) ≤
      A₀ * A₁ * (S.filter (fun y => f y = f x)).card := by
  have himage : (S.image f).card ≤ (H.image f).card :=
    card_le_card (image_subset_image hSH)
  have ht : (0 : ℝ) < (H.image f).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨f x, mem_image_of_mem f (hSH hx)⟩)
  have hupper := fiber_le_of_balanced hH (hSH hx)
  have hlower := fiber_ge_of_balanced hS hx
  apply (mul_le_mul_iff_right₀ ht).mp
  calc
    _ = θ * (((H.filter (fun y => f y = f x)).card : ℝ) * (H.image f).card) := by ring
    _ ≤ θ * (A₀ * H.card) := mul_le_mul_of_nonneg_left hupper hθ
    _ = A₀ * (θ * H.card) := by ring
    _ ≤ A₀ * S.card := mul_le_mul_of_nonneg_left hret hA₀
    _ ≤ A₀ * (A₁ * (S.image f).card * (S.filter (fun y => f y = f x)).card) :=
      mul_le_mul_of_nonneg_left hlower hA₀
    _ ≤ A₀ * (A₁ * (H.image f).card * (S.filter (fun y => f y = f x)).card) := by
      gcongr
    _ = _ := by ring

/-- One degree layer retains a small power of all original labels, and it is
a union of WHOLE fine fibers. The fine degrees in this source layer have an
absolute comparability constant. -/
theorem exists_whole_fiber_degree_layer (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∀ {X L : Type} [DecidableEq X] [DecidableEq L],
      ∀ (H : Finset X) (f : X → L), H.Nonempty → (H.card : ℝ) ≤ ρ ^ (-7 : ℝ) →
      ∃ U ⊆ H, U.Nonempty ∧ ρ ^ ε * (H.card : ℝ) ≤ U.card ∧
        Balanced U f (4 / 3) ∧
        ∀ x ∈ U, leafFiber U f x = leafFiber H f x := by
  obtain ⟨D, hD, hbudget⟩ := regularization_color_budget hε 1
  refine ⟨min D 1, lt_min hD zero_lt_one, min_le_right _ _, ?_⟩
  intro ρ hρ hρD X L _ _ H f hH hcard
  have hρ1 : ρ ≤ 1 := hρD.trans (min_le_right _ _)
  obtain ⟨q, hq, hqbound, color, hcolor⟩ := hbudget ρ H.card hρ hρ1
    (hρD.trans (min_le_left _ _)) (card_pos.mpr hH) hcard
  simp only [pow_one] at hqbound
  obtain ⟨k, hk⟩ := weighted_color hq H
    (fun x => color (leafFiber H f x).card) (fun _ => 1)
  let U := H.filter (fun x => color (leafFiber H f x).card = k)
  have hUH : U ⊆ H := filter_subset _ _
  have hmass : (H.card : ℝ) ≤ (q : ℝ) * U.card := by
    have hmassN : H.card ≤ q * U.card := by
      have hmassE : (H.card : ENNReal) ≤ (q : ENNReal) * U.card := by
        simpa only [sum_const, nsmul_eq_mul, mul_one] using hk
      exact_mod_cast hmassE
    exact_mod_cast hmassN
  have hU : U.Nonempty := by
    apply card_pos.mp
    by_contra hn
    have he : U.card = 0 := by omega
    have hHp : (0 : ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hH)
    rw [he, Nat.cast_zero, mul_zero] at hmass
    linarith
  have hwhole (x : X) (hx : x ∈ U) : leafFiber U f x = leafFiber H f x := by
    ext y
    simp only [leafFiber, mem_filter]
    constructor
    · exact fun h => ⟨hUH h.1, h.2⟩
    · intro h
      have he : leafFiber H f y = leafFiber H f x := by
        ext z
        simp only [leafFiber, mem_filter, h.2]
      refine ⟨mem_filter.mpr ⟨h.1, ?_⟩, h.2⟩
      rw [he]
      exact (mem_filter.mp hx).2
  refine ⟨U, hUH, hU, ?_, ?_, hwhole⟩
  · calc
      ρ ^ ε * (H.card : ℝ) ≤ ρ ^ ε * ((q : ℝ) * U.card) := by gcongr
      _ ≤ ρ ^ ε * (ρ ^ (-ε) * U.card) := by gcongr
      _ = U.card := by rw [← mul_assoc, ← Real.rpow_add hρ]; simp
  · intro x hx y hy
    rw [hwhole x hx, hwhole y hy]
    exact hcolor _ _ (leafFiber_pos f (hUH hx)) (leafFiber_card_le _ _ _)
      (leafFiber_pos f (hUH hy)) (leafFiber_card_le _ _ _)
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- At a fixed finite palette all joint incidence partitions can be balanced
on one retained set. Every surviving fine cloud retains a controlled fraction
of its ORIGINAL labels, which is what pays for its subsequent own-exponent law. -/
theorem exists_joint_refinement (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∃ D : ℝ, 0 < D ∧ D ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ D →
      ∀ {X L I : Type} [DecidableEq X] [DecidableEq L] [Fintype I] [DecidableEq I]
        {Y : I → Type} [∀ i, DecidableEq (Y i)], Fintype.card I ≤ B →
      ∀ (H : Finset X) (fine : X → L) (f : ∀ i, X → Y i),
      H.Nonempty → (H.card : ℝ) ≤ ρ ^ (-7 : ℝ) →
      ∃ S ⊆ H, S.Nonempty ∧ ρ ^ (2 * ε) * (H.card : ℝ) ≤ S.card ∧
        Balanced S fine (ρ ^ (-ε)) ∧ (∀ i, Balanced S (f i) (ρ ^ (-ε))) ∧
        ∀ x ∈ S, ρ ^ (3 * ε) * (leafFiber H fine x).card ≤
          (leafFiber S fine x).card := by
  classical
  obtain ⟨D₁, hD₁, hD₁1, hlayer⟩ := exists_whole_fiber_degree_layer ε hε
  obtain ⟨D₂, hD₂, hD₂1, hreg⟩ := regularize_finite_partitions_power ε hε (B + 1)
  obtain ⟨D₃, hD₃, hsmall⟩ :=
    Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_slab_local_linearity.exists_small_rpow
      hε (by norm_num : (0 : ℝ) < 3 / 4)
  refine ⟨min D₁ (min D₂ D₃), by positivity, (min_le_left _ _).trans hD₁1, ?_⟩
  intro ρ hρ hρD X L I _ _ _ _ Y _ hIB H fine f hH hcard
  obtain ⟨U, hUH, hU, hUret, hUbal, hwhole⟩ :=
    hlayer ρ hρ (hρD.trans (min_le_left _ _)) H fine hH hcard
  let Y' : Option I → Type := fun o => Option.elim o L Y
  let f' : ∀ o : Option I, X → Y' o := fun o => match o with
    | none => fine
    | some i => f i
  have hcardU : (U.card : ℝ) ≤ ρ ^ (-7 : ℝ) :=
    (Nat.cast_le.mpr (card_le_card hUH)).trans hcard
  have hIB' : Fintype.card (Option I) ≤ B + 1 := by simpa using Nat.add_le_add_right hIB 1
  obtain ⟨S, hSU, hS, hSret, hbal⟩ :=
    hreg ρ hρ (hρD.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hIB' U hU hcardU f'
  have hfine : Balanced S fine (ρ ^ (-ε)) := hbal none
  have hret : ρ ^ (2 * ε) * (H.card : ℝ) ≤ S.card := by
    calc
      _ = ρ ^ ε * (ρ ^ ε * (H.card : ℝ)) := by rw [← mul_assoc, ← Real.rpow_add hρ]; congr 2; ring
      _ ≤ ρ ^ ε * U.card := by gcongr
      _ ≤ S.card := hSret
  refine ⟨S, hSU.trans hUH, hS, hret, hfine, (fun i => hbal (some i)), ?_⟩
  intro x hx
  have hlocal := balanced_retention_per_fiber hSU (Real.rpow_nonneg hρ.le ε)
    (by norm_num : (0 : ℝ) ≤ 4 / 3) (Real.rpow_nonneg hρ.le (-ε)) hUbal hfine hSret hx
  have hlocal' : ρ ^ ε * (leafFiber U fine x).card ≤
      (4 / 3) * ρ ^ (-ε) * (leafFiber S fine x).card := by
    convert hlocal using 1 <;> congr 2 <;> congr 1 <;> ext z <;> simp only [leafFiber, mem_filter]
  rw [hwhole x (hSU hx)] at hlocal'
  have hp := mul_le_mul_of_nonneg_left hlocal' (Real.rpow_nonneg hρ.le ε)
  have hp' : ρ ^ (2 * ε) * (leafFiber H fine x).card ≤
      (4 / 3) * (leafFiber S fine x).card := by
    convert hp using 1 <;> rw [← mul_assoc]
    · rw [← Real.rpow_add hρ]
      congr 2
      ring
    · rw [show ρ ^ ε * ((4 / 3) * ρ ^ (-ε)) = 4 / 3 by
        calc
          _ = (4 / 3) * (ρ ^ ε * ρ ^ (-ε)) := by ring
          _ = _ := by rw [← Real.rpow_add hρ]; simp]
  have hsmallρ : ρ ^ ε ≤ 3 / 4 :=
    hsmall ρ hρ (hρD.trans ((min_le_right _ _).trans (min_le_right _ _)))
  calc
    _ = ρ ^ ε * (ρ ^ (2 * ε) * (leafFiber H fine x).card) := by
      rw [← mul_assoc, ← Real.rpow_add hρ]
      congr 2
      ring
    _ ≤ ρ ^ ε * ((4 / 3) * (leafFiber S fine x).card) := by gcongr
    _ ≤ (3 / 4) * ((4 / 3) * (leafFiber S fine x).card) := by gcongr
    _ = _ := by ring

end Submission.Lib.BR3CloudSelection
