/-
Written by session x0839 for o210, from the supplied paper (Section 7, "One finite
affine-block law": one common event of uniform original surprises for a finite list of
tests, imposed before the base cell and the core are selected) and Mathlib, on top of
this tree's conditional pair events and coarse cell selection (relocated from
o134/x0483; written there by x0145 and x0559).

The frozen finite law from ORIGINAL sampled-surprise tails of a fixed finite list of
tests on one finite law: grouped coordinate prefixes at a mesh of depths (two-sided),
time and normal prefixes (lower centers), and the tied dyadic children of the label
pair between mesh levels (lower centers), together with small original pair
information and grouped coordinate multiinformation conditional on a base observation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlockLaw
import Submission.Obl.br3_selected_profile_affine_block_laws.ConditionalPairSurpriseEvents
import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseBlockCellSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockFromSurprises
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks

open Finset MeasureTheory
open Submission.Lib.BR3FiniteCore
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
open Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile.FiniteBlocks
open scoped Classical

/-- The finite list of frozen tests: grouped coordinate prefixes `(i, k)`, time and
normal prefixes `(j, k)`, and tied dyadic children indexed by `T` (through a map to
pairs of mesh levels `(k₀, k₁)`; `T` may be empty when the clocks are distinct). -/
abbrev FrozenTest (n N : ℕ) (T : Type) :=
  (Fin n × Fin (N + 1)) ⊕ (Fin 2 × Fin (N + 1)) ⊕ T

/-- The least label in the dyadic square of `θ` at level `b`. -/
noncomputable def squareRep {nl : ℕ} (g e : Fin nl → ℝ) (b : ℕ) (θ : Fin nl) : Fin nl :=
  (univ.filter (fun θ' => dyadicSquare b (g θ') (e θ') = dyadicSquare b (g θ) (e θ))).min'
    ⟨θ, by simp⟩

theorem squareRep_mem {nl : ℕ} (g e : Fin nl → ℝ) (b : ℕ) (θ : Fin nl) :
    dyadicSquare b (g (squareRep g e b θ)) (e (squareRep g e b θ)) = dyadicSquare b (g θ) (e θ) := by
  have h := min'_mem (univ.filter (fun θ' => dyadicSquare b (g θ') (e θ') = dyadicSquare b (g θ) (e θ)))
    ⟨θ, by simp⟩
  exact (mem_filter.mp h).2

theorem squareRep_eq_iff {nl : ℕ} (g e : Fin nl → ℝ) (b : ℕ) (θ θ' : Fin nl) :
    squareRep g e b θ' = squareRep g e b θ ↔
      dyadicSquare b (g θ') (e θ') = dyadicSquare b (g θ) (e θ) := by
  constructor
  · intro h
    rw [← squareRep_mem g e b θ', ← squareRep_mem g e b θ, h]
  · intro h
    unfold squareRep
    congr 1
    ext θ''
    simp only [mem_filter, mem_univ, true_and, h]

/-- One integer, coded as a vector. -/
def encodeZ (b : ℤ) : Fin 4 → ℤ := fun j => if j = 0 then b else 0

/-- One integer pair, coded as a vector. -/
def encodeZZ (q : ℤ × ℤ) : Fin 4 → ℤ := fun j => if j = 0 then q.1 else if j = 1 then q.2 else 0

theorem encodeZ_injective : Function.Injective encodeZ := by
  intro a b h
  simpa [encodeZ] using congrFun h 0

theorem encodeZZ_injective : Function.Injective encodeZZ := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [encodeZZ, ite_true, show (1 : Fin 4) ≠ 0 by decide, ite_false] at h0 h1
  exact Prod.ext h0 h1

/-- The parent of a frozen test, recoded on `Fin (nl + 1)`: the label for coordinate
tests, nothing for parameter tests, and the coarser dyadic square for tied tests. -/
noncomputable def frozenTestParent {np nl n N : ℕ} {T : Type}
    (tied : T → Fin (N + 1) × Fin (N + 1)) (ρ : ℝ) (g e : Fin nl → ℝ) :
    FrozenTest n N T → Fin np × Fin nl → Fin (nl + 1)
  | .inl _ => fun u => u.2.succ
  | .inr (.inl _) => fun _ => 0
  | .inr (.inr t) => fun u => (squareRep g e (meshLevel ρ N (tied t).1) u.2).succ

/-- The child of a frozen test. -/
noncomputable def frozenTestChild {np nl n N : ℕ} {T : Type}
    (tied : T → Fin (N + 1) × Fin (N + 1)) (r : Fin 4 → Fin n) (ρ : ℝ)
    (y : Fin np → Fin 4 → ℝ) (g e : Fin nl → ℝ) : FrozenTest n N T → Fin np × Fin nl → (Fin 4 → ℤ)
  | .inl ik => fun u =>
      groupBins r ik.1 (blockPrefixRadius ρ N ik.2) (frozenShear (y u.1) (g u.2) (e u.2))
  | .inr (.inl jk) => fun u => encodeZ (bin (blockPrefixRadius ρ N jk.2) (![g, e] jk.1 u.2))
  | .inr (.inr t) => fun u => encodeZZ (dyadicSquare (meshLevel ρ N (tied t).2) (g u.2) (e u.2))

/-! ### Surprise bands on one finite pair law -/

section Bands

variable {np nl : ℕ}

/-- Coordinate-type surprise bands for an arbitrary child alphabet. -/
theorem coordinate_surprise_mass_bounds' {T : Type} [DecidableEq T]
    (q : Fin np → Fin nl → ℝ) (hq : ∀ P θ, 0 ≤ q P θ) {ρ a η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (G : Fin np → Fin nl → T) (ω : Fin np × Fin nl) (hω : 0 < q ω.1 ω.2)
    (hbin : |rawObservationSurprise ρ (Function.uncurry q) (fun u => u.2.succ)
      (fun u => G u.1 u.2) ω - a| ≤ η) :
    ρ ^ (a + η) * labelMarginal q ω.2 ≤ colMass q ω.2 (fun P => G P ω.2) (G ω.1 ω.2) ∧
      colMass q ω.2 (fun P => G P ω.2) (G ω.1 ω.2) ≤ ρ ^ (a - η) * labelMarginal q ω.2 := by
  have hcongr := rawObservationSurprise_congr_partitions ρ (Function.uncurry q)
    (fun u : Fin np × Fin nl => u.2.succ) (fun u => G u.1 u.2) Prod.snd (fun u => G u.1 u.2)
    (fun a b => by simp only [Fin.succ_inj]) (fun a b => Iff.rfl) ω
  rw [hcongr] at hbin
  have hb := rawObservationSurprise_mass_bounds (Function.uncurry q) (fun u => hq u.1 u.2)
    hρ hρ1 Prod.snd (fun u => G u.1 u.2) ω hω hbin
  have hparent : fiberMass (Function.uncurry q) Prod.snd ω.2 = labelMarginal q ω.2 := by
    rw [← finiteCore_fiberIn_eq_information]
    exact fiberIn_label_table q ω.2
  have hjoint : fiberMass (Function.uncurry q) (fun u => (u.2, G u.1 u.2)) (ω.2, G ω.1 ω.2) =
      colMass q ω.2 (fun P => G P ω.2) (G ω.1 ω.2) := by
    rw [← finiteCore_fiberIn_eq_information]
    exact fiberIn_coordinate_table q G ω.2 (G ω.1 ω.2)
  rw [hparent, hjoint] at hb
  exact hb

/-- Label-observation surprise bands with no parent. -/
theorem label_surprise_mass_upper {T : Type} [DecidableEq T]
    (q : Fin np → Fin nl → ℝ) (hq : ∀ P θ, 0 ≤ q P θ) (hq1 : ∑ P, ∑ θ, q P θ = 1)
    {ρ a η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (G : Fin nl → T) (ω : Fin np × Fin nl) (hω : 0 < q ω.1 ω.2)
    (hbin : |rawObservationSurprise ρ (Function.uncurry q) (fun _ => (0 : Fin (nl + 1)))
      (fun u => G u.2) ω - a| ≤ η) :
    fiberIn (labelMarginal q) univ G (G ω.2) ≤ ρ ^ (a - η) := by
  have hcongr := rawObservationSurprise_congr_partitions ρ (Function.uncurry q)
    (fun _ : Fin np × Fin nl => (0 : Fin (nl + 1))) (fun u => G u.2) (fun _ => ()) (fun u => G u.2)
    (fun a b => by simp) (fun a b => Iff.rfl) ω
  rw [hcongr] at hbin
  have hb := (rawObservationSurprise_mass_bounds (Function.uncurry q) (fun u => hq u.1 u.2)
    hρ hρ1 (fun _ => ()) (fun u => G u.2) ω hω hbin).2
  have hparent : fiberMass (Function.uncurry q) (fun _ => ()) () = 1 := by
    simpa only [fiberMass, ite_true, Fintype.sum_prod_type, Function.uncurry_apply_pair] using hq1
  have hjoint : fiberMass (Function.uncurry q) (fun u => ((), G u.2)) ((), G ω.2) =
      fiberIn (labelMarginal q) univ G (G ω.2) := by
    have heq : fiberMass (Function.uncurry q) (fun u => ((), G u.2)) ((), G ω.2) =
        fiberMass (Function.uncurry q) (fun u => G u.2) (G ω.2) := by
      unfold fiberMass
      apply sum_congr rfl
      intro u _
      by_cases hb : G u.2 = G ω.2 <;>
        simp only [Prod.mk.injEq, hb, true_and, and_true, and_false, ite_true, ite_false]
    rw [heq, ← finiteCore_fiberIn_eq_information]
    exact fiberIn_label_observation_table q G (G ω.2)
  rw [hparent, hjoint, mul_one] at hb
  exact hb

/-- Conditional label-observation surprise bands: a finer label observation given a
coarser one which it determines. -/
theorem label_child_surprise_mass_upper {T T' : Type} [DecidableEq T] [DecidableEq T']
    (q : Fin np → Fin nl → ℝ) (hq : ∀ P θ, 0 ≤ q P θ)
    {ρ a η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (G₀ : Fin nl → T) (G₁ : Fin nl → T') (decode : T' → T) (hdec : ∀ θ, G₀ θ = decode (G₁ θ))
    (par : Fin nl → Fin (nl + 1)) (hpar : ∀ θ θ', par θ' = par θ ↔ G₀ θ' = G₀ θ)
    (ω : Fin np × Fin nl) (hω : 0 < q ω.1 ω.2)
    (hbin : |rawObservationSurprise ρ (Function.uncurry q) (fun u => par u.2)
      (fun u => G₁ u.2) ω - a| ≤ η) :
    fiberIn (labelMarginal q) univ G₁ (G₁ ω.2) ≤
      ρ ^ (a - η) * fiberIn (labelMarginal q) univ G₀ (G₀ ω.2) := by
  have hb := (rawObservationSurprise_mass_bounds (Function.uncurry q) (fun u => hq u.1 u.2)
    hρ hρ1 (fun u => par u.2) (fun u => G₁ u.2) ω hω hbin).2
  have hparent : fiberMass (Function.uncurry q) (fun u => par u.2) (par ω.2) =
      fiberIn (labelMarginal q) univ G₀ (G₀ ω.2) := by
    have heq : fiberMass (Function.uncurry q) (fun u => par u.2) (par ω.2) =
        fiberMass (Function.uncurry q) (fun u => G₀ u.2) (G₀ ω.2) := by
      unfold fiberMass
      apply sum_congr rfl
      intro u _
      by_cases hb : G₀ u.2 = G₀ ω.2
      · have h' : par u.2 = par ω.2 := (hpar ω.2 u.2).mpr hb
        simp only [hb, h', ite_true]
      · have h' : ¬ par u.2 = par ω.2 := fun h => hb ((hpar ω.2 u.2).mp h)
        simp only [hb, h', ite_false]
    rw [heq, ← finiteCore_fiberIn_eq_information]
    exact fiberIn_label_observation_table q G₀ (G₀ ω.2)
  have hjoint : fiberMass (Function.uncurry q) (fun u => (par u.2, G₁ u.2)) (par ω.2, G₁ ω.2) =
      fiberIn (labelMarginal q) univ G₁ (G₁ ω.2) := by
    have heq : fiberMass (Function.uncurry q) (fun u => (par u.2, G₁ u.2)) (par ω.2, G₁ ω.2) =
        fiberMass (Function.uncurry q) (fun u => G₁ u.2) (G₁ ω.2) := by
      unfold fiberMass
      apply sum_congr rfl
      intro u _
      by_cases hb : G₁ u.2 = G₁ ω.2
      · have h0 : G₀ u.2 = G₀ ω.2 := by rw [hdec, hdec ω.2, hb]
        have h' : par u.2 = par ω.2 := (hpar ω.2 u.2).mpr h0
        simp only [Prod.mk.injEq, hb, h', and_self, ite_true]
      · simp only [Prod.mk.injEq, hb, and_false, ite_false]
    rw [heq, ← finiteCore_fiberIn_eq_information]
    exact fiberIn_label_observation_table q G₁ (G₁ ω.2)
  rw [hparent, hjoint] at hb
  exact hb

end Bands

/-! ### Bands on the common event -/

/-- Uniform surprises of all frozen tests on `H`, with centers near the frozen
exponents, give the frozen bands with constant `ρ^(-2η)` and lower loss `2η`. -/
theorem frozenBlockBands_of_surprises {np nl n N : ℕ} {T : Type}
    (tied : T → Fin (N + 1) × Fin (N + 1))
    (q : Fin np → Fin nl → ℝ) (hq : ∀ P θ, 0 ≤ q P θ) (hq1 : ∑ P, ∑ θ, q P θ = 1)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (r : Fin 4 → Fin n) (A : Fin n → ℝ) {s σ : ℝ}
    (y : Fin np → Fin 4 → ℝ) (g e : Fin nl → ℝ) (H : Finset (Fin np × Fin nl))
    (center : FrozenTest n N T → ℝ)
    (hgroup : ∀ i k, |center (.inl (i, k)) - A i * blockPrefixDepth N k| ≤ η)
    (hparam : ∀ j k, (![s, σ] : Fin 2 → ℝ) j * blockPrefixDepth N k - η ≤ center (.inr (.inl (j, k))))
    (htied : ∀ t, (tied t).1 ≤ (tied t).2 →
      s * (blockPrefixDepth N (tied t).2 - blockPrefixDepth N (tied t).1) - η ≤ center (.inr (.inr t)))
    (hcover : r 1 = r 2 → ∀ k₀ k₁ : Fin (N + 1), k₀ ≤ k₁ → ∃ t, tied t = (k₀, k₁))
    (hgood : ∀ u ∈ H, ∀ test, |rawObservationSurprise ρ (Function.uncurry q)
      (frozenTestParent tied ρ g e test) (frozenTestChild tied r ρ y g e test) u - center test| ≤ η) :
    FrozenBlockBands q ρ y g e H r A s σ N (ρ ^ (-(2 * η))) (2 * η) := by
  have hpowR (a : ℝ) (k : Fin (N + 1)) (c : ℝ) :
      ρ ^ (a * blockPrefixDepth N k + c) = ρ ^ c * blockPrefixRadius ρ N k ^ a := by
    rw [blockPrefixRadius, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ]
    congr 1
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- grouped upper bands
    intro i k ω hω hpos
    have hb := (coordinate_surprise_mass_bounds' q hq hρ hρ1
      (fun P θ => groupBins r i (blockPrefixRadius ρ N k) (frozenShear (y P) (g θ) (e θ))) ω hpos
      (hgood ω hω (.inl (i, k)))).2
    have hc := abs_le.mp (hgroup i k)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (labelMarginal_nonneg hq ω.2))
    rw [← hpowR]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hc.1])
  · -- grouped lower bands
    intro i k ω hω hpos
    have hb := (coordinate_surprise_mass_bounds' q hq hρ hρ1
      (fun P θ => groupBins r i (blockPrefixRadius ρ N k) (frozenShear (y P) (g θ) (e θ))) ω hpos
      (hgood ω hω (.inl (i, k)))).1
    have hc := abs_le.mp (hgroup i k)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (labelMarginal_nonneg hq ω.2)) hb
    rw [← hpowR]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hc.2])
  · -- time bands
    intro k ω hω hpos
    have hg := hgood ω hω (.inr (.inl (0, k)))
    rw [rawObservationSurprise_congr_partitions ρ (Function.uncurry q)
      (frozenTestParent tied ρ g e (.inr (.inl (0, k))))
      (frozenTestChild tied r ρ y g e (.inr (.inl (0, k))))
      (fun _ => (0 : Fin (nl + 1))) (fun u => bin (blockPrefixRadius ρ N k) (g u.2))
      (fun a b => Iff.rfl) (fun a b => encodeZ_injective.eq_iff) ω] at hg
    have hb := label_surprise_mass_upper q hq hq1 hρ hρ1
      (fun θ => bin (blockPrefixRadius ρ N k) (g θ)) ω hpos hg
    refine hb.trans ?_
    rw [← hpowR]
    have hp := hparam 0 k
    simp only [Matrix.cons_val_zero] at hp
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hp])
  · -- normal bands
    intro k ω hω hpos
    have hg := hgood ω hω (.inr (.inl (1, k)))
    rw [rawObservationSurprise_congr_partitions ρ (Function.uncurry q)
      (frozenTestParent tied ρ g e (.inr (.inl (1, k))))
      (frozenTestChild tied r ρ y g e (.inr (.inl (1, k))))
      (fun _ => (0 : Fin (nl + 1))) (fun u => bin (blockPrefixRadius ρ N k) (e u.2))
      (fun a b => Iff.rfl) (fun a b => encodeZ_injective.eq_iff) ω] at hg
    have hb := label_surprise_mass_upper q hq hq1 hρ hρ1
      (fun θ => bin (blockPrefixRadius ρ N k) (e θ)) ω hpos hg
    refine hb.trans ?_
    rw [← hpowR]
    have hp := hparam 1 k
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hp
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hp])
  · -- tied dyadic bands
    intro hr k₀ k₁ hk ω hω hpos
    obtain ⟨t, ht⟩ := hcover hr k₀ k₁ hk
    have hg := hgood ω hω (.inr (.inr t))
    have hlev : meshLevel ρ N k₀ ≤ meshLevel ρ N k₁ := meshLevel_mono hρ hρ1 hk
    rw [rawObservationSurprise_congr_partitions ρ (Function.uncurry q)
      (frozenTestParent tied ρ g e (.inr (.inr t)))
      (frozenTestChild tied r ρ y g e (.inr (.inr t)))
      (frozenTestParent tied ρ g e (.inr (.inr t)))
      (fun u => dyadicSquare (meshLevel ρ N k₁) (g u.2) (e u.2))
      (fun a b => Iff.rfl) (fun a b => by
        simp only [frozenTestChild, ht, encodeZZ_injective.eq_iff]) ω] at hg
    have hb := label_child_surprise_mass_upper q hq hρ hρ1
      (fun θ => dyadicSquare (meshLevel ρ N k₀) (g θ) (e θ))
      (fun θ => dyadicSquare (meshLevel ρ N k₁) (g θ) (e θ))
      (squareParent (meshLevel ρ N k₁ - meshLevel ρ N k₀))
      (fun θ => dyadicSquare_nested (g θ) (e θ) hlev)
      (fun θ => (squareRep g e (meshLevel ρ N k₀) θ).succ)
      (fun θ θ' => by rw [Fin.succ_inj]; exact squareRep_eq_iff g e _ θ θ') ω hpos
      (by simpa only [frozenTestParent, ht] using hg)
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (fiberIn_nonneg (labelMarginal_nonneg hq) _ _ _))
    have hc := htied t (by rw [ht]; exact hk)
    rw [ht] at hc
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by simp only at hc; linarith only [hc])

/-! ### The frozen finite law from original surprise tails -/

/-- The frozen finite law at precision `ρ` and loss `κ ≥ 16η`, from ONE original finite
law: small original pair information and grouped coordinate multiinformation given the
base observation, and small original sampled-surprise tails of the frozen tests around
centers near the frozen exponents. The base cell and the common core are selected
internally. -/
theorem finiteAffineBlockLaw_of_tails
    {Ω J : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    {np nl n N : ℕ} {T : Type} [Fintype T] (tied : T → Fin (N + 1) × Fin (N + 1))
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (hn : 0 < n) (hn4 : n ≤ 4) (r : Fin 4 → Fin n) (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 4)
    {s σ : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (y : Fin np → Fin 4 → ℝ) (g e : Fin nl → ℝ)
    (hy : ∀ P j, |y P j| ≤ 1 / 4) (hge : ∀ θ, |g θ| ≤ 1 / 4 ∧ |e θ| ≤ 1 / 4)
    {ρ η κ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 16 * η ≤ κ)
    (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (center : FrozenTest n N T → ℝ)
    (hgroup : ∀ i k, |center (.inl (i, k)) - A i * blockPrefixDepth N k| ≤ η)
    (hparam : ∀ j k, (![s, σ] : Fin 2 → ℝ) j * blockPrefixDepth N k - η ≤ center (.inr (.inl (j, k))))
    (htied : ∀ t, (tied t).1 ≤ (tied t).2 →
      s * (blockPrefixDepth N (tied t).2 - blockPrefixDepth N (tied t).1) - η ≤ center (.inr (.inr t)))
    (hcover : r 1 = r 2 → ∀ k₀ k₁ : Fin (N + 1), k₀ ≤ k₁ → ∃ t, tied t = (k₀, k₁))
    (error : FrozenTest n N T → ℝ) (herrors : ∑ test, error test ≤ η / 64)
    (hinfo : information (tableMeasure p) particle label base +
      conditionalCoordinateMultiInformation p base particle label
        (fun i P θ => finiteCoreCoordinateCode (frozenGroupCode r ρ y g e) i (P, θ)) ≤
        (η / 64) * Real.log (1 / ρ))
    (htails : ∀ test : FrozenTest n N T,
      (∑ ω, if η < |rawObservationSurprise ρ p
        (fun v => (base v, frozenTestParent tied ρ g e test (particle v, label v)))
        (fun v => frozenTestChild tied r ρ y g e test (particle v, label v)) ω - center test|
        then p ω else 0) ≤ error test)
    (hbig : 81 ≤ ρ ^ (-(2 * η))) (hfloor : ρ ^ (2 * η) * ((n : ℝ) + N + 3) ≤ 1 / 8)
    (hlog : 16 ≤ η * Real.log (1 / ρ)) :
    FiniteAffineBlockLaw n r A s σ ρ κ := by
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  let H := fun e' => conditionalPairSurpriseEvent p base particle label ρ
    (frozenTestParent (np := np) tied ρ g e) (frozenTestChild tied r ρ y g e) center (fun _ => η) e'
  have hgood := conditionalPairSurpriseEvent_mass_lower p hp hp1 base particle label ρ
    (frozenTestParent (np := np) tied ρ g e) (frozenTestChild tied r ρ y g e) center (fun _ => η)
    error htails
  obtain ⟨c, _hc, _hc', hD, hM⟩ := exists_coarse_block_cell p hp hp1 base particle label
    (fun i P θ => finiteCoreCoordinateCode (frozenGroupCode r ρ y g e) i (P, θ)) H
    (L := Real.log (1 / ρ)) (d := η / 64) (ζ := ∑ test, error test) hell hinfo hgood
  let q := completeFiberTable p base particle label c
  have hq : ∀ P θ, 0 ≤ q P θ := observationTransportTable_nonneg (completeFiberLaw p base c)
    (completeFiberLaw_nonneg p hp base c) particle label
  have hq1 : ∑ P, ∑ θ, q P θ = 1 := observationTransportTable_prob (completeFiberLaw p base c)
    (completeFiberLaw_prob p hp1 base c) particle label
  have hbands : FrozenBlockBands q ρ y g e (H c) r A s σ N (ρ ^ (-(2 * η))) (2 * η) := by
    apply frozenBlockBands_of_surprises tied q hq hq1 hρ hρ1 r A y g e (H c) center hgroup hparam
      htied hcover
    intro u hu test
    exact (mem_filter.mp hu).2 test
  have hmass : 3 / 4 ≤ setMass (Function.uncurry q) (H c) := by
    have h := hM
    linarith only [h, herrors, hη1]
  have hdiv : blockPairDivergence q + groupedBlockDivergence q (frozenGroupCode r ρ y g e) ≤
      (η / 8) * Real.log (1 / ρ) := by
    refine hD.trans ?_
    apply mul_le_mul_of_nonneg_right _ hell.le
    linarith only [herrors]
  refine finiteAffineBlockLaw_of_bands hn hn4 q hq hq1 r A hA hs hσ y g e hy hge hρ hρ1
    (by linarith only [hη]) (by linarith only [hκ]) hN (by linarith only [hNη, hη]) (H c) hmass
    hbands hbig hfloor ?_
  have hpos : 0 < 2 * η * Real.log (1 / ρ) := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith only [hdiv, hlog]

/-! ### Along a sequence of finite laws -/

open Filter Topology in
/-- Along a sequence of finite laws at precisions `ρ l → 0`, with a FIXED finite test
list (mesh `N`, tied index `T`) and FIXED centers within `η` of the frozen exponents,
vanishing tails at threshold `η` and an eventual information budget `(η/64) log(1/ρ l)`
give the frozen finite law at `ρ l` with loss `κ ≥ 16η` for all large `l`. -/
theorem eventually_finiteAffineBlockLaw_of_tails
    {Ω J : ℕ → Type*} [∀ l, Fintype (Ω l)] [∀ l, MeasurableSpace (Ω l)]
    [∀ l, MeasurableSingletonClass (Ω l)] [∀ l, Fintype (J l)] [∀ l, DecidableEq (J l)]
    [∀ l, MeasurableSpace (J l)] [∀ l, MeasurableSingletonClass (J l)]
    {np nl : ℕ → ℕ} {n N : ℕ} {T : Type} [Fintype T] (tied : T → Fin (N + 1) × Fin (N + 1))
    (ρ : ℕ → ℝ) (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (p : ∀ l, Ω l → ℝ) (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (base : ∀ l, Ω l → J l) (particle : ∀ l, Ω l → Fin (np l)) (label : ∀ l, Ω l → Fin (nl l))
    (hn : 0 < n) (hn4 : n ≤ 4) (r : Fin 4 → Fin n) (A : Fin n → ℝ) (hA : ∀ i, 0 ≤ A i ∧ A i ≤ 4)
    {s σ : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (hσ : 0 ≤ σ ∧ σ ≤ 1)
    (y : ∀ l, Fin (np l) → Fin 4 → ℝ) (g e : ∀ l, Fin (nl l) → ℝ)
    (hy : ∀ᶠ l in atTop, ∀ P j, |y l P j| ≤ 1 / 4)
    (hge : ∀ᶠ l in atTop, ∀ θ, |g l θ| ≤ 1 / 4 ∧ |e l θ| ≤ 1 / 4)
    {η κ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκ : 16 * η ≤ κ) (hN : 0 < N) (hNη : 1 / (N : ℝ) ≤ η)
    (center : FrozenTest n N T → ℝ)
    (hgroup : ∀ i k, |center (.inl (i, k)) - A i * blockPrefixDepth N k| ≤ η)
    (hparam : ∀ j k, (![s, σ] : Fin 2 → ℝ) j * blockPrefixDepth N k - η ≤ center (.inr (.inl (j, k))))
    (htied : ∀ t, (tied t).1 ≤ (tied t).2 →
      s * (blockPrefixDepth N (tied t).2 - blockPrefixDepth N (tied t).1) - η ≤ center (.inr (.inr t)))
    (hcover : r 1 = r 2 → ∀ k₀ k₁ : Fin (N + 1), k₀ ≤ k₁ → ∃ t, tied t = (k₀, k₁))
    (hinfo : ∀ᶠ l in atTop, information (tableMeasure (p l)) (particle l) (label l) (base l) +
      conditionalCoordinateMultiInformation (p l) (base l) (particle l) (label l)
        (fun i P θ => finiteCoreCoordinateCode (frozenGroupCode r (ρ l) (y l) (g l) (e l)) i (P, θ)) ≤
          (η / 64) * Real.log (1 / ρ l))
    (htails : ∀ test : FrozenTest n N T, Tendsto (fun l =>
      ∑ ω, if η < |rawObservationSurprise (ρ l) (p l)
        (fun v => (base l v, frozenTestParent tied (ρ l) (g l) (e l) test (particle l v, label l v)))
        (fun v => frozenTestChild tied r (ρ l) (y l) (g l) (e l) test (particle l v, label l v)) ω -
          center test| then p l ω else 0) atTop (𝓝 0)) :
    ∀ᶠ l in atTop, FiniteAffineBlockLaw n r A s σ (ρ l) κ := by
  have hη64 : (0 : ℝ) < η / 64 := by positivity
  have hsum := tendsto_finsetSum (univ : Finset (FrozenTest n N T)) (fun test _ => htails test)
  simp only [sum_const_zero] at hsum
  have hell := Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim
  have hpow : Tendsto (fun l => ρ l ^ (2 * η)) atTop (𝓝 0) := by
    have h := hlim.rpow_const (p := 2 * η) (Or.inr (by positivity))
    rwa [Real.zero_rpow (by positivity)] at h
  have hsmall : (0 : ℝ) < min (1 / 81) (1 / (8 * ((n : ℝ) + N + 3))) := by
    apply lt_min (by norm_num)
    positivity
  filter_upwards [hy, hge, hsum.eventually (gt_mem_nhds hη64), hinfo,
    hell.eventually (eventually_ge_atTop (16 / η)), hpow.eventually (gt_mem_nhds hsmall)]
    with l hyl hgel herr hinf hlogl hpowl
  have hlogpos : 0 < Real.log (1 / ρ l) := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hp2 : 0 < ρ l ^ (2 * η) := Real.rpow_pos_of_pos (hρ l) _
  have hp81 : ρ l ^ (2 * η) ≤ 1 / 81 := hpowl.le.trans (min_le_left _ _)
  have hp8 : ρ l ^ (2 * η) ≤ 1 / (8 * ((n : ℝ) + N + 3)) := hpowl.le.trans (min_le_right _ _)
  refine finiteAffineBlockLaw_of_tails tied (p l) (hp l) (hp1 l) (base l) (particle l) (label l)
    hn hn4 r A hA hs hσ (y l) (g l) (e l) hyl hgel (hρ l) (hρ1 l) hη hη1 hκ hN hNη center hgroup
    hparam htied hcover _ herr.le hinf (fun test => le_rfl) ?_ ?_ ?_
  · rw [Real.rpow_neg (hρ l).le, le_inv_comm₀ (by norm_num) hp2]
    simpa only [one_div] using hp81
  · have hpos : (0 : ℝ) < 8 * ((n : ℝ) + N + 3) := by positivity
    rw [le_div_iff₀ hpos] at hp8
    linarith only [hp8]
  · have h := (div_le_iff₀ hη).mp hlogl
    linarith only [h]

end Submission.Obl.br3_selected_profile_affine_block_laws.FrozenBlocks
