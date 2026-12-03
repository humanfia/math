import Submission.Obl.br3_affine_block_law_closure_rules.TiedInterface
import Submission.Obl.br3_affine_block_law_closure_rules.GroupProducts
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleSelect

/-!
# Coarse time bins of a tied block law

Written by session x0840 for o211 (Mathlib and this tree's own code only), for
the scalar `Y` profile test of the supplied paper (Section 7, tied clocks:
`x > 0 ⇒ q ≥ s`).

The time coordinate `Y = o 1` of the middle group is binned at a coarse scale
`ℓ` through its finest bin: `cbin ℓ k a = ⌊ρ ⌊Y/ρ⌋ / ℓ⌋`. Coarse bins are thus
functions of the finest middle symbol, so the finest-scale group product of the
block law bounds every window of `X` and coarse `Y` bins.

* `card_cbin_le`: a label column meets at most `ρ^(-κ) ρ^(-q)` coarse bins.
* `light_mass_le`: light coarse bins carry little mass.
* `window_le`: the product bound for an `X` window and a set of coarse bins.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3FiniteCore

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- The coarse bin at scale `ℓ` of the time coordinate, read off its finest bin. -/
noncomputable def cbin (ℓ : ℝ) (k : Fin D.M) (a : Fin D.N) : ℤ :=
  ⌊ρ * ⌊D.o a k 1 / ρ⌋ / ℓ⌋

/-- The mass, in label column `k`, of the coarse bin of `a`. -/
noncomputable def cmass (ℓ : ℝ) (k : Fin D.M) (a : Fin D.N) : ℝ :=
  fiberMass (fun a' => D.π a' k) (D.cbin ℓ k) (D.cbin ℓ k a)

theorem cmass_nonneg (ℓ : ℝ) (k : Fin D.M) (a : Fin D.N) : 0 ≤ D.cmass ℓ k a :=
  fiberMass_nonneg (fun a' => D.nonneg a' k) _ _

theorem cmass_le (ℓ : ℝ) (k : Fin D.M) (a : Fin D.N) : D.cmass ℓ k a ≤ D.ν k := by
  unfold cmass fiberMass
  rw [D.marginal k]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a' _ _ => D.nonneg a' k)

theorem le_cmass (ℓ : ℝ) (k : Fin D.M) (a : Fin D.N) : D.π a k ≤ D.cmass ℓ k a := by
  unfold cmass fiberMass
  exact single_le_sum (f := fun a' => D.π a' k) (fun a' _ => D.nonneg a' k)
    (mem_filter.mpr ⟨mem_univ a, rfl⟩)

/-- Equal finest bins give equal coarse bins. -/
theorem cbin_eq_of_fine {ℓ : ℝ} {k : Fin D.M} {a a' : Fin D.N}
    (h : ⌊D.o a k 1 / ρ⌋ = ⌊D.o a' k 1 / ρ⌋) : D.cbin ℓ k a = D.cbin ℓ k a' := by
  unfold cbin; rw [h]

/-- The left end of the finest bin is within `ρ` below the coordinate. -/
theorem fine_left_bounds (hρ : 0 < ρ) (k : Fin D.M) (a : Fin D.N) :
    D.o a k 1 - ρ < ρ * ⌊D.o a k 1 / ρ⌋ ∧ ρ * ⌊D.o a k 1 / ρ⌋ ≤ D.o a k 1 := by
  have h1 := Int.floor_le (D.o a k 1 / ρ)
  have h2 := Int.lt_floor_add_one (D.o a k 1 / ρ)
  constructor
  · have : D.o a k 1 / ρ - 1 < ⌊D.o a k 1 / ρ⌋ := by linarith
    have h3 := mul_lt_mul_of_pos_left this hρ
    have : ρ * (D.o a k 1 / ρ - 1) = D.o a k 1 - ρ := by field_simp
    linarith
  · have h3 := mul_le_mul_of_nonneg_left h1 hρ.le
    have : ρ * (D.o a k 1 / ρ) = D.o a k 1 := by field_simp
    linarith

/-- A label column meets few coarse bins: they are read off the finest middle
symbols, whose number is controlled by the middle support count. -/
theorem card_cbin_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (k : Fin D.M) (hk : 0 < D.ν k)
    (ℓ : ℝ) (S : Finset (Fin D.N)) (hS : ∀ a ∈ S, 0 < D.π a k) :
    ((S.image (D.cbin ℓ k)).card : ℝ) ≤ ρ ^ (-κ) * ρ ^ (-q) := by
  classical
  have hsub : S ⊆ univ.filter (fun a => 0 < D.π a k) := fun a ha =>
    mem_filter.mpr ⟨mem_univ a, hS a ha⟩
  have hcomp : S.image (D.cbin ℓ k) =
      (S.image (fun a => (⌊D.o a k 1 / ρ⌋, ⌊D.o a k 2 / ρ⌋))).image
        (fun u : ℤ × ℤ => ⌊ρ * u.1 / ℓ⌋) := by
    rw [image_image]; rfl
  have h1 : ((S.image (D.cbin ℓ k)).card : ℝ) ≤
      ((univ.filter (fun a => 0 < D.π a k)).image
        (fun a => (⌊D.o a k 1 / ρ⌋, ⌊D.o a k 2 / ρ⌋))).card := by
    rw [hcomp]
    exact_mod_cast (card_image_le).trans (card_le_card (image_subset_image hsub))
  exact h1.trans (D.u_support k hk ρ le_rfl hρ1)

/-- Points of a label column lying in light coarse bins carry little mass. -/
theorem light_mass_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (k : Fin D.M) (hk : 0 < D.ν k)
    (ℓ θ : ℝ) (hθ : 0 ≤ θ) :
    ∑ a ∈ univ.filter (fun a => 0 < D.π a k ∧ D.cmass ℓ k a ≤ θ), D.π a k ≤
      ρ ^ (-κ) * ρ ^ (-q) * θ := by
  classical
  set S := univ.filter (fun a => 0 < D.π a k) with hSdef
  have hfilt : univ.filter (fun a => 0 < D.π a k ∧ D.cmass ℓ k a ≤ θ) =
      S.filter (fun a => fiberMass (fun a' => D.π a' k) (D.cbin ℓ k) (D.cbin ℓ k a) ≤ θ) := by
    rw [hSdef, filter_filter]; rfl
  rw [hfilt]
  refine (sum_light_le (fun a => D.nonneg a k) (D.cbin ℓ k) S hθ).trans ?_
  exact mul_le_mul_of_nonneg_right
    (D.card_cbin_le hρ hρ1 k hk ℓ S (fun a ha => (mem_filter.mp ha).2)) hθ

/-- Masked group symbols of the tied grouping. -/
theorem groupBins_zero_eq_iff (k : Fin D.M) (a b : Fin D.N) :
    D.groupBins k a 0 = D.groupBins k b 0 ↔ ⌊D.o a k 0 / ρ⌋ = ⌊D.o b k 0 / ρ⌋ := by
  rw [D.groupBins_eq_iff]
  constructor
  · intro h; exact h 0 rfl
  · intro h j hj
    fin_cases j <;> simp_all [tiedGroups]

theorem groupBins_one_eq_iff (k : Fin D.M) (a b : Fin D.N) :
    D.groupBins k a 1 = D.groupBins k b 1 ↔
      ⌊D.o a k 1 / ρ⌋ = ⌊D.o b k 1 / ρ⌋ ∧ ⌊D.o a k 2 / ρ⌋ = ⌊D.o b k 2 / ρ⌋ := by
  rw [D.groupBins_eq_iff]
  constructor
  · intro h; exact ⟨h 1 rfl, h 2 rfl⟩
  · intro h j hj
    fin_cases j <;> simp_all [tiedGroups]

/-- Fibers of an observation summed over a set of values. -/
theorem sum_fiberIn_eq {Ω S : Type*} [Fintype Ω] [DecidableEq S] (p : Ω → ℝ)
    (F : Ω → S) (T : Finset S) :
    ∑ t ∈ T, fiberIn p univ F t = ∑ ω ∈ univ.filter (fun ω => F ω ∈ T), p ω := by
  classical
  unfold fiberIn
  rw [← sum_fiberwise_of_maps_to (s := univ.filter (fun ω => F ω ∈ T)) (t := T) (g := F)
    (fun ω hω => (mem_filter.mp hω).2)]
  refine sum_congr rfl fun t ht => ?_
  rw [filter_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h ▸ ht, h⟩, fun h => h.2⟩

/-- Two reals in the same bin of width `ρ` are closer than `ρ`. -/
theorem abs_sub_lt_of_floor_eq {ρ t t' : ℝ} (hρ : 0 < ρ) (h : ⌊t / ρ⌋ = ⌊t' / ρ⌋) :
    |t - t'| < ρ := by
  have h1 := Int.floor_le (t / ρ)
  have h2 := Int.lt_floor_add_one (t / ρ)
  have h1' := Int.floor_le (t' / ρ)
  have h2' := Int.lt_floor_add_one (t' / ρ)
  rw [h] at h1 h2
  have e1 : t = t / ρ * ρ := by field_simp
  have e2 : t' = t' / ρ * ρ := by field_simp
  rw [abs_lt]
  constructor
  · rw [e1, e2]; nlinarith
  · rw [e1, e2]; nlinarith

/-- Fiber masses summed over a set of values. -/
theorem sum_fiberMass_eq {Ω S : Type*} [Fintype Ω] [DecidableEq S] (p : Ω → ℝ)
    (F : Ω → S) (T : Finset S) :
    ∑ t ∈ T, fiberMass p F t = ∑ ω ∈ univ.filter (fun ω => F ω ∈ T), p ω :=
  sum_fiberIn_eq p F T

/-- The product bound for an `X` window and a set of coarse time bins. -/
theorem window_le (hρ : 0 < ρ) (k : Fin D.M) (hk : 0 < D.ν k)
    (E : Finset (Fin D.N)) (z₀ R ℓ : ℝ) (C : Finset ℤ)
    (hEX : ∀ a ∈ E, |D.o a k 0 - z₀| ≤ R) (hEC : ∀ a ∈ E, D.cbin ℓ k a ∈ C) :
    (∑ a ∈ E, D.π a k) * D.ν k ≤
      ρ ^ (-κ) * (∑ a ∈ univ.filter (fun a => |D.o a k 0 - z₀| ≤ R + ρ), D.π a k) *
        (∑ c ∈ C, fiberMass (fun a => D.π a k) (D.cbin ℓ k) c) := by
  classical
  set p : Fin D.N → ℝ := fun a => D.π a k with hp
  have hp0 : ∀ a, 0 ≤ p a := fun a => D.nonneg a k
  let T : Fin 3 → Finset (Fin 4 → ℤ) := ![E.image (fun a => D.groupBins k a 0),
    (univ.filter (fun a => D.cbin ℓ k a ∈ C)).image (fun a => D.groupBins k a 1),
    univ.image (fun a => D.groupBins k a 2)]
  have hmain := mass_le_product p hp0 (D.groupBins k) (pow_nonneg (D.label_nonneg k) _)
    (D.groupBins_product k hk hρ) T E (by
      intro a ha _ i
      fin_cases i
      · exact mem_image_of_mem _ ha
      · exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ a, hEC a ha⟩)
      · exact mem_image_of_mem _ (mem_univ a))
  rw [Fin.prod_univ_three] at hmain
  simp only [sum_fiberIn_eq] at hmain
  -- the three factors
  have hX : ∑ a ∈ univ.filter (fun a => D.groupBins k a 0 ∈ T 0), p a ≤
      ∑ a ∈ univ.filter (fun a => |D.o a k 0 - z₀| ≤ R + ρ), p a := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbin := (D.groupBins_zero_eq_iff k b a).mp hab
    have hclose := abs_sub_lt_of_floor_eq hρ hbin
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    have hb' := hEX b hb
    calc |D.o a k 0 - z₀| = |(D.o a k 0 - D.o b k 0) + (D.o b k 0 - z₀)| := by ring_nf
      _ ≤ |D.o a k 0 - D.o b k 0| + |D.o b k 0 - z₀| := abs_add_le _ _
      _ ≤ R + ρ := by rw [abs_sub_comm] at hclose; linarith
  have hY : ∑ a ∈ univ.filter (fun a => D.groupBins k a 1 ∈ T 1), p a ≤
      ∑ c ∈ C, fiberMass p (D.cbin ℓ k) c := by
    rw [sum_fiberMass_eq]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hp0 a)
    intro a ha
    obtain ⟨b, hb, hab⟩ := mem_image.mp (mem_filter.mp ha).2
    have hbin := ((D.groupBins_one_eq_iff k b a).mp hab).1
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    rw [← D.cbin_eq_of_fine hbin]
    exact (mem_filter.mp hb).2
  have hZ : ∑ a ∈ univ.filter (fun a => D.groupBins k a 2 ∈ T 2), p a = D.ν k := by
    rw [D.marginal k]
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_univ, true_and, iff_true]
    exact mem_image_of_mem _ (mem_univ a)
  rw [hZ] at hmain
  have hν := D.label_nonneg k
  have hXnn : 0 ≤ ∑ a ∈ univ.filter (fun a => D.groupBins k a 0 ∈ T 0), p a :=
    sum_nonneg fun a _ => hp0 a
  have hYnn : 0 ≤ ∑ a ∈ univ.filter (fun a => D.groupBins k a 1 ∈ T 1), p a :=
    sum_nonneg fun a _ => hp0 a
  have hK : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
  have hn : (3 : ℕ) - 1 = 2 := rfl
  have hAB := mul_le_mul hX hY hYnn ((sum_nonneg fun a _ => hp0 a).trans hX)
  have hstep : (∑ a ∈ E, p a) * D.ν k * D.ν k ≤
      ρ ^ (-κ) * (∑ a ∈ univ.filter (fun a => |D.o a k 0 - z₀| ≤ R + ρ), p a) *
        (∑ c ∈ C, fiberMass p (D.cbin ℓ k) c) * D.ν k := by
    calc (∑ a ∈ E, p a) * D.ν k * D.ν k = (∑ a ∈ E, p a) * D.ν k ^ (3 - 1) := by ring
      _ ≤ _ := hmain
      _ ≤ ρ ^ (-κ) * ((∑ a ∈ univ.filter (fun a => |D.o a k 0 - z₀| ≤ R + ρ), p a) *
          (∑ c ∈ C, fiberMass p (D.cbin ℓ k) c) * D.ν k) := by
        refine mul_le_mul_of_nonneg_left ?_ hK
        exact mul_le_mul_of_nonneg_right hAB hν
      _ = _ := by ring
  exact le_of_mul_le_mul_right hstep hk

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
