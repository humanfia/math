-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/CapClasses.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o133, session x0474, branch x0474,
commit 270e36b1bcdeda3392531c0a2273622a918162ae, file Submission/Obl/br3_critical_rate_exclusion_of_normal_strip_l2/CapClasses.lean.
Earlier source attributions are preserved. Shared coordinate lemmas are
imported through aliases, and all packet systems are the accepted o110 type.
-/

/-
Adapted from this LOT tree, o084, session x0311, branch x0311 at a2d0eb6615d19eed2d988d06fd83f5d325a07bc9.
Source: Submission/Obl/br3_gevrey_unit_population_moment/Prelim/Classes.lean
The finite cap menu and greedy class API are retained with only namespace
and module path changes. Its greedy assignment calls the accepted library.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.Interface
import Submission.Lib.BR3PacketScore.CapClass

/-!
# Greedy cap classes for root caps (Lemma 9.4, concrete form)

Root caps are pairs of oriented rectangles, a velocity rectangle and a position rectangle
with the same orientation `U` and the same half-widths `ε^b, ε^a`, `0 ≤ b ≤ a ≤ H`.
For a finite population of atoms we run the greedy procedure of `Score/CapClass.lean`
on the finite menu of the *contents* of root caps whose depths lie on the mesh `ξ ℕ`.

* `greedy_classes_full`: the greedy assignment with the value formula and the two class
  properties;
* `card_capAtoms_class_le`: a class with maximum bin `(g - ξ, g]` meets *every* root cap
  (any depths, any orientation and centers) in at most `exp ((g + 2ξ - w(b,a)) ℓ)` atoms;
* `card_capAtoms_enlarged_le`: the same for the cap enlarged by a factor `C₁ ≥ 1`, with
  an extra factor `⌈C₁⌉^4`, by covering it with `⌈C₁⌉^4` root caps.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open Finset Submission.Lib.BR3PacketScore
open scoped Classical

section Greedy

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- The greedy assignment, with the value formula and the two class properties. -/
theorem greedy_classes_full [Nonempty ι] {ℓ : ℝ} (hℓ : 0 < ℓ) (menu : Finset ι)
    (cap : ι → Finset α) (w : ι → ℝ) (X : Finset α)
    (hcover : ∀ x ∈ X, ∃ F ∈ menu, x ∈ cap F) :
    ∃ (E : α → ι) (M : α → ℝ),
      (∀ x ∈ X, E x ∈ menu ∧ x ∈ cap (E x)) ∧
      (∀ x ∈ X, M x =
        Real.log ((X.filter (fun y => E y = E x)).card : ℝ) / ℓ + w (E x)) ∧
      ∀ g ξ : ℝ,
        (∀ F ∈ menu,
          ((X.filter (fun y => g - ξ < M y ∧ M y ≤ g)) ∩ cap F).Nonempty →
          Real.log (((X.filter (fun y => g - ξ < M y ∧ M y ≤ g)) ∩ cap F).card : ℝ) / ℓ
            + w F ≤ g) ∧
        (∀ x ∈ X.filter (fun y => g - ξ < M y ∧ M y ≤ g),
          X.filter (fun y => E y = E x) ⊆ X.filter (fun y => g - ξ < M y ∧ M y ≤ g) ∧
          g - ξ - w (E x) < Real.log ((X.filter (fun y => E y = E x)).card : ℝ) / ℓ) := by
  obtain ⟨E, M, ha, hb, hc⟩ := greedy_cap_assignment hℓ menu cap w X hcover
  refine ⟨E, M, ha, hb, fun g ξ => ⟨?_, ?_⟩⟩
  · intro F hF hne
    have hsub : (X.filter (fun y => g - ξ < M y ∧ M y ≤ g)) ∩ cap F ⊆
        (X.filter (fun y => M y ≤ g)) ∩ cap F := by
      intro y hy
      simp only [Finset.mem_inter, Finset.mem_filter] at hy ⊢
      exact ⟨⟨hy.1.1, hy.1.2.2⟩, hy.2⟩
    have hne' : ((X.filter (fun y => M y ≤ g)) ∩ cap F).Nonempty := hne.mono hsub
    calc
      _ ≤ Real.log (((X.filter (fun y => M y ≤ g)) ∩ cap F).card : ℝ) / ℓ + w F := by
        linarith [log_card_div_le hne hsub hℓ]
      _ ≤ g := hc g F hF hne'
  · intro x hx
    obtain ⟨hxX, hxlo, hxhi⟩ := by simpa only [Finset.mem_filter] using hx
    have hfibM : ∀ y ∈ X.filter (fun y => E y = E x), M y = M x := by
      intro y hy
      obtain ⟨hyX, hyE⟩ := Finset.mem_filter.mp hy
      rw [hb y hyX, hb x hxX, hyE]
    refine ⟨?_, ?_⟩
    · intro y hy
      have hyX := (Finset.mem_filter.mp hy).1
      rw [Finset.mem_filter, hfibM y hy]
      exact ⟨hyX, hxlo, hxhi⟩
    · have := hb x hxX
      linarith

end Greedy

/-- The atoms of a population lying in the root cap with orientation `U`, velocity center
`z`, position center `w` and half-widths `w₀, w₁`. -/
noncomputable def capAtoms {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n))
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (w₀ w₁ : ℝ) : Finset (Fin n) :=
  pop.filter (fun T => InRect U z w₀ w₁ (V T) ∧ InRect U w w₀ w₁ (X T))

theorem capAtoms_subset {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n))
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (w₀ w₁ : ℝ) : capAtoms V X pop U z w w₀ w₁ ⊆ pop :=
  Finset.filter_subset _ _

theorem capAtoms_mono_pop {n : ℕ} (V X : Fin n → E2) {pop pop' : Finset (Fin n)}
    (h : pop ⊆ pop') (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (w₀ w₁ : ℝ) :
    capAtoms V X pop U z w w₀ w₁ ⊆ capAtoms V X pop' U z w w₀ w₁ :=
  Finset.filter_subset_filter _ h

theorem inRect_mono {U : E2 →ₗᵢ[ℝ] E2} {z : E2} {w₀ w₁ w₀' w₁' : ℝ} {v : E2}
    (h : InRect U z w₀ w₁ v) (h0 : w₀ ≤ w₀') (h1 : w₁ ≤ w₁') : InRect U z w₀' w₁' v :=
  ⟨h.1.trans h0, h.2.trans h1⟩

theorem capAtoms_mono_width {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n))
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) {w₀ w₁ w₀' w₁' : ℝ} (h0 : w₀ ≤ w₀') (h1 : w₁ ≤ w₁') :
    capAtoms V X pop U z w w₀ w₁ ⊆ capAtoms V X pop U z w w₀' w₁' := by
  intro T hT
  simp only [capAtoms, Finset.mem_filter] at hT ⊢
  exact ⟨hT.1, inRect_mono hT.2.1 h0 h1, inRect_mono hT.2.2 h0 h1⟩

/-- Menu keys: contents, and the two depth indices on the mesh. -/
abbrev CapKey (n : ℕ) := Finset (Fin n) × ℕ × ℕ

/-- The finite menu of contents of root caps with depths on the mesh `ξ ℕ`, `b ≤ a ≤ H`. -/
noncomputable def meshMenu {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n)) (ε ξ H : ℝ) :
    Finset (CapKey n) :=
  (pop.powerset ×ˢ (Finset.range (⌊H / ξ⌋₊ + 1) ×ˢ Finset.range (⌊H / ξ⌋₊ + 1))).filter
    (fun κ => κ.2.1 ≤ κ.2.2 ∧ ∃ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
      κ.1 = capAtoms V X pop U z w (ε ^ ((κ.2.1 : ℝ) * ξ)) (ε ^ ((κ.2.2 : ℝ) * ξ)))

/-- The weight of a menu key. -/
noncomputable def keyWeight {n : ℕ} (γ ξ : ℝ) (κ : CapKey n) : ℝ :=
  apWeight γ ((κ.2.1 : ℝ) * ξ) ((κ.2.2 : ℝ) * ξ)

theorem apWeight_nonneg {γ b a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    0 ≤ apWeight γ b a := by
  unfold apWeight
  have : 0 ≤ 1 - γ := by linarith
  positivity

theorem apWeight_le {γ b a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hab : b ≤ a) :
    apWeight γ b a ≤ 2 * a := by
  unfold apWeight
  nlinarith

/-- Rounding a root cap down to the mesh. -/
theorem round_to_mesh {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n)) {ε ξ H γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) {b a : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (haH : a ≤ H) :
    ∃ κ ∈ meshMenu V X pop ε ξ H,
      capAtoms V X pop U z w (ε ^ b) (ε ^ a) ⊆ κ.1 ∧
      apWeight γ b a - 2 * ξ < keyWeight γ ξ κ := by
  set ib := ⌊b / ξ⌋₊ with hib
  set ia := ⌊a / ξ⌋₊ with hia
  have ha : 0 ≤ a := hb.trans hab
  have hbξ : 0 ≤ b / ξ := div_nonneg hb hξ.le
  have haξ : 0 ≤ a / ξ := div_nonneg ha hξ.le
  have hib_le : (ib : ℝ) * ξ ≤ b := by
    have := Nat.floor_le hbξ
    rw [← hib] at this
    calc (ib : ℝ) * ξ ≤ b / ξ * ξ := mul_le_mul_of_nonneg_right this hξ.le
      _ = b := by field_simp
  have hia_le : (ia : ℝ) * ξ ≤ a := by
    have := Nat.floor_le haξ
    rw [← hia] at this
    calc (ia : ℝ) * ξ ≤ a / ξ * ξ := mul_le_mul_of_nonneg_right this hξ.le
      _ = a := by field_simp
  have hib_gt : b - ξ < (ib : ℝ) * ξ := by
    have := Nat.lt_floor_add_one (b / ξ)
    rw [← hib] at this
    have h2 : b / ξ * ξ < ((ib : ℝ) + 1) * ξ := mul_lt_mul_of_pos_right this hξ
    rw [div_mul_cancel₀ b hξ.ne'] at h2
    linarith
  have hia_gt : a - ξ < (ia : ℝ) * ξ := by
    have := Nat.lt_floor_add_one (a / ξ)
    rw [← hia] at this
    have h2 : a / ξ * ξ < ((ia : ℝ) + 1) * ξ := mul_lt_mul_of_pos_right this hξ
    rw [div_mul_cancel₀ a hξ.ne'] at h2
    linarith
  have hiba : ib ≤ ia := Nat.floor_le_floor (div_le_div_of_nonneg_right hab hξ.le)
  have hiaH : ia ≤ ⌊H / ξ⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right haH hξ.le)
  refine ⟨(capAtoms V X pop U z w (ε ^ ((ib : ℝ) * ξ)) (ε ^ ((ia : ℝ) * ξ)), ib, ia), ?_, ?_, ?_⟩
  · simp only [meshMenu, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.mem_range]
    refine ⟨⟨capAtoms_subset _ _ _ _ _ _ _ _, by omega, by omega⟩, hiba, U, z, w, rfl⟩
  · exact capAtoms_mono_width V X pop U z w
      (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hib_le)
      (Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le hia_le)
  · simp only [keyWeight, apWeight]
    nlinarith

/-- Every atom of the population lies in some menu cap. -/
theorem meshMenu_cover {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n)) {ε ξ H : ℝ}
    (hH : 0 ≤ H) : ∀ T ∈ pop, ∃ F ∈ meshMenu V X pop ε ξ H, T ∈ F.1 := by
  intro T hT
  refine ⟨(capAtoms V X pop (LinearIsometry.id) (V T) (X T) 1 1, 0, 0), ?_, ?_⟩
  · simp only [meshMenu, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
      Finset.mem_range]
    refine ⟨⟨capAtoms_subset _ _ _ _ _ _ _ _, by omega, by omega⟩, le_rfl,
      LinearIsometry.id, V T, X T, ?_⟩
    simp
  · refine Finset.mem_filter.mpr ⟨hT, ?_⟩
    simp [InRect]

/-- **Class cap count.** A greedy class with maximum bin `(g - ξ, g]` meets every root cap
in at most `exp ((g + 2ξ - w(b,a)) ℓ)` atoms. -/
theorem card_capAtoms_class_le {n : ℕ} (V X : Fin n → E2) (pop : Finset (Fin n))
    {ε ξ H γ ℓ g : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hℓ : 0 < ℓ) (cls : Finset (Fin n)) (hcls : cls ⊆ pop)
    (hcount : ∀ F ∈ meshMenu V X pop ε ξ H, (cls ∩ F.1).Nonempty →
      Real.log ((cls ∩ F.1).card : ℝ) / ℓ + keyWeight γ ξ F ≤ g)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) {b a : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (haH : a ≤ H) :
    ((capAtoms V X cls U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤
      Real.exp ((g + 2 * ξ - apWeight γ b a) * ℓ) := by
  obtain ⟨κ, hκ, hsub, hw⟩ := round_to_mesh V X pop hε0 hε1 hξ hγ0 hγ1 U z w hb hab haH
  have hsub' : capAtoms V X cls U z w (ε ^ b) (ε ^ a) ⊆ cls ∩ κ.1 := by
    intro T hT
    have hTc : T ∈ cls := capAtoms_subset _ _ _ _ _ _ _ _ hT
    exact Finset.mem_inter.mpr ⟨hTc, hsub (capAtoms_mono_pop V X hcls U z w _ _ hT)⟩
  rcases (capAtoms V X cls U z w (ε ^ b) (ε ^ a)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hne' : (cls ∩ κ.1).Nonempty := hne.mono hsub'
    have h1 := hcount κ hκ hne'
    have hcard : ((capAtoms V X cls U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤ ((cls ∩ κ.1).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub'
    have hpos : (0 : ℝ) < ((cls ∩ κ.1).card : ℝ) := by exact_mod_cast hne'.card_pos
    have hlog : Real.log ((cls ∩ κ.1).card : ℝ) ≤ (g - keyWeight γ ξ κ) * ℓ := by
      have := (div_le_iff₀ hℓ).mp (by linarith : Real.log ((cls ∩ κ.1).card : ℝ) / ℓ ≤
        g - keyWeight γ ξ κ)
      linarith
    calc ((capAtoms V X cls U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤ ((cls ∩ κ.1).card : ℝ) := hcard
      _ = Real.exp (Real.log ((cls ∩ κ.1).card : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp ((g + 2 * ξ - apWeight γ b a) * ℓ) := by
        apply Real.exp_le_exp.mpr
        nlinarith

/-- Covering an interval of half-width `C₁ w` by `⌈C₁⌉` intervals of half-width `w`. -/
theorem exists_cover_index {C₁ w x : ℝ} (hC₁ : 1 ≤ C₁) (hw : 0 < w) (hx : |x| ≤ C₁ * w) :
    ∃ i : Fin ⌈C₁⌉₊, |x - (2 * (i : ℝ) + 1 - ⌈C₁⌉₊) * w| ≤ w := by
  set N := ⌈C₁⌉₊ with hN
  have hNpos : 0 < N := Nat.ceil_pos.mpr (by linarith)
  have hCN : C₁ ≤ (N : ℝ) := Nat.le_ceil C₁
  set y := (x / w + N) / 2 with hy
  have hxw : |x / w| ≤ C₁ := by
    rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
    exact hx
  have hy0 : 0 ≤ y := by
    have := neg_abs_le (x / w)
    rw [hy]; linarith
  have hyN : y ≤ N := by
    have := le_abs_self (x / w)
    rw [hy]; linarith
  by_cases hfl : ⌊y⌋₊ < N
  · refine ⟨⟨⌊y⌋₊, hfl⟩, ?_⟩
    simp only
    have h1 := Nat.floor_le hy0
    have h2 := Nat.lt_floor_add_one y
    rw [abs_le]
    have hx' : x = (2 * y - N) * w := by
      rw [hy]; field_simp; ring
    constructor <;> nlinarith
  · push Not at hfl
    have hyN' : (N : ℝ) ≤ y := by
      have := Nat.floor_le hy0
      calc (N : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hfl
        _ ≤ y := this
    have hyeq : y = N := le_antisymm hyN hyN'
    refine ⟨⟨N - 1, by omega⟩, ?_⟩
    simp only
    have hx' : x = (2 * y - N) * w := by
      rw [hy]; field_simp; ring
    rw [hx', hyeq]
    have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this, abs_le]
    constructor <;> nlinarith

/-- A vector with prescribed `U`-coordinates. -/
theorem exists_preimage_coords (U : E2 →ₗᵢ[ℝ] E2) (s₀ s₁ : ℝ) :
    ∃ s : E2, (U s) 0 = s₀ ∧ (U s) 1 = s₁ := by
  have hsurj : Function.Surjective U :=
    (LinearMap.injective_iff_surjective (f := U.toLinearMap)).mp U.injective
  obtain ⟨s, hs⟩ := hsurj (!₂[s₀, s₁])
  exact ⟨s, by rw [hs]; simp, by rw [hs]; simp⟩

/-- One shifted rectangle of the cover. -/
theorem inRect_shift {U : E2 →ₗᵢ[ℝ] E2} {z s v : E2} {w₀ w₁ : ℝ}
    (h0 : |(U (v - z)) 0 - (U s) 0| ≤ w₀) (h1 : |(U (v - z)) 1 - (U s) 1| ≤ w₁) :
    InRect U (z + s) w₀ w₁ v := by
  have : U (v - (z + s)) = U (v - z) - U s := by
    rw [← map_sub]; congr 1; abel
  refine ⟨?_, ?_⟩
  · rw [this]; simpa using h0
  · rw [this]; simpa using h1

/-- **Covering an enlarged root cap.** -/
theorem card_capAtoms_enlarged_le {n : ℕ} (V X : Fin n → E2) (cls : Finset (Fin n))
    {C₁ w₀ w₁ B : ℝ} (hC₁ : 1 ≤ C₁) (hw₀ : 0 < w₀) (hw₁ : 0 < w₁)
    (U : E2 →ₗᵢ[ℝ] E2) (z w : E2)
    (hB : ∀ z' w' : E2, ((capAtoms V X cls U z' w' w₀ w₁).card : ℝ) ≤ B) :
    ((capAtoms V X cls U z w (C₁ * w₀) (C₁ * w₁)).card : ℝ) ≤ (⌈C₁⌉₊ : ℝ) ^ 4 * B := by
  set N := ⌈C₁⌉₊ with hN
  -- centers of the small rectangles
  have hc : ∀ i j : Fin N, ∃ s : E2, (U s) 0 = (2 * (i : ℝ) + 1 - N) * w₀ ∧
      (U s) 1 = (2 * (j : ℝ) + 1 - N) * w₁ := fun i j => exists_preimage_coords U _ _
  choose s hs0 hs1 using hc
  -- the cover
  have hcover : capAtoms V X cls U z w (C₁ * w₀) (C₁ * w₁) ⊆
      (Finset.univ : Finset ((Fin N × Fin N) × (Fin N × Fin N))).biUnion
        (fun q => capAtoms V X cls U (z + s q.1.1 q.1.2) (w + s q.2.1 q.2.2) w₀ w₁) := by
    intro T hT
    rw [capAtoms, Finset.mem_filter] at hT
    obtain ⟨hTc, ⟨hv0, hv1⟩, ⟨hx0, hx1⟩⟩ := hT
    obtain ⟨i0, hi0⟩ := exists_cover_index hC₁ hw₀ hv0
    obtain ⟨i1, hi1⟩ := exists_cover_index hC₁ hw₁ hv1
    obtain ⟨j0, hj0⟩ := exists_cover_index hC₁ hw₀ hx0
    obtain ⟨j1, hj1⟩ := exists_cover_index hC₁ hw₁ hx1
    rw [Finset.mem_biUnion]
    refine ⟨((i0, i1), (j0, j1)), Finset.mem_univ _, ?_⟩
    simp only [capAtoms, Finset.mem_filter]
    refine ⟨hTc, inRect_shift ?_ ?_, inRect_shift ?_ ?_⟩
    · rw [hs0]; exact hi0
    · rw [hs1]; exact hi1
    · rw [hs0]; exact hj0
    · rw [hs1]; exact hj1
  calc ((capAtoms V X cls U z w (C₁ * w₀) (C₁ * w₁)).card : ℝ)
      ≤ ((Finset.univ : Finset ((Fin N × Fin N) × (Fin N × Fin N))).biUnion
        (fun q => capAtoms V X cls U (z + s q.1.1 q.1.2) (w + s q.2.1 q.2.2) w₀ w₁)).card := by
        exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q : (Fin N × Fin N) × (Fin N × Fin N),
        ((capAtoms V X cls U (z + s q.1.1 q.1.2) (w + s q.2.1 q.2.2) w₀ w₁).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _q : (Fin N × Fin N) × (Fin N × Fin N), B :=
        Finset.sum_le_sum fun q _ => hB _ _
    _ = (N : ℝ) ^ 4 * B := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
