import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.HeavyRemoval
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.GridRefinement
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.ScaleGrid
import Submission.Lib.BR3AffineGain.Affine.SamplingGeometry
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/CellCaps.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).

/-!
# Coarse-cell caps of the retained incidence law

Own code (x0620), on top of x0618's `trimHeavy` (HeavyRemoval.lean).

After the heavy atoms of every level of a dyadic grid are deleted (level `j`: spatial mesh
`Δ / 2^j`, slope mesh `2^j Δ`, threshold `c₀ (2^j Δ)^s'`), the retained incidences of
any coarse `Δ`-cell `c` satisfy, at every radius `r ∈ [Δ, 1]`,

  `#{(x,l) retained : x ∈ c, |l 0 - z| ≤ r} ≤ A' r^s' #(P ∩ c) m`,

with `A' = max (2 c₀ 4^s') (8^s ρ^(-η) R₀^(s - s'))`, as soon as the top level reaches
`2^(J-1) Δ ≥ R₀`. This is the nonconcentration of the coarse bush law used by the
spread-bush step: no Jensen inequality is needed, the level caps of the subcells add up.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain

open Finset

theorem card_sigma_filter_snd {X Y : Type*} (s : Finset X) (t : X → Finset Y)
    (p : Y → Prop) [DecidablePred p] :
    ((s.sigma t).filter (fun a => p a.2)).card = ∑ x ∈ s, ((t x).filter p).card := by
  rw [← Finset.card_sigma]
  congr 1
  ext ⟨x, y⟩
  simp [and_assoc]

section CellCap

variable {X Y K I C J : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq K]
  [DecidableEq I] [DecidableEq C] [DecidableEq J]

/-- After deleting the heavy atoms of level `j`, a coarse cell which is a union of
level-`j` cells carries at most `θ j` times its ORIGINAL incidence population in each
level-`j` atom. -/
theorem trimHeavy_cell_cap (P : Finset X) (m : ℕ) (T : X → Finset Y)
    (p : J → Y → K) (q : J → X → I) (θ : J → ℝ) (S : Finset J)
    (qc : X → C) (c : C) {j : J} (hj : j ∈ S) (hθ : 0 ≤ θ j)
    (hnest : ∀ x ∈ P, ∀ y ∈ P, q j x = q j y → qc x = qc y)
    (hm : 0 < m) (k : K) :
    (∑ x ∈ P.filter (fun x => qc x = c),
      (((trimHeavy P m T p q θ S x).filter (fun l => p j l = k)).card : ℝ)) ≤
      θ j * ((P.filter (fun x => qc x = c)).card : ℝ) * m := by
  classical
  set Pc := P.filter (fun x => qc x = c) with hPc
  set f : X → ℝ := fun x =>
    (((trimHeavy P m T p q θ S x).filter (fun l => p j l = k)).card : ℝ) with hf
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hcell : ∀ i ∈ Pc.image (q j),
      Pc.filter (fun x => q j x = i) = P.filter (fun x => q j x = i) := by
    intro i hi
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hi
    obtain ⟨hyP, hyc⟩ := mem_filter.mp hy
    ext x
    simp only [mem_filter, Pc]
    constructor
    · rintro ⟨⟨hxP, _⟩, hxi⟩
      exact ⟨hxP, hxi⟩
    · rintro ⟨hxP, hxi⟩
      exact ⟨⟨hxP, (hnest x hxP y hyP hxi).trans hyc⟩, hxi⟩
  have hbound : ∀ i ∈ Pc.image (q j),
      ∑ x ∈ P.filter (fun x => q j x = i), f x ≤
        θ j * ((P.filter (fun x => q j x = i)).card : ℝ) * m := by
    intro i hi
    set Pi := P.filter (fun x => q j x = i) with hPi
    have hPine : Pi.Nonempty := by
      have h := cell_nonempty hi
      rw [hcell i hi] at h
      exact h
    have hPipos : (0 : ℝ) < Pi.card := Nat.cast_pos.mpr hPine.card_pos
    by_cases hheavy : θ j ≤ tagMass Pi m T (p j) k
    · -- the whole atom was deleted
      have hzero : ∀ x ∈ Pi, f x = 0 := by
        intro x hx
        simp only [hf, Nat.cast_eq_zero, card_eq_zero]
        apply filter_eq_empty_iff.mpr
        intro l hl hlk
        have hlt := (mem_filter.mp hl).2 j hj
        rw [(mem_filter.mp hx).2, hlk] at hlt
        exact absurd hheavy (not_le.mpr hlt)
      rw [sum_congr rfl hzero, sum_const_zero]
      positivity
    · -- a light atom: the retained count is at most the original one
      push Not at hheavy
      calc ∑ x ∈ Pi, f x
          ≤ ∑ x ∈ Pi, (((T x).filter (fun l => p j l = k)).card : ℝ) := by
            apply sum_le_sum
            intro x _
            exact Nat.cast_le.mpr (card_le_card
              (filter_subset_filter _ (trimHeavy_subset P m T p q θ S x)))
        _ = tagMass Pi m T (p j) k * ((Pi.card : ℝ) * m) := by
            unfold tagMass
            rw [div_mul_cancel₀ _ (by positivity)]
            rfl
        _ ≤ θ j * ((Pi.card : ℝ) * m) :=
            mul_le_mul_of_nonneg_right hheavy.le (by positivity)
        _ = θ j * (Pi.card : ℝ) * m := by ring
  calc ∑ x ∈ Pc, f x
      = ∑ i ∈ Pc.image (q j), ∑ x ∈ Pc.filter (fun x => q j x = i), f x :=
        (sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx) f).symm
    _ = ∑ i ∈ Pc.image (q j), ∑ x ∈ P.filter (fun x => q j x = i), f x :=
        sum_congr rfl (fun i hi => by rw [hcell i hi])
    _ ≤ ∑ i ∈ Pc.image (q j), θ j * ((P.filter (fun x => q j x = i)).card : ℝ) * m :=
        sum_le_sum hbound
    _ = θ j * (∑ i ∈ Pc.image (q j), ((Pc.filter (fun x => q j x = i)).card : ℝ)) * m := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl (fun i hi => by rw [hcell i hi])
    _ = θ j * (Pc.card : ℝ) * m := by rw [sum_cell_card]

end CellCap

/-- **Nonconcentration of the retained coarse-cell law.** Delete the heavy atoms of the
dyadic levels `j ≤ J` (spatial mesh `Δ / 2^j`, slope mesh `2^j Δ`, threshold
`c₀ (2^j Δ)^s'`). For every coarse `Δ`-cell `c` and every subset `Q` of the source points,
the retained incidences of `Q ∩ c` in a slope interval of radius `r ∈ [Δ, 1]` number at
most `A' r^s' #(P ∩ c) m`. -/
theorem retained_cell_nc {ρ η s d Δ s' c₀ R₀ : ℝ} {P : Finset Plane} {m : ℕ}
    {T : Plane → Finset Plane} (hC : Configuration ρ η s d P m T)
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hη : 0 ≤ η) (hρ1 : ρ ≤ 1)
    (hΔ : 0 < Δ) (hss' : s ≤ s') (hc₀ : 0 ≤ c₀) (hR₀ : 0 < R₀) (hρR₀ : ρ ≤ R₀)
    {J : ℕ} (hJ : R₀ ≤ 2 ^ J * Δ / 2)
    (Q : Finset Plane) (hQP : Q ⊆ P) (c : Fin 2 → ℤ) (z r : ℝ) (hΔr : Δ ≤ r) (hr1 : r ≤ 1) :
    (∑ x ∈ Q.filter (fun x => spatialLabel Δ x = c),
      (((trimHeavy P m T (fun j : ℕ => slopeLabel (2 ^ j * Δ))
        (fun j : ℕ => spatialLabel (Δ / 2 ^ j)) (fun j : ℕ => c₀ * (2 ^ j * Δ) ^ s')
        (range (J + 1)) x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)) ≤
      max (2 * c₀ * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) * r ^ s' *
        ((P.filter (fun x => spatialLabel Δ x = c)).card : ℝ) * m := by
  classical
  set p : ℕ → Plane → ℤ := fun j => slopeLabel (2 ^ j * Δ) with hp
  set q : ℕ → Plane → Fin 2 → ℤ := fun j => spatialLabel (Δ / 2 ^ j) with hq
  set θ : ℕ → ℝ := fun j => c₀ * (2 ^ j * Δ) ^ s' with hθ
  set V := trimHeavy P m T p q θ (range (J + 1)) with hV
  set Qc := Q.filter (fun x => spatialLabel Δ x = c) with hQc
  set Pc := P.filter (fun x => spatialLabel Δ x = c) with hPc
  have hm : 0 < m := hC.2.2.2.2.1
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hQcPc : Qc ⊆ Pc := filter_subset_filter _ hQP
  have hs' : 0 ≤ s' := hs.trans hss'
  have hPcm : 0 ≤ (Pc.card : ℝ) * m := by positivity
  -- the retained law as a weighted finite set
  set D := Qc.sigma V with hD
  have hcount : ∀ (φ : ℝ → Prop) [DecidablePred φ],
      (∑ a ∈ D.filter (fun a => φ (a.2 0)), (1 : ℝ)) =
        ∑ x ∈ Qc, (((V x).filter (fun l => φ (l 0))).card : ℝ) := by
    intro φ _
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_sigma_filter_snd Qc V (fun l => φ (l 0))
  -- retained counts are dominated by those of the coarse cell of `P`
  have hdom : ∀ (φ : Plane → Prop) [DecidablePred φ],
      (∑ x ∈ Qc, (((V x).filter φ).card : ℝ)) ≤ ∑ x ∈ Pc, (((V x).filter φ).card : ℝ) :=
    fun φ _ => sum_le_sum_of_subset_of_nonneg hQcPc (fun _ _ _ => Nat.cast_nonneg _)
  -- the level caps
  have hcap : ∀ j ≤ J, ∀ k : ℤ,
      ∑ a ∈ D.filter (fun a => ⌊a.2 0 / (2 ^ j * Δ)⌋ = k), (1 : ℝ) ≤
        ((Pc.card : ℝ) * m * c₀) * (2 ^ j * Δ) ^ s' := by
    intro j hj k
    rw [hcount (fun u => ⌊u / (2 ^ j * Δ)⌋ = k)]
    refine (hdom (fun l => ⌊l 0 / (2 ^ j * Δ)⌋ = k)).trans ?_
    have h := trimHeavy_cell_cap P m T p q θ (range (J + 1)) (spatialLabel Δ) c
      (j := j) (mem_range.mpr (by omega)) (by positivity)
      (fun x _ y _ hxy => spatialLabel_nesting hΔ (by positivity : 0 < 2 ^ j) (by
        simpa [hq] using hxy)) hm k
    simp only [hp, slopeLabel] at h
    calc _ ≤ θ j * (Pc.card : ℝ) * m := h
      _ = ((Pc.card : ℝ) * m * c₀) * (2 ^ j * Δ) ^ s' := by simp only [hθ]; ring
  -- the large-radius cap from the original pencils
  have hglob : ∀ z r : ℝ, R₀ ≤ r → r ≤ 1 →
      ∑ a ∈ D.filter (fun a => |a.2 0 - z| ≤ r), (1 : ℝ) ≤
        ((Pc.card : ℝ) * m * (8 ^ s * ρ ^ (-η))) * r ^ s := by
    intro z r hr hr1
    rw [hcount (fun u => |u - z| ≤ r)]
    refine (hdom (fun l => |l 0 - z| ≤ r)).trans ?_
    have hNC := hC.toIncidence
    have hconstant : 1 ≤ ρ ^ (-η) := by
      simpa only [Real.rpow_zero] using
        Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (neg_nonpos.mpr hη)
    have hrow : ∀ x ∈ Pc, (((V x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ) ≤
        8 ^ s * ρ ^ (-η) * r ^ s * m := by
      intro x hx
      have hxP : x ∈ P := (mem_filter.mp hx).1
      have hsub : (V x).filter (fun l => |l 0 - z| ≤ r) ⊆
          (T x).filter (fun l => z - r ≤ l 0 ∧ l 0 ≤ z + r) := by
        intro l hl
        obtain ⟨hlV, hlz⟩ := mem_filter.mp hl
        obtain ⟨h1, h2⟩ := abs_le.mp hlz
        exact mem_filter.mpr ⟨trimHeavy_subset P m T p q θ _ x hlV, by linarith, by linarith⟩
      have hint := Submission.Lib.BR3AffineGain.Affine.Sampling.slope_interval_count_le
        hρ hs hconstant (hNC.point_bound x hxP).1 (hNC.incident x hxP)
        (hNC.line_nc x hxP) (z - r) (z + r)
      have hwidth : max ρ |z + r - (z - r)| = 2 * r := by
        have h2r : |z + r - (z - r)| = 2 * r := by
          rw [show z + r - (z - r) = 2 * r by ring, abs_of_pos (by linarith)]
        rw [h2r, max_eq_right (by linarith)]
      rw [hwidth, (hC.2.2.2.2.2 x hxP).1, show 4 * (2 * r) = 8 * r by ring,
        Real.mul_rpow (by norm_num) (by linarith)] at hint
      calc (((V x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)
          ≤ (((T x).filter (fun l => z - r ≤ l 0 ∧ l 0 ≤ z + r)).card : ℝ) :=
            Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ ρ ^ (-η) * (8 ^ s * r ^ s) * m := hint
        _ = 8 ^ s * ρ ^ (-η) * r ^ s * m := by ring
    calc ∑ x ∈ Pc, (((V x).filter (fun l => |l 0 - z| ≤ r)).card : ℝ)
        ≤ ∑ _x ∈ Pc, 8 ^ s * ρ ^ (-η) * r ^ s * m := sum_le_sum hrow
      _ = ((Pc.card : ℝ) * m * (8 ^ s * ρ ^ (-η))) * r ^ s := by
          rw [sum_const, nsmul_eq_mul]; ring
  have hmain := weight_le_of_dyadic_caps D (fun a => a.2 0) (fun _ => (1 : ℝ))
    (fun _ _ => zero_le_one) hΔ hss' hs' (by positivity) (by positivity) hR₀ hJ hcap hglob
    z r hΔr hr1
  rw [hcount (fun u => |u - z| ≤ r)] at hmain
  calc _ ≤ max (2 * ((Pc.card : ℝ) * m * c₀) * 4 ^ s')
        (((Pc.card : ℝ) * m * (8 ^ s * ρ ^ (-η))) * R₀ ^ (s - s')) * r ^ s' := hmain
    _ = max (2 * c₀ * 4 ^ s') (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) * ((Pc.card : ℝ) * m) *
          r ^ s' := by
        rw [show 2 * ((Pc.card : ℝ) * m * c₀) * 4 ^ s' = (2 * c₀ * 4 ^ s') * ((Pc.card : ℝ) * m)
          by ring, show ((Pc.card : ℝ) * m * (8 ^ s * ρ ^ (-η))) * R₀ ^ (s - s') =
          (8 ^ s * ρ ^ (-η) * R₀ ^ (s - s')) * ((Pc.card : ℝ) * m) by ring,
          max_mul_of_nonneg _ _ hPcm]
    _ = _ := by ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain
