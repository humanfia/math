/-
Adapted from this LOT tree, o078, branch x0518, commit 8af322e04b402c7050d3c81763d9a8a11308f1e6.
Source: Submission/Obl/br3_rw_subcritical_step/HeavyLocalModel.lean.
The source file and its own attribution comments are retained below,
with its local module and namespace names changed for o162.
-/
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.HeavyCellSelection
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.Localization
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.GraphProjection

/-!
# Local models for arbitrary fibers

Dyadic population selection replaces the exact original grid populations.
The point loss and fiber loss are bounded by the number of dyadic levels;
the original line multiplicity is retained in the union comparison.
-/

namespace Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal

open Submission.Lib.BR3Incidence (Plane Nonconcentrated residual)

/-- Realize any common heavy, monochromatic canonical cell selection.
The original fibers need not have equal populations in a grid. -/
theorem realize_heavy_canonical_fibers {δ R r s C A : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (q : Plane) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hC : 1 ≤ C)
    (P : Finset Plane) (T : Plane → Finset Plane) (m n μ : ℕ)
    (hμ : 0 < μ) (S : Plane → Finset (ℤ × ℤ))
    (hPbox : ∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r)
    (hTslope : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (hTnc : ∀ x ∈ P, Nonconcentrated δ s C (T x))
    (hcard : ∀ x ∈ P, (T x).card = m)
    (hpopulation : (m : ℝ) ≤ A * n * μ)
    (hS : ∀ x ∈ P, S x ⊆ (T x).image (canonicalCell δ R q) ∧
      (S x).card = n ∧ ∃ c : Fin 16, ∀ a ∈ S x,
        canonicalColor a = c ∧
        μ ≤ ((T x).filter (fun l => canonicalCell δ R q l = a)).card) :
    ∃ V : Plane → Finset Plane,
      (∀ y ∈ P.image (localPoint r q), (V y).card = n ∧
        (∀ L ∈ V y, |L 0| ≤ 1 ∧ |L 1| ≤ 1) ∧
        (∀ L ∈ V y, ∀ L' ∈ V y, L ≠ L' → 3 * R / 4 ≤ dist L L') ∧
        Nonconcentrated (3 * R / 4) s (A * C * (12 : ℝ) ^ s) (V y) ∧
        (∀ L ∈ V y, |residual y L| ≤ 3 * R / 4)) ∧
      (μ : ℝ) * ((P.image (localPoint r q)).biUnion V).card ≤
        ((P.biUnion T).card : ℝ) := by
  classical
  let V : Plane → Finset Plane := fun y =>
    (S (sourcePoint r q y)).image (canonicalLine R)
  have hVx (x : Plane) : V (localPoint r q x) = (S x).image (canonicalLine R) := by
    simp only [V, sourcePoint_localPoint hr.ne']
  have hheavy : ∀ x ∈ P, ∀ a ∈ S x,
      (μ : ℝ) ≤ (((T x).filter (fun l => canonicalCell δ R q l = a)).card : ℝ) := by
    intro x hx a ha
    obtain ⟨c, hc⟩ := (hS x hx).2.2
    exact_mod_cast (hc a ha).2
  refine ⟨V, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hSsub, hScard, c, hcolor⟩ := hS x hx
    rw [hVx]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (canonicalLine_injective hR.ne'), hScard]
    · intro L hL
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (hSsub ha)
      exact canonicalLine_bound hδ hR hR1 hr hscale
        (hPbox x hx).1 (hPbox x hx).2 (hTslope x hx l hl) (hTinc x hx l hl)
    · intro L hL L' hL' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hL'
      have haa : a ≠ a' := fun hh => hne (by rw [hh])
      have hc := (hcolor a ha).1.trans (hcolor a' ha').1.symm
      linarith [canonicalLine_separated hR haa hc]
    · apply canonical_family_nonconcentrated hδ hR hr.le hr1 hscale hq hs hC
        (Nat.cast_pos.mpr hμ) (T x) (S x) (hTnc x hx) (hheavy x hx)
      rw [hcard x hx, hScard]
      nlinarith [hpopulation]
    · intro L hL
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hL
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (hSsub ha)
      exact canonicalLine_incident hδ hR hr hscale (hPbox x hx).1 (hTinc x hx l hl)
  · have heq : (P.image (localPoint r q)).biUnion V =
        P.biUnion (fun x => (S x).image (canonicalLine R)) := by
      ext L
      constructor
      · intro hL
        obtain ⟨y, hy, hLy⟩ := Finset.mem_biUnion.mp hL
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [hVx] at hLy
        exact Finset.mem_biUnion.mpr ⟨x, hx, hLy⟩
      · intro hL
        obtain ⟨x, hx, hLx⟩ := Finset.mem_biUnion.mp hL
        exact Finset.mem_biUnion.mpr
          ⟨localPoint r q x, Finset.mem_image.mpr ⟨x, hx, rfl⟩, by rw [hVx]; exact hLx⟩
    rw [heq]
    exact canonical_union_lift hR P T S q hheavy

/-- Any bounded incident equal-size fiber system has a genuine local
configuration after losing at most `3600*(D+1)` points and `32*(D+1)`
in the fiber-size comparison. No source grid regularity is assumed. -/
theorem arbitrary_local_configuration {δ R r η s d CP CT : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hR1 : R ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hscale : R * r = δ) (q : Plane) (hq : |q 0| ≤ 1)
    (hs : 0 ≤ s) (hd : 0 ≤ d) (hCP : 1 ≤ CP) (hCT : 1 ≤ CT)
    (P : Finset Plane) (T : Plane → Finset Plane) (m D : ℕ)
    (hP : P.Nonempty) (hm : 0 < m) (hbound : m ≤ 2 ^ D)
    (hpointLoss : (3600 * ((D : ℝ) + 1) * CP) * (6 * r) ^ d ≤
      (3 * R / 4) ^ (-η))
    (hlineLoss : (32 * ((D : ℝ) + 1) * CT) * (12 : ℝ) ^ s ≤
      (3 * R / 4) ^ (-η))
    (hPbox : ∀ x ∈ P, |x 0 - q 0| ≤ r ∧ |x 1 - q 1| ≤ r)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ dist x y)
    (hPnc : Nonconcentrated δ d CP P)
    (hTslope : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (hTinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ δ)
    (hTnc : ∀ x ∈ P, Nonconcentrated δ s CT (T x))
    (hcard : ∀ x ∈ P, (T x).card = m) :
    ∃ (Q : Finset Plane) (n μ : ℕ) (V : Plane → Finset Plane),
      Q ⊆ P ∧ Q.Nonempty ∧ P.card ≤ (3600 * (D + 1)) * Q.card ∧
      0 < n ∧ 0 < μ ∧ (m : ℝ) ≤ (32 * ((D : ℝ) + 1)) * n * μ ∧
      Configuration (3 * R / 4) η s d n (Q.image (localPoint r q)) V ∧
      (μ : ℝ) * ((Q.image (localPoint r q)).biUnion V).card ≤
        ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨P₀, hP₀P, hP₀, hP₀card, hP₀sep, hP₀nc⟩ :=
    exists_six_separated_subset hδ (by linarith : 0 ≤ CP) P hP hPsep hPnc
  obtain ⟨Q, n, μ, S, hQP₀, hQ, hQcard, hn, hμ, hpop, hS⟩ :=
    common_heavy_cells P₀ T (canonicalCell δ R q) m D 16 hP₀ hm (by norm_num)
      hbound (fun x hx => hcard x (hP₀P hx)) canonicalColor
  norm_num only [Nat.cast_ofNat] at hpop
  have hpop' : (m : ℝ) ≤ (32 * ((D : ℝ) + 1)) * n * μ := by nlinarith [hpop]
  have hQP : Q ⊆ P := hQP₀.trans hP₀P
  have hQnc : Nonconcentrated δ d (3600 * ((D : ℝ) + 1) * CP) Q := by
    apply nonconcentrated_subset_card hP₀nc hδ hQP₀
    have hQcard' : (P₀.card : ℝ) ≤ ((D : ℝ) + 1) * Q.card := by exact_mod_cast hQcard
    nlinarith [mul_le_mul_of_nonneg_left hQcard' (by positivity : 0 ≤ 3600 * CP)]
  obtain ⟨V, hfibers, hlift⟩ := realize_heavy_canonical_fibers
    hδ hR hR1 hr hr1 hscale q hq hs hCT Q T m n μ hμ S
      (fun x hx => hPbox x (hQP hx))
      (fun x hx => hTslope x (hQP hx))
      (fun x hx => hTinc x (hQP hx))
      (fun x hx => hTnc x (hQP hx))
      (fun x hx => hcard x (hQP hx)) hpop' hS
  refine ⟨Q, n, μ, V, hQP, hQ, ?_, hn, hμ, hpop', ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul_left 3600 hQcard]
  · have hC : 1 ≤ 3600 * ((D : ℝ) + 1) * CP := by
      have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      nlinarith
    have hpoint := localPoint_nonconcentrated hδ hR hr hscale hd hC Q q hQnc
    apply Configuration.of_frozen (hQ.image (localPoint r q)) ?_ ?_
      (hpoint.mono_constant (by positivity) hpointLoss) ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      have hb := localPoint_bound hr (hPbox x (hQP hx)).1 (hPbox x (hQP hx)).2
      exact ⟨hb.1.trans (by norm_num), hb.2.trans (by norm_num)⟩
    · intro y hy z hz hyz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hz
      have hxx : x ≠ x' := fun hh => hyz (by rw [hh])
      have hh := localPoint_separated (q := q) hr hscale
        (hP₀sep x (hQP₀ hx) x' (hQP₀ hx') hxx)
      linarith
    · intro y hy
      obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := hfibers y hy
      exact ⟨hcard, hbox, hsep, hnc.mono_constant (by positivity) hlineLoss, hinc⟩
  · refine hlift.trans ?_
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro L hL
    obtain ⟨x, hx, hLx⟩ := Finset.mem_biUnion.mp hL
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, hLx⟩

end Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
