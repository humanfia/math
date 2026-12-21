import Mathlib
import Submission.Lib.K4AngularCharge.ChartCells

/-!
# Conditional velocity alphabets

Translated parent velocity boxes give small conditional alphabets, without
bounds on parent centers or on the total number of source records.
-/

/-
Adapted from: here:o107
Session x0735, commit 5fecbb05: TangentVelocityAlphabet.lean and
ConditionalVelocityAlphabet.lean under k4_finite_narrowness_path_improvement.
The tilted-cell cover is imported from the accepted K4AngularCharge library.
-/

namespace Submission.Lib.K4ConditionalVelocityAlphabet

noncomputable section

open Finset MeasureTheory

/-- Numerical translated-box count at the tangent unit, independent of
the location of the box and the total original velocity range. -/
theorem tangent_velocity_box_bound
    {N mesh R u v : ℝ} (hN : 1 < N) (hmesh : 0 < mesh)
    (hu : 0 < u) (hv : 0 ≤ v)
    (hRN : R ≤ N ^ u) (hresolve : N ^ (-v * u) ≤ mesh)
    (hlarge : 4 ≤ N ^ u) :
    2 * R / mesh + 2 ≤ N ^ ((v + 2) * u) := by
  have hN0 : 0 < N := by linarith
  have hinv : mesh⁻¹ ≤ N ^ (v * u) := by
    apply (inv_le_iff_one_le_mul₀ hmesh).mpr
    calc
      1 = N ^ (v * u) * N ^ (-v * u) := by
        rw [← Real.rpow_add hN0]
        simp
      _ ≤ N ^ (v * u) * mesh :=
        mul_le_mul_of_nonneg_left hresolve (Real.rpow_nonneg hN0.le _)
  have hratio : R / mesh ≤ N ^ ((v + 1) * u) := by
    calc
      R / mesh = R * mesh⁻¹ := div_eq_mul_inv _ _
      _ ≤ N ^ u * N ^ (v * u) :=
        mul_le_mul hRN hinv (inv_nonneg.mpr hmesh.le) (Real.rpow_nonneg hN0.le _)
      _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hone : 1 ≤ N ^ ((v + 1) * u) :=
    Real.one_le_rpow hN.le (mul_nonneg (by linarith) hu.le)
  calc
  2 * R / mesh + 2 ≤ 4 * N ^ ((v + 1) * u) := by
    rw [show 2 * R / mesh = 2 * (R / mesh) by ring]
    linarith only [hratio, hone]
  _ ≤ N ^ u * N ^ ((v + 1) * u) :=
    mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN0.le _)
  _ = _ := by rw [← Real.rpow_add hN0]; congr 1; ring

/-- A finite planar velocity palette confined to one translated box has
a diameter-only cardinality bound. The center does not enter the count. -/
theorem planar_palette_card_of_diameter
    {I Z : Type*} [DecidableEq Z] (A : Finset I)
    (palette : I → Z) (readout : Z → Fin 2 → ℤ) (hinj : Function.Injective readout)
    (velocity : I → Fin 2 → ℝ) (δ R : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (hdecode : ∀ i ∈ A, readout (palette i) = fun e => ⌊velocity i e/δ⌋)
    (hdiam : ∀ i ∈ A, ∀ j ∈ A, ∀ e, |velocity i e-velocity j e| ≤ R) :
    ((A.image palette).card : ℝ) ≤ (2*R/δ+2)^2 := by
  classical
  by_cases hA : A.Nonempty
  · obtain ⟨i₀,hi₀⟩ := hA
    obtain ⟨V,hV,hcover⟩ := Submission.Lib.K4AngularCharge.exists_cells_tilted
      (velocity i₀ 0) (velocity i₀ 1) 0 R R δ hδ hR hR
    have hsub : (A.image palette).image readout ⊆ V := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      rw [hdecode i hi]
      have heq : (fun e : Fin 2 => ⌊velocity i e/δ⌋) =
          ![⌊velocity i 0/δ⌋,⌊velocity i 1/δ⌋] := by
        funext e
        fin_cases e <;> rfl
      rw [heq]
      exact hcover _ _ (hdiam i hi i₀ hi₀ 0) (by simpa using hdiam i hi i₀ hi₀ 1)
    have hc : ((A.image palette).image readout).card = (A.image palette).card :=
      card_image_iff.mpr hinj.injOn
    have hb : (((A.image palette).image readout).card : ℝ) ≤ V.card := by
      exact_mod_cast card_le_card hsub
    rw [hc] at hb
    have hV' : (V.card : ℝ) ≤ (2*R/δ+2)^2 := by
      simpa only [abs_zero,mul_zero,add_zero,pow_two] using hV
    exact hb.trans hV'
  · have hz : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    simp only [hz,image_empty,card_empty,Nat.cast_zero]
    positivity

/-- The conditional alphabet can be small even when the full code and
the union of all parents' velocity bins have arbitrary finite size. -/
theorem conditional_planar_palette_card_of_diameter
    {I H Z : Type*} [Fintype I] [DecidableEq H] [DecidableEq Z]
    (weight : I → ℝ) (parent : I → H) (palette : I → Z)
    (readout : Z → Fin 2 → ℤ) (hinj : Function.Injective readout)
    (velocity : I → Fin 2 → ℝ) (δ R : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R)
    (hdecode : ∀ i, 0 < weight i → readout (palette i) = fun e => ⌊velocity i e/δ⌋)
    (hdiam : ∀ i j, 0 < weight i → 0 < weight j → parent i = parent j →
      ∀ e, |velocity i e-velocity j e| ≤ R) :
    ∀ i, (((univ.filter (fun j => 0 < weight j ∧ parent j = parent i)).image palette).card : ℝ)
      ≤ (2*R/δ+2)^2 := by
  classical
  intro i
  apply planar_palette_card_of_diameter _ palette readout hinj velocity δ R hδ hR
  · intro j hj
    exact hdecode j (mem_filter.mp hj).2.1
  · intro j hj k hk
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    exact hdiam j k hj'.1 hk'.1 (hj'.2.trans hk'.2.symm)

/-- Tangent power for a translated parent palette. No bound on its
center, the full palette, or the total number of source records occurs. -/
theorem conditional_planar_palette_card_small_power
    {I H Z : Type*} [Fintype I] [DecidableEq H] [DecidableEq Z]
    (weight : I → ℝ) (parent : I → H) (palette : I → Z)
    (readout : Z → Fin 2 → ℤ) (hinj : Function.Injective readout)
    (velocity : I → Fin 2 → ℝ) {N δ R u v : ℝ}
    (hN : 1 < N) (hδ : 0 < δ) (hR : 0 ≤ R) (hu : 0 < u) (hv : 0 ≤ v)
    (hRN : R ≤ N^u) (hmesh : N^(-v*u) ≤ δ) (hlarge : 4 ≤ N^u)
    (hdecode : ∀ i, 0 < weight i → readout (palette i) = fun e => ⌊velocity i e/δ⌋)
    (hdiam : ∀ i j, 0 < weight i → 0 < weight j → parent i = parent j →
      ∀ e, |velocity i e-velocity j e| ≤ R) :
    ∀ i, (((univ.filter (fun j => 0 < weight j ∧ parent j = parent i)).image palette).card : ℝ)
      ≤ N^(2*(v+2)*u) := by
  intro i
  have hcard := conditional_planar_palette_card_of_diameter weight parent palette
    readout hinj velocity δ R hδ hR hdecode hdiam i
  have hbox := tangent_velocity_box_bound hN hδ hu hv hRN hmesh hlarge
  calc
    _ ≤ (2*R/δ+2)^2 := hcard
    _ ≤ (N^((v+2)*u))^2 := pow_le_pow_left₀ (by positivity) hbox 2
    _ = _ := by
      rw [← Real.rpow_two,← Real.rpow_mul (by linarith : 0 ≤ N)]
      congr 1
      ring

end

end Submission.Lib.K4ConditionalVelocityAlphabet
