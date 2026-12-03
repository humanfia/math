import Mathlib
import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush.Balanced
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/SpreadBush/Zoom.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o141 (br3_rw_ahlfors_two_scale_gain), branch x0514, file Submission/Lib/BR3SpreadBush/Zoom.lean (commit 2e096d0, x0514's pending lib contribution Submission.Lib.BR3SpreadBush; own code of session x0514, first written under Submission/Obl/br3_rw_ahlfors_two_scale_gain/). Only the namespace was changed; to be replaced by an import once it is in lib.


/-!
# The canonical zoom count

Adapted from: here:o141 (own code of session x0514, first written on o141 branch x0514
under `Submission/Obl/br3_rw_ahlfors_two_scale_gain/`).

Zoom a point cell `Q` of mesh `Δ` (with `Δ * Δ = ρ`) by `1/(3Δ)`.
For a chosen family `S x` of line cells met by the fibre of each selected point `x`,
replace the lines of `x` in the cell `τ` by ONE canonical zoomed line, determined by
`τ` and the height bin of `x`. The result is a configuration of the frozen type at
scale `Δ`; an incidence estimate there bounds from below the number of occupied
(cell, height bin) pairs, i.e. `∑_{τ ∈ B} hcount Q τ`.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset
open Submission.Lib.BR3Incidence (Plane residual)

/-- The configuration predicate `C` of the frozen statements, at scale `ρ`. -/
structure ZCfg (ρ η s d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane) :
    Prop where
  nonempty : P.Nonempty
  box : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1
  sep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y
  frost : ∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
    ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card
  mpos : 0 < m
  fiber : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
    (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
    (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧
    (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)

/-- Zoom of the point cell `Q` at mesh `Δ` into `[0,2/3) × [0,1/3)`. -/
noncomputable def zpt (Δ : ℝ) (Q : ℤ × ℤ) (x : Plane) : Plane :=
  !₂[2 * (x 0 - Q.1 * Δ) / (3 * Δ), (x 1 - Q.2 * Δ) / (3 * Δ)]

/-- Inverse of the zoom. -/
noncomputable def zinv (Δ : ℝ) (Q : ℤ × ℤ) (y : Plane) : Plane :=
  !₂[Q.1 * Δ + 3 * Δ * y 0 / 2, Q.2 * Δ + 3 * Δ * y 1]

theorem zinv_zpt {Δ : ℝ} (hΔ : Δ ≠ 0) (Q : ℤ × ℤ) (x : Plane) :
    zinv Δ Q (zpt Δ Q x) = x := by
  ext i
  fin_cases i
  · simp [zinv, zpt]; field_simp; ring
  · simp [zinv, zpt]; field_simp; ring

theorem zpt_injective {Δ : ℝ} (hΔ : Δ ≠ 0) (Q : ℤ × ℤ) : Function.Injective (zpt Δ Q) := by
  intro x y h
  rw [← zinv_zpt hΔ Q x, ← zinv_zpt hΔ Q y, h]

/-- Canonical intercept of the height bin `b`. -/
noncomputable def cint (ρ : ℝ) (b : ℤ) : ℝ := 6 * ρ * ((b : ℝ) + 1 / 2)

/-- Canonical zoomed line of the line cell `τ` and the height bin `b`. -/
noncomputable def zln (ρ Δ : ℝ) (Q τ : ℤ × ℤ) (b : ℤ) : Plane :=
  !₂[(τ.1 : ℝ) * Δ / 2, (cint ρ b + ((τ.1 : ℝ) * Δ) * (Q.1 * Δ) - Q.2 * Δ) / (3 * Δ)]

theorem zresidual {ρ Δ : ℝ} (hΔ : Δ ≠ 0) (Q τ : ℤ × ℤ) (b : ℤ) (x : Plane) :
    (zpt Δ Q x) 1 - (zln ρ Δ Q τ b) 0 * (zpt Δ Q x) 0 - (zln ρ Δ Q τ b) 1 =
      (x 1 - ((τ.1 : ℝ) * Δ) * x 0 - cint ρ b) / (3 * Δ) := by
  simp [zpt, zln]
  field_simp
  ring

theorem height_cint {ρ Δ : ℝ} (hρ : 0 < ρ) (τ : ℤ × ℤ) (x : Plane) :
    |x 1 - ((τ.1 : ℝ) * Δ) * x 0 - cint ρ (heightBin ρ Δ τ x)| ≤ 3 * ρ := by
  unfold heightBin cint
  set v := x 1 - ((τ.1 : ℝ) * Δ) * x 0
  have h6 : 0 < 6 * ρ := by positivity
  have hf := Int.floor_le (v / (6 * ρ))
  have hf' := Int.lt_floor_add_one (v / (6 * ρ))
  have h1 : (⌊v / (6 * ρ)⌋ : ℝ) * (6 * ρ) ≤ v := by
    have := mul_le_mul_of_nonneg_right hf h6.le
    rwa [div_mul_cancel₀ v h6.ne'] at this
  have h2 : v < ((⌊v / (6 * ρ)⌋ : ℝ) + 1) * (6 * ρ) := by
    have := mul_lt_mul_of_pos_right hf' h6
    rwa [div_mul_cancel₀ v h6.ne'] at this
  rw [abs_le]
  constructor <;> nlinarith

/-- The zoomed canonical fibre over a zoomed point. -/
noncomputable def zfib (ρ Δ : ℝ) (Q : ℤ × ℤ) (S : Plane → Finset (ℤ × ℤ)) (y : Plane) :
    Finset Plane :=
  (S (zinv Δ Q y)).image (fun τ => zln ρ Δ Q τ (heightBin ρ Δ τ (zinv Δ Q y)))

theorem pcell_bounds {Δ : ℝ} (hΔ : 0 < Δ) {Q : ℤ × ℤ} {x : Plane} (h : pcell Δ x = Q) :
    ((Q.1 : ℝ) * Δ ≤ x 0 ∧ x 0 < (Q.1 : ℝ) * Δ + Δ) ∧
      ((Q.2 : ℝ) * Δ ≤ x 1 ∧ x 1 < (Q.2 : ℝ) * Δ + Δ) := by
  have h0 : ⌊x 0 / Δ⌋ = Q.1 := congrArg Prod.fst h
  have h1 : ⌊x 1 / Δ⌋ = Q.2 := congrArg Prod.snd h
  have a0 := Int.floor_le (x 0 / Δ)
  have b0 := Int.lt_floor_add_one (x 0 / Δ)
  have a1 := Int.floor_le (x 1 / Δ)
  have b1 := Int.lt_floor_add_one (x 1 / Δ)
  rw [h0] at a0 b0
  rw [h1] at a1 b1
  have e0 : x 0 = (x 0 / Δ) * Δ := by field_simp
  have e1 : x 1 = (x 1 / Δ) * Δ := by field_simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right a0 hΔ.le; linarith
  · have := mul_lt_mul_of_pos_right b0 hΔ; linarith
  · have := mul_le_mul_of_nonneg_right a1 hΔ.le; linarith
  · have := mul_lt_mul_of_pos_right b1 hΔ; linarith

theorem lcell_slope_bounds {Δ : ℝ} (hΔ : 0 < Δ) {l : Plane} (hl : |l 0| ≤ 1) :
    -1 - Δ ≤ ((lcell Δ l).1 : ℝ) * Δ ∧ ((lcell Δ l).1 : ℝ) * Δ ≤ 1 := by
  change -1 - Δ ≤ (⌊l 0 / Δ⌋ : ℝ) * Δ ∧ (⌊l 0 / Δ⌋ : ℝ) * Δ ≤ 1
  have a := Int.floor_le (l 0 / Δ)
  have b := Int.lt_floor_add_one (l 0 / Δ)
  rw [abs_le] at hl
  have e : l 0 = (l 0 / Δ) * Δ := by field_simp
  constructor
  · have := mul_lt_mul_of_pos_right b hΔ; nlinarith
  · have := mul_le_mul_of_nonneg_right a hΔ.le; nlinarith

open Classical in
/-- **Canonical zoom count.** -/
theorem canonical_zoom_count {s d b α ηa ρa ca : ℝ}
    (hB : ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρa → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane),
      ZCfg ρ' ηa s d P' m' T' → ca * ρ' ^ (-b + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ = ρ) (hΔa : Δ < ρa)
    (hΔsmall : Δ ≤ 1 / 8)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hTbox : ∀ x ∈ P, ∀ l ∈ T x, |l 0| ≤ 1)
    (Q : ℤ × ℤ) (B : Finset (ℤ × ℤ))
    (X : Finset Plane) (hX : X.Nonempty) (hXP : X ⊆ P) (hXQ : ∀ x ∈ X, pcell Δ x = Q)
    (S : Plane → Finset (ℤ × ℤ)) (mz : ℕ) (hmz : 0 < mz)
    (hSB : ∀ x ∈ X, S x ⊆ B)
    (hSmet : ∀ x ∈ X, ∀ τ ∈ S x, ∃ l ∈ T x, lcell Δ l = τ)
    (hScard : ∀ x ∈ X, (S x).card = mz)
    (hSpar : ∀ x ∈ X, ∀ τ ∈ S x, ∀ τ' ∈ S x, τ ≠ τ' → 2 ≤ |τ.1 - τ'.1|)
    (hSnc : ∀ x ∈ X, ∀ z r : ℝ, Δ ≤ r → r ≤ 1 →
      (((S x).filter (fun τ => |(τ.1 : ℝ) * Δ / 2 - z| ≤ r)).card : ℝ) ≤
        Δ ^ (-ηa) * r ^ s * mz)
    (hXsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ dist (zpt Δ Q x) (zpt Δ Q y))
    (hXnc : ∀ (w : Plane) (r : ℝ), Δ ≤ r → r ≤ 1 →
      (((X.image (zpt Δ Q)).filter (fun y => dist y w ≤ r)).card : ℝ) ≤
        Δ ^ (-ηa) * r ^ d * X.card) :
    ca * Δ ^ (-b + α) * mz ≤ ∑ τ ∈ B, (hcount ρ Δ P T Q τ : ℝ) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  set P' : Finset Plane := X.image (zpt Δ Q) with hP'
  set T' : Plane → Finset Plane := zfib ρ Δ Q S with hT'
  have hinj := zpt_injective hΔ0 Q
  have hP'card : P'.card = X.card := card_image_of_injective X hinj
  -- the fibre over a zoomed point
  have hT'x : ∀ x : Plane, T' (zpt Δ Q x) =
      (S x).image (fun τ => zln ρ Δ Q τ (heightBin ρ Δ τ x)) := by
    intro x
    simp only [hT', zfib, zinv_zpt hΔ0 Q x]
  -- slope coordinate of canonical lines
  have hzln0 : ∀ τ : ℤ × ℤ, ∀ b' : ℤ, (zln ρ Δ Q τ b') 0 = (τ.1 : ℝ) * Δ / 2 := by
    intro τ b'; simp [zln]
  have hfibcard : ∀ x ∈ X, (T' (zpt Δ Q x)).card = mz := by
    intro x hx
    rw [hT'x x, card_image_of_injOn, hScard x hx]
    intro τ hτ τ' hτ' heq
    by_contra hne
    have h2 := hSpar x hx τ hτ τ' hτ' hne
    have h0 := congrArg (fun l : Plane => l 0) heq
    simp only [hzln0] at h0
    have : (τ.1 : ℝ) = τ'.1 := by
      have := mul_right_cancel₀ (by positivity : Δ / 2 ≠ 0)
        (show (τ.1 : ℝ) * (Δ / 2) = (τ'.1 : ℝ) * (Δ / 2) by linarith)
      exact this
    have : τ.1 = τ'.1 := by exact_mod_cast this
    rw [this, sub_self, abs_zero] at h2
    norm_num at h2
  have hcfg : ZCfg Δ ηa s d P' mz T' := by
    refine ⟨hX.image _, ?_, ?_, ?_, hmz, ?_⟩
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ := pcell_bounds hΔ (hXQ x hx)
      simp only [zpt]
      simp
      constructor
      · rw [abs_le]; constructor
        · have : 0 ≤ 2 * (x 0 - Q.1 * Δ) / (3 * Δ) := by
            apply div_nonneg <;> nlinarith
          linarith
        · rw [div_le_one (by positivity)]; nlinarith
      · rw [abs_le]; constructor
        · have : 0 ≤ (x 1 - Q.2 * Δ) / (3 * Δ) := by
            apply div_nonneg <;> nlinarith
          linarith
        · rw [div_le_one (by positivity)]; nlinarith
    · intro y hy y' hy' hne
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨x', hx', rfl⟩ := mem_image.mp hy'
      exact hXsep x hx x' hx' (fun h => hne (by rw [h]))
    · intro w r hr hr1
      have := hXnc w r hr hr1
      rw [hP'card]
      exact this
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      have hxP := hXP hx
      obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ := pcell_bounds hΔ (hXQ x hx)
      refine ⟨hfibcard x hx, ?_, ?_, ?_, ?_⟩
      · -- box
        intro L hL
        rw [hT'x x] at hL
        obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hL
        obtain ⟨l, hlT, hlτ⟩ := hSmet x hx τ hτ
        have hsl := lcell_slope_bounds hΔ (hTbox x hxP l hlT)
        rw [hlτ] at hsl
        have hc := height_cint (Δ := Δ) hρ τ x
        set θ : ℝ := (τ.1 : ℝ) * Δ
        constructor
        · rw [hzln0, abs_le]; constructor <;> nlinarith
        · simp only [zln]
          simp
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * Δ),
            div_le_one (by positivity)]
          have hsplit : cint ρ (heightBin ρ Δ τ x) + θ * (Q.1 * Δ) - Q.2 * Δ =
              (x 1 - Q.2 * Δ) - θ * (x 0 - Q.1 * Δ) -
                (x 1 - θ * x 0 - cint ρ (heightBin ρ Δ τ x)) := by ring
          rw [hsplit]
          have hθ : |θ| ≤ 1 + Δ := by rw [abs_le]; constructor <;> linarith
          have hx0 : |x 0 - Q.1 * Δ| ≤ Δ := by rw [abs_le]; constructor <;> linarith
          have hx1 : |x 1 - Q.2 * Δ| ≤ Δ := by rw [abs_le]; constructor <;> linarith
          have hprod : |θ * (x 0 - Q.1 * Δ)| ≤ (1 + Δ) * Δ := by
            rw [abs_mul]; exact mul_le_mul hθ hx0 (abs_nonneg _) (by linarith)
          calc |(x 1 - Q.2 * Δ) - θ * (x 0 - Q.1 * Δ) -
                (x 1 - θ * x 0 - cint ρ (heightBin ρ Δ τ x))|
              ≤ |x 1 - Q.2 * Δ| + |θ * (x 0 - Q.1 * Δ)| +
                  |x 1 - θ * x 0 - cint ρ (heightBin ρ Δ τ x)| := by
                calc _ ≤ |(x 1 - Q.2 * Δ) - θ * (x 0 - Q.1 * Δ)| +
                      |x 1 - θ * x 0 - cint ρ (heightBin ρ Δ τ x)| := abs_sub _ _
                  _ ≤ _ := by
                      have := abs_sub (x 1 - Q.2 * Δ) (θ * (x 0 - Q.1 * Δ))
                      linarith
            _ ≤ Δ + (1 + Δ) * Δ + 3 * ρ := by linarith
            _ ≤ 3 * Δ := by rw [← hΔρ]; nlinarith
      · -- separation
        intro L hL L' hL' hne
        rw [hT'x x] at hL hL'
        obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hL
        obtain ⟨τ', hτ', rfl⟩ := mem_image.mp hL'
        have hττ' : τ ≠ τ' := fun h => hne (by rw [h])
        have h2 := hSpar x hx τ hτ τ' hτ' hττ'
        have h2r : (2 : ℝ) ≤ |(τ.1 : ℝ) - τ'.1| := by exact_mod_cast h2
        have hc := coord_le_dist (zln ρ Δ Q τ (heightBin ρ Δ τ x))
          (zln ρ Δ Q τ' (heightBin ρ Δ τ' x)) 0
        rw [hzln0, hzln0] at hc
        have he : |(τ.1 : ℝ) * Δ / 2 - (τ'.1 : ℝ) * Δ / 2| =
            Δ / 2 * |(τ.1 : ℝ) - τ'.1| := by
          rw [show (τ.1 : ℝ) * Δ / 2 - (τ'.1 : ℝ) * Δ / 2 = Δ / 2 * ((τ.1 : ℝ) - τ'.1) by ring,
            abs_mul, abs_of_pos (by positivity : 0 < Δ / 2)]
        rw [he] at hc
        nlinarith
      · -- nonconcentration
        intro w r hr hr1
        rw [hfibcard x hx]
        refine le_trans ?_ (hSnc x hx (w 0) r hr hr1)
        rw [hT'x x]
        apply Nat.cast_le.mpr
        calc ((((S x).image (fun τ => zln ρ Δ Q τ (heightBin ρ Δ τ x))).filter
              (fun l => dist l w ≤ r)).card)
            ≤ (((S x).filter (fun τ => |(τ.1 : ℝ) * Δ / 2 - w 0| ≤ r)).image
                (fun τ => zln ρ Δ Q τ (heightBin ρ Δ τ x))).card := by
              apply card_le_card
              intro L hL
              obtain ⟨hLimg, hLd⟩ := mem_filter.mp hL
              obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hLimg
              refine mem_image.mpr ⟨τ, mem_filter.mpr ⟨hτ, ?_⟩, rfl⟩
              have := coord_le_dist (zln ρ Δ Q τ (heightBin ρ Δ τ x)) w 0
              rw [hzln0] at this
              linarith
          _ ≤ _ := card_image_le
      · -- incidence
        intro L hL
        rw [hT'x x] at hL
        obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hL
        rw [zresidual hΔ0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 3 * Δ),
          div_le_iff₀ (by positivity)]
        have hc := height_cint (Δ := Δ) hρ τ x
        nlinarith
  have hR := hB Δ hΔ hΔa P' mz T' hcfg
  -- the union lies among canonical lines of occupied (cell, bin) pairs
  have hsub : P'.biUnion T' ⊆ B.biUnion (fun τ =>
      ((users Δ P T Q τ).image (heightBin ρ Δ τ)).image (zln ρ Δ Q τ)) := by
    intro L hL
    obtain ⟨y, hy, hLy⟩ := mem_biUnion.mp hL
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hT'x x] at hLy
    obtain ⟨τ, hτ, rfl⟩ := mem_image.mp hLy
    refine mem_biUnion.mpr ⟨τ, hSB x hx hτ, mem_image.mpr ⟨heightBin ρ Δ τ x, ?_, rfl⟩⟩
    refine mem_image.mpr ⟨x, ?_, rfl⟩
    exact mem_filter.mpr ⟨hXP hx, hXQ x hx, hSmet x hx τ hτ⟩
  have hcount : ((P'.biUnion T').card : ℝ) ≤ ∑ τ ∈ B, (hcount ρ Δ P T Q τ : ℝ) := by
    have h1 := card_le_card hsub
    have h2 := card_biUnion_le (s := B) (t := fun τ =>
      ((users Δ P T Q τ).image (heightBin ρ Δ τ)).image (zln ρ Δ Q τ))
    have h3 : ∑ τ ∈ B, (((users Δ P T Q τ).image (heightBin ρ Δ τ)).image
        (zln ρ Δ Q τ)).card ≤ ∑ τ ∈ B, hcount ρ Δ P T Q τ := by
      apply sum_le_sum
      intro τ _
      exact card_image_le
    have := h1.trans (h2.trans h3)
    exact_mod_cast this
  linarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush
