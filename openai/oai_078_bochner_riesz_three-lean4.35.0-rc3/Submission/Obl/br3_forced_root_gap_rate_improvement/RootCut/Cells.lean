import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.Restrict
import Submission.Obl.br3_packet_preliminary_rate.ContribGeometry

/-!
# Root localizers of mesh `h`

A root localizer is a pair of grid cells of mesh `h` (in practice `h = ε^b*`): one for
the velocity and one for the root position of an atom.  An endpoint aperture of smaller
depth at least `b*` determines, up to a bounded list, the cells of all potential
contributors of its compatible sites: they are the cells within a fixed number `N` of the
cells of its velocity center and of its position center transported to the root time.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

/-- The keys of root localizers. -/
abbrev Key := (ℤ × ℤ) × (ℤ × ℤ)

/-- The localizer key of a velocity and a position. -/
noncomputable def cellKey (h : ℝ) (v x : E2) : Key := (cellIdx h v, cellIdx h x)

/-- The localizer key of a root atom. -/
noncomputable def atomKey (S : PacketSystem) (h : ℝ) (i : Fin S.n) : Key :=
  cellKey h (S.V i) (S.X i)

/-- The localizer key of the root centers of an endpoint aperture. -/
noncomputable def apKey (S : PacketSystem) (h : ℝ) (D : Aperture) : Key :=
  cellKey h D.z (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z)

/-- The keys within `N` of a key, in every one of the four integer coordinates. -/
def closeKeys (N : ℕ) (κ : Key) : Finset Key :=
  (Finset.Icc (κ.1.1 - N) (κ.1.1 + N) ×ˢ Finset.Icc (κ.1.2 - N) (κ.1.2 + N)) ×ˢ
    (Finset.Icc (κ.2.1 - N) (κ.2.1 + N) ×ˢ Finset.Icc (κ.2.2 - N) (κ.2.2 + N))

theorem card_Icc_sym (c : ℤ) (N : ℕ) :
    (Finset.Icc (c - N) (c + N)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega

theorem card_closeKeys (N : ℕ) (κ : Key) : (closeKeys N κ).card = (2 * N + 1) ^ 4 := by
  unfold closeKeys
  simp only [Finset.card_product, card_Icc_sym]
  ring

theorem mem_closeKeys {N : ℕ} {κ κ' : Key} :
    κ' ∈ closeKeys N κ ↔
      (|κ'.1.1 - κ.1.1| ≤ N ∧ |κ'.1.2 - κ.1.2| ≤ N) ∧
        (|κ'.2.1 - κ.2.1| ≤ N ∧ |κ'.2.2 - κ.2.2| ≤ N) := by
  unfold closeKeys
  simp only [Finset.mem_product, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- Floors of two reals at distance at most `c` differ by at most `N` when `c ≤ N`. -/
theorem abs_floor_sub_le {x y c : ℝ} {N : ℕ} (hxy : |x - y| ≤ c) (hc : c ≤ N) :
    |⌊x⌋ - ⌊y⌋| ≤ (N : ℤ) := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 := Int.floor_le y
  have h4 := Int.lt_floor_add_one y
  rw [abs_le] at hxy
  have hlt : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) < N + 1 := by push_cast; linarith
  have hgt : -((N : ℝ) + 1) < ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by push_cast; linarith
  rw [abs_le]
  constructor
  · have : -((N : ℤ) + 1) < ⌊x⌋ - ⌊y⌋ := by exact_mod_cast hgt
    omega
  · have : ⌊x⌋ - ⌊y⌋ < (N : ℤ) + 1 := by exact_mod_cast hlt
    omega

/-- Two points at distance at most `c h` have grid cells within `N` when `c ≤ N`. -/
theorem cellIdx_close {h c : ℝ} (hh : 0 < h) {N : ℕ} (hc : c ≤ N) {v z : E2}
    (hvz : ‖v - z‖ ≤ c * h) :
    |(cellIdx h v).1 - (cellIdx h z).1| ≤ N ∧ |(cellIdx h v).2 - (cellIdx h z).2| ≤ N := by
  have hcoord : ∀ j : Fin 2, |v j / h - z j / h| ≤ c := by
    intro j
    have h1 : |v j - z j| ≤ c * h := by
      have := abs_coord_le_norm (v - z) j
      simp only [PiLp.sub_apply] at this
      linarith
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact h1
  exact ⟨abs_floor_sub_le (hcoord 0) hc, abs_floor_sub_le (hcoord 1) hc⟩

/-- The norm of a vector is at most the sum of its coordinates in any orthonormal frame. -/
theorem norm_le_of_frame (U : E2 →ₗᵢ[ℝ] E2) (x : E2) :
    ‖x‖ ≤ |(U x) 0| + |(U x) 1| := by
  rw [← U.norm_map x]
  exact norm_le_abs_add_abs (U x)

/-- The number of cells allowed around an aperture: `N = ⌈4 r + 14⌉ + 1` with
`r = 2 R + 1`. -/
noncomputable def apertureSpread (R : ℝ) : ℕ := ⌈4 * (2 * R + 1) + 14⌉₊ + 1

variable {S : PacketSystem} {B : ClassBounds}

/-- **Contributor localizers.** Every potential contributor of a site compatible with an
admissible aperture of smaller depth at least `b*` has its localizer key, at mesh
`h = ε^b*`, within `apertureSpread R` of the key of the aperture. -/
theorem contrib_atomKey_mem_closeKeys (hS : S.InClass B) (hB : B.Valid) {bstar : ℝ}
    {O : Fin S.m} {D : Aperture} (hadm : S.Admissible D) (hcomp : S.Compat O D)
    (hb : bstar ≤ D.b) {i : Fin S.n}
    (hi : i ∈ S.contrib (2 * B.R + 1) (S.coarse O)) :
    atomKey S (S.ε ^ bstar) i ∈ closeKeys (apertureSpread B.R) (apKey S (S.ε ^ bstar) D) := by
  have ht : 0 ≤ S.t := (hB.2.1.trans_le hS.2.2.2.2.2.1).le
  have hR0 : 0 ≤ 2 * B.R + 1 := by linarith [hB.2.2.2.2.1]
  have hrect := PacketSystem.contrib_mem_enlarged_rect hS ht hadm hcomp hR0 hi
  set h := S.ε ^ bstar with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hS.1 _
  have hbh : S.ε ^ D.b ≤ h := Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hb
  have hab : S.ε ^ D.a ≤ S.ε ^ D.b :=
    Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hadm.2.1
  set c := 2 * (2 * B.R + 1) + 7 with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hspread : 2 * c ≤ (apertureSpread B.R : ℝ) := by
    unfold apertureSpread
    have := Nat.le_ceil (4 * (2 * B.R + 1) + 14)
    push_cast
    linarith
  have hV : ‖S.V i - D.z‖ ≤ (2 * c) * h := by
    refine (norm_le_of_frame D.U _).trans ?_
    have h0 := hrect.1.1
    have h1 := hrect.1.2
    have e1 : c * S.ε ^ D.b ≤ c * h := mul_le_mul_of_nonneg_left hbh hc0
    have e2 : c * S.ε ^ D.a ≤ c * h := mul_le_mul_of_nonneg_left (hab.trans hbh) hc0
    linarith
  have hX : ‖S.X i - (D.w + ((1 : ℝ) / 2 - S.boxCenter D.k) • D.z)‖ ≤ (2 * c) * h := by
    refine (norm_le_of_frame D.U _).trans ?_
    have h0 := hrect.2.1
    have h1 := hrect.2.2
    have e1 : c * S.ε ^ D.b ≤ c * h := mul_le_mul_of_nonneg_left hbh hc0
    have e2 : c * S.ε ^ D.a ≤ c * h := mul_le_mul_of_nonneg_left (hab.trans hbh) hc0
    linarith
  obtain ⟨hV1, hV2⟩ := cellIdx_close hh hspread hV
  obtain ⟨hX1, hX2⟩ := cellIdx_close hh hspread hX
  rw [mem_closeKeys]
  exact ⟨⟨hV1, hV2⟩, hX1, hX2⟩

/-! ## Cell centers -/

/-- The center of the grid cell `k` of mesh `h`. -/
noncomputable def cellCenter (h : ℝ) (k : ℤ × ℤ) : E2 :=
  WithLp.toLp 2 ![((k.1 : ℝ) + 1 / 2) * h, ((k.2 : ℝ) + 1 / 2) * h]

theorem cellCenter_apply_zero (h : ℝ) (k : ℤ × ℤ) :
    cellCenter h k 0 = ((k.1 : ℝ) + 1 / 2) * h := rfl

theorem cellCenter_apply_one (h : ℝ) (k : ℤ × ℤ) :
    cellCenter h k 1 = ((k.2 : ℝ) + 1 / 2) * h := rfl

/-- A point of the grid cell `k` is within `h` of its center. -/
theorem norm_sub_cellCenter_le {h : ℝ} (hh : 0 < h) {x : E2} :
    ‖x - cellCenter h (cellIdx h x)‖ ≤ h := by
  have hc := nearCell_cellIdx h x
  have h0 : |(x - cellCenter h (cellIdx h x)) 0| ≤ h / 2 := by
    have := hc.1
    simp only [PiLp.sub_apply, cellCenter_apply_zero]
    rw [show x 0 - (((cellIdx h x).1 : ℝ) + 1 / 2) * h =
      (x 0 / h - (((cellIdx h x).1 : ℝ) + 1 / 2)) * h by field_simp, abs_mul,
      abs_of_pos hh]
    nlinarith
  have h1 : |(x - cellCenter h (cellIdx h x)) 1| ≤ h / 2 := by
    have := hc.2
    simp only [PiLp.sub_apply, cellCenter_apply_one]
    rw [show x 1 - (((cellIdx h x).2 : ℝ) + 1 / 2) * h =
      (x 1 / h - (((cellIdx h x).2 : ℝ) + 1 / 2)) * h by field_simp, abs_mul,
      abs_of_pos hh]
    nlinarith
  have := norm_le_abs_add_abs (x - cellCenter h (cellIdx h x))
  linarith

/-- Every point of a grid cell lies in the rectangle of half-widths `h, h` around its
center, in every orientation. -/
theorem inRect_cellCenter {h : ℝ} (hh : 0 < h) (U : E2 →ₗᵢ[ℝ] E2) (x : E2) :
    InRect U (cellCenter h (cellIdx h x)) h h x := by
  have hn := norm_sub_cellCenter_le hh (x := x)
  have hU : ‖U (x - cellCenter h (cellIdx h x))‖ ≤ h := by rw [U.norm_map]; exact hn
  exact ⟨(abs_coord_le_norm _ 0).trans hU, (abs_coord_le_norm _ 1).trans hU⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut
