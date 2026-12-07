-- Adapted from this LOT tree, obligation o060, session x0568, commit 235d2161e9a66984e54ef4359970e9d5b01bf69b
-- Source: Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Direct/GridRelativeCode.lean
-- Earlier source attributions retained. Pending generic library was not accepted at adaptation time.

import Mathlib

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.GridRelative

open scoped Classical

/- The translated-grid convention and centre estimate follow this LOT
 tree, o150 x0547 at a9623e833afa8ca5f941efbc27d41a193ec61bc6,
 Cell/LocalPrepared.lean, gridLabel and abs_sub_gridCentre_le. The
 finite relative shear code below is constructed here for o060. -/

noncomputable def relativeGrid (w : ℝ) (j : Fin 16) (off x : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun a => ⌊(x a + off a) / w - (j : ℕ) / (16 : ℝ)⌋

noncomputable def relativeGridCenter (w : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (P : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun a => w * ((P a : ℝ) + (j : ℕ) / 16 + 1 / 2) - off a

theorem relativeGrid_center_error {w : ℝ} (hw : 0 < w) (j : Fin 16)
    (off x : Fin 4 → ℝ) (a : Fin 4) :
    |x a - relativeGridCenter w j off (relativeGrid w j off x) a| ≤ w / 2 := by
  have hlo := Int.floor_le ((x a + off a) / w - (j : ℕ) / (16 : ℝ))
  have hhi := Int.lt_floor_add_one ((x a + off a) / w - (j : ℕ) / (16 : ℝ))
  have hlow := mul_le_mul_of_nonneg_left hlo hw.le
  have hhigh := mul_lt_mul_of_pos_left hhi hw
  rw [mul_sub, mul_div_cancel₀ _ hw.ne'] at hlow hhigh
  change |x a - (w * ((⌊(x a + off a) / w - (j : ℕ) / (16 : ℝ)⌋ : ℝ) +
    (j : ℕ) / 16 + 1 / 2) - off a)| ≤ w / 2
  rw [abs_le]
  constructor <;> nlinarith only [hlow, hhigh]

/-- The shear of the position coordinates when the positions were divided by two. -/
noncomputable def relativeShear (lam : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, x 1, x 2 + lam * x 0 / 2, x 3 + lam * x 1 / 2]

theorem relativeShear_error {w lam : ℝ} (hw : 0 ≤ w) (hlam : |lam| ≤ 1)
    (x y : Fin 4 → ℝ) (hxy : ∀ a, |x a - y a| ≤ w / 2) :
    ∀ a, |relativeShear lam x a - relativeShear lam y a| ≤ w := by
  have hpos (a b : Fin 4) :
      |(x a + lam * x b / 2) - (y a + lam * y b / 2)| ≤ w := by
    have hl : |lam * (x b - y b) / 2| ≤ w / 4 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hm := mul_le_mul hlam (hxy b) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      nlinarith only [hm]
    have ht := abs_add_le (x a - y a) (lam * (x b - y b) / 2)
    have he : (x a + lam * x b / 2) - (y a + lam * y b / 2) =
        (x a - y a) + lam * (x b - y b) / 2 := by ring
    rw [he]
    linarith only [ht, hl, hxy a, hw]
  intro a
  fin_cases a
  · exact (hxy 0).trans (by linarith)
  · exact (hxy 1).trans (by linarith)
  · exact hpos 2 0
  · exact hpos 3 1

/-- Nearby real coordinates have uniformly nearby integer grid labels. -/
theorem relativeGrid_near {w : ℝ} (hw : 0 < w) (j : Fin 16)
    (off x y : Fin 4 → ℝ) (hxy : ∀ a, |x a - y a| ≤ w) :
    ∀ a, |relativeGrid w j off x a - relativeGrid w j off y a| ≤ 3 := by
  intro a
  have hxlo := Int.floor_le ((x a + off a) / w - (j : ℕ) / (16 : ℝ))
  have hxhi := Int.lt_floor_add_one ((x a + off a) / w - (j : ℕ) / (16 : ℝ))
  have hylo := Int.floor_le ((y a + off a) / w - (j : ℕ) / (16 : ℝ))
  have hyhi := Int.lt_floor_add_one ((y a + off a) / w - (j : ℕ) / (16 : ℝ))
  have hdiff : |(x a + off a) / w - (y a + off a) / w| ≤ 1 := by
    rw [← sub_div, show x a + off a - (y a + off a) = x a - y a by ring,
      abs_div, abs_of_pos hw, div_le_one hw]
    exact hxy a
  obtain ⟨hdlo, hdhi⟩ := abs_le.mp hdiff
  have hreal : |(relativeGrid w j off x a : ℝ) - (relativeGrid w j off y a : ℝ)| ≤ 3 := by
    change |(⌊(x a + off a) / w - (j : ℕ) / (16 : ℝ)⌋ : ℝ) -
      (⌊(y a + off a) / w - (j : ℕ) / (16 : ℝ)⌋ : ℝ)| ≤ 3
    rw [abs_le]
    constructor <;> linarith only [hxlo, hxhi, hylo, hyhi, hdlo, hdhi]
  exact_mod_cast hreal

/-- A fixed alphabet of seven choices per coordinate decodes every nearby grid. -/
theorem exists_relative_grid_code {Ω P : Type*} (p : Ω → P) (q : Ω → Fin 4 → ℤ)
    (center : P → Fin 4 → ℤ)
    (hnear : ∀ ω a, |q ω a - center (p ω) a| ≤ 3) :
    ∃ (code : Ω → Fin (7 ^ 4)) (decode : P → Fin (7 ^ 4) → Fin 4 → ℤ)
      (menu : P → Finset (Fin 4 → ℤ)),
      (∀ ω, decode (p ω) (code ω) = q ω) ∧
      (∀ ω, q ω ∈ menu (p ω)) ∧ ∀ z, (menu z).card ≤ 7 ^ 4 := by
  classical
  let slots := Fin 4 → Fin 7
  have hcard : Fintype.card slots = 7 ^ 4 := by simp [slots]
  let e : slots ≃ Fin (7 ^ 4) := (Fintype.equivFin slots).trans (finCongr hcard)
  let code0 : Ω → slots := fun ω a =>
    ⟨(q ω a - center (p ω) a + 3).toNat, by
      have h := abs_le.mp (hnear ω a)
      omega⟩
  let decode : P → Fin (7 ^ 4) → Fin 4 → ℤ := fun z c a =>
    center z a + ((e.symm c a).val : ℤ) - 3
  have hdecode (ω : Ω) : decode (p ω) (e (code0 ω)) = q ω := by
    funext a
    change center (p ω) a + (((e.symm (e (code0 ω)) a).val : ℕ) : ℤ) - 3 = q ω a
    rw [e.symm_apply_apply]
    change center (p ω) a + ((q ω a - center (p ω) a + 3).toNat : ℤ) - 3 = q ω a
    have h := abs_le.mp (hnear ω a)
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  let menu : P → Finset (Fin 4 → ℤ) := fun z => Finset.univ.image (decode z)
  refine ⟨fun ω => e (code0 ω), decode, menu, hdecode, ?_, ?_⟩
  · intro ω
    rw [← hdecode ω]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro z
    exact (Finset.card_image_le).trans (by simp)

/-- A bounded shear has a fixed relative code even when its absolute grids grow
with the physical population. The grid shift and all offsets are arbitrary. -/
theorem exists_shear_grid_code {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off : Fin 4 → ℝ) :
    ∀ {Ω : Type*} (x : Ω → Fin 4 → ℝ),
    ∃ (code : Ω → Fin (7 ^ 4))
      (decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → Fin 4 → ℤ)
      (menu : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ)),
      (∀ ω, decode (relativeGrid w j off (x ω)) (code ω) =
        relativeGrid w j off (relativeShear lam (x ω))) ∧
      (∀ ω, relativeGrid w j off (relativeShear lam (x ω)) ∈
        menu (relativeGrid w j off (x ω))) ∧
      ∀ P, (menu P).card ≤ 7 ^ 4 := by
  intro Ω x
  let center : (Fin 4 → ℤ) → Fin 4 → ℤ := fun P =>
    relativeGrid w j off (relativeShear lam (relativeGridCenter w j off P))
  apply exists_relative_grid_code _ _ center
  intro ω a
  exact relativeGrid_near hw j off _ _
    (relativeShear_error hw.le hlam _ _ (relativeGrid_center_error hw j off (x ω))) a

/-- The decoder and its finite menu can be fixed for all real coordinate
arrays at once, before any physical population is chosen. -/
theorem exists_uniform_shear_grid_decoder {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off : Fin 4 → ℝ) :
    ∃ (code : (Fin 4 → ℝ) → Fin (7 ^ 4))
      (decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → Fin 4 → ℤ)
      (menu : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ)),
      (∀ x, decode (relativeGrid w j off x) (code x) =
        relativeGrid w j off (relativeShear lam x)) ∧
      (∀ x, relativeGrid w j off (relativeShear lam x) ∈
        menu (relativeGrid w j off x)) ∧
      ∀ P, (menu P).card ≤ 7 ^ 4 :=
  exists_shear_grid_code hw hlam j off id

/-- Independent input/output shifts and offsets, and an arbitrary affine
translation, leave the relative alphabet fixed. All maps are chosen before
any population, including the decoder's dependence on the nominal cell. -/
theorem exists_affine_shear_grid_decoder {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j j' : Fin 16) (off off' translation : Fin 4 → ℝ) :
    ∃ (code : (Fin 4 → ℝ) → Fin (7 ^ 4))
      (decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → Fin 4 → ℤ)
      (menu : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ)),
      (∀ x, decode (relativeGrid w j off x) (code x) =
        relativeGrid w j' off' (fun a => relativeShear lam x a + translation a)) ∧
      (∀ x, relativeGrid w j' off' (fun a => relativeShear lam x a + translation a) ∈
        menu (relativeGrid w j off x)) ∧
      ∀ P, (menu P).card ≤ 7 ^ 4 := by
  let center : (Fin 4 → ℤ) → Fin 4 → ℤ := fun P =>
    relativeGrid w j' off' (fun a =>
      relativeShear lam (relativeGridCenter w j off P) a + translation a)
  apply exists_relative_grid_code _ _ center
  intro x a
  apply relativeGrid_near hw j' off'
  intro b
  simpa only [add_sub_add_right_eq_sub] using
    relativeShear_error hw.le hlam x (relativeGridCenter w j off (relativeGrid w j off x))
      (relativeGrid_center_error hw j off x) b

/-- The output mesh may be arbitrarily coarser than the nominal mesh.
Its shift, offset and affine translation are still entirely independent. -/
theorem exists_coarse_affine_shear_grid_decoder {w w' lam : ℝ}
    (hw : 0 < w) (hww' : w ≤ w') (hlam : |lam| ≤ 1)
    (j j' : Fin 16) (off off' translation : Fin 4 → ℝ) :
    ∃ (code : (Fin 4 → ℝ) → Fin (7 ^ 4))
      (decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → Fin 4 → ℤ)
      (menu : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ)),
      (∀ x, decode (relativeGrid w j off x) (code x) =
        relativeGrid w' j' off' (fun a => relativeShear lam x a + translation a)) ∧
      (∀ x, relativeGrid w' j' off' (fun a => relativeShear lam x a + translation a) ∈
        menu (relativeGrid w j off x)) ∧
      ∀ P, (menu P).card ≤ 7 ^ 4 := by
  let center : (Fin 4 → ℤ) → Fin 4 → ℤ := fun P =>
    relativeGrid w' j' off' (fun a =>
      relativeShear lam (relativeGridCenter w j off P) a + translation a)
  apply exists_relative_grid_code _ _ center
  intro x a
  apply relativeGrid_near (hw.trans_le hww') j' off'
  intro b
  have he := relativeShear_error hw.le hlam x
    (relativeGridCenter w j off (relativeGrid w j off x))
    (relativeGrid_center_error hw j off x) b
  simpa only [add_sub_add_right_eq_sub] using he.trans hww'

/-- Planar form: the nominal position is `X/2`, and the physical position
is `(X + lam V)/2`, with the same translated grid in all coordinates. -/
theorem exists_planar_shear_grid_code {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off : Fin 4 → ℝ) {Ω : Type*}
    (V X : Ω → EuclideanSpace ℝ (Fin 2)) :
    ∃ (code : Ω → Fin (7 ^ 4))
      (decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → Fin 4 → ℤ)
      (menu : (Fin 4 → ℤ) → Finset (Fin 4 → ℤ)),
      (∀ ω, decode (relativeGrid w j off ![V ω 0, V ω 1, X ω 0 / 2, X ω 1 / 2]) (code ω) =
        relativeGrid w j off ![V ω 0, V ω 1,
          (X ω 0 + lam * V ω 0) / 2, (X ω 1 + lam * V ω 1) / 2]) ∧
      (∀ ω, relativeGrid w j off ![V ω 0, V ω 1,
          (X ω 0 + lam * V ω 0) / 2, (X ω 1 + lam * V ω 1) / 2] ∈
        menu (relativeGrid w j off ![V ω 0, V ω 1, X ω 0 / 2, X ω 1 / 2])) ∧
      ∀ P, (menu P).card ≤ 7 ^ 4 := by
  have heq (ω : Ω) : relativeShear lam ![V ω 0, V ω 1, X ω 0 / 2, X ω 1 / 2] =
      ![V ω 0, V ω 1, (X ω 0 + lam * V ω 0) / 2, (X ω 1 + lam * V ω 1) / 2] := by
    funext a
    fin_cases a <;> simp [relativeShear] <;> ring
  simpa only [heq] using exists_shear_grid_code hw hlam j off
    (fun ω => ![V ω 0, V ω 1, X ω 0 / 2, X ω 1 / 2])

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.GridRelative
