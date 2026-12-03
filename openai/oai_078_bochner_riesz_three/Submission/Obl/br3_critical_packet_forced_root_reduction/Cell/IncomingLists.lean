import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalLists

/-!
# The incoming coarse label lists the line cells of the candidates

Paper, Section 11, "A faithful aperture and the incoming information": in absolute units
the line cell `F_T` of a candidate and the incoming coarse label `P_f` have the same
velocity depth `u_t - h` and position depth `t + u_t - h`, so `Ent(F_T | P_f, J)` is a
charged list.

The local system `Sl` of a localizer has the frame `(s, C_r, V_c, X_c)`: a site with
absolute time, velocity and position `(c, W, Y)` has local time `(c - C_r)/s + 1/2`,
local velocity `W - V_c` and local position `(Y - X_c - (c - C_r) V_c)/s`
(nominal localization with `b_* = 0`, `s = ε^r`). The incoming label records an anchor
time `a` and velocity/position centres `(v_c, x_c)` with
`|a - c| ≤ C_a s 2^(-n_t)`, `‖W - v_c‖ ≤ C_v`, `‖Y + (a - c) W - x_c‖ ≤ C_x`.
The list `incomingList` depends only on the frame and on `(a, v_c, x_c)`.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

variable {B : ClassBounds}

/-- The local time of an absolute time in the frame `(s, C_r)`. -/
noncomputable def frameTime (s Cr c : ℝ) : ℝ := (c - Cr) / s + 1 / 2

/-- The absolute time of the centre of a local box. -/
noncomputable def absBoxCenter (Sl : PacketSystem) (s Cr : ℝ) (k : ℤ) : ℝ :=
  Cr + s * (Sl.boxCenter k - 1 / 2)

/-- The local position centre predicted by the incoming label at a local box. -/
noncomputable def incomingCentre (Sl : PacketSystem) (s Cr : ℝ) (Vc Xc : E2) (a : ℝ)
    (vc xc : E2) (k : ℤ) : E2 :=
  s⁻¹ • (xc + (absBoxCenter Sl s Cr k - a) • vc - (absBoxCenter Sl s Cr k - Cr) • Vc - Xc)

/-- The line cells listed by an incoming coarse label in a localizer frame. -/
noncomputable def incomingList (Sl : PacketSystem) (h s Cr : ℝ) (Vc Xc : E2) (a : ℝ)
    (vc xc : E2) (Kb Nv Nx : ℕ) : Finset LineCell :=
  (Finset.Icc (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ - Kb) (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ + Kb)).biUnion
    (fun k => (nearCells (meshV Sl h) (vc - Vc) Nv ×ˢ
      nearCells (meshX Sl h) (incomingCentre Sl s Cr Vc Xc a vc xc k) Nx).image
        (fun p => (k, p.1, p.2)))

theorem card_incomingList_le (Sl : PacketSystem) (h s Cr : ℝ) (Vc Xc : E2) (a : ℝ)
    (vc xc : E2) (Kb Nv Nx : ℕ) :
    (incomingList Sl h s Cr Vc Xc a vc xc Kb Nv Nx).card ≤
      (2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) := by
  unfold incomingList
  refine (Finset.card_biUnion_le).trans ?_
  have hterm : ∀ k ∈ Finset.Icc (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ - Kb)
      (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ + Kb),
      ((nearCells (meshV Sl h) (vc - Vc) Nv ×ˢ
        nearCells (meshX Sl h) (incomingCentre Sl s Cr Vc Xc a vc xc k) Nx).image
          (fun p => (k, p.1, p.2))).card ≤ (2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2 := by
    intro k _
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, card_nearCells, card_nearCells]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Int.card_Icc, smul_eq_mul]
  apply Nat.mul_le_mul_right
  omega

/-- The box of a time in `[0,1]` has its centre within one box width. -/
theorem abs_sub_boxCenter_box_le (S : PacketSystem) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - S.boxCenter (S.box x)| ≤ 1 / 2 ^ S.nt := by
  have hN : (0 : ℝ) < 2 ^ S.nt := by positivity
  have h1 := Int.floor_le (x * 2 ^ S.nt)
  have h2 := Int.lt_floor_add_one (x * 2 ^ S.nt)
  have hx1 : x * 2 ^ S.nt ≤ 2 ^ S.nt := by nlinarith [hx.2]
  have hcast : (((2 : ℤ) ^ S.nt - 1 : ℤ) : ℝ) = (2 : ℝ) ^ S.nt - 1 := by push_cast; ring
  have hb : |x * 2 ^ S.nt - ((S.box x : ℝ) + 1 / 2)| ≤ 1 := by
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.box
    rcases le_total ⌊x * 2 ^ S.nt⌋ ((2 : ℤ) ^ S.nt - 1) with hle | hle
    · rw [min_eq_left hle, abs_le]
      constructor <;> linarith
    · rw [min_eq_right hle, hcast, abs_le]
      have hle'' : (2 : ℝ) ^ S.nt - 1 ≤ (⌊x * 2 ^ S.nt⌋ : ℝ) := by
        rw [← hcast]; exact_mod_cast hle
      constructor <;> linarith
  have e : x - S.boxCenter (S.box x) = (x * 2 ^ S.nt - ((S.box x : ℝ) + 1 / 2)) / 2 ^ S.nt := by
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.boxCenter
    field_simp
  rw [e, abs_div, abs_of_pos hN]
  exact div_le_div_of_nonneg_right hb hN.le

/-- `ε^t ≤ 2 / 2^{n_t}`. -/
theorem rpow_t_le_two_div_pow_nt (S : PacketSystem) (hε : 0 < S.ε) (hε1 : S.ε < 1)
    (ht : 0 ≤ S.t) : S.ε ^ S.t ≤ 2 / 2 ^ S.nt := by
  have hN : (0 : ℝ) < 2 ^ S.nt := by positivity
  have hlog : 0 ≤ S.t * Real.logb 2 (1 / S.ε) := by
    apply mul_nonneg ht
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ hε]; exact hε1.le
  have hceil : (S.nt : ℝ) < S.t * Real.logb 2 (1 / S.ε) + 1 := Nat.ceil_lt_add_one hlog
  have hpow : (2 : ℝ) ^ S.nt < 2 * (1 / S.ε) ^ S.t := by
    have h1 : (2 : ℝ) ^ (S.nt : ℝ) < (2 : ℝ) ^ (S.t * Real.logb 2 (1 / S.ε) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hceil
    have e : (2 : ℝ) ^ (S.t * Real.logb 2 (1 / S.ε)) = (1 / S.ε) ^ S.t := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one, e] at h1
    linarith
  have hinv : S.ε ^ S.t * (1 / S.ε) ^ S.t = 1 := by
    rw [← Real.mul_rpow hε.le (by positivity)]
    field_simp
    simp
  rw [le_div_iff₀ hN]
  nlinarith [Real.rpow_pos_of_pos hε S.t]

/-- **Incoming line-cell list.** In a localizer frame, the line cell of every candidate of
a site is listed by the incoming coarse label of the site. -/
theorem lineCell_mem_incomingList {Sl : PacketSystem} (hS : Sl.InClass B) (h : ℝ)
    {width Rc : ℝ} (hw : 0 < width) (j : Fin 16) (off : Fin 4 → ℝ) (F : Finset (Fin Sl.n))
    (O : Fin Sl.m) (i : Fin Sl.n)
    (hi : i ∈ candidates Sl width j off Rc F (query Sl width j off O))
    (hc01 : Sl.c O ∈ Set.Icc (0 : ℝ) 1)
    -- the frame and the absolute site
    {s Cr : ℝ} (hs : 0 < s) (Vc Xc : E2) (cA : ℝ) (WA YA : E2)
    (hcA : Sl.c O = frameTime s Cr cA) (hWA : Sl.W O = WA - Vc)
    (hYA : Sl.Y O = s⁻¹ • (YA - Xc - (cA - Cr) • Vc))
    -- the incoming coarse label
    (a : ℝ) (vc xc : E2) {Ca Cv Cx : ℝ} (hCa : 0 ≤ Ca) (hCv : 0 ≤ Cv)
    (ha : |a - cA| ≤ Ca * s / 2 ^ Sl.nt) (hv : ‖WA - vc‖ ≤ Cv)
    (hx : ‖YA + (a - cA) • WA - xc‖ ≤ Cx)
    -- the list radii
    (Kb Nv Nx : ℕ) (hKb : Ca + 2 ≤ Kb) (hNv : (width + Cv) / meshV Sl h + 1 ≤ Nv)
    (hNx : (Rc + Sl.ρ0 + (Cx + (1 + Ca) * s / 2 ^ Sl.nt * Cv) / s) / meshX Sl h + 1 ≤ Nx) :
    lineCell Sl h i (Sl.box (Sl.c O)) ∈ incomingList Sl h s Cr Vc Xc a vc xc Kb Nv Nx := by
  classical
  have hε := hS.1
  have hmv : 0 < meshV Sl h := Real.rpow_pos_of_pos hε _
  have hmx : 0 < meshX Sl h := Real.rpow_pos_of_pos hε _
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hN : (0 : ℝ) < 2 ^ Sl.nt := by positivity
  unfold candidates at hi
  obtain ⟨-, hcell, hpos⟩ := Finset.mem_filter.mp hi
  set k := Sl.box (Sl.c O) with hkdef
  -- (1) the box
  have hbox : k ∈ Finset.Icc (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ - Kb)
      (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ + Kb) := by
    have hdiff : |Sl.c O * 2 ^ Sl.nt - frameTime s Cr a * 2 ^ Sl.nt| ≤ Ca := by
      rw [hcA, ← sub_mul, abs_mul, abs_of_pos hN]
      have e : frameTime s Cr cA - frameTime s Cr a = (cA - a) / s := by
        unfold frameTime; field_simp; ring
      rw [e, abs_div, abs_of_pos hs, abs_sub_comm]
      calc |a - cA| / s * 2 ^ Sl.nt ≤ (Ca * s / 2 ^ Sl.nt) / s * 2 ^ Sl.nt := by gcongr
        _ = Ca := by field_simp
    rw [abs_le] at hdiff
    have f1 := Int.floor_le (Sl.c O * 2 ^ Sl.nt)
    have f2 := Int.lt_floor_add_one (Sl.c O * 2 ^ Sl.nt)
    have g1 := Int.floor_le (frameTime s Cr a * 2 ^ Sl.nt)
    have g2 := Int.lt_floor_add_one (frameTime s Cr a * 2 ^ Sl.nt)
    have hx1 : Sl.c O * 2 ^ Sl.nt ≤ 2 ^ Sl.nt := by nlinarith [hc01.2]
    have hbox_le : k ≤ ⌊Sl.c O * 2 ^ Sl.nt⌋ := by
      rw [hkdef]; exact min_le_left _ _
    have hbox_ge : ⌊Sl.c O * 2 ^ Sl.nt⌋ - 1 ≤ k := by
      rw [hkdef]
      unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.box
      apply le_min (by omega)
      have : (⌊Sl.c O * 2 ^ Sl.nt⌋ : ℝ) ≤ 2 ^ Sl.nt := f1.trans hx1
      have : ⌊Sl.c O * 2 ^ Sl.nt⌋ ≤ (2 : ℤ) ^ Sl.nt := by exact_mod_cast this
      omega
    have hKb' : (Ca : ℝ) + 2 ≤ (Kb : ℝ) := hKb
    rw [Finset.mem_Icc]
    constructor
    · have : ((⌊frameTime s Cr a * 2 ^ Sl.nt⌋ : ℤ) : ℝ) - Kb ≤ ((⌊Sl.c O * 2 ^ Sl.nt⌋ - 1 : ℤ) : ℝ) := by
        push_cast; linarith
      have : (⌊frameTime s Cr a * 2 ^ Sl.nt⌋ : ℤ) - Kb ≤ ⌊Sl.c O * 2 ^ Sl.nt⌋ - 1 := by
        exact_mod_cast this
      omega
    · have : ((⌊Sl.c O * 2 ^ Sl.nt⌋ : ℤ) : ℝ) ≤ ((⌊frameTime s Cr a * 2 ^ Sl.nt⌋ : ℤ) : ℝ) + Kb := by
        linarith
      have : ⌊Sl.c O * 2 ^ Sl.nt⌋ ≤ ⌊frameTime s Cr a * 2 ^ Sl.nt⌋ + Kb := by exact_mod_cast this
      omega
  -- (2) the velocity
  have hvel : ∀ q : Fin 2, |(vc - Vc) q - Sl.V i q| ≤ width + Cv := by
    intro q
    have hcellq := congrFun hcell (q.castLE (by norm_num))
    have h1 := abs_sub_gridCentre_le hw j off (coords4 (Sl.V i) (Sl.X i)) (q.castLE (by norm_num))
    have h2 := abs_sub_gridCentre_le hw j off (coords4 (Sl.W O) (rootRef Sl O))
      (q.castLE (by norm_num))
    have hlab : gridLabel width j off (coords4 (Sl.V i) (Sl.X i)) (q.castLE (by norm_num)) =
        gridLabel width j off (coords4 (Sl.W O) (rootRef Sl O)) (q.castLE (by norm_num)) := by
      simpa [atomCell, siteCell, query] using hcellq
    rw [hlab] at h1
    have hc1 : coords4 (Sl.V i) (Sl.X i) (q.castLE (by norm_num)) = Sl.V i q := by
      fin_cases q <;> rfl
    have hc2 : coords4 (Sl.W O) (rootRef Sl O) (q.castLE (by norm_num)) = Sl.W O q := by
      fin_cases q <;> rfl
    rw [hc1] at h1
    rw [hc2] at h2
    have hWq : |WA q - vc q| ≤ Cv := by
      have := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (WA - vc) q).trans hv
      simpa only [PiLp.sub_apply] using this
    have hWl : Sl.W O q = WA q - Vc q := by rw [hWA]; rfl
    have h12 := abs_sub_le (Sl.V i q)
      (width * ((gridLabel width j off (coords4 (Sl.W O) (rootRef Sl O))
        (q.castLE (by norm_num)) : ℝ) + (j : ℕ) / 16 + 1 / 2) - off (q.castLE (by norm_num)))
      (Sl.W O q)
    rw [abs_sub_comm (width * _ - _) (Sl.W O q)] at h12
    have hW' : |Sl.W O q - (vc q - Vc q)| ≤ Cv := by
      rw [hWl, show WA q - Vc q - (vc q - Vc q) = WA q - vc q by ring]; exact hWq
    simp only [PiLp.sub_apply]
    rw [abs_sub_comm]
    have := abs_sub_le (Sl.V i q) (Sl.W O q) (vc q - Vc q)
    linarith
  -- (3) the position
  have hrefc : ‖Sl.refPos O - incomingCentre Sl s Cr Vc Xc a vc xc k‖ ≤
      (Cx + (1 + Ca) * s / 2 ^ Sl.nt * Cv) / s := by
    have hbc : |Sl.c O - Sl.boxCenter k| ≤ 1 / 2 ^ Sl.nt := abs_sub_boxCenter_box_le Sl hc01
    have hkey : Sl.refPos O - incomingCentre Sl s Cr Vc Xc a vc xc k =
        s⁻¹ • ((YA + (a - cA) • WA - xc) + (absBoxCenter Sl s Cr k - a) • (WA - vc)) := by
      unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos incomingCentre
      rw [← hkdef, hYA, hWA, hcA]
      have hss : s ≠ 0 := hs.ne'
      ext q
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, absBoxCenter,
        frameTime]
      field_simp
      ring
    rw [hkey, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ hs.le
    have hba : |absBoxCenter Sl s Cr k - a| ≤ (1 + Ca) * s / 2 ^ Sl.nt := by
      have e : absBoxCenter Sl s Cr k - a = s * (Sl.boxCenter k - Sl.c O) + (cA - a) := by
        unfold absBoxCenter
        rw [hcA]; unfold frameTime; field_simp; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos hs, abs_sub_comm (Sl.boxCenter k), abs_sub_comm cA]
      have : s * |Sl.c O - Sl.boxCenter k| ≤ s * (1 / 2 ^ Sl.nt) :=
        mul_le_mul_of_nonneg_left hbc hs.le
      have e2 : (1 + Ca) * s / 2 ^ Sl.nt = s * (1 / 2 ^ Sl.nt) + Ca * s / 2 ^ Sl.nt := by ring
      linarith
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hba0 : 0 ≤ |absBoxCenter Sl s Cr k - a| := abs_nonneg _
    have := mul_le_mul hba hv (norm_nonneg _) (by positivity)
    linarith
  have hposq : ∀ q : Fin 2,
      |incomingCentre Sl s Cr Vc Xc a vc xc k q - transported Sl i k q| ≤
        Rc + Sl.ρ0 + (Cx + (1 + Ca) * s / 2 ^ Sl.nt * Cv) / s := by
    intro q
    have h0 := hpos q
    have hcc : |Sl.refPos O q - cellCoord Sl.ρ0 (query Sl width j off O).2.2 q| ≤ Sl.ρ0 := by
      have h1 := Int.floor_le (Sl.refPos O q / Sl.ρ0)
      have h2 := Int.lt_floor_add_one (Sl.refPos O q / Sl.ρ0)
      have hq : cellCoord Sl.ρ0 (query Sl width j off O).2.2 q =
          Sl.ρ0 * ((⌊Sl.refPos O q / Sl.ρ0⌋ : ℝ) + 1 / 2) := by
        unfold cellCoord query
        fin_cases q <;> simp
      rw [hq]
      have e : Sl.ρ0 * (Sl.refPos O q / Sl.ρ0) = Sl.refPos O q := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have hrq := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (Sl.refPos O - incomingCentre Sl s Cr Vc Xc a vc xc k) q).trans hrefc
    simp only [PiLp.sub_apply] at hrq
    simp only [query] at h0 hcc
    unfold transported
    rw [← hkdef] at h0
    have t1 := abs_sub_le (incomingCentre Sl s Cr Vc Xc a vc xc k q) (Sl.refPos O q)
      ((Sl.X i + (Sl.boxCenter k - 1 / 2) • Sl.V i) q)
    have t2 := abs_sub_le (Sl.refPos O q)
      (cellCoord Sl.ρ0 (⌊Sl.refPos O 0 / Sl.ρ0⌋, ⌊Sl.refPos O 1 / Sl.ρ0⌋) q)
      ((Sl.X i + (Sl.boxCenter k - 1 / 2) • Sl.V i) q)
    have hrq' : |incomingCentre Sl s Cr Vc Xc a vc xc k q - Sl.refPos O q| ≤
        (Cx + (1 + Ca) * s / 2 ^ Sl.nt * Cv) / s := by
      rw [abs_sub_comm]; exact hrq
    have h0' : |cellCoord Sl.ρ0 (⌊Sl.refPos O 0 / Sl.ρ0⌋, ⌊Sl.refPos O 1 / Sl.ρ0⌋) q -
        (Sl.X i + (Sl.boxCenter k - 1 / 2) • Sl.V i) q| ≤ Rc := by
      rw [abs_sub_comm]; exact h0
    linarith
  unfold incomingList
  refine Finset.mem_biUnion.mpr ⟨k, hbox, Finset.mem_image.mpr ⟨((⌊Sl.V i 0 / meshV Sl h⌋,
    ⌊Sl.V i 1 / meshV Sl h⌋), (⌊transported Sl i k 0 / meshX Sl h⌋,
      ⌊transported Sl i k 1 / meshX Sl h⌋)), ?_, rfl⟩⟩
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · unfold nearCells
    exact Finset.mem_product.mpr
      ⟨floor_close (R := width + Cv) hmv (hvel 0) Nv hNv,
        floor_close (R := width + Cv) hmv (hvel 1) Nv hNv⟩
  · unfold nearCells
    exact Finset.mem_product.mpr
      ⟨floor_close (R := Rc + Sl.ρ0 + (Cx + (1 + Ca) * s / 2 ^ Sl.nt * Cv) / s) hmx
          (hposq 0) Nx hNx,
        floor_close (R := Rc + Sl.ρ0 + (Cx + (1 + Ca) * s / 2 ^ Sl.nt * Cv) / s) hmx
          (hposq 1) Nx hNx⟩

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
