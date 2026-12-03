import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.FaithfulAperture
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootPacking

/-!
# Geometric lists of the prepared cut in local coordinates

* the natural scales as powers of the precision: `ρ_t = ε^u`, `σ_t = ε^(u+t)`;
* `query_mem_queryList`: a candidate atom and the time box locate the query of a site
  up to `(2N+1)^2` position cells, `N = ⌈Rc/ρ₀⌉ + 1`;
* `card_compatSites_le`: an isotropic natural-scale aperture is compatible with at most
  `J · 18^4` sites (colored phase-space packing).
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

variable {S : PacketSystem} {B : ClassBounds}

theorem rhot_eq_rpow (hS : S.InClass B) : S.ρt = S.ε ^ endDepth S := by
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hp := Real.rpow_pos_of_pos hS.1 (endDepth S)
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hρ) (Set.mem_Ioi.mpr hp)
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_rhot_eq hS,
    Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
  unfold endDepth
  ring

theorem sigmat_eq_rpow (hS : S.InClass B) : S.σt = S.ε ^ (endDepth S + S.t) := by
  have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  have hp := Real.rpow_pos_of_pos hS.1 (endDepth S + S.t)
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hσ) (Set.mem_Ioi.mpr hp)
  rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_sigmat_eq hS,
    Real.log_rpow hS.1, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.log_eps_eq hS]
  unfold endDepth
  ring

/-- The position cells within distance `N` mesh units of a point. -/
noncomputable def nearCells (ρ : ℝ) (x : E2) (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (⌊x 0 / ρ⌋ - N) (⌊x 0 / ρ⌋ + N) ×ˢ Finset.Icc (⌊x 1 / ρ⌋ - N) (⌊x 1 / ρ⌋ + N)

theorem card_nearCells (ρ : ℝ) (x : E2) (N : ℕ) :
    (nearCells ρ x N).card = (2 * N + 1) ^ 2 := by
  unfold nearCells
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

/-- A floor index within `R/ρ + 1` of another floor index. -/
theorem floor_close {ρ R x y : ℝ} (hρ : 0 < ρ) (hxy : |x - y| ≤ R) (N : ℕ)
    (hN : R / ρ + 1 ≤ N) : ⌊y / ρ⌋ ∈ Finset.Icc (⌊x / ρ⌋ - N) (⌊x / ρ⌋ + N) := by
  rw [Finset.mem_Icc]
  have h1 := Int.floor_le (x / ρ)
  have h2 := Int.lt_floor_add_one (x / ρ)
  have h3 := Int.floor_le (y / ρ)
  have h4 := Int.lt_floor_add_one (y / ρ)
  have hd : |x / ρ - y / ρ| ≤ R / ρ := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact div_le_div_of_nonneg_right hxy hρ.le
  rw [abs_le] at hd
  constructor
  · have : ((⌊x / ρ⌋ : ℤ) : ℝ) - N ≤ ((⌊y / ρ⌋ : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  · have : ((⌊y / ρ⌋ : ℤ) : ℝ) ≤ ((⌊x / ρ⌋ : ℤ) : ℝ) + N := by linarith
    exact_mod_cast this

/-- The queries compatible with a candidate atom at a time box. -/
noncomputable def queryList (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (N : ℕ) (k : ℤ) (i : Fin S.n) : Finset Query :=
  (nearCells S.ρ0 (transported S i k) N).image (fun cell => (atomCell S width j off i, k, cell))

theorem card_queryList_le (S : PacketSystem) (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (N : ℕ) (k : ℤ) (i : Fin S.n) : (queryList S width j off N k i).card ≤ (2 * N + 1) ^ 2 := by
  unfold queryList
  exact Finset.card_image_le.trans (card_nearCells _ _ _).le

/-- **Query list.** The query of a site is listed by its time box and any of its
candidates. -/
theorem query_mem_queryList (S : PacketSystem) (hρ0 : 0 < S.ρ0) {width Rc : ℝ} (j : Fin 16)
    (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (O : Fin S.m) (i : Fin S.n)
    (hi : i ∈ candidates S width j off Rc F (query S width j off O)) (N : ℕ)
    (hN : (Rc + S.ρ0) / S.ρ0 + 1 ≤ N) :
    query S width j off O ∈ queryList S width j off N (S.box (S.c O)) i := by
  classical
  unfold candidates at hi
  obtain ⟨-, hcell, hpos⟩ := Finset.mem_filter.mp hi
  unfold queryList
  refine Finset.mem_image.mpr ⟨(query S width j off O).2.2, ?_, ?_⟩
  · unfold nearCells
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · have h0 := hpos 0
      have hc : |(transported S i (S.box (S.c O))) 0 - S.refPos O 0| ≤ Rc + S.ρ0 := by
        have hcc : |S.refPos O 0 - cellCoord S.ρ0 (query S width j off O).2.2 0| ≤ S.ρ0 := by
          simp only [cellCoord, query, if_true]
          have h1 := Int.floor_le (S.refPos O 0 / S.ρ0)
          have h2 := Int.lt_floor_add_one (S.refPos O 0 / S.ρ0)
          have e : S.ρ0 * (S.refPos O 0 / S.ρ0) = S.refPos O 0 := by field_simp
          rw [abs_le]; constructor <;> nlinarith
        simp only [query] at h0
        have := abs_sub_le ((transported S i (S.box (S.c O))) 0)
          (cellCoord S.ρ0 (query S width j off O).2.2 0) (S.refPos O 0)
        unfold transported at this ⊢
        simp only [query] at this hcc
        rw [abs_sub_comm (cellCoord _ _ _) (S.refPos O 0)] at this
        linarith
      have := floor_close hρ0 hc N (by linarith)
      simpa [query] using this
    · have h0 := hpos 1
      have hc : |(transported S i (S.box (S.c O))) 1 - S.refPos O 1| ≤ Rc + S.ρ0 := by
        have hcc : |S.refPos O 1 - cellCoord S.ρ0 (query S width j off O).2.2 1| ≤ S.ρ0 := by
          simp only [cellCoord, query]
          simp only [show (1 : Fin 2) ≠ 0 from by decide, if_false]
          have h1 := Int.floor_le (S.refPos O 1 / S.ρ0)
          have h2 := Int.lt_floor_add_one (S.refPos O 1 / S.ρ0)
          have e : S.ρ0 * (S.refPos O 1 / S.ρ0) = S.refPos O 1 := by field_simp
          rw [abs_le]; constructor <;> nlinarith
        simp only [query] at h0
        have := abs_sub_le ((transported S i (S.box (S.c O))) 1)
          (cellCoord S.ρ0 (query S width j off O).2.2 1) (S.refPos O 1)
        unfold transported at this ⊢
        simp only [query] at this hcc
        rw [abs_sub_comm (cellCoord _ _ _) (S.refPos O 1)] at this
        linarith
      have := floor_close hρ0 hc N (by linarith)
      simpa [query] using this
  · simp only [query] at hcell ⊢
    rw [hcell]

/-- In-rectangle points of a natural-width rectangle are within twice the width in norm. -/
theorem norm_sub_le_of_inRect {U : E2 →ₗᵢ[ℝ] E2} {z v : E2} {w : ℝ}
    (h : InRect U z w w v) : ‖v - z‖ ≤ 2 * w := by
  have hn := Submission.Obl.br3_packet_preliminary_rate.norm_le_abs_add_abs (U (v - z))
  rw [LinearIsometry.norm_map] at hn
  linarith [h.1, h.2]

open Classical in
/-- **Site packing.** An isotropic aperture at the natural endpoint scale is compatible
with at most `J · 18^4` sites. -/
theorem card_compatSites_le (hS : S.InClass B) (D : Aperture) (hDb : D.b = endDepth S)
    (hDa : D.a = endDepth S) :
    ((Finset.univ.filter (fun O => S.Compat O D)).card : ℝ) ≤ (B.J : ℝ) * 18 ^ 4 := by
  classical
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hσt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  have hsep := (hS.2.2.2.2.2.2.2.2.2.2.2.2.1)
  have hcol := hS.2.2.2.2.2.2.2.2.2.2.2.1
  set κ := S.ρt / S.σt with hκ
  have hκpos : 0 < κ := div_pos hρt hσt
  let col : Fin S.m → Fin B.J := fun O => ⟨S.scol O, hcol O⟩
  have hcount := colored_phase_space_count (Finset.univ.filter (fun O => S.Compat O D))
    S.W (fun O => κ • S.refPos O) col hρt (by norm_num : (0 : ℝ) ≤ 2)
    (fun O hO O' hO' hne hc => by
      have hbox : S.box (S.c O) = S.box (S.c O') :=
        ((Finset.mem_filter.mp hO).2.1).trans ((Finset.mem_filter.mp hO').2.1).symm
      rcases hsep O O' hne (congrArg Fin.val hc) hbox with h | h
      · exact Or.inl h
      · right
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hκpos]
        calc S.ρt = κ * S.σt := by rw [hκ]; field_simp
          _ ≤ κ * ‖S.refPos O - S.refPos O'‖ := mul_le_mul_of_nonneg_left h hκpos.le)
    D.z (κ • D.w)
    (fun O hO => by
      have hc := (Finset.mem_filter.mp hO).2
      have hr := hc.2.1
      rw [hDb, hDa, ← rhot_eq_rpow hS] at hr
      exact norm_sub_le_of_inRect hr)
    (fun O hO => by
      have hc := (Finset.mem_filter.mp hO).2
      have hr := hc.2.2
      rw [hDb, hDa, ← sigmat_eq_rpow hS] at hr
      have h2 := norm_sub_le_of_inRect hr
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hκpos]
      calc κ * ‖S.refPos O - D.w‖ ≤ κ * (2 * S.σt) := mul_le_mul_of_nonneg_left h2 hκpos.le
        _ = 2 * S.ρt := by rw [hκ]; field_simp)
  calc _ ≤ (B.J : ℝ) * (8 * 2 + 2) ^ 4 := hcount
    _ = (B.J : ℝ) * 18 ^ 4 := by norm_num

/-- The line cells listed by an aperture: its time box, velocity cells near its velocity
centre and position cells near its position centre. -/
noncomputable def lineCellList (S : PacketSystem) (h : ℝ) (D : Aperture) (Nv Nx : ℕ) :
    Finset LineCell :=
  (nearCells (meshV S h) D.z Nv ×ˢ nearCells (meshX S h) D.w Nx).image
    (fun p => (D.k, p.1, p.2))

theorem card_lineCellList_le (S : PacketSystem) (h : ℝ) (D : Aperture) (Nv Nx : ℕ) :
    (lineCellList S h D Nv Nx).card ≤ (2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2 := by
  unfold lineCellList
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, card_nearCells, card_nearCells]

/-- **Faithful label list.** The line cell of any candidate of a site is listed by the
site's isotropic aperture. -/
theorem lineCell_mem_lineCellList (hS : S.InClass B) (h : ℝ) {width Rc : ℝ} (hw : 0 < width)
    (j : Fin 16) (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (O : Fin S.m) (D : Aperture)
    (hD : S.Compat O D) (hDb : D.b = endDepth S) (hDa : D.a = endDepth S) (i : Fin S.n)
    (hi : i ∈ candidates S width j off Rc F (query S width j off O)) (Nv Nx : ℕ)
    (hNv : (width + 2 * S.ρt) / meshV S h + 1 ≤ Nv)
    (hNx : (Rc + S.ρ0 + 2 * S.σt) / meshX S h + 1 ≤ Nx) :
    lineCell S h i (S.box (S.c O)) ∈ lineCellList S h D Nv Nx := by
  classical
  have hε := hS.1
  have hmv : 0 < meshV S h := Real.rpow_pos_of_pos hε _
  have hmx : 0 < meshX S h := Real.rpow_pos_of_pos hε _
  have hρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  unfold candidates at hi
  obtain ⟨-, hcell, hpos⟩ := Finset.mem_filter.mp hi
  obtain ⟨hk, hWr, hXr⟩ := hD
  rw [hDb, hDa, ← rhot_eq_rpow hS] at hWr
  rw [hDb, hDa, ← sigmat_eq_rpow hS] at hXr
  have hW := norm_sub_le_of_inRect hWr
  have hX := norm_sub_le_of_inRect hXr
  -- velocity: same coarse cell as the site, which is near the aperture centre
  have hvel : ∀ k : Fin 2, |S.V i k - D.z k| ≤ width + 2 * S.ρt := by
    intro k
    have hcellk := congrFun hcell (k.castLE (by norm_num))
    have h1 := abs_sub_gridCentre_le hw j off (coords4 (S.V i) (S.X i)) (k.castLE (by norm_num))
    have h2 := abs_sub_gridCentre_le hw j off (coords4 (S.W O) (rootRef S O))
      (k.castLE (by norm_num))
    have hlab : gridLabel width j off (coords4 (S.V i) (S.X i)) (k.castLE (by norm_num)) =
        gridLabel width j off (coords4 (S.W O) (rootRef S O)) (k.castLE (by norm_num)) := by
      simpa [atomCell, siteCell, query] using hcellk
    rw [hlab] at h1
    have hWk := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm (S.W O - D.z) k).trans hW
    simp only [PiLp.sub_apply] at hWk
    have hc1 : coords4 (S.V i) (S.X i) (k.castLE (by norm_num)) = S.V i k := by
      fin_cases k <;> rfl
    have hc2 : coords4 (S.W O) (rootRef S O) (k.castLE (by norm_num)) = S.W O k := by
      fin_cases k <;> rfl
    rw [hc1] at h1
    rw [hc2] at h2
    have := abs_sub_le (S.V i k) (S.W O k) (D.z k)
    have h12 := abs_sub_le (S.V i k)
      (width * ((gridLabel width j off (coords4 (S.W O) (rootRef S O)) (k.castLE (by norm_num)) : ℝ) +
        (j : ℕ) / 16 + 1 / 2) - off (k.castLE (by norm_num))) (S.W O k)
    rw [abs_sub_comm (width * _ - _) (S.W O k)] at h12
    linarith
  -- position: transported candidate near the query cell, near refPos, near the aperture
  have hposk : ∀ k : Fin 2, |transported S i (S.box (S.c O)) k - D.w k| ≤
      Rc + S.ρ0 + 2 * S.σt := by
    intro k
    have h0 := hpos k
    have hcc : |S.refPos O k - cellCoord S.ρ0 (query S width j off O).2.2 k| ≤ S.ρ0 := by
      have h1 := Int.floor_le (S.refPos O k / S.ρ0)
      have h2 := Int.lt_floor_add_one (S.refPos O k / S.ρ0)
      have hq : cellCoord S.ρ0 (query S width j off O).2.2 k =
          S.ρ0 * ((⌊S.refPos O k / S.ρ0⌋ : ℝ) + 1 / 2) := by
        unfold cellCoord query
        fin_cases k <;> simp
      rw [hq]
      have e : S.ρ0 * (S.refPos O k / S.ρ0) = S.refPos O k := by field_simp
      rw [abs_le]; constructor <;> nlinarith
    have hXk := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
      (S.refPos O - D.w) k).trans hX
    simp only [PiLp.sub_apply] at hXk
    simp only [query] at h0 hcc
    unfold transported
    have t1 := abs_sub_le ((S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i) k)
      (cellCoord S.ρ0 (⌊S.refPos O 0 / S.ρ0⌋, ⌊S.refPos O 1 / S.ρ0⌋) k) (S.refPos O k)
    have t2 := abs_sub_le ((S.X i + (S.boxCenter (S.box (S.c O)) - 1 / 2) • S.V i) k)
      (S.refPos O k) (D.w k)
    rw [abs_sub_comm (cellCoord _ _ _) (S.refPos O k)] at t1
    linarith
  unfold lineCellList
  refine Finset.mem_image.mpr ⟨((⌊S.V i 0 / meshV S h⌋, ⌊S.V i 1 / meshV S h⌋),
    (⌊transported S i (S.box (S.c O)) 0 / meshX S h⌋,
      ⌊transported S i (S.box (S.c O)) 1 / meshX S h⌋)), ?_, ?_⟩
  · refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · unfold nearCells
      exact Finset.mem_product.mpr
        ⟨floor_close (R := width + 2 * S.ρt) hmv
            (by rw [abs_sub_comm]; exact hvel 0) Nv hNv,
          floor_close (R := width + 2 * S.ρt) hmv
            (by rw [abs_sub_comm]; exact hvel 1) Nv hNv⟩
    · unfold nearCells
      exact Finset.mem_product.mpr
        ⟨floor_close (R := Rc + S.ρ0 + 2 * S.σt) hmx
            (by rw [abs_sub_comm]; exact hposk 0) Nx hNx,
          floor_close (R := Rc + S.ρ0 + 2 * S.σt) hmx
            (by rw [abs_sub_comm]; exact hposk 1) Nx hNx⟩
  · simp only [lineCell, hk]

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
