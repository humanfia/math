import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedBuffer
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.EarlierQueries
import Submission.Obl.br3_critical_packet_forced_root_reduction.RootScale

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

open scoped BigOperators

/-- Position centre of a translated four-coordinate coarse cell. -/
noncomputable def preparedCellPosition (width : ℝ) (shift : Fin 16)
    (off : Fin 4 → ℝ) (p : Fin 4 → ℤ) : E2 :=
  PacketSystem.mk2 (width * ((p 2 : ℝ) + (shift : ℕ) / 16 + 1 / 2) - off 2)
    (width * ((p 3 : ℝ) + (shift : ℕ) / 16 + 1 / 2) - off 3)

theorem norm_X_sub_preparedCellPosition_le (T : PacketSystem) {width : ℝ}
    (hw : 0 < width) (shift : Fin 16) (off : Fin 4 → ℝ) (i : Fin T.n) :
    ‖T.X i - preparedCellPosition width shift off (PacketSystem.atomCell T width shift off i)‖ ≤
      width := by
  have h2 := PacketSystem.abs_sub_gridCentre_le hw shift off
    (PacketSystem.coords4 (T.V i) (T.X i)) 2
  have h3 := PacketSystem.abs_sub_gridCentre_le hw shift off
    (PacketSystem.coords4 (T.V i) (T.X i)) 3
  have hh := PacketSystem.norm_sub_mk2_le (v := T.X i) h2 h3
  simp only [preparedCellPosition, PacketSystem.atomCell] at hh ⊢
  linarith

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H)

noncomputable def preparedWidth (R' : ℝ) (j : GeometricIndex S r 0) : ℝ :=
  64 * ((2 * R' + 1) * (F.localSystem j).ρt)

noncomputable def preparedCoarseKey (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (O : Fin (Fintype.card F.EarlierIndex)) : GeometricIndex S r 0 × (Fin 4 → ℤ) :=
  ((F.earlierRoot O).1, PacketSystem.atomCell (F.localSystem (F.earlierRoot O).1)
    (F.preparedWidth R' (F.earlierRoot O).1) (shift (F.earlierRoot O).1)
    (off (F.earlierRoot O).1) (F.earlierRoot O).2)

noncomputable def preparedCoarseVelocity (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (p : GeometricIndex S r 0 × (Fin 4 → ℤ)) : E2 :=
  geometricVelocity S r 0 p.1 +
    PacketSystem.cellPatch (F.preparedWidth R' p.1) (shift p.1) (off p.1) p.2

noncomputable def preparedCoarsePosition (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (p : GeometricIndex S r 0 × (Fin 4 → ℤ)) : E2 :=
  geometricPosition S r 0 p.1 + S.ε ^ r •
    preparedCellPosition (F.preparedWidth R' p.1) (shift p.1) (off p.1) p.2

noncomputable def earlierFineIndex
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (O : Fin (Fintype.card F.EarlierIndex)) : Fin 2 → ℤ :=
  fun q => ⌊(F.earlierSystem color).W O q / S.ε ^ ((S.HP - r) / 2)⌋

theorem local_rho0 (hS : S.InClass B) (j : GeometricIndex S r 0) :
    (F.localSystem j).ρ0 = S.ε ^ ((S.HP - r) / 2) := by
  have hT := F.valid j
  rw [Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem.ρ0_eq_rpow_HP_half
    (F.localSystem j) hT.1 hT.2.1 (by linarith [hT.2.2.1]), F.localSystem_HP hS j]
  simp only [mul_zero, sub_zero]
  rfl

theorem local_rhot (hS : S.InClass B) (j : GeometricIndex S r 0) :
    (F.localSystem j).ρt = S.ε ^ ((S.HP - S.t) / 2) := by
  change (F.localSystem j).ρ0 * S.ε ^ (-((S.t - r) / 2)) = _
  rw [F.local_rho0 hS j, ← Real.rpow_add hS.1]
  congr 1
  ring

set_option maxHeartbeats 1000000 in
theorem earlierFineIndex_at_site (hS : S.InClass B)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (j : GeometricIndex S r 0) (i : Fin (F.roots j).n) :
    F.earlierFineIndex color (F.earlierSite j i) =
      fun q => if q = 0 then
        (PacketSystem.cellBin (F.localSystem j) (LinearIsometry.id)
          (fun q => geometricVelocity S r 0 j q) i).1 else
        (PacketSystem.cellBin (F.localSystem j) (LinearIsometry.id)
          (fun q => geometricVelocity S r 0 j q) i).2 := by
  have hv₀ := congrArg (fun z : F.EarlierIndex =>
      localVelocity (S.ε ^ (0 : ℝ)) (geometricVelocity S r 0 z.1) ((F.roots z.1).V z.2))
      (F.earlierRoot_earlierSite j i)
  have hv : (F.earlierSystem color).W (F.earlierSite j i) =
      localVelocity (S.ε ^ (0 : ℝ)) (geometricVelocity S r 0 j) ((F.roots j).V i) := by
    change localVelocity (S.ε ^ (0 : ℝ))
      (geometricVelocity S r 0 (F.earlierRoot (F.earlierSite j i)).1)
      ((F.roots (F.earlierRoot (F.earlierSite j i)).1).V
        (F.earlierRoot (F.earlierSite j i)).2) = _
    exact hv₀
  simp only [localVelocity, Real.rpow_zero, one_smul] at hv
  funext q
  change ⌊F.earlierVelocity (F.earlierSite j i) q / S.ε ^ ((S.HP - r) / 2)⌋ =
    if q = 0 then
      ⌊(((F.roots j).V i) 0 + geometricVelocity S r 0 j 0) / (F.localSystem j).ρ0⌋ else
      ⌊(((F.roots j).V i) 1 + geometricVelocity S r 0 j 1) / (F.localSystem j).ρ0⌋
  rw [hv, F.local_rho0 hS j]
  fin_cases q <;>
    simp only [PiLp.add_apply, ite_true,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_false] <;>
    congr 2 <;> ring

theorem earlierFineIndex_fibers (hS : S.InClass B)
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (j : GeometricIndex S r 0) (i l : Fin (F.roots j).n) :
    F.earlierFineIndex color (F.earlierSite j i) =
        F.earlierFineIndex color (F.earlierSite j l) ↔
      PacketSystem.cellBin (F.localSystem j) (LinearIsometry.id)
          (fun q => geometricVelocity S r 0 j q) i =
        PacketSystem.cellBin (F.localSystem j) (LinearIsometry.id)
          (fun q => geometricVelocity S r 0 j q) l := by
  rw [F.earlierFineIndex_at_site hS color j i, F.earlierFineIndex_at_site hS color j l]
  simp only [funext_iff, Fin.forall_fin_two, ite_true, Fin.isValue, Fin.reduceEq, ite_false,
    Prod.ext_iff]

theorem preparedCoarseKey_fibers (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (j : GeometricIndex S r 0) (i l : Fin (F.roots j).n) :
    F.preparedCoarseKey R' shift off (F.earlierSite j i) =
        F.preparedCoarseKey R' shift off (F.earlierSite j l) ↔
      PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j) i =
        PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j) l := by
  have hkey (i : Fin (F.roots j).n) :
      F.preparedCoarseKey R' shift off (F.earlierSite j i) =
        (j, PacketSystem.atomCell (F.localSystem j) (F.preparedWidth R' j) (shift j) (off j) i) :=
    congrArg (fun z : F.EarlierIndex => (z.1,
      PacketSystem.atomCell (F.localSystem z.1) (F.preparedWidth R' z.1)
        (shift z.1) (off z.1) z.2)) (F.earlierRoot_earlierSite j i)
  rw [hkey i, hkey l]
  simp only [Prod.mk.injEq, true_and]

/-- The outgoing geometric centres are actual translated-grid centres
of the canonical earlier physical sites. Their scale is exactly that of
the next isotropic credit state. -/
theorem prepared_earlier_geometry (hS : S.InClass B) {h R' : ℝ}
    (hd : S.t - r = 2 * h) (hR' : 0 ≤ R')
    (color : Fin (Fintype.card F.EarlierIndex) → ℕ)
    (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ)
    (O : Fin (Fintype.card F.EarlierIndex)) :
    (F.earlierSystem color).c O = geometricAnchor S r 0 (F.earlierRoot O).1 ∧
    ‖(F.earlierSystem color).W O -
        F.preparedCoarseVelocity R' shift off (F.preparedCoarseKey R' shift off O)‖ ≤
      (64 * (2 * R' + 1)) * S.ε ^ ((S.HP - r) / 2 - h) ∧
    ‖(F.earlierSystem color).Y O -
        F.preparedCoarsePosition R' shift off (F.preparedCoarseKey R' shift off O)‖ ≤
      (64 * (2 * R' + 1)) * S.ε ^ ((S.HP - r) / 2 + r - h) := by
  have hwidth (j : GeometricIndex S r 0) : 0 < F.preparedWidth R' j := by
    have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos (F.valid j)
    dsimp [preparedWidth]
    positivity
  have hV : (F.earlierSystem color).W O = geometricVelocity S r 0 (F.earlierRoot O).1 +
      (F.localSystem (F.earlierRoot O).1).V (F.earlierRoot O).2 := by
    simp only [earlierSystem, earlierVelocity, localVelocity, Real.rpow_zero, one_smul]
    rfl
  have hY : (F.earlierSystem color).Y O = geometricPosition S r 0 (F.earlierRoot O).1 +
      S.ε ^ r • (F.localSystem (F.earlierRoot O).1).X (F.earlierRoot O).2 := by
    simp only [earlierSystem, earlierPosition, localVelocity, Real.rpow_zero, mul_one]
    rfl
  have hwidthEq (j : GeometricIndex S r 0) : F.preparedWidth R' j =
      (64 * (2 * R' + 1)) * S.ε ^ ((S.HP - r) / 2 - h) := by
    rw [preparedWidth, F.local_rhot hS j]
    have he : (S.HP - S.t) / 2 = (S.HP - r) / 2 - h := by linarith only [hd]
    rw [he]
    ring
  refine ⟨rfl, ?_, ?_⟩
  · rw [hV]
    simp only [preparedCoarseVelocity, preparedCoarseKey, add_sub_add_left_eq_sub]
    exact (PacketSystem.norm_V_sub_cellPatch_le _ (hwidth _) _ _ _).trans
      (hwidthEq _).le
  · rw [hY]
    simp only [preparedCoarsePosition, preparedCoarseKey, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hS.1 r)]
    calc
      _ ≤ S.ε ^ r * F.preparedWidth R' (F.earlierRoot O).1 :=
        mul_le_mul_of_nonneg_left (norm_X_sub_preparedCellPosition_le _ (hwidth _) _ _ _)
          (Real.rpow_pos_of_pos hS.1 r).le
      _ = _ := by
        rw [hwidthEq]
        have hp : S.ε ^ r * S.ε ^ ((S.HP - r) / 2 - h) =
            S.ε ^ ((S.HP - r) / 2 + r - h) := by
          rw [← Real.rpow_add hS.1]
          congr 1
          ring
        calc
          _ = (64 * (2 * R' + 1)) *
              (S.ε ^ r * S.ε ^ ((S.HP - r) / 2 - h)) := by ring
          _ = _ := by rw [hp]

end GeometricCutFamily

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
