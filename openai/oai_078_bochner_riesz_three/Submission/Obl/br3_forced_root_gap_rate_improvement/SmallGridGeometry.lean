import Submission.Obl.br3_forced_root_gap_rate_improvement.BaseGrid

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3PacketCut

/-- Midpoints of an ordinary common-mesh grid approximate both columns,
with a fixed error, for arbitrary literal integer keys. -/
theorem common_grid_midpoint_near {e b : ℝ} (he : 0 < e) (bins : Fin 4 → ℤ) (V X : ℂ)
    (hindex : ∀ i, bins i = ⌊twoColumnCoordinates V X i / e ^ b⌋) :
    ‖V - gridVelocityMidpoint e b 0 bins‖ ≤ 2 * e ^ b ∧
      ‖X - gridPositionMidpoint e b 0 bins‖ ≤ 2 * e ^ b := by
  have hmid (i : Fin 4) : ⌊twoColumnCoordinates (gridVelocityMidpoint e b 0 bins)
      (gridPositionMidpoint e b 0 bins) i / e ^ b⌋ = bins i := by
    simpa only [Fin.val_zero, Nat.cast_zero, zero_div, zero_mul, sub_zero] using
      gridMidpoint_floor he 0 bins i
  have hcoords (i : Fin 4) : |twoColumnCoordinates V X i -
      twoColumnCoordinates (gridVelocityMidpoint e b 0 bins) (gridPositionMidpoint e b 0 bins) i| ≤ e ^ b := by
    apply abs_sub_le_of_shifted_floor_eq (shift := 0) (Real.rpow_pos_of_pos he _)
    simp only [sub_zero, hmid, ← hindex]
  constructor
  · have h0 := hcoords 0
    have h1 := hcoords 1
    have hn := Complex.norm_le_abs_re_add_abs_im (V - gridVelocityMidpoint e b 0 bins)
    simp only [Complex.sub_re, Complex.sub_im] at hn
    simp [twoColumnCoordinates] at h0 h1
    linarith
  · have h2 := hcoords 2
    have h3 := hcoords 3
    have hn := Complex.norm_le_abs_re_add_abs_im (X - gridPositionMidpoint e b 0 bins)
    simp only [Complex.sub_re, Complex.sub_im] at hn
    simp [twoColumnCoordinates] at h2 h3
    linarith

namespace FiniteMenu

variable {S : PacketSystem} {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
  {C r u b : ℝ} {j : Fin 16} {M : BufferedMenu S cT VT YT C r u j}
  (N : FiniteMenu (baseGridKey M b))

noncomputable def baseVelocity (q : Fin N.count) : ℂ :=
  (64 * C : ℝ) • gridVelocityMidpoint S.ε b 0 (N.decode q).2

noncomputable def basePosition (q : Fin N.count) : ℂ :=
  (128 * C * S.ε ^ r : ℝ) • gridPositionMidpoint S.ε b 0 (N.decode q).2

noncomputable def finePosition (q : Fin N.count) (box : ℤ) : ℂ :=
  (FiniteMenu.basePosition (M := M) N) q + (S.boxCenter box - (N.decode q).1) • (FiniteMenu.baseVelocity (M := M) N) q

end FiniteMenu

/-- Both original physical columns lie in bounded neighborhoods of the
coarser base-grid midpoint, on every output, without reference to a law. -/
theorem physical_columns_near_base
    {S : PacketSystem} {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
    {C r u b : ℝ} {j : Fin 16} (he : 0 < S.ε) (he1 : S.ε < 1)
    (hC : 1 ≤ C) (hbu : b ≤ u) (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b)) (O : Fin S.m) :
    ‖planeComplex (S.W O) - (FiniteMenu.baseVelocity (M := M) N) (N.index (M.output O))‖ ≤ 256 * C * S.ε ^ b ∧
      ‖planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
        (FiniteMenu.basePosition (M := M) N) (N.index (M.output O))‖ ≤ 512 * C * S.ε ^ (r + b) := by
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hV : 0 < 64 * C := by positivity
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos he _
  have hP : 0 < 128 * C * S.ε ^ r := by positivity
  have hu := Real.rpow_le_rpow_of_exponent_ge he he1.le hbu
  have hnear := gridMidpoint_near_columns he hC0 j (M.bins (M.output O))
    (planeComplex (S.W O))
    (planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)))
    (M.output_bins O).symm
  have hbase := common_grid_midpoint_near he (N.decode (N.index (M.output O))).2
    (gridVelocityMidpoint S.ε u j (M.bins (M.output O)))
    (gridPositionMidpoint S.ε u j (M.bins (M.output O)))
    (fun i => congrFun (congrArg Prod.snd (N.decode_index (M.output O))) i)
  have hv : ‖(64 * C : ℝ)⁻¹ • planeComplex (S.W O) -
      gridVelocityMidpoint S.ε b 0 (N.decode (N.index (M.output O))).2‖ ≤ 4 * S.ε ^ b := by
    have ht := dist_triangle ((64 * C : ℝ)⁻¹ • planeComplex (S.W O))
      (gridVelocityMidpoint S.ε u j (M.bins (M.output O)))
      (gridVelocityMidpoint S.ε b 0 (N.decode (N.index (M.output O))).2)
    simp only [dist_eq_norm] at ht
    have hn := hnear.1
    rw [norm_sub_rev] at hn
    linarith only [ht, hn, hbase.1, hu]
  have hx : ‖(128 * C * S.ε ^ r : ℝ)⁻¹ •
      planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      gridPositionMidpoint S.ε b 0 (N.decode (N.index (M.output O))).2‖ ≤ 4 * S.ε ^ b := by
    have ht := dist_triangle ((128 * C * S.ε ^ r : ℝ)⁻¹ •
      planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)))
      (gridPositionMidpoint S.ε u j (M.bins (M.output O)))
      (gridPositionMidpoint S.ε b 0 (N.decode (N.index (M.output O))).2)
    simp only [dist_eq_norm] at ht
    have hn := hnear.2
    rw [norm_sub_rev] at hn
    linarith only [ht, hn, hbase.2, hu]
  have hdilate (a : ℝ) (ha : 0 < a) (x y : ℂ) :
      ‖x - a • y‖ = a * ‖a⁻¹ • x - y‖ := by
    calc
      _ = ‖a • (a⁻¹ • x - y)‖ := by rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  constructor
  · change ‖planeComplex (S.W O) - (64 * C : ℝ) • _‖ ≤ _
    rw [hdilate _ hV]
    exact (mul_le_mul_of_nonneg_left hv hV.le).trans_eq (by ring)
  · change ‖planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
      (128 * C * S.ε ^ r : ℝ) • _‖ ≤ _
    rw [hdilate _ hP]
    refine (mul_le_mul_of_nonneg_left hx hP.le).trans_eq ?_
    rw [Real.rpow_add he]
    ring

/-- The base-grid prediction uses the actual fine midpoint and transports
its own velocity center. This avoids a spurious loss from absolute velocity. -/
theorem physical_fine_position_near_base
    {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    {T : Type*} {cT : T → ℝ} {VT YT : T → E2} {C r u b : ℝ}
    (hC : 1 ≤ C) (hrt : r ≤ S.t) (hbu : b ≤ u)
    {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
    (N : FiniteMenu (baseGridKey M b)) (O : Fin S.m) :
    ‖planeComplex (S.refPos O) - (FiniteMenu.finePosition (M := M) N) (N.index (M.output O)) (S.box (S.c O))‖ ≤
      1024 * C * S.ε ^ (r + b) := by
  have hcol := physical_columns_near_base hS.1 hS.2.1 hC hbu M N O
  have hc := PacketSystem.fineCenter_sub_earlierCenter_le hS hrt O
  have htime : (N.decode (N.index (M.output O))).1 = PacketSystem.earlierCenter S r (S.c O) := by
    rw [N.decode_index]
    exact M.output_time O
  have hid : planeComplex (S.refPos O) - (FiniteMenu.finePosition (M := M) N) (N.index (M.output O)) (S.box (S.c O)) =
      (planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O)) -
        (FiniteMenu.basePosition (M := M) N) (N.index (M.output O))) +
      (S.boxCenter (S.box (S.c O)) - PacketSystem.earlierCenter S r (S.c O)) •
        (planeComplex (S.W O) - (FiniteMenu.baseVelocity (M := M) N) (N.index (M.output O))) := by
    unfold FiniteMenu.finePosition
    rw [htime]
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.refPos PacketSystem.earlierPosition
    simp only [map_add, map_smul]
    module
  rw [hid]
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hεr : 0 < S.ε ^ r := Real.rpow_pos_of_pos hS.1 _
  calc
    _ ≤ _ + _ := norm_add_le _ _
    _ = _ + |S.boxCenter (S.box (S.c O)) - PacketSystem.earlierCenter S r (S.c O)| *
        ‖planeComplex (S.W O) - (FiniteMenu.baseVelocity (M := M) N) (N.index (M.output O))‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ 512 * C * S.ε ^ (r + b) + (2 * S.ε ^ r) * (256 * C * S.ε ^ b) :=
      add_le_add hcol.2 (mul_le_mul hc hcol.1 (norm_nonneg _) (by positivity))
    _ = _ := by rw [Real.rpow_add hS.1]; ring

end Submission.Obl.br3_forced_root_gap_rate_improvement
