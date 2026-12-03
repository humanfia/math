-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/LocalizerGrid.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/LocalizerGrid.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ComplexCoordinates
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.TimeBoxes
import Submission.Obl.br3_fixed_shape_cap_standardization.Geometry

/-! The literal occupied localizer grid. Its labels and separated centers
depend only on the physical observation arrays, before any current law or
later restriction is chosen. -/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped BigOperators

noncomputable def localizerGridIndex (s : ℝ) (v : E2) : ℤ × ℤ :=
  Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex s (planeComplex v)

noncomputable def localizerGridOrigin (s : ℝ) (k : ℤ × ℤ) : E2 :=
  planeComplex.symm (Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin s k)

theorem localizerGridOrigin_close {s : ℝ} (hs : 0 < s) (v : E2) :
    ‖v - localizerGridOrigin s (localizerGridIndex s v)‖ ≤ 2 * s := by
  have h := Submission.Obl.br3_fixed_shape_cap_standardization.grid_rescale_norm hs
    (planeComplex v)
  rw [Submission.Obl.br3_fixed_shape_cap_standardization.rescale,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at h
  have hh := (inv_mul_le_iff₀ hs).mp h
  rw [← planeComplex_norm (v - localizerGridOrigin s (localizerGridIndex s v))]
  simpa [localizerGridOrigin, localizerGridIndex, map_sub, mul_comm] using hh

theorem localizerGridOrigin_separated {s : ℝ} (hs : 0 < s) {k l : ℤ × ℤ}
    (hkl : k ≠ l) : s ≤ ‖localizerGridOrigin s k - localizerGridOrigin s l‖ := by
  have hcoord {a b : ℤ} (hab : a ≠ b) : s ≤ |s * (a : ℝ) - s * (b : ℝ)| := by
    have hi : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    have hr : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by exact_mod_cast hi
    rw [← mul_sub, abs_mul, abs_of_pos hs]
    nlinarith
  rw [← planeComplex_norm (localizerGridOrigin s k - localizerGridOrigin s l)]
  simp only [map_sub, localizerGridOrigin, LinearIsometryEquiv.apply_symm_apply]
  by_cases hre : k.1 = l.1
  · have him : k.2 ≠ l.2 := by
      intro him
      exact hkl (Prod.ext hre him)
    have hh := hcoord him
    apply hh.trans
    simpa [Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin,
      Complex.smul_im] using Complex.abs_im_le_norm
        (Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin s k -
          Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin s l)
  · have hh := hcoord hre
    apply hh.trans
    simpa [Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin,
      Complex.smul_re] using Complex.abs_re_le_norm
        (Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin s k -
          Submission.Obl.br3_fixed_shape_cap_standardization.gridOrigin s l)

abbrev LocalizerGridLabel := ℤ × (ℤ × ℤ) × (ℤ × ℤ)

noncomputable def gridTimeScale (N : ℕ) : ℝ := 1 / (2 : ℝ) ^ N

noncomputable def gridLocalizerLabel (N : ℕ) (sv : ℝ) (c : ℝ) (W Y : E2) :
    LocalizerGridLabel :=
  (TimeBoxes.box N c, localizerGridIndex sv W,
    localizerGridIndex (gridTimeScale N * sv)
      (Y + (TimeBoxes.center N (TimeBoxes.box N c) - c) • W))

noncomputable def gridLocalizerVelocity (sv : ℝ) (j : LocalizerGridLabel) : E2 :=
  localizerGridOrigin sv j.2.1

noncomputable def gridLocalizerPosition (N : ℕ) (sv : ℝ) (j : LocalizerGridLabel) : E2 :=
  localizerGridOrigin (gridTimeScale N * sv) j.2.2

/-- One fixed color suffices for all occupied coarse centers in each box.
No localizer count, root family or probability law enters this separation. -/
theorem gridLocalizers_separated (N : ℕ) {sv : ℝ} (hsv : 0 < sv)
    {j j' : LocalizerGridLabel} (hne : j ≠ j') (htime : j.1 = j'.1) :
    sv ≤ ‖gridLocalizerVelocity sv j - gridLocalizerVelocity sv j'‖ ∨
    gridTimeScale N * sv ≤
      ‖gridLocalizerPosition N sv j - gridLocalizerPosition N sv j'‖ := by
  by_cases hvel : j.2.1 = j'.2.1
  · have hpos : j.2.2 ≠ j'.2.2 := by
      intro hpos
      exact hne (Prod.ext htime (Prod.ext hvel hpos))
    exact Or.inr (localizerGridOrigin_separated (by dsimp [gridTimeScale]; positivity) hpos)
  · exact Or.inl (localizerGridOrigin_separated hsv hvel)

/-- Every actual site is in its assigned affine localizer with uniformly
bounded normalized coordinates: velocity<=2, position<=3. The dyadic
anchor shear is included, and the final time c=1 is covered. -/
theorem gridLocalizer_site_bounds (N : ℕ) {sv : ℝ} (hsv : 0 < sv)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (W Y : E2) :
    let j := gridLocalizerLabel N sv c W Y
    let Cr := TimeBoxes.center N j.1
    ‖W - gridLocalizerVelocity sv j‖ ≤ 2 * sv ∧
    ‖Y - gridLocalizerPosition N sv j - (c - Cr) • gridLocalizerVelocity sv j‖ ≤
      3 * (gridTimeScale N * sv) := by
  let j := gridLocalizerLabel N sv c W Y
  let Cr := TimeBoxes.center N j.1
  have hV : ‖W - gridLocalizerVelocity sv j‖ ≤ 2 * sv := localizerGridOrigin_close hsv W
  have hX : ‖Y + (Cr - c) • W - gridLocalizerPosition N sv j‖ ≤
      2 * (gridTimeScale N * sv) :=
    localizerGridOrigin_close (by dsimp [gridTimeScale]; positivity) _
  have htime : |c - Cr| ≤ gridTimeScale N / 2 := by
    change |c - TimeBoxes.center N (TimeBoxes.box N c)| ≤ _
    calc
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ N := TimeBoxes.dist_center_le N hc
      _ = _ := by dsimp [gridTimeScale]; ring
  refine ⟨hV, ?_⟩
  have heq : Y - gridLocalizerPosition N sv j - (c - Cr) • gridLocalizerVelocity sv j =
      (Y + (Cr - c) • W - gridLocalizerPosition N sv j) +
        (c - Cr) • (W - gridLocalizerVelocity sv j) := by
    simp only [sub_smul, smul_sub]
    module
  rw [heq]
  calc
    _ ≤ ‖Y + (Cr - c) • W - gridLocalizerPosition N sv j‖ +
        ‖(c - Cr) • (W - gridLocalizerVelocity sv j)‖ := norm_add_le _ _
    _ ≤ 2 * (gridTimeScale N * sv) + (gridTimeScale N / 2) * (2 * sv) := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr <;> (dsimp [gridTimeScale]; positivity)
    _ = _ := by ring

noncomputable def occupiedGridLocalizers {m : ℕ} (N : ℕ) (sv : ℝ)
    (c : Fin m → ℝ) (W Y : Fin m → E2) : Finset LocalizerGridLabel := by
  classical
  exact Finset.univ.image (fun O => gridLocalizerLabel N sv (c O) (W O) (Y O))

theorem mem_occupiedGridLocalizers {m : ℕ} (N : ℕ) (sv : ℝ)
    (c : Fin m → ℝ) (W Y : Fin m → E2) (O : Fin m) :
    gridLocalizerLabel N sv (c O) (W O) (Y O) ∈ occupiedGridLocalizers N sv c W Y := by
  classical
  exact Finset.mem_image.mpr ⟨O, Finset.mem_univ O, rfl⟩

/-- The actual dyadic midpoint has its whole local time interval inside
[0,1], as required by the phase rescaling theorem. -/
theorem gridLocalizer_anchor_contained (N : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    TimeBoxes.center N (TimeBoxes.box N c) ∈
      Set.Icc (gridTimeScale N / 2) (1 - gridTimeScale N / 2) := by
  obtain ⟨hk0, hkN, _, _⟩ := TimeBoxes.box_bounds N hc
  have hk0r : (0 : ℝ) ≤ TimeBoxes.box N c := by exact_mod_cast hk0
  have hkNr : (TimeBoxes.box N c : ℝ) + 1 ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (show TimeBoxes.box N c + 1 ≤ (2 : ℤ) ^ N by omega)
  have hN : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hs : gridTimeScale N * (2 : ℝ) ^ N = 1 := by
    dsimp [gridTimeScale]
    field_simp
  have hctr : TimeBoxes.center N (TimeBoxes.box N c) * (2 : ℝ) ^ N =
      (TimeBoxes.box N c : ℝ) + 1 / 2 := by
    dsimp [TimeBoxes.center, Submission.Lib.BR3PacketAssembly.TimeBoxes.center]
    field_simp
  constructor
  · apply (mul_le_mul_iff_left₀ hN).mp
    nlinarith
  · apply (mul_le_mul_iff_left₀ hN).mp
    nlinarith

/-- All occupied localizer centers lie in one fixed bounded region.
The bound is independent of the number of sites and every probability law. -/
theorem occupiedGridLocalizers_centers_bounded {m : ℕ} (N : ℕ)
    {sv R : ℝ} (hsv : 0 < sv) (hsv1 : sv ≤ 1) (hR : 0 ≤ R)
    (c : Fin m → ℝ) (W Y : Fin m → E2)
    (hsite : ∀ O, c O ∈ Set.Icc (0 : ℝ) 1 ∧ ‖W O‖ ≤ R ∧ ‖Y O‖ ≤ R)
    (j : LocalizerGridLabel) (hj : j ∈ occupiedGridLocalizers N sv c W Y) :
    ‖gridLocalizerVelocity sv j‖ ≤ 2 * R + 2 ∧
    ‖gridLocalizerPosition N sv j‖ ≤ 2 * R + 2 := by
  classical
  obtain ⟨O, _, rfl⟩ := Finset.mem_image.mp hj
  let j := gridLocalizerLabel N sv (c O) (W O) (Y O)
  let Cr := TimeBoxes.center N (TimeBoxes.box N (c O))
  have hCr := TimeBoxes.center_mem N (hsite O).1
  have hd : |Cr - c O| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hsite O).1.1, (hsite O).1.2, hCr.1, hCr.2]
  have hP : ‖Y O + (Cr - c O) • W O‖ ≤ 2 * R := by
    calc
      _ ≤ ‖Y O‖ + ‖(Cr - c O) • W O‖ := norm_add_le _ _
      _ = ‖Y O‖ + |Cr - c O| * ‖W O‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ R + 1 * R := add_le_add (hsite O).2.2
        (mul_le_mul hd (hsite O).2.1 (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  have hsc0 : 0 < gridTimeScale N := by dsimp [gridTimeScale]; positivity
  have hsc1 : gridTimeScale N ≤ 1 := by
    dsimp [gridTimeScale]
    exact (div_le_one (by positivity : (0 : ℝ) < 2 ^ N)).mpr
      (one_le_pow₀ (by norm_num))
  have hsvsc : gridTimeScale N * sv ≤ 1 := mul_le_one₀ hsc1 hsv.le hsv1
  have hV := localizerGridOrigin_close hsv (W O)
  have hX := localizerGridOrigin_close (mul_pos hsc0 hsv) (Y O + (Cr - c O) • W O)
  constructor
  · have htri : ‖gridLocalizerVelocity sv j‖ ≤
        ‖W O‖ + ‖W O - gridLocalizerVelocity sv j‖ := by
      calc
        _ = ‖W O - (W O - gridLocalizerVelocity sv j)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    change ‖W O - gridLocalizerVelocity sv j‖ ≤ 2 * sv at hV
    change ‖gridLocalizerVelocity sv j‖ ≤ _
    linarith [(hsite O).2.1]
  · have htri : ‖gridLocalizerPosition N sv j‖ ≤ ‖Y O + (Cr - c O) • W O‖ +
        ‖Y O + (Cr - c O) • W O - gridLocalizerPosition N sv j‖ := by
      calc
        _ = ‖(Y O + (Cr - c O) • W O) -
            ((Y O + (Cr - c O) • W O) - gridLocalizerPosition N sv j)‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    change ‖Y O + (Cr - c O) • W O - gridLocalizerPosition N sv j‖ ≤
      2 * (gridTimeScale N * sv) at hX
    change ‖gridLocalizerPosition N sv j‖ ≤ _
    linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
