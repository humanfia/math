import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasUpgradeBridge
import Submission.Obl.k4_profile_adapted_degree_reduction.SmallTail
import Submission.Obl.k4_profile_adapted_degree_reduction.BroadSourceJets
import Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementMenus
import Submission.Lib.K4PotentialAtlasUpgrade.CoherentRefinementNumerics

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialAtlasUpgrade
open Submission.Lib.K4PotentialStripAtlas
open Submission.Lib.K4PotentialPlaneMenus
open PlaneTemplateRefinement (nativeFrame)

noncomputable section

/-- The geometric determinant price and the actual original duration ratio.
This radius spends no polynomial format exponent. -/
def AtlasData.originalBaseRadius {W C : ℕ} (d : AtlasData W C)
    (N L α κ : ℝ) (T : ℕ → ℕ) (nw : ℕ → ℝ) (lev : Fin C → ℕ) (b : Fin C) : ℝ :=
  (1 + 2 * N ^ α + 4 * N ^ α * κ ^ 2 / N ^ (-(nw d.i + d.β * L + α))) *
    ((((2 : ℝ) ^ T (lev b))⁻¹) / (((2 : ℝ) ^ T d.i)⁻¹))

theorem AtlasData.nativeBasePoint_apply_eq_baseAt {W C : ℕ} (d : AtlasData W C)
    (T : ℕ → ℕ) (j : Fin C → ℕ) (v : Fin d.C₂) (z : Ev) (i : Fin 3) :
    d.nativeBasePoint T j v z i = PacketBaseDiameter.baseAt (d.frameOf T j v) z.1 z.2 i := by
  change TrajectoryPlaneTemplates.nativeBase (d.frameOf T j v) z.1
    ((z.2 - (d.frameOf T j v).t₀) / (d.frameOf T j v).q) i = _
  rw [PacketBaseDiameter.nativeBase_eq_baseAt _ (by dsimp [AtlasData.frameOf]; positivity)]

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

/-- One genuine overlap anchors the entire fine original assignment over its
whole time block in the current native frame. Only the anchor is required to
belong to the current atlas. The imported geometric kernel is the same one
used by the accepted `CoherentRefinementMenus.original_packet_base_diameter`;
here the second current-atlas membership premise is removed. -/
theorem AtlasData.Valid.whole_original_packet_base
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (v : Fin d.C₂) (b : Fin C)
    (z₀ : Ev) (hz₀ : z₀ ∈ d.F₂ v ∩ F b)
    (l : Ln) (hl : l ∈ A b) (t : ℝ)
    (ht : t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
      (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b))) (i : Fin 3) :
    |PacketBaseDiameter.baseAt (d.frameOf T j v) l t i -
      PacketBaseDiameter.baseAt (d.frameOf T j v) z₀.1 z₀.2 i| ≤
      d.originalBaseRadius Nk L α κ T nw lev b := by
  let p := UpgradeBridge.path r T nw κ lev j par γ c u Q R A F lst
  have hp : p.Geometry Nk Mp Dp B E := UpgradeBridge.geometry hpath
  let a := UpgradeBridge.atlas p rfl d
  have ha : a.Valid Nk L ω ν E B m s gain Mf Df q α e H :=
    UpgradeBridge.valid_to_library hd
  let old := CoherentNativeAtlas.parent hp ha v
  let fine := CoherentReferenceCapacity.originalParent hp b
  have hold := CoherentNativeAtlas.parent_valid hp ha v
  have hfine := CoherentReferenceCapacity.originalParent_valid hp b
  have hfour : (4 : ℝ) ^ T d.i * (((2 : ℝ) ^ T d.i)⁻¹) ^ 2 = 1 := by
    rw [show (4 : ℝ) ^ T d.i = ((2 : ℝ) ^ T d.i) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
      simp only [← pow_mul]
      congr 1
      omega]
    rw [← mul_pow, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ T d.i ≠ 0), one_pow]
  have hdet : Nk ^ (-(nw d.i + d.β * L + α)) *
      (((2 : ℝ) ^ T d.i)⁻¹) ^ 2 ≤ |old.frame.det| := by
    calc
      _ ≤ (|old.frame.det| * (4 : ℝ) ^ T d.i) *
          (((2 : ℝ) ^ T d.i)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_right (hd.2.2.2.2.2.2.2.2.1 v).2.2.2.2.1 (sq_nonneg _)
      _ = _ := by rw [mul_assoc, hfour, mul_one]
  have hfinz₀ := hp.counted_support b z₀ hz₀.2
  have hend : fine.start + ((2 : ℝ) ^ T (lev b))⁻¹ =
      ((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b) := by
    dsimp [fine, CoherentReferenceCapacity.originalParent, Narrowing.StripParent.start, p,
      UpgradeBridge.path]
    ring
  have ht' : t ∈ Icc fine.start (fine.start + ((2 : ℝ) ^ T (lev b))⁻¹) := by
    rw [hend]
    exact ht
  have hs : z₀.2 ∈ Icc fine.start (fine.start + ((2 : ℝ) ^ T (lev b))⁻¹) :=
    ⟨hfinz₀.2.2.1.1, by rw [hend]; exact hfinz₀.2.2.1.2⟩
  have holdz₀ : z₀.1 ∈ old.trajectories :=
    (hold.2.2.2.2.2.2.2.2.2.2.1 z₀ hz₀.1).2.1
  have hgeo := ((hfine.2.2.2.2.2.2.2.2.2.1 l hl).2.2 t ht).1
  have hgeo₀ := ((hfine.2.2.2.2.2.2.2.2.2.1 z₀.1 hfinz₀.2.1).2.2 t ht).1
  have hh := PacketBaseDiameter.native_base_diameter (nativeFrame old) (nativeFrame fine)
    (by dsimp [nativeFrame]; positivity) (by dsimp [nativeFrame]; positivity)
    (Real.rpow_pos_of_pos hN α).le (zero_le_one.trans hp.one_le_slack)
    (Real.rpow_pos_of_pos hN _)
    (by simpa only [nativeFrame, div_eq_mul_inv] using hold.2.2.2.1) hdet
    hfine.1 (by simpa only [nativeFrame, div_eq_mul_inv] using hfine.2.2.2.1)
    l z₀.1 t z₀.2 ht' hs
    (CoherentArmSoundness.velocity_bound_of_valid old hold holdz₀) hgeo hgeo₀ i
  exact hh

/-- The same whole-packet conclusion for the literal Euclidean native base
used by the heavy source's measure cap. -/
theorem AtlasData.Valid.whole_original_packet_native_base
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 < Nk) (v : Fin d.C₂) (b : Fin C)
    (z₀ : Ev) (hz₀ : z₀ ∈ d.F₂ v ∩ F b)
    (l : Ln) (hl : l ∈ A b) (t : ℝ)
    (ht : t ∈ Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
      (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b))) (i : Fin 3) :
    |d.nativeBasePoint T j v (l,t) i - d.nativeBasePoint T j v z₀ i| ≤
      d.originalBaseRadius Nk L α κ T nw lev b := by
  simp only [AtlasData.nativeBasePoint_apply_eq_baseAt]
  exact hd.whole_original_packet_base hpath hN v b z₀ hz₀ l hl t ht i

/-- The accepted determinant-price estimate applies unchanged to the stronger
whole-packet enclosure. An explicit deeper clock pays for any geometric gain. -/
theorem AtlasData.Valid.originalBaseRadius_le_of_clock
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hκ : κ ≤ Nk ^ α)
    (β α' : ℝ) (b : Fin C)
    (hclock : (2 : ℝ) ^ T d.i * Nk ^ (β * L + |nw d.i| + 4 * α') ≤
      (2 : ℝ) ^ T (lev b)) :
    d.originalBaseRadius Nk L α κ T nw lev b ≤
      7 * Nk ^ (-(β - d.β) * L) * Nk ^ (4 * α - 4 * α') := by
  let p := UpgradeBridge.path r T nw κ lev j par γ c u Q R A F lst
  have hp : p.Geometry Nk Mp Dp B E := UpgradeBridge.geometry hpath
  let a := UpgradeBridge.atlas p rfl d
  have ha : a.Valid Nk L ω ν E B m s gain Mf Df q α e H :=
    UpgradeBridge.valid_to_library hd
  exact CoherentRefinementMenus.deep_base_radius_gain_bound hp ha hN hL hκ β α' b hclock

/-- Four gain units of actual profile separation give a whole-packet base
radius of at most seven times the square of the gain scale. The displayed
room condition is the entire slack cost. -/
theorem AtlasData.Valid.originalBaseRadius_le_of_profile_gap
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hκ : κ ≤ Nk ^ α)
    (b : Fin C) (hgap : 4 * gain ≤ κ₁ * (s (lev b) - s d.i))
    (hroom : 3 * δ₀ * L + 4 * α ≤ gain * L) :
    d.originalBaseRadius Nk L α κ T nw lev b ≤ 7 * Nk ^ (-2 * gain * L) := by
  have hNpos : 0 < Nk := zero_lt_one.trans_le hN
  have hi : d.i < m := hd.1
  have hb : lev b < m := (hpath.2.2.2.2.2.2.2 b).1
  have hold := (hpath.2.2.2.2.1 d.i hi).2.2.2.1
  have hfine := (hpath.2.2.2.2.1 (lev b) hb).2.2.1
  have hnw : |nw d.i| ≤ δ₀ * L := by
    simpa only [zero_mul, sub_zero] using (hpath.2.2.2.2.1 d.i hi).2.2.2.2.1
  have hclock : (2 : ℝ) ^ T d.i * Nk ^ ((3 * gain) * L + |nw d.i| + 4 * α) ≤
      (2 : ℝ) ^ T (lev b) := by
    calc
      _ ≤ Nk ^ ((κ₁ * s d.i + δ₀) * L) *
          Nk ^ ((3 * gain) * L + |nw d.i| + 4 * α) :=
        mul_le_mul_of_nonneg_right hold (by positivity)
      _ = Nk ^ (((κ₁ * s d.i + δ₀) * L) +
          ((3 * gain) * L + |nw d.i| + 4 * α)) := (Real.rpow_add hNpos _ _).symm
      _ ≤ Nk ^ ((κ₁ * s (lev b) - δ₀) * L) := by
        apply Real.rpow_le_rpow_of_exponent_le hN
        nlinarith [mul_le_mul_of_nonneg_right hgap hL]
      _ ≤ _ := hfine
  have hrad := hd.originalBaseRadius_le_of_clock hpath hN hL hκ (3 * gain) α b hclock
  have hβ : d.β ≤ gain := hd.2.2.2.2.1
  simp only [sub_self, Real.rpow_zero, mul_one] at hrad
  apply hrad.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 7)
  apply Real.rpow_le_rpow_of_exponent_le hN
  nlinarith

end
end Submission.Obl.k4_profile_adapted_degree_reduction
