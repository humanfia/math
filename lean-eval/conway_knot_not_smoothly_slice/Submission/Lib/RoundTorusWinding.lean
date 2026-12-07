-- Adapted from: here:o049
import Submission.Lib.SolidTorusSlopes

/-! Smooth meridian twists and reflections in round normal coordinates. -/

noncomputable section

namespace Submission.Lib.RoundTorusWinding

open Set Metric SolidTorusSlopes
open scoped ContDiff

/-- Multiplication of the longitude angle by its sign. -/
def signedCircle (e : ℤˣ) : Circle ≃ₜ Circle :=
  if e = 1 then .refl Circle else Homeomorph.inv Circle

/-- The meridian reflection extends to a real-linear isometry of the disk. -/
def signedPlane (d : ℤˣ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  if d = 1 then .refl ℝ ℂ else Complex.conjLIE

theorem signedCircle_apply (e : ℤˣ) (z : Circle) :
    signedCircle e z = z ^ (e : ℤ) := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num [signedCircle]

theorem signedPlane_apply_unit (d : ℤˣ) (z : Circle) :
    signedPlane d (z : ℂ) = ((z ^ (d : ℤ) : Circle) : ℂ) := by
  rcases Int.units_eq_one_or d with rfl | rfl
  · simp [signedPlane]
  · simpa [signedPlane] using (Circle.coe_inv_eq_conj z).symm

theorem signedCircle_eq_signedPlane (e : ℤˣ) (z : Circle) :
    (signedCircle e z : ℂ) = signedPlane e (z : ℂ) := by
  rw [signedCircle_apply, signedPlane_apply_unit]

/-- In longitude and normal coordinates, rotate the normal disk through k turns
while going once around the longitude. Both angle signs can be prescribed. -/
def winding (e d : ℤˣ) (k : ℤ) : (Circle × ℂ) ≃ₜ (Circle × ℂ) where
  toFun p := (signedCircle e p.1, ((p.1 ^ k : Circle) : ℂ) * signedPlane d p.2)
  invFun p := let z := (signedCircle e).symm p.1
              (z, (signedPlane d).symm (((z ^ k : Circle) : ℂ)⁻¹ * p.2))
  left_inv p := by simp [zpow_ne_zero _ (Circle.coe_ne_zero _)]
  right_inv p := by simp [zpow_ne_zero _ (Circle.coe_ne_zero _)]
  continuous_toFun := ((signedCircle e).continuous.comp continuous_fst).prodMk
    (((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).comp ((continuous_fst (X := Circle) (Y := ℂ)).zpow k)).mul
      ((signedPlane d).continuous.comp continuous_snd))
  continuous_invFun := by
    refine (((signedCircle e).symm.continuous.comp continuous_fst).prodMk
      ((signedPlane d).symm.continuous.comp ?_))
    apply Continuous.mul _ continuous_snd
    exact (((show Continuous (fun z : Circle => (z : ℂ)) from continuous_subtype_val).comp
      (((signedCircle e).symm.continuous.comp continuous_fst).zpow k)).inv₀ fun x =>
      Circle.coe_ne_zero _)

@[simp] theorem norm_winding (e d : ℤˣ) (k : ℤ) (p : Circle × ℂ) :
    ‖(winding e d k p).2‖ = ‖p.2‖ := by
  change ‖((p.1 ^ k : Circle) : ℂ) * signedPlane d p.2‖ = _
  simp

theorem boundary_action (e d : ℤˣ) (k : ℤ) (z : Torus) :
    winding e d k (z.1.toCircle, (z.2.toCircle : ℂ)) =
      ((slope e d k z).1.toCircle, ((slope e d k z).2.toCircle : ℂ)) := by
  change (signedCircle e z.1.toCircle,
    ((z.1.toCircle ^ k : Circle) : ℂ) * signedPlane d (z.2.toCircle : ℂ)) =
    (((e : ℤ) • z.1).toCircle, ((k • z.1 + (d : ℤ) • z.2).toCircle : ℂ))
  rw [signedCircle_apply, signedPlane_apply_unit, AddCircle.toCircle_add,
    AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul]
  rfl

theorem signedCircle_symm (e : ℤˣ) : (signedCircle e).symm = signedCircle e := by
  ext x
  rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num [signedCircle, Homeomorph.inv]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {a : E → Circle} {w : E → ℂ}

/-- Integer powers of the longitude are smooth for smooth unit-valued functions. -/
private theorem smooth_power (k : ℤ) (ha : ContDiffOn ℝ ∞ (fun x => (a x : ℂ)) S) :
    ContDiffOn ℝ ∞ (fun x => (a x : ℂ) ^ k) S := by
  cases k with
  | ofNat n => simpa using ha.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (ha.pow (n+1)).inv (fun x _ => pow_ne_zero _ (Circle.coe_ne_zero (a x)))

/-- In any smooth local parametrization of longitude and transverse disk, both
output coordinates of the twist are smooth complex-valued functions. -/
theorem winding_smooth (e d : ℤˣ) (k : ℤ)
    (ha : ContDiffOn ℝ ∞ (fun x => (a x : ℂ)) S) (hw : ContDiffOn ℝ ∞ w S) :
    ContDiffOn ℝ ∞ (fun x => (((winding e d k (a x,w x)).1 : ℂ),
      (winding e d k (a x,w x)).2)) S := by
  change ContDiffOn ℝ ∞ (fun x => ((signedCircle e (a x) : ℂ),
    ((a x ^ k : Circle) : ℂ) * signedPlane d (w x))) S
  simp_rw [signedCircle_eq_signedPlane, Circle.coe_zpow]
  exact ((signedPlane e).contDiff.comp_contDiffOn ha).prodMk
    ((smooth_power k ha).mul ((signedPlane d).contDiff.comp_contDiffOn hw))

/-- The inverse coordinate formula is smooth on the same class of parametrizations. -/
theorem winding_symm_smooth (e d : ℤˣ) (k : ℤ)
    (ha : ContDiffOn ℝ ∞ (fun x => (a x : ℂ)) S) (hw : ContDiffOn ℝ ∞ w S) :
    ContDiffOn ℝ ∞ (fun x => ((((winding e d k).symm (a x,w x)).1 : ℂ),
      ((winding e d k).symm (a x,w x)).2)) S := by
  change ContDiffOn ℝ ∞ (fun x =>
    (((signedCircle e).symm (a x) : ℂ), (signedPlane d).symm
      ((((signedCircle e).symm (a x) ^ k : Circle) : ℂ)⁻¹ * w x))) S
  let b := fun x => (signedCircle e).symm (a x)
  have hb : ContDiffOn ℝ ∞ (fun x => (b x : ℂ)) S := by
    dsimp [b]
    simp_rw [signedCircle_symm, signedCircle_eq_signedPlane]
    exact (signedPlane e).contDiff.comp_contDiffOn ha
  exact hb.prodMk ((signedPlane d).symm.contDiff.comp_contDiffOn <|
    ((smooth_power k hb).inv (fun x _ => zpow_ne_zero _ (Circle.coe_ne_zero (b x)))).mul hw)

abbrev Disk (r : ℝ) := closedBall (0 : ℂ) r

private def diskPairs (r : ℝ) : (Circle × Disk r) ≃ₜ {p : Circle × ℂ // ‖p.2‖ ≤ r} where
  toFun p := ⟨(p.1, p.2), mem_closedBall_zero_iff.mp p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2, mem_closedBall_zero_iff.mpr p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Restrict the winding homeomorphism to a closed round disk of any radius. -/
def diskWinding (e d : ℤˣ) (k : ℤ) (r : ℝ) : (Circle × Disk r) ≃ₜ (Circle × Disk r) :=
  (diskPairs r).trans (((winding e d k).subtype (fun p =>
    show ‖p.2‖ ≤ r ↔ ‖(winding e d k p).2‖ ≤ r by rw [norm_winding])).trans (diskPairs r).symm)

theorem diskWinding_apply (e d : ℤˣ) (k : ℤ) (r : ℝ) (p : Circle × Disk r) :
    ((diskWinding e d k r p).1, ((diskWinding e d k r p).2 : ℂ)) =
      winding e d k (p.1, (p.2 : ℂ)) := rfl

end Submission.Lib.RoundTorusWinding
