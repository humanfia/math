import Mathlib

set_option autoImplicit false

namespace Submission.Obl.hs304_ball_basis_compact_cohomology

noncomputable section

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev UnitSphere (E : Type*) [NormedAddCommGroup E] := ↥(Metric.sphere (0 : E) 1)

theorem unitSphere_norm (u : UnitSphere E) : ‖(u : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

/-- A radial shell, described by the gauge of its outer convex body. -/
def radialShell (g : E → ℝ) (r : ℝ) : Set E := {x | g x ≤ 1 ∧ r ≤ ‖x‖}

section Radial

variable (g : E → ℝ) (r : ℝ) (hr : 0 < r)
  (hpos : ∀ u : UnitSphere E, 0 < g u)
  (hinner : ∀ u : UnitSphere E, r * g u < 1)

def shellRadius (u : UnitSphere E) : ℝ := (g u)⁻¹

include hpos hinner in
theorem shellRadius_gt (u : UnitSphere E) : r < shellRadius g u := by
  rw [shellRadius, inv_eq_one_div]
  exact (lt_div_iff₀ (hpos u)).mpr (hinner u)

def shellScale (p : UnitSphere E × unitInterval) : ℝ :=
  r + (shellRadius g p.1 - r) * (p.2 : ℝ)

include hpos hinner in
theorem shellScale_bounds (p : UnitSphere E × unitInterval) :
    r ≤ shellScale g r p ∧ shellScale g r p ≤ shellRadius g p.1 := by
  have hp := shellRadius_gt g r hpos hinner p.1
  have h0 := p.2.property.1
  have h1 := p.2.property.2
  dsimp only [shellScale]
  constructor <;> nlinarith

variable (hhom : ∀ (a : ℝ), 0 ≤ a → ∀ x : E, g (a • x) = a * g x)

def shellMap (p : UnitSphere E × unitInterval) : radialShell g r :=
  ⟨shellScale g r p • (p.1 : E), by
    have hb := shellScale_bounds g r hpos hinner p
    have hs : 0 ≤ shellScale g r p := hr.le.trans hb.1
    constructor
    · rw [hhom _ hs]
      have hh := mul_le_mul_of_nonneg_right hb.2 (hpos p.1).le
      simpa only [shellRadius, inv_mul_cancel₀ (hpos p.1).ne'] using hh
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, unitSphere_norm, mul_one]
      exact hb.1⟩

theorem shellMap_injective : Function.Injective (shellMap g r hr hpos hinner hhom) := by
  intro p q hpq
  have hv : shellScale g r p • (p.1 : E) = shellScale g r q • (q.1 : E) :=
    congrArg Subtype.val hpq
  have hp := shellScale_bounds g r hpos hinner p
  have hq := shellScale_bounds g r hpos hinner q
  have hsp : 0 < shellScale g r p := hr.trans_le hp.1
  have hsq : 0 < shellScale g r q := hr.trans_le hq.1
  have hscale : shellScale g r p = shellScale g r q := by
    have hn := congrArg norm hv
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hsp, abs_of_pos hsq,
      unitSphere_norm, mul_one] using hn
  have hu : p.1 = q.1 := by
    apply Subtype.ext
    have hh := congrArg (fun x : E => (shellScale g r p)⁻¹ • x) hv
    rw [← hscale] at hh
    simpa only [smul_smul, inv_mul_cancel₀ hsp.ne', one_smul] using hh
  apply Prod.ext hu
  apply Subtype.ext
  have hd : 0 < shellRadius g p.1 - r := sub_pos.mpr (shellRadius_gt g r hpos hinner p.1)
  dsimp only [shellScale] at hscale
  rw [← hu] at hscale
  nlinarith

theorem shellMap_surjective : Function.Surjective (shellMap g r hr hpos hinner hhom) := by
  intro y
  have hnorm : 0 < ‖(y : E)‖ := hr.trans_le y.property.2
  let u : UnitSphere E := ⟨‖(y : E)‖⁻¹ • (y : E), by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne']⟩
  have hgu : g u = ‖(y : E)‖⁻¹ * g y := hhom _ (inv_nonneg.mpr hnorm.le) _
  have hnormg : ‖(y : E)‖ * g u = g y := by
    rw [hgu, ← mul_assoc, mul_inv_cancel₀ hnorm.ne', one_mul]
  have hnle : ‖(y : E)‖ ≤ shellRadius g u := by
    rw [shellRadius, inv_eq_one_div, le_div_iff₀ (hpos u)]
    rw [hnormg]
    exact y.property.1
  have hd : 0 < shellRadius g u - r := sub_pos.mpr (shellRadius_gt g r hpos hinner u)
  let t : unitInterval := ⟨(‖(y : E)‖ - r) / (shellRadius g u - r),
    div_nonneg (sub_nonneg.mpr y.property.2) hd.le,
    (div_le_one hd).mpr (sub_le_sub_right hnle r)⟩
  refine ⟨(u, t), Subtype.ext ?_⟩
  have hs : shellScale g r (u, t) = ‖(y : E)‖ := by
    dsimp only [shellScale, t]
    rw [mul_div_cancel₀ _ hd.ne']
    ring
  change shellScale g r (u, t) • (‖(y : E)‖⁻¹ • (y : E)) = (y : E)
  rw [hs, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]

variable (hg : Continuous g)

include hg in
theorem shellMap_continuous : Continuous (shellMap g r hr hpos hinner hhom) := by
  apply Continuous.subtype_mk
  have hrad : Continuous (shellRadius g) :=
    (hg.comp continuous_subtype_val).inv₀ (fun u => (hpos u).ne')
  have hscale : Continuous (shellScale g r) := by
    exact continuous_const.add (((hrad.comp continuous_fst).sub continuous_const).mul
      (continuous_subtype_val.comp continuous_snd))
  exact hscale.smul (continuous_subtype_val.comp continuous_fst)

/-- A shell between a spherical inner boundary and a radial outer boundary
is a sphere times the closed unit interval. -/
def radialShellHomeomorph [ProperSpace E] :
    UnitSphere E × unitInterval ≃ₜ radialShell g r :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (shellMap g r hr hpos hinner hhom)
      ⟨shellMap_injective g r hr hpos hinner hhom,
        shellMap_surjective g r hr hpos hinner hhom⟩)
    (shellMap_continuous g r hr hpos hinner hhom hg)

end Radial

section Boundary

variable (g : E → ℝ) (hpos : ∀ u : UnitSphere E, 0 < g u)
  (hhom : ∀ (a : ℝ), 0 ≤ a → ∀ x : E, g (a • x) = a * g x)

def radialBoundary (g : E → ℝ) : Set E := {y | g y = 1}

def radialBoundaryMap (u : UnitSphere E) : radialBoundary g :=
  ⟨shellRadius g u • (u : E), by
    change g ((g u)⁻¹ • (u : E)) = 1
    rw [hhom _ (inv_nonneg.mpr (hpos u).le)]
    exact inv_mul_cancel₀ (hpos u).ne'⟩

theorem radialBoundaryMap_norm (u : UnitSphere E) :
    ‖(radialBoundaryMap g hpos hhom u : E)‖ = shellRadius g u := by
  change ‖shellRadius g u • (u : E)‖ = shellRadius g u
  rw [norm_smul, Real.norm_eq_abs, unitSphere_norm, mul_one]
  exact abs_of_pos (inv_pos.mpr (hpos u))

theorem radialBoundaryMap_injective : Function.Injective (radialBoundaryMap g hpos hhom) := by
  intro u v huv
  have hv : shellRadius g u • (u : E) = shellRadius g v • (v : E) := congrArg Subtype.val huv
  have hn : shellRadius g u = shellRadius g v := by
    have hh := congrArg (fun y : radialBoundary g => ‖(y : E)‖) huv
    simpa only [radialBoundaryMap_norm] using hh
  apply Subtype.ext
  have hh := congrArg (fun x : E => (shellRadius g u)⁻¹ • x) hv
  rw [← hn] at hh
  have hru : shellRadius g u ≠ 0 := (inv_pos.mpr (hpos u)).ne'
  simpa only [smul_smul, inv_mul_cancel₀ hru, one_smul] using hh

theorem radialBoundaryMap_surjective : Function.Surjective (radialBoundaryMap g hpos hhom) := by
  intro y
  have hg0 : g 0 = 0 := by simpa using hhom 0 le_rfl (0 : E)
  have hyone : g (y : E) = 1 := y.property
  have hnorm : 0 < ‖(y : E)‖ := norm_pos_iff.mpr (by
    intro hy
    have hh := hyone
    rw [hy, hg0] at hh
    norm_num at hh)
  let u : UnitSphere E := ⟨‖(y : E)‖⁻¹ • (y : E), by
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne']⟩
  have hgu : g u = ‖(y : E)‖⁻¹ := by
    change g (‖(y : E)‖⁻¹ • (y : E)) = _
    rw [hhom _ (inv_nonneg.mpr hnorm.le), hyone, mul_one]
  refine ⟨u, Subtype.ext ?_⟩
  change (g u)⁻¹ • (‖(y : E)‖⁻¹ • (y : E)) = (y : E)
  rw [hgu, inv_inv, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]

def radialBoundaryHomeomorph [ProperSpace E] (hg : Continuous g) :
    UnitSphere E ≃ₜ radialBoundary g :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (radialBoundaryMap g hpos hhom)
      ⟨radialBoundaryMap_injective g hpos hhom, radialBoundaryMap_surjective g hpos hhom⟩)
    (by
      apply Continuous.subtype_mk
      exact ((hg.comp continuous_subtype_val).inv₀ (fun u => (hpos u).ne')).smul
        continuous_subtype_val)

theorem radialShellHomeomorph_one [ProperSpace E] (r : ℝ) (hr : 0 < r)
    (hinner : ∀ u : UnitSphere E, r * g u < 1) (hg : Continuous g) (u : UnitSphere E) :
    (radialShellHomeomorph g r hr hpos hinner hhom hg (u, 1) : E) =
      (radialBoundaryHomeomorph g hpos hhom hg u : E) := by
  change shellScale g r (u, 1) • (u : E) = shellRadius g u • (u : E)
  simp [shellScale]

end Boundary

end
end Submission.Obl.hs304_ball_basis_compact_cohomology
