import Mathlib

/-! Differential identities for a sum-of-squares operator. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Differentiation of a scalar function along a vector field. -/
noncomputable def fieldD (X : V → V) (f : V → ℝ) (x : V) : ℝ :=
  fderiv ℝ f x (X x)

/-- A second-order operator in a local frame, with a first-order drift. -/
noncomputable def frameL (X Y Z : V → V) (f : V → ℝ) : V → ℝ :=
  fun x => fieldD X (fieldD X f) x + fieldD Y (fieldD Y f) x + fieldD Z f x

/-- The gradient pairing of the frame's principal symbol. -/
noncomputable def frameG (X Y : V → V) (f g : V → ℝ) : V → ℝ :=
  fun x => fieldD X f x * fieldD X g x + fieldD Y f x * fieldD Y g x

theorem contDiffAt_fieldD {X : V → V} {f : V → ℝ} {x : V}
    (hX : ContDiffAt ℝ ∞ X x) (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fieldD X f) x :=
  (hf.fderiv_right (by simp)).clm_apply hX

theorem contDiffOn_fieldD {Ω : Set V} (hΩ : IsOpen Ω) {X : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fieldD X f) Ω :=
  fun x hx => (contDiffAt_fieldD (hX.contDiffAt (hΩ.mem_nhds hx))
    (hf.contDiffAt (hΩ.mem_nhds hx))).contDiffWithinAt

theorem fieldD_congr {X : V → V} {f g : V → ℝ} {x : V}
    (h : f =ᶠ[𝓝 x] g) : fieldD X f x = fieldD X g x := by
  unfold fieldD
  rw [h.fderiv_eq]

theorem fieldD_const (X : V → V) (c : ℝ) (x : V) : fieldD X (fun _ => c) x = 0 := by
  simp [fieldD]

theorem fieldD_add (X : V → V) {f g : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fieldD X (fun y => f y + g y) x = fieldD X f x + fieldD X g x := by
  simp only [fieldD, fderiv_fun_add hf hg, add_apply]

theorem fieldD_sub (X : V → V) {f g : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fieldD X (fun y => f y - g y) x = fieldD X f x - fieldD X g x := by
  simp only [fieldD, fderiv_fun_sub hf hg, sub_apply]

theorem fieldD_mul (X : V → V) {f g : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fieldD X (fun y => f y * g y) x = f x * fieldD X g x + g x * fieldD X f x := by
  simp [fieldD, fderiv_fun_mul hf hg, smul_eq_mul]

theorem fieldD_sq (X : V → V) {f : V → ℝ} {x : V}
    (hf : DifferentiableAt ℝ f x) :
    fieldD X (fun y => f y ^ 2) x = 2 * f x * fieldD X f x := by
  simpa only [pow_two] using (fieldD_mul X hf hf).trans (by ring)

theorem fieldD_comp (X : V → V) {f : V → ℝ} {φ : ℝ → ℝ} {x : V} {v : ℝ}
    (hf : DifferentiableAt ℝ f x) (hφ : HasDerivAt φ v (f x)) :
    fieldD X (fun y => φ (f y)) x = v * fieldD X f x := by
  have h := hφ.comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (φ ∘ f) x (X x) = v * fieldD X f x
  rw [h.fderiv]
  simp [fieldD, smul_eq_mul]

/-- Product rule for two successive differentiations in the same field. -/
theorem fieldD_twice_mul {Ω : Set V} (hΩ : IsOpen Ω)
    {X : V → V} {f g : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {x : V} (hx : x ∈ Ω) :
    fieldD X (fieldD X (fun y => f y * g y)) x =
      f x * fieldD X (fieldD X g) x + g x * fieldD X (fieldD X f) x +
        2 * fieldD X f x * fieldD X g x := by
  have hf' : DifferentiableAt ℝ f x := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ g x := (hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hDf := contDiffOn_fieldD hΩ hX hf
  have hDg := contDiffOn_fieldD hΩ hX hg
  have hDf' := (hDf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hDg' := (hDg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have he : fieldD X (fun y => f y * g y) =ᶠ[𝓝 x]
      fun y => f y * fieldD X g y + g y * fieldD X f y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact fieldD_mul X ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
  rw [fieldD_congr he, fieldD_add X (hf'.fun_mul hDg') (hg'.fun_mul hDf'),
    fieldD_mul X hf' hDg', fieldD_mul X hg' hDf']
  ring

/-- The carré-du-champ product identity for the local frame operator. -/
theorem frameL_mul {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f g : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) {x : V} (hx : x ∈ Ω) :
    frameL X Y Z (fun y => f y * g y) x =
      f x * frameL X Y Z g x + g x * frameL X Y Z f x + 2 * frameG X Y f g x := by
  unfold frameL frameG
  rw [fieldD_twice_mul hΩ hX hf hg hx, fieldD_twice_mul hΩ hY hf hg hx,
    fieldD_mul Z ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))]
  ring

/-- The square rule retains the negative sum of squares in an evolution estimate. -/
theorem frameL_sq {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x : V} (hx : x ∈ Ω) :
    frameL X Y Z (fun y => f y ^ 2) x =
      2 * f x * frameL X Y Z f x +
        2 * ((fieldD X f x) ^ 2 + (fieldD Y f x) ^ 2) := by
  simp only [pow_two]
  rw [frameL_mul hΩ hX hY hf hf hx]
  unfold frameG
  ring

/-- Commuting two frame derivatives costs one Lie bracket. -/
theorem fieldD_comm {X Y : V → V} {f : V → ℝ} {x : V}
    (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hf : ContDiffAt ℝ ∞ f x) :
    fieldD X (fieldD Y f) x - fieldD Y (fieldD X f) x =
      fieldD (VectorField.lieBracket ℝ X Y) f x :=
  (VectorField.fderiv_apply_lieBracket hf (by simp) hY hX).symm


/-- Smoothness of the local second-order operator. -/
theorem contDiffOn_frameL {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hZ : ContDiffOn ℝ ∞ Z Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (frameL X Y Z f) Ω :=
  ((contDiffOn_fieldD hΩ hX (contDiffOn_fieldD hΩ hX hf)).add
    (contDiffOn_fieldD hΩ hY (contDiffOn_fieldD hΩ hY hf))).add
      (contDiffOn_fieldD hΩ hZ hf)

/-- Additivity of two successive frame differentiations. -/
theorem fieldD_twice_add {Ω : Set V} (hΩ : IsOpen Ω)
    {X : V → V} {f g : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hg : ContDiffOn ℝ ∞ g Ω) {x : V} (hx : x ∈ Ω) :
    fieldD X (fieldD X (fun y => f y + g y)) x =
      fieldD X (fieldD X f) x + fieldD X (fieldD X g) x := by
  have he : fieldD X (fun y => f y + g y) =ᶠ[𝓝 x]
      fun y => fieldD X f y + fieldD X g y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact fieldD_add X ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
  rw [fieldD_congr he]
  exact fieldD_add X
    ((contDiffOn_fieldD hΩ hX hf).contDiffAt (hΩ.mem_nhds hx) |>.differentiableAt (by simp))
    ((contDiffOn_fieldD hΩ hX hg).contDiffAt (hΩ.mem_nhds hx) |>.differentiableAt (by simp))

theorem frameL_add {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f g : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) (hg : ContDiffOn ℝ ∞ g Ω) {x : V} (hx : x ∈ Ω) :
    frameL X Y Z (fun y => f y + g y) x =
      frameL X Y Z f x + frameL X Y Z g x := by
  unfold frameL
  rw [fieldD_twice_add hΩ hX hf hg hx, fieldD_twice_add hΩ hY hf hg hx,
    fieldD_add Z ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))]
  ring

/-- A commutator with a square is the sum of two lower-order commutators. -/
theorem fieldD_comm_square {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x : V} (hx : x ∈ Ω) :
    fieldD X (fieldD Y (fieldD Y f)) x - fieldD Y (fieldD Y (fieldD X f)) x =
      fieldD (VectorField.lieBracket ℝ X Y) (fieldD Y f) x +
        fieldD Y (fieldD (VectorField.lieBracket ℝ X Y) f) x := by
  let W := VectorField.lieBracket ℝ X Y
  have hW : ContDiffOn ℝ ∞ W Ω := by
    intro y hy
    exact ((hX.contDiffAt (hΩ.mem_nhds hy)).lieBracket_vectorField
      (hY.contDiffAt (hΩ.mem_nhds hy)) (by simp)).contDiffWithinAt
  have he : fieldD X (fieldD Y f) =ᶠ[𝓝 x]
      fun y => fieldD Y (fieldD X f) y + fieldD W f y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    have h := fieldD_comm
      ((hX.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hY.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      (hf.contDiffAt (hΩ.mem_nhds hy))
    dsimp [W]
    linarith
  have h1 := fieldD_comm
    ((hX.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    ((hY.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
    ((contDiffOn_fieldD hΩ hY hf).contDiffAt (hΩ.mem_nhds hx))
  have h2 : fieldD Y (fieldD X (fieldD Y f)) x =
      fieldD Y (fieldD Y (fieldD X f)) x + fieldD Y (fieldD W f) x := by
    rw [fieldD_congr he]
    exact fieldD_add Y
      ((contDiffOn_fieldD hΩ hY (contDiffOn_fieldD hΩ hX hf)).contDiffAt
        (hΩ.mem_nhds hx) |>.differentiableAt (by simp))
      ((contDiffOn_fieldD hΩ hW hf).contDiffAt (hΩ.mem_nhds hx) |>.differentiableAt (by simp))
  dsimp [W] at h2
  linarith

/-- Evolution of a square under a sum-of-squares diffusion. -/
theorem frame_evolution_square {Ω : Set V} (hΩ : IsOpen Ω)
    (T : V → V) {X Y Z : V → V} {f : V → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω) {x : V} (hx : x ∈ Ω) (a : ℝ) :
    fieldD T (fun y => f y ^ 2) x - a * frameL X Y Z (fun y => f y ^ 2) x =
      2 * f x * (fieldD T f x - a * frameL X Y Z f x) -
        2 * a * ((fieldD X f x) ^ 2 + (fieldD Y f x) ^ 2) := by
  rw [fieldD_sq T ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)),
    frameL_sq hΩ hX hY hf hx]
  ring


/-- The second derivative chain rule along a variable field. -/
theorem fieldD_twice_comp {Ω : Set V} (hΩ : IsOpen Ω)
    {X : V → V} {f : V → ℝ} {φ φ' : ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hφ : ∀ y ∈ Ω, HasDerivAt φ (φ' (f y)) (f y))
    {x : V} (hx : x ∈ Ω) {φ'' : ℝ} (hφ' : HasDerivAt φ' φ'' (f x)) :
    fieldD X (fieldD X (fun y => φ (f y))) x =
      φ' (f x) * fieldD X (fieldD X f) x + φ'' * (fieldD X f x) ^ 2 := by
  have hf' := (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hDf' := ((contDiffOn_fieldD hΩ hX hf).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have he : fieldD X (fun y => φ (f y)) =ᶠ[𝓝 x]
      fun y => φ' (f y) * fieldD X f y := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact fieldD_comp X ((hf.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)) (hφ y hy)
  have hφf : DifferentiableAt ℝ (fun y => φ' (f y)) x :=
    hφ'.differentiableAt.comp x hf'
  rw [fieldD_congr he, fieldD_mul X hφf hDf', fieldD_comp X hf' hφ']
  ring

/-- Chain rule for a smooth scalar function composed with the local frame
operator; the additional term is the frame gradient square. -/
theorem frameL_comp {Ω : Set V} (hΩ : IsOpen Ω)
    {X Y Z : V → V} {f : V → ℝ} {φ φ' : ℝ → ℝ}
    (hX : ContDiffOn ℝ ∞ X Ω) (hY : ContDiffOn ℝ ∞ Y Ω)
    (hf : ContDiffOn ℝ ∞ f Ω)
    (hφ : ∀ y ∈ Ω, HasDerivAt φ (φ' (f y)) (f y))
    {x : V} (hx : x ∈ Ω) {φ'' : ℝ} (hφ' : HasDerivAt φ' φ'' (f x)) :
    frameL X Y Z (fun y => φ (f y)) x =
      φ' (f x) * frameL X Y Z f x + φ'' * frameG X Y f f x := by
  unfold frameL frameG
  rw [fieldD_twice_comp hΩ hX hf hφ hx hφ', fieldD_twice_comp hΩ hY hf hφ hx hφ',
    fieldD_comp Z ((hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)) (hφ x hx)]
  ring

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
