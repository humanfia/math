import Mathlib
import ChallengeDeps
import Submission.Obl.Root.Setup

/-!
# The affine similarity `Phi A B` and transfer to normalized complex coordinates

For `A ≠ B`, the map
`Phi A B P = (cf P - cf A) / (cf B - cf A)`
is a direct similarity from the Euclidean plane onto `ℂ`.  This file proves that it sends
midpoints to midpoints, scales all distances by `1 / dist A B`, preserves (unoriented)
angles, preserves the predicates `InsideTriangle` and `InsideAngle`, reflects
collinearity, and packages the resulting reduction of the frozen configuration to
normalized complex coordinates (`A ↦ 0`, `B ↦ 1`, `C ↦ τ`).
-/

namespace Submission.Obl.Root

open EuclideanGeometry
open scoped RealInnerProductSpace

noncomputable section

set_option maxHeartbeats 800000

/-! ## The map `Phi` and its affine structure -/

/-- The normalized complex coordinate of `P` with respect to the ordered pair `(A, B)`. -/
noncomputable def Phi (A B P : Plane) : ℂ := (cf P - cf A) / (cf B - cf A)

/-- The complex multiplier of the similarity `Phi A B`. -/
noncomputable def cPhi (A B : Plane) : ℂ := (cf B - cf A)⁻¹

/-- The translation part of the affine map `Phi A B`. -/
noncomputable def ePhi (A B : Plane) : ℂ := -(cPhi A B * cf A)

/-- The real-linear part of `Phi A B`: multiplication by `cPhi A B`, composed with `cf`. -/
noncomputable def phiCLM (A B : Plane) : Plane →ₗ[ℝ] ℂ where
  toFun P := cPhi A B * cf P
  map_add' P Q := by
    rw [cf_add]
    ring
  map_smul' r P := by
    rw [cf_smul]
    simpa using Algebra.mul_smul_comm r (cPhi A B) (cf P)

@[simp] lemma phiCLM_apply (A B P : Plane) : phiCLM A B P = cPhi A B * cf P := rfl

/-- `Phi A B` is affine: it is its linear part plus its constant part. -/
lemma Phi_eq_add (A B P : Plane) : Phi A B P = phiCLM A B P + ePhi A B := by
  rw [phiCLM_apply]
  simp only [Phi, ePhi, cPhi, div_eq_mul_inv]
  ring

/-- `Phi A B` as an affine map. -/
noncomputable def phiAffine (A B : Plane) : Plane →ᵃ[ℝ] ℂ where
  toFun := Phi A B
  linear := phiCLM A B
  map_vadd' p v := by
    simp only [vadd_eq_add, Phi_eq_add, phiCLM_apply, cf_add]
    ring

/-! ## Elementary values and differences -/

lemma Phi_self (A B : Plane) : Phi A B A = 0 := by
  simp [Phi]

lemma cf_sub_ne_zero {A B : Plane} (hAB : A ≠ B) : cf B - cf A ≠ 0 :=
  sub_ne_zero.mpr (cf_inj.ne hAB).symm

lemma Phi_eq_one {A B : Plane} (hAB : A ≠ B) : Phi A B B = 1 := by
  simp only [Phi]
  rw [div_eq_iff (cf_sub_ne_zero hAB)]
  ring

lemma cPhi_ne_zero {A B : Plane} (hAB : A ≠ B) : cPhi A B ≠ 0 := by
  simp only [cPhi]
  exact inv_ne_zero (cf_sub_ne_zero hAB)

/-- Differences of `Phi`-values are obtained by multiplying the difference of the complex
coordinates by the fixed complex number `cPhi A B`. -/
lemma Phi_sub (A B P Q : Plane) :
    Phi A B P - Phi A B Q = cPhi A B * (cf P - cf Q) := by
  rw [Phi_eq_add, Phi_eq_add]
  simp only [phiCLM_apply]
  ring

/-! ## Midpoints -/

/-- `Phi A B` sends midpoints to midpoints. -/
lemma Phi_midpoint (A B P Q : Plane) :
    Phi A B (midpoint ℝ P Q) = midpoint ℝ (Phi A B P) (Phi A B Q) :=
  (phiAffine A B).map_midpoint P Q

/-! ## Distances -/

/-- `Phi A B` multiplies all distances by `1 / dist A B`. -/
lemma dist_Phi {A B : Plane} (hAB : A ≠ B) (P Q : Plane) :
    dist (Phi A B P) (Phi A B Q) = dist P Q / dist A B := by
  have hdb : ‖cf B - cf A‖ = dist A B := by
    rw [← dist_eq_norm, cf_dist, dist_comm]
  have hpq : ‖cf P - cf Q‖ = dist P Q := by
    rw [← dist_eq_norm, cf_dist]
  have hc : ‖cPhi A B‖ = (dist A B)⁻¹ := by
    rw [cPhi, norm_inv, hdb]
  conv_lhs => rw [dist_eq_norm]
  rw [Phi_sub, norm_mul, hc, hpq, div_eq_inv_mul]

/-! ## Angles -/

/-- `Phi A B` preserves the angle between two difference vectors. -/
lemma angle_Phi_vsub {A B : Plane} (hAB : A ≠ B) (P Q R : Plane) :
    InnerProductGeometry.angle (Phi A B P - Phi A B Q) (Phi A B R - Phi A B Q)
      = InnerProductGeometry.angle (P - Q) (R - Q) := by
  have h := Complex.angle_mul_left (a := cPhi A B)
    (x := cf P - cf Q) (y := cf R - cf Q) (cPhi_ne_zero hAB)
  simp only [Phi_sub]
  rw [h]
  simp only [← cf_sub, cfLI_apply]
  exact LinearIsometry.angle_map cfLI (P - Q) (R - Q)

/-- `Phi A B` preserves (unoriented) angles of triples of points. -/
lemma angle_Phi {A B : Plane} (hAB : A ≠ B) (P Q R : Plane) :
    EuclideanGeometry.angle (Phi A B P) (Phi A B Q) (Phi A B R) =
      EuclideanGeometry.angle P Q R := by
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  exact angle_Phi_vsub hAB P Q R

/-! ## Complex versions of the frozen predicates -/

/-- Complex version of `InsideTriangle`: a strictly positive affine combination. -/
def InsideTriangleC (X Y Z P : ℂ) : Prop :=
  ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
    P = α • X + β • Y + γ • Z

/-- Complex version of `InsideAngle`: `P - Y` is a positive combination of `X - Y` and
`Z - Y`. -/
def InsideAngleC (X Y Z P : ℂ) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ P - Y = s • (X - Y) + t • (Z - Y)

/-- Complex version of `IsCircumcentre`: `O` is equidistant from the three vertices. -/
def IsCircumcentreC (A K L O : ℂ) : Prop :=
  dist O A = dist O K ∧ dist O A = dist O L

/-! ## Affine combinations -/

/-- In any real module, a weighted sum of `x + e`, `y + e`, `z + e` with weights summing
to one equals the weighted sum of `x, y, z` plus `e`. -/
lemma smul_add_combo {M : Type*} [AddCommGroup M] [Module ℝ M]
    {α β γ : ℝ} (hsum : α + β + γ = 1) (x y z e : M) :
    (α • x + β • y + γ • z) + e =
      α • (x + e) + β • (y + e) + γ • (z + e) := by
  have h : e = α • e + β • e + γ • e := by
    rw [← add_smul, ← add_smul, hsum, one_smul]
  conv_lhs => rw [h]
  simp only [smul_add]
  abel

/-- `Phi A B` sends affine combinations with weights summing to one to affine
combinations. -/
lemma Phi_affine_combo {A B : Plane} {α β γ : ℝ} (hsum : α + β + γ = 1)
    (X Y Z : Plane) :
    Phi A B (α • X + β • Y + γ • Z) =
      α • Phi A B X + β • Phi A B Y + γ • Phi A B Z := by
  rw [Phi_eq_add, Phi_eq_add, Phi_eq_add, Phi_eq_add]
  have hL : phiCLM A B (α • X + β • Y + γ • Z)
      = α • phiCLM A B X + β • phiCLM A B Y + γ • phiCLM A B Z := by
    simp only [map_add, LinearMap.map_smul]
  rw [hL]
  exact smul_add_combo hsum (phiCLM A B X) (phiCLM A B Y) (phiCLM A B Z) (ePhi A B)

/-- `Phi A B` preserves `InsideTriangle`. -/
lemma InsideTriangle.map_Phi {A B X Y Z P : Plane} (h : InsideTriangle X Y Z P) :
    InsideTriangleC (Phi A B X) (Phi A B Y) (Phi A B Z) (Phi A B P) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hP⟩ := h
  subst hP
  exact ⟨α, β, γ, hα, hβ, hγ, hsum, Phi_affine_combo hsum X Y Z⟩

/-- Distributing a complex multiplier over a two-term real-linear combination. -/
lemma mul_smul_add (c : ℂ) (s t : ℝ) (x z : ℂ) :
    c * (s • x + t • z) = s • (c * x) + t • (c * z) := by
  simp only [mul_add, Algebra.mul_smul_comm]

/-- `Phi A B` preserves `InsideAngle`. -/
lemma InsideAngle.map_Phi {A B X Y Z P : Plane} (h : InsideAngle X Y Z P) :
    InsideAngleC (Phi A B X) (Phi A B Y) (Phi A B Z) (Phi A B P) := by
  obtain ⟨s, t, hs, ht, hP⟩ := h
  refine ⟨s, t, hs, ht, ?_⟩
  have hcf : cf P - cf Y = s • (cf X - cf Y) + t • (cf Z - cf Y) := by
    rw [← cf_sub, ← cf_sub, ← cf_sub, hP]
    simp only [cf_add, cf_smul]
  rw [Phi_sub, Phi_sub, Phi_sub, hcf, mul_smul_add]

/-! ## Collinearity -/

/-- If `{0, 1, τ}` is collinear over `ℝ` in `ℂ`, then `τ` is real. -/
lemma collinear_zero_one {τ : ℂ} (h : Collinear ℝ ({0, 1, τ} : Set ℂ)) :
    ∃ m : ℝ, τ = (m : ℂ) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  obtain ⟨q, v, hv⟩ := h
  obtain ⟨r0, h0⟩ := hv 0 (by simp)
  obtain ⟨r1, h1⟩ := hv 1 (by simp)
  obtain ⟨r2, h2⟩ := hv τ (by simp)
  have hq : q = -(r0 • v) := by
    have h0' : r0 • v + q = 0 := by
      rw [← vadd_eq_add]
      exact h0.symm
    have h0'' : q + r0 • v = 0 := by rw [add_comm]; exact h0'
    exact eq_neg_of_add_eq_zero_left h0''
  have h1' : (1 : ℂ) = (r1 - r0) • v := by
    rw [vadd_eq_add, hq] at h1
    rw [sub_eq_add_neg, add_smul, neg_smul]
    exact h1
  have hr : r1 - r0 ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at h1'
    exact one_ne_zero h1'
  have hv' : v = (r1 - r0)⁻¹ • (1 : ℂ) := by
    have h := congrArg (fun w => (r1 - r0)⁻¹ • w) h1'
    simp only [smul_smul, inv_mul_cancel₀ hr, one_smul] at h
    exact h.symm
  have h2' : τ = (r2 - r0) • v := by
    rw [vadd_eq_add, hq] at h2
    rw [sub_eq_add_neg, add_smul, neg_smul]
    exact h2
  refine ⟨(r2 - r0) * (r1 - r0)⁻¹, ?_⟩
  calc τ = (r2 - r0) • v := h2'
    _ = (r2 - r0) • ((r1 - r0)⁻¹ • (1 : ℂ)) := by rw [hv']
    _ = ((r2 - r0) * (r1 - r0)⁻¹) • (1 : ℂ) := by rw [smul_smul]
    _ = (((r2 - r0) * (r1 - r0)⁻¹ : ℝ) : ℂ) := by
          simp [RCLike.real_smul_eq_coe_mul]

/-- Reflection of collinearity: if the `Phi A B`-images of `A`, `B`, `C` are collinear,
then `A`, `B`, `C` are collinear. -/
lemma collinear_Phi {A B C : Plane} (hAB : A ≠ B)
    (h : Collinear ℝ ({Phi A B A, Phi A B B, Phi A B C} : Set ℂ)) :
    Collinear ℝ ({A, B, C} : Set Plane) := by
  have hτ : Collinear ℝ ({0, 1, Phi A B C} : Set ℂ) := by
    simpa [Phi_self, Phi_eq_one hAB] using h
  obtain ⟨m, hm⟩ := collinear_zero_one hτ
  have hC1 : cf C - cf A = (m : ℂ) * (cf B - cf A) := by
    have h := hm
    simp only [Phi] at h
    rw [div_eq_iff (cf_sub_ne_zero hAB)] at h
    exact h
  have hC2 : cf C - cf A = m • (cf B - cf A) := by
    rw [hC1]
    simp [RCLike.real_smul_eq_coe_mul]
  have hCA : C - A = m • (B - A) := by
    apply cf_inj
    simp only [cf_sub, cf_smul]
    exact hC2
  have hCeq : C = m • (B - A) + A := sub_eq_iff_eq_add.mp hCA
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨A, B - A, ?_⟩
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨m, by rw [hCeq, vadd_eq_add]⟩

/-- `Phi A B` reflects non-collinearity. -/
lemma collinear_Phi_not {A B C : Plane} (hAB : A ≠ B)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ¬ Collinear ℝ ({Phi A B A, Phi A B B, Phi A B C} : Set ℂ) :=
  fun h => hABC (collinear_Phi hAB h)

/-! ## Midpoints of `0` and `z` in `ℂ` -/

lemma midpoint_zero (z : ℂ) : midpoint ℝ (0 : ℂ) z = z / 2 := by
  rw [← lineMap_inv_two (0 : ℂ) z, AffineMap.lineMap_apply, vsub_eq_sub, sub_zero, vadd_eq_add,
    add_zero]
  apply Complex.ext
  · rw [Complex.smul_re, Complex.div_ofNat_re, smul_eq_mul]
    ring
  · rw [Complex.smul_im, Complex.div_ofNat_im, smul_eq_mul]
    ring

lemma midpoint_zero_one : midpoint ℝ (0 : ℂ) 1 = (1 / 2 : ℂ) :=
  midpoint_zero 1

/-! ## The capstone reduction -/

/-- Reduction of the frozen configuration to normalized complex coordinates:
`Phi A B` maps `A ↦ 0`, `B ↦ 1`, sends every frozen hypothesis to its complex counterpart,
and the desired distance equality is equivalent to its image under `Phi A B`. -/
theorem reduce_to_normalized
    (A B C K L M N O : Plane)
    (hAB : A ≠ B)
    (hM : M = midpoint ℝ A B) (hN : N = midpoint ℝ A C)
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hK : InsideTriangle B M C K)
    (hL : InsideTriangle B N C L)
    (hKang : InsideAngle L B A K)
    (hLang : InsideAngle A C K L)
    (h1 : EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L)
    (h2 : EuclideanGeometry.angle L B K = EuclideanGeometry.angle L N C)
    (h3 : EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K)
    (hO : IsCircumcentre A K L O) :
    Phi A B A = 0 ∧
    Phi A B B = 1 ∧
    Phi A B M = (1 / 2 : ℂ) ∧
    Phi A B N = Phi A B C / 2 ∧
    ¬ Collinear ℝ ({Phi A B A, Phi A B B, Phi A B C} : Set ℂ) ∧
    InsideTriangleC (Phi A B B) (Phi A B M) (Phi A B C) (Phi A B K) ∧
    InsideTriangleC (Phi A B B) (Phi A B N) (Phi A B C) (Phi A B L) ∧
    InsideAngleC (Phi A B L) (Phi A B B) (Phi A B A) (Phi A B K) ∧
    InsideAngleC (Phi A B A) (Phi A B C) (Phi A B K) (Phi A B L) ∧
    EuclideanGeometry.angle (Phi A B K) (Phi A B B) (Phi A B A) =
      EuclideanGeometry.angle (Phi A B A) (Phi A B C) (Phi A B L) ∧
    EuclideanGeometry.angle (Phi A B L) (Phi A B B) (Phi A B K) =
      EuclideanGeometry.angle (Phi A B L) (Phi A B N) (Phi A B C) ∧
    EuclideanGeometry.angle (Phi A B L) (Phi A B C) (Phi A B K) =
      EuclideanGeometry.angle (Phi A B B) (Phi A B M) (Phi A B K) ∧
    IsCircumcentreC (Phi A B A) (Phi A B K) (Phi A B L) (Phi A B O) ∧
    (dist (Phi A B O) (Phi A B M) = dist (Phi A B O) (Phi A B N) ↔
      dist O M = dist O N) := by
  have hA : Phi A B A = 0 := Phi_self A B
  have hB : Phi A B B = 1 := Phi_eq_one hAB
  have hM' : Phi A B M = (1 / 2 : ℂ) := by
    rw [hM, Phi_midpoint, hA, hB, midpoint_zero_one]
  have hN' : Phi A B N = Phi A B C / 2 := by
    rw [hN, Phi_midpoint, hA, midpoint_zero]
  have hnc : ¬ Collinear ℝ ({Phi A B A, Phi A B B, Phi A B C} : Set ℂ) :=
    collinear_Phi_not hAB hABC
  have hK' : InsideTriangleC (Phi A B B) (Phi A B M) (Phi A B C) (Phi A B K) :=
    InsideTriangle.map_Phi (A := A) (B := B) hK
  have hL' : InsideTriangleC (Phi A B B) (Phi A B N) (Phi A B C) (Phi A B L) :=
    InsideTriangle.map_Phi (A := A) (B := B) hL
  have hKang' : InsideAngleC (Phi A B L) (Phi A B B) (Phi A B A) (Phi A B K) :=
    InsideAngle.map_Phi (A := A) (B := B) hKang
  have hLang' : InsideAngleC (Phi A B A) (Phi A B C) (Phi A B K) (Phi A B L) :=
    InsideAngle.map_Phi (A := A) (B := B) hLang
  have h1' : EuclideanGeometry.angle (Phi A B K) (Phi A B B) (Phi A B A) =
      EuclideanGeometry.angle (Phi A B A) (Phi A B C) (Phi A B L) := by
    rw [angle_Phi hAB, angle_Phi hAB]
    exact h1
  have h2' : EuclideanGeometry.angle (Phi A B L) (Phi A B B) (Phi A B K) =
      EuclideanGeometry.angle (Phi A B L) (Phi A B N) (Phi A B C) := by
    rw [angle_Phi hAB, angle_Phi hAB]
    exact h2
  have h3' : EuclideanGeometry.angle (Phi A B L) (Phi A B C) (Phi A B K) =
      EuclideanGeometry.angle (Phi A B B) (Phi A B M) (Phi A B K) := by
    rw [angle_Phi hAB, angle_Phi hAB]
    exact h3
  have hO' : IsCircumcentreC (Phi A B A) (Phi A B K) (Phi A B L) (Phi A B O) := by
    obtain ⟨hO1, hO2⟩ := hO
    exact ⟨by rw [dist_Phi hAB, dist_Phi hAB, hO1],
           by rw [dist_Phi hAB, dist_Phi hAB, hO2]⟩
  have hconc : (dist (Phi A B O) (Phi A B M) = dist (Phi A B O) (Phi A B N) ↔
      dist O M = dist O N) := by
    have hd : dist A B ≠ 0 := (dist_pos.mpr hAB).ne'
    rw [dist_Phi hAB, dist_Phi hAB, div_eq_inv_mul, div_eq_inv_mul]
    constructor
    · intro h
      exact mul_left_cancel₀ (inv_ne_zero hd) h
    · intro h
      rw [h]
  exact ⟨hA, hB, hM', hN', hnc, hK', hL', hKang', hLang', h1', h2', h3', hO', hconc⟩

end

end Submission.Obl.Root
