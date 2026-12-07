import Mathlib
import ChallengeDeps
import Submission.Obl.sine_rule_L
set_option linter.unusedVariables false

/-!
# `Submission.iso_dist_eq`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iso_dist_eq`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iso_dist_eq/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry

namespace Submission.Obl.iso_dist_eq

/-! ## Linear algebra helpers -/

/-- If `A`, `B`, `C` are not collinear, the vectors `A - B` and `C - B` are linearly
independent. -/
lemma linearIndependent_vsub_of_not_collinear {A B C : Plane}
    (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    LinearIndependent ℝ ![A - B, C - B] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hCB
    apply h
    have hCB' : C = B := sub_eq_zero.mp hCB
    rw [hCB']
    simpa using collinear_pair ℝ A B
  · intro a ha
    have ha' : a • (C - B) = A - B := by simpa using ha
    apply h
    rw [collinear_iff_of_mem (k := ℝ) (by simp : B ∈ ({A, B, C} : Set Plane))]
    refine ⟨C - B, ?_⟩
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨a, by rw [ha']; simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- A cyclic permutation of a non-collinear triple is non-collinear. -/
lemma triperm {A B C : Plane} (h : ¬ Collinear ℝ ({A, B, C} : Set Plane)) :
    ¬ Collinear ℝ ({B, C, A} : Set Plane) := by
  have hset : ({B, C, A} : Set Plane) = {A, B, C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset]; exact h

/-- Coefficient comparison in a linearly independent pair. -/
lemma coeff_eq_of_linIndependent {u v : Plane} (hlin : LinearIndependent ℝ ![u, v])
    {a b : ℝ} (h : a • u + b • v = 0) : a = 0 ∧ b = 0 := by
  have h' : ∑ i : Fin 2, (![a, b] : Fin 2 → ℝ) i • ![u, v] i = 0 := by
    simpa [Fin.sum_univ_two] using h
  have hg := (Fintype.linearIndependent_iff.mp hlin) ![a, b] h'
  constructor
  · simpa using hg 0
  · simpa using hg 1

/-- If `x` and `y` have non-proportional coordinate vectors in a linearly independent
pair `(u, v)`, the angle between them is strictly positive. -/
lemma angle_pos_of_coeffs {u v x y : Plane} (hlin : LinearIndependent ℝ ![u, v])
    {a b a' b' : ℝ} (hx : x = a • u + b • v) (hy : y = a' • u + b' • v)
    (hdet : a * b' - b * a' ≠ 0) : 0 < InnerProductGeometry.angle y x := by
  rcases lt_or_eq_of_le (InnerProductGeometry.angle_nonneg y x) with h | h
  · exact h
  · exfalso
    obtain ⟨-, r, hr, hry⟩ := (InnerProductGeometry.angle_eq_zero_iff.mp h.symm)
    have hx' : x = (r * a') • u + (r * b') • v := by
      rw [hry, hy, smul_add, smul_smul, smul_smul]
    have hcoef : a - r * a' = 0 ∧ b - r * b' = 0 := by
      apply coeff_eq_of_linIndependent hlin
      have hsub : (a - r * a') • u + (b - r * b') • v
          = (a • u + b • v) - ((r * a') • u + (r * b') • v) := by module
      rw [hsub, ← hx, hx', sub_self]
    have ha : a = r * a' := sub_eq_zero.mp hcoef.1
    have hb : b = r * b' := sub_eq_zero.mp hcoef.2
    exact hdet (by rw [ha, hb]; ring)

/-- Splitting an affine combination: `P = s₁•X₁ + s₂•X₂ + s₃•X₃` with `s₁+s₂+s₃ = 1`
gives `P - X₁ = s₂•(X₂-X₁) + s₃•(X₃-X₁)`. -/
lemma sub_left_of_smul_add {P X₁ X₂ X₃ : Plane} {s₁ s₂ s₃ : ℝ}
    (hsum : s₁ + s₂ + s₃ = 1) (hP : P = s₁ • X₁ + s₂ • X₂ + s₃ • X₃) :
    P - X₁ = s₂ • (X₂ - X₁) + s₃ • (X₃ - X₁) := by
  have h1 : s₁ • X₁ + s₂ • X₂ + s₃ • X₃ - X₁
      = s₁ • X₁ + s₂ • X₂ + s₃ • X₃ - (s₁ + s₂ + s₃) • X₁ := by
    rw [hsum, one_smul]
  rw [hP, h1]
  module

/-- Splitting an affine combination at the third point. -/
lemma sub_right_of_smul_add {P X₁ X₂ X₃ : Plane} {s₁ s₂ s₃ : ℝ}
    (hsum : s₁ + s₂ + s₃ = 1) (hP : P = s₁ • X₁ + s₂ • X₂ + s₃ • X₃) :
    P - X₃ = s₁ • (X₁ - X₃) + s₂ • (X₂ - X₃) := by
  have h1 : s₁ • X₁ + s₂ • X₂ + s₃ • X₃ - X₃
      = s₁ • X₁ + s₂ • X₂ + s₃ • X₃ - (s₁ + s₂ + s₃) • X₃ := by
    rw [hsum, one_smul]
  rw [hP, h1]
  module

/-! ## Composing `InsideAngle` -/

/-- If `P` lies inside the angle `∠XYZ` and `W` lies inside the angle `∠XYP`, then `W`
lies inside `∠XYZ`. -/
lemma insideAngle_trans {X Y Z P W : Plane}
    (hP : InsideAngle X Y Z P) (hW : InsideAngle X Y P W) :
    InsideAngle X Y Z W := by
  obtain ⟨s, t, hs, ht, hPd⟩ := hP
  obtain ⟨a, b, ha, hb, hWd⟩ := hW
  refine ⟨a + b * s, b * t, by positivity, by positivity, ?_⟩
  rw [hWd, hPd, smul_add, smul_smul, smul_smul]
  module

/-- If `L - B = p(A-B) + q(C-B)` with `p, q > 0`, and `K - B = s(L-B) + u(A-B)` with
`s, u > 0`, then `L` lies inside the angle `∠C B K`. -/
lemma insideAngle_CBK_of {A B C K L : Plane}
    (hL : InsideAngle A B C L) (hK : InsideAngle L B A K) :
    InsideAngle C B K L := by
  obtain ⟨p, q, hp, hq, hLd⟩ := hL
  obtain ⟨s, u, hs, hu, hKd⟩ := hK
  have hD : (0:ℝ) < s * p + u := by positivity
  have hKexp : K - B = (s * p + u) • (A - B) + (s * q) • (C - B) := by
    rw [hKd, hLd]; module
  have h1 : p / (s * p + u) * (s * p + u) = p := by field_simp
  have h2 : q * u / (s * p + u) + p / (s * p + u) * (s * q) = q := by
    field_simp
    ring
  have h2' : p / (s * p + u) * (s * q) = q - q * u / (s * p + u) := by linarith
  refine ⟨q * u / (s * p + u), p / (s * p + u), by positivity, by positivity, ?_⟩
  rw [hKexp, hLd, smul_add, smul_smul, smul_smul, h1, h2']
  module

/-- If `K - C = k₁(B-C) + k₂(A-C)` with `k₁, k₂ > 0`, and `L - C = s(A-C) + u(K-C)` with
`s, u > 0`, then `K` lies inside the angle `∠B C L`. -/
lemma insideAngle_BCL_of {A B C K L : Plane}
    (hK : InsideAngle B C A K) (hL : InsideAngle A C K L) :
    InsideAngle B C L K := by
  obtain ⟨k1, k2, hk1, hk2, hKd⟩ := hK
  obtain ⟨s, u, hs, hu, hLd⟩ := hL
  have hE : (0:ℝ) < s + u * k2 := by positivity
  have hLexp : L - C = (u * k1) • (B - C) + (s + u * k2) • (A - C) := by
    rw [hLd, hKd]; module
  have h1 : k2 / (s + u * k2) * (s + u * k2) = k2 := by field_simp
  have h2 : k1 * s / (s + u * k2) + k2 / (s + u * k2) * (u * k1) = k1 := by
    field_simp
  have h2' : k2 / (s + u * k2) * (u * k1) = k1 - k1 * s / (s + u * k2) := by linarith
  refine ⟨k1 * s / (s + u * k2), k2 / (s + u * k2), by positivity, by positivity, ?_⟩
  rw [hLexp, hKd, smul_add, smul_smul, smul_smul, h1, h2']
  module

end Submission.Obl.iso_dist_eq

open Submission.Obl.iso_dist_eq in
theorem Submission.iso_dist_eq : ∀ (A B C K L M N K' L' : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → EuclideanGeometry.angle K B L = EuclideanGeometry.angle L N C → EuclideanGeometry.angle L C K = EuclideanGeometry.angle B M K → EuclideanGeometry.angle C B L < EuclideanGeometry.angle C B K → EuclideanGeometry.angle B C K < EuclideanGeometry.angle B C L → L' = C + (dist B K / dist C L) • (L - C) → K' = B + (dist C L / dist B K) • (K - B) → EuclideanGeometry.angle K B L' = EuclideanGeometry.angle L' N C → EuclideanGeometry.angle L C K' = EuclideanGeometry.angle K' M B → dist B K = dist C L := by
  intro A B C K L M N K' L' hABC hM hN hKtri hLtri hKa hLa h1 h2 h3 hordB hordC hL'def hK'def hL'ang hK'ang
  -- ### Non-collinearity gives linear independence at `B` and at `C`.
  have hlinB : LinearIndependent ℝ ![A - B, C - B] :=
    linearIndependent_vsub_of_not_collinear hABC
  have hlinC : LinearIndependent ℝ ![B - C, A - C] :=
    linearIndependent_vsub_of_not_collinear (A := B) (B := C) (C := A) (triperm hABC)
  -- ### The barycentric data.
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hKval⟩ := hKtri
  obtain ⟨α', β', γ', hα', hβ', hγ', hsum', hLval⟩ := hLtri
  -- `M - B = (A - B)/2`, `N - B = ((A-B)+(C-B))/2`, `N - C = (A-C)/2`.
  have hMB : M - B = (2⁻¹ : ℝ) • (A - B) := by
    rw [hM, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hNC : N - C = (2⁻¹ : ℝ) • (A - C) := by
    rw [hN, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hNB : N - B = (2⁻¹ : ℝ) • (A - B) + (2⁻¹ : ℝ) • (C - B) := by
    rw [hN, midpoint_eq_smul_add, invOf_eq_inv]; module
  -- Rewrite `L` in terms of `A` and `C`.
  have hLval' : L = α' • B + (β' * 2⁻¹) • A + (β' * 2⁻¹ + γ') • C := by
    rw [hLval, hN, midpoint_eq_smul_add, invOf_eq_inv]; module
  have hKval' : K = (α + β * 2⁻¹) • B + (β * 2⁻¹) • A + γ • C := by
    rw [hKval, hM, midpoint_eq_smul_add, invOf_eq_inv]; module
  -- ### Decompositions at `B` and at `C`.
  have hKdecB : K - B = (β * 2⁻¹) • (A - B) + γ • (C - B) := by
    have h := sub_left_of_smul_add hsum hKval
    rw [h, hMB, smul_smul]
  have hsumL : α' + β' * 2⁻¹ + (β' * 2⁻¹ + γ') = 1 := by linarith
  have hsumK2 : (α + β * 2⁻¹) + β * 2⁻¹ + γ = 1 := by linarith
  have hLdecB : L - B = (β' * 2⁻¹) • (A - B) + (β' * 2⁻¹ + γ') • (C - B) :=
    sub_left_of_smul_add hsumL hLval'
  have hKdecC : K - C = (α + β * 2⁻¹) • (B - C) + (β * 2⁻¹) • (A - C) :=
    sub_right_of_smul_add hsumK2 hKval'
  have hLdecC : L - C = α' • (B - C) + (β' * 2⁻¹) • (A - C) :=
    sub_right_of_smul_add hsumL hLval'
  -- ### The four `InsideAngle` facts coming from the triangles.
  have hK_B : InsideAngle A B C K := ⟨β * 2⁻¹, γ, by positivity, hγ, hKdecB⟩
  have hL_B : InsideAngle A B C L :=
    ⟨β' * 2⁻¹, β' * 2⁻¹ + γ', by positivity, by positivity, hLdecB⟩
  have hK_C : InsideAngle B C A K :=
    ⟨α + β * 2⁻¹, β * 2⁻¹, by positivity, by positivity, hKdecC⟩
  have hL_C : InsideAngle B C A L :=
    ⟨α', β' * 2⁻¹, by positivity, by positivity, hLdecC⟩
  -- ### The order identities at `B` and at `C`.
  have hCBK_L : InsideAngle C B K L := insideAngle_CBK_of hL_B hKa
  have hBCL_K : InsideAngle B C L K := insideAngle_BCL_of hK_C hLa
  -- ### Non-degeneracies.
  have hBK : B ≠ K := by
    intro h
    have hz : (β * 2⁻¹) • (A - B) + γ • (C - B) = 0 := by rw [← hKdecB, h, sub_self]
    have hc := (coeff_eq_of_linIndependent hlinB hz).1
    have : 0 < β * 2⁻¹ := by positivity
    linarith
  have hLB : L ≠ B := by
    intro h
    have hz : (β' * 2⁻¹) • (A - B) + (β' * 2⁻¹ + γ') • (C - B) = 0 := by
      rw [← hLdecB, h, sub_self]
    have hc := (coeff_eq_of_linIndependent hlinB hz).1
    have : 0 < β' * 2⁻¹ := by positivity
    linarith
  have hKC : K ≠ C := by
    intro h
    have hz : (α + β * 2⁻¹) • (B - C) + (β * 2⁻¹) • (A - C) = 0 := by
      rw [← hKdecC, h, sub_self]
    have hc := (coeff_eq_of_linIndependent hlinC hz).2
    have : 0 < β * 2⁻¹ := by positivity
    linarith
  have hLC : L ≠ C := by
    intro h
    have hz : α' • (B - C) + (β' * 2⁻¹) • (A - C) = 0 := by rw [← hLdecC, h, sub_self]
    have hc := (coeff_eq_of_linIndependent hlinC hz).1
    linarith [hα']
  have hLN : L ≠ N := by
    intro h
    have hz : (β' * 2⁻¹ - 2⁻¹) • (A - B) + (β' * 2⁻¹ + γ' - 2⁻¹) • (C - B) = 0 := by
      have h1 : L - B = N - B := by rw [h]
      have h2 : (β' * 2⁻¹) • (A - B) + (β' * 2⁻¹ + γ') • (C - B)
          = (2⁻¹ : ℝ) • (A - B) + (2⁻¹ : ℝ) • (C - B) := by rw [← hLdecB, h1, hNB]
      have h3 : (β' * 2⁻¹ - 2⁻¹) • (A - B) + (β' * 2⁻¹ + γ' - 2⁻¹) • (C - B)
          = ((β' * 2⁻¹) • (A - B) + (β' * 2⁻¹ + γ') • (C - B))
            - ((2⁻¹ : ℝ) • (A - B) + (2⁻¹ : ℝ) • (C - B)) := by module
      rw [h3, h2, sub_self]
    have hc := coeff_eq_of_linIndependent hlinB hz
    have h2 := hc.2
    have h1' := hc.1
    linarith [hγ']
  have hKM : K ≠ M := by
    intro h
    have hz : (β * 2⁻¹ - 2⁻¹) • (A - B) + γ • (C - B) = 0 := by
      have h1 : K - B = M - B := by rw [h]
      have h2 : (β * 2⁻¹) • (A - B) + γ • (C - B) = (2⁻¹ : ℝ) • (A - B) := by
        rw [← hKdecB, h1, hMB]
      have h3 : (β * 2⁻¹ - 2⁻¹) • (A - B) + γ • (C - B)
          = ((β * 2⁻¹) • (A - B) + γ • (C - B)) - ((2⁻¹ : ℝ) • (A - B) + (0:ℝ) • (C - B)) := by
        module
      rw [h3, h2]; simp
    have hc := (coeff_eq_of_linIndependent hlinB hz).2
    linarith [hγ]
  -- ### Strict positivity of the distances.
  have hp : 0 < dist B K := dist_pos.mpr hBK
  have hq : 0 < dist C L := dist_pos.mpr (Ne.symm hLC)
  -- ### The two contradictory cases.
  rcases lt_trichotomy (dist B K) (dist C L) with hlt | heq | hgt
  · -- `dist B K < dist C L`: `L'` lies strictly inside the segment `C L`.
    exfalso
    set t : ℝ := dist B K / dist C L with htdef
    have ht : 0 < t := by rw [htdef]; exact div_pos hp hq
    have ht1 : t < 1 := by rw [htdef]; exact (div_lt_one hq).mpr hlt
    have hL'val : L' - B = (1 - t) • (C - B) + t • (L - B) := by
      rw [hL'def, htdef]; module
    have hL'valN : L' - N = (1 - t) • (C - N) + t • (L - N) := by
      rw [hL'def, htdef]; module
    have hCBL_L' : InsideAngle C B L L' := ⟨1 - t, t, by linarith, ht, hL'val⟩
    have hCNL_L' : InsideAngle C N L L' := ⟨1 - t, t, by linarith, ht, hL'valN⟩
    have hCBK_L' : InsideAngle C B K L' := insideAngle_trans hCBK_L hCBL_L'
    -- The splits.
    have s1 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := C) (Y := B) (Z := L) (P := L') hLB hCBL_L'
    have s2 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := C) (Y := B) (Z := K) (P := L') hBK.symm hCBK_L'
    have s3 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := C) (Y := B) (Z := K) (P := L) hBK.symm hCBK_L
    have s4 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := C) (Y := N) (Z := L) (P := L') hLN hCNL_L'
    -- Canonical forms.
    have t1 : ∠ C B L = ∠ C B L' + ∠ L' B L := s1
    have t2 : ∠ C B K = ∠ C B L' + ∠ K B L' := by
      have h := s2
      rwa [EuclideanGeometry.angle_comm L' B K] at h
    have t3 : ∠ C B K = ∠ C B L + ∠ K B L := by
      have h := s3
      rwa [EuclideanGeometry.angle_comm L B K] at h
    have t4 : ∠ L N C = ∠ L' N C + ∠ L' N L := by
      have h := s4
      rw [EuclideanGeometry.angle_comm C N L, EuclideanGeometry.angle_comm C N L'] at h
      exact h
    -- `∠L'BL > 0`.
    have hpos : 0 < ∠ L' B L := by
      have hdet : (β' * 2⁻¹) * (t * (β' * 2⁻¹ + γ') + (1 - t))
          - (β' * 2⁻¹ + γ') * (t * (β' * 2⁻¹)) ≠ 0 := by
        have hA : 0 < β' * 2⁻¹ := by positivity
        have hB : 0 < 1 - t := by linarith
        have heq : (β' * 2⁻¹) * (t * (β' * 2⁻¹ + γ') + (1 - t))
            - (β' * 2⁻¹ + γ') * (t * (β' * 2⁻¹)) = (β' * 2⁻¹) * (1 - t) := by ring
        rw [heq]
        positivity
      have hy : L' - B = (t * (β' * 2⁻¹)) • (A - B)
          + (t * (β' * 2⁻¹ + γ') + (1 - t)) • (C - B) := by
        rw [hL'val, hLdecB]; module
      have := angle_pos_of_coeffs (u := A - B) (v := C - B) hlinB
        (a := β' * 2⁻¹) (b := β' * 2⁻¹ + γ')
        (a' := t * (β' * 2⁻¹)) (b' := t * (β' * 2⁻¹ + γ') + (1 - t))
        hLdecB hy hdet
      simpa [EuclideanGeometry.angle] using this
    have hnn : 0 ≤ ∠ L' N L := InnerProductGeometry.angle_nonneg _ _
    linarith [h2, hL'ang, t1, t2, t3, t4, hpos, hnn]
  · exact heq
  · -- `dist C L < dist B K`: `K'` lies strictly inside the segment `B K`.
    exfalso
    set t : ℝ := dist C L / dist B K with htdef
    have ht : 0 < t := by rw [htdef]; exact div_pos hq hp
    have ht1 : t < 1 := by rw [htdef]; exact (div_lt_one hp).mpr hgt
    have hK'val : K' - C = (1 - t) • (B - C) + t • (K - C) := by
      rw [hK'def, htdef]; module
    have hK'valM : K' - M = (1 - t) • (B - M) + t • (K - M) := by
      rw [hK'def, htdef]; module
    have hBCK_K' : InsideAngle B C K K' := ⟨1 - t, t, by linarith, ht, hK'val⟩
    have hBMK_K' : InsideAngle B M K K' := ⟨1 - t, t, by linarith, ht, hK'valM⟩
    have hBCL_K' : InsideAngle B C L K' := insideAngle_trans hBCL_K hBCK_K'
    have u1 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := B) (Y := C) (Z := K) (P := K') hKC hBCK_K'
    have u2 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := B) (Y := C) (Z := L) (P := K') hLC hBCL_K'
    have u3 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := B) (Y := C) (Z := L) (P := K) hLC hBCL_K
    have u4 := Submission.Obl.sine_rule_L.angle_eq_add_of_insideAngle
      (X := B) (Y := M) (Z := K) (P := K') hKM hBMK_K'
    have v1 : ∠ B C K = ∠ B C K' + ∠ K' C K := u1
    have v2 : ∠ B C L = ∠ B C K' + ∠ L C K' := by
      have h := u2
      rwa [EuclideanGeometry.angle_comm K' C L] at h
    have v3 : ∠ B C L = ∠ B C K + ∠ L C K := by
      have h := u3
      rwa [EuclideanGeometry.angle_comm K C L] at h
    have v4 : ∠ B M K = ∠ K' M B + ∠ K' M K := by
      have h := u4
      rwa [EuclideanGeometry.angle_comm B M K'] at h
    -- `∠K'CK > 0`.
    have hpos : 0 < ∠ K' C K := by
      have hdet : (α + β * 2⁻¹) * (t * (β * 2⁻¹))
          - (β * 2⁻¹) * (t * (α + β * 2⁻¹) + (1 - t)) ≠ 0 := by
        have hA : 0 < β * 2⁻¹ := by positivity
        have hB : 0 < 1 - t := by linarith
        have heq : (α + β * 2⁻¹) * (t * (β * 2⁻¹))
            - (β * 2⁻¹) * (t * (α + β * 2⁻¹) + (1 - t)) = -((β * 2⁻¹) * (1 - t)) := by ring
        rw [heq]
        nlinarith
      have hy : K' - C = (t * (α + β * 2⁻¹) + (1 - t)) • (B - C)
          + (t * (β * 2⁻¹)) • (A - C) := by
        rw [hK'val, hKdecC]; module
      have := angle_pos_of_coeffs (u := B - C) (v := A - C) hlinC
        (a := α + β * 2⁻¹) (b := β * 2⁻¹)
        (a' := t * (α + β * 2⁻¹) + (1 - t)) (b' := t * (β * 2⁻¹))
        hKdecC hy hdet
      simpa [EuclideanGeometry.angle] using this
    have hnn : 0 ≤ ∠ K' M K := InnerProductGeometry.angle_nonneg _ _
    linarith [h3, hK'ang, v1, v2, v3, v4, hpos, hnn]
