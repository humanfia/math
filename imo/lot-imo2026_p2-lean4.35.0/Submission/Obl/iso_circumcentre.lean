import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

/-!
# `Submission.iso_circumcentre`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iso_circumcentre`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iso_circumcentre/`
belong to this obligation.
-/

open EuclideanGeometry
open scoped EuclideanGeometry
open scoped InnerProductSpace

namespace Submission.Obl.iso_circumcentre

/-- If `X` is an affine combination of `A` and `B`, then `A`, `B`, `X` are collinear. -/
lemma collinear_of_affine_combo {A B X : Plane} {a b : ℝ} (hab : a + b = 1)
    (hX : X = a • A + b • B) : Collinear ℝ ({A, B, X} : Set Plane) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨A, B - A, ?_⟩
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨1, ?_⟩
    rw [one_smul]
    exact (vsub_vadd P A).symm
  · refine ⟨b, ?_⟩
    rw [hX]
    have hab' : a = 1 - b := by linarith
    rw [hab', vadd_eq_add, smul_sub]
    module

/-- Expanding `⟪p • u + q • v, p • u + q • v⟫`. -/
lemma inner_self_smul_add (p q : ℝ) (u v : Plane) :
    ⟪p • u + q • v, p • u + q • v⟫_ℝ
      = p ^ 2 * ⟪u, u⟫_ℝ + 2 * p * q * ⟪u, v⟫_ℝ + q ^ 2 * ⟪v, v⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm v u]
  ring

/-- Expanding `⟪p • u + q • v, u⟫`. -/
lemma inner_left_smul_add (p q : ℝ) (u v : Plane) :
    ⟪p • u + q • v, u⟫_ℝ = p * ⟪u, u⟫_ℝ + q * ⟪v, u⟫_ℝ := by
  simp only [inner_add_left, real_inner_smul_left]

/-- Expanding `⟪p • u + q • v, v⟫`. -/
lemma inner_left_smul_add' (p q : ℝ) (u v : Plane) :
    ⟪p • u + q • v, v⟫_ℝ = p * ⟪u, v⟫_ℝ + q * ⟪v, v⟫_ℝ := by
  simp only [inner_add_left, real_inner_smul_left]

/-- Expanding `⟪w, p • u + q • v⟫`. -/
lemma inner_right_smul_add (p q : ℝ) (w u v : Plane) :
    ⟪w, p • u + q • v⟫_ℝ = p * ⟪w, u⟫_ℝ + q * ⟪w, v⟫_ℝ := by
  simp only [inner_add_right, real_inner_smul_right]

/-- Expanding `⟪x - y, -z⟫`. -/
lemma inner_sub_neg (x y z : Plane) : ⟪x - y, -z⟫_ℝ = -⟪x, z⟫_ℝ + ⟪y, z⟫_ℝ := by
  simp only [inner_sub_left, inner_neg_right]
  ring

/-- Expanding `⟪-x, y - z⟫`. -/
lemma inner_neg_sub (x y z : Plane) : ⟪-x, y - z⟫_ℝ = -⟪x, y⟫_ℝ + ⟪x, z⟫_ℝ := by
  simp only [inner_neg_left, inner_sub_right]
  ring

/-- Expanding `⟪x - y, z - w⟫`. -/
lemma inner_sub_sub (x y z w : Plane) :
    ⟪x - y, z - w⟫_ℝ = ⟪x, z⟫_ℝ - ⟪x, w⟫_ℝ - ⟪y, z⟫_ℝ + ⟪y, w⟫_ℝ := by
  simp only [inner_sub_left, inner_sub_right]
  ring

/-- The algebraic core: the two scalar relations force `q = p'` (and `q' = p`). -/
lemma key_algebra {p q p' q' R m : ℝ}
    (hE1 : p * R + q * m = p' * m + q' * R)
    (hE2 : p ^ 2 * R + 2 * p * q * m + q ^ 2 * R = p' ^ 2 * R + 2 * p' * q' * m + q' ^ 2 * R) :
    (q - p') * (q + p') * (R ^ 2 - m ^ 2) = 0 := by
  linear_combination R * hE2 - (R * (p + q') + m * (p' + q)) * hE1

end Submission.Obl.iso_circumcentre

open Submission.Obl.iso_circumcentre

theorem Submission.iso_circumcentre : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B = dist A C → dist B K = dist C L → dist O B = dist O C := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hAB hBK
  have hABne : A ≠ B := ne₁₂_of_not_collinear hABC
  have hACne : A ≠ C := ne₁₃_of_not_collinear hABC
  have hBCne : B ≠ C := ne₂₃_of_not_collinear hABC
  -- ### Step 1: `B - A` and `C - A` are linearly independent.
  have hLI : LinearIndependent ℝ ![(B - A : Plane), (C - A : Plane)] := by
    have hAI : AffineIndependent ℝ ![A, B, C] := affineIndependent_iff_not_collinear_set.mpr hABC
    have hLI0 := (affineIndependent_iff_linearIndependent_vsub ℝ (fun i : Fin 3 => ![A, B, C] i) 0).mp hAI
    let e : Fin 2 → {x : Fin 3 // x ≠ 0} := fun i => ⟨i.succ, by simp⟩
    have he : Function.Injective e := by
      intro i j hij
      have h2 : (e i).val = (e j).val := congrArg Subtype.val hij
      simpa [e] using h2
    have h := hLI0.comp e he
    have hfun : ((fun i : {x : Fin 3 // x ≠ 0} => ![A, B, C] ↑i -ᵥ ![A, B, C] 0) ∘ e)
        = fun i : Fin 2 => ![(B - A : Plane), (C - A : Plane)] i := by
      funext i
      fin_cases i <;> simp [e, Function.comp]
    rw [hfun] at h
    exact h
  -- ### Step 2: barycentric coordinates of `K` and `L`.
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hKrep⟩ := hK
  obtain ⟨α', β', γ', hα', hβ', hγ', hsum', hLrep⟩ := hL
  obtain ⟨p, hp_eq⟩ : ∃ p : ℝ, p = α + β * (1/2) := ⟨_, rfl⟩
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = γ := ⟨_, rfl⟩
  obtain ⟨p', hp'_eq⟩ : ∃ p' : ℝ, p' = α' := ⟨_, rfl⟩
  obtain ⟨q', hq'_eq⟩ : ∃ q' : ℝ, q' = β' * (1/2) + γ' := ⟨_, rfl⟩
  have hp : 0 < p := by rw [hp_eq]; nlinarith only [hα, hβ]
  have hq : 0 < q := by rw [hq_eq]; exact hγ
  have hp' : 0 < p' := by rw [hp'_eq]; exact hα'
  have hq' : 0 < q' := by rw [hq'_eq]; nlinarith only [hβ', hγ']
  have hMA : M - A = (1/2 : ℝ) • (B - A) := by
    rw [hM, midpoint_eq_smul_add, show (⅟2 : ℝ) = 1/2 by norm_num]
    module
  have hNA : N - A = (1/2 : ℝ) • (C - A) := by
    rw [hN, midpoint_eq_smul_add, show (⅟2 : ℝ) = 1/2 by norm_num]
    module
  have hwK : K - A = p • (B - A) + q • (C - A) := by
    have hK' : K - A = α • (B - A) + β • (M - A) + γ • (C - A) := by
      have hA : A = (α + β + γ) • A := by rw [hsum, one_smul]
      rw [hKrep]
      conv_lhs => rw [hA]
      module
    rw [hK', hMA, hp_eq, hq_eq]
    module
  have hwL : L - A = p' • (B - A) + q' • (C - A) := by
    have hL' : L - A = α' • (B - A) + β' • (N - A) + γ' • (C - A) := by
      have hA : A = (α' + β' + γ') • A := by rw [hsum', one_smul]
      rw [hLrep]
      conv_lhs => rw [hA]
      module
    rw [hL', hNA, hp'_eq, hq'_eq]
    module
  -- ### Step 3: `K ≠ B`, `L ≠ C`.
  have hKB : K ≠ B := by
    intro h
    have hB : (B - A : Plane) = p • (B - A) + q • (C - A) := by rw [← hwK, h]
    have hzero : (p - 1) • (B - A) + q • (C - A) = 0 := by
      have h' : (p - 1) • (B - A) + q • (C - A) = (p • (B - A) + q • (C - A)) - (B - A) := by module
      rw [h', ← hB, sub_self]
    have hc := (LinearIndependent.pair_iff.mp hLI) (p - 1) q hzero
    linarith [hc.2, hq]
  have hLC : L ≠ C := by
    intro h
    have hC : (C - A : Plane) = p' • (B - A) + q' • (C - A) := by rw [← hwL, h]
    have hzero : p' • (B - A) + (q' - 1) • (C - A) = 0 := by
      have h' : p' • (B - A) + (q' - 1) • (C - A) = (p' • (B - A) + q' • (C - A)) - (C - A) := by module
      rw [h', ← hC, sub_self]
    have hc := (LinearIndependent.pair_iff.mp hLI) p' (q' - 1) hzero
    linarith [hc.1, hp']
  -- ### Step 4: abbreviations and inner-product identities.
  obtain ⟨u, hu⟩ : ∃ u : Plane, u = B - A := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Plane, v = C - A := ⟨_, rfl⟩
  have hwKu : K - A = p • u + q • v := by rw [hu, hv]; exact hwK
  have hwLv : L - A = p' • u + q' • v := by rw [hu, hv]; exact hwL
  have hnorm : ‖u‖ = ‖v‖ := by
    rw [hu, hv, ← dist_eq_norm B A, ← dist_eq_norm C A, dist_comm B A, dist_comm C A]
    exact hAB
  have hvv : ⟪v, v⟫_ℝ = ⟪u, u⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hnorm]
  have hcos : Real.cos (InnerProductGeometry.angle (K - B) (A - B)) =
      Real.cos (InnerProductGeometry.angle (A - C) (L - C)) := by
    have h := congrArg Real.cos h1
    simpa only [EuclideanGeometry.angle, vsub_eq_sub] using h
  have hfrac : ⟪(K - B : Plane), (A - B : Plane)⟫_ℝ / (‖K - B‖ * ‖A - B‖) =
      ⟪(A - C : Plane), (L - C : Plane)⟫_ℝ / (‖A - C‖ * ‖L - C‖) := by
    rw [← InnerProductGeometry.cos_angle, ← InnerProductGeometry.cos_angle]
    exact hcos
  have hden : ‖(K - B : Plane)‖ * ‖(A - B : Plane)‖ = ‖(A - C : Plane)‖ * ‖(L - C : Plane)‖ := by
    rw [← dist_eq_norm K B, ← dist_eq_norm A B, ← dist_eq_norm A C, ← dist_eq_norm L C,
      dist_comm K B, dist_comm L C, hAB, hBK]
    ring
  have hnum : ⟪(K - B : Plane), (A - B : Plane)⟫_ℝ = ⟪(A - C : Plane), (L - C : Plane)⟫_ℝ := by
    have hd : ‖(A - C : Plane)‖ * ‖(L - C : Plane)‖ ≠ 0 := by
      have h1 : ‖(A - C : Plane)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        exact sub_ne_zero.mpr hACne
      have h2 : ‖(L - C : Plane)‖ ≠ 0 := by
        rw [norm_ne_zero_iff]
        exact sub_ne_zero.mpr hLC
      exact mul_ne_zero h1 h2
    rw [hden, div_eq_div_iff hd hd] at hfrac
    exact (mul_right_cancel₀ hd) hfrac
  -- ### Step 5: the two scalar equations.
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ⟪u, u⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⟪u, v⟫_ℝ := ⟨_, rfl⟩
  have hRv : ⟪v, v⟫_ℝ = R := by rw [hvv, ← hR]
  have hRpos : 0 < R := by
    rw [hR, real_inner_self_eq_norm_sq]
    have hu0 : u ≠ 0 := by rw [hu]; exact sub_ne_zero.mpr hABne.symm
    exact pow_pos (norm_pos_iff.mpr hu0) 2
  have hmv : ⟪v, u⟫_ℝ = m := by rw [real_inner_comm u v, ← hm]
  have hinnerK : ⟪K - A, u⟫_ℝ = p * R + q * m := by
    rw [hwKu, inner_left_smul_add, ← hR, hmv]
  have hinnerL : ⟪L - A, v⟫_ℝ = p' * m + q' * R := by
    rw [hwLv, inner_left_smul_add', ← hm, hRv]
  have hinnerKK : ⟪K - A, K - A⟫_ℝ = p ^ 2 * R + 2 * p * q * m + q ^ 2 * R := by
    rw [hwKu, inner_self_smul_add, ← hR, ← hm, hRv]
  have hinnerLL : ⟪L - A, L - A⟫_ℝ = p' ^ 2 * R + 2 * p' * q' * m + q' ^ 2 * R := by
    rw [hwLv, inner_self_smul_add, ← hR, ← hm, hRv]
  have hnum' : ⟪(K - A) - u, -u⟫_ℝ = ⟪-v, (L - A) - v⟫_ℝ := by
    have e1 : (K - A) - u = (K - B : Plane) := by rw [hu]; abel
    have e2 : -u = (A - B : Plane) := by rw [hu]; abel
    have e3 : -v = (A - C : Plane) := by rw [hv]; abel
    have e4 : (L - A) - v = (L - C : Plane) := by rw [hv]; abel
    rw [e1, e2, e3, e4]
    exact hnum
  have hE1 : p * R + q * m = p' * m + q' * R := by
    have h1 : -⟪K - A, u⟫_ℝ + ⟪u, u⟫_ℝ = -⟪L - A, v⟫_ℝ + ⟪v, v⟫_ℝ := by
      have h := hnum'
      rw [inner_sub_neg, inner_neg_sub, real_inner_comm (L - A) v] at h
      linarith
    rw [hinnerK, hinnerL, ← hR, hRv] at h1
    linarith
  have hdist : ‖(K - B : Plane)‖ = ‖(L - C : Plane)‖ := by
    rw [← dist_eq_norm K B, ← dist_eq_norm L C, dist_comm K B, dist_comm L C]
    exact hBK
  have hsq2 : ⟪(K - A) - u, (K - A) - u⟫_ℝ = ⟪(L - A) - v, (L - A) - v⟫_ℝ := by
    have e1 : (K - A) - u = (K - B : Plane) := by rw [hu]; abel
    have e2 : (L - A) - v = (L - C : Plane) := by rw [hv]; abel
    have h' : ‖(K - A) - u‖ = ‖(L - A) - v‖ := by rw [e1, e2]; exact hdist
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h']
  have hE2 : p ^ 2 * R + 2 * p * q * m + q ^ 2 * R
      = p' ^ 2 * R + 2 * p' * q' * m + q' ^ 2 * R := by
    have hl : ⟪(K - A) - u, (K - A) - u⟫_ℝ
        = ⟪K - A, K - A⟫_ℝ - ⟪K - A, u⟫_ℝ - ⟪K - A, u⟫_ℝ + ⟪u, u⟫_ℝ := by
      rw [inner_sub_sub, real_inner_comm (K - A) u]
    have hr : ⟪(L - A) - v, (L - A) - v⟫_ℝ
        = ⟪L - A, L - A⟫_ℝ - ⟪L - A, v⟫_ℝ - ⟪L - A, v⟫_ℝ + ⟪v, v⟫_ℝ := by
      rw [inner_sub_sub, real_inner_comm (L - A) v]
    have h := hsq2
    rw [hl, hr, hinnerKK, hinnerLL, hinnerK, hinnerL, ← hR, hRv] at h
    linarith
  -- ### Step 6: the algebraic core.
  have hdet : R ^ 2 - m ^ 2 ≠ 0 := by
    intro hzero
    have h4 : ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 = 0 := by
      have h1 : ‖u - v‖ ^ 2 = 2 * (R - m) := by
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
          ← hR, hRv, ← hm]
        ring
      have h2 : ‖u + v‖ ^ 2 = 2 * (R + m) := by
        rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v,
          ← hR, hRv, ← hm]
        ring
      rw [h1, h2]
      linear_combination 4 * hzero
    have hfac : ‖u - v‖ = 0 ∨ ‖u + v‖ = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · left; exact sq_eq_zero_iff.mp h
      · right; exact sq_eq_zero_iff.mp h
    rcases hfac with h | h
    · have huv : u = v := by
        have h' : u - v = 0 := by simpa using h
        exact sub_eq_zero.mp h'
      have hBC : B = C := by
        have h1 : (B - A : Plane) = C - A := by rw [← hu, ← hv]; exact huv
        have h2 : B - A + A = (C - A) + A := by rw [h1]
        simpa using h2
      exact hABC (by simpa [hBC] using collinear_pair (k := ℝ) A B)
    · have huv : u = -v := by
        have h' : u + v = 0 := by simpa using h
        rw [eq_neg_iff_add_eq_zero]
        exact h'
      have hC : C = (2 : ℝ) • A + (-1 : ℝ) • B := by
        have h1 : (B - A : Plane) = -(C - A) := by rw [← hu, ← hv]; exact huv
        have h2 : (C - A : Plane) = -(B - A) := by rw [h1, neg_neg]
        have h3 : C = (C - A) + A := by abel
        rw [h3, h2]
        module
      exact hABC (by
        simpa using Submission.Obl.iso_circumcentre.collinear_of_affine_combo
          (A := A) (B := B) (X := C) (a := 2) (b := -1) (by norm_num) hC)
  have hkey : (q - p') * (q + p') * (R ^ 2 - m ^ 2) = 0 :=
    Submission.Obl.iso_circumcentre.key_algebra hE1 hE2
  have hqp' : q = p' := by
    have hsum2 : q + p' ≠ 0 := by positivity
    rcases mul_eq_zero.mp hkey with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact absurd h hsum2
    · exact absurd h hdet
  have hq'p : q' = p := by
    have h := hE1
    rw [hqp'] at h
    exact mul_left_cancel₀ hRpos.ne' (by linarith)
  -- ### Step 7: `K ≠ L`, hence `p ≠ q`.
  have hKL : K ≠ L := by
    intro hKLeq
    obtain ⟨s, t, hs, ht, hst⟩ := hKa
    rw [← hKLeq] at hst
    have hABsub : (A - B : Plane) ≠ 0 := sub_ne_zero.mpr hABne
    have htne : t • (A - B) ≠ 0 := smul_ne_zero ht.ne' hABsub
    have h1 : t • (A - B) = (1 - s) • (K - B) := by
      have e : t • (A - B) = (s • (K - B) + t • (A - B)) - s • (K - B) := by module
      rw [← hst] at e
      rw [e]
      module
    have h1s : (1 - s) ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      exact htne h1
    have hKmB : (K - B : Plane) = (t / (1 - s)) • (A - B) := by
      have h2 : (1 - s) • (K - B) = t • (A - B) := h1.symm
      calc K - B = ((1 - s)⁻¹ * (1 - s)) • (K - B) := by rw [inv_mul_cancel₀ h1s, one_smul]
        _ = (1 - s)⁻¹ • ((1 - s) • (K - B)) := by rw [smul_smul]
        _ = (1 - s)⁻¹ • (t • (A - B)) := by rw [h2]
        _ = ((1 - s)⁻¹ * t) • (A - B) := by rw [smul_smul]
        _ = (t / (1 - s)) • (A - B) := by rw [div_eq_inv_mul, mul_comm]
    have hLIuv : LinearIndependent ℝ ![(u : Plane), (v : Plane)] := by
      rw [hu, hv]
      exact hLI
    have hKB' : (K - B : Plane) = (p - 1) • u + q • v := by
      have e : K - B = (K - A) - u := by rw [hu]; abel
      rw [e, hwKu]
      module
    have hAu : (A - B : Plane) = -u := by rw [hu]; abel
    have hq0 : q = 0 := by
      have hzero : (p - 1 + t / (1 - s)) • u + q • v = 0 := by
        have h' : (p - 1 + t / (1 - s)) • u + q • v
            = ((p - 1) • u + q • v) + (t / (1 - s)) • u := by module
        have h3 : (p - 1) • u + q • v = -((t / (1 - s)) • u) := by
          rw [hKB'] at hKmB
          rw [hAu, smul_neg] at hKmB
          exact hKmB
        rw [h', h3, neg_add_cancel]
      exact ((LinearIndependent.pair_iff.mp hLIuv) (p - 1 + t / (1 - s)) q hzero).2
    linarith [hq0, hq]
  have hpq : p ≠ q := by
    intro hpq
    apply hKL
    have h : K - A = L - A := by rw [hwKu, hwLv, hpq, hq'p, ← hqp', hpq]
    have h2 : K - A + A = (L - A) + A := by rw [h]
    simpa using h2
  -- ### Step 8: the circumcentre is fixed by the reflection: `⟪O - A, u - v⟫ = 0`.
  have hOK : dist O A = dist O K := hO.1
  have hOL : dist O A = dist O L := hO.2
  have hoK : 2 * ⟪O - A, K - A⟫_ℝ = ⟪K - A, K - A⟫_ℝ := by
    have h : ‖(O - A : Plane)‖ = ‖(O - A) - (K - A)‖ := by
      rw [dist_eq_norm, dist_eq_norm] at hOK
      have e : (O - K : Plane) = (O - A) - (K - A) := by abel
      rw [e] at hOK
      exact hOK
    have h2 : ⟪(O - A : Plane), (O - A)⟫_ℝ = ⟪(O - A) - (K - A), (O - A) - (K - A)⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h]
    have hr : ⟪(O - A) - (K - A), (O - A) - (K - A)⟫_ℝ
        = ⟪O - A, O - A⟫_ℝ - ⟪O - A, K - A⟫_ℝ - ⟪O - A, K - A⟫_ℝ + ⟪K - A, K - A⟫_ℝ := by
      rw [inner_sub_sub, ← real_inner_comm (K - A) (O - A)]
    rw [hr] at h2
    linarith
  have hoL : 2 * ⟪O - A, L - A⟫_ℝ = ⟪L - A, L - A⟫_ℝ := by
    have h : ‖(O - A : Plane)‖ = ‖(O - A) - (L - A)‖ := by
      rw [dist_eq_norm, dist_eq_norm] at hOL
      have e : (O - L : Plane) = (O - A) - (L - A) := by abel
      rw [e] at hOL
      exact hOL
    have h2 : ⟪(O - A : Plane), (O - A)⟫_ℝ = ⟪(O - A) - (L - A), (O - A) - (L - A)⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h]
    have hr : ⟪(O - A) - (L - A), (O - A) - (L - A)⟫_ℝ
        = ⟪O - A, O - A⟫_ℝ - ⟪O - A, L - A⟫_ℝ - ⟪O - A, L - A⟫_ℝ + ⟪L - A, L - A⟫_ℝ := by
      rw [inner_sub_sub, ← real_inner_comm (L - A) (O - A)]
    rw [hr] at h2
    linarith
  have hAKAL : ⟪K - A, K - A⟫_ℝ = ⟪L - A, L - A⟫_ℝ := by
    rw [hinnerKK, hinnerLL]
    linarith [hE2]
  have horth : ⟪O - A, u - v⟫_ℝ = 0 := by
    have h1 : ⟪O - A, K - A⟫_ℝ = ⟪O - A, L - A⟫_ℝ := by linarith [hoK, hoL, hAKAL]
    have h2 : ⟪O - A, (K - A) - (L - A)⟫_ℝ = 0 := by
      rw [inner_sub_right]
      linarith
    have h3 : (K - A) - (L - A) = (p - q) • (u - v) := by
      rw [hwKu, hwLv, hqp', hq'p]
      module
    rw [h3, real_inner_smul_right] at h2
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hpq)
  -- ### Step 9: conclude `dist O B = dist O C`.
  have huveq : ⟪O - A, u⟫_ℝ = ⟪O - A, v⟫_ℝ := by
    have := horth
    rw [inner_sub_right] at this
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  have e1 : (O - B : Plane) = (O - A) - u := by rw [hu]; abel
  have e2 : (O - C : Plane) = (O - A) - v := by rw [hv]; abel
  rw [e1, e2]
  have hsq : ‖(O - A) - u‖ ^ 2 = ‖(O - A) - v‖ ^ 2 := by
    have hl : ⟪(O - A) - u, (O - A) - u⟫_ℝ
        = ⟪O - A, O - A⟫_ℝ - ⟪O - A, u⟫_ℝ - ⟪O - A, u⟫_ℝ + ⟪u, u⟫_ℝ := by
      rw [inner_sub_sub, real_inner_comm (O - A) u]
    have hr : ⟪(O - A) - v, (O - A) - v⟫_ℝ
        = ⟪O - A, O - A⟫_ℝ - ⟪O - A, v⟫_ℝ - ⟪O - A, v⟫_ℝ + ⟪v, v⟫_ℝ := by
      rw [inner_sub_sub, real_inner_comm (O - A) v]
    rw [← real_inner_self_eq_norm_sq ((O - A) - u), ← real_inner_self_eq_norm_sq ((O - A) - v),
      hl, hr, huveq, ← hR, hRv]
  have h1 : (0:ℝ) ≤ ‖(O - A) - u‖ := norm_nonneg _
  have h2 : (0:ℝ) ≤ ‖(O - A) - v‖ := norm_nonneg _
  nlinarith only [hsq, h1, h2]
