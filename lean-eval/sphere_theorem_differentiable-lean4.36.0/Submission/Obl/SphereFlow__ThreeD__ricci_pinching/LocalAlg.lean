import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Bochner
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Evolution
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Algebra
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.LinAlg

/-!
# The three maximum-principle computations at a point, algebraically

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space, `i : Fin 3`) and `dt`
(time); `g` is a symmetric matrix over `R` with two-sided symmetric inverse `P`, evolving by the
Ricci flow `dt g = -(Ric + Ricᵀ)`. `φ : R →ₐ[ℝ] ℝ` is the evaluation at a point, where `P` is
positive definite. (In the application `R` is the algebra of smooth functions on an open set of
`ℝ × E`, see `LocCalc`.)

* `local_scal_min`: at a spatial minimum of `S` (`Δ S ≥ 0`), `dt S ≥ 0`.
* `local_cone_min`: the barrier computation for the cone `Ric - ε S g ≥ 0`: at a point where
  the minimal eigenvalue `u₀ < 0` of `Ric - ε S g` (with respect to `g`) is attained by the unit
  vector `c`, and given a test field `V` with `V = c`, `∇V = 0`, `ΔV = 0` there and with
  `Δ ((Ric - εSg)(V,V) - u₀ g(V,V)) ≥ 0` there, the time derivative of the Rayleigh quotient
  `(Ric - εSg)(c,c) / g(c,c)` exceeds `κ u₀` for every `κ > |S| + 2 |u₀|`.
* `local_pinch_max`: at a spatial maximum (`∇F = 0`, `ΔF ≤ 0`) of Hamilton's function
  `F = (|Ric|² - S²/3) S^(-(2-δ))`, under the pinching `Ric ≥ ε S g`, `δ ≤ ε²`, `dt F ≤ 0`.
-/

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- The tensor `Ric - ε S g`. -/
noncomputable def coneT {n : ℕ} (d : Fin n → R → R) (g P : Fin n → Fin n → R) (ε : ℝ)
    (j k : Fin n) : R :=
  ricci d g P j k - ε • (scal d g P * g j k)

/-- Hamilton's pinching function `(|Ric|² - S²/3) w` (in the application `w = S^(-(2-δ))`). -/
noncomputable def pinchF {n : ℕ} (d : Fin n → R → R) (g P : Fin n → Fin n → R) (w : R) : R :=
  (ricSq d g P - (1 / 3 : ℝ) • scal d g P ^ 2) * w

/-! ### Pointwise real helpers -/

private theorem localAlg_posDef_of_inv (G Pm : Fin 3 → Fin 3 → ℝ) (hPm : (Matrix.of Pm).PosDef)
    (hGP : ∀ i k, ∑ j, G i j * Pm j k = if i = k then 1 else 0) : (Matrix.of G).PosDef := by
  have h : Matrix.of G * Matrix.of Pm = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    exact hGP i k
  have := Matrix.inv_eq_left_inv h
  rw [← this]
  exact hPm.inv

private theorem localAlg_rmOf_three (G Pm A : Fin 3 → Fin 3 → ℝ)
    (Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hGs : ∀ i j, G i j = G j i) (hGpd : (Matrix.of G).PosDef) (hPs : ∀ i j, Pm i j = Pm j i)
    (hA : ∀ i j, A i j = A j i)
    (hGP : ∀ i k, ∑ j, G i j * Pm j k = if i = k then 1 else 0)
    (h1 : ∀ i j k l, Rm j i k l = -Rm i j k l) (h2 : ∀ i j k l, Rm i j l k = -Rm i j k l)
    (hB : ∀ i j k l, Rm i j k l + Rm j k i l + Rm k i j l = 0)
    (hric : ∀ j k, ricOf Pm Rm j k = A j k) (j k : Fin 3) :
    rmOf Pm Rm A j k = sqOf Pm A * G j k + 3 / 2 * trOf Pm A * A j k - 2 * mulOf Pm A A j k
      - trOf Pm A ^ 2 / 2 * G j k := by
  have hric' : ricOf Pm Rm = A := funext fun j => funext fun k => hric j k
  apply rmOf_kn G Pm A Rm hGs hPs hA hGP
  intro a j k p
  rw [rm_eq_kn G Pm Rm hGs hGpd hPs hGP h1 h2 hB a j k p, hric']

private theorem localAlg_mulOf_G {n : ℕ} (G Pm : Fin n → Fin n → ℝ)
    (hGP : ∀ i k, ∑ j, G i j * Pm j k = if i = k then 1 else 0) (j k : Fin n) :
    mulOf Pm G G j k = G j k := by
  unfold mulOf
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, hGP]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem localAlg_quadF_mulOf (Pm A B : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    quadF (mulOf Pm A B) c c =
      ∑ a, ∑ b, Pm a b * (∑ j, A j a * c j) * (∑ k, B b k * c k) := by
  simp only [quadF, mulOf, Fin.sum_univ_three]
  ring

private theorem localAlg_sum_up_G {n : ℕ} (G Pm A : Fin n → Fin n → ℝ) (hGs : ∀ i j, G i j = G j i)
    (hPs : ∀ i j, Pm i j = Pm j i)
    (hPG : ∀ i k, ∑ j, Pm i j * G j k = if i = k then 1 else 0) :
    ∑ j, ∑ k, upOf Pm A j k * G j k = trOf Pm A := by
  unfold upOf trOf
  calc ∑ j, ∑ k, (∑ i, ∑ l, Pm j i * A i l * Pm l k) * G j k
      = ∑ j, ∑ k, ∑ i, ∑ l, Pm j i * A i l * (Pm l k * G k j) := by
        simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hGs j k]; ring
    _ = ∑ j, ∑ i, ∑ l, ∑ k, Pm j i * A i l * (Pm l k * G k j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ l, Pm j i * A i l * (if l = j then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun l _ => ?_
        rw [← hPG l j, Finset.mul_sum]
    _ = ∑ j, ∑ i, Pm j i * A i j := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ i, ∑ j, Pm i j * A i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hPs j i]

private theorem localAlg_sum_up_A (Pm A : Fin 3 → Fin 3 → ℝ) (hPs : ∀ i j, Pm i j = Pm j i)
    (hAs : ∀ i j, A i j = A j i) :
    ∑ j, ∑ k, upOf Pm A j k * A j k = sqOf Pm A := by
  simp only [upOf, sqOf, Fin.sum_univ_three, hPs 1 0, hPs 2 0, hPs 2 1, hAs 1 0, hAs 2 0,
    hAs 2 1]
  ring

/-- The eigenvector relation from the minimality of `u₀`. -/
private theorem localAlg_eig_of_min (G Mφ A : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u₀ ε Sv : ℝ)
    (hGs : ∀ i j, G i j = G j i) (hAs : ∀ i j, A i j = A j i)
    (hM : ∀ j k, Mφ j k = A j k - ε * (Sv * G j k))
    (hc : quadF G c c = 1) (hmin : ∀ v, u₀ * quadF G v v ≤ quadF Mφ v v)
    (hu₀c : quadF Mφ c c = u₀) (k : Fin 3) :
    ∑ j, A j k * c j = (ε * Sv + u₀) * ∑ j, G j k * c j := by
  have hT : ∀ i j, Mφ i j - u₀ * G i j = Mφ j i - u₀ * G j i := by
    intro i j; rw [hM, hM, hAs i j, hGs i j]
  have e : ∀ v, quadF (fun i j => Mφ i j - u₀ * G i j) v v = quadF Mφ v v - u₀ * quadF G v v := by
    intro v; simp only [quadF, Fin.sum_univ_three]; ring
  have hnn : ∀ v, 0 ≤ quadF (fun i j => Mφ i j - u₀ * G i j) v v := by
    intro v; rw [e]; linarith [hmin v]
  have hz : quadF (fun i j => Mφ i j - u₀ * G i j) c c = 0 := by
    rw [e, hu₀c, hc]; ring
  have h := eigen_of_min (fun i j => Mφ i j - u₀ * G i j) hT hnn c hz k
  simp only [Fin.sum_univ_three, hM] at h ⊢
  linear_combination h

/-- Consequences of the eigenvector relation. -/
private theorem localAlg_eig_quad (G Pm A : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (lam : ℝ)
    (hGs : ∀ i j, G i j = G j i) (hAs : ∀ i j, A i j = A j i)
    (hGP : ∀ i k, ∑ j, G i j * Pm j k = if i = k then 1 else 0) (hc : quadF G c c = 1)
    (heig : ∀ k, ∑ j, A j k * c j = lam * ∑ j, G j k * c j) :
    quadF A c c = lam ∧ quadF (mulOf Pm A A) c c = lam ^ 2 := by
  constructor
  · have hc' := hc
    have heig' := heig
    simp only [quadF, Fin.sum_univ_three] at hc' ⊢
    simp only [Fin.sum_univ_three] at heig'
    linear_combination c 0 * heig' 0 + c 1 * heig' 1 + c 2 * heig' 2 + lam * hc'
  · have hx' : ∀ b, ∑ k, A b k * c k = lam * ∑ k, G b k * c k := by
      intro b
      have e1 : ∑ k, A b k * c k = ∑ k, A k b * c k :=
        Finset.sum_congr rfl fun k _ => by rw [hAs b k]
      have e2 : ∑ k, G b k * c k = ∑ k, G k b * c k :=
        Finset.sum_congr rfl fun k _ => by rw [hGs b k]
      rw [e1, e2]; exact heig b
    have h1 : ∑ a, ∑ b, Pm a b * (∑ j, G j a * c j) * (∑ k, G b k * c k) = 1 := by
      rw [← localAlg_quadF_mulOf, show mulOf Pm G G = G from
        funext fun j => funext fun k => localAlg_mulOf_G G Pm hGP j k]
      exact hc
    rw [localAlg_quadF_mulOf]
    simp only [heig, hx']
    have e3 : ∀ a b, Pm a b * (lam * ∑ j, G j a * c j) * (lam * ∑ k, G b k * c k) =
        lam ^ 2 * (Pm a b * (∑ j, G j a * c j) * (∑ k, G b k * c k)) := by
      intro a b; ring
    simp only [e3, ← Finset.mul_sum, h1, mul_one]

private theorem localAlg_cone_real (G A L Rr M2 Dg DM : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ)
    (Sv Qv LS ε u₀ κ lam : ℝ)
    (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hu₀ : u₀ < 0) (hκ : |Sv| + 2 * |u₀| < κ)
    (hc : quadF G c c = 1) (hlam : lam = ε * Sv + u₀)
    (hqA : quadF A c c = lam) (hqM2 : quadF M2 c c = lam ^ 2)
    (hQ : lam ^ 2 + (Sv - lam) ^ 2 / 2 ≤ Qv)
    (hRr : ∀ j k, Rr j k = Qv * G j k + 3 / 2 * Sv * A j k - 2 * M2 j k - Sv ^ 2 / 2 * G j k)
    (hDg : ∀ j k, Dg j k = -(A j k + A k j))
    (hDM : ∀ j k, DM j k = L j k + Rr j k + Rr k j - 2 * M2 j k
      - ε * (Sv * Dg j k + G j k * (LS + 2 * Qv)))
    (hL : 0 ≤ quadF L c c - ε * LS * quadF G c c) :
    κ * u₀ < quadF DM c c - u₀ * quadF Dg c c := by
  have e1 : quadF DM c c = quadF L c c + 2 * quadF Rr c c - 2 * quadF M2 c c
      - ε * Sv * quadF Dg c c - ε * (LS + 2 * Qv) * quadF G c c := by
    simp only [quadF, Fin.sum_univ_three, hDM]; ring
  have e2 : quadF Rr c c = Qv * quadF G c c + 3 / 2 * Sv * quadF A c c - 2 * quadF M2 c c
      - Sv ^ 2 / 2 * quadF G c c := by
    simp only [quadF, Fin.sum_univ_three, hRr]; ring
  have e3 : quadF Dg c c = -2 * quadF A c c := by
    simp only [quadF, Fin.sum_univ_three, hDg]; ring
  have hr := reaction_null Sv Qv lam ε u₀ κ hε hε3 hu₀ hκ hlam hQ
  rw [e1, e2, e3, hc, hqA, hqM2]
  rw [hc] at hL
  have key : quadF L c c + 2 * (Qv * 1 + 3 / 2 * Sv * lam - 2 * lam ^ 2 - Sv ^ 2 / 2 * 1)
      - 2 * lam ^ 2 - ε * Sv * (-2 * lam) - ε * (LS + 2 * Qv) * 1 - u₀ * (-2 * lam)
      = (quadF L c c - ε * LS * 1)
        + (2 * Qv + 3 * Sv * lam - 4 * lam ^ 2 - Sv ^ 2 - 2 * ε * Qv)
        + 2 * lam * (ε * Sv + u₀ - lam) := by ring
  rw [key, ← hlam, sub_self, mul_zero, add_zero]
  linarith

/-! ### Abstract helpers -/

private theorem localAlg_map_inv {R : Type*} [CommRing R] [Algebra ℝ R] (φ : R →ₐ[ℝ] ℝ)
    (g P : Fin 3 → Fin 3 → R) (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
    (i k : Fin 3) : ∑ j, φ (g i j) * φ (P j k) = if i = k then 1 else 0 := by
  have h := congrArg φ (hgP i k)
  simp only [map_sum, map_mul] at h
  rw [h]
  split_ifs
  · exact map_one φ
  · exact map_zero φ

private theorem localAlg_cov2_symm {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}
    (d : Fin n → R → R) (g P T : Fin n → Fin n → R) (hT : ∀ i j, T i j = T j i) (a i j : Fin n) :
    cov2 d g P T a i j = cov2 d g P T a j i := by
  unfold cov2
  rw [hT i j]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hT m j, hT i m]
  ring

private theorem localAlg_pinch_real
    (wv sv Sv Qv Nv LS LQ DS DQ DN Dw LN Lw K RR gS C3 δ ε X Y DtF LapF : ℝ)
    (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hδ : 0 < δ) (hδε : δ ≤ ε ^ 2)
    (hw : 0 < wv) (hS : 0 < Sv) (hsS : sv * Sv = 1)
    (hNv : Nv = Qv - 1 / 3 * Sv ^ 2) (hN : 0 ≤ Nv) (hgS : 0 ≤ gS)
    (hDtF : DtF = Nv * Dw + wv * DN)
    (hDw : Dw = -(2 - δ) * (wv * sv * DS))
    (hDN : DN = DQ - 1 / 3 * (Sv * DS + Sv * DS))
    (hDS : DS = LS + 2 * Qv)
    (hDQ : DQ = LQ - 2 * K + 4 * RR)
    (hLapF : LapF = Nv * Lw + wv * LN + 2 * X)
    (hLw : Lw = -(2 - δ) * (wv * sv * LS) + -(2 - δ) * (-(2 - δ) - 1) * (wv * sv * sv * gS))
    (hLN : LN = LQ + -(1 / 3) * (Sv * LS + Sv * LS + 2 * gS))
    (hX : X = -((2 - δ) ^ 2 * Nv * wv * sv ^ 2) * gS)
    (hY : Y = ((2 - δ) * Nv * sv + 2 / 3 * Sv) * gS)
    (hgrad : Sv * Y ≤ Sv ^ 2 * K + Qv * gS)
    (hRR : RR = 5 / 2 * Sv * Qv - 2 * C3 - Sv ^ 3 / 2)
    (hreact : Sv * (10 * Sv * Qv - 8 * C3 - 2 * Sv ^ 3 - 4 / 3 * Sv * Qv)
      - 2 * (2 - δ) * (Qv - Sv ^ 2 / 3) * Qv ≤ 0)
    (hLap : LapF ≤ 0) : DtF ≤ 0 := by
  have hsv : 0 < sv := pos_of_mul_pos_left (by rw [hsS]; exact one_pos) hS.le
  have hδ1 : δ < 1 := by
    have h := pow_le_pow_left₀ hε.le hε3 2
    norm_num at h
    linarith
  have hK : (1 - δ) * Nv * sv ^ 2 * gS + gS / 3 ≤ K := by
    have h1 : sv ^ 2 * (Sv * Y) ≤ sv ^ 2 * (Sv ^ 2 * K + Qv * gS) :=
      mul_le_mul_of_nonneg_left hgrad (sq_nonneg sv)
    have e1 : sv ^ 2 * (Sv * Y) = (2 - δ) * Nv * sv ^ 2 * gS + 2 / 3 * gS := by
      rw [hY]
      linear_combination ((2 - δ) * Nv * sv ^ 2 * gS + 2 / 3 * gS * (sv * Sv + 1)) * hsS
    have e2 : sv ^ 2 * (Sv ^ 2 * K + Qv * gS) = K + Nv * sv ^ 2 * gS + gS / 3 := by
      linear_combination (sv * Sv + 1) * (K + gS / 3) * hsS - sv ^ 2 * gS * hNv
    linarith
  have hprod : 0 ≤ δ * (1 - δ) * (Nv * sv ^ 2 * gS) :=
    mul_nonneg (mul_nonneg hδ.le (by linarith)) (mul_nonneg (mul_nonneg hN (sq_nonneg sv)) hgS)
  have hT1 : -2 * K + 2 / 3 * gS + (2 - δ) * (1 - δ) * Nv * sv ^ 2 * gS ≤ 0 := by
    linarith
  have hT2 : 4 * RR - 4 / 3 * Sv * Qv - 2 * (2 - δ) * Nv * sv * Qv =
      sv * (Sv * (10 * Sv * Qv - 8 * C3 - 2 * Sv ^ 3 - 4 / 3 * Sv * Qv)
        - 2 * (2 - δ) * (Qv - Sv ^ 2 / 3) * Qv) := by
    linear_combination 4 * hRR - (10 * Sv * Qv - 8 * C3 - 2 * Sv ^ 3 - 4 / 3 * Sv * Qv) * hsS
      - 2 * (2 - δ) * sv * Qv * hNv
  have h1 : wv * (-2 * K + 2 / 3 * gS + (2 - δ) * (1 - δ) * Nv * sv ^ 2 * gS) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hw.le hT1
  have h2 : wv * (4 * RR - 4 / 3 * Sv * Qv - 2 * (2 - δ) * Nv * sv * Qv) ≤ 0 := by
    rw [hT2]
    exact mul_nonpos_of_nonneg_of_nonpos hw.le (mul_nonpos_of_nonneg_of_nonpos hsv.le hreact)
  have key : DtF - LapF = wv * (-2 * K + 2 / 3 * gS + (2 - δ) * (1 - δ) * Nv * sv ^ 2 * gS)
      + wv * (4 * RR - 4 / 3 * Sv * Qv - 2 * (2 - δ) * Nv * sv * Qv) := by
    subst hDtF hLapF hDw hDN hDS hDQ hLw hLN hX
    ring
  linarith

section Local

variable (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
  (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
  (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
  (hflow : ∀ i j, dt (g i j) =
    -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i))
  (φ : R →ₐ[ℝ] ℝ) (hφP : (Matrix.of fun i j => φ (P i j)).PosDef)

include hd hdt hg hP hgP hPg hflow hφP in
/-- At a spatial minimum of the scalar curvature it does not decrease. -/
theorem local_scal_min
    (hlap : 0 ≤ φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))) :
    0 ≤ φ (dt (scal (fun k => ⇑(d k)) g P)) := by
  have hev := scal_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow
  have hRs := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hQ : 0 ≤ φ (ricSq (fun k => ⇑(d k)) g P) := by
    rw [ricSq_eq_sqOf]
    have h1 := sqOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
    have h2 : φ (sqOf P (ricci (fun k => ⇑(d k)) g P)) =
        sqOf (fun i j => φ (P i j)) (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) := h1
    rw [h2]
    exact sqOf_nonneg _ _ hφP (fun i j => by rw [hRs i j])
  rw [hev, map_add, map_mul, map_ofNat]
  positivity

include hd hg hP hgP hPg hφP in
private theorem localAlg_phi_rmRic (j k : Fin 3) :
    φ (rmRic (fun k => ⇑(d k)) g P j k) =
      φ (ricSq (fun k => ⇑(d k)) g P) * φ (g j k)
      + 3 / 2 * φ (scal (fun k => ⇑(d k)) g P) * φ (ricci (fun k => ⇑(d k)) g P j k)
      - 2 * φ (ric2 (fun k => ⇑(d k)) g P j k)
      - φ (scal (fun k => ⇑(d k)) g P) ^ 2 / 2 * φ (g j k) := by
  have hRs := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hGP := localAlg_map_inv φ g P hgP
  have hGpd := localAlg_posDef_of_inv _ _ hφP hGP
  have e1 : φ (rmRic (fun k => ⇑(d k)) g P j k) = rmOf (fun i j => φ (P i j))
      (fun i j k l => φ (riemLow (fun k => ⇑(d k)) g P i j k l))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) j k :=
    rmOf_map φ.toRingHom P _ _ j k
  have e2 : φ (ricSq (fun k => ⇑(d k)) g P) = sqOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    sqOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
  have e3 : φ (scal (fun k => ⇑(d k)) g P) = trOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    trOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
  have e4 : φ (ric2 (fun k => ⇑(d k)) g P j k) = mulOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) j k :=
    mulOf_map φ.toRingHom P _ _ j k
  rw [e1, e2, e3, e4]
  exact localAlg_rmOf_three (fun i j => φ (g i j)) (fun i j => φ (P i j))
    (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j))
    (fun i j k l => φ (riemLow (fun k => ⇑(d k)) g P i j k l))
    (fun i j => by simp only [hg i j]) hGpd
    (fun i j => by simp only [hP i j]) (fun i j => by simp only [hRs i j]) hGP
    (fun i j k l => by simp only [riemLow_skew12 d g P hg i j k l, map_neg])
    (fun i j k l => by simp only [riemLow_skew34 d hd g P hg hP i j k l, map_neg])
    (fun i j k l => by
      have h := congrArg φ (riemLow_bianchi1 d g P hg hP i j k l)
      simpa only [map_add, map_zero] using h)
    (fun j k => (ricOf_map φ.toRingHom P (riemLow (fun k => ⇑(d k)) g P) j k).symm) j k

include hd hdt hg hP hgP hPg hflow hφP in
/-- The barrier computation for the cone `Ric - ε S g ≥ 0`. -/
theorem local_cone_min (ε : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (c : Fin 3 → ℝ) (hc : quadF (fun i j => φ (g i j)) c c = 1)
    (u₀ : ℝ) (hu₀ : u₀ < 0)
    (hmin : ∀ v : Fin 3 → ℝ, u₀ * quadF (fun i j => φ (g i j)) v v ≤
      quadF (fun i j => φ (coneT (fun k => ⇑(d k)) g P ε i j)) v v)
    (hu₀c : quadF (fun i j => φ (coneT (fun k => ⇑(d k)) g P ε i j)) c c = u₀)
    (V : Fin 3 → R) (hV : ∀ i, φ (V i) = c i)
    (hcovV : ∀ a i, φ (covV (fun k => ⇑(d k)) g P V a i) = 0)
    (hlapV : ∀ i, φ (lapV (fun k => ⇑(d k)) g P V i) = 0)
    (hlap : 0 ≤ φ (lap (fun k => ⇑(d k)) g P
      (quadF (coneT (fun k => ⇑(d k)) g P ε) V V - u₀ • quadF g V V)))
    (κ : ℝ) (hκ : |φ (scal (fun k => ⇑(d k)) g P)| + 2 * |u₀| < κ) :
    κ * u₀ < quadF (fun j k => φ (dt (coneT (fun k => ⇑(d k)) g P ε j k))) c c
      - u₀ * quadF (fun j k => φ (dt (g j k))) c c := by
  have hRs := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hev := scal_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow
  have hGP := localAlg_map_inv φ g P hgP
  have hGs : ∀ i j, φ (g i j) = φ (g j i) := fun i j => by rw [hg i j]
  have hPs : ∀ i j, φ (P i j) = φ (P j i) := fun i j => by rw [hP i j]
  have hAs : ∀ i j, φ (ricci (fun k => ⇑(d k)) g P i j) = φ (ricci (fun k => ⇑(d k)) g P j i) :=
    fun i j => by rw [hRs i j]
  have hGpd := localAlg_posDef_of_inv _ _ hφP hGP
  have hSv : φ (scal (fun k => ⇑(d k)) g P) = trOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    trOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
  have hQv : φ (ricSq (fun k => ⇑(d k)) g P) = sqOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    sqOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
  -- the cone tensor at the point
  have hMφ : ∀ j k, φ (coneT (fun k => ⇑(d k)) g P ε j k) =
      φ (ricci (fun k => ⇑(d k)) g P j k) - ε * (φ (scal (fun k => ⇑(d k)) g P) * φ (g j k)) := by
    intro j k; simp only [coneT, map_sub, map_smul, map_mul, smul_eq_mul]
  -- eigenvector
  have heig := localAlg_eig_of_min (fun i j => φ (g i j))
    (fun i j => φ (coneT (fun k => ⇑(d k)) g P ε i j))
    (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) c u₀ ε
    (φ (scal (fun k => ⇑(d k)) g P)) hGs hAs hMφ hc hmin hu₀c
  obtain ⟨hqA, hqM2⟩ := localAlg_eig_quad (fun i j => φ (g i j)) (fun i j => φ (P i j))
    (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) c _ hGs hAs hGP hc heig
  have hQ := sqOf_ge_of_eigen (fun i j => φ (g i j)) (fun i j => φ (P i j))
    (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) hGs hGpd hPs hGP hAs c hc _ heig
  rw [← hSv, ← hQv] at hQ
  have hM2 : (fun i j => φ (ric2 (fun k => ⇑(d k)) g P i j)) = mulOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    funext fun i => funext fun j => mulOf_map φ.toRingHom P _ _ i j
  -- Laplacian side
  have hMs : ∀ i j, coneT (fun k => ⇑(d k)) g P ε i j = coneT (fun k => ⇑(d k)) g P ε j i := by
    intro i j; simp only [coneT]; rw [hRs i j, hg i j]
  have hVc : (fun i => φ (V i)) = c := funext hV
  have hlq : φ (lap (fun k => ⇑(d k)) g P (quadF (coneT (fun k => ⇑(d k)) g P ε) V V)) =
      quadF (fun i j => φ (lap2 (fun k => ⇑(d k)) g P (coneT (fun k => ⇑(d k)) g P ε) i j))
        c c := by
    rw [lap_quad d hd g P hg hP hgP hPg _ hMs V]
    simp only [map_add, map_mul, map_sum, hcovV, hlapV, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    rw [← hVc]
    exact quadF_map φ.toRingHom _ V V
  have hc2 : cov2 (fun k => ⇑(d k)) g P g = fun _ _ _ => 0 := by
    funext a i j; exact cov2_g d g P hg hP hgP hPg a i j
  have hlap2g : lap2 (fun k => ⇑(d k)) g P g = fun _ _ => 0 := by
    funext i j
    simp only [lap2, cov3, hc2, map_zero, mul_zero, add_zero, Finset.sum_const_zero, sub_zero]
  have hlg : φ (lap (fun k => ⇑(d k)) g P (quadF g V V)) = 0 := by
    rw [lap_quad d hd g P hg hP hgP hPg g hg V, hlap2g]
    simp only [map_add, map_mul, map_sum, hcovV, hlapV, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, quadF, map_zero]
  have hL2 : ∀ i j, lap2 (fun k => ⇑(d k)) g P (coneT (fun k => ⇑(d k)) g P ε) i j =
      lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i j
        - (ε • lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P)) * g i j := by
    intro i j
    rw [← lap_smul, ← lap2_mul_g d g P hg hP hgP hPg, ← lap2_sub]
    congr 1
    funext a b
    simp only [coneT, smul_mul_assoc]
  have hLnn : 0 ≤ quadF (fun i j =>
        φ (lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i j)) c c
      - ε * φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))
        * quadF (fun i j => φ (g i j)) c c := by
    have h := hlap
    rw [sub_eq_add_neg, ← neg_smul, lap_add, lap_smul, map_add, map_smul, hlq, hlg, smul_zero,
      add_zero] at h
    have e : quadF (fun i j =>
          φ (lap2 (fun k => ⇑(d k)) g P (coneT (fun k => ⇑(d k)) g P ε) i j)) c c =
        quadF (fun i j =>
          φ (lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i j)) c c
        - ε * φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))
          * quadF (fun i j => φ (g i j)) c c := by
      simp only [hL2, map_sub, map_mul, map_smul, smul_eq_mul, quadF, Fin.sum_univ_three]
      ring
    rw [← e]; exact h
  -- time derivative side
  have hDg : ∀ j k, φ (dt (g j k)) =
      -(φ (ricci (fun k => ⇑(d k)) g P j k) + φ (ricci (fun k => ⇑(d k)) g P k j)) := by
    intro j k; rw [hflow, map_neg, map_add]
  have hDM : ∀ j k, φ (dt (coneT (fun k => ⇑(d k)) g P ε j k)) =
      φ (lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) j k)
      + φ (rmRic (fun k => ⇑(d k)) g P j k) + φ (rmRic (fun k => ⇑(d k)) g P k j)
      - 2 * φ (ric2 (fun k => ⇑(d k)) g P j k)
      - ε * (φ (scal (fun k => ⇑(d k)) g P) * φ (dt (g j k))
        + φ (g j k) * (φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))
          + 2 * φ (ricSq (fun k => ⇑(d k)) g P))) := by
    intro j k
    simp only [coneT]
    rw [map_sub, Derivation.map_smul, Derivation.leibniz, hev,
      ricci_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow j k]
    simp only [map_sub, map_add, map_smul, map_mul, smul_eq_mul, map_ofNat]
  refine localAlg_cone_real (fun i j => φ (g i j)) (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j))
    (fun i j => φ (lap2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) i j))
    (fun i j => φ (rmRic (fun k => ⇑(d k)) g P i j))
    (fun i j => φ (ric2 (fun k => ⇑(d k)) g P i j))
    (fun i j => φ (dt (g i j)))
    (fun i j => φ (dt (coneT (fun k => ⇑(d k)) g P ε i j))) c
    (φ (scal (fun k => ⇑(d k)) g P)) (φ (ricSq (fun k => ⇑(d k)) g P))
    (φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))) ε u₀ κ _
    hε hε3 hu₀ hκ hc rfl hqA ?_ hQ (localAlg_phi_rmRic d hd g P hg hP hgP hPg φ hφP) hDg hDM hLnn
  rw [hM2]; exact hqM2

include hd hdt hg hP hgP hPg hflow hφP in
/-- At a spatial maximum of Hamilton's pinching function it does not increase. -/
theorem local_pinch_max (ε δ : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : δ ≤ ε ^ 2)
    (w s : R) (hsS : s * scal (fun k => ⇑(d k)) g P = 1)
    (hwd : ∀ a, d a w = (-(2 - δ)) • (w * s * d a (scal (fun k => ⇑(d k)) g P)))
    (hsd : ∀ a, d a s = -(s * s * d a (scal (fun k => ⇑(d k)) g P)))
    (hwt : dt w = (-(2 - δ)) • (w * s * dt (scal (fun k => ⇑(d k)) g P)))
    (hw : 0 < φ w) (hS : 0 < φ (scal (fun k => ⇑(d k)) g P))
    (hpinch : ∀ v : Fin 3 → ℝ, ε * φ (scal (fun k => ⇑(d k)) g P) *
        quadF (fun i j => φ (g i j)) v v ≤
      quadF (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) v v)
    (hcrit : ∀ a, φ (d a (pinchF (fun k => ⇑(d k)) g P w)) = 0)
    (hlap : φ (lap (fun k => ⇑(d k)) g P (pinchF (fun k => ⇑(d k)) g P w)) ≤ 0) :
    φ (dt (pinchF (fun k => ⇑(d k)) g P w)) ≤ 0 := by
  have hRs := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hev := scal_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow
  have hRic := ricci_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow
  have hevQ := ricSq_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow hRic
  have hGP := localAlg_map_inv φ g P hgP
  have hPG := localAlg_map_inv φ P g hPg
  have hGs : ∀ i j, φ (g i j) = φ (g j i) := fun i j => by rw [hg i j]
  have hPs : ∀ i j, φ (P i j) = φ (P j i) := fun i j => by rw [hP i j]
  have hAs : ∀ i j, φ (ricci (fun k => ⇑(d k)) g P i j) = φ (ricci (fun k => ⇑(d k)) g P j i) :=
    fun i j => by rw [hRs i j]
  have hGpd := localAlg_posDef_of_inv _ _ hφP hGP
  have hSv : φ (scal (fun k => ⇑(d k)) g P) = trOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    trOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
  have hQv : φ (ricSq (fun k => ⇑(d k)) g P) = sqOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) :=
    sqOf_map φ.toRingHom P (ricci (fun k => ⇑(d k)) g P)
  have hsS' : φ s * φ (scal (fun k => ⇑(d k)) g P) = 1 := by
    rw [← map_mul, hsS, map_one]
  -- the function `N = |Ric|² - S²/3`
  obtain ⟨N, hNdef⟩ : ∃ N, N = ricSq (fun k => ⇑(d k)) g P
      - (1 / 3 : ℝ) • scal (fun k => ⇑(d k)) g P ^ 2 := ⟨_, rfl⟩
  have hF : pinchF (fun k => ⇑(d k)) g P w = N * w := by rw [hNdef]; rfl
  rw [hF] at hcrit hlap ⊢
  have hNv : φ N = φ (ricSq (fun k => ⇑(d k)) g P)
      - 1 / 3 * φ (scal (fun k => ⇑(d k)) g P) ^ 2 := by
    rw [hNdef, map_sub, map_smul, map_pow, smul_eq_mul]
  have hDN : φ (dt N) = φ (dt (ricSq (fun k => ⇑(d k)) g P))
      - 1 / 3 * (φ (scal (fun k => ⇑(d k)) g P) * φ (dt (scal (fun k => ⇑(d k)) g P))
        + φ (scal (fun k => ⇑(d k)) g P) * φ (dt (scal (fun k => ⇑(d k)) g P))) := by
    rw [hNdef, map_sub, Derivation.map_smul, pow_two, Derivation.leibniz]
    simp only [map_sub, map_smul, map_add, smul_eq_mul, map_mul]
  have hdN : ∀ a, φ (d a N) = φ (d a (ricSq (fun k => ⇑(d k)) g P))
      - 1 / 3 * (φ (scal (fun k => ⇑(d k)) g P) * φ (d a (scal (fun k => ⇑(d k)) g P))
        + φ (scal (fun k => ⇑(d k)) g P) * φ (d a (scal (fun k => ⇑(d k)) g P))) := by
    intro a
    rw [hNdef, map_sub, Derivation.map_smul, pow_two, Derivation.leibniz]
    simp only [map_sub, map_smul, map_add, smul_eq_mul, map_mul]
  have hLN : φ (lap (fun k => ⇑(d k)) g P N) =
      φ (lap (fun k => ⇑(d k)) g P (ricSq (fun k => ⇑(d k)) g P))
      + -(1 / 3) * (φ (scal (fun k => ⇑(d k)) g P)
          * φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))
        + φ (scal (fun k => ⇑(d k)) g P)
          * φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))
        + 2 * ∑ a, ∑ b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
          * φ (d b (scal (fun k => ⇑(d k)) g P))) := by
    rw [hNdef, sub_eq_add_neg, ← neg_smul, lap_add, lap_smul, pow_two, lap_mul d g P hP]
    simp only [map_add, map_smul, map_mul, map_sum, smul_eq_mul, map_ofNat]
  -- the weight `w`
  have hdw : ∀ a, φ (d a w) =
      -(2 - δ) * (φ w * φ s * φ (d a (scal (fun k => ⇑(d k)) g P))) := by
    intro a; rw [hwd a, map_smul, map_mul, map_mul, smul_eq_mul]
  have hDw : φ (dt w) = -(2 - δ) * (φ w * φ s * φ (dt (scal (fun k => ⇑(d k)) g P))) := by
    rw [hwt, map_smul, map_mul, map_mul, smul_eq_mul]
  have hLw : φ (lap (fun k => ⇑(d k)) g P w) =
      -(2 - δ) * (φ w * φ s * φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P)))
      + -(2 - δ) * (-(2 - δ) - 1) * (φ w * φ s * φ s *
        ∑ a, ∑ b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
          * φ (d b (scal (fun k => ⇑(d k)) g P))) := by
    rw [lap_of_chain d g P (scal (fun k => ⇑(d k)) g P) w s (-(2 - δ)) hwd hsd]
    simp only [map_add, map_smul, map_mul, map_sum, smul_eq_mul]
  -- the function `F = N w`
  have hDtF : φ (dt (N * w)) = φ N * φ (dt w) + φ w * φ (dt N) := by
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have hLapF : φ (lap (fun k => ⇑(d k)) g P (N * w)) =
      φ N * φ (lap (fun k => ⇑(d k)) g P w) + φ w * φ (lap (fun k => ⇑(d k)) g P N)
      + 2 * ∑ a, ∑ b, φ (P a b) * φ (d a N) * φ (d b w) := by
    rw [lap_mul d g P hP N w]
    simp only [map_add, map_mul, map_sum, map_ofNat]
  have hDS : φ (dt (scal (fun k => ⇑(d k)) g P)) =
      φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P))
      + 2 * φ (ricSq (fun k => ⇑(d k)) g P) := by
    rw [hev, map_add, map_mul, map_ofNat]
  have hDQ : φ (dt (ricSq (fun k => ⇑(d k)) g P)) =
      φ (lap (fun k => ⇑(d k)) g P (ricSq (fun k => ⇑(d k)) g P))
      - 2 * φ (covRicSq (fun k => ⇑(d k)) g P) + 4 * φ (rmRicRic (fun k => ⇑(d k)) g P) := by
    rw [hevQ]; simp only [map_add, map_sub, map_mul, map_ofNat]
  -- the critical point
  have hdN' : ∀ a, φ (d a N) =
      (2 - δ) * φ N * φ s * φ (d a (scal (fun k => ⇑(d k)) g P)) := by
    intro a
    have h := hcrit a
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hdw a] at h
    have h2 : φ w * (φ (d a N) - (2 - δ) * φ N * φ s * φ (d a (scal (fun k => ⇑(d k)) g P)))
        = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 hw.ne'
    · linear_combination h3
  have hdQ : ∀ a, φ (d a (ricSq (fun k => ⇑(d k)) g P)) =
      ((2 - δ) * φ N * φ s + 2 / 3 * φ (scal (fun k => ⇑(d k)) g P))
        * φ (d a (scal (fun k => ⇑(d k)) g P)) := by
    intro a
    have h := hdN a
    rw [hdN' a] at h
    linear_combination -h
  have hX : ∑ a, ∑ b, φ (P a b) * φ (d a N) * φ (d b w) =
      -((2 - δ) ^ 2 * φ N * φ w * φ s ^ 2) *
        ∑ a, ∑ b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
          * φ (d b (scal (fun k => ⇑(d k)) g P)) := by
    simp only [hdN', hdw]
    have e : ∀ a b, φ (P a b) * ((2 - δ) * φ N * φ s * φ (d a (scal (fun k => ⇑(d k)) g P))) *
        (-(2 - δ) * (φ w * φ s * φ (d b (scal (fun k => ⇑(d k)) g P)))) =
        -((2 - δ) ^ 2 * φ N * φ w * φ s ^ 2) * (φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
          * φ (d b (scal (fun k => ⇑(d k)) g P))) := by
      intro a b; ring
    simp only [e, ← Finset.mul_sum]
  have hY : ∑ a, ∑ b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
        * φ (d b (ricSq (fun k => ⇑(d k)) g P)) =
      ((2 - δ) * φ N * φ s + 2 / 3 * φ (scal (fun k => ⇑(d k)) g P)) *
        ∑ a, ∑ b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
          * φ (d b (scal (fun k => ⇑(d k)) g P)) := by
    simp only [hdQ]
    have e : ∀ a b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P)) *
        (((2 - δ) * φ N * φ s + 2 / 3 * φ (scal (fun k => ⇑(d k)) g P))
          * φ (d b (scal (fun k => ⇑(d k)) g P))) =
        ((2 - δ) * φ N * φ s + 2 / 3 * φ (scal (fun k => ⇑(d k)) g P)) *
          (φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
            * φ (d b (scal (fun k => ⇑(d k)) g P))) := by
      intro a b; ring
    simp only [e, ← Finset.mul_sum]
  -- the gradient inequality
  have hXs : ∀ a i j, φ (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j) =
      φ (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a j i) :=
    fun a i j => by rw [localAlg_cov2_symm _ g P _ hRs a i j]
  have hdS : ∀ a, φ (d a (scal (fun k => ⇑(d k)) g P)) = ∑ i, ∑ j, φ (P i j) *
      φ (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j) := by
    intro a; rw [d_scal d hd g P hg hP hgP hPg a]; simp only [map_sum, map_mul]
  have hU : ∀ i j, φ (upOf P (ricci (fun k => ⇑(d k)) g P) i j) =
      upOf (fun i j => φ (P i j)) (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) i j :=
    fun i j => upOf_map φ.toRingHom P _ i j
  have hdQ2 : ∀ a, φ (d a (ricSq (fun k => ⇑(d k)) g P)) = 2 * ∑ i, ∑ j,
      upOf (fun i j => φ (P i j)) (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) i j *
        φ (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j) := by
    intro a; rw [d_ricSq d hd g P hg hP hgP hPg a]; simp only [map_mul, map_sum, map_ofNat, hU]
  have hK : φ (covRicSq (fun k => ⇑(d k)) g P) = sq3Of (fun i j => φ (P i j))
      (fun a i j => φ (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j)) :=
    sq3Of_map φ.toRingHom P _
  have hgrad := grad_sq_nonneg (fun i j => φ (P i j))
    (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) hφP hPs hAs
    (fun a i j => φ (cov2 (fun k => ⇑(d k)) g P (ricci (fun k => ⇑(d k)) g P) a i j)) hXs
  simp only [← hdS, ← hdQ2, ← hSv, ← hQv, ← hK] at hgrad
  -- `⟪Ric, Rm * Ric⟫` in dimension three
  have hM2 : ∀ j k, φ (ric2 (fun k => ⇑(d k)) g P j k) = mulOf (fun i j => φ (P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j))
      (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) j k :=
    fun j k => mulOf_map φ.toRingHom P _ _ j k
  have hRR : φ (rmRicRic (fun k => ⇑(d k)) g P) =
      5 / 2 * φ (scal (fun k => ⇑(d k)) g P) * φ (ricSq (fun k => ⇑(d k)) g P)
      - 2 * (∑ j, ∑ k, upOf (fun i j => φ (P i j))
          (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) j k *
        mulOf (fun i j => φ (P i j)) (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j))
          (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) j k)
      - φ (scal (fun k => ⇑(d k)) g P) ^ 3 / 2 := by
    simp only [rmRicRic, map_sum, map_mul, hU, localAlg_phi_rmRic d hd g P hg hP hgP hPg φ hφP, hM2]
    have e2 : ∀ (U G A M : Fin 3 → Fin 3 → ℝ) (a b c : ℝ),
        ∑ j, ∑ k, U j k * (a * G j k + b * A j k - 2 * M j k - c * G j k) =
          (a - c) * ∑ j, ∑ k, U j k * G j k + b * ∑ j, ∑ k, U j k * A j k
            - 2 * ∑ j, ∑ k, U j k * M j k := by
      intro U G A M a b c; simp only [Fin.sum_univ_three]; ring
    rw [e2, localAlg_sum_up_G _ _ _ hGs hPs hPG, localAlg_sum_up_A _ _ hPs hAs, ← hSv, ← hQv]
    ring
  -- the reaction term
  have hreact := reaction_pinch (fun i j => φ (g i j)) (fun i j => φ (P i j))
    (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) hGs hGpd hPs hGP hAs ε δ hε hε3 hδ hδε
    (fun v => by rw [← hSv]; exact hpinch v) (by rw [← hSv]; exact hS)
  rw [← hSv, ← hQv] at hreact
  -- positivity
  have hNn : 0 ≤ φ N := by
    have h := sq_trace_le (Matrix.of fun i j => φ (P i j))
      (Matrix.of fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)) hφP
      (Matrix.IsSymm.ext fun i j => by simp only [Matrix.of_apply]; exact hAs j i)
    simp only [Matrix.of_apply] at h
    have e1 : (∑ i, ∑ j, φ (P i j) * φ (ricci (fun k => ⇑(d k)) g P i j)) =
        φ (scal (fun k => ⇑(d k)) g P) := hSv.symm
    have e2 : (∑ i, ∑ j, ∑ a, ∑ b, φ (P i a) * φ (P j b) * φ (ricci (fun k => ⇑(d k)) g P i j)
        * φ (ricci (fun k => ⇑(d k)) g P a b)) = φ (ricSq (fun k => ⇑(d k)) g P) := hQv.symm
    rw [e1, e2] at h
    norm_num at h
    rw [hNv]; linarith
  have hgS : 0 ≤ ∑ a, ∑ b, φ (P a b) * φ (d a (scal (fun k => ⇑(d k)) g P))
      * φ (d b (scal (fun k => ⇑(d k)) g P)) := by
    have h := sum_mul_nonneg_of_posDef (Matrix.of fun i j => φ (P i j))
      (Matrix.of fun i j => φ (d i (scal (fun k => ⇑(d k)) g P))
        * φ (d j (scal (fun k => ⇑(d k)) g P))) hφP (fun c => by
        have e : ∑ i, ∑ j, c i * c j * Matrix.of (fun i j => φ (d i (scal (fun k => ⇑(d k)) g P))
            * φ (d j (scal (fun k => ⇑(d k)) g P))) i j =
            (∑ i, c i * φ (d i (scal (fun k => ⇑(d k)) g P))) ^ 2 := by
          simp only [Matrix.of_apply, Fin.sum_univ_three]; ring
        rw [e]; positivity)
    simp only [Matrix.of_apply] at h
    calc (0 : ℝ) ≤ _ := h
      _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  exact localAlg_pinch_real (φ w) (φ s) (φ (scal (fun k => ⇑(d k)) g P))
    (φ (ricSq (fun k => ⇑(d k)) g P)) (φ N)
    (φ (lap (fun k => ⇑(d k)) g P (scal (fun k => ⇑(d k)) g P)))
    (φ (lap (fun k => ⇑(d k)) g P (ricSq (fun k => ⇑(d k)) g P)))
    (φ (dt (scal (fun k => ⇑(d k)) g P))) (φ (dt (ricSq (fun k => ⇑(d k)) g P)))
    (φ (dt N)) (φ (dt w)) (φ (lap (fun k => ⇑(d k)) g P N))
    (φ (lap (fun k => ⇑(d k)) g P w)) (φ (covRicSq (fun k => ⇑(d k)) g P))
    (φ (rmRicRic (fun k => ⇑(d k)) g P)) _ _ δ ε _ _ _ _
    hε hε3 hδ hδε hw hS hsS' hNv hNn hgS hDtF hDw hDN hDS hDQ hLapF hLw hLN hX hY hgrad hRR
    hreact hlap

end Local

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
