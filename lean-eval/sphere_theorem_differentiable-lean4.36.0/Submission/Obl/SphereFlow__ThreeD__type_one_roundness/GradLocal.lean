import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradRing
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.GradPoint
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.HamiltonAlgebra
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.LocalAlg

/-!
# The local step of Hamilton's gradient estimate, in a differential ring

`R` is a commutative `ℝ`-algebra with commuting derivations `d i` (space, `i : Fin 3`) and `dt`
(time), `g` a symmetric matrix over `R` with symmetric inverse `P`, evolving by the Ricci flow.
`φ : R →ₐ[ℝ] ℝ` is an evaluation at which `g` is the identity (an orthonormal frame at the point).

For `S = scal`, `N = |Ric|²`, `U = N - S²/3`, `G = |∇S|²` and
`F = G + 1240 (S + K) U - η S³`, if `Ric ≥ 0` and `1728 U ≤ (S + K)²` at the point and
`Δ F ≤ 0` there (a spatial maximum), then
`∂ₜ F ≤ 1240 · 8 · (S + K) S U - 2 η S⁴` at the point (`local_gradient_max`).
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace GradLocal

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__ThreeD__ricci_pinching
open GradRing GradPoint

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- `|Ric|² - S²/3`. -/
noncomputable def Ur (D : Fin 3 → R → R) (g P : Fin 3 → Fin 3 → R) : R :=
  ricSq D g P - (1 / 3 : ℝ) • scal D g P ^ 2

/-- Hamilton's test function `|∇S|² + 1240 (S + K) U - η S³`. -/
noncomputable def Fr (D : Fin 3 → R → R) (g P : Fin 3 → Fin 3 → R) (K η : ℝ) : R :=
  gradDot D P (scal D g P) (scal D g P)
    + (1240 : ℝ) • ((scal D g P + algebraMap ℝ R K) * Ur D g P) - η • scal D g P ^ 3

/-! ### Contractions with the identity matrix -/

/-- The identity matrix as a function. -/
def δm : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then 1 else 0

theorem trOf_delta (A : Fin 3 → Fin 3 → ℝ) : trOf δm A = ∑ i, A i i := by
  simp [trOf, δm, Fin.sum_univ_three]

theorem sqOf_delta (A : Fin 3 → Fin 3 → ℝ) : sqOf δm A = ∑ i, ∑ j, A i j ^ 2 := by
  simp [sqOf, δm, Fin.sum_univ_three]; ring

theorem sq3Of_delta (X : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    sq3Of δm X = ∑ k, ∑ i, ∑ j, X k i j ^ 2 := by
  simp [sq3Of, δm, Fin.sum_univ_three]; ring

theorem upOf_delta (A : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : upOf δm A i j = A i j := by
  fin_cases i <;> fin_cases j <;> simp [upOf, δm, Fin.sum_univ_three]

theorem mulOf_delta (A B : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    mulOf δm A B i j = ∑ a, A i a * B a j := by
  fin_cases i <;> fin_cases j <;> simp [mulOf, δm, Fin.sum_univ_three]

theorem gradSum_delta (u v : Fin 3 → ℝ) :
    ∑ i, ∑ j, δm i j * u i * v j = ∑ i, u i * v i := by
  simp [δm, Fin.sum_univ_three]

theorem delta_posDef : (Matrix.of δm).PosDef := by
  have : Matrix.of δm = 1 := by ext i j; simp [δm, Matrix.one_apply]
  rw [this]; exact Matrix.PosDef.one

theorem delta_symm (i j : Fin 3) : δm i j = δm j i := by
  simp only [δm]; split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; exact h2 h1.symm) |
    (exfalso; exact h1 h2.symm)

theorem delta_inv (i k : Fin 3) : ∑ j, δm i j * δm j k = if i = k then 1 else 0 := by
  fin_cases i <;> fin_cases k <;> simp [δm, Fin.sum_univ_three]

/-- The Ricci contraction of the Kulkarni–Nomizu curvature with `Ric` in an orthonormal frame. -/
theorem kn_contract (ρ : Fin 3 → Fin 3 → ℝ) (hρs : ∀ i j, ρ i j = ρ j i) :
    ∑ j, ∑ k, ρ j k * (sqOf δm ρ * δm j k + 3 / 2 * trOf δm ρ * ρ j k
      - 2 * mulOf δm ρ ρ j k - trOf δm ρ ^ 2 / 2 * δm j k) =
      5 / 2 * sc ρ * nn ρ - 2 * cub ρ - sc ρ ^ 3 / 2 := by
  simp only [sqOf_delta, trOf_delta, mulOf_delta]
  simp only [δm, sc, nn, cub, Fin.sum_univ_three]
  simp
  rw [hρs 1 0, hρs 2 0, hρs 2 1]
  ring

section Local

variable (d : Fin 3 → Derivation ℝ R R) (dt : Derivation ℝ R R)
  (hd : ∀ i j f, d i (d j f) = d j (d i f)) (hdt : ∀ i f, dt (d i f) = d i (dt f))
  (g P : Fin 3 → Fin 3 → R) (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
  (hgP : ∀ i k, ∑ j, g i j * P j k = if i = k then 1 else 0)
  (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0)
  (hflow : ∀ i j, dt (g i j) =
    -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i))
  (φ : R →ₐ[ℝ] ℝ) (hφg : ∀ i j, φ (g i j) = if i = j then 1 else 0)

include hgP hφg in
theorem phi_P (i j : Fin 3) : φ (P i j) = if i = j then 1 else 0 := by
  have h := congrArg φ (hgP i j)
  simp only [map_sum, map_mul, hφg, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h
  rw [h]
  split_ifs <;> simp

omit [Algebra ℝ R] in
theorem sum_delta (f : Fin 3 → Fin 3 → ℝ) :
    ∑ i, ∑ j, (if i = j then (1 : ℝ) else 0) * f i j = ∑ i, f i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem phi_derivation_two (δ : Derivation ℝ R R) (x : R) : δ (2 * x) = 2 * δ x := by
  have h0 : δ (2 : R) = 0 := by
    have : (2 : R) = 1 + 1 := by norm_num
    rw [this, map_add, Derivation.map_one_eq_zero, add_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, h0, mul_zero, add_zero]

include hd hdt hg hP hgP hPg hflow hφg in
/-- The local step of Hamilton's gradient estimate at a spatial maximum. -/
theorem local_gradient_max (K η : ℝ) (hK : 0 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1)
    (hpsd : PSD (fun i j => φ (ricci (fun k => ⇑(d k)) g P i j)))
    (hshift : 1728 * φ (Ur (fun k => ⇑(d k)) g P) ≤ (φ (scal (fun k => ⇑(d k)) g P) + K) ^ 2)
    (hlap : φ (lap (fun k => ⇑(d k)) g P (Fr (fun k => ⇑(d k)) g P K η)) ≤ 0) :
    φ (dt (Fr (fun k => ⇑(d k)) g P K η)) ≤
      1240 * (6 + 2) * (φ (scal (fun k => ⇑(d k)) g P) + K) * φ (scal (fun k => ⇑(d k)) g P)
        * φ (Ur (fun k => ⇑(d k)) g P) - 2 * η * φ (scal (fun k => ⇑(d k)) g P) ^ 4 := by
  set Dd : Fin 3 → R → R := fun k => ⇑(d k) with hDd
  set Sr := scal Dd g P with hSr
  set Nr := ricSq Dd g P with hNr
  set Rc : Fin 3 → Fin 3 → R := ricci Dd g P with hRc
  -- ring identities
  have hRs : ∀ i j, Rc i j = Rc j i := ricci_symm_abstract d hd g P hg hP hgP hPg
  have hevS : dt Sr = lap Dd g P Sr + 2 * Nr :=
    scal_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow
  have hRic := ricci_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow
  have hevN : dt Nr = lap Dd g P Nr - 2 * covRicSq Dd g P + 4 * rmRicRic Dd g P :=
    ricSq_evolution_abstract d dt hd hdt g P hg hP hgP hPg hflow hRic
  have hevG : dt (gradDot Dd P Sr Sr) = lap Dd g P (gradDot Dd P Sr Sr)
      - 2 * sqOf P (hessR Dd g P Sr) + 2 * gradDot Dd P Sr (2 * Nr) :=
    dt_gradDot_self d dt hd hdt g P hg hP hgP hPg hflow Sr (2 * Nr) hevS
  set Gr := gradDot Dd P Sr Sr with hGr
  set U := Ur Dd g P with hU
  set Kr : R := algebraMap ℝ R K with hKr
  -- derivatives of constants vanish
  have hdK : ∀ k, d k Kr = 0 := fun k => (d k).map_algebraMap K
  have hdtK : dt Kr = 0 := dt.map_algebraMap K
  have hlapK : lap Dd g P Kr = 0 := by
    simp only [lap, hDd, hdK, map_zero, mul_zero, Finset.sum_const_zero, sub_zero]
  -- ring identities for `U` and `F`
  have hU' : U = Nr - (1 / 3 : ℝ) • Sr ^ 2 := rfl
  have hdU : ∀ k, d k U = d k Nr - (2 / 3 : ℝ) • (Sr * d k Sr) := by
    intro k
    rw [hU', map_sub, Derivation.map_smul, pow_two, Derivation.leibniz, smul_eq_mul]
    module
  have hdtU : dt U = dt Nr - (2 / 3 : ℝ) • (Sr * dt Sr) := by
    rw [hU', map_sub, Derivation.map_smul, pow_two, Derivation.leibniz, smul_eq_mul]
    module
  have lm : ∀ f h : R, lap Dd g P (f * h) =
      f * lap Dd g P h + h * lap Dd g P f + 2 * gradDot Dd P f h := by
    intro f h; rw [hDd]; exact GradRing.lap_mul d g P hP f h
  have gm : ∀ f h k : R, gradDot Dd P f (h * k) =
      h * gradDot Dd P f k + k * gradDot Dd P f h := by
    intro f h k; rw [hDd]; exact GradRing.gradDot_mul_right d P f h k
  have la : ∀ f h : R, lap Dd g P (f + h) = lap Dd g P f + lap Dd g P h := by
    intro f h; rw [hDd]; exact lap_add d g P f h
  have ls : ∀ (c : ℝ) (f : R), lap Dd g P (c • f) = c • lap Dd g P f := by
    intro c f; rw [hDd]; exact lap_smul d g P c f
  have hlapSq' : lap Dd g P (Sr ^ 2) = 2 * Sr * lap Dd g P Sr + 2 * Gr := by
    rw [pow_two, lm]
    ring
  have hlapSq : lap Dd g P (Sr ^ 2) = (2 : ℝ) • (Sr * lap Dd g P Sr + Gr) := by
    rw [hlapSq', two_smul]; ring
  have hg2 : gradDot Dd P Sr (Sr ^ 2) = 2 * Sr * Gr := by
    rw [pow_two, gm]
    ring
  have hlapU : lap Dd g P U = lap Dd g P Nr - (2 / 3 : ℝ) • (Sr * lap Dd g P Sr + Gr) := by
    rw [hU', sub_eq_add_neg, ← neg_smul, la, ls, hlapSq]
    module
  have hgdK : ∀ h : R, gradDot Dd P (Sr + Kr) h = gradDot Dd P Sr h := by
    intro h
    simp only [gradDot, hDd, map_add, hdK, add_zero]
  have hlap3 : lap Dd g P (Sr ^ 3) = 3 * Sr ^ 2 * lap Dd g P Sr + 6 * Sr * Gr := by
    have e : Sr ^ 3 = Sr * Sr ^ 2 := by ring
    rw [e, lm, hlapSq', hg2]
    ring
  have hlapF : lap Dd g P (Fr Dd g P K η) = lap Dd g P Gr
      + (1240 : ℝ) • ((Sr + Kr) * lap Dd g P U + U * lap Dd g P Sr + 2 * gradDot Dd P Sr U)
      - η • (3 * Sr ^ 2 * lap Dd g P Sr + 6 * Sr * Gr) := by
    have e : Fr Dd g P K η = Gr + (1240 : ℝ) • ((Sr + Kr) * U) + (-η) • Sr ^ 3 := by
      rw [Fr, neg_smul, ← sub_eq_add_neg]
    rw [e, la, la, ls, ls, lm, la, hlapK, add_zero, hgdK, hlap3, neg_smul, ← sub_eq_add_neg]
  have hdtF : dt (Fr Dd g P K η) = dt Gr
      + (1240 : ℝ) • ((Sr + Kr) * dt U + U * dt Sr) - η • (3 * Sr ^ 2 * dt Sr) := by
    have e : Fr Dd g P K η = Gr + (1240 : ℝ) • ((Sr + Kr) * U) - η • (Sr * Sr * Sr) := by
      rw [show Sr * Sr * Sr = Sr ^ 3 by ring]; rfl
    rw [e, map_sub, map_add, Derivation.map_smul, Derivation.map_smul, Derivation.leibniz,
      map_add, hdtK, add_zero, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  -- evaluation at the point: the inverse metric is the identity
  have hφP : (fun i j => φ (P i j)) = δm := by
    funext i j; exact phi_P g P hgP φ hφg i j
  have hφP' : ∀ i j, φ (P i j) = δm i j := fun i j => congrFun (congrFun hφP i) j
  set ρ : Fin 3 → Fin 3 → ℝ := fun i j => φ (Rc i j) with hρ
  set A : Fin 3 → Fin 3 → Fin 3 → ℝ := fun k i j => φ (cov2 Dd g P Rc k i j) with hA
  set s : Fin 3 → ℝ := fun k => φ (d k Sr) with hs
  have hρs : ∀ i j, ρ i j = ρ j i := fun i j => by simp only [hρ, hRs i j]
  have hφS : φ Sr = sc ρ := by
    have h : φ (trOf P Rc) = trOf (fun i j => φ (P i j)) (fun i j => φ (Rc i j)) :=
      trOf_map φ.toRingHom P Rc
    rw [hφP, trOf_delta] at h
    exact h
  have hφN : φ Nr = nn ρ := by
    have h : φ (sqOf P Rc) = sqOf (fun i j => φ (P i j)) (fun i j => φ (Rc i j)) :=
      sqOf_map φ.toRingHom P Rc
    rw [hφP, sqOf_delta] at h
    exact h
  have hgd : ∀ f h : R, φ (gradDot Dd P f h) = ∑ i, φ (d i f) * φ (d i h) := by
    intro f h
    simp only [gradDot, hDd, map_sum, map_mul, hφP']
    exact gradSum_delta _ _
  have hφG : φ Gr = gg s := by
    rw [hGr, hgd]; simp only [gg, hs, sq]
  have hφD : φ (covRicSq Dd g P) = dd A := by
    have h : φ (sq3Of P (cov2 Dd g P Rc)) =
        sq3Of (fun i j => φ (P i j)) (fun a i j => φ (cov2 Dd g P Rc a i j)) :=
      sq3Of_map φ.toRingHom P (cov2 Dd g P Rc)
    rw [hφP, sq3Of_delta] at h
    exact h
  have hφH : 0 ≤ φ (sqOf P (hessR Dd g P Sr)) := by
    have h : φ (sqOf P (hessR Dd g P Sr)) =
        sqOf (fun i j => φ (P i j)) (fun i j => φ (hessR Dd g P Sr i j)) :=
      sqOf_map φ.toRingHom P (hessR Dd g P Sr)
    rw [h, hφP, sqOf_delta]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- first derivatives of the scalar curvature
  have htrace : ∀ k, ∑ i, A k i i = s k := by
    intro k
    have h : d k Sr = ∑ i, ∑ j, P i j * cov2 Dd g P Rc k i j :=
      trace_leibniz_cov2 d g P hg hP hgP hPg Rc k
    have h' := congrArg φ h
    simp only [map_sum, map_mul, hφP'] at h'
    rw [show s k = φ (d k Sr) from rfl, h']
    simp only [δm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  have hdiv : ∀ k, ∑ i, A i i k = s k / 2 := by
    intro k
    have h := contracted_bianchi_abstract d hd g P hg hP hgP hPg k
    have h' := congrArg φ h
    simp only [map_sum, map_mul, map_smul, smul_eq_mul, hφP'] at h'
    have e : ∀ i j, φ ((d i) (ricci (fun i => ⇑(d i)) g P j k) -
        ∑ m, (christ (fun i => ⇑(d i)) g P m i j * ricci (fun i => ⇑(d i)) g P m k +
          christ (fun i => ⇑(d i)) g P m i k * ricci (fun i => ⇑(d i)) g P j m)) = A i j k := by
      intro i j; rfl
    simp only [e, δm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true] at h'
    rw [h']
    simp only [hs]
    ring
  have hAs : ∀ k i j, A k i j = A k j i := fun k i j => by
    simp only [hA]; rw [BochnerAux.cov2_symm _ g P Rc hRs k i j]
  -- derivatives of `|Ric|²`
  have hip : ∀ X Y : Fin 3 → Fin 3 → R,
      φ (BochnerAux.ip P X Y) = ∑ i, ∑ j, φ (X i j) * φ (Y i j) := by
    intro X Y
    simp only [BochnerAux.ip, map_sum, map_mul]
    have hu : ∀ i j, φ (upOf P X i j) = φ (X i j) := by
      intro i j
      have h : φ (upOf P X i j) = upOf (fun i j => φ (P i j)) (fun i j => φ (X i j)) i j :=
        upOf_map φ.toRingHom P X i j
      rw [h, hφP, upOf_delta]
    simp only [hu]
  have hφdN : ∀ k, φ (d k Nr) = dN ρ A k := by
    intro k
    have e : Nr = BochnerAux.ip P Rc Rc := BochnerAux.sqOf_eq_ip P Rc hP
    have h := BochnerAux.d_ip d g P hg hP hgP hPg Rc Rc k
    rw [← e] at h
    rw [h, map_add, hip, hip, dN]
    rw [two_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hφdU : ∀ k, φ (d k U) = dN ρ A k - 2 / 3 * sc ρ * s k := by
    intro k
    rw [hdU, map_sub, map_smul, map_mul, hφdN, hφS, smul_eq_mul]
    simp only [hs]
    ring
  have hφY : φ (gradDot Dd P Sr U) = ∑ k, s k * (dN ρ A k - 2 / 3 * sc ρ * s k) := by
    rw [hgd]
    exact Finset.sum_congr rfl fun k _ => by rw [hφdU]
  have hφX : φ (gradDot Dd P Sr (2 * Nr)) = 2 * ∑ k, s k * dN ρ A k := by
    rw [hgd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [phi_derivation_two, map_mul, hφdN]
    simp only [hs, map_ofNat]
    ring
  have hφU : φ U = nn ρ - sc ρ ^ 2 / 3 := by
    rw [hU', map_sub, map_smul, map_pow, hφN, hφS, smul_eq_mul]
    ring
  -- the reaction term `⟪Ric, Rm * Ric⟫`, by the Kulkarni–Nomizu form in dimension three
  set Rm : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun a j k p => φ (riemLow Dd g P a j k p) with hRm
  have hric : ∀ j k, ricOf δm Rm j k = ρ j k := by
    intro j k
    have h : φ (ricOf P (riemLow Dd g P) j k) = ricOf (fun i j => φ (P i j))
        (fun i j k l => φ (riemLow Dd g P i j k l)) j k :=
      ricOf_map φ.toRingHom P (riemLow Dd g P) j k
    rw [hφP] at h
    rw [← h]
    rfl
  have h1 : ∀ i j k l, Rm j i k l = -Rm i j k l := fun i j k l => by
    simp only [hRm]; rw [hDd, riemLow_skew12 d g P hg i j k l, map_neg]
  have h2 : ∀ i j k l, Rm i j l k = -Rm i j k l := fun i j k l => by
    simp only [hRm]; rw [hDd, riemLow_skew34 d hd g P hg hP i j k l, map_neg]
  have hB : ∀ i j k l, Rm i j k l + Rm j k i l + Rm k i j l = 0 := fun i j k l => by
    simp only [hRm]
    rw [← map_add, ← map_add, hDd, riemLow_bianchi1 d g P hg hP i j k l, map_zero]
  have hKN := rm_eq_kn δm δm Rm delta_symm delta_posDef delta_symm delta_inv h1 h2 hB
  have hric' : ricOf δm Rm = ρ := funext fun j => funext fun k => hric j k
  rw [hric'] at hKN
  have hrmOf : ∀ j k, rmOf δm Rm ρ j k = sqOf δm ρ * δm j k + 3 / 2 * trOf δm ρ * ρ j k
      - 2 * mulOf δm ρ ρ j k - trOf δm ρ ^ 2 / 2 * δm j k :=
    rmOf_kn δm δm ρ Rm delta_symm delta_symm hρs delta_inv hKN
  have hφRR : φ (rmRicRic Dd g P) = 5 / 2 * sc ρ * nn ρ - 2 * cub ρ - sc ρ ^ 3 / 2 := by
    have hu : ∀ j k, φ (upOf P Rc j k) = ρ j k := by
      intro j k
      have h : φ (upOf P Rc j k) = upOf (fun i j => φ (P i j)) (fun i j => φ (Rc i j)) j k :=
        upOf_map φ.toRingHom P Rc j k
      rw [h, hφP, upOf_delta]
    have hr : ∀ j k, φ (rmOf P (riemLow Dd g P) Rc j k) = rmOf δm Rm ρ j k := by
      intro j k
      have h : φ (rmOf P (riemLow Dd g P) Rc j k) = rmOf (fun i j => φ (P i j))
          (fun i j k l => φ (riemLow Dd g P i j k l)) (fun i j => φ (Rc i j)) j k :=
        rmOf_map φ.toRingHom P (riemLow Dd g P) Rc j k
      rw [h, hφP]
    have e : rmRicRic Dd g P = ∑ j, ∑ k, upOf P Rc j k * rmOf P (riemLow Dd g P) Rc j k := rfl
    rw [e]
    simp only [map_sum, map_mul, hu, hr, hrmOf]
    exact kn_contract ρ hρs
  -- the pointwise inputs
  have hS0 : 0 ≤ sc ρ := sc_nonneg ρ hpsd
  have hNlow : sc ρ ^ 2 ≤ 3 * nn ρ := sq_sc_le ρ
  have hU0 : 0 ≤ nn ρ - sc ρ ^ 2 / 3 := by linarith
  have hH0 : 0 ≤ dd A - gg s / 3 := hh_nonneg A s htrace
  have hNup : nn ρ ≤ sc ρ ^ 2 := nn_le_sq_sc ρ hρs hpsd
  have hbianchi : gg s ≤ 108 * (dd A - gg s / 3) := gg_le_hh A s htrace hdiv
  have hmixed := mixed_bound ρ A s hρs htrace
  have hgr := gradient_reaction ρ A s hρs hpsd htrace hdiv
  have hreact := reaction_tracefree ρ hρs hpsd
  -- the evolution inequalities at the point
  have heS : φ (dt Sr) - φ (lap Dd g P Sr) = 2 * nn ρ := by
    rw [hevS, map_add, map_mul, hφN, map_ofNat]; ring
  have heU : φ (dt U) - φ (lap Dd g P U) ≤
      6 * sc ρ * (nn ρ - sc ρ ^ 2 / 3) - 2 * (dd A - gg s / 3) := by
    rw [hdtU, hlapU, hevN]
    simp only [map_sub, map_add, map_smul, map_mul, smul_eq_mul, hφS, hφD, hφRR, hφG,
      hevS, hφN, map_ofNat]
    nlinarith [hreact]
  have heG : φ (dt Gr) - φ (lap Dd g P Gr) ≤ 592 * sc ρ * (dd A - gg s / 3) := by
    rw [hevG]
    simp only [map_sub, map_add, map_mul, map_ofNat, hφX]
    nlinarith [hφH, hgr]
  have hshift' : 1728 * (nn ρ - sc ρ ^ 2 / 3) ≤ (sc ρ + K) ^ 2 := by
    rw [← hφU, ← hφS]; exact hshift
  have key := hamilton_pointwise_evolution (C := 6) (P := 2 * ∑ k, s k *
      (dN ρ A k - 2 / 3 * sc ρ * s k)) hS0 hU0 hH0 hK hη.le hη1 hNlow hNup hbianchi
      hshift' hmixed heS heU heG
  have hφK : φ Kr = K := φ.commutes K
  have hdtF' := congrArg φ hdtF
  have hlapF' := congrArg φ hlapF
  simp only [map_sub, map_add, map_smul, map_mul, smul_eq_mul, map_ofNat, hφK, map_pow]
    at hdtF' hlapF'
  rw [hφY, hφS, hφU, hφG] at hlapF'
  rw [hφS, hφU] at hdtF'
  rw [hφS, hφU, hdtF']
  rw [hlapF'] at hlap
  linarith [key, hlap]

end Local

end GradLocal

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
