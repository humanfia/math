import Submission.Obl.k4_profile_adapted_degree_reduction.ClassSelection
import Submission.Lib.K4PolynomialRemezThree.PolynomialNorm

/-! Coefficients follow from the actual capped discovery source and its absolute height. -/

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine

open MeasureTheory Set MvPolynomial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- A capped source controls coefficients through the imported box Remez
and coefficient norm bounds. -/
theorem capped_source_coefficient_bound (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (S : Set Ω) (hpos : μ S ≠ 0) (Z : Ω → Fin 3 → ℝ) (A V : ℝ),
      0 < A → 0 ≤ V →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A*μ S*volume E) →
      (∀ z ∈ S, Z z ∈ Icc (0 : Fin 3 → ℝ) 1) →
      ∀ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ D →
      (∀ z ∈ S, |eval (Z z) p| ≤ V) →
      ∀ d, |p.coeff d| ≤ C*(32*((D : ℝ)+1)*(A+1))^(3*D)*V := by
  obtain ⟨C,hC,hcoef⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 D
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ S hpos Z A V hA hV hcap hbox p hp hpoint
  obtain ⟨t,ht,hm,hr⟩ := exists_class_remez μ S hpos Z A hA hcap hbox
    ({()} : Finset Unit) (fun _ => ()) (fun _ _ => Finset.mem_singleton_self _)
    D 1 (fun _ _ => p) (fun _ _ => hp) V hV (fun z hz _ => hpoint z hz)
  have hglobal : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
      |eval z p| ≤ (32*((D : ℝ)+1)*(A+1))^(3*D)*V := by
    simpa only [Finset.card_singleton,Nat.cast_one,mul_one] using hr (0 : Fin 1)
  intro d
  exact (hcoef p hp _ (by positivity) hglobal d).trans_eq (by ring)

/-- From global potential and discriminant bounds, a bounded-height
regular discovery set supplies all coefficient bounds needed by the engine.
The exponent ten is independent of the potential degree. -/
theorem exists_engine_coefficient_constant (q : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (S : Set Ω) (hpos : μ S ≠ 0) (Z : Ω → Fin 3 → ℝ) (ξ : Ω → ℝ)
      (a A η G : ℝ) (b Q₀ P : MvPolynomial (Fin 3) ℝ),
      2 ≤ A → 0 ≤ η → η ≤ 1 → 0 ≤ G →
      b.totalDegree ≤ 1 → Q₀.totalDegree ≤ 2 → P.totalDegree ≤ q →
      |a| ≤ A →
      (∀ E, MeasurableSet E → μ (S ∩ Z ⁻¹' E) ≤ ENNReal.ofReal A*μ S*volume E) →
      (∀ z ∈ S, Z z ∈ Icc (0 : Fin 3 → ℝ) 1) →
      (∀ z ∈ S, |ξ z| ≤ G) →
      (∀ z ∈ S, |a*(ξ z)^2+eval (Z z) b*ξ z+eval (Z z) (Q₀-P)| ≤ η) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |eval z P| ≤ A) →
      (∀ z ∈ Icc (0 : Fin 3 → ℝ) 1,
        |(eval z b)^2-4*a*eval z (Q₀-P)| ≤ A) →
      (∀ d, |b.coeff d| ≤ C*(A*(1+G))^10) ∧
      (∀ d, |Q₀.coeff d| ≤ C*(A*(1+G))^10) ∧
      (∀ d, |P.coeff d| ≤ C*(A*(1+G))^10) ∧
      1 ≤ C*(A*(1+G))^10 ∧ G ≤ C*(A*(1+G))^10 := by
  obtain ⟨Cb,hCb,hbcoef⟩ := capped_source_coefficient_bound 1
  obtain ⟨CQ,hCQ,hQcoef⟩ := capped_source_coefficient_bound 2
  obtain ⟨CP,hCP,hPcoef⟩ :=
    Submission.Lib.K4PolynomialRemezThree.exists_coefficient_bound_on_unit_cube 3 q
  let C := 1+CP+Cb*5*128^3+CQ*8*192^6
  have hC : 1 ≤ C := by dsimp only [C]; nlinarith
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ S hpos Z ξ a A η G b Q₀ P hA hη hη1 hG hb hQ hP ha hcap hbox hheight hres hPot hDisc
  have hA0 : 0 < A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hT1 : 1 ≤ A*(1+G) := by nlinarith
  have hT0 : 0 ≤ A*(1+G) := by positivity
  have hAT : A ≤ A*(1+G) := by nlinarith
  have hGT : G ≤ A*(1+G) := by nlinarith
  have hTpow (j : ℕ) (hj : j ≤ 10) : (A*(1+G))^j ≤ (A*(1+G))^10 :=
    pow_le_pow_right₀ hT1 hj
  have hpowA (j : ℕ) : A^j ≤ (A*(1+G))^j := pow_le_pow_left₀ hA0.le hAT j
  have hpointB (z : Ω) (hz : z ∈ S) : |eval (Z z) b| ≤ 3*A+2*A*G := by
    have hr := hres z hz
    have hd := hDisc (Z z) (hbox z hz)
    let slope := 2*a*ξ z+eval (Z z) b
    let residual := a*(ξ z)^2+eval (Z z) b*ξ z+eval (Z z) (Q₀-P)
    have heq : slope^2 = ((eval (Z z) b)^2-4*a*eval (Z z) (Q₀-P))+4*a*residual := by
      dsimp only [slope,residual]
      ring
    have hmul : |4*a*residual| ≤ 4*A := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<4)]
      have hh := mul_le_mul ha hr (abs_nonneg _) hA0.le
      have hηA := mul_le_mul_of_nonneg_left hη1 hA0.le
      dsimp only [residual] at *
      nlinarith only [hh,hηA]
    have hs2 : slope^2 ≤ 5*A := by
      have hh := (le_abs_self ((eval (Z z) b)^2-4*a*eval (Z z) (Q₀-P))).trans hd
      have ht := (le_abs_self (4*a*residual)).trans hmul
      linarith only [heq,hh,ht]
    have hs : |slope| ≤ 3*A := by nlinarith [sq_abs slope,abs_nonneg slope]
    have hx := hheight z hz
    have hax : |2*a*ξ z| ≤ 2*A*G := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<2)]
      gcongr
    calc
      _ = |slope-2*a*ξ z| := by congr 1; dsimp only [slope]; ring
      _ ≤ |slope|+|2*a*ξ z| := abs_sub _ _
      _ ≤ _ := add_le_add hs hax
  have hpointQ (z : Ω) (hz : z ∈ S) :
      |eval (Z z) Q₀| ≤ A+1+A*G^2+(3*A+2*A*G)*G := by
    have hid : eval (Z z) Q₀ =
        (a*(ξ z)^2+eval (Z z) b*ξ z+eval (Z z) (Q₀-P))+
          eval (Z z) P-a*(ξ z)^2-eval (Z z) b*ξ z := by rw [eval_sub]; ring
    have haξ : |a*(ξ z)^2| ≤ A*G^2 := by rw [abs_mul,abs_pow]; gcongr; exact hheight z hz
    have hbξ : |eval (Z z) b*ξ z| ≤ (3*A+2*A*G)*G := by
      rw [abs_mul]
      exact mul_le_mul (hpointB z hz) (hheight z hz) (abs_nonneg _) (by positivity)
    have hr := (hres z hz).trans hη1
    have hp := hPot (Z z) (hbox z hz)
    let rr := a*(ξ z)^2+eval (Z z) b*ξ z+eval (Z z) (Q₀-P)
    rw [hid]
    have htri1 := abs_sub (rr+eval (Z z) P-a*(ξ z)^2) (eval (Z z) b*ξ z)
    have htri2 := abs_sub (rr+eval (Z z) P) (a*(ξ z)^2)
    have htri3 := abs_add_le rr (eval (Z z) P)
    dsimp only [rr] at htri1 htri2 htri3
    nlinarith only [htri1,htri2,htri3,hr,hp,haξ,hbξ]
  have hBsmall : 3*A+2*A*G ≤ 5*(A*(1+G)) := by nlinarith
  have hQsmall : A+1+A*G^2+(3*A+2*A*G)*G ≤ 8*(A*(1+G))^2 := by
    have hh : 0 ≤ A*G := by positivity
    have hhh : 0 ≤ (A-1)*(1+G)^2 := by positivity
    nlinarith [sq_nonneg G]
  have hBbound : Cb*(64*(A+1))^3*(3*A+2*A*G) ≤
      (Cb*5*128^3)*(A*(1+G))^10 := by
    calc
      _ ≤ Cb*(128*A)^3*(5*(A*(1+G))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith only [hA] : 64*(A+1) ≤ 128*A) 3) hCb.le)
          hBsmall (by positivity) (by positivity)
      _ ≤ Cb*(128*(A*(1+G)))^3*(5*(A*(1+G))) := by gcongr
      _ = (Cb*5*128^3)*(A*(1+G))^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTpow 4 (by norm_num)) (by positivity)
  have hQbound : CQ*(96*(A+1))^6*
      (A+1+A*G^2+(3*A+2*A*G)*G) ≤ (CQ*8*192^6)*(A*(1+G))^10 := by
    calc
      _ ≤ CQ*(192*A)^6*(8*(A*(1+G))^2) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by linarith only [hA] : 96*(A+1) ≤ 192*A) 6) hCQ.le)
          hQsmall (by positivity) (by positivity)
      _ ≤ CQ*(192*(A*(1+G)))^6*(8*(A*(1+G))^2) := by gcongr
      _ = (CQ*8*192^6)*(A*(1+G))^8 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hTpow 8 (by norm_num)) (by positivity)
  have hCbC : Cb*5*128^3 ≤ C := by dsimp only [C]; nlinarith
  have hCQC : CQ*8*192^6 ≤ C := by dsimp only [C]; nlinarith
  have hCPC : CP ≤ C := by dsimp only [C]; nlinarith
  have hT10 : 1 ≤ (A*(1+G))^10 := one_le_pow₀ hT1
  refine ⟨?_,?_,?_,one_le_mul_of_one_le_of_one_le hC hT10,?_⟩
  · intro d
    have hh := hbcoef μ S hpos Z A _ hA0 (by positivity) hcap hbox b hb hpointB d
    norm_num only [Nat.cast_one,one_add_one_eq_two,Nat.reduceMul] at hh
    exact hh.trans (hBbound.trans (mul_le_mul_of_nonneg_right hCbC (by positivity)))
  · intro d
    have hh := hQcoef μ S hpos Z A _ hA0 (by positivity) hcap hbox Q₀ hQ hpointQ d
    norm_num only [Nat.cast_ofNat,Nat.reduceMul] at hh
    exact hh.trans (hQbound.trans (mul_le_mul_of_nonneg_right hCQC (by positivity)))
  · intro d
    calc
      _ ≤ CP*A := hPcoef P hP A hA0.le hPot d
      _ ≤ CP*(A*(1+G))^10 := mul_le_mul_of_nonneg_left (hAT.trans ((by simpa using hTpow 1 (by norm_num)))) hCP.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hCPC (by positivity)
  · have hT10' : A*(1+G) ≤ (A*(1+G))^10 := by simpa only [pow_one] using hTpow 1 (by norm_num)
    exact hGT.trans (hT10'.trans (le_mul_of_one_le_left (by positivity) hC))

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine
