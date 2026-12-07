import Submission.Obl.Mazur__no_stable_cyclic_subgroup.OddCoordinates
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
namespace OddCoordinates
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open Submission.Lib.TateNormalForm
variable {E : WeierstrassCurve ℚ} [DecidableEq K]
private theorem gal_multiples {P : Geom E} {N : ℕ} (hn : addOrderOf P = N)
    (hp : 0 < N) (hs : Stable P) (σ : K ≃ₐ[ℚ] K) :
    ∃ k : Fin N, N.Coprime k.val ∧ ∀ i : ℕ, σ (x P i) = x P (i*k.val) := by
  obtain ⟨k,hk,he⟩ := hs.multiplier hn hp σ
  exact ⟨k,hk,fun i => by simp only [x, gal_x, map_nsmul, he, mul_smul]⟩
/-- The trace of the two order-five parameters, shifted so its zero is a cusp. -/
private noncomputable def traceFive (E : WeierstrassCurve ℚ) (r s : K) : K :=
  (4*(s^2+s*r+r^2)+(E.b₂ : K)*(r+s)+2*(E.b₄ : K))/(s-r)^2 - 11
omit [DecidableEq K] in
private theorem traceFive_symm (r s : K) : traceFive E r s = traceFive E s r := by
  unfold traceFive
  rw [sub_sq_comm r s]
  ring
theorem param_five [E.IsElliptic] {P : Geom E} (hn : addOrderOf P = 5) (hs : Stable P) :
    ∃ s : ℚ, s ≠ 0 ∧ E.j * s = (s^2+10*s+5)^3 := by
  have ho : 4 < addOrderOf P := by omega
  have hfix (σ : K ≃ₐ[ℚ] K) :
      σ (traceFive E (x P 1) (x P 2)) = traceFive E (x P 1) (x P 2) := by
    obtain ⟨k,hk,ex⟩ := gal_multiples hn (by decide) hs σ
    simp only [traceFive, map_sub, map_div₀, map_pow, map_mul, map_add, map_ofNat,
      map_ratCast, ex]
    change traceFive E (x P (1*k.val)) (x P (2*k.val)) = traceFive E (x P 1) (x P 2)
    have perm (k : Fin 5) (hk : Nat.Coprime 5 k.val) :
        ((1*k.val)%5 = 1%5 ∨ (1*k.val+1)%5 = 0) ∧ ((2*k.val)%5 = 2%5 ∨ (2*k.val+2)%5 = 0) ∨
        ((1*k.val)%5 = 2%5 ∨ (1*k.val+2)%5 = 0) ∧ ((2*k.val)%5 = 1%5 ∨ (2*k.val+1)%5 = 0) := by
      revert k; decide
    rcases perm k hk with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rw [x_congr hn h1, x_congr hn h2]
    exact traceFive_symm _ _
  obtain ⟨s,hs'⟩ := rat_of_fixed _ hfix
  have hg := (model_equations ho).1
  have ht : third P = 1 := by
    rw [third, x_congr (P := P) (i := 3) (j := 2) hn (by decide), div_self hg]
  let b := beta P
  have hb : b ≠ 0 := beta_ne ho
  have hM := tate_model ho
  rw [ht,mul_one] at hM
  have htrace : (s : K) = 4*(1+(model P).a₂+(model P).a₄)-11 := by
    rw [hs']
    unfold traceFive model gap cubic WeierstrassCurve.baseChange
    have cast (q : ℚ) : algebraMap ℚ K q = (q : K) := by
      simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
    rw [map_b₂, map_b₄, cast, cast]
    change x P 2 - x P 1 ≠ 0 at hg
    field_simp
    ring
  have hsb : (s : K) = b - 1/b - 11 := by
    rw [htrace, hM]
    change 4*(1+(cubic (tateCurve b b) 0 b).a₂+(cubic (tateCurve b b) 0 b).a₄)-11 = _
    simp only [cubic, tateCurve, b₂, b₄]
    field_simp
    ring
  have hD : (tateCurve b b).Δ = b^6 * (s : K) := by
    rw [tate_discriminant, hsb]
    field_simp
    ring
  have h4 : (tateCurve b b).c₄ = b^2 * ((s : K)^2+10*s+5) := by
    rw [hsb]
    simp only [tateCurve,c₄,b₂,b₄]
    field_simp
    ring
  have hu := tate_disc_ne (P := P) ho
  have hj := j_tate (P := P) ho
  dsimp only at hj
  rw [ht,mul_one] at hu hj
  change (tateCurve b b).Δ ≠ 0 at hu
  change (E.j : K)*(tateCurve b b).Δ = (tateCurve b b).c₄^3 at hj
  rw [hD] at hu hj
  rw [h4] at hj
  refine ⟨s,fun he => hu (by simp [he]),?_⟩
  have hh : (E.j : K)*s = ((s : K)^2+10*s+5)^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 6 hb)
    linear_combination hj
  exact_mod_cast hh
/-- With x(P), x(2P), x(3P) normalized to 0, 1, 1/d, multiplication by
two cycles the three generator abscissas of a cyclic group of order seven. -/
noncomputable def dSeven (P : Geom E) : K := gap P / (x P 3 - x P 1)
theorem dSeven_ne {P : Geom E} (hn : addOrderOf P = 7) : dSeven P ≠ 0 ∧ dSeven P ≠ 1 := by
  have h13 : x P 3 - x P 1 ≠ 0 := sub_ne_zero.mpr
    (x_ne (P := P) (i := 1) (j := 3) (by decide) (by decide) (by omega)).symm
  have h23 : x P 2 ≠ x P 3 := x_ne (by decide) (by decide) (by omega)
  refine ⟨div_ne_zero (model_equations (P := P) (by omega)).1 h13, ?_⟩
  intro he
  exact h23 (sub_left_inj.mp ((div_eq_one_iff_eq h13).mp he))
noncomputable def traceSeven (d : K) : K := (d^3-8*d^2+5*d+1)/(d*(d-1))
omit [DecidableEq K] in
private theorem traceSeven_rotate {d : K} (hd : d ≠ 0) (hd' : d ≠ 1) :
    traceSeven ((d-1)/d) = traceSeven d ∧ traceSeven (1/(1-d)) = traceSeven d := by
  have h1 := sub_ne_zero.mpr hd'
  have h2 := sub_ne_zero.mpr hd'.symm
  have h3 : (d-1)/d - 1 ≠ 0 := by
    intro h
    have h' := (div_eq_one_iff_eq hd).mp (sub_eq_zero.mp h)
    exact one_ne_zero (by linear_combination -h')
  have h4 : 1/(1-d)-1 ≠ 0 := by
    intro h
    have h' := (div_eq_one_iff_eq h2).mp (sub_eq_zero.mp h)
    exact hd (by linear_combination h')
  constructor <;> unfold traceSeven <;> field_simp <;> ring_nf
  field_simp
theorem dSeven_rotate {P : Geom E} (hn : addOrderOf P = 7) :
    dSeven (2 • P) = (dSeven P-1)/dSeven P ∧ dSeven (3 • P) = 1/(1-dSeven P) := by
  have h12 := x_ne (P := P) (i := 1) (j := 2) (by decide) (by decide) (by omega)
  have h13 := x_ne (P := P) (i := 1) (j := 3) (by decide) (by decide) (by omega)
  have h23 := x_ne (P := P) (i := 2) (j := 3) (by decide) (by decide) (by omega)
  have hx (a b : ℕ) : x (a • P) b = x P (b*a) := by rw [x, ← mul_smul]
  constructor <;> simp only [dSeven, gap,hx,Nat.reduceMul]
  · rw [x_congr (i := 4) (j := 3) hn (by decide), x_congr (i := 6) (j := 1) hn (by decide)]
    field_simp [sub_ne_zero.mpr h12, sub_ne_zero.mpr h12.symm,
      sub_ne_zero.mpr h13, sub_ne_zero.mpr h13.symm]
    ring
  · rw [x_congr (i := 6) (j := 1) hn (by decide), x_congr (i := 9) (j := 2) hn (by decide)]
    have h : 1-(x P 2-x P 1)/(x P 3-x P 1) ≠ 0 := by
      intro he
      have e := (div_eq_one_iff_eq (sub_ne_zero.mpr h13.symm)).mp (sub_eq_zero.mp he).symm
      exact h23 (sub_left_inj.mp e)
    field_simp [sub_ne_zero.mpr h13.symm,sub_ne_zero.mpr h23,sub_ne_zero.mpr h23.symm]
    ring
private theorem conjugate_seven {P : Geom E} (hn : addOrderOf P = 7) (hs : Stable P)
    (σ : K ≃ₐ[ℚ] K) :
    σ (dSeven P) = dSeven P ∨ σ (dSeven P) = dSeven (2 • P) ∨ σ (dSeven P) = dSeven (3 • P) := by
  obtain ⟨k,hk,ex⟩ := gal_multiples hn (by decide) hs σ
  have hu : ∀ k : Fin 7, Nat.Coprime 7 k.val → ∃ j : Fin 4,
      0 < j.val ∧ ∀ i : Fin 4,
      (i.val*k.val)%7 = (i.val*j.val)%7 ∨ (i.val*k.val+i.val*j.val)%7 = 0 := by decide
  obtain ⟨j,hj,hij⟩ := hu k hk
  have he : σ (dSeven P) = dSeven (j.val • P) := by
    simp only [dSeven,gap,map_div₀,map_sub,ex]
    have hx (n : ℕ) : x (j.val • P) n = x P (n*j.val) := by rw [x,← mul_smul]
    rw [hx,hx,hx, x_congr (i := 1*k.val) (j := 1*j.val) hn (hij 1),
      x_congr (i := 2*k.val) (j := 2*j.val) hn (hij 2),
      x_congr (i := 3*k.val) (j := 3*j.val) hn (hij 3)]
  fin_cases j <;> simp_all
theorem seven_coefficients {P : Geom E} (hn : addOrderOf P = 7) :
    let d := dSeven P
    third P = 1/d ∧ beta P = d^2*(d-1) := by
  let d := dSeven P
  have ho : 4 < addOrderOf P := by omega
  have h0 : d ≠ 0 := (dSeven_ne hn).1
  have hk : third P = 1/d := by simp [third,d,dSeven,one_div]
  have hb : beta P = d^2*(d-1) := by
    have h := (model_equations (P := P) ho).2.2.2.2
    rw [x_congr (i := 4) (j := 3) hn (by decide)] at h
    change (third P)^2 * third P = 4*(model P).a₆*(1-third P) at h
    rw [hk] at h
    field_simp at h
    unfold beta
    apply (div_eq_iff (mul_ne_zero (by norm_num) (model_equations ho).2.1)).mpr
    linear_combination h
  exact ⟨hk,hb⟩
theorem param_seven [E.IsElliptic] {P : Geom E} (hn : addOrderOf P = 7) (hs : Stable P) :
    ∃ t : ℚ, t ≠ 0 ∧ (t : K) = traceSeven (dSeven P) ∧
      E.j*t = (t^2+13*t+49)*(t^2+5*t+1)^3 := by
  let d := dSeven P
  obtain ⟨h0,h1⟩ := dSeven_ne hn
  change d ≠ 0 at h0
  change d ≠ 1 at h1
  have hd := sub_ne_zero.mpr h1
  have ho : 4 < addOrderOf P := by omega
  have hfix (σ : K ≃ₐ[ℚ] K) : σ (traceSeven d) = traceSeven d := by
    have he : σ (traceSeven d) = traceSeven (σ d) := by simp only [traceSeven,map_div₀,map_sub,map_add,map_mul,map_pow,map_one,map_ofNat]
    rw [he]
    rcases conjugate_seven hn hs σ with h | h | h
    · rw [show σ d = d from h]
    · rw [show σ d = dSeven (2 • P) from h, (dSeven_rotate hn).1]
      exact (traceSeven_rotate h0 h1).1
    · rw [show σ d = dSeven (3 • P) from h, (dSeven_rotate hn).2]
      exact (traceSeven_rotate h0 h1).2
  obtain ⟨t,ht⟩ := rat_of_fixed _ hfix
  obtain ⟨hk,hb⟩ := seven_coefficients hn
  change third P = 1/d at hk
  change beta P = d^2*(d-1) at hb
  have hc : beta P * third P = d*(d-1) := by rw [hb,hk]; field_simp
  let T := tateCurve (d^2*(d-1)) (d*(d-1))
  let D := d*(d-1)
  have hD : T.Δ = D^8*t := by
    change (tateCurve _ _).Δ = _
    rw [tate_discriminant, ht]
    simp only [D,traceSeven]
    field_simp
    ring
  have h4 : T.c₄ = (d^2-d+1) * (d*(d-1))^2 * ((t : K)^2+5*t+1) := by
    rw [ht]
    simp only [T,traceSeven,tateCurve,c₄,b₂,b₄]
    field_simp
    ring
  have h13 : (d^2-d+1)^3 = D^2 * ((t : K)^2+13*t+49) := by
    rw [ht]
    simp only [D,traceSeven]
    field_simp
    ring
  have hu := tate_disc_ne (P := P) ho
  have hj := j_tate (P := P) ho
  dsimp only at hj
  rw [hc,hb] at hu hj
  change T.Δ ≠ 0 at hu
  change (E.j : K)*T.Δ = T.c₄^3 at hj
  rw [hD] at hu hj
  simp only [h4,mul_pow,h13] at hj
  have HH : (E.j : K)*t = ((t : K)^2+13*t+49)*(t^2+5*t+1)^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 8 (mul_ne_zero h0 hd : D ≠ 0))
    dsimp only [D] at hj ⊢
    linear_combination hj
  exact ⟨t,fun he => hu (by simp [he]),ht,by exact_mod_cast HH⟩
end OddCoordinates
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
