import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Stable
import Submission.Obl.Mazur__no_stable_cyclic_subgroup.Kummer
namespace Submission.Obl.Mazur__no_stable_cyclic_subgroup
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {E : WeierstrassCurve ℚ} [DecidableEq K]
omit [DecidableEq K] in
/-- Two nonzero geometric points with the same x-coordinate differ by sign. -/
theorem eq_or_neg_of_x {P Q : Geom E} (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x,y,h⟩
  · exact (hp rfl).elim
  rcases Q with _ | ⟨u,v,g⟩
  · exact (hq rfl).elim
  exact X_eq_iff.mp he
/-- Normalize the x-line of a stable cyclic four-subgroup: the involution has coordinate
zero and a generator has coordinate one. The duplication map then has just one parameter. -/
structure FourModel (R : Geom E) where
  r : ℚ
  d : ℚ
  A : ℚ
  d_ne : d ≠ 0
  disc : A^2 ≠ 4
  origin : (r : K) = (R+R).xRep 0
  scale : (d : K) = R.xRep 0 - r
  coeffA : translatedA (E.baseChange K) r = (A : K)*d
  coeffB : translatedB (E.baseChange K) r = (d : K)^2
  two_ne : R+R ≠ 0
  four_eq : (R+R)+(R+R) = 0
theorem fourModel_exists [E.IsElliptic] {R : Geom E} (hR : addOrderOf R = 4) (hs : Stable R) :
    Nonempty (FourModel R) := by
  let T := R+R
  have hT : addOrderOf T = 2 := by
    rw [show T = 2 • R from (two_nsmul R).symm, addOrderOf_nsmul_of_dvd (by decide) (by rw [hR]; decide), hR]
  have ht : T ≠ 0 := fun he => by simp [he] at hT
  have ht2 : T+T = 0 := by rw [← two_nsmul, ← hT, addOrderOf_nsmul_eq_zero]
  have hst : Stable T := by simpa only [T, two_nsmul] using hs.nsmul 2
  obtain ⟨r,hr⟩ := hst.rat_x hT (by decide) (by decide)
  obtain ⟨x,hx⟩ := hs.rat_x hR (by decide) (by decide)
  let d := x-r
  let a := translatedA E r
  have hd : (d : K) = R.xRep 0-r := by simp [d, hx]
  have ha : (a : K) = translatedA (E.baseChange K) r := by
    simp [a, translatedA, WeierstrassCurve.baseChange]
  have hb : translatedB (E.baseChange K) r = (d : K)^2 := by
    have he := translated_double ht ht2 (P := R) ht
    dsimp only at he
    rw [← show T = R+R from rfl, sub_self, mul_zero, ← hr, ← hd, eq_comm, sq_eq_zero_iff,
      sub_eq_zero] at he
    exact he.symm
  have hdisc := translated_discriminant ht ht2
  dsimp only at hdisc
  rw [← hr,hb,← ha] at hdisc
  have hΔ : (E.baseChange K).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, map_Δ]
    exact (map_ne_zero _).mpr E.isUnit_Δ.ne_zero
  have hd₀ : d ≠ 0 := by
    intro he
    apply hΔ
    simp [hdisc, he]
  have hdk : (d : K) ≠ 0 := by exact_mod_cast hd₀
  refine ⟨⟨r,d,a/d,hd₀,?_,hr,hd,?_,hb,ht,ht2⟩⟩
  · intro he
    have he' : a^2 = 4*d^2 := by rwa [div_pow, div_eq_iff (pow_ne_zero 2 hd₀)] at he
    have he'' : (a : K)^2 = 4*(d : K)^2 := by exact_mod_cast he'
    exact hΔ (by rw [hdisc, he'', sub_self, mul_zero])
  · rw [← ha, Rat.cast_div, div_mul_cancel₀ _ hdk]
namespace FourModel
variable {R : Geom E} (M : FourModel R)
/-- The normalized x-coordinate of an affine point. Its use at infinity is avoided. -/
noncomputable def coord (P : Geom E) : K := (P.xRep 0 - M.r) / M.d
theorem one_coord : M.coord R = 1 := by
  rw [coord, ← M.scale, div_self (by exact_mod_cast M.d_ne)]
theorem neg_coord (P : Geom E) : M.coord (-P) = M.coord P := by simp [coord]
theorem gal_coord (σ : K ≃ₐ[ℚ] K) (P : Geom E) :
    σ (M.coord P) = M.coord (Point.map σ.toAlgHom P) := by simp [coord, gal_x]
theorem rat_coord {P : Geom E} (h : ∃ x : ℚ, (x : K) = P.xRep 0) :
    ∃ x : ℚ, (x : K) = M.coord P := by
  obtain ⟨x,hx⟩ := h
  exact ⟨(x-M.r)/M.d, by simp [coord,hx]⟩
theorem coord_double {P : Geom E} (hp : P+P ≠ 0) :
    4*(M.coord P)*((M.coord P)^2+M.A*(M.coord P)+1)*M.coord (P+P) = ((M.coord P)^2-1)^2 := by
  have he := translated_double M.two_ne M.four_eq hp
  dsimp only at he
  rw [← M.origin, M.coeffA, M.coeffB] at he
  unfold coord
  have hd : (M.d : K) ≠ 0 := by exact_mod_cast M.d_ne
  field_simp
  linear_combination he
theorem coord_add_two {P : Geom E} (hp : P ≠ 0) (hx : P.xRep 0 ≠ (R+R).xRep 0) :
    M.coord (P+(R+R)) * M.coord P = 1 := by
  have he := translated_add_two M.two_ne M.four_eq hp hx
  rw [← M.origin, M.coeffB] at he
  unfold coord
  have hd : (M.d : K) ≠ 0 := by exact_mod_cast M.d_ne
  field_simp
  exact he
/-- A congruence of multipliers up to sign gives the same normalized coordinate. -/
theorem coord_nsmul_congr {P : Geom E} {N i j : ℕ} (hn : addOrderOf P = N)
    (h : i % N = j % N ∨ (i+j) % N = 0) : M.coord (i • P) = M.coord (j • P) := by
  rcases h with he | he
  · rw [(nsmul_inj_mod.mpr (hn ▸ he) : i • P = j • P)]
  · have hz : (i+j) • P = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (hn ▸ Nat.dvd_of_mod_eq_zero he)
    rw [add_nsmul] at hz
    rw [eq_neg_of_add_eq_zero_left hz, M.neg_coord]
/-- The elementary symmetric functions of a pair of generator coordinates descend
when multiplication by every unit preserves the pair up to signs. -/
theorem rat_pair {P : Geom E} {N : ℕ} (hN : addOrderOf P = N) (hp : 0 < N) (hs : Stable P)
    (j : ℕ)
    (hu : ∀ k : Fin N, N.Coprime k.val →
      let rel (a b : ℕ) := a % N = b % N ∨ (a+b) % N = 0
      (rel k 1 ∧ rel (j*k) j) ∨ (rel k j ∧ rel (j*k) 1)) :
    ∃ s p : ℚ, (s : K) = M.coord P + M.coord (j • P) ∧
      (p : K) = M.coord P * M.coord (j • P) := by
  have hperm (σ : K ≃ₐ[ℚ] K) :
      (σ (M.coord P) = M.coord P ∧ σ (M.coord (j • P)) = M.coord (j • P)) ∨
      (σ (M.coord P) = M.coord (j • P) ∧ σ (M.coord (j • P)) = M.coord P) := by
    obtain ⟨k,hk,he⟩ := hs.multiplier hN hp σ
    rw [M.gal_coord, M.gal_coord, map_nsmul, he, ← mul_smul]
    rcases hu k hk with h | h
    · left
      exact ⟨by simpa only [one_nsmul] using M.coord_nsmul_congr hN h.1,
        M.coord_nsmul_congr hN h.2⟩
    · right
      exact ⟨M.coord_nsmul_congr hN h.1, by simpa only [one_nsmul] using M.coord_nsmul_congr hN h.2⟩
  obtain ⟨s,hs⟩ := rat_of_fixed (M.coord P + M.coord (j • P)) (fun σ => by
    rw [map_add]
    rcases hperm σ with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h,h']; ring)
  obtain ⟨p,hp⟩ := rat_of_fixed (M.coord P * M.coord (j • P)) (fun σ => by
    rw [map_mul]
    rcases hperm σ with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rw [h,h']; ring)
  exact ⟨s,p,hs,hp⟩
end FourModel
end Submission.Obl.Mazur__no_stable_cyclic_subgroup
