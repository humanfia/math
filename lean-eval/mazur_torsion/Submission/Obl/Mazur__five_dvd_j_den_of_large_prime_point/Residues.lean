import Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point.Coordinates
namespace Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private theorem cast_ne_zero_of_lt {n p : ℕ} (hn : 0 < n) (hlt : n < p) :
    (n : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff n p).mp (Nat.not_dvd_of_pos_of_lt hn hlt)
/-- Two of the first q+1 positive multiples have the same residue abscissa. In the indicated
range their sum and difference are still nonidentity points. -/
theorem exists_residue_collision {q p : ℕ} [NeZero q] (hp : 2*(q+1) < p)
    (x : ZMod p → ZMod q) :
    ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ i - j ≠ 0 ∧ i + j ≠ 0 ∧ x i = x j := by
  let index (k : Fin (q+1)) : ZMod p := (k.val+1 : ℕ)
  obtain ⟨r, s, hrs, hx⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k => x (index k)) (by simp)
  have hn (k : Fin (q+1)) : index k ≠ 0 := cast_ne_zero_of_lt (by omega) (by omega)
  refine ⟨index r, index s, hn r, hn s, sub_ne_zero.mpr ?_, ?_, hx⟩
  · intro he
    have hh := congrArg ZMod.val he
    simp only [index, ZMod.val_natCast_of_lt (show r.val+1 < p by omega),
      ZMod.val_natCast_of_lt (show s.val+1 < p by omega), Nat.add_right_cancel_iff] at hh
    exact hrs (Fin.ext hh)
  · dsimp only [index]
    rw [← Nat.cast_add]
    exact cast_ne_zero_of_lt (by omega) (by omega)
/-- A repeated abscissa in the residue field is a singular abscissa of the cubic. -/
theorem coefficients_of_collision {G K : Type*} [AddCommGroup G] [Field K]
    {a b : K} {x : G → K} (h : AbscissaRelations a b x) (hfour : (4 : K) ≠ 0)
    {i j : G} (hi : i ≠ 0) (hj : j ≠ 0) (hd : i-j ≠ 0) (hs : i+j ≠ 0) (hx : x i = x j) :
    a = -3 * x i ^ 2 ∧ b = 2 * x i ^ 3 := by
  obtain ⟨hu, hv⟩ := h.neighbors i j hi hj hd hs
  rw [← hx] at hu hv
  have he : (3*x i^2 + a)^2 = 0 := by
    linear_combination -hv - 2 * x i * hu
  have he' := sq_eq_zero_iff.mp he
  refine ⟨by linear_combination he', ?_⟩
  apply mul_left_cancel₀ hfour
  linear_combination -hu - 4*x i*he'
/-- In the cuspidal case over F₅ the abscissa of a double is one fourth of the original
nonzero abscissa. After two doublings it returns to its original residue. -/
private theorem no_cuspidal_residues {p : ℕ} [Fact p.Prime] (hp : 12 < p)
    {x : ZMod p → ZMod 5} (h : AbscissaRelations 0 0 x) {k : ZMod p} (hk : k ≠ 0)
    (hx : x k = 1) : False := by
  have hn (m : ℕ) (hm : 0 < m) (hm' : m < p) : (m : ZMod p) * k ≠ 0 :=
    mul_ne_zero (cast_ne_zero_of_lt hm hm') hk
  have htwo : k+k ≠ 0 := by
    simpa only [Nat.cast_ofNat, two_mul] using hn 2 (by omega) (by omega)
  have hfour : (k+k)+(k+k) ≠ 0 := by
    convert hn 4 (by omega) (by omega) using 1
    push_cast
    ring
  have hdiff : (k+k)+(k+k)-k ≠ 0 := by
    convert hn 3 (by omega) (by omega) using 1
    push_cast
    ring
  have hsum : (k+k)+(k+k)+k ≠ 0 := by
    convert hn 5 (by omega) (by omega) using 1
    push_cast
    ring
  have h₁ := h.double k hk htwo
  have h₂ := h.double (k+k) htwo hfour
  have hx₂ : x (k+k) = 4 := by
    simp only [hx] at h₁
    linear_combination (norm := (ring_nf; simp [show (15 : ZMod 5) = 0 by decide])) 4*h₁
  have hx₄ : x ((k+k)+(k+k)) = 1 := by
    rw [hx₂] at h₂
    linear_combination (norm := (ring_nf; simp [show (255 : ZMod 5) = 0 by decide])) h₂
  have ha := (coefficients_of_collision h (by decide) hfour hk hdiff hsum (hx₄.trans hx.symm)).1
  rw [hx₄] at ha
  exact (by decide : (0 : ZMod 5) ≠ -3 * 1^2) ha
/-- The abscissas of a subgroup of prime order p > 12 cannot satisfy all three conditions
in F₅: the short-form identities, a defined finite j-invariant, and a normalized
nonzero abscissa. The j-invariant condition here is the cross-multiplied identity. -/
theorem no_normalized_residues_at_five {p : ℕ} [Fact p.Prime] (hp : 12 < p)
    {a b j : ZMod 5} {x : ZMod p → ZMod 5} (h : AbscissaRelations a b x)
    (hj : j * (4*a^3 + 27*b^2) = 6912*a^3) {k : ZMod p} (hk : k ≠ 0) (hx : x k = 1) :
    False := by
  obtain ⟨i, l, hi, hl, hd, hs, he⟩ := exists_residue_collision (q := 5) (by omega) x
  obtain ⟨ha, hb⟩ := coefficients_of_collision h (by decide) hi hl hd hs he
  have hΔ : 4*a^3 + 27*b^2 = 0 := by rw [ha, hb]; ring
  rw [hΔ, mul_zero, eq_comm] at hj
  have ha₀ : a = 0 := by
    have := (mul_eq_zero.mp hj).resolve_left (by decide)
    exact eq_zero_of_pow_eq_zero this
  have hb₀ : b = 0 := by
    simp only [ha₀, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add] at hΔ
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hΔ).resolve_left (by decide))
  rw [ha₀, hb₀] at h
  exact no_cuspidal_residues hp h hk hx
end Submission.Obl.Mazur__five_dvd_j_den_of_large_prime_point
