import Submission.Obl.Mazur__raynaud_faithfully_flat_at_five.Primitive
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
variable {A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
/-- A uniform bound on the loss of divisibility under the map between
lattices. A multiple of a linear retraction gives such a bound. -/
def DivisibilityBound (φ : B →+* A) (c : ℕ) : Prop :=
  ∀ n b, (5 : A) ^ (c+n) ∣ φ b → (5 : B) ^ n ∣ b
lemma DivisibilityBound.boundedFifths {φ : B →+* A} {c : ℕ} (h : DivisibilityBound φ c)
    {x : B} (hx : (5 : A) ∣ φ x) : BoundedFifths x := by
  obtain ⟨v, hv⟩ := hx
  refine ⟨c, fun n ↦ h n _ ⟨v ^ n, ?_⟩⟩
  simp only [map_mul, map_pow, map_ofNat, hv, mul_pow, pow_add]
  ring
private lemma cancel_five_power [HasUniqueDiv B] (n : ℕ) {a b : B}
    (h : 5^n*a = 5^n*b) : a = b := by
  apply nsmul_right_injective (M := B) (n := 5^n) (by positivity)
  simpa only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using h
private lemma dvd_cancel_five_power [HasUniqueDiv B] {i j : ℕ} {b : B}
    (h : (5 : B)^(i+j) ∣ 5^i * b) : (5 : B)^j ∣ b := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, cancel_five_power i (by rw [ha, pow_add, mul_assoc])⟩
private lemma congr_pow_five {a b : B} {k : ℕ} (hab : (5 : B)^(k+1) ∣ a-b) :
    (5 : B)^(k+2) ∣ a^5-b^5 := by
  obtain ⟨t, ht⟩ := hab
  let v := (5 : B)^k*t
  have ha : a = b + 5*v := by dsimp [v]; rw [pow_succ] at ht; linear_combination ht
  refine ⟨t*(b^4+10*b^3*v+50*b^2*v^2+125*b*v^3+125*v^4), ?_⟩
  rw [ha, pow_add]
  dsimp [v]
  ring
private lemma congr_pow_five_pow {a b : B} (hab : (5 : B) ∣ a-b) (e : ℕ) :
    (5 : B)^(e+1) ∣ a^(5^e)-b^(5^e) := by
  induction e with
  | zero => simpa using hab
  | succ e ih => simpa only [pow_succ (5 : ℕ), pow_mul] using congr_pow_five ih
private lemma five_linear_term {z : B} {k : ℕ} (hz : (5 : B)^(k+1) ∣ z) :
    (5 : B)^(k+3) ∣ (1+z)^5-1-5*z := by
  obtain ⟨t, rfl⟩ := hz
  let v := (5 : B)^k*t
  refine ⟨(5:B)^k*t^2*(2+10*v+25*v^2+25*v^3), ?_⟩
  dsimp [v]
  rw [pow_add, pow_succ]
  ring
private lemma linear_term_pow {a : B} {k : ℕ} (ha : (5 : B)^(k+1) ∣ a-1) (e : ℕ) :
    (5 : B)^(e+k+2) ∣ a^(5^e)-1-5^e*(a-1) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have ha' : (5 : B)^(e+k+1) ∣ a^(5^e)-1 := by
      convert dvd_add ((pow_dvd_pow (5 : B) (show e+k+1 ≤ e+k+2 by omega)).trans ih)
        (show (5 : B)^(e+k+1) ∣ 5^e*(a-1) by
          rw [show e+k+1=e+(k+1) by omega, pow_add]
          exact mul_dvd_mul_left _ ha) using 1
      ring
    have h := five_linear_term ha'
    have hi : (5 : B)^(e+1+k+2) ∣ 5*(a^(5^e)-1-5^e*(a-1)) := by
      rw [show e+1+k+2=1+(e+k+2) by omega, pow_add, pow_one]
      exact mul_dvd_mul_left _ ih
    convert dvd_add (show (5:B)^(e+1+k+2) ∣ (1+(a^(5^e)-1))^5-1-5*(a^(5^e)-1) by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h) hi using 1
    rw [pow_succ (5 : ℕ), pow_mul, pow_succ (5 : B)]
    ring
/-- A multiplicative character modulo five that becomes trivial in the larger
lattice is trivial. Taking successive fifth powers first gives an additive
character. The linear term of the power map then improves the approximation
to the original character by one power of five. -/
theorem five_dvd_of_groupLike [HasUniqueDiv A] [HasUniqueDiv B] [HasUniqueDiv D]
    (unitB : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : B))
    (unitD : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : D))
    (Δ l r : B →+* D) (tensor : ∀ b, (5 : D) ∣ l b * r b → (5 : B) ∣ b)
    (φ : B →+* A) (c : ℕ) (bound : DivisibilityBound φ c) (g : B)
    (hg : (5 : D) ∣ Δ g - l g * r g) (hφ : (5 : A) ∣ φ g - 1) :
    (5 : B) ∣ g-1 := by
  let e := c+1
  have pow_dvd (s : B) (hs : (5 : D) ∣ Δ s - l s * r s) (hφs : (5 : A) ∣ φ s - 1) :
      (5 : B)^(e+1) ∣ s^(5^e)-1 := by
    let y := s^(5^e)-1
    have hy : (5 : A)^(e+1) ∣ φ y := by
      simpa [y] using congr_pow_five_pow hφs e
    have hΔy : (5:D)^(e+1) ∣ Δ y - l y - r y - l y * r y := by
      convert congr_pow_five_pow hs e using 1
      simp only [y, map_sub, map_one, map_pow, mul_pow]
      ring
    have step (j : ℕ) (hj : j+1 ≤ e) (hj' : (5 : B)^(j+1) ∣ y) : (5 : B)^(j+2) ∣ y := by
      obtain ⟨b, hb⟩ := hj'
      have hφb : (5 : A) ∣ φ b := by
        have h := (pow_dvd_pow (5 : A) (show j+1+1 ≤ e+1 by omega)).trans hy
        rw [hb, map_mul, map_pow, map_ofNat] at h
        simpa only [pow_one] using dvd_cancel_five_power (i := j+1) (j := 1) h
      have hbΔ : (5 : D) ∣ Δ b - l b - r b := by
        have h := (pow_dvd_pow (5 : D) (show j+2 ≤ e+1 by omega)).trans hΔy
        rw [hb] at h
        simp only [map_mul, map_pow, map_ofNat] at h
        have hh : (5 : D)^(j+2) ∣ (5^(j+1)*l b)*(5^(j+1)*r b) := by
          refine ⟨5^j*l b*r b, ?_⟩
          rw [pow_succ, pow_succ]
          ring
        have he : (5 : D)^(j+2) ∣ 5^(j+1)*(Δ b - l b - r b) := by
          convert dvd_add h hh using 1
          ring
        simpa only [pow_one] using dvd_cancel_five_power (i := j+1) (j := 1) he
      obtain ⟨v, hv⟩ := five_dvd_of_primitive unitB unitD Δ l r tensor b
        (bound.boundedFifths hφb) hbΔ
      exact ⟨v, by rw [hb, hv, pow_succ (5:B) (j+1), mul_assoc]⟩
    have allj (j : ℕ) (hj : j ≤ e) : (5 : B)^(j+1) ∣ y := by
      induction j with
      | zero =>
        apply bound 1 y
        exact (pow_dvd_pow _ (show c+1 ≤ e+1 by dsimp [e]; omega)).trans hy
      | succ j ih => exact step j hj (ih (by omega))
    exact allj e le_rfl
  have approx (k : ℕ) : ∃ s : B, (5:B) ∣ g-s ∧ (5:A)^(k+1) ∣ φ s-1 := by
    induction k with
    | zero => exact ⟨g, by simp, by simpa using hφ⟩
    | succ k ih =>
      obtain ⟨s, hgs, hs⟩ := ih
      obtain ⟨v, hv⟩ := hgs
      have hsg : s = g-5*v := by linear_combination -hv
      have hΔs : (5 : D) ∣ Δ s - l s * r s := by
        obtain ⟨w, hw⟩ := hg
        refine ⟨w - Δ v + l g * r v + l v * r g - 5*l v*r v, ?_⟩
        rw [hsg]
        simp only [map_sub, map_mul, map_ofNat]
        linear_combination hw
      obtain ⟨b, hb⟩ := pow_dvd s hΔs ((dvd_pow_self _ (by omega)).trans hs)
      have h := linear_term_pow hs e
      have hmap := congrArg φ hb
      simp only [map_mul, map_pow, map_one, map_sub, map_ofNat] at hmap
      rw [hmap] at h
      refine ⟨s-5*b, ⟨v+b, by linear_combination hv⟩, ?_⟩
      apply dvd_cancel_five_power (i := e)
      convert h.neg_right using 1
      simp only [map_sub, map_mul, map_ofNat, pow_succ]
      ring
  obtain ⟨s, hgs, hs⟩ := approx c
  have h : (5 : B)^1 ∣ s-1 := bound 1 _ (by simpa using hs)
  simpa using dvd_add hgs (show (5 : B) ∣ s-1 by simpa using h)
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
