import Mathlib
namespace Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
open PowerSeries
variable {B D : Type*} [CommRing B] [CommRing D]
/-- A bound on the denominators of all powers of x/5. -/
def BoundedFifths (x : B) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, (5 : B) ^ n ∣ 5 ^ c * x ^ n
private lemma cancel_nat [HasUniqueDiv B] (n : ℕ) (hn : n ≠ 0) {x y : B}
    (h : n * x = n * y) : x = y :=
  nsmul_right_injective hn (by simpa only [nsmul_eq_mul] using h)
private lemma cancel_fives [HasUniqueDiv B] (n : ℕ) {x y : B}
    (h : 5 ^ n * x = 5 ^ n * y) : x = y := by
  apply cancel_nat (5 ^ n) (by positivity)
  simpa using h
private lemma factorial_dvd (hunit : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : B)) (n j : ℕ)
    (h : multiplicity 5 n.factorial + j ≤ n) : (n.factorial : B) * 5 ^ j ∣ (5 : B) ^ n := by
  obtain ⟨m, hm, h5m⟩ := (Nat.finiteMultiplicity_iff.mpr
    ⟨(by decide : (5 : ℕ) ≠ 1), Nat.factorial_pos n⟩).exists_eq_pow_mul_and_not_dvd
  have he : (n.factorial : B) * 5 ^ j = (5 : B) ^ (multiplicity 5 n.factorial + j) * m := by
    conv_lhs => rw [hm, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [pow_add]
    ring
  rw [he]
  exact (mul_dvd_mul_left _ (isUnit_iff_dvd_one.mp (hunit m h5m))).trans
    (by simpa using (pow_dvd_pow (5 : B) h))
private lemma factorial_bound (n : ℕ) (hn : n ≠ 0) :
    4 * multiplicity 5 n.factorial < n := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact sub_one_mul_multiplicity_factorial_lt_of_ne_zero 5 hn
/-- Coefficients of s exp(tx), in an integral ring where division by factorials
need not exist. -/
private def ExpCoeffs (x s : B) (f : PowerSeries B) : Prop :=
  ∀ n : ℕ, (n.factorial : B) * coeff n f = s * x ^ n
private lemma expCoeffs_exists {x s : B} (h : ∀ n : ℕ, (n.factorial : B) ∣ s * x ^ n) :
    ∃ f : PowerSeries B, ExpCoeffs x s f := by
  classical
  refine ⟨PowerSeries.mk (fun n ↦ (h n).choose), fun n ↦ ?_⟩
  rw [coeff_mk, ← (h n).choose_spec]
private lemma ExpCoeffs.deriv [HasUniqueDiv B] {f : PowerSeries B} {x s : B}
    (hf : ExpCoeffs x s f) : derivative f = PowerSeries.C x * f := by
  ext n
  rw [coeff_derivative, coeff_C_mul]
  apply cancel_nat n.factorial (Nat.factorial_ne_zero _)
  calc
    _ = ((n + 1).factorial : B) * coeff (n + 1) f := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    _ = s * x ^ (n + 1) := hf _
    _ = _ := by rw [pow_succ, ← mul_assoc, ← hf]; ring
private lemma ExpCoeffs.atZero {f : PowerSeries B} {x s : B} (hf : ExpCoeffs x s f) :
    constantCoeff f = s := by simpa using hf 0
private lemma ExpCoeffs.map (φ : B →+* D) {f : PowerSeries B} {x s : B} (hf : ExpCoeffs x s f) :
    ExpCoeffs (φ x) (φ s) (PowerSeries.map φ f) := by
  intro n
  simpa using congrArg φ (hf n)
private lemma deriv_unique [HasUniqueDiv B] {x : B} {f g : PowerSeries B}
    (hf : derivative f = C x * f) (hg : derivative g = C x * g)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    apply cancel_nat (n+1) (by omega)
    have h₁ := congrArg (coeff n) hf
    have h₂ := congrArg (coeff n) hg
    rw [coeff_derivative, coeff_C_mul, ih] at h₁
    rw [coeff_derivative, coeff_C_mul] at h₂
    simpa [mul_comm] using h₁.trans h₂.symm
private lemma exp_mul_identity [HasUniqueDiv D] (Δ l r : B →+* D)
    {x s : B} {q : D} {f : PowerSeries B} {g : PowerSeries D}
    (hf : ExpCoeffs x s f) (hg : ExpCoeffs q 1 g) (hΔ : Δ x = l x + r x + q)
    (hs : l s * r s = Δ s * Δ s) :
    C (Δ s) * map Δ f = map l f * map r f * g := by
  apply deriv_unique (x := Δ x)
  · rw [Derivation.leibniz, derivative_C, (hf.map Δ).deriv, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Derivation.leibniz, Derivation.leibniz, (hf.map l).deriv, (hf.map r).deriv, hg.deriv,
      hΔ, map_add, map_add]
    simp only [smul_eq_mul]
    ring
  · simp [(hf.map Δ).atZero, (hf.map l).atZero, (hf.map r).atZero, hg.atZero, hs]
private lemma exp_error (hunit : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : B))
    (z : B) [HasUniqueDiv B] : ∃ g : PowerSeries B, ExpCoeffs (5*z) 1 g ∧
    ∀ n : ℕ, n ≠ 0 → (5 : B) ∣ coeff n g := by
  have h (n : ℕ) (hn : n ≠ 0) :
      (n.factorial : B) * 5 ∣ (5 * z) ^ n := by
    rw [mul_pow]
    apply dvd_mul_of_dvd_left _ _
    simpa using factorial_dvd hunit n 1 (by have := factorial_bound n hn; omega)
  have h' (n : ℕ) : (n.factorial : B) ∣ 1 * (5 * z) ^ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [one_mul]
      exact (dvd_mul_right ..).trans (h n hn)
  obtain ⟨g, hg⟩ := expCoeffs_exists h'
  refine ⟨g, hg, fun n hn ↦ ?_⟩
  obtain ⟨a, ha⟩ := h n hn
  refine ⟨a, cancel_nat _ (Nat.factorial_ne_zero n) ?_⟩
  rw [hg n, one_mul, ha, mul_assoc]
private lemma exp_tail [HasUniqueDiv B] (hunit : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : B))
    {x s : B} (hx : BoundedFifths x) {f : PowerSeries B} (hf : ExpCoeffs x s f) :
    ∃ N : ℕ, ∀ n > N, (5 : B) ∣ coeff n f := by
  obtain ⟨c, hc⟩ := hx
  refine ⟨2*c+2, fun n hn ↦ ?_⟩
  have hv := factorial_bound n (by omega)
  obtain ⟨b, hb⟩ := (factorial_dvd hunit n (c+1) (by omega)).trans (hc n)
  have hb' : x ^ n = (n.factorial : B) * 5 * b := by
    apply cancel_fives c
    rw [hb, pow_succ]
    ring
  refine ⟨s*b, cancel_nat _ (Nat.factorial_ne_zero n) ?_⟩
  rw [hf, hb']
  ring
private lemma reduce_zero_iff (b : B) :
    Ideal.Quotient.mk (Ideal.span {(5 : B)}) b = 0 ↔ (5 : B) ∣ b := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
/-- If x/5 has bounded powers and x is primitive modulo five, x vanishes modulo
five. The two maps l,r are the inclusions into the two factors of a tensor
square. The last hypothesis expresses nonvanishing of a pure square tensor
over the residue field. -/
theorem five_dvd_of_primitive [HasUniqueDiv B] [HasUniqueDiv D]
    (unitB : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : B))
    (unitD : ∀ m : ℕ, ¬5 ∣ m → IsUnit (m : D))
    (Δ l r : B →+* D) (tensor : ∀ b, (5 : D) ∣ l b * r b → (5 : B) ∣ b)
    (x : B) (hx : BoundedFifths x) (hΔ : (5 : D) ∣ Δ x - l x - r x) :
    (5 : B) ∣ x := by
  classical
  obtain ⟨c, hc⟩ := hx
  let P (d : ℕ) := ∀ n : ℕ, (n.factorial : B) ∣ 5 ^ d * x ^ n
  have hP : ∃ d, P d := by
    refine ⟨c, fun n ↦ ?_⟩
    apply Dvd.dvd.trans _ (hc n)
    simpa using factorial_dvd unitB n 0 (by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [multiplicity_eq_zero_of_not_dvd (by decide : ¬(5 : ℕ) ∣ 1)]
      · have := factorial_bound n hn
        omega)
  let d := Nat.find hP
  have hd : P d := Nat.find_spec hP
  obtain ⟨f, hf⟩ := expCoeffs_exists hd
  obtain ⟨q, hq⟩ := hΔ
  obtain ⟨g, hg, hg'⟩ := exp_error unitD q
  have he := exp_mul_identity Δ l r hf hg (by linear_combination hq) (by simp only [map_pow, map_ofNat])
  let red := Ideal.Quotient.mk (Ideal.span {(5 : D)})
  have hred (φ : B →+* D) {b : B} (hb : (5 : B) ∣ b) : red (φ b) = 0 :=
    (reduce_zero_iff _).mpr (by simpa only [map_ofNat] using map_dvd φ hb)
  have hrg : map red g = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [coeff_map, coeff_zero_eq_constantCoeff, hg.atZero, map_one]
      simp
    · simpa [coeff_map, coeff_one, hn] using (reduce_zero_iff _).mpr (hg' n hn)
  have hr := congrArg (map red) he
  simp only [map_mul, hrg, mul_one, map_C] at hr
  obtain ⟨N, hN⟩ := exp_tail unitB ⟨c, hc⟩ hf
  have kill (m : ℕ) (hm : ∀ n > m, (5 : B) ∣ coeff n f)
      (hl : red (Δ (5 ^ d)) * red (Δ (coeff (m+m) f)) = 0) :
      (5 : B) ∣ coeff m f := by
    apply tensor
    apply (reduce_zero_iff _).mp
    have heq := congrArg (coeff (m+m)) hr
    simp only [coeff_C_mul, coeff_map] at heq
    rw [hl] at heq
    rw [show red (l (coeff m f) * r (coeff m f)) =
        coeff (m+m) (map red (map l f) * map red (map r f)) from ?_, ← heq]
    rw [coeff_mul, Finset.sum_eq_single (m,m)]
    · simp
    · rintro ⟨a,b⟩ hab hne
      have hab' : a + b = m + m := by simpa using hab
      have : a > m ∨ b > m := by
        contrapose! hne
        congr 1 <;> omega
      rcases this with h | h
      · simp [hred l (hm _ h)]
      · simp [hred r (hm _ h)]
    · simp
  by_contra hbad
  have hex : ∃ n, ¬(5 : B) ∣ coeff n f := by
    by_contra! hall
    cases hd' : d with
    | zero =>
      have h1 := hf 1
      simp [hd'] at h1
      exact hbad (h1 ▸ hall 1)
    | succ j =>
      have hj : P j := by
        intro n
        obtain ⟨a, ha⟩ := hall n
        refine ⟨a, cancel_nat 5 (by decide) ?_⟩
        have h := hf n
        rw [hd', pow_succ, ha] at h
        push_cast
        linear_combination -h
      have := Nat.find_min' hP hj
      change d ≤ j at this
      omega
  obtain ⟨n, hn⟩ := hex
  let m := Nat.findGreatest (fun i ↦ ¬(5 : B) ∣ coeff i f) N
  have hm : ¬(5 : B) ∣ coeff m f :=
    Nat.findGreatest_spec (P := fun i ↦ ¬(5 : B) ∣ coeff i f) (le_of_not_gt fun h ↦ hn (hN n h)) hn
  have habove (i : ℕ) (hi : i > m) : (5 : B) ∣ coeff i f := by
    by_cases hiN : i ≤ N
    · exact not_not.mp (Nat.findGreatest_is_greatest hi hiN)
    · exact hN i (by omega)
  apply hm
  apply kill m habove
  by_cases hm0 : 0 < m
  · rw [hred Δ (habove _ (by omega)), mul_zero]
  · have hm1 := habove 1 (by omega)
    by_cases hd0 : d = 0
    · have h1 := hf 1
      simp [hd0] at h1
      exact (hbad (h1 ▸ hm1)).elim
    · rw [hred Δ (dvd_pow_self _ hd0), zero_mul]
end Submission.Obl.Mazur__raynaud_faithfully_flat_at_five
