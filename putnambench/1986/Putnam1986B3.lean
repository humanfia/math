import Mathlib

open  Real Equiv Polynomial

private lemma putnam_1986_b3_coprime_lift_aux {R : Type*} [CommRing R]
    (a r s f g F G : R)
    (hcop : a ∣ (r * f + s * g) - 1)
    (hF : a ∣ F - f) (hG : a ∣ G - g) :
    a ∣ (s * G + r * F) - 1 := by
  rcases hcop with ⟨w, hw⟩
  rcases hF with ⟨u, hu⟩
  rcases hG with ⟨v, hv⟩
  use s * v + r * u + w
  calc
    (s * G + r * F) - 1
        = (r * f + s * g - 1) + r * (F - f) + s * (G - g) := by ring
    _ = a * w + r * (a * u) + s * (a * v) := by rw [hw, hu, hv]
    _ = a * (s * v + r * u + w) := by ring

private lemma putnam_1986_b3_lift_step_aux {R : Type*} [CommRing R]
    (a b r s h F G E : R)
    (hab : a ∣ b)
    (hE : F * G - h = b * E)
    (hu : a ∣ (s * G + r * F) - 1) :
    a * b ∣ (F - b * (s * E)) * (G - b * (r * E)) - h := by
  rcases hu with ⟨u, hu⟩
  rcases hab with ⟨c, hc⟩
  use -(E * u) + c * (s * E) * (r * E)
  have h_expand :
      (F - b * (s * E)) * (G - b * (r * E)) - h
        = (F * G - h) - b * (E * (s * G + r * F)) +
          b * b * ((s * E) * (r * E)) := by
    ring
  have h_one : 1 - (s * G + r * F) = -(a * u) := by
    calc
      1 - (s * G + r * F) = -((s * G + r * F) - 1) := by ring
      _ = -(a * u) := by rw [hu]
  calc
    (F - b * (s * E)) * (G - b * (r * E)) - h
        = (F * G - h) - b * (E * (s * G + r * F)) +
          b * b * ((s * E) * (r * E)) := h_expand
    _ = b * E - b * (E * (s * G + r * F)) +
        b * b * ((s * E) * (r * E)) := by rw [hE]
    _ = b * (E * (1 - (s * G + r * F))) +
        b * b * ((s * E) * (r * E)) := by ring
    _ = b * (E * (-(a * u))) + b * b * ((s * E) * (r * E)) := by rw [h_one]
    _ = (a * b) * (-(E * u) + c * (s * E) * (r * E)) := by
      rw [hc]
      ring

/--
Let $\Gamma$ consist of all polynomials in $x$ with integer coefficients. For $f$ and $g$ in $\Gamma$ and $m$ a positive integer, let $f \equiv g \pmod{m}$ mean that every coefficient of $f-g$ is an integral multiple of $m$. Let $n$ and $p$ be positive integers with $p$ prime. Given that $f,g,h,r$ and $s$ are in $\Gamma$ with $rf+sg\equiv 1 \pmod{p}$ and $fg \equiv h \pmod{p}$, prove that there exist $F$ and $G$ in $\Gamma$ with $F \equiv f \pmod{p}$, $G \equiv g \pmod{p}$, and $FG \equiv h \pmod{p^n}$.
-/
theorem putnam_1986_b3
    (n p : ℕ)
    (nppos : n > 0 ∧ p > 0)
    (pprime : Nat.Prime p)
    (cong : Polynomial ℤ → Polynomial ℤ → ℤ → Prop)
    (hcong : ∀ f g m, cong f g m ↔ ∀ i : ℕ, m ∣ (f - g).coeff i)
    (f g h r s : Polynomial ℤ)
    (hcoprime : cong (r * f + s * g) 1 p)
    (hprod : cong (f * g) h p)
    : (∃ F G : Polynomial ℤ, cong F f p ∧ cong G g p ∧ cong (F * G) h (p ^ n)) :=
  by
  classical
  have _ : Nat.Prime p := pprime
  let z : ℤ := p
  let Pp : Polynomial ℤ := Polynomial.C z
  have cong_iff_C_dvd : ∀ A B : Polynomial ℤ, ∀ m : ℤ,
      cong A B m ↔ Polynomial.C m ∣ A - B := by
    intro A B m
    rw [hcong]
    exact (Polynomial.C_dvd_iff_dvd_coeff m (A - B)).symm
  have hcopC : Pp ∣ (r * f + s * g) - 1 := by
    simpa [Pp, z] using
      (cong_iff_C_dvd (r * f + s * g) 1 z).mp (by simpa [z] using hcoprime)
  have lift : ∀ k : ℕ, 1 ≤ k →
      ∃ F G : Polynomial ℤ,
        cong F f z ∧ cong G g z ∧ cong (F * G) h (z ^ k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
        refine ⟨f, g, ?_, ?_, ?_⟩
        · exact (cong_iff_C_dvd f f z).mpr (by simp)
        · exact (cong_iff_C_dvd g g z).mpr (by simp)
        · simpa [z] using hprod
    | succ k hk ih =>
        rcases ih with ⟨F, G, hF, hG, hFG⟩
        let b : Polynomial ℤ := Polynomial.C (z ^ k)
        have hb : Pp ∣ b := by
          have hz_dvd : z ∣ z ^ k := by
            simpa using (pow_dvd_pow z hk : z ^ 1 ∣ z ^ k)
          simpa [Pp, b] using map_dvd (Polynomial.C : ℤ →+* Polynomial ℤ) hz_dvd
        have hFC : Pp ∣ F - f := by
          simpa [Pp] using (cong_iff_C_dvd F f z).mp hF
        have hGC : Pp ∣ G - g := by
          simpa [Pp] using (cong_iff_C_dvd G g z).mp hG
        have hFGC : b ∣ F * G - h := by
          simpa [b] using (cong_iff_C_dvd (F * G) h (z ^ k)).mp hFG
        rcases hFGC with ⟨E, hE⟩
        let F' : Polynomial ℤ := F - b * (s * E)
        let G' : Polynomial ℤ := G - b * (r * E)
        refine ⟨F', G', ?_, ?_, ?_⟩
        · apply (cong_iff_C_dvd F' f z).mpr
          have hdiv : Pp ∣ (F - f) - b * (s * E) :=
            dvd_sub hFC (dvd_mul_of_dvd_left hb (s * E))
          convert hdiv using 1
          ring
        · apply (cong_iff_C_dvd G' g z).mpr
          have hdiv : Pp ∣ (G - g) - b * (r * E) :=
            dvd_sub hGC (dvd_mul_of_dvd_left hb (r * E))
          convert hdiv using 1
          ring
        · apply (cong_iff_C_dvd (F' * G') h (z ^ (k + 1))).mpr
          have hu : Pp ∣ (s * G + r * F) - 1 :=
            putnam_1986_b3_coprime_lift_aux Pp r s f g F G hcopC hFC hGC
          have hstep : Pp * b ∣ F' * G' - h := by
            simpa [F', G'] using putnam_1986_b3_lift_step_aux Pp b r s h F G E hb hE hu
          have hb_eq : Pp * b = Polynomial.C (z ^ (k + 1)) := by
            change (Polynomial.C z : Polynomial ℤ) * Polynomial.C (z ^ k) =
              Polynomial.C (z ^ (k + 1))
            rw [← Polynomial.C_mul]
            congr 1
            rw [pow_succ']
          rwa [← hb_eq]
  rcases lift n (Nat.succ_le_of_lt nppos.1) with ⟨F, G, hF, hG, hFG⟩
  refine ⟨F, G, ?_, ?_, ?_⟩
  · simpa [z] using hF
  · simpa [z] using hG
  · simpa [z, Nat.cast_pow] using hFG
