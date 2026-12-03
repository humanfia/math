import Submission.Obl.hs304_exponential_chart.Gauge

namespace Submission.Obl.hs304_exponential_chart

open Set Filter Topology

/-- Continuous one-parameter subgroups, with the compact-open topology. -/
abbrev OneParameter (G : Type*) [Group G] [TopologicalSpace G] :=
  ContinuousMonoidHom (Multiplicative ℝ) G

namespace OneParameter

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Evaluation using an additive real parameter. -/
def value (p : OneParameter G) (t : ℝ) : G := p (Multiplicative.ofAdd t)

@[simp]
lemma value_zero (p : OneParameter G) : p.value 0 = 1 := map_one p

lemma value_add (p : OneParameter G) (s t : ℝ) : p.value (s + t) = p.value s * p.value t :=
  map_mul p (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

@[simp]
lemma value_neg (p : OneParameter G) (t : ℝ) : p.value (-t) = (p.value t)⁻¹ :=
  map_inv p (Multiplicative.ofAdd t)

lemma value_nat_mul (p : OneParameter G) (n : ℕ) (t : ℝ) :
    p.value ((n : ℝ) * t) = p.value t ^ n := by
  simpa only [value, ← ofAdd_nsmul, nsmul_eq_mul] using
    map_pow p (Multiplicative.ofAdd t) n

lemma value_sub (p : OneParameter G) (s t : ℝ) : p.value (s - t) = p.value s * (p.value t)⁻¹ := by
  rw [sub_eq_add_neg, value_add, value_neg]

lemma continuous_value (p : OneParameter G) : Continuous p.value :=
  p.continuous.comp continuous_ofAdd

lemma value_commute (p : OneParameter G) (s t : ℝ) : Commute (p.value s) (p.value t) := by
  change p.value s * p.value t = p.value t * p.value s
  rw [← value_add, ← value_add, add_comm]

/-- Bundle an unbundled continuous one-parameter subgroup. -/
def ofFunction (φ : ℝ → G) (hc : Continuous φ)
    (ha : ∀ s t, φ (s + t) = φ s * φ t) : OneParameter G where
  toFun x := φ x.toAdd
  map_one' := by
    have h : φ 0 = φ 0 * φ 0 := by simpa using ha 0 0
    exact mul_left_cancel (show φ 0 * φ 0 = φ 0 * 1 by simpa using h.symm)
  map_mul' x y := ha x.toAdd y.toAdd
  continuous_toFun := hc.comp continuous_toAdd

@[simp]
lemma ofFunction_value (φ : ℝ → G) (hc : Continuous φ)
    (ha : ∀ s t, φ (s + t) = φ s * φ t) (t : ℝ) :
    (ofFunction φ hc ha).value t = φ t := rfl

/-- Scalar multiplication on one-parameter subgroups is reparameterization. -/
def rescale (p : OneParameter G) (s : ℝ) : OneParameter G :=
  ofFunction (fun t => p.value (s * t))
    (p.continuous_value.comp (continuous_const.mul continuous_id))
    (fun t u => by rw [mul_add, value_add])

@[simp]
lemma rescale_value (p : OneParameter G) (s t : ℝ) :
    (p.rescale s).value t = p.value (s * t) := rfl

lemma continuous_values : Continuous (fun z : OneParameter G × ℝ => z.1.value z.2) :=
  continuous_eval.comp (continuous_fst.prodMk (continuous_ofAdd.comp continuous_snd))

variable (g : Gauge G)

/-- An escape estimate for a one-parameter subgroup, before choosing a scale. -/
lemma escape_bound (p : OneParameter G) (t : ℝ) (n : ℕ) (R : ℝ)
    (hsmall : ∀ i : ℕ, i ≤ n → g.length (p.value ((i : ℝ) * t)) < g.radius)
    (hR : g.length (p.value ((n : ℝ) * t)) ≤ R) :
    (n : ℝ) * g.length (p.value t) ≤ g.constant * R := by
  have h := g.escape (p.value t) n (fun i hi => by simpa [value_nat_mul] using hsmall i hi)
  exact h.trans (by simpa [value_nat_mul] using
    mul_le_mul_of_nonneg_left hR g.constant_pos.le)

/-- Uniform boundedness on a time interval gives a uniform linear speed bound.
The factor two comes from rounding the reciprocal of the time step. -/
lemma length_le_mul_of_bounded (p : OneParameter G) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRr : R < g.radius)
    (hb : ∀ t : ℝ, |t| ≤ a → g.length (p.value t) ≤ R)
    {t : ℝ} (ht : |t| ≤ a) :
    g.length (p.value t) ≤ (2 * g.constant * R / a) * |t| := by
  by_cases ht0 : t = 0
  · simp [ht0]
  have habs : 0 < |t| := abs_pos.mpr ht0
  let n : ℕ := ⌊a / |t|⌋₊
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have hn : 0 < n := Nat.floor_pos.mpr ((le_div_iff₀ habs).mpr (by simpa using ht))
    exact_mod_cast (Nat.succ_le_iff.mpr hn)
  have hn_le : (n : ℝ) * |t| ≤ a :=
    (le_div_iff₀ habs).mp (Nat.floor_le (div_nonneg ha.le habs.le))
  have hn_large : a < ((n : ℝ) + 1) * |t| :=
    (div_lt_iff₀ habs).mp (Nat.lt_floor_add_one (a / |t|))
  have hn_half : a < 2 * (n : ℝ) * |t| := by nlinarith
  have hescape : (n : ℝ) * g.length (p.value t) ≤ g.constant * R := by
    apply escape_bound g p t n R
    · intro i hi
      apply lt_of_le_of_lt (hb _ ?_) hRr
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg i)]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) habs.le).trans hn_le
    · apply hb
      simpa only [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))] using hn_le
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ha).2
  have hlen := g.length_nonneg (p.value t)
  have h₁ := mul_le_mul_of_nonneg_right hn_half.le hlen
  have h₂ := mul_le_mul_of_nonneg_left hescape (by positivity : 0 ≤ 2 * |t|)
  nlinarith

/-- The local speed bound extends to the whole real line by subdivision. -/
lemma length_le_mul_of_bounded_global (p : OneParameter G) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRr : R < g.radius)
    (hb : ∀ t : ℝ, |t| ≤ a → g.length (p.value t) ≤ R) (t : ℝ) :
    g.length (p.value t) ≤ (2 * g.constant * R / a) * |t| := by
  let n : ℕ := ⌈|t| / a⌉₊ + 1
  have hn : 0 < (n : ℝ) := by dsimp [n]; positivity
  have hdiv : |t / (n : ℝ)| ≤ a := by
    rw [abs_div, abs_of_pos hn]
    apply (div_le_iff₀ hn).2
    have hceil := Nat.le_ceil (|t| / a)
    have hle : |t| ≤ (⌈|t| / a⌉₊ : ℝ) * a := (div_le_iff₀ ha).mp hceil
    dsimp [n]
    push_cast
    nlinarith
  have heq : p.value t = p.value (t / (n : ℝ)) ^ n := by
    rw [← value_nat_mul]
    congr 1
    field_simp
  calc
    g.length (p.value t) ≤ (n : ℝ) * g.length (p.value (t / (n : ℝ))) := by
      rw [heq]
      exact g.length_pow_le _ _
    _ ≤ (n : ℝ) * ((2 * g.constant * R / a) * |t / (n : ℝ)|) :=
      mul_le_mul_of_nonneg_left
        (length_le_mul_of_bounded g p ha hR hRr hb hdiv) hn.le
    _ = (2 * g.constant * R / a) * |t| := by
      rw [abs_div, abs_of_pos hn]
      field_simp

lemma length_displacement (p : OneParameter G) (s t : ℝ) :
    g.length ((p.value s)⁻¹ * p.value t) = g.length (p.value (t - s)) := by
  rw [show t - s = -s + t by ring, value_add, value_neg]

lemma lipschitzWith_of_bounded [IsTopologicalGroup G] (p : OneParameter G) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hRr : R < g.radius)
    (hb : ∀ t : ℝ, |t| ≤ a → g.length (p.value t) ≤ R) :
    letI := g.metricSpace
    LipschitzWith ⟨2 * g.constant * R / a, by have := g.constant_pos; positivity⟩ p.value := by
  letI := g.metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro s t
  change g.length ((p.value s)⁻¹ * p.value t) ≤ (2 * g.constant * R / a) * dist s t
  rw [length_displacement, Real.dist_eq, abs_sub_comm]
  exact length_le_mul_of_bounded_global g p ha hR hRr hb (t - s)

end OneParameter

end Submission.Obl.hs304_exponential_chart
