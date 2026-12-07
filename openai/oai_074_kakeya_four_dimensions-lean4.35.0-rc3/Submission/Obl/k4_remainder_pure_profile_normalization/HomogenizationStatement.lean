import Submission.Obl.k4_remainder_pure_profile_normalization.HomogeneousSelection

namespace Submission.Obl.k4_remainder_pure_profile_normalization

/-- A Mathlib-only expansion of the independent multiworld pure homogenization input.
The local definitions in this proposition are part of the type and introduce no dependency
on the remainder or atlas structures. -/
def HomogenizationStatement : Prop :=
  let x : (ℕ × (Fin 6 → ℝ)) → ℝ → Fin 4 → ℝ := fun l t =>
    ![t, l.2 0 + t * l.2 3, l.2 1 + t * l.2 4, l.2 2 + t * l.2 5]
  let y : (ℕ × (Fin 6 → ℝ)) → ℝ → EuclideanSpace ℝ (Fin 2) := fun l t =>
    WithLp.toLp 2 ![x l t 1, x l t 2]
  let v : (ℕ × (Fin 6 → ℝ)) → EuclideanSpace ℝ (Fin 2) := fun l =>
    WithLp.toLp 2 ![l.2 3, l.2 4]
  let delta : ℝ → ℝ → ℝ := fun N r => (2 : ℝ) ^ (-(⌊r * Real.log N / Real.log 2⌋ : ℤ))
  let obs : ℝ → ℝ → ((ℕ × (Fin 6 → ℝ)) × ℝ) →
      EuclideanSpace ℝ (Fin 3) × ℤ := fun B a p =>
    (WithLp.toLp 2 ![p.2, x p.1 p.2 1, x p.1 p.2 2], ⌊B * x p.1 p.2 3 / a⌋)
  let fmt : (n : ℕ) → ℝ → ℕ → Set (Fin n → ℝ) → Prop := fun n H D A =>
    ∃ m : ℕ, (m : ℝ) ≤ H ∧ ∃ p : Fin m → MvPolynomial (Fin n) ℝ,
      (∀ i, (p i).totalDegree ≤ D) ∧ ∃ b : (Fin m → Bool) → Bool,
      ∀ z, z ∈ A ↔ b (fun i => decide (0 ≤ MvPolynomial.eval z (p i))) = true
  let sample : ℝ → ℝ → ℕ → ℕ → (W : ℕ) → (Fin W → ℝ) →
      (Fin W → MeasureTheory.Measure (ℕ × (Fin 6 → ℝ))) →
      (Fin W → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)) →
      (Fin W → MvPolynomial (Fin 4) ℝ) → (Fin W → ℝ) → Prop :=
    fun N K M D W ω ν E P B =>
      (W : ℝ) ≤ N ^ M ∧ (∀ b, 0 ≤ ω b) ∧ (∑ b, ω b) = 1 ∧
      (∀ b, MeasureTheory.IsProbabilityMeasure (ν b)) ∧
      (∀ b, 0 < B b) ∧ (∀ b, B b ≤ N ^ M) ∧ (∀ b, (B b)⁻¹ ≤ N ^ M) ∧
      (∀ b, (P b).totalDegree ≤ 2) ∧ (∀ b e, |(P b).coeff e| ≤ N ^ M) ∧
      (∀ b, ∃ m : ℕ, (m : ℝ) ≤ N ^ M ∧ ∃ (c : Fin m → ℝ) (i : Fin m → ℕ)
        (A : Fin m → Set (Fin 6 → ℝ)),
        (∀ j, 0 ≤ c j ∧ c j ≤ N ^ M ∧ (i j : ℝ) ≤ N ^ M ∧ fmt 6 (N ^ M) D (A j) ∧
          (∀ z ∈ A j, ∀ e, |z e| ≤ N ^ M)) ∧
        ν b = ∑ j, ENNReal.ofReal (c j) • MeasureTheory.Measure.map (fun z => (i j, z))
          (MeasureTheory.volume.restrict (A j))) ∧
      (∀ b, MeasurableSet (E b)) ∧
      (∀ b, E b ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ b, ∀ p ∈ E b, (p.1.1 : ℝ) ≤ N ^ M ∧ ∀ e, |p.1.2 e| ≤ N ^ M) ∧
      (∀ b i, fmt 7 (N ^ M) D
        {z : Fin 7 → ℝ | ((i, fun j : Fin 6 => z j.castSucc), z 6) ∈ E b}) ∧
      (∀ b, ∀ᵐ l ∂ν b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖y l t‖ + ‖v l‖ ≤ K ∧ |MvPolynomial.eval (x l t) (P b)| ≤ K ∧
        |MvPolynomial.eval (x l t) (MvPolynomial.pderiv (3 : Fin 4) (P b))| ≤ K * B b ∧
        |MvPolynomial.eval (x l t)
          (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) (P b)))| ≤ K * B b ^ 2) ∧
      (∀ b, ∀ᵐ p ∂(((ν b).prod MeasureTheory.volume).restrict (E b)),
        B b / K ≤ |MvPolynomial.eval (x p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) (P b))|) ∧
      ENNReal.ofReal K⁻¹ ≤
        ∑ b, ENNReal.ofReal (ω b) * ((ν b).prod MeasureTheory.volume) (E b)
  ∀ (N K : ℕ → ℝ) (L η : ℝ) (W : ℕ → ℕ)
    (ω : (k : ℕ) → Fin (W k) → ℝ)
    (ν : (k : ℕ) → Fin (W k) → MeasureTheory.Measure (ℕ × (Fin 6 → ℝ)))
    (E : (k : ℕ) → Fin (W k) → Set ((ℕ × (Fin 6 → ℝ)) × ℝ))
    (P : (k : ℕ) → Fin (W k) → MvPolynomial (Fin 4) ℝ)
    (B : (k : ℕ) → Fin (W k) → ℝ),
    (∀ k, 2 ≤ N k) → Filter.Tendsto N Filter.atTop Filter.atTop →
    ((∀ k, 1 ≤ K k) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, K k ≤ N k ^ ε) →
    0 < L → (∃ M D : ℕ, ∀ k, sample (N k) (K k) M D (W k) (ω k) (ν k) (E k) (P k) (B k)) →
    ∃ (ψ : ℕ → ℕ) (K' : ℕ → ℝ)
      (E' : (k : ℕ) → Fin (W (ψ k)) → Set ((ℕ × (Fin 6 → ℝ)) × ℝ)) (f : ℝ → ℝ)
      (g : (k : ℕ) → Fin (W (ψ k)) → ℝ → EuclideanSpace ℝ (Fin 3) × ℤ → ENNReal)
      (G : (k : ℕ) → Fin (W (ψ k)) → ℝ →
        (EuclideanSpace ℝ (Fin 3) × ℤ) × (Fin 2 → ℤ) → ENNReal),
      StrictMono ψ ∧ (∀ k, K (ψ k) ≤ K' k) ∧ (∀ k b, E' k b ⊆ E (ψ k) b) ∧
      ((∀ k, 1 ≤ K' k) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, K' k ≤ N (ψ k) ^ ε) ∧
      (∃ M D : ℕ, ∀ k, sample (N (ψ k)) (K' k) M D (W (ψ k))
        (ω (ψ k)) (ν (ψ k)) (E' k) (P (ψ k)) (B (ψ k))) ∧
      (∀ k b s, 0 ≤ s → s ≤ L → Measurable (g k b s) ∧
        MeasureTheory.Measure.map (obs (B (ψ k) b) (delta (N (ψ k)) s))
          (((ν (ψ k) b).prod MeasureTheory.volume).restrict (E' k b)) =
            (MeasureTheory.volume.prod MeasureTheory.Measure.count).withDensity (g k b s)) ∧
      (∀ k b u, 0 < u → u ≤ η * L → Measurable (G k b u) ∧
        MeasureTheory.Measure.map (fun p =>
          (obs (B (ψ k) b) (delta (N (ψ k)) L) p,
            fun j : Fin 2 => ⌊v p.1 j / delta (N (ψ k)) u⌋))
          (((ν (ψ k) b).prod MeasureTheory.volume).restrict (E' k b)) =
            ((MeasureTheory.volume.prod MeasureTheory.Measure.count).prod
              MeasureTheory.Measure.count).withDensity (G k b u)) ∧
      (∀ r s, 0 ≤ r → r ≤ s → s ≤ L → 0 ≤ f s - f r ∧ f s - f r ≤ s - r) ∧
      ∀ s, 0 ≤ s → s ≤ L → ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧
        ∀ᶠ k in Filter.atTop,
          (∑ b, ENNReal.ofReal (ω (ψ k) b) *
            (((ν (ψ k) b).prod MeasureTheory.volume).restrict (E' k b))
              {p | g k b s (obs (B (ψ k) b) (delta (N (ψ k)) s) p) <
                  ENNReal.ofReal (N (ψ k) ^ (-f s - τ)) ∨
                ENNReal.ofReal (N (ψ k) ^ (-f s + τ)) <
                  g k b s (obs (B (ψ k) b) (delta (N (ψ k)) s) p)}) ≤
            ENNReal.ofReal (N (ψ k) ^ (-c))

/-- The finite sample record expressed as a conjunction. -/
def SampleFields (N K : ℝ) (M D W : ℕ) (ω : Fin W → ℝ)
    (ν : Fin W → MeasureTheory.Measure Trajectory) (E : Fin W → Set Incidence)
    (P : Fin W → Test) (B : Fin W → ℝ) : Prop :=
      (W : ℝ) ≤ N ^ M ∧ (∀ b, 0 ≤ ω b) ∧ (∑ b, ω b) = 1 ∧
      (∀ b, MeasureTheory.IsProbabilityMeasure (ν b)) ∧
      (∀ b, 0 < B b) ∧ (∀ b, B b ≤ N ^ M) ∧ (∀ b, (B b)⁻¹ ≤ N ^ M) ∧
      (∀ b, (P b).totalDegree ≤ 2) ∧ (∀ b e, |(P b).coeff e| ≤ N ^ M) ∧
      (∀ b, ∃ m : ℕ, (m : ℝ) ≤ N ^ M ∧ ∃ (c : Fin m → ℝ) (i : Fin m → ℕ)
        (A : Fin m → Set (Fin 6 → ℝ)),
        (∀ j, 0 ≤ c j ∧ c j ≤ N ^ M ∧ (i j : ℝ) ≤ N ^ M ∧ Normalization.PolynomialFormat N M D (A j) ∧
          (∀ z ∈ A j, ∀ e, |z e| ≤ N ^ M)) ∧
        ν b = ∑ j, ENNReal.ofReal (c j) • MeasureTheory.Measure.map (fun z => (i j, z))
          (MeasureTheory.volume.restrict (A j))) ∧
      (∀ b, MeasurableSet (E b)) ∧
      (∀ b, E b ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∀ b, ∀ p ∈ E b, (p.1.1 : ℝ) ≤ N ^ M ∧ ∀ e, |p.1.2 e| ≤ N ^ M) ∧
      (∀ b i, Normalization.PolynomialFormat N M D
        {z : Fin 7 → ℝ | ((i, fun j : Fin 6 => z j.castSucc), z 6) ∈ E b}) ∧
      (∀ b, ∀ᵐ l ∂ν b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖y l t‖ + ‖v l‖ ≤ K ∧ |MvPolynomial.eval (x l t) (P b)| ≤ K ∧
        |MvPolynomial.eval (x l t) (MvPolynomial.pderiv (3 : Fin 4) (P b))| ≤ K * B b ∧
        |MvPolynomial.eval (x l t)
          (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) (P b)))| ≤ K * B b ^ 2) ∧
      (∀ b, ∀ᵐ p ∂(((ν b).prod MeasureTheory.volume).restrict (E b)),
        B b / K ≤ |MvPolynomial.eval (x p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) (P b))|) ∧
      ENNReal.ofReal K⁻¹ ≤
        ∑ b, ENNReal.ofReal (ω b) * ((ν b).prod MeasureTheory.volume) (E b)

theorem sampleFields_iff {N K : ℝ} {M D W : ℕ} {ω : Fin W → ℝ}
    {ν : Fin W → MeasureTheory.Measure Trajectory} {E : Fin W → Set Incidence}
    {P : Fin W → Test} {B : Fin W → ℝ} :
    SampleFields N K M D W ω ν E P B ↔ Normalization.SampleProblem N K M D W ω ν E P B := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17⟩
  · intro h
    exact ⟨h.card,h.weight_nonneg,h.weight_sum,h.prob,h.scale_pos,h.scale_le,
      h.scale_inv_le,h.deg,h.coeff,h.prior,h.event_meas,h.event_time,h.event_bdd,
      h.event_fmt,h.native,h.lower,h.mass⟩

/-- The expanded pure multiworld homogenization statement supplies the compact interface. -/
theorem homogenization_of_statement (H : HomogenizationStatement) : PureHomogenization := by
  intro p hN ht hK hL hs
  have hi : ∃ M D : ℕ, ∀ k, SampleFields (p.N k) (p.K k) M D
      (p.W k) (p.ω k) (p.ν k) (p.E k) (p.P k) (p.B k) := by
    obtain ⟨M,D,h⟩ := hs
    exact ⟨M,D,fun k => sampleFields_iff.mpr (h k)⟩
  obtain ⟨ψ,K,E,f,g,G,hψ,hge,hsub,hK',hs',hg,hG,hf,htyp⟩ :=
    H p.N p.K p.L p.η p.W p.ω p.ν p.E p.P p.B hN ht hK hL hi
  let s : IncidenceSelection p := ⟨ψ,hψ,K,E,f,g,G⟩
  refine ⟨⟨s,hge,hsub,hK',?_,hg,hG,hf,htyp⟩⟩
  change ∃ M D : ℕ, ∀ k, SampleFields (p.N (ψ k)) (K k) M D
    (p.W (ψ k)) (p.ω (ψ k)) (p.ν (ψ k)) (E k) (p.P (ψ k)) (p.B (ψ k)) at hs'
  obtain ⟨M,D,h⟩ := hs'
  exact ⟨M,D,fun k => sampleFields_iff.mp (h k)⟩

end Submission.Obl.k4_remainder_pure_profile_normalization
