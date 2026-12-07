import ChallengeDeps

namespace Submission.FiniteSampling

open scoped Classical Finset

/-- A uniform finite average, written directly in `ℝ` so that later
cardinality calculations do not need a probability-space wrapper. -/
noncomputable def uniformAverage (Ω : Type*) [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

lemma uniformAverage_sum (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    {ι : Type*} (s : Finset ι) (f : Ω → ι → ℝ) :
    uniformAverage Ω (fun ω => ∑ i ∈ s, f ω i) =
      ∑ i ∈ s, uniformAverage Ω fun ω => f ω i := by
  unfold uniformAverage
  calc
    (∑ ω, ∑ i ∈ s, f ω i) / Fintype.card Ω =
        (∑ i ∈ s, ∑ ω, f ω i) / Fintype.card Ω := by
      congr 1
      exact Finset.sum_comm
    _ = ∑ i ∈ s, (∑ ω, f ω i) / Fintype.card Ω := by
      rw [Finset.sum_div]

lemma uniformAverage_mono (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    uniformAverage Ω f ≤ uniformAverage Ω g := by
  unfold uniformAverage
  gcongr with ω
  exact h ω

lemma uniformAverage_add (Ω : Type*) [Fintype Ω] (f g : Ω → ℝ) :
    uniformAverage Ω (fun ω => f ω + g ω) =
      uniformAverage Ω f + uniformAverage Ω g := by
  simp [uniformAverage, Finset.sum_add_distrib, add_div]

lemma uniformAverage_nat_mul (Ω : Type*) [Fintype Ω]
    (A : ℕ) (f : Ω → ℝ) :
    uniformAverage Ω (fun ω => A * f ω) =
      A * uniformAverage Ω f := by
  unfold uniformAverage
  rw [← Finset.mul_sum, mul_div_assoc]

/-- The first `k` colours inside `Fin N`. -/
def goodColors {k N : ℕ} (hk : k ≤ N) : Finset (Fin N) :=
  Finset.univ.map (Fin.castLEEmb hk)

@[simp]
lemma card_goodColors {k N : ℕ} (hk : k ≤ N) :
    #(goodColors hk) = k := by
  simp [goodColors]

/-- All colourings for which every vertex of `S` receives a good colour. -/
def survivalEvent {V : Type*} [Fintype V] [DecidableEq V]
    {k N : ℕ} (hk : k ≤ N) (S : Finset V) : Finset (V → Fin N) :=
  Fintype.piFinset fun v => if v ∈ S then goodColors hk else Finset.univ

lemma mem_survivalEvent {V : Type*} [Fintype V] [DecidableEq V]
    {k N : ℕ} (hk : k ≤ N) (S : Finset V) (ω : V → Fin N) :
    ω ∈ survivalEvent hk S ↔ ∀ v ∈ S, ω v ∈ goodColors hk := by
  classical
  simp only [survivalEvent, Fintype.mem_piFinset]
  constructor
  · intro h v hv
    simpa [hv] using h v
  · intro h v
    by_cases hv : v ∈ S
    · simpa [hv] using h v hv
    · simp [hv]

lemma card_survivalEvent {V : Type*} [Fintype V] [DecidableEq V]
    {k N : ℕ} (hk : k ≤ N) (S : Finset V) :
    #(survivalEvent hk S) =
      k ^ #S * N ^ (Fintype.card V - #S) := by
  classical
  rw [survivalEvent, Fintype.card_piFinset]
  simp only [apply_ite, card_goodColors, Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_ite]
  have hmemFilter :
      ({v : V | v ∈ S} : Finset V) = S := by
    ext
    simp
  have hnotFilter :
      ({v : V | v ∉ S} : Finset V) = Finset.univ \ S := by
    ext
    simp
  rw [hmemFilter, hnotFilter]
  have hcardCompl :
      #(Finset.univ \ S) = Fintype.card V - #S := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ]
  simp only [Finset.prod_const]
  rw [hcardCompl]

/-- Indicator that one vertex survives a colouring. -/
def survives {V : Type*} {k N : ℕ} (hk : k ≤ N)
    (ω : V → Fin N) (v : V) : ℝ :=
  if ω v ∈ goodColors hk then 1 else 0

lemma prod_survives_eq_indicator {V : Type*} [Fintype V] [DecidableEq V]
    {k N : ℕ} (hk : k ≤ N) (S : Finset V) (ω : V → Fin N) :
    (∏ v ∈ S, survives hk ω v) =
      if ω ∈ survivalEvent hk S then 1 else 0 := by
  classical
  by_cases h : ∀ v ∈ S, ω v ∈ goodColors hk
  · have hmem : ω ∈ survivalEvent hk S :=
      (mem_survivalEvent hk S ω).2 h
    rw [if_pos hmem]
    apply Finset.prod_eq_one
    intro v hv
    exact if_pos (h v hv)
  · have hnotmem : ω ∉ survivalEvent hk S :=
      fun hmem => h ((mem_survivalEvent hk S ω).1 hmem)
    simp only [hnotmem, if_false]
    push Not at h
    obtain ⟨v, hvS, hv⟩ := h
    exact Finset.prod_eq_zero hvS (if_neg hv)

lemma sum_indicator_event {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (s : Finset Ω) :
    (∑ ω : Ω, (if ω ∈ s then (1 : ℝ) else 0)) = #s := by
  classical
  simp

/-- Independent uniform colouring makes a fixed `r`-set survive with
probability `(k / N)^r`. -/
lemma uniformAverage_prod_survives {V : Type*} [Fintype V] [DecidableEq V]
    {k N : ℕ} (hN : 0 < N) (hk : k ≤ N) (S : Finset V) :
    uniformAverage (V → Fin N) (fun ω => ∏ v ∈ S, survives hk ω v) =
      ((k : ℝ) / N) ^ #S := by
  classical
  have hcard : #S ≤ Fintype.card V := Finset.card_le_univ S
  unfold uniformAverage
  simp_rw [prod_survives_eq_indicator]
  rw [sum_indicator_event, card_survivalEvent]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  have hNreal : (N : ℝ) ≠ 0 := by positivity
  have hsplit :
      (N : ℝ) ^ (Fintype.card V - #S) * (N : ℝ) ^ #S =
        (N : ℝ) ^ Fintype.card V := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [div_pow]
  apply (div_eq_div_iff
    (pow_ne_zero _ hNreal) (pow_ne_zero _ hNreal)).2
  calc
    ((k : ℝ) ^ #S * (N : ℝ) ^ (Fintype.card V - #S)) *
          (N : ℝ) ^ #S =
        (k : ℝ) ^ #S *
          ((N : ℝ) ^ (Fintype.card V - #S) * (N : ℝ) ^ #S) := by
            ring
    _ = (k : ℝ) ^ #S * (N : ℝ) ^ Fintype.card V := by
      rw [hsplit]

end Submission.FiniteSampling
