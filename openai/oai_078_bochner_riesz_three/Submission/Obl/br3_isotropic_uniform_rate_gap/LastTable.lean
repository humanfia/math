import Submission.Obl.br3_isotropic_uniform_rate_gap.LastDefs

/-!
# The last-block test is a table of shape `(0, l)` and duration `1 - l`

On a zero-aspect table whose velocities lie, on every incidence, in the strip of the
child cell (half-width `ε^(2l)` in the frame `rS`), the label `lastLabel` together with
`72` cover sublabels is a table of shape `(0, l)`, duration `1 - l` and horizon `1`, with
the same particles and cap bound.  Universality bounds its score.

In fact `2 × 4 × 4 = 32` cover sublabels suffice: two for the tangent velocity, four for
the tangent position at the coarse time and four for its normal position.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open Obs

namespace LastTable

/-- Labels of the last block. -/
abbrev LastLab : Type := (ℤ × (ℤ × ℤ)) × ℤ × ℤ × ℤ

/-- Cover sublabels: tangent velocity, tangent position, normal position. -/
abbrev LastSub : Type := Fin 2 × Fin 4 × Fin 4

/-- The coarse time of a label. -/
noncomputable def lastTime (ε l : ℝ) (lab : LastLab) : ℝ := ε ^ (1 - l) * (lab.2.1 : ℝ)

/-- The velocity center of a label and a sublabel, in the frame of the child cell. -/
noncomputable def lastVelCenter (rS zS : ℤ × (ℤ × ℤ) → ℂ) (lab : LastLab) (σ : LastSub) : ℂ :=
  (⟨-2 + (2 * ((σ.1 : ℕ) : ℝ) + 1) * 1, (zS lab.1 * rS lab.1).im⟩ : ℂ) / rS lab.1

/-- The position center of a label and a sublabel, at the coarse time. -/
noncomputable def lastPosCenter (ε l : ℝ) (rS : ℤ × (ℤ × ℤ) → ℂ) (lab : LastLab)
    (σ : LastSub) : ℂ :=
  (⟨ε ^ (1 - l) * ((lab.2.2.1 : ℝ) - 3) + (2 * ((σ.2.1 : ℕ) : ℝ) + 1) * ε ^ (1 - l),
    ε * ((lab.2.2.2 : ℝ) - 3) + (2 * ((σ.2.2 : ℕ) : ℝ) + 1) * ε⟩ : ℂ) / rS lab.1

/-- Covering an interval of length `2 K w` by `K` intervals of half-width `w`. -/
theorem interval_cover {lo w x : ℝ} {K : ℕ} (hK : 0 < K) (hw : 0 < w) (h1 : lo ≤ x)
    (h2 : x ≤ lo + 2 * K * w) :
    ∃ σ : Fin K, |x - (lo + (2 * ((σ : ℕ) : ℝ) + 1) * w)| ≤ w := by
  have hw2 : 0 < 2 * w := by linarith
  set t := (x - lo) / (2 * w) with ht
  have hxt : x = lo + 2 * w * t := by
    rw [ht]
    field_simp
    ring
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hw2.le
  have htK : t ≤ K := by
    rw [ht, div_le_iff₀ hw2]
    linarith
  have hlt : min (⌊t⌋₊) (K - 1) < K :=
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK one_pos)
  refine ⟨⟨min (⌊t⌋₊) (K - 1), hlt⟩, ?_⟩
  have hk1 : ((min (⌊t⌋₊) (K - 1) : ℕ) : ℝ) ≤ t := by
    calc ((min (⌊t⌋₊) (K - 1) : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
      _ ≤ t := Nat.floor_le ht0
  have hk2 : t ≤ ((min (⌊t⌋₊) (K - 1) : ℕ) : ℝ) + 1 := by
    rcases le_total (⌊t⌋₊) (K - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h]
      have hK1 : ((K - 1 : ℕ) : ℝ) + 1 = K := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hK1]
      exact htK
  rw [abs_le, hxt]
  constructor <;> nlinarith

/-- The cover sublabels, for plain variables. -/
theorem cover_core {ε τ δ σP εl ε2 c : ℝ} {V A W r₀ z₀ : ℂ} {k a b g1 g2 : ℤ}
    (hε : 0 < ε) (hτ : 0 < τ) (hετ : ε ≤ τ / 8) (hτs : τ * ε2 ≤ ε / 8) (h2l : ε2 ≤ εl)
    (hr₀ : ‖r₀‖ = 1) (hV : ‖V‖ ≤ 2) (hX : ‖A + c • V - W‖ ≤ 2 * ε)
    (hstrip : |((V - z₀) * r₀).im| ≤ ε2)
    (hδ : δ = c - τ * (k : ℝ)) (hδ0 : 0 ≤ δ) (hδτ : δ < τ) (hσP : σP = (z₀ * r₀).im)
    (hg1 : 0 ≤ (W * r₀).re - ε * (g1 : ℝ) ∧ (W * r₀).re - ε * (g1 : ℝ) < ε)
    (hg2 : 0 ≤ (W * r₀).im - ε * (g2 : ℝ) ∧ (W * r₀).im - ε * (g2 : ℝ) < ε)
    (ha : 0 ≤ ε * ((g1 : ℝ) + 1 / 2) - τ * (a : ℝ) ∧ ε * ((g1 : ℝ) + 1 / 2) - τ * (a : ℝ) < τ)
    (hb : 0 ≤ (ε * ((g2 : ℝ) + 1 / 2) - δ * σP) - ε * (b : ℝ) ∧
      (ε * ((g2 : ℝ) + 1 / 2) - δ * σP) - ε * (b : ℝ) < ε) :
    ∃ σ : LastSub,
      InRectangle V ((⟨-2 + (2 * ((σ.1 : ℕ) : ℝ) + 1) * 1, σP⟩ : ℂ) / r₀) r₀ 1 εl ∧
      InRectangle (A + (τ * (k : ℝ)) • V)
        ((⟨τ * ((a : ℝ) - 3) + (2 * ((σ.2.1 : ℕ) : ℝ) + 1) * τ,
            ε * ((b : ℝ) - 3) + (2 * ((σ.2.2 : ℕ) : ℝ) + 1) * ε⟩ : ℂ) / r₀) r₀ τ ε := by
  have hr0 : r₀ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hr₀
    exact zero_ne_one hr₀
  -- basic bounds
  have hVr : ‖V * r₀‖ ≤ 2 := by rw [norm_mul, hr₀, mul_one]; exact hV
  have hVre : |(V * r₀).re| ≤ 2 := (Complex.abs_re_le_norm _).trans hVr
  have hXr : ‖(A + c • V - W) * r₀‖ ≤ 2 * ε := by rw [norm_mul, hr₀, mul_one]; exact hX
  have hXre := abs_le.mp ((Complex.abs_re_le_norm _).trans hXr)
  have hXim := abs_le.mp ((Complex.abs_im_le_norm _).trans hXr)
  have hVim : (V * r₀).im = ((V - z₀) * r₀).im + σP := by
    rw [hσP, sub_mul, Complex.sub_im]
    ring
  have hδre : |δ * (V * r₀).re| ≤ τ * 2 := by
    rw [abs_mul, abs_of_nonneg hδ0]
    exact mul_le_mul hδτ.le hVre (abs_nonneg _) hτ.le
  have hδe : |δ * ((V - z₀) * r₀).im| ≤ τ * ε2 := by
    rw [abs_mul, abs_of_nonneg hδ0]
    exact mul_le_mul hδτ.le hstrip (abs_nonneg _) hτ.le
  have hδre' := abs_le.mp hδre
  have hδe' := abs_le.mp hδe
  -- the position at the coarse time
  have hpos : (A + (τ * (k : ℝ)) • V) * r₀ =
      (A + c • V - W) * r₀ + W * r₀ - ((δ : ℝ) : ℂ) * (V * r₀) := by
    rw [hδ, Complex.real_smul, Complex.real_smul]
    push_cast
    ring
  have hx2 : ((A + (τ * (k : ℝ)) • V) * r₀).re =
      ((A + c • V - W) * r₀).re + (W * r₀).re - δ * (V * r₀).re := by
    rw [hpos, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul]
  have hx3 : ((A + (τ * (k : ℝ)) • V) * r₀).im =
      ((A + c • V - W) * r₀).im + (W * r₀).im - δ * ((V - z₀) * r₀).im - δ * σP := by
    rw [hpos, Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, hVim]
    ring
  -- covers
  obtain ⟨σ₁, hσ₁⟩ := interval_cover (lo := -2) (w := 1) (x := (V * r₀).re) (K := 2)
    (by norm_num) one_pos (by linarith [(abs_le.mp hVre).1])
    (by push_cast; linarith [(abs_le.mp hVre).2])
  obtain ⟨σ₂, hσ₂⟩ := interval_cover (lo := τ * ((a : ℝ) - 3)) (w := τ)
    (x := ((A + (τ * (k : ℝ)) • V) * r₀).re) (K := 4) (by norm_num) hτ
    (by rw [hx2]; linarith [hXre.1, hg1.1, ha.1, hδre'.2])
    (by rw [hx2]; push_cast; linarith [hXre.2, hg1.2, ha.2, hδre'.1])
  obtain ⟨σ₃, hσ₃⟩ := interval_cover (lo := ε * ((b : ℝ) - 3)) (w := ε)
    (x := ((A + (τ * (k : ℝ)) • V) * r₀).im) (K := 4) (by norm_num) hε
    (by rw [hx3]; linarith [hXim.1, hg2.1, hb.1, hδe'.2])
    (by rw [hx3]; push_cast; linarith [hXim.2, hg2.2, hb.2, hδe'.1])
  refine ⟨(σ₁, σ₂, σ₃), ?_, ?_⟩
  · unfold InRectangle
    rw [sub_mul, div_mul_cancel₀ _ hr0, Complex.sub_re, Complex.sub_im]
    refine ⟨hσ₁, ?_⟩
    have e : (V * r₀).im - σP = ((V - z₀) * r₀).im := by rw [hVim]; ring
    show |(V * r₀).im - σP| ≤ εl
    rw [e]
    exact hstrip.trans h2l
  · unfold InRectangle
    rw [sub_mul, div_mul_cancel₀ _ hr0, Complex.sub_re, Complex.sub_im]
    exact ⟨hσ₂, hσ₃⟩

/-- The cover sublabels exist on every incidence of a table in the strip. -/
theorem cover_exists {ε l s : ℝ} (rS zS : ℤ × (ℤ × ℤ) → ℂ) (hrS : ∀ x, ‖rS x‖ = 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < l) (hεl : ε ^ l ≤ 1 / 8)
    {V A W : ℂ} {c : ℝ} (hV : ‖V‖ ≤ 2) (hX : ‖A + c • V - W‖ ≤ 2 * ε)
    (hstrip : |((V - zS (childCell s c W)) * rS (childCell s c W)).im| ≤ ε ^ (2 * l)) :
    ∃ σ : LastSub,
      InRectangle V (lastVelCenter rS zS (lastLabel ε l rS zS (fineObs ε s rS c W)) σ)
          (rS (lastLabel ε l rS zS (fineObs ε s rS c W)).1) 1 (ε ^ l) ∧
      InRectangle (A + lastTime ε l (lastLabel ε l rS zS (fineObs ε s rS c W)) • V)
          (lastPosCenter ε l rS (lastLabel ε l rS zS (fineObs ε s rS c W)) σ)
          (rS (lastLabel ε l rS zS (fineObs ε s rS c W)).1) (ε ^ (1 - l)) ε := by
  have hτ : 0 < ε ^ (1 - l) := Real.rpow_pos_of_pos hε _
  have hετ : ε ≤ ε ^ (1 - l) / 8 := by
    have h1 : ε = ε ^ l * ε ^ (1 - l) := by
      rw [← Real.rpow_add hε, show l + (1 - l) = (1 : ℝ) by ring, Real.rpow_one]
    have h2 : ε ^ l * ε ^ (1 - l) ≤ 1 / 8 * ε ^ (1 - l) :=
      mul_le_mul_of_nonneg_right hεl hτ.le
    linarith
  have h2l : ε ^ (2 * l) ≤ ε ^ l :=
    Real.rpow_le_rpow_of_exponent_ge hε hε1.le (by linarith)
  have hτs : ε ^ (1 - l) * ε ^ (2 * l) ≤ ε / 8 := by
    have e1 : ε ^ ((1 - l) + 2 * l) = ε ^ (1 - l) * ε ^ (2 * l) := Real.rpow_add hε _ _
    have e2 : ε ^ ((1 : ℝ) + l) = ε ^ (1 : ℝ) * ε ^ l := Real.rpow_add hε _ _
    have e3 : (1 - l) + 2 * l = (1 : ℝ) + l := by ring
    rw [Real.rpow_one] at e2
    rw [← e1, e3, e2]
    have := mul_le_mul_of_nonneg_left hεl hε.le
    linarith
  have hk := realGridIndex_error hτ c
  exact cover_core (k := coarseIdx ε l c) hε hτ hετ hτs h2l (hrS _) hV hX hstrip rfl hk.1 hk.2
    rfl (realGridIndex_error hε _) (realGridIndex_error hε _) (realGridIndex_error hτ _)
    (realGridIndex_error hε _)

/-- Universality for a table pushed forward along a column label. -/
theorem univ_label {γ β κ e h t B A : ℝ} {n m : ℕ} {Λ : Type} [DecidableEq Λ]
    (hU : UnivAt γ β κ e) (ht : 1 / 2 ≤ t) (ht1 : t ≤ 1) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hAt : A + t ≤ 1) {p : Fin n → Fin m → ℝ} {V A₀ : Fin n → ℂ}
    (L : Fin n × Fin m → Λ) (cL : Λ → ℝ) (rL zL wL : Λ → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : ∑ i, ∑ j, p i j = 1)
    (hc : ∀ x, cL (L x) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖rL (L x)‖ = 1)
    (hsep : ∀ x x', cL (L x) ≠ cL (L x') → e ^ t ≤ |cL (L x) - cL (L x')|)
    (hrect : ∀ x : Fin n × Fin m, 0 < p x.1 x.2 →
      InRectangle (V x.1) (zL (L x)) (rL (L x)) (e ^ B) (e ^ A) ∧
      InRectangle (A₀ x.1 + cL (L x) • V x.1) (wL (L x)) (rL (L x))
        (e ^ (B + t)) (e ^ (A + t)))
    (hcap : CapMassBound e γ 1 (fun i => ∑ j, p i j) V A₀ h) :
    (1 + γ) * B + (1 - γ) * A +
      score (lawOf p) Prod.fst L (fun x => cL (L x)) / Real.log (1 / e) ≤
        h + β * t + κ := by
  set S : Finset Λ := univ.image L with hSdef
  have hmem : ∀ x, L x ∈ S := fun x => mem_image_of_mem L (mem_univ x)
  have hpre : ∀ y : S, ∃ x, L x = y.1 := fun y => by
    obtain ⟨x, -, hx⟩ := mem_image.mp y.2
    exact ⟨x, hx⟩
  let F : Fin n × Fin m → Fin n × S := fun x => (x.1, ⟨L x, hmem x⟩)
  let q : Fin n → S → ℝ := fun i y => push (lawOf p) F (i, y)
  have hPnn : ∀ x : Fin n × Fin m, 0 ≤ lawOf p x := fun x => hp x.1 x.2
  have hlaw : lawOf q = push (lawOf p) F := rfl
  -- row sums
  have hrow : ∀ i, ∑ y, q i y = ∑ j, p i j := by
    intro i
    have h1 : ∑ y, q i y = fiberMass (push (lawOf p) F) Prod.fst i := by
      unfold fiberMass
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · simp [q]
      · intro b _ hb
        simp [hb]
      · simp
    have h2 : ∑ j, p i j = fiberMass (lawOf p) Prod.fst i := by
      unfold fiberMass lawOf
      rw [Fintype.sum_prod_type, sum_eq_single i]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    rw [h1, h2, fiberMass_push]
  have hq0 : ∀ i y, 0 ≤ q i y := fun i y => push_nonneg hPnn F (i, y)
  have hqsum : ∑ i, ∑ y, q i y = 1 := by
    simp_rw [hrow]
    exact hprob
  have hcS : ∀ y : S, cL y.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ‖rL y.1‖ = 1 := by
    intro y
    obtain ⟨x, hx⟩ := hpre y
    rw [← hx]
    exact hc x
  have hsepS : ∀ y y' : S, cL y.1 ≠ cL y'.1 → e ^ t ≤ |cL y.1 - cL y'.1| := by
    intro y y' hne
    obtain ⟨x, hx⟩ := hpre y
    obtain ⟨x', hx'⟩ := hpre y'
    rw [← hx, ← hx'] at hne ⊢
    exact hsep x x' hne
  have hrectS : ∀ i (y : S), 0 < q i y →
      InRectangle (V i) (zL y.1) (rL y.1) (e ^ B) (e ^ A) ∧
      InRectangle (A₀ i + cL y.1 • V i) (wL y.1) (rL y.1) (e ^ (B + t)) (e ^ (A + t)) := by
    intro i y hq
    have hne : (∑ x, if F x = (i, y) then lawOf p x else 0) ≠ 0 := ne_of_gt hq
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hx with hFx
    · have hx1 : x.1 = i := congrArg Prod.fst hFx
      have hx2 : L x = y.1 := congrArg (fun z => z.2.1) hFx
      have hpos : 0 < p x.1 x.2 := lt_of_le_of_ne (hp _ _) (Ne.symm hx)
      obtain ⟨h1, h2⟩ := hrect x hpos
      rw [← hx1, ← hx2]
      exact ⟨h1, h2⟩
    · exact absurd rfl hx
  have hcapS : CapMassBound e γ 1 (fun i => ∑ y, q i y) V A₀ h := by
    have : (fun i => ∑ y, q i y) = fun i => ∑ j, p i j := funext hrow
    rw [this]
    exact hcap
  have hb := hU t B A ht ht1 hB hBA hAt n S q V A₀ (fun y => cL y.1) (fun y => rL y.1)
    (fun y => zL y.1) (fun y => wL y.1) h hq0 hqsum hcS hsepS hrectS hcapS
  have hscore : tabScore q (fun y => cL y.1) =
      score (lawOf p) Prod.fst L (fun x => cL (L x)) := by
    unfold tabScore
    rw [hlaw, score_push]
    have e1 : ent (lawOf p) (fun ω => (F ω).2) = ent (lawOf p) L :=
      ent_congr _ _ _ fun ω ω' => by simp [F, Subtype.ext_iff]
    have e2 : ent (lawOf p) (fun ω => ((F ω).1, (F ω).2)) =
        ent (lawOf p) (fun ω => (ω.1, L ω)) :=
      ent_congr _ _ _ fun ω ω' => by simp [F, Subtype.ext_iff]
    unfold score mutInf
    rw [e1, e2]
  rw [hscore] at hb
  exact hb

end LastTable

open LastTable in
theorem lastBlock_univ {γ β κ ε h l s : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ}
    (rS zS : ℤ × (ℤ × ℤ) → ℂ) (hrS : ∀ x, ‖rS x‖ = 1) (hzS : ∀ x, ‖zS x‖ ≤ 4)
    (hε : 0 < ε) (hε1 : ε < 1) (hl : 0 < l) (hl4 : l ≤ 1 / 4) (hεl : ε ^ l ≤ 1 / 8)
    (hT : ZeroTable ε γ h p V A₀ c r z w)
    (hstrip : ∀ i j, 0 < p i j →
      |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
        ε ^ (2 * l))
    (hU : UnivAt γ β κ ε) :
    2 * condEnt (lawOf p) (fun x => coarseIdx ε l (c x.2)) Prod.fst -
        mutInf (lawOf p) Prod.fst
          (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) ≤
      (h + β * (1 - l) + κ - (1 - γ) * l) * Real.log (1 / ε) + Real.log 72 := by
  obtain ⟨hp, hprob, hnorm, hc, hsep, hcompat, hroot⟩ := hT
  have hPnn : ∀ x : Fin n × Fin m, 0 ≤ lawOf p x := fun x => hp x.1 x.2
  have hP1 : ∑ x, lawOf p x = 1 := by
    rw [Fintype.sum_prod_type]
    exact hprob
  have hτ : 0 < ε ^ (1 - l) := Real.rpow_pos_of_pos hε _
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  -- the cover sublabels
  have hex : ∀ x : Fin n × Fin m, ∃ σ : LastSub, 0 < p x.1 x.2 →
      InRectangle (V x.1)
          (lastVelCenter rS zS (lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) σ)
          (rS (lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))).1) 1 (ε ^ l) ∧
        InRectangle
          (A₀ x.1 + lastTime ε l (lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) •
            V x.1)
          (lastPosCenter ε l rS (lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) σ)
          (rS (lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))).1) (ε ^ (1 - l)) ε := by
    intro x
    by_cases hx : 0 < p x.1 x.2
    · have hX : ‖A₀ x.1 + c x.2 • V x.1 - w x.2‖ ≤ 2 * ε := by
        have := rectangle_norm_le (hc x.2).2 (hcompat x.1 x.2 hx).2
        linarith
      obtain ⟨σ, hσ⟩ := cover_exists rS zS hrS hε hε1 hl hεl (hnorm x.1).1 hX
        (hstrip x.1 x.2 hx)
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨(0, 0, 0), fun h => absurd h hx⟩
  choose σf hσf using hex
  -- the labels of the table
  let L : Fin n × Fin m → LastLab × LastSub :=
    fun x => (lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)), σf x)
  have hsepZ : ∀ k k' : ℤ, ε ^ (1 - l) * (k : ℝ) ≠ ε ^ (1 - l) * (k' : ℝ) →
      ε ^ (1 - l) ≤ |ε ^ (1 - l) * (k : ℝ) - ε ^ (1 - l) * (k' : ℝ)| := by
    intro k k' hne
    have hkk : k ≠ k' := fun hh => hne (by rw [hh])
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (k' : ℝ)| := by
      have : (1 : ℤ) ≤ |k - k'| := Int.one_le_abs (sub_ne_zero.mpr hkk)
      exact_mod_cast this
    rw [← mul_sub, abs_mul, abs_of_pos hτ]
    nlinarith
  have hb := univ_label (Λ := LastLab × LastSub) hU (t := 1 - l) (B := 0) (A := l)
    (by linarith) (by linarith) le_rfl hl.le (by linarith) L
    (fun y => lastTime ε l y.1) (fun y => rS y.1.1) (fun y => lastVelCenter rS zS y.1 y.2)
    (fun y => lastPosCenter ε l rS y.1 y.2) hp hprob
    (by
      intro x
      refine ⟨?_, hrS _⟩
      have hk := realGridIndex_error hτ (c x.2)
      have hc0 := (hc x.2).1
      have hfl : (0 : ℝ) ≤ (realGridIndex (ε ^ (1 - l)) (c x.2) : ℝ) := by
        have : 0 ≤ realGridIndex (ε ^ (1 - l)) (c x.2) :=
          Int.floor_nonneg.mpr (div_nonneg hc0.1 hτ.le)
        exact_mod_cast this
      show ε ^ (1 - l) * (realGridIndex (ε ^ (1 - l)) (c x.2) : ℝ) ∈ Set.Icc (0 : ℝ) 1
      refine ⟨mul_nonneg hτ.le hfl, ?_⟩
      linarith [hc0.2, hk.1])
    (fun x x' hne => hsepZ _ _ hne)
    (by
      intro x hx
      obtain ⟨h1, h2⟩ := hσf x hx
      have e0 : ε ^ (0 : ℝ) = 1 := Real.rpow_zero ε
      have e1 : ε ^ ((0 : ℝ) + (1 - l)) = ε ^ (1 - l) := by rw [zero_add]
      have e2 : ε ^ (l + (1 - l)) = ε := by
        rw [show l + (1 - l) = (1 : ℝ) by ring, Real.rpow_one]
      rw [e0, e1, e2]
      exact ⟨h1, h2⟩)
    hroot
  -- identify the score
  have hcond : condEnt (lawOf p) (fun x => lastTime ε l (L x).1) Prod.fst =
      condEnt (lawOf p) (fun x => coarseIdx ε l (c x.2)) Prod.fst := by
    unfold condEnt
    congr 1
    apply ent_congr
    intro ω ω'
    simp only [L, lastTime, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have := mul_left_cancel₀ hτ.ne' h1
      exact_mod_cast this
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [show (lastLabel ε l rS zS (fineObs ε s rS (c ω'.2) (w ω'.2))).2.1 =
          coarseIdx ε l (c ω'.2) from rfl,
        show (lastLabel ε l rS zS (fineObs ε s rS (c ω.2) (w ω.2))).2.1 =
          coarseIdx ε l (c ω.2) from rfl, h1], h2⟩
  have hpair := mutInf_pair (lawOf p) Prod.fst
    (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) σf
  have hcmi := condMutInf_le_condEnt hPnn (P := lawOf p) Prod.fst σf
    (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))
  have hce := condEnt_le_ent hPnn hP1 σf
    (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))
  have hent := ent_le_log_card hPnn hP1 σf
  have hcard : ((univ.image σf).card : ℝ) ≤ 72 := by
    have h1 : (univ.image σf).card ≤ Fintype.card LastSub := card_le_univ _
    have h2 : Fintype.card LastSub = 32 := by simp [LastSub]
    have : (univ.image σf).card ≤ 72 := by omega
    exact_mod_cast this
  have hlog72 : Real.log ((univ.image σf).card : ℝ) ≤ Real.log 72 := by
    rcases Nat.eq_zero_or_pos (univ.image σf).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast hpos) hcard
  have hscore : score (lawOf p) Prod.fst L (fun x => lastTime ε l (L x).1) =
      2 * condEnt (lawOf p) (fun x => coarseIdx ε l (c x.2)) Prod.fst -
        (mutInf (lawOf p) Prod.fst
            (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) +
          condMutInf (lawOf p) Prod.fst σf
            (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))) := by
    unfold score
    rw [hcond, ← hpair]
  rw [hscore] at hb
  have hb' : 2 * condEnt (lawOf p) (fun x => coarseIdx ε l (c x.2)) Prod.fst -
        (mutInf (lawOf p) Prod.fst
            (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) +
          condMutInf (lawOf p) Prod.fst σf
            (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2)))) ≤
      (h + β * (1 - l) + κ - (1 - γ) * l) * Real.log (1 / ε) := by
    have h1 : (2 * condEnt (lawOf p) (fun x => coarseIdx ε l (c x.2)) Prod.fst -
        (mutInf (lawOf p) Prod.fst
            (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))) +
          condMutInf (lawOf p) Prod.fst σf
            (fun x => lastLabel ε l rS zS (fineObs ε s rS (c x.2) (w x.2))))) /
          Real.log (1 / ε) ≤ h + β * (1 - l) + κ - (1 - γ) * l := by linarith
    rwa [div_le_iff₀ hlog] at h1
  linarith

end Submission.Obl.br3_isotropic_uniform_rate_gap
