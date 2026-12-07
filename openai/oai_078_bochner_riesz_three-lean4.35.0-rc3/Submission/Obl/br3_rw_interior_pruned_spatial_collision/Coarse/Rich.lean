/- Adapted from this LOT tree, o151, session x0553, commit e007368,
Submission/Lib/BR3CoarseBudget/Rich.lean. Original attributions are retained below.
This candidate is not yet in lib; replace with its accepted import when admitted. -/

import Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse.Union

/-!
Part of `Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse` (x0553, from o151 branch x0553).

# Rich coarse labels carry few points, and the kept double count

For coarse fibres `K c` of line-cell labels attached to the occupied point cells, the
*users* of a label are the occupied cells whose fibre contains it. A label is rich when
it has more than `M` users. Two finite facts:

* `rich_cells_few`: if `M` exceeds `144 I / (ca (5h)^(-b+α) μ)` (`I` the total number
  of cell/label incidences), then the points lying in cells whose coarse fibre is at
  least half rich are fewer than a `1/Λ` share, as soon as the incidence bound at
  scale `5 h` tolerates the loss `2 A Λ` (via `coarse_union_bound` on the rich part).
* `kept_double_count`: line families attached to the cells, all of whose lines carry a
  label of their cell with at most `M` users, have total size at most `M` times the
  size of their union.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)

/-- The users of a label: cells of `cells` whose coarse fibre contains it. -/
noncomputable def users (cells : Finset (ℤ × ℤ)) (K : ℤ × ℤ → Finset (ℤ × ℤ))
    (c' : ℤ × ℤ) : ℕ := by
  classical
  exact (cells.filter (fun c => c' ∈ K c)).card

/-- The rich labels: more than `M` users. -/
noncomputable def richLabels (cells : Finset (ℤ × ℤ)) (K : ℤ × ℤ → Finset (ℤ × ℤ))
    (M : ℝ) : Finset (ℤ × ℤ) := by
  classical
  exact (cells.biUnion K).filter (fun c' => M < (users cells K c' : ℝ))

/-- Double count of cell/label incidences by labels. -/
theorem sum_card_eq_sum_users (cells : Finset (ℤ × ℤ)) (K : ℤ × ℤ → Finset (ℤ × ℤ)) :
    (∑ c ∈ cells, (K c).card) = ∑ c' ∈ cells.biUnion K, users cells K c' := by
  classical
  unfold users
  have h1 : ∀ c ∈ cells, (K c).card =
      ∑ c' ∈ cells.biUnion K, (if c' ∈ K c then 1 else 0) := by
    intro c hc
    rw [Finset.sum_boole]
    congr 1
    ext c'
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro h'
      exact ⟨⟨c, hc, h'⟩, h'⟩
    · intro h'
      exact h'.2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c' _
  rw [Finset.sum_boole]
  simp

/-- Few rich labels: their number times `M` is at most the number of incidences. -/
theorem card_richLabels_le (cells : Finset (ℤ × ℤ)) (K : ℤ × ℤ → Finset (ℤ × ℤ))
    {M : ℝ} (hM : 0 < M) :
    ((richLabels cells K M).card : ℝ) * M ≤ ∑ c ∈ cells, ((K c).card : ℝ) := by
  classical
  have hsum := sum_card_eq_sum_users cells K
  have hsum' : (∑ c ∈ cells, ((K c).card : ℝ)) =
      ∑ c' ∈ cells.biUnion K, (users cells K c' : ℝ) := by exact_mod_cast hsum
  rw [hsum']
  unfold richLabels
  calc
    (((cells.biUnion K).filter (fun c' => M < (users cells K c' : ℝ))).card : ℝ) * M
        = ∑ _c' ∈ (cells.biUnion K).filter (fun c' => M < (users cells K c' : ℝ)), M := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c' ∈ (cells.biUnion K).filter (fun c' => M < (users cells K c' : ℝ)),
          (users cells K c' : ℝ) := by
          apply Finset.sum_le_sum
          intro c' hc'
          exact (Finset.mem_filter.mp hc').2.le
    _ ≤ ∑ c' ∈ cells.biUnion K, (users cells K c' : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro c' _ _
          exact Nat.cast_nonneg _

/-- **Rich cells carry few points.** Under the hypotheses of `coarse_union_bound`,
with a loss reserve `Λ`, the points of `P` lying in cells whose coarse fibre is at least
half rich are fewer than `#P / Λ`. -/
theorem rich_cells_few {s d b α ηa ρa ca : ℝ} (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane),
      Cfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ h A μ Λ M : ℝ} {J : ℕ} (hδ : 0 < δ) (hδh : δ ≤ h) (h5 : 5 * h < ρa)
    (hA : 1 ≤ A) (hμ : 0 < μ) (hJ : 1 ≤ J) (hΛ : 1 ≤ Λ) (hM : 0 < M)
    (hloss : 288 * ((J : ℝ) * J) * (2 * A * Λ) ≤ (5 * h) ^ (-ηa))
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPcard : P.card < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (V : Finset Plane) (hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (K : ℤ × ℤ → Finset (ℤ × ℤ))
    (hKreal : ∀ x ∈ P, ∀ c' ∈ K (cell h x), ∃ y ∈ P, cell h y = cell h x ∧
      ∃ l ∈ V, cell h l = c' ∧ |y 1 - l 0 * y 0 - l 1| ≤ δ)
    (hKcard : ∀ x ∈ P, (K (cell h x)).card < 2 ^ J ∧ μ ≤ (K (cell h x)).card)
    (hKfrost : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), h ≤ r →
      (((K (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ) ≤
        A * r ^ s * μ)
    (hMbig : 144 * (∑ c ∈ P.image (cell h), ((K c).card : ℝ)) <
      M * (ca * (5 * h) ^ (-b + α) * μ)) :
    Λ * ((P.filter (fun x => (K (cell h x)).card ≤
      2 * ((K (cell h x)).filter (fun c' => c' ∈ richLabels (P.image (cell h)) K M)).card)).card
        : ℝ) < P.card := by
  classical
  set R := richLabels (P.image (cell h)) K M with hR
  set Pr := P.filter (fun x => (K (cell h x)).card ≤
    2 * ((K (cell h x)).filter (fun c' => c' ∈ R)).card) with hPr
  by_contra hcon
  push Not at hcon
  have hPrP : Pr ⊆ P := Finset.filter_subset _ _
  have hPpos : 0 < P.card := Finset.card_pos.mpr hP
  have hPr_ne : Pr.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have : Pr.card = 0 := by omega
    rw [this] at hcon
    simp only [CharP.cast_eq_zero, mul_zero] at hcon
    have : (0 : ℝ) < P.card := by exact_mod_cast hPpos
    linarith
  -- the rich part as a family of coarse fibres
  let Kr : ℤ × ℤ → Finset (ℤ × ℤ) := fun c => (K c).filter (fun c' => c' ∈ R)
  have hPr_cell : ∀ x ∈ Pr, ∀ y ∈ P, cell h y = cell h x → y ∈ Pr := by
    intro x hx y hy hyx
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    rw [hyx]
    exact (Finset.mem_filter.mp hx).2
  have hbound := coarse_union_bound (s := s) (d := d) (b := b) (α := α) hd2 hB hca
    (δ := δ) (h := h) (A := 2 * A * Λ) (μ := μ / 2) (J := J) hδ hδh h5
    (by nlinarith) (by positivity) hJ hloss Pr hPr_ne
    (fun x hx => hPbox x (hPrP hx)) ((Finset.card_le_card hPrP).trans_lt hPcard)
    (by
      intro z r hr
      have h1 := hPfrost z r hr
      have h2 : ((Pr.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hPrP)
      have hrd : 0 ≤ r ^ d := Real.rpow_nonneg (hδ.le.trans hr) _
      have h3 : A * r ^ d * P.card ≤ (2 * A * Λ) * r ^ d * Pr.card := by
        have := mul_le_mul_of_nonneg_left hcon (by positivity : 0 ≤ A * r ^ d)
        nlinarith [Nat.cast_nonneg (α := ℝ) Pr.card]
      linarith)
    V hVbox Kr
    (by
      intro x hx c' hc'
      obtain ⟨y, hy, hyc, l, hl, hlc, hinc⟩ :=
        hKreal x (hPrP hx) c' (Finset.filter_subset _ _ hc')
      exact ⟨y, hPr_cell x hx y hy hyc, hyc, l, hl, hlc, hinc⟩)
    (by
      intro x hx
      have hxP := hPrP hx
      refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (hKcard x hxP).1, ?_⟩
      have h1 := (hKcard x hxP).2
      have h2 : ((K (cell h x)).card : ℝ) ≤ 2 * ((Kr (cell h x)).card : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hx).2
      linarith)
    (by
      intro x hx z r hr
      have h1 := hKfrost x (hPrP hx) z r hr
      have h2 : (((Kr (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ)
          ≤ (((K (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hr0 : 0 ≤ r ^ s := Real.rpow_nonneg ((hδ.trans_le hδh).le.trans hr) _
      have h3 : A * r ^ s * μ ≤ (2 * A * Λ) * r ^ s * (μ / 2) := by
        have : A * r ^ s * μ * 1 ≤ A * r ^ s * μ * Λ :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
        nlinarith
      linarith)
  -- the rich part only uses rich labels
  have hsub : Pr.biUnion (fun x => Kr (cell h x)) ⊆ R := by
    intro c' hc'
    obtain ⟨x, -, hc'⟩ := Finset.mem_biUnion.mp hc'
    exact (Finset.mem_filter.mp hc').2
  have hR_card := card_richLabels_le (P.image (cell h)) K hM
  have hU : ((Pr.biUnion (fun x => Kr (cell h x))).card : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfac : 0 < ca * (5 * h) ^ (-b + α) * μ := by
    by_contra hneg
    push Not at hneg
    have hI : 0 ≤ ∑ c ∈ P.image (cell h), ((K c).card : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    nlinarith
  -- `ca (5h)^(-b+α) μ / 144 ≤ #R ≤ I / M`, against the choice of `M`
  have h1 : ca * (5 * h) ^ (-b + α) * (μ / 2) / 72 ≤ R.card := hbound.trans hU
  have h2 : (ca * (5 * h) ^ (-b + α) * μ) * M ≤ 144 * (R.card * M) := by nlinarith
  linarith

/-- **Rich cells carry few points, fractional form.** As `rich_cells_few`, for cells
whose coarse fibre has at least a fraction `τ` of rich labels: under the loss reserve
`288 J^2 (A Λ / τ) ≤ (5h)^(-ηa)` and `72 I < M ca (5h)^(-b+α) τ μ`, such cells hold fewer
than `#P / Λ` points. -/
theorem rich_cells_few_frac {s d b α ηa ρa ca : ℝ} (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ)
      (T : Plane → Finset Plane),
      Cfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {δ h A μ Λ M τ : ℝ} {J : ℕ} (hδ : 0 < δ) (hδh : δ ≤ h) (h5 : 5 * h < ρa)
    (hA : 1 ≤ A) (hμ : 0 < μ) (hJ : 1 ≤ J) (hΛ : 1 ≤ Λ) (hM : 0 < M)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hloss : 288 * ((J : ℝ) * J) * (A * Λ / τ) ≤ (5 * h) ^ (-ηa))
    (P : Finset Plane) (hP : P.Nonempty)
    (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hPcard : P.card < 2 ^ J)
    (hPfrost : ∀ (z : Plane) (r : ℝ), δ ≤ r →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A * r ^ d * P.card)
    (V : Finset Plane) (hVbox : ∀ l ∈ V, |l 0| ≤ 1 ∧ |l 1| ≤ 1)
    (K : ℤ × ℤ → Finset (ℤ × ℤ))
    (hKreal : ∀ x ∈ P, ∀ c' ∈ K (cell h x), ∃ y ∈ P, cell h y = cell h x ∧
      ∃ l ∈ V, cell h l = c' ∧ |y 1 - l 0 * y 0 - l 1| ≤ δ)
    (hKcard : ∀ x ∈ P, (K (cell h x)).card < 2 ^ J ∧ μ ≤ (K (cell h x)).card)
    (hKfrost : ∀ x ∈ P, ∀ (z : Plane) (r : ℝ), h ≤ r →
      (((K (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ) ≤
        A * r ^ s * μ)
    (hMbig : 72 * (∑ c ∈ P.image (cell h), ((K c).card : ℝ)) <
      M * (ca * (5 * h) ^ (-b + α) * (τ * μ))) :
    Λ * ((P.filter (fun x => τ * ((K (cell h x)).card : ℝ) ≤
      (((K (cell h x)).filter (fun c' => c' ∈ richLabels (P.image (cell h)) K M)).card : ℝ))).card
        : ℝ) < P.card := by
  classical
  set R := richLabels (P.image (cell h)) K M with hR
  set Pr := P.filter (fun x => τ * ((K (cell h x)).card : ℝ) ≤
    (((K (cell h x)).filter (fun c' => c' ∈ R)).card : ℝ)) with hPr
  by_contra hcon
  push Not at hcon
  have hPrP : Pr ⊆ P := Finset.filter_subset _ _
  have hPpos : 0 < P.card := Finset.card_pos.mpr hP
  have hPr_ne : Pr.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have : Pr.card = 0 := by omega
    rw [this] at hcon
    simp only [CharP.cast_eq_zero, mul_zero] at hcon
    have : (0 : ℝ) < P.card := by exact_mod_cast hPpos
    linarith
  let Kr : ℤ × ℤ → Finset (ℤ × ℤ) := fun c => (K c).filter (fun c' => c' ∈ R)
  have hPr_cell : ∀ x ∈ Pr, ∀ y ∈ P, cell h y = cell h x → y ∈ Pr := by
    intro x hx y hy hyx
    refine Finset.mem_filter.mpr ⟨hy, ?_⟩
    rw [hyx]
    exact (Finset.mem_filter.mp hx).2
  have hAΛτ : 1 ≤ A * Λ / τ := by
    rw [le_div_iff₀ hτ]
    nlinarith
  have hbound := coarse_union_bound (s := s) (d := d) (b := b) (α := α) hd2 hB hca
    (δ := δ) (h := h) (A := A * Λ / τ) (μ := τ * μ) (J := J) hδ hδh h5
    hAΛτ (by positivity) hJ hloss Pr hPr_ne
    (fun x hx => hPbox x (hPrP hx)) ((Finset.card_le_card hPrP).trans_lt hPcard)
    (by
      intro z r hr
      have h1 := hPfrost z r hr
      have h2 : ((Pr.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ((P.filter (fun x => dist x z ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hPrP)
      have hrd : 0 ≤ r ^ d := Real.rpow_nonneg (hδ.le.trans hr) _
      have h3 : A * r ^ d * P.card ≤ (A * Λ / τ) * r ^ d * Pr.card := by
        have hΛτ : Λ ≤ Λ / τ := by
          rw [le_div_iff₀ hτ]
          nlinarith
        have h4 := mul_le_mul_of_nonneg_left hcon (by positivity : 0 ≤ A * r ^ d)
        have h5' : A * r ^ d * (Λ * Pr.card) ≤ A * r ^ d * ((Λ / τ) * Pr.card) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hΛτ (Nat.cast_nonneg _)
        have e : A * r ^ d * ((Λ / τ) * Pr.card) = (A * Λ / τ) * r ^ d * Pr.card := by ring
        linarith
      linarith)
    V hVbox Kr
    (by
      intro x hx c' hc'
      obtain ⟨y, hy, hyc, l, hl, hlc, hinc⟩ :=
        hKreal x (hPrP hx) c' (Finset.filter_subset _ _ hc')
      exact ⟨y, hPr_cell x hx y hy hyc, hyc, l, hl, hlc, hinc⟩)
    (by
      intro x hx
      have hxP := hPrP hx
      refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (hKcard x hxP).1, ?_⟩
      have h1 := (hKcard x hxP).2
      have h2 := (Finset.mem_filter.mp hx).2
      have : τ * μ ≤ τ * ((K (cell h x)).card : ℝ) := mul_le_mul_of_nonneg_left h1 hτ.le
      exact this.trans h2)
    (by
      intro x hx z r hr
      have h1 := hKfrost x (hPrP hx) z r hr
      have h2 : (((Kr (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ)
          ≤ (((K (cell h x)).filter (fun c' => dist (cellRep V h c') z ≤ r)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
      have hr0 : 0 ≤ r ^ s := Real.rpow_nonneg ((hδ.trans_le hδh).le.trans hr) _
      have h3 : A * r ^ s * μ ≤ (A * Λ / τ) * r ^ s * (τ * μ) := by
        have e : (A * Λ / τ) * r ^ s * (τ * μ) = A * r ^ s * μ * Λ := by
          field_simp
        rw [e]
        have : A * r ^ s * μ * 1 ≤ A * r ^ s * μ * Λ :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
        linarith
      linarith)
  have hsub : Pr.biUnion (fun x => Kr (cell h x)) ⊆ R := by
    intro c' hc'
    obtain ⟨x, -, hc'⟩ := Finset.mem_biUnion.mp hc'
    exact (Finset.mem_filter.mp hc').2
  have hR_card := card_richLabels_le (P.image (cell h)) K hM
  have hU : ((Pr.biUnion (fun x => Kr (cell h x))).card : ℝ) ≤ (R.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hI : 0 ≤ ∑ c ∈ P.image (cell h), ((K c).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h1 : ca * (5 * h) ^ (-b + α) * (τ * μ) / 72 ≤ R.card := hbound.trans hU
  have h2 : (ca * (5 * h) ^ (-b + α) * (τ * μ)) * M ≤ 72 * (R.card * M) := by nlinarith
  linarith

/-- **Kept double count.** If every line of `Lc c` carries a label of the fibre of `c`
with at most `M` users, the total size of the families is at most `M` times the size of
their union. -/
theorem kept_double_count (cells : Finset (ℤ × ℤ)) (K : ℤ × ℤ → Finset (ℤ × ℤ))
    (label : Plane → ℤ × ℤ) (Lc : ℤ × ℤ → Finset Plane) {M : ℝ}
    (hkept : ∀ c ∈ cells, ∀ l ∈ Lc c, label l ∈ K c ∧ (users cells K (label l) : ℝ) ≤ M) :
    (∑ c ∈ cells, ((Lc c).card : ℝ)) ≤ M * (cells.biUnion Lc).card := by
  classical
  have h1 : ∀ c ∈ cells, ((Lc c).card : ℝ) =
      ∑ l ∈ cells.biUnion Lc, (if l ∈ Lc c then (1 : ℝ) else 0) := by
    intro c hc
    rw [Finset.sum_boole]
    congr 2
    ext l
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · intro h'
      exact ⟨⟨c, hc, h'⟩, h'⟩
    · intro h'
      exact h'.2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  calc
    (∑ l ∈ cells.biUnion Lc, ∑ c ∈ cells, (if l ∈ Lc c then (1 : ℝ) else 0))
        ≤ ∑ _l ∈ cells.biUnion Lc, M := by
          apply Finset.sum_le_sum
          intro l hl
          obtain ⟨c₀, hc₀, hl₀⟩ := Finset.mem_biUnion.mp hl
          have hM := (hkept c₀ hc₀ l hl₀).2
          rw [Finset.sum_boole]
          calc
            (((cells.filter (fun c => l ∈ Lc c)).card : ℕ) : ℝ)
                ≤ ((cells.filter (fun c => label l ∈ K c)).card : ℝ) := by
                  apply Nat.cast_le.mpr
                  apply Finset.card_le_card
                  intro c hc
                  obtain ⟨hcs, hlc⟩ := Finset.mem_filter.mp hc
                  exact Finset.mem_filter.mpr ⟨hcs, (hkept c hcs l hlc).1⟩
            _ = (users cells K (label l) : ℝ) := by
                  unfold users
                  rfl
            _ ≤ M := hM
    _ = M * (cells.biUnion Lc).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Coarse
