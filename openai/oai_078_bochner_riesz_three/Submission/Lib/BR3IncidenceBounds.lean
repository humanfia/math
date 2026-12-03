import Submission.Lib.BR3TwoSided.Cells
import Submission.Lib.BR3Incidence
import Submission.Lib.BR3Wolff
import Submission.Lib.BR3UniformABC
import Submission.Lib.BR3PacketPreparation.BufferedGrid
import Submission.Lib.BR3PacketScore.ScoreLogSum
import Submission.Lib.BR3ABCTools.MixtureNC
import Submission.Lib.BR3FiniteCore.Floor

/-!
Exact fibers, parameter stability and explicit losses for finite incidence bounds.

Adapted from: here:o078

These are x0283's proofs of input-loss perturbation, compact uniformization,
elementary reductions, local coordinate bounds and uniform weighted ABC
constants. The geometric recurrence is an explicit hypothesis where used.
-/

/-!
Exact-cardinality configurations and the quantified incidence bounds used in
the uniform subcritical step. All changes of the dimension parameters keep
track of their cost in the input loss.
-/



namespace Submission.Lib.BR3IncidenceBounds

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The configurations of the frozen step have a common positive integer
fiber cardinality. Positivity of that integer is supplied separately. -/
structure Configuration (ρ η s d : ℝ) (m : ℕ) (P : Finset Plane)
    (T : Plane → Finset Plane) : Prop
    extends Submission.Lib.BR3Incidence.Configuration ρ η s d m P T where
  card_eq : ∀ x ∈ P, (T x).card = m

/-- A bound at a specified output loss. -/
def Estimate (s d b α : ℝ) : Prop := by
  classical
  exact ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        0 < m → Configuration ρ η s d m P T →
          c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

/-- An exponent available with every positive output loss. -/
def IncidenceBound (s d b : ℝ) : Prop := ∀ α : ℝ, 0 < α → Estimate s d b α

/-- The compact parameter windows in the frozen statement. -/
def Window (κ : ℝ) : Set (ℝ × ℝ) :=
  {p | κ ≤ p.1 ∧ p.1 ≤ 1 - κ ∧ p.1 + κ ≤ p.2 ∧ p.2 ≤ 2 - p.1}

/-- The slope/point parameters of the bush projection belong to a larger
window. They need not remain in the original window; for example
`κ=1/5, s=3/10, d=1/2, γ=1/100` gives new slope `11/100`. -/
theorem reflected_parameters_mem_window_half {κ γ s d : ℝ}
    (hκ : 0 < κ) (h : (s, d) ∈ Window κ)
    (hγ : 0 ≤ γ) (hγs : γ ≤ s / 2) :
    (((d - s) / 2 + γ, (d + s) / 2 - γ + s) : ℝ × ℝ) ∈ Window (κ / 2) := by
  change κ ≤ s ∧ s ≤ 1 - κ ∧ s + κ ≤ d ∧ d ≤ 2 - s at h
  rcases h with ⟨hks, hs1, hsd, hd⟩
  change κ / 2 ≤ (d - s) / 2 + γ ∧
    (d - s) / 2 + γ ≤ 1 - κ / 2 ∧
    (d - s) / 2 + γ + κ / 2 ≤ (d + s) / 2 - γ + s ∧
    (d + s) / 2 - γ + s ≤ 2 - ((d - s) / 2 + γ)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A rich-tube scale estimate with a half-deficiency longitudinal loss
leaves a uniform positive power of the original resolution. -/
theorem deficiency_zoom_scale_bound {κ γ s d η ε ρ R : ℝ}
    (hκ : 0 < κ) (hw : (s, d) ∈ Window κ) (hγ : 0 < γ)
    (hγs : γ ≤ s / 2) (hbudget : η + ε ≤ γ / 4)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    let a := (d + s) / 2 - γ
    let β := (d - s) / 2 + γ / 2
    ρ / R ≤ ((3 : ℝ) ^ d) ^ (1 / (d - β)) *
      ρ ^ (1 - (η + ε + a) / (d - β)) →
      ρ / R ≤ 9 * ρ ^ (γ / 4) := by
  dsimp only
  let a := (d + s) / 2 - γ
  let β := (d - s) / 2 + γ / 2
  change ρ / R ≤ ((3 : ℝ) ^ d) ^ (1 / (d - β)) *
    ρ ^ (1 - (η + ε + a) / (d - β)) → _
  intro hzoom
  change κ ≤ s ∧ s ≤ 1 - κ ∧ s + κ ≤ d ∧ d ≤ 2 - s at hw
  rcases hw with ⟨hs, hs1, hsd, hd⟩
  have hden : 0 < d - β := by dsimp [β]; linarith
  have hden1 : d - β ≤ 1 := by dsimp [β]; linarith
  have hratio : d ≤ 2 * (d - β) := by dsimp [β]; linarith
  have hC : ((3 : ℝ) ^ d) ^ (1 / (d - β)) ≤ 9 := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    have he : d * (1 / (d - β)) ≤ 2 := by
      simpa only [one_div, div_eq_mul_inv, one_mul] using (div_le_iff₀ hden).mpr hratio
    calc
      (3 : ℝ) ^ (d * (1 / (d - β))) ≤ (3 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) he
      _ = 9 := by norm_num
  have hnum : (d - β) - (η + ε + a) = γ / 2 - η - ε := by
    dsimp [a, β]
    ring
  have heq : 1 - (η + ε + a) / (d - β) = (γ / 2 - η - ε) / (d - β) := by
    calc
      _ = ((d - β) - (η + ε + a)) / (d - β) := by
        rw [sub_div, div_self hden.ne']
      _ = _ := by rw [hnum]
  have hexp : γ / 4 ≤ 1 - (η + ε + a) / (d - β) := by
    rw [heq]
    apply (le_div_iff₀ hden).mpr
    have hmul : γ / 4 * (d - β) ≤ γ / 4 := by
      simpa using mul_le_mul_of_nonneg_left hden1 (by positivity : 0 ≤ γ / 4)
    exact hmul.trans (by linarith)
  exact hzoom.trans (mul_le_mul hC
    (Real.rpow_le_rpow_of_exponent_ge hρ hρ1 hexp)
    (Real.rpow_nonneg hρ.le _) (by norm_num))

/-- At the finest scale, an atom bounds the Frostman exponent by the
cardinality exponent plus the input loss. Separation is not needed. -/
theorem nonconcentrated_exponent_le_size {E : Type*} [PseudoMetricSpace E]
    {ρ η σ t : ℝ} {P : Finset E}
    (h : Nonconcentrated ρ σ (ρ ^ (-η)) P)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hne : P.Nonempty)
    (hcard : (P.card : ℝ) ≤ ρ ^ (-t)) : σ ≤ t + η := by
  have hp := (h.card_lower hρ hρ1.le hne).trans hcard
  have hexp := (Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1).mp hp
  linarith

/-- Raising a dimension by at most the increase in the input loss preserves
the normalized ball bounds. -/
theorem nonconcentrated_change {E : Type*} [PseudoMetricSpace E]
    {ρ η η' d d' : ℝ} {P : Finset E}
    (h : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hρ : 0 < ρ) (_hρ1 : ρ ≤ 1) (hη : η ≤ η')
    (hd : d' ≤ d + (η' - η)) :
    Nonconcentrated ρ d' (ρ ^ (-η')) P := by
  intro z r hρr hr1
  have hr : 0 < r := hρ.trans_le hρr
  have hδ : 0 ≤ η' - η := sub_nonneg.mpr hη
  have hp : ρ ^ (η' - η) * r ^ d ≤ r ^ d' := by
    calc
      ρ ^ (η' - η) * r ^ d ≤ r ^ (η' - η) * r ^ d :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρr hδ)
          (Real.rpow_nonneg hr.le _)
      _ = r ^ (d + (η' - η)) := by rw [← Real.rpow_add hr]; congr 1; ring
      _ ≤ r ^ d' := Real.rpow_le_rpow_of_exponent_ge hr hr1 hd
  have heq : ρ ^ (-η) * r ^ d =
      ρ ^ (-η') * (ρ ^ (η' - η) * r ^ d) := by
    rw [← mul_assoc, ← Real.rpow_add hρ]
    congr 2
    ring
  refine (h z r hρr hr1).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [heq]
  exact mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hρ.le _)

theorem Configuration.change {ρ η η' s s' d d' : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d m P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η')
    (hs : s' ≤ s + (η' - η)) (hd : d' ≤ d + (η' - η)) :
    Configuration ρ η' s' d' m P T where
  nonempty := h.nonempty
  point_bound := h.point_bound
  point_sep := h.point_sep
  point_nc := nonconcentrated_change h.point_nc hρ hρ1 hη hd
  card_lower := h.card_lower
  card_upper := h.card_upper
  line_bound := h.line_bound
  line_sep := h.line_sep
  line_nc := fun x hx => nonconcentrated_change (h.line_nc x hx) hρ hρ1 hη hs
  incident := h.incident
  card_eq := h.card_eq

theorem Configuration.of_frozen {ρ η s d : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (hne : P.Nonempty)
    (hbound : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hnc : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hT : ∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-η)) (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) :
    Configuration ρ η s d m P T where
  nonempty := hne
  point_bound := hbound
  point_sep := hsep
  point_nc := hnc
  card_lower := by intro x hx; rw [(hT x hx).1]
  card_upper := by
    intro x hx
    rw [(hT x hx).1]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  line_bound := fun x hx => (hT x hx).2.1
  line_sep := fun x hx => (hT x hx).2.2.1
  line_nc := fun x hx => (hT x hx).2.2.2.1
  incident := fun x hx => (hT x hx).2.2.2.2
  card_eq := fun x hx => (hT x hx).1

/-- Decreasing the desired exponent or increasing the output loss weakens
the conclusion. The scale threshold is restricted to one. -/
theorem Estimate.mono_output {s d b α b' α' : ℝ}
    (h : Estimate s d b α) (hb : b' - α' ≤ b - α) :
    Estimate s d b' α' := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η, min ρ₀ 1, c, hη, lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  have hp : ρ ^ (-b' + α') ≤ ρ ^ (-b + α) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hc.le)
    (Nat.cast_nonneg m)).trans
      (h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P m T hm hcfg)

theorem Estimate.to_incidenceBound {s d b : ℝ} (h : Estimate s d b 0) :
    IncidenceBound s d b := by
  intro α hα
  exact h.mono_output (by linarith)

theorem IncidenceBound.mono {s d b b' : ℝ}
    (h : IncidenceBound s d b) (hb : b' ≤ b) : IncidenceBound s d b' := by
  intro α hα
  exact (h α hα).mono_output (by linarith)

/-- A fixed bound continues to hold for nearby smaller dimensions, because
the available positive input loss absorbs their change. -/
theorem Estimate.nearby {s d b α : ℝ} (h : Estimate s d b α) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s' d' : ℝ,
      s - ε ≤ s' → d - ε ≤ d' → Estimate s' d' b α := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η / 2, half_pos hη, ?_⟩
  intro s' d' hs hd
  refine ⟨η / 2, min ρ₀ 1, c, half_pos hη,
    lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  exact h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P m T hm
    (hcfg.change hρ hρ1 (by linarith) (by linarith) (by linarith))

theorem Configuration.weaken {ρ η η' s s' d d' : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d m P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : η ≤ η')
    (hs : s' ≤ s) (hd : d' ≤ d) :
    Configuration ρ η' s' d' m P T :=
  ⟨h.toConfiguration.weaken hρ hρ1 hη hs hd, h.card_eq⟩

theorem Estimate.mono_dimensions {s d s' d' b α : ℝ}
    (h : Estimate s d b α) (hs : s ≤ s') (hd : d ≤ d') :
    Estimate s' d' b α := by
  classical
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ := h
  refine ⟨η, min ρ₀ 1, c, hη, lt_min hρ₀ zero_lt_one, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hρ1 : ρ ≤ 1 := (hρsmall.trans_le (min_le_right _ _)).le
  exact h ρ hρ (hρsmall.trans_le (min_le_left _ _)) P m T hm
    (hcfg.weaken hρ hρ1 le_rfl hs hd)

theorem IncidenceBound.mono_dimensions {s d s' d' b : ℝ}
    (h : IncidenceBound s d b) (hs : s ≤ s') (hd : d ≤ d') :
    IncidenceBound s' d' b := by
  intro α hα
  exact (h α hα).mono_dimensions hs hd

/-- Arbitrarily close lower exponents give the limiting exponent, because
the conclusion allows every positive output loss. -/
theorem IncidenceBound.closed_exponent {s d b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → IncidenceBound s d (b - ε)) :
    IncidenceBound s d b := by
  intro α hα
  exact (h (α / 2) (half_pos hα) (α / 2) (half_pos hα)).mono_output (by linarith)

/-- After an arbitrarily small loss in the output exponent, an incidence
bound persists on a neighborhood of its dimension parameters. -/
theorem IncidenceBound.nearby_exponent {s d b ε : ℝ}
    (h : IncidenceBound s d b) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s' d' : ℝ,
      s - δ ≤ s' → d - δ ≤ d' → IncidenceBound s' d' (b - ε) := by
  obtain ⟨δ, hδ, hnear⟩ := (h (ε / 2) (half_pos hε)).nearby
  refine ⟨δ, hδ, ?_⟩
  intro s' d' hs hd
  apply Estimate.to_incidenceBound
  exact (hnear s' d' hs hd).mono_output (by linarith)

/-- Scalar bookkeeping for a two-scale recurrence when its coarse,
projection and fine estimates all use the uncapped subcritical exponent.
The geometric estimates and the availability of their local parameters are
explicit hypotheses. -/
theorem uncapped_profile_gain {s d γ sCoarse dCoarse bCoarse u bFine : ℝ}
    (hcoarse : (dCoarse + sCoarse) / 2 - γ ≤ bCoarse)
    (hprojection : ((2 * d - dCoarse) + sCoarse) / 2 - γ ≤ u)
    (hcolumn : u ≤ bFine)
    (hfine : ((dCoarse - bCoarse + u) + (2 * s - sCoarse)) / 2 - γ ≤ bFine) :
    (d + s) / 2 - γ + ((dCoarse - d) + (sCoarse - s)) / 6 ≤
      (bCoarse + bFine) / 2 := by
  have hpoint : (d + s) / 2 - γ + (dCoarse - d) / 4 ≤
      (bCoarse + bFine) / 2 := by linarith
  have hslope : (d + s) / 2 - γ + (sCoarse - s) / 2 ≤
      (bCoarse + bFine) / 2 := by linarith
  linarith

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

/-- A parameter window is compact, including when it is empty. -/
theorem window_isCompact (κ : ℝ) : IsCompact (Window κ) := by
  have hclosed : IsClosed {p : ℝ × ℝ | p.1 + κ ≤ p.2 ∧ p.2 ≤ 2 - p.1} :=
    (isClosed_le (continuous_fst.add_const κ) continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.sub continuous_fst))
  have hcompact :=
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc κ (1 - κ) ×ˢ Set.Icc (2 * κ) (2 - κ))).inter_right hclosed
  convert hcompact using 1
  ext p
  simp only [Window, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod,
    Set.mem_Icc]
  constructor
  · rintro ⟨hs, hs1, hsd, hd⟩
    exact ⟨⟨⟨hs, hs1⟩, ⟨by linarith, by linarith⟩⟩, hsd, hd⟩
  · rintro ⟨⟨⟨hs, hs1⟩, _⟩, hsd, hd⟩
    exact ⟨hs, hs1, hsd, hd⟩

/-- A strictly improved exponent at one parameter pair gives an improved
fixed-exponent estimate on an open neighborhood. -/
theorem incidenceBound_local_gain {b : ℝ × ℝ → ℝ} (hb : Continuous b)
    {p : ℝ × ℝ} {e : ℝ} (he : 0 < e)
    (h : IncidenceBound p.1 p.2 (b p + e)) :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ p ∈ U ∧
      ∀ q ∈ U, Estimate q.1 q.2 (b q + e / 4) 0 := by
  obtain ⟨ε, hε, hnear⟩ := (h (e / 4) (by positivity)).nearby
  let U : Set (ℝ × ℝ) :=
    {q | p.1 - ε < q.1} ∩ {q | p.2 - ε < q.2} ∩
      {q | b q < b p + e / 4}
  refine ⟨U, ?_, ?_, ?_⟩
  · exact ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)).inter
        (isOpen_lt hb continuous_const)
  · change (p.1 - ε < p.1 ∧ p.2 - ε < p.2) ∧ b p < b p + e / 4
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro q ⟨⟨hs, hd⟩, hqb⟩
    change b q < b p + e / 4 at hqb
    exact (hnear q.1 q.2 hs.le hd.le).mono_output (by linarith)

/-- Compactness makes a pointwise strict gain uniform. The input loss and
the scale and multiplicative constants may still depend on the parameters. -/
theorem uniform_gain_of_pointwise {S : Set (ℝ × ℝ)} (hS : IsCompact S)
    {b : ℝ × ℝ → ℝ} (hb : Continuous b)
    (h : ∀ p ∈ S, ∃ e : ℝ, 0 < e ∧ IncidenceBound p.1 p.2 (b p + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ p ∈ S, IncidenceBound p.1 p.2 (b p + e) := by
  classical
  by_cases hSne : S.Nonempty
  · have hloc : ∀ p : S, ∃ e : ℝ, 0 < e ∧ ∃ U : Set (ℝ × ℝ),
        IsOpen U ∧ p.1 ∈ U ∧
          ∀ q ∈ U, Estimate q.1 q.2 (b q + e) 0 := by
      intro p
      obtain ⟨e, he, hgain⟩ := h p.1 p.2
      obtain ⟨U, hU, hp, hg⟩ := incidenceBound_local_gain hb he hgain
      exact ⟨e / 4, by positivity, U, hU, hp, hg⟩
    choose e he U hU hp hgain using hloc
    obtain ⟨t, ht⟩ := hS.elim_finite_subcover U hU (by
      intro p hpS
      exact Set.mem_iUnion.mpr ⟨⟨p, hpS⟩, hp ⟨p, hpS⟩⟩)
    have htne : t.Nonempty := by
      obtain ⟨p, hpS⟩ := hSne
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hpS)
      exact ⟨i, hi⟩
    refine ⟨t.inf' htne e, (Finset.lt_inf'_iff htne).mpr (by
      intro p hpT
      exact he p), ?_⟩
    intro p hpS
    obtain ⟨i, hi, hpU⟩ := Set.mem_iUnion₂.mp (ht hpS)
    apply (hgain i p hpU).to_incidenceBound.mono
    have hmin : t.inf' htne e ≤ e i := Finset.inf'_le e hi
    linarith
  · exact ⟨1, zero_lt_one, fun p hp => False.elim (hSne ⟨p, hp⟩)⟩

/-- The conclusion of the frozen step follows from strict pointwise
improvement on its window. -/
theorem uniform_window_gain {κ γ : ℝ}
    (h : ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        IncidenceBound s d ((d + s) / 2 - γ + e) := by
  have hb : Continuous (fun p : ℝ × ℝ => (p.2 + p.1) / 2 - γ) := by
    fun_prop
  obtain ⟨e, he, hbound⟩ := uniform_gain_of_pointwise (window_isCompact κ) hb (by
    rintro p ⟨hs, hs1, hsd, hd⟩
    exact h p.1 p.2 hs hs1 hsd hd)
  exact ⟨e, he, fun s d hs hs1 hsd hd => hbound (s, d) ⟨hs, hs1, hsd, hd⟩⟩

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

/-- The classical energy bound gives exponent `s` whenever `s < d`. -/
theorem classical_incidence_bound {s d : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsd : s < d) : IncidenceBound s d s := by
  classical
  intro α hα
  have hK := Submission.Lib.BR3Incidence.energyConstant_pos hsd
  refine ⟨α / 2, 1, 1 / (64 * Submission.Lib.BR3Incidence.energyConstant d s),
    half_pos hα, zero_lt_one, by positivity, ?_⟩
  intro ρ hρ hρ1 P m T hm hcfg
  have heq : -s + 2 * (α / 2) = -s + α := by ring
  simpa only [heq] using hcfg.toConfiguration.energy_lower_bound hρ hρ1.le
    (half_pos hα).le hs hsd le_rfl hs1

/-- The two-lines estimate gives exponent `d / 2`. -/
theorem wolff_incidence_bound {s d : ℝ} (hs : 0 < s) (hd : 0 < d) :
    IncidenceBound s d (d / 2) := by
  classical
  intro α hα
  obtain ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩ :=
    Submission.Lib.BR3Wolff.wolff_estimate s d α hs hd hα
  refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  simpa only [neg_div] using h ρ hρ hρsmall P m T hcfg.toConfiguration

/-- Above the classical deficiency, a pointwise gain is elementary. -/
theorem pointwise_gain_of_classical {s d γ : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hsd : s < d)
    (hγ : (d - s) / 2 < γ) :
    ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e) := by
  refine ⟨(γ - (d - s) / 2) / 2, by linarith, ?_⟩
  apply (classical_incidence_bound hs hs1 hsd).mono
  linarith

/-- Above the two-lines deficiency, a pointwise gain is elementary. -/
theorem pointwise_gain_of_wolff {s d γ : ℝ}
    (hs : 0 < s) (hd : 0 < d) (hγ : s / 2 < γ) :
    ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e) := by
  refine ⟨(γ - s / 2) / 2, by linarith, ?_⟩
  apply (wolff_incidence_bound hs hd).mono
  linarith

/-- The critical endpoint also gives a strict gain at the top boundary of
every window, for every positive deficiency. -/
theorem pointwise_gain_of_endpoint {s γ : ℝ} (hγ : 0 < γ)
    (h : IncidenceBound s (2 - s) 1) :
    ∃ e : ℝ, 0 < e ∧
      IncidenceBound s (2 - s) (((2 - s) + s) / 2 - γ + e) := by
  refine ⟨γ / 2, half_pos hγ, h.mono ?_⟩
  linarith

/-- Only the small-deficiency, strict subcritical interior needs an
analytic improvement. Compactness and the elementary bounds give the rest. -/
theorem uniform_step_of_small_deficiency_core {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1)
    (hcore : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ + e) := by
  apply uniform_window_gain
  intro s d hs hs1 hsd hd
  have hspos : 0 < s := hκ.trans_le hs
  have hsone : s < 1 := by linarith
  have hslt : s < d := by linarith
  have hdpos : 0 < d := hspos.trans hslt
  by_cases hclassical : (d - s) / 2 < γ
  · exact pointwise_gain_of_classical hspos.le hsone.le hslt hclassical
  by_cases hwolff : s / 2 < γ
  · exact pointwise_gain_of_wolff hspos hdpos hwolff
  rcases lt_or_eq_of_le hd with hdlt | rfl
  · exact hcore s d hs hs1 hsd hdlt (le_of_not_gt hclassical) (le_of_not_gt hwolff)
  · exact pointwise_gain_of_endpoint hγ (hendpoint s hspos hsone)

/-- A uniform epsilon gain also removes a strip next to the classical
threshold from the analytic core. -/
theorem uniform_step_of_gain_core {κ γ e₁ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (he₁ : 0 < e₁)
    (hgain : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d (s + e₁))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1)
    (hcore : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ + e₁ / 2 ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ + e) := by
  apply uniform_step_of_small_deficiency_core hκ hγ hendpoint
  intro s d hs hs1 hsd hd hγd hγs
  by_cases hgap : γ + e₁ / 2 ≤ (d - s) / 2
  · exact hcore s d hs hs1 hsd hd hgap hγs
  · refine ⟨e₁ / 4, by positivity, ?_⟩
    apply (hgain s d hs hs1 hsd hd.le).mono
    have := lt_of_not_ge hgap
    linarith

/-- The endpoint estimate covers a uniform strip below the critical
boundary on every fixed window. The strip width depends on the output
loss and on the endpoint estimates. -/
theorem endpoint_strip {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → 2 - s - τ ≤ d →
      IncidenceBound s d (1 - γ / 2) := by
  classical
  let S : Set ℝ := Set.Icc κ (1 - κ)
  by_cases hSne : S.Nonempty
  · have hloc : ∀ p : S, ∃ δ : ℝ, 0 < δ ∧ ∀ s d : ℝ,
        (p : ℝ) - δ ≤ s → 2 - (p : ℝ) - δ ≤ d →
        IncidenceBound s d (1 - γ / 2) := by
      intro p
      have hs : 0 < (p : ℝ) := hκ.trans_le p.property.1
      have hs1 : (p : ℝ) < 1 := by
        have := p.property.2
        dsimp [S] at this
        linarith
      exact (hendpoint p hs hs1).nearby_exponent (half_pos hγ)
    choose δ hδ hnear using hloc
    let U (p : S) : Set ℝ :=
      Set.Ioo ((p : ℝ) - δ p / 4) ((p : ℝ) + δ p / 4)
    obtain ⟨t, ht⟩ := (isCompact_Icc : IsCompact S).elim_finite_subcover U
      (fun _ => isOpen_Ioo) (by
        intro p hp
        refine Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
        change p - δ ⟨p, hp⟩ / 4 < p ∧ p < p + δ ⟨p, hp⟩ / 4
        constructor <;> linarith [hδ ⟨p, hp⟩])
    have htne : t.Nonempty := by
      obtain ⟨p, hp⟩ := hSne
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hp)
      exact ⟨i, hi⟩
    refine ⟨t.inf' htne (fun p => δ p / 4),
      (Finset.lt_inf'_iff htne).mpr (fun p _ => div_pos (hδ p) (by norm_num)), ?_⟩
    intro s d hs hs1 hd
    obtain ⟨i, hi, hsi⟩ := Set.mem_iUnion₂.mp (ht ⟨hs, hs1⟩)
    change (i : ℝ) - δ i / 4 < s ∧ s < (i : ℝ) + δ i / 4 at hsi
    have hτ : t.inf' htne (fun p => δ p / 4) ≤ δ i / 4 :=
      Finset.inf'_le (fun p => δ p / 4) hi
    exact hnear i s d (by linarith [hδ i]) (by linarith [hδ i])
  · exact ⟨1, zero_lt_one, fun s _ hs hs1 _ =>
      False.elim (hSne ⟨s, hs, hs1⟩)⟩

/-- The remaining analytic step may be restricted both away from the
classical threshold and a positive distance below the critical boundary. -/
theorem uniform_step_of_compact_gain_core {κ γ e₁ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (he₁ : 0 < e₁)
    (hgain : ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d (s + e₁))
    (hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1)
    (hcore : ∀ τ : ℝ, 0 < τ → ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s - τ →
      γ + e₁ / 2 ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)) :
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
      IncidenceBound s d ((d + s) / 2 - γ + e) := by
  obtain ⟨τ, hτ, hstrip⟩ := endpoint_strip hκ hγ hendpoint
  apply uniform_step_of_gain_core hκ hγ he₁ hgain hendpoint
  intro s d hs hs1 hsd hd hγd hγs
  by_cases htop : 2 - s - τ ≤ d
  · refine ⟨γ / 4, by positivity, (hstrip s d hs hs1 htop).mono ?_⟩
    linarith
  · exact hcore τ hτ s d hs hs1 hsd (le_of_not_ge htop) hγd hγs

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

open Submission.Lib.BR3Incidence (Nonconcentrated)

/-- Restricting and changing coordinates costs exactly the population
ratio and the power of the inverse Lipschitz constant. The image need
not have the same cardinality as the source subset. -/
theorem nonconcentrated_local_image
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [DecidableEq F]
    {ρ d C L : ℝ} {P Q : Finset E} (φ : E → F) (ψ : F → E)
    (hρ : 0 < ρ) (hL : 0 < L) (hL1 : L ≤ 1)
    (hP : Nonconcentrated ρ d C P) (hQ : Q ⊆ P) (hQne : Q.Nonempty)
    (hmap : ∀ x ∈ Q, ∀ z : F, dist x (ψ z) ≤ L * dist (φ x) z) :
    Nonconcentrated (ρ / L) d
      (C * L ^ d * P.card / ((Q.image φ).card : ℝ)) (Q.image φ) := by
  classical
  intro z t hρt ht1
  have ht : 0 < t := (div_pos hρ hL).trans_le hρt
  have hρLt : ρ ≤ L * t := by
    simpa only [mul_comm] using (div_le_iff₀ hL).mp hρt
  have hLt1 : L * t ≤ 1 :=
    (mul_le_mul_of_nonneg_left ht1 hL.le).trans (by simpa using hL1)
  have hsub : (Q.image φ).filter (fun y => dist y z ≤ t) ⊆
      (P.filter (fun x => dist x (ψ z) ≤ L * t)).image φ := by
    intro y hy
    obtain ⟨hyQ, hyt⟩ := Finset.mem_filter.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyQ
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr
      ⟨hQ hx, (hmap x hx z).trans (mul_le_mul_of_nonneg_left hyt hL.le)⟩, rfl⟩
  have hcard : (((Q.image φ).filter (fun y => dist y z ≤ t)).card : ℝ) ≤
      ((P.filter (fun x => dist x (ψ z) ≤ L * t)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  have hne : (Q.image φ).Nonempty := hQne.image φ
  have hn : (0 : ℝ) < (Q.image φ).card := by
    exact_mod_cast hne.card_pos
  have heq :
      (C * L ^ d * P.card / ((Q.image φ).card : ℝ)) * t ^ d * (Q.image φ).card =
        C * (L * t) ^ d * P.card := by
    rw [Real.mul_rpow hL.le ht.le]
    field_simp [ne_of_gt hn]
  rw [heq]
  exact hcard.trans (hP (ψ z) (L * t) hρLt hLt1)

/-- At scale `ρ^t`, the prefix excess `f - t*d` and the original input
loss must both be paid from the remaining scale length `1-t`. -/
theorem nonconcentrated_local_image_power_budget
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [DecidableEq F]
    {ρ d η η' t f : ℝ} {P Q : Finset E} (φ : E → F) (ψ : F → E)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ht : 0 ≤ t)
    (hP : Nonconcentrated ρ d (ρ ^ (-η)) P)
    (hQ : Q ⊆ P) (hQne : Q.Nonempty)
    (hmap : ∀ x ∈ Q, ∀ z : F, dist x (ψ z) ≤ ρ ^ t * dist (φ x) z)
    (hcard : ρ ^ f * P.card ≤ ((Q.image φ).card : ℝ))
    (hbudget : η + f - t * d ≤ (1 - t) * η') :
    Nonconcentrated (ρ ^ (1 - t)) d
      ((ρ ^ (1 - t)) ^ (-η')) (Q.image φ) := by
  have hL : 0 < ρ ^ t := Real.rpow_pos_of_pos hρ t
  have hL1 : ρ ^ t ≤ 1 := Real.rpow_le_one hρ.le hρ1 ht
  have hscale : ρ / ρ ^ t = ρ ^ (1 - t) := by
    rw [Real.rpow_sub hρ, Real.rpow_one]
  have hn : (0 : ℝ) < (Q.image φ).card := by
    exact_mod_cast (hQne.image φ).card_pos
  have hpow : ρ ^ (-η) * (ρ ^ t) ^ d ≤
      (ρ ^ (1 - t)) ^ (-η') * ρ ^ f := by
    rw [← Real.rpow_mul hρ.le, ← Real.rpow_mul hρ.le,
      ← Real.rpow_add hρ, ← Real.rpow_add hρ]
    apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1
    nlinarith
  have hconstant :
      ρ ^ (-η) * (ρ ^ t) ^ d * P.card / ((Q.image φ).card : ℝ) ≤
        (ρ ^ (1 - t)) ^ (-η') := by
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ ((ρ ^ (1 - t)) ^ (-η') * ρ ^ f) * P.card :=
        mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
      _ = (ρ ^ (1 - t)) ^ (-η') * (ρ ^ f * P.card) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (Real.rpow_nonneg (by positivity) _)
  have h := (nonconcentrated_local_image φ ψ hρ hL hL1 hP hQ hQne hmap).mono_constant
    (div_pos hρ hL) hconstant
  simpa only [hscale] using h

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators

/-- The literal weighted ABC premise for parameter uniformization. -/
def WeightedABC : Prop := (∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 → ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-h) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-h) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ))

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators

/-- The robust weighted ABC conclusion at fixed constants. -/
def WeightedABCEstimate (a b g e η D : ℝ) : Prop :=
∀ δ : ℝ, 0 < δ → δ < D → ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ), A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x-y|) → (A.card : ℝ) ≤ δ ^ (-a) → (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) → (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) → (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ j ∈ B.filter (fun j => |v j-z| ≤ r), ν j ≤ δ ^ (-η) * r ^ b) → (∀ z r : ℝ, δ ≤ r → r ≤ 1 → ∑ k ∈ C.filter (fun k => |w k-z| ≤ r), ω k ≤ δ ^ (-η) * r ^ g) → ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B → δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 → δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k*v p.2)/δ⌋)).card : ℝ)

/-- The literal frozen premise supplies each fixed-parameter estimate. -/
theorem weightedABC_estimate (h : WeightedABC) {a b g : ℝ}
    (hb : 0 < b) (hba : b ≤ a) (ha : a < 1)
    (hgap : a - b < g) (hg : g ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧ WeightedABCEstimate a b g e η D := by
  exact h a b g hb hba ha hgap hg

/-- Lowering the cardinality cap, strengthening both probability ball
bounds and reducing the three constants preserves weighted ABC. -/
theorem WeightedABCEstimate.mono
    {a b g e η D a' b' g' e' η' D' : ℝ}
    (h : WeightedABCEstimate a b g e η D)
    (ha : a' ≤ a) (hb : b ≤ b') (hg : g ≤ g')
    (he : e' ≤ e) (hη : η' ≤ η) (hD : D' ≤ min D 1) :
    WeightedABCEstimate a' b' g' e' η' D' := by
  exact Submission.Lib.BR3UniformABC.abcAt_mono h ha hb hg he hη
    (hD.trans (min_le_left _ _)) (hD.trans (min_le_right _ _))

/-- Weighted ABC has common positive constants on every compact family
of admissible parameters. In particular the constants do not follow the
cardinality exponents as they vary with the resolution. -/
theorem weightedABC_uniform_compact (hABC : WeightedABC)
    {S : Set (ℝ × ℝ × ℝ)} (hS : IsCompact S)
    (hvalid : ∀ p ∈ S,
      0 < p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 < 1 ∧
        p.1 - p.2.1 < p.2.2 ∧ p.2.2 ≤ 1) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
      ∀ p ∈ S, WeightedABCEstimate p.1 p.2.1 p.2.2 e η D := by
  classical
  by_cases hSne : S.Nonempty
  · let margin : ℝ × ℝ × ℝ → ℝ := fun p =>
      min p.2.1 (min (1 - p.1) (p.2.2 - (p.1 - p.2.1)))
    have hmargin : Continuous margin := by fun_prop
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hSne hmargin.continuousOn
    obtain ⟨hb, hba, ha, hgap, hg⟩ := hvalid p hp
    have hκ : 0 < margin p := by
      exact lt_min hb (lt_min (by linarith) (by linarith))
    obtain ⟨e, η, D, he, hη, hD, hbound⟩ :=
      Submission.Lib.BR3UniformABC.weightedABC_uniform hABC hκ
    refine ⟨e, η, min D 1, he, hη, lt_min hD zero_lt_one, ?_⟩
    intro q hq
    have hqmin : margin p ≤ margin q := hmin hq
    have hqb : margin p ≤ q.2.1 := hqmin.trans (min_le_left _ _)
    have hqa : margin p ≤ 1 - q.1 :=
      (hqmin.trans (min_le_right _ _)).trans (min_le_left _ _)
    have hqg : margin p ≤ q.2.2 - (q.1 - q.2.1) :=
      (hqmin.trans (min_le_right _ _)).trans (min_le_right _ _)
    obtain ⟨_, hbaq, _, _, hgq⟩ := hvalid q hq
    exact hbound q.1 q.2.1 q.2.2 hqb hbaq (by linarith) (by linarith) hgq
  · exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one,
      fun p hp => False.elim (hSne ⟨p, hp⟩)⟩

/-- The ABC parameters remain uniformly admissible after a longitudinal
dimension loss of at most `γ`. Their margin is `2*γ-τ ≥ γ`. -/
theorem weightedABC_zoom_window (hABC : WeightedABC) {κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) :
    ∃ e η D : ℝ, 0 < e ∧ 0 < η ∧ 0 < D ∧
      ∀ s d τ : ℝ, (s, d) ∈ Window κ → γ ≤ s / 2 → 0 ≤ τ → τ ≤ γ →
        WeightedABCEstimate ((d + s) / 2 - γ) ((d - s) / 2 + γ - τ) s e η D := by
  let Z : Set ((ℝ × ℝ) × ℝ) :=
    (Window κ ×ˢ Set.Icc 0 γ) ∩ {p | 2 * γ ≤ p.1.1}
  have hZ : IsCompact Z := ((window_isCompact κ).prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_fst.comp continuous_fst))
  let f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ × ℝ := fun p =>
    ((p.1.2 + p.1.1) / 2 - γ, (p.1.2 - p.1.1) / 2 + γ - p.2, p.1.1)
  have hf : Continuous f := by fun_prop
  have hvalid : ∀ q ∈ f '' Z,
      0 < q.2.1 ∧ q.2.1 ≤ q.1 ∧ q.1 < 1 ∧ q.1 - q.2.1 < q.2.2 ∧ q.2.2 ≤ 1 := by
    rintro q ⟨p, hp, rfl⟩
    change (p.1 ∈ Window κ ∧ p.2 ∈ Set.Icc 0 γ) ∧ 2 * γ ≤ p.1.1 at hp
    rcases hp with ⟨⟨hw, ht0, htγ⟩, hγs⟩
    change κ ≤ p.1.1 ∧ p.1.1 ≤ 1 - κ ∧ p.1.1 + κ ≤ p.1.2 ∧
      p.1.2 ≤ 2 - p.1.1 at hw
    rcases hw with ⟨hs, hs1, hsd, hd⟩
    dsimp [f]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨e, η, D, he, hη, hD, hbound⟩ :=
    weightedABC_uniform_compact hABC (hZ.image hf) hvalid
  refine ⟨e, η, D, he, hη, hD, ?_⟩
  intro s d τ hw hγs ht0 htγ
  exact hbound (f ((s, d), τ))
    ⟨((s, d), τ), ⟨⟨hw, ht0, htγ⟩, by change 2 * γ ≤ s; linarith⟩, rfl⟩

end Submission.Lib.BR3IncidenceBounds

-- Further original-law finite selection tools, adapted from here:o078.
namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators

/-- The angular label in one of the sixteen buffered translates. -/
noncomputable def shiftedAngularBin (r : ℝ) (j : Fin 16) (v : ℝ) : ℤ :=
  ⌊v / r - (j : ℕ) / (16 : ℝ)⌋

/-- Centered lower populations give conditional angular bounds after
retaining whole bins of one common shifted grid. The original weights
are retained, including when rows have different supports. -/
theorem buffered_conditional_angular {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (row : Ω → A) (v : Ω → ℝ)
    {δ r s C K : ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hδ : 0 < δ) (hr : 0 < r) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hupper : ∀ t : A, ∀ z R : ℝ, δ ≤ R → R ≤ r →
      (∑ ω ∈ Finset.univ.filter (fun ω => row ω = t ∧ |v ω - z| ≤ R), p ω) ≤
        C * R ^ s * ∑ ω ∈ Finset.univ.filter (fun ω => row ω = t), p ω)
    (hlower : ∀ ω : Ω,
      (r / 64) ^ s * (∑ ν ∈ Finset.univ.filter (fun ν => row ν = row ω), p ν) ≤
        K * ∑ ν ∈ Finset.univ.filter
          (fun ν => row ν = row ω ∧ |v ν - v ω| ≤ r / 64), p ν) :
    ∃ (j : Fin 16) (V : Finset Ω),
      (3 / 4 : ℝ) * (∑ ω, p ω) ≤ ∑ ω ∈ V, p ω ∧
      (∀ ω ∈ V, ∀ ν : Ω, row ν = row ω →
        shiftedAngularBin r j (v ν) = shiftedAngularBin r j (v ω) → ν ∈ V) ∧
      ∀ (t : A) (i : ℤ) (z R : ℝ), δ ≤ R → R ≤ r →
        (∑ ω ∈ V.filter (fun ω => row ω = t ∧
          shiftedAngularBin r j (v ω) = i ∧ |v ω - z| ≤ R), p ω) ≤
          C * K * (64 : ℝ) ^ s * (R / r) ^ s *
            ∑ ω ∈ V.filter (fun ω => row ω = t ∧
              shiftedAngularBin r j (v ω) = i), p ω := by
  classical
  obtain ⟨j, B, hmass, hbuffer⟩ :=
    Submission.Lib.BR3PacketPreparation.exists_buffered_grid p hp
      (fun _ => r) (fun _ => hr) (fun ω _ => v ω)
  let V := Finset.univ.filter (fun ω => ∃ ν ∈ B,
    row ν = row ω ∧ shiftedAngularBin r j (v ν) = shiftedAngularBin r j (v ω))
  have hBV : B ⊆ V := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hω, rfl, rfl⟩
  have hwhole : ∀ ω ∈ V, ∀ ν : Ω, row ν = row ω →
      shiftedAngularBin r j (v ν) = shiftedAngularBin r j (v ω) → ν ∈ V := by
    intro ω hω ν hrow hbin
    obtain ⟨_, a, ha, harow, habin⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha,
      harow.trans hrow.symm, habin.trans hbin.symm⟩
  refine ⟨j, V, hmass.trans (Finset.sum_le_sum_of_subset_of_nonneg hBV
    (fun ω _ _ => hp ω)), hwhole, ?_⟩
  intro t i z R hδR hRr
  have hR : 0 < R := hδ.trans_le hδR
  let S := V.filter (fun ω => row ω = t ∧ shiftedAngularBin r j (v ω) = i)
  let Q := V.filter (fun ω => row ω = t ∧
    shiftedAngularBin r j (v ω) = i ∧ |v ω - z| ≤ R)
  change (∑ ω ∈ Q, p ω) ≤ C * K * (64 : ℝ) ^ s * (R / r) ^ s * ∑ ω ∈ S, p ω
  by_cases hS : S.Nonempty
  · obtain ⟨ω, hω⟩ := hS
    obtain ⟨hωV, hωrow, hωbin⟩ := Finset.mem_filter.mp hω
    obtain ⟨_, a, ha, harow, habin⟩ := Finset.mem_filter.mp hωV
    have hat : row a = t := harow.trans hωrow
    have hai : shiftedAngularBin r j (v a) = i := habin.trans hωbin
    have hball : Finset.univ.filter (fun ν => row ν = row a ∧
        |v ν - v a| ≤ r / 64) ⊆ S := by
      intro ν hν
      obtain ⟨_, hνrow, hνclose⟩ := Finset.mem_filter.mp hν
      have hb : shiftedAngularBin r j (v a) = shiftedAngularBin r j (v ν) := by
        exact hbuffer a ha (fun _ => v ν) (fun _ => hνclose) 0
      exact Finset.mem_filter.mpr ⟨hwhole a (hBV ha) ν hνrow hb.symm,
        hνrow.trans hat, hb.symm.trans hai⟩
    have hlo : (r / 64) ^ s *
        (∑ ν ∈ Finset.univ.filter (fun ν => row ν = t), p ν) ≤
          K * ∑ ν ∈ S, p ν := by
      have hh := (hlower a).trans (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hball (fun ν _ _ => hp ν)) hK)
      simpa only [hat] using hh
    have hQsub : Q ⊆ Finset.univ.filter (fun ν => row ν = t ∧ |v ν - z| ≤ R) := by
      intro ν hν
      obtain ⟨_, hνrow, _, hνclose⟩ := Finset.mem_filter.mp hν
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hνrow, hνclose⟩
    have hup := (Finset.sum_le_sum_of_subset_of_nonneg hQsub
      (fun ν _ _ => hp ν)).trans (hupper t z R hδR hRr)
    have hpow : (64 : ℝ) ^ s * (R / r) ^ s * (r / 64) ^ s = R ^ s := by
      rw [← Real.mul_rpow (by norm_num) (by positivity : 0 ≤ R / r),
        ← Real.mul_rpow (by positivity : 0 ≤ 64 * (R / r)) (by positivity : 0 ≤ r / 64)]
      congr 1
      field_simp
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by positivity : 0 < r / 64) s)).mp
    calc
      (∑ ν ∈ Q, p ν) * (r / 64) ^ s ≤
          (C * R ^ s * (∑ ν ∈ Finset.univ.filter (fun ν => row ν = t), p ν)) *
            (r / 64) ^ s := mul_le_mul_of_nonneg_right hup (by positivity)
      _ ≤ C * R ^ s * (K * ∑ ν ∈ S, p ν) := by
        have hh := mul_le_mul_of_nonneg_left hlo (mul_nonneg hC (by positivity : 0 ≤ R ^ s))
        nlinarith only [hh]
      _ = (C * K * (64 : ℝ) ^ s * (R / r) ^ s * ∑ ν ∈ S, p ν) * (r / 64) ^ s := by
        calc
          _ = C * K * ((64 : ℝ) ^ s * (R / r) ^ s * (r / 64) ^ s) *
              (∑ ν ∈ S, p ν) := by rw [hpow]; ring
          _ = _ := by ring
  · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hQe : Q = ∅ := by
      apply Finset.subset_empty.mp
      rw [← hSe]
      intro ν hν
      obtain ⟨hνV, hνrow, hνbin, _⟩ := Finset.mem_filter.mp hν
      exact Finset.mem_filter.mpr ⟨hνV, hνrow, hνbin⟩
    simp only [hSe, hQe, Finset.sum_empty, mul_zero, le_refl]

/-- The same common grid gives a conditional bound for the actual
mixture, without replacing its original row weights by uniform weights. -/
theorem buffered_averaged_angular {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (p : Ω → ℝ) (row : Ω → A) (v : Ω → ℝ)
    {δ r s C K : ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hδ : 0 < δ) (hr : 0 < r) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hupper : ∀ t : A, ∀ z R : ℝ, δ ≤ R → R ≤ r →
      (∑ ω ∈ Finset.univ.filter (fun ω => row ω = t ∧ |v ω - z| ≤ R), p ω) ≤
        C * R ^ s * ∑ ω ∈ Finset.univ.filter (fun ω => row ω = t), p ω)
    (hlower : ∀ ω : Ω,
      (r / 64) ^ s * (∑ ν ∈ Finset.univ.filter (fun ν => row ν = row ω), p ν) ≤
        K * ∑ ν ∈ Finset.univ.filter
          (fun ν => row ν = row ω ∧ |v ν - v ω| ≤ r / 64), p ν) :
    ∃ (j : Fin 16) (V : Finset Ω),
      (3 / 4 : ℝ) * (∑ ω, p ω) ≤ ∑ ω ∈ V, p ω ∧
      (∀ ω ∈ V, ∀ ν : Ω, row ν = row ω →
        shiftedAngularBin r j (v ν) = shiftedAngularBin r j (v ω) → ν ∈ V) ∧
      ∀ (i : ℤ) (z R : ℝ), δ ≤ R → R ≤ r →
        (∑ ω ∈ V.filter (fun ω =>
          shiftedAngularBin r j (v ω) = i ∧ |v ω - z| ≤ R), p ω) ≤
          C * K * (64 : ℝ) ^ s * (R / r) ^ s *
            ∑ ω ∈ V.filter (fun ω => shiftedAngularBin r j (v ω) = i), p ω := by
  classical
  obtain ⟨j, V, hmass, hwhole, hrows⟩ :=
    buffered_conditional_angular p row v hp hδ hr hC hK hupper hlower
  refine ⟨j, V, hmass, hwhole, ?_⟩
  intro i z R hδR hRr
  let B := V.filter (fun ω => shiftedAngularBin r j (v ω) = i)
  let Q := V.filter (fun ω => shiftedAngularBin r j (v ω) = i ∧ |v ω - z| ≤ R)
  have hQB : Q ⊆ V := Finset.filter_subset _ _
  have hBV : B ⊆ V := Finset.filter_subset _ _
  have hsplit (S : Finset Ω) (hSV : S ⊆ V) :
      (∑ t ∈ V.image row, ∑ ω ∈ S.filter (fun ω => row ω = t), p ω) =
        ∑ ω ∈ S, p ω := by
    rw [Finset.sum_fiberwise_eq_sum_filter]
    congr 1
    apply Finset.filter_true_of_mem
    intro ω hω
    exact Finset.mem_image.mpr ⟨ω, hSV hω, rfl⟩
  change (∑ ω ∈ Q, p ω) ≤ C * K * (64 : ℝ) ^ s * (R / r) ^ s * ∑ ω ∈ B, p ω
  rw [← hsplit Q hQB, ← hsplit B hBV, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hQ : Q.filter (fun ω => row ω = t) =
      V.filter (fun ω => row ω = t ∧
        shiftedAngularBin r j (v ω) = i ∧ |v ω - z| ≤ R) := by
    ext ω
    simp only [Q, Finset.mem_filter]
    tauto
  have hB : B.filter (fun ω => row ω = t) =
      V.filter (fun ω => row ω = t ∧ shiftedAngularBin r j (v ω) = i) := by
    ext ω
    simp only [B, Finset.mem_filter]
    tauto
  rw [hQ, hB]
  exact hrows t i z R hδR hRr

end Submission.Lib.BR3IncidenceBounds

/- Own finite-mass API from o078/x0283, ProductGraphMass.lean. -/
namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators

/-- An actual incidence table forces product mass in its support. The column
reference law stays fixed; the table need not have those exact marginals. -/
theorem product_graph_mass_from_table {X I : Type*} (P : Finset X) (B : Finset I)
    (μ : X → ℝ) (ω : I → ℝ) (F : I → Finset X) (q : X → I → ℝ) {A : ℝ}
    (hF : ∀ k ∈ B, F k ⊆ P)
    (hq : ∀ x ∈ P, ∀ k ∈ B, 0 ≤ q x k)
    (hsupport : ∀ x ∈ P, ∀ k ∈ B, q x k ≠ 0 → x ∈ F k)
    (hatom : ∀ x ∈ P, ∀ k ∈ B, q x k ≤ A * μ x)
    (hcolumn : ∀ k ∈ B, (∑ x ∈ P, q x k) ≤ ω k) :
    (∑ k ∈ B, ∑ x ∈ P, q x k) ^ 2 ≤
      A * B.card * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) := by
  classical
  let c := fun k => ∑ x ∈ P, q x k
  have hpoint (k : I) (hk : k ∈ B) :
      (c k) ^ 2 ≤ A * (ω k * (∑ x ∈ F k, μ x)) := by
    have hnonneg : 0 ≤ c k := Finset.sum_nonneg (fun x hx => hq x hx k hk)
    have hcol : c k ≤ ω k := hcolumn k hk
    have hω : 0 ≤ ω k := hnonneg.trans hcol
    have heq : (∑ x ∈ F k, q x k) = c k := by
      apply Finset.sum_subset (hF k hk)
      intro x hx hnot
      by_contra hne
      exact hnot (hsupport x hx k hk hne)
    have hcap : c k ≤ A * (∑ x ∈ F k, μ x) := by
      rw [← heq, Finset.mul_sum]
      exact Finset.sum_le_sum (fun x hx => hatom x (hF k hk hx) k hk)
    calc
      (c k) ^ 2 = c k * c k := by ring
      _ ≤ ω k * (A * (∑ x ∈ F k, μ x)) := mul_le_mul hcol hcap hnonneg hω
      _ = _ := by ring
  have hsum : (∑ k ∈ B, (c k) ^ 2) ≤
      A * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpoint
  have hcauchy := sq_sum_le_card_mul_sum_sq (s := B) (f := c)
  change (∑ k ∈ B, c k) ^ 2 ≤ _
  calc
    _ ≤ (B.card : ℝ) * ∑ k ∈ B, (c k) ^ 2 := hcauchy
    _ ≤ (B.card : ℝ) * (A * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x))) :=
      mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    _ = _ := by ring

/-- A lower bound for retained table mass and an upper bound for direction
support give a quantitative lower bound for the original product law. -/
theorem product_graph_mass_lower {X I : Type*} (P : Finset X) (B : Finset I)
    (μ : X → ℝ) (ω : I → ℝ) (F : I → Finset X) (q : X → I → ℝ)
    {A N c : ℝ} (hA : 0 < A) (hN : 0 < N) (hc : 0 ≤ c)
    (hμ : ∀ x ∈ P, 0 ≤ μ x) (hω : ∀ k ∈ B, 0 ≤ ω k)
    (hF : ∀ k ∈ B, F k ⊆ P)
    (hq : ∀ x ∈ P, ∀ k ∈ B, 0 ≤ q x k)
    (hsupport : ∀ x ∈ P, ∀ k ∈ B, q x k ≠ 0 → x ∈ F k)
    (hatom : ∀ x ∈ P, ∀ k ∈ B, q x k ≤ A * μ x)
    (hcolumn : ∀ k ∈ B, (∑ x ∈ P, q x k) ≤ ω k)
    (hmass : c ≤ ∑ k ∈ B, ∑ x ∈ P, q x k) (hcard : (B.card : ℝ) ≤ N) :
    c ^ 2 / (A * N) ≤ ∑ k ∈ B, ω k * (∑ x ∈ F k, μ x) := by
  have hproduct : 0 ≤ ∑ k ∈ B, ω k * (∑ x ∈ F k, μ x) :=
    Finset.sum_nonneg (fun k hk => mul_nonneg (hω k hk)
      (Finset.sum_nonneg (fun x hx => hμ x (hF k hk hx))))
  apply (div_le_iff₀ (mul_pos hA hN)).mpr
  calc
    c ^ 2 ≤ (∑ k ∈ B, ∑ x ∈ P, q x k) ^ 2 := pow_le_pow_left₀ hc hmass 2
    _ ≤ A * B.card * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) :=
      product_graph_mass_from_table P B μ ω F q hF hq hsupport hatom hcolumn
    _ ≤ A * N * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) := by gcongr
    _ = _ := by ring

end Submission.Lib.BR3IncidenceBounds

/- Own finite-mass API from o078/x0283, CollisionCaps.lean. -/
namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3PacketScore (fiberSum)

/-- Heavy original observation atoms have mass bounded by their collision
budget. The cap may depend on the observation value. -/
theorem heavy_observation_mass_le {Ω A : Type*} [DecidableEq Ω] [DecidableEq A]
    (I : Finset Ω) (f : Ω → A) (p : Ω → ℝ) (cap : A → ℝ)
    (hp : ∀ ω ∈ I, 0 ≤ p ω) (hcap : ∀ a ∈ I.image f, 0 < cap a) :
    (∑ ω ∈ I.filter (fun ω => cap (f ω) < fiberSum I f p (f ω)), p ω) ≤
      ∑ a ∈ I.image f, (fiberSum I f p a) ^ 2 / cap a := by
  classical
  let H := I.filter (fun ω => cap (f ω) < fiberSum I f p (f ω))
  have hHI : H ⊆ I := Finset.filter_subset _ _
  have hsplit : (∑ a ∈ I.image f, fiberSum H f p a) = ∑ ω ∈ H, p ω := by
    exact Finset.sum_fiberwise_of_maps_to
      (fun ω hω => Finset.mem_image_of_mem f (hHI hω)) p
  change (∑ ω ∈ H, p ω) ≤ _
  rw [← hsplit]
  apply Finset.sum_le_sum
  intro a ha
  have hm : 0 ≤ fiberSum I f p a := Submission.Lib.BR3PacketScore.fiberSum_nonneg hp a
  by_cases hheavy : cap a < fiberSum I f p a
  · have hmono : fiberSum H f p a ≤ fiberSum I f p a := by
      unfold fiberSum
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset_filter _ hHI) (fun ω hω _ => hp ω (Finset.mem_filter.mp hω).1)
    apply hmono.trans
    apply (le_div_iff₀ (hcap a ha)).mpr
    nlinarith
  · have hz : fiberSum H f p a = 0 := by
      unfold fiberSum
      apply Finset.sum_eq_zero
      intro ω hω
      obtain ⟨hωH, hfa⟩ := Finset.mem_filter.mp hω
      have hh := (Finset.mem_filter.mp hωH).2
      rw [hfa] at hh
      exact False.elim (hheavy hh)
    rw [hz]
    exact div_nonneg (sq_nonneg _) (hcap a ha).le

/-- One deletion enforces every prescribed original observation cap.
Its cost is the SUM of original collision budgets, and the caps remain
valid after any later deletion. No observation independence is used. -/
theorem exists_simultaneous_collision_caps
    {Ω K A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq A]
    (I : Finset Ω) (S : Finset K) (p : Ω → ℝ) (f : K → Ω → A) (cap : K → A → ℝ)
    (hp : ∀ ω ∈ I, 0 ≤ p ω)
    (hcap0 : ∀ k ∈ S, ∀ a, 0 ≤ cap k a)
    (hcap : ∀ k ∈ S, ∀ a ∈ I.image (f k), 0 < cap k a) :
    ∃ V ⊆ I,
      (∑ ω ∈ I, p ω) -
        (∑ k ∈ S, ∑ a ∈ I.image (f k), (fiberSum I (f k) p a) ^ 2 / cap k a) ≤
          ∑ ω ∈ V, p ω ∧
      ∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ a,
        fiberSum U (f k) p a ≤ cap k a := by
  classical
  let good := fun ω => ∀ k ∈ S, fiberSum I (f k) p (f k ω) ≤ cap k (f k ω)
  let V := I.filter good
  let D := I.filter (fun ω => ¬good ω)
  let H := fun k => I.filter (fun ω => cap k (f k ω) < fiberSum I (f k) p (f k ω))
  have hVI : V ⊆ I := Finset.filter_subset _ _
  have hpartition : (∑ ω ∈ V, p ω) + (∑ ω ∈ D, p ω) = ∑ ω ∈ I, p ω :=
    Finset.sum_filter_add_sum_filter_not I good p
  have hunion : (∑ ω ∈ D, p ω) ≤ ∑ k ∈ S, ∑ ω ∈ H k, p ω := by
    change (∑ ω ∈ I.filter (fun ω => ¬good ω), p ω) ≤ _
    rw [Finset.sum_filter]
    calc
      (∑ ω ∈ I, if ¬good ω then p ω else 0) ≤
          ∑ ω ∈ I, ∑ k ∈ S,
            if cap k (f k ω) < fiberSum I (f k) p (f k ω) then p ω else 0 := by
        apply Finset.sum_le_sum
        intro ω hω
        by_cases hg : good ω
        · simp only [not_true_eq_false, hg, ite_false]
          exact Finset.sum_nonneg (fun k _ => by split_ifs <;> linarith [hp ω hω])
        · obtain ⟨k, hk, hbad⟩ : ∃ k ∈ S, cap k (f k ω) < fiberSum I (f k) p (f k ω) := by
            simpa only [good, not_forall, not_le, exists_prop] using hg
          have hh := Finset.single_le_sum (f := fun k =>
            if cap k (f k ω) < fiberSum I (f k) p (f k ω) then p ω else 0)
            (fun k _ => by split_ifs <;> linarith [hp ω hω]) hk
          simpa only [hg, not_false_eq_true, hbad, ite_true] using hh
      _ = ∑ k ∈ S, ∑ ω ∈ I,
          if cap k (f k ω) < fiberSum I (f k) p (f k ω) then p ω else 0 := Finset.sum_comm
      _ = _ := by simp only [H, Finset.sum_filter]
  have hcost := hunion.trans (Finset.sum_le_sum (fun k hk =>
    heavy_observation_mass_le I (f k) p (cap k) hp (hcap k hk)))
  refine ⟨V, hVI, by linarith, ?_⟩
  intro U hUV k hk a
  by_cases hne : (U.filter (fun ω => f k ω = a)).Nonempty
  · obtain ⟨ω, hω⟩ := hne
    obtain ⟨hωU, hfa⟩ := Finset.mem_filter.mp hω
    have hgood := (Finset.mem_filter.mp (hUV hωU)).2 k hk
    rw [hfa] at hgood
    apply le_trans _ hgood
    unfold fiberSum
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (hUV.trans hVI))
      (fun ω hω _ => hp ω (Finset.mem_filter.mp hω).1)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    simpa only [fiberSum, hempty, Finset.sum_empty] using hcap0 k hk a

/-- Collision pruning followed by the accepted original-row retention
selection gives conditional caps relative to ACTUAL retained row masses.
Later subsets keep the same reference denominator displayed here. -/
theorem exists_conditional_collision_caps
    {Ω K J A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J] [DecidableEq A]
    (I : Finset Ω) (S : Finset K) (p : Ω → ℝ) (row : Ω → J) (f : K → Ω → A)
    (θ : K → ℝ) {τ : ℝ} (hp : ∀ ω ∈ I, 0 < p ω)
    (hθ : ∀ k ∈ S, 0 < θ k) (hτ : 0 < τ) :
    ∃ V ⊆ I,
      (∑ ω ∈ I, p ω) -
        (∑ k ∈ S, ∑ a ∈ I.image (fun ω => (row ω, f k ω)),
          (fiberSum I (fun ω => (row ω, f k ω)) p a) ^ 2 /
            (θ k * fiberSum I row p a.1)) - τ * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      ∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ j a,
        fiberSum U (fun ω => (row ω, f k ω)) p (j, a) ≤
          (θ k / τ) * fiberSum V row p j := by
  classical
  have hp0 : ∀ ω ∈ I, 0 ≤ p ω := fun ω hω => (hp ω hω).le
  let joint := fun k ω => (row ω, f k ω)
  let cap := fun k (a : J × A) => θ k * fiberSum I row p a.1
  have hcap0 : ∀ k ∈ S, ∀ a, 0 ≤ cap k a := by
    intro k hk a
    exact mul_nonneg (hθ k hk).le (Submission.Lib.BR3PacketScore.fiberSum_nonneg hp0 a.1)
  have hcap : ∀ k ∈ S, ∀ a ∈ I.image (joint k), 0 < cap k a := by
    intro k hk a ha
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
    have hrow : p ω ≤ fiberSum I row p (row ω) :=
      Submission.Lib.BR3PacketScore.le_fiberSum hp0 hω
    exact mul_pos (hθ k hk) ((hp ω hω).trans_le hrow)
  obtain ⟨W, hWI, hmassW, hbounds⟩ :=
    exists_simultaneous_collision_caps I S p joint cap hp0 hcap0 hcap
  obtain ⟨V, hVW, hmassV, hrows⟩ :=
    Submission.Lib.BR3ABCTools.retain_cells_with_reference_mass I W hWI p p row hτ.le hp0
  refine ⟨V, hVW.trans hWI, by
    dsimp [joint, cap] at hmassW
    linarith, ?_⟩
  intro U hUV k hk j a
  have hbound : fiberSum U (joint k) p (j, a) ≤ θ k * fiberSum I row p j :=
    hbounds U (hUV.trans hVW) k hk (j, a)
  by_cases hne : (V.filter (fun ω => row ω = j)).Nonempty
  · have hrow : τ * fiberSum I row p j ≤ fiberSum V row p j := hrows j hne
    calc
      fiberSum U (fun ω => (row ω, f k ω)) p (j, a) ≤ θ k * fiberSum I row p j := hbound
      _ = (θ k / τ) * (τ * fiberSum I row p j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hrow (div_nonneg (hθ k hk).le hτ.le)
  · have hz : fiberSum U (fun ω => (row ω, f k ω)) p (j, a) = 0 := by
      unfold fiberSum
      apply Finset.sum_eq_zero
      intro ω hω
      obtain ⟨hωU, hpair⟩ := Finset.mem_filter.mp hω
      have hωj : row ω = j := congrArg Prod.fst hpair
      exact False.elim (hne ⟨ω, Finset.mem_filter.mpr ⟨hUV hωU, hωj⟩⟩)
    rw [hz]
    exact mul_nonneg (div_nonneg (hθ k hk).le hτ.le)
      (Submission.Lib.BR3PacketScore.fiberSum_nonneg
        (fun ω hω => hp0 ω (hWI (hVW hω))) j)

/-- In the usual averaged-conditional-collision normalization, a collision
bound theta(k)*E(k) costs at most E(k) original mass at observation k. -/
theorem conditional_collision_caps_of_bounds
    {Ω K J A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J] [DecidableEq A]
    (I : Finset Ω) (S : Finset K) (p : Ω → ℝ) (row : Ω → J) (f : K → Ω → A)
    (θ E : K → ℝ) {τ : ℝ} (hp : ∀ ω ∈ I, 0 < p ω)
    (hθ : ∀ k ∈ S, 0 < θ k) (hτ : 0 < τ)
    (hcollision : ∀ k ∈ S,
      (∑ a ∈ I.image (fun ω => (row ω, f k ω)),
        (fiberSum I (fun ω => (row ω, f k ω)) p a) ^ 2 / fiberSum I row p a.1) ≤ θ k * E k) :
    ∃ V ⊆ I, (∑ ω ∈ I, p ω) - (∑ k ∈ S, E k) - τ * (∑ ω ∈ I, p ω) ≤
        ∑ ω ∈ V, p ω ∧
      ∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ j a,
        fiberSum U (fun ω => (row ω, f k ω)) p (j, a) ≤
          (θ k / τ) * fiberSum V row p j := by
  obtain ⟨V, hVI, hmass, hcaps⟩ := exists_conditional_collision_caps I S p row f θ hp hθ hτ
  have hcost :
      (∑ k ∈ S, ∑ a ∈ I.image (fun ω => (row ω, f k ω)),
        (fiberSum I (fun ω => (row ω, f k ω)) p a) ^ 2 /
          (θ k * fiberSum I row p a.1)) ≤ ∑ k ∈ S, E k := by
    apply Finset.sum_le_sum
    intro k hk
    calc
      (∑ a ∈ I.image (fun ω => (row ω, f k ω)),
        (fiberSum I (fun ω => (row ω, f k ω)) p a) ^ 2 /
          (θ k * fiberSum I row p a.1)) =
          (∑ a ∈ I.image (fun ω => (row ω, f k ω)),
            (fiberSum I (fun ω => (row ω, f k ω)) p a) ^ 2 /
              fiberSum I row p a.1) / θ k := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        rw [div_div, mul_comm (fiberSum I row p a.1)]
      _ ≤ E k := (div_le_iff₀ (hθ k hk)).mpr (by simpa only [mul_comm] using hcollision k hk)
  exact ⟨V, hVI, by linarith, hcaps⟩

end Submission.Lib.BR3IncidenceBounds

/- Own parameter induction from o078/x0283, WindowThreshold.lean. -/
namespace Submission.Lib.BR3IncidenceBounds

def WindowBound (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    IncidenceBound s d ((d + s) / 2 - γ)

theorem WindowBound.mono_deficiency {κ γ γ' : ℝ} (h : WindowBound κ γ)
    (hγ : γ ≤ γ') : WindowBound κ γ' := by
  intro s d hs hs1 hsd hd
  exact (h s d hs hs1 hsd hd).mono (by linarith)

/-- The classical estimate starts every window induction. -/
theorem windowBound_one {κ : ℝ} (hκ : 0 < κ) : WindowBound κ 1 := by
  intro s d hs hs1 hsd hd
  have hs0 : 0 ≤ s := (hκ.trans_le hs).le
  have hsone : s ≤ 1 := by linarith
  have hslt : s < d := by linarith
  exact (classical_incidence_bound hs0 hsone hslt).mono (by linarith)

/-- The infimum of good deficiencies is good because an incidence bound
permits every positive output loss. No uniform analytic loss is assumed. -/
theorem windowBound_infimum {κ : ℝ}
    (hne : ({γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ} : Set ℝ).Nonempty) :
    WindowBound κ (sInf {γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ}) := by
  intro s d hs hs1 hsd hd
  apply IncidenceBound.closed_exponent
  intro ε hε
  obtain ⟨γ, hγ, hγlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf {γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ} <
      sInf {γ : ℝ | 0 ≤ γ ∧ WindowBound κ γ} + ε by linarith)
  exact (hγ.2 s d hs hs1 hsd hd).mono (by linarith)

/-- The elementary induction works at any nonnegative stopping threshold. -/
theorem windowBound_threshold_of_step {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hstep : ∀ γ : ℝ, β < γ → WindowBound κ γ →
      ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ - e)) : WindowBound κ β := by
  classical
  let A : Set ℝ := {γ | 0 ≤ γ ∧ WindowBound κ γ}
  have hne : A.Nonempty := ⟨1, zero_le_one, windowBound_one hκ⟩
  have hbdd : BddBelow A := ⟨0, fun _ h => h.1⟩
  let a := sInf A
  have ha0 : 0 ≤ a := le_csInf hne (fun _ h => h.1)
  have hgood : WindowBound κ a := windowBound_infimum hne
  have hhalf : a ≤ β := by
    by_contra hnot
    have hka : β < a := lt_of_not_ge hnot
    have ha : 0 < a := by linarith
    obtain ⟨e, he, himproved⟩ := hstep a hka hgood
    let e' := min e (a / 2)
    have he' : 0 < e' := lt_min he (half_pos ha)
    have he'e : e' ≤ e := min_le_left _ _
    have he'a : e' ≤ a / 2 := min_le_right _ _
    have hmem : a - e' ∈ A := by
      refine ⟨by linarith, himproved.mono_deficiency (by linarith)⟩
    have hleast : a ≤ a - e' := csInf_le hbdd hmem
    linarith
  exact hgood.mono_deficiency hhalf

/-- A step only above a fixed multiple of each window width implies
strict gains on EVERY original window. -/
theorem window_gain_of_scaled_threshold {c : ℝ} (hc : 0 < c)
    (hstep : ∀ κ γ : ℝ, 0 < κ → 0 < γ → c * κ < γ → WindowBound κ γ →
      ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ - e)) :
    ∀ κ γ : ℝ, 0 < κ → 0 < γ →
      ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
        κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
          IncidenceBound s d ((d + s) / 2 - γ + e) := by
  intro κ γ hκ hγ
  let κ' := min κ (γ / (2 * c))
  have hκ' : 0 < κ' := lt_min hκ (div_pos hγ (by positivity))
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hκ'γ : κ' ≤ γ / (2 * c) := min_le_right _ _
  have hbudget : c * κ' ≤ γ / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * c)).mp hκ'γ
    nlinarith
  have hbound : WindowBound κ' (c * κ') := by
    apply windowBound_threshold_of_step hκ' (by positivity)
    intro γ' hγ' hbase
    exact hstep κ' γ' hκ'
      (by have hp := mul_pos hc hκ'; linarith) hγ' hbase
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  intro s d hs hs1 hsd hd
  exact (hbound s d (by linarith) (by linarith) (by linarith) hd).mono (by linarith)

/-- A baseline on the whole strict middle range, with no artificial
dimension-window edge. Constants may depend on the parameter pair. -/
def SoftWindowBound (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
    IncidenceBound s d ((d + s) / 2 - γ)

/-- If the window width is no larger than the deficiency, the classical
and two-lines bounds supply every pair outside that window. -/
theorem softWindowBound_of_windowBound {κ γ : ℝ} (hκ : 0 < κ)
    (hκγ : κ ≤ γ) (hbase : WindowBound κ γ) : SoftWindowBound γ := by
  intro s d hs hs1 hsd hd
  by_cases hlow : κ ≤ s
  · by_cases hhigh : s ≤ 1 - κ
    · by_cases hgap : s + κ ≤ d
      · exact hbase s d hlow hhigh hgap hd
      · exact (classical_incidence_bound hs.le hs1.le hsd).mono (by linarith)
    · exact (classical_incidence_bound hs.le hs1.le hsd).mono (by linarith)
  · exact (wolff_incidence_bound hs (hs.trans hsd)).mono (by linarith)

/-- On a sufficiently narrow window the compact hard core has room to
increase the slope dimension, including at the original slope boundary. -/
theorem outward_slope_mem_window {κ γ s d τ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hκγ : κ ≤ γ / 2)
    (hτ : 0 < τ) (hwindow : (s, d) ∈ Window κ)
    (hgap : γ ≤ (d - s) / 2) (htop : d ≤ 2 - s - τ) :
    let σ := min (γ / 4) (τ / 2)
    0 < σ ∧ (s + σ, d) ∈ Window κ := by
  dsimp only
  have hσγ : min (γ / 4) (τ / 2) ≤ γ / 4 := min_le_left _ _
  have hστ : min (γ / 4) (τ / 2) ≤ τ / 2 := min_le_right _ _
  have hσ : 0 < min (γ / 4) (τ / 2) := lt_min (by positivity) (by positivity)
  rcases hwindow with ⟨hs, hs1, hsd, hd⟩
  exact ⟨hσ, by change κ ≤ s + _ ∧ _ ≤ 1 - κ ∧ _ + κ ≤ d ∧ d ≤ 2 - _
                exact ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

end Submission.Lib.BR3IncidenceBounds

/- Original-reference floors for changing row partitions, o078/x0283. -/
namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3PacketScore (fiberSum)

/-- Normalize the original row laws once, then apply the accepted
simultaneous floor restriction. Row partitions may vary with the observation. -/
theorem exists_reference_row_floors
    {Ω K J : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J]
    (I U : Finset Ω) (S : Finset K) (p : Ω → ℝ) (row : K → Ω → J)
    {τ : ℝ} (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω) (hτ : 0 ≤ τ) :
    ∃ V ⊆ U,
      (∑ ω ∈ U, p ω) - τ * S.card * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      ∀ k ∈ S, ∀ j, fiberSum V (row k) p j = 0 ∨
        τ * fiberSum I (row k) p j ≤ fiberSum V (row k) p j := by
  classical
  let M := ∑ ω ∈ I, p ω
  have hM : 0 < M := hmass
  let F : S → Ω → J := fun k => row k
  let w : S → J → ℝ := fun k j => fiberSum I (row k) p j / M
  have hw : ∀ k j, 0 ≤ w k j := fun k j =>
    div_nonneg (Submission.Lib.BR3PacketScore.fiberSum_nonneg (fun ω _ => hp ω) j) hM.le
  have hw1 : ∀ k (A : Finset J), ∑ j ∈ A, w k j ≤ 1 := by
    intro k A
    dsimp only [w]
    rw [← Finset.sum_div]
    apply (div_le_one hM).mpr
    unfold fiberSum
    rw [Finset.sum_fiberwise_eq_sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ _ => hp ω)
  obtain ⟨V, hVU, hfloors, hcost⟩ :=
    Submission.Lib.BR3FiniteCore.exists_floor_restriction (ι := S) p hp F w hw hw1
      (mul_nonneg hτ hM.le) U
  simp only [Submission.Lib.BR3FiniteCore.setMass, Fintype.card_coe] at hcost
  refine ⟨V, hVU, by dsimp only [M] at hcost; nlinarith, ?_⟩
  intro k hk j
  have hh := hfloors ⟨k, hk⟩ j
  change fiberSum V (row k) p j = 0 ∨
    (τ * M) * (fiberSum I (row k) p j / M) ≤ fiberSum V (row k) p j at hh
  have heq : (τ * M) * (fiberSum I (row k) p j / M) = τ * fiberSum I (row k) p j := by
    field_simp
  simpa only [heq] using hh

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3PacketScore (fiberSum)

/-- The spatial row partition may change with the observation scale.
All caps hold on ONE retained population, with each observation's own
actual row denominator and an explicit linear floor-selection cost. -/
theorem exists_varying_conditional_collision_caps_within
    {Ω K J A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J] [DecidableEq A]
    (I U₀ : Finset Ω) (hU₀I : U₀ ⊆ I) (S : Finset K) (p : Ω → ℝ)
    (row : K → Ω → J) (f : K → Ω → A) (θ : K → ℝ) {τ : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hrowpos : ∀ k ∈ S, ∀ j ∈ I.image (row k), 0 < fiberSum I (row k) p j)
    (hθ : ∀ k ∈ S, 0 < θ k) (hτ : 0 < τ) :
    ∃ V ⊆ U₀,
      (∑ ω ∈ U₀, p ω) -
        (∑ k ∈ S, ∑ a ∈ I.image (fun ω => (row k ω, f k ω)),
          (fiberSum I (fun ω => (row k ω, f k ω)) p a) ^ 2 /
            (θ k * fiberSum I (row k) p a.1)) -
        τ * S.card * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      ∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ j a,
        fiberSum U (fun ω => (row k ω, f k ω)) p (j, a) ≤
          (θ k / τ) * fiberSum V (row k) p j := by
  classical
  let joint := fun k ω => (row k ω, f k ω)
  let cap := fun k (a : J × A) => θ k * fiberSum I (row k) p a.1
  have hcap0 : ∀ k ∈ S, ∀ a, 0 ≤ cap k a := by
    intro k hk a
    exact mul_nonneg (hθ k hk).le
      (Submission.Lib.BR3PacketScore.fiberSum_nonneg (fun ω _ => hp ω) a.1)
  have hcap : ∀ k ∈ S, ∀ a ∈ I.image (joint k), 0 < cap k a := by
    intro k hk a ha
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
    exact mul_pos (hθ k hk) (hrowpos k hk (row k ω) (Finset.mem_image_of_mem _ hω))
  obtain ⟨W, hWI, hmassW, hbounds⟩ :=
    exists_simultaneous_collision_caps I S p joint cap (fun ω _ => hp ω) hcap0 hcap
  let W₀ := U₀ ∩ W
  have hW₀W : W₀ ⊆ W := Finset.inter_subset_right
  have hprevious : (∑ ω ∈ U₀, p ω) - (∑ ω ∈ W₀, p ω) ≤
      (∑ ω ∈ I, p ω) - (∑ ω ∈ W, p ω) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset hU₀I hWI) (fun ω _ _ => hp ω)
    have hid := Finset.sum_union_inter (s₁ := U₀) (s₂ := W) (f := p)
    dsimp only [W₀]
    linarith
  obtain ⟨V, hVW, hmassV, hfloors⟩ :=
    exists_reference_row_floors I W₀ S p row hp hmass hτ.le
  refine ⟨V, hVW.trans Finset.inter_subset_left, by
    dsimp [joint, cap] at hmassW
    linarith, ?_⟩
  intro U hUV k hk j a
  have hbound : fiberSum U (joint k) p (j, a) ≤ θ k * fiberSum I (row k) p j :=
    hbounds U ((hUV.trans hVW).trans hW₀W) k hk (j, a)
  rcases hfloors k hk j with hzero | hret
  · have hsub : U.filter (fun ω => joint k ω = (j, a)) ⊆
        V.filter (fun ω => row k ω = j) := by
      intro ω hω
      obtain ⟨hωU, hpair⟩ := Finset.mem_filter.mp hω
      exact Finset.mem_filter.mpr ⟨hUV hωU, congrArg Prod.fst hpair⟩
    have hle : fiberSum U (joint k) p (j, a) ≤ fiberSum V (row k) p j :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hp ω)
    rw [hzero] at hle ⊢
    simpa only [mul_zero] using hle
  · calc
      fiberSum U (fun ω => (row k ω, f k ω)) p (j, a) ≤
          θ k * fiberSum I (row k) p j := hbound
      _ = (θ k / τ) * (τ * fiberSum I (row k) p j) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hret (div_nonneg (hθ k hk).le hτ.le)

/-- The spatial row partition may change with the observation scale.
All caps hold on ONE retained population, with each observation's own
actual row denominator and an explicit linear floor-selection cost. -/
theorem exists_varying_conditional_collision_caps
    {Ω K J A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J] [DecidableEq A]
    (I : Finset Ω) (S : Finset K) (p : Ω → ℝ)
    (row : K → Ω → J) (f : K → Ω → A) (θ : K → ℝ) {τ : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hrowpos : ∀ k ∈ S, ∀ j ∈ I.image (row k), 0 < fiberSum I (row k) p j)
    (hθ : ∀ k ∈ S, 0 < θ k) (hτ : 0 < τ) :
    ∃ V ⊆ I,
      (∑ ω ∈ I, p ω) -
        (∑ k ∈ S, ∑ a ∈ I.image (fun ω => (row k ω, f k ω)),
          (fiberSum I (fun ω => (row k ω, f k ω)) p a) ^ 2 /
            (θ k * fiberSum I (row k) p a.1)) -
        τ * S.card * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      ∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ j a,
        fiberSum U (fun ω => (row k ω, f k ω)) p (j, a) ≤
          (θ k / τ) * fiberSum V (row k) p j := by
  exact exists_varying_conditional_collision_caps_within I I (Finset.Subset.refl _)
    S p row f θ hp hmass hrowpos hθ hτ

end Submission.Lib.BR3IncidenceBounds

-- Original NeighborCellMass helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3TwoSided.Cells (cell)
open Submission.Lib.BR3PacketScore (fiberSum)

noncomputable def neighboringCellLabels {Ω : Type*} (I : Finset Ω)
    (point : Ω → Plane) (a r : ℝ) (j : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (I.filter (fun ω => cell r (point ω) = j)).image (fun ω => cell a (point ω))

/-- This distance bound holds for arbitrary positive mesh sizes a<=r. -/
theorem dist_le_of_neighboring_cell {Ω : Type*} (I : Finset Ω) (point : Ω → Plane)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r) {j : ℤ × ℤ} {ω₀ ω : Ω}
    (h₀ : cell r (point ω₀) = j)
    (hω : cell a (point ω) ∈ neighboringCellLabels I point a r j) :
    dist (point ω) (point ω₀) ≤ 4 * r := by
  have hr : 0 < r := ha.trans_le har
  obtain ⟨ω', hω', hfine⟩ := Finset.mem_image.mp hω
  have hcoarse := (Finset.mem_filter.mp hω').2
  have h1 := Submission.Lib.BR3TwoSided.Cells.dist_lt_of_cell_eq ha hfine.symm
  have h2 := Submission.Lib.BR3TwoSided.Cells.dist_lt_of_cell_eq hr (hcoarse.trans h₀.symm)
  have ht := dist_triangle (point ω) (point ω') (point ω₀)
  linarith

/-- A genuine retained coarse-cell floor controls the mass of ALL finer
cells touching it. The upper ball bound uses the original source law. -/
theorem neighboring_cell_mass_le {Ω : Type*} [DecidableEq Ω]
    (I V : Finset Ω) (point : Ω → Plane) (p : Ω → ℝ)
    {a r d C L : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hVI : V ⊆ I) (hp : ∀ ω ∈ I, 0 ≤ p ω)
    (hmass : 0 < ∑ ω ∈ I, p ω) (hC : 0 ≤ C) (hL : 0 < L)
    (hupper : ∀ z : Plane,
      (∑ ω ∈ I.filter (fun ω => dist (point ω) z ≤ 4 * r), p ω) ≤
        C * (4 * r) ^ d * (∑ ω ∈ I, p ω))
    (j : ℤ × ℤ)
    (hfloor : L * r ^ d * (∑ ω ∈ I, p ω) ≤ fiberSum V (fun ω => cell r (point ω)) p j) :
    (∑ b ∈ neighboringCellLabels I point a r j,
      fiberSum V (fun ω => cell a (point ω)) p b) ≤
        (C * (4 : ℝ) ^ d / L) * fiberSum V (fun ω => cell r (point ω)) p j := by
  classical
  have hr : 0 < r := ha.trans_le har
  have hpos : 0 < fiberSum V (fun ω => cell r (point ω)) p j :=
    (show 0 < L * r ^ d * (∑ ω ∈ I, p ω) by positivity).trans_le hfloor
  have hne : (V.filter (fun ω => cell r (point ω) = j)).Nonempty := by
    by_contra h
    have hz : fiberSum V (fun ω => cell r (point ω)) p j = 0 := by
      simp only [fiberSum, Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact (ne_of_gt hpos) hz
  obtain ⟨ω₀, hω₀⟩ := hne
  have h₀ := (Finset.mem_filter.mp hω₀).2
  let N := V.filter (fun ω => cell a (point ω) ∈ neighboringCellLabels I point a r j)
  have hsum : (∑ b ∈ neighboringCellLabels I point a r j,
      fiberSum V (fun ω => cell a (point ω)) p b) = ∑ ω ∈ N, p ω := by
    unfold fiberSum
    exact Finset.sum_fiberwise_eq_sum_filter V (neighboringCellLabels I point a r j)
      (fun ω => cell a (point ω)) p
  have hsub : N ⊆ I.filter (fun ω => dist (point ω) (point ω₀) ≤ 4 * r) := by
    intro ω hω
    obtain ⟨hωV, hωkey⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_filter.mpr ⟨hVI hωV, dist_le_of_neighboring_cell I point ha har h₀ hωkey⟩
  have hbound : (∑ ω ∈ N, p ω) ≤ C * (4 * r) ^ d * (∑ ω ∈ I, p ω) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun ω hω _ => hp ω (Finset.mem_filter.mp hω).1)).trans (hupper (point ω₀))
  rw [hsum]
  calc
    (∑ ω ∈ N, p ω) ≤ C * (4 * r) ^ d * (∑ ω ∈ I, p ω) := hbound
    _ = (C * (4 : ℝ) ^ d / L) * (L * r ^ d * (∑ ω ∈ I, p ω)) := by
      rw [Real.mul_rpow (by norm_num) hr.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfloor
      (div_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num) d)) hL.le)

end Submission.Lib.BR3IncidenceBounds

-- Original RowCapsTransport helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketScore (fiberSum)
open Submission.Lib.BR3TwoSided.Cells (cell)

/-- Conditional atom caps pass to a different row partition when the
ambient finer-row mass charged to each coarse row is controlled. -/
theorem event_mass_le_of_row_caps
    {Ω B J A : Type*} [DecidableEq Ω] [DecidableEq B] [DecidableEq J] [DecidableEq A]
    (I V : Finset Ω) (coarse : Ω → B) (row : Ω → J) (tag : Ω → A)
    (p : Ω → ℝ) (E : Ω → Prop) [DecidablePred E]
    {M H D : ℝ} (hVI : V ⊆ I) (hp : ∀ ω ∈ V, 0 ≤ p ω)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hcaps : ∀ b a, fiberSum V (fun ω => (row ω, tag ω)) p (b, a) ≤
      H * fiberSum V row p b)
    (hlabels : ∀ b, (((V.filter (fun ω => row ω = b ∧ E ω)).image tag).card : ℝ) ≤ M)
    (j : B)
    (hneighbors : (∑ b ∈ (I.filter (fun ω => coarse ω = j)).image row,
      fiberSum V row p b) ≤ D * fiberSum V coarse p j) :
    (∑ ω ∈ V.filter (fun ω => coarse ω = j ∧ E ω), p ω) ≤
      M * H * D * fiberSum V coarse p j := by
  classical
  have hrow (b : J) : (∑ ω ∈ V.filter (fun ω => row ω = b ∧ E ω), p ω) ≤
      M * H * fiberSum V row p b := by
    let F := V.filter (fun ω => row ω = b ∧ E ω)
    have hcap (a : A) : fiberSum F tag p a ≤ H * fiberSum V row p b := by
      have hsub : F.filter (fun ω => tag ω = a) ⊆
          V.filter (fun ω => (row ω, tag ω) = (b, a)) := by
        intro ω hω
        obtain ⟨hωF, htag⟩ := Finset.mem_filter.mp hω
        obtain ⟨hωV, hrow, _⟩ := Finset.mem_filter.mp hωF
        exact Finset.mem_filter.mpr ⟨hωV, Prod.ext hrow htag⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ω hω _ => hp ω (Finset.mem_filter.mp hω).1)).trans (hcaps b a)
    have hnonneg : 0 ≤ H * fiberSum V row p b :=
      mul_nonneg hH (Submission.Lib.BR3PacketScore.fiberSum_nonneg hp b)
    change (∑ ω ∈ F, p ω) ≤ _
    rw [Submission.Lib.BR3PacketScore.sum_eq_sum_fiberSum F tag p]
    calc
      (∑ a ∈ F.image tag, fiberSum F tag p a) ≤
          ∑ _a ∈ F.image tag, H * fiberSum V row p b :=
        Finset.sum_le_sum (fun a _ => hcap a)
      _ = ((F.image tag).card : ℝ) * (H * fiberSum V row p b) := by simp
      _ ≤ M * (H * fiberSum V row p b) :=
        mul_le_mul_of_nonneg_right (hlabels b) hnonneg
      _ = _ := by ring
  let G := V.filter (fun ω => coarse ω = j ∧ E ω)
  let J₀ := (I.filter (fun ω => coarse ω = j)).image row
  have hsplit : (∑ b ∈ J₀, fiberSum G row p b) = ∑ ω ∈ G, p ω := by
    apply Finset.sum_fiberwise_of_maps_to
    intro ω hω
    obtain ⟨hωV, hωc, _⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨hVI hωV, hωc⟩, rfl⟩
  change (∑ ω ∈ G, p ω) ≤ _
  rw [← hsplit]
  calc
    (∑ b ∈ J₀, fiberSum G row p b) ≤
        ∑ b ∈ J₀, M * H * fiberSum V row p b := by
      apply Finset.sum_le_sum
      intro b _
      have hsub : G.filter (fun ω => row ω = b) ⊆
          V.filter (fun ω => row ω = b ∧ E ω) := by
        intro ω hω
        obtain ⟨hωG, hωb⟩ := Finset.mem_filter.mp hω
        obtain ⟨hωV, _, hωE⟩ := Finset.mem_filter.mp hωG
        exact Finset.mem_filter.mpr ⟨hωV, hωb, hωE⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ω hω _ => hp ω (Finset.mem_filter.mp hω).1)).trans (hrow b)
    _ = M * H * (∑ b ∈ J₀, fiberSum V row p b) := (Finset.mul_sum _ _ _).symm
    _ ≤ M * H * (D * fiberSum V coarse p j) :=
      mul_le_mul_of_nonneg_left hneighbors (mul_nonneg hM hH)
    _ = _ := by ring

theorem neighboring_cell_event_mass_le
    {Ω A : Type*} [DecidableEq Ω] [DecidableEq A]
    (I V : Finset Ω) (point : Ω → Plane) (tag : Ω → A)
    (p : Ω → ℝ) (E : Ω → Prop) [DecidablePred E]
    {a r d C L M H : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hVI : V ⊆ I) (hp : ∀ ω ∈ I, 0 ≤ p ω)
    (hmass : 0 < ∑ ω ∈ I, p ω) (hC : 0 ≤ C) (hL : 0 < L)
    (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hupper : ∀ z : Plane,
      (∑ ω ∈ I.filter (fun ω => dist (point ω) z ≤ 4 * r), p ω) ≤
        C * (4 * r) ^ d * (∑ ω ∈ I, p ω))
    (hcaps : ∀ b k, fiberSum V (fun ω => (cell a (point ω), tag ω)) p (b, k) ≤
      H * fiberSum V (fun ω => cell a (point ω)) p b)
    (hlabels : ∀ b,
      (((V.filter (fun ω => cell a (point ω) = b ∧ E ω)).image tag).card : ℝ) ≤ M)
    (j : ℤ × ℤ)
    (hfloor : L * r ^ d * (∑ ω ∈ I, p ω) ≤ fiberSum V (fun ω => cell r (point ω)) p j) :
    (∑ ω ∈ V.filter (fun ω => cell r (point ω) = j ∧ E ω), p ω) ≤
      M * H * (C * (4 : ℝ) ^ d / L) * fiberSum V (fun ω => cell r (point ω)) p j := by
  apply event_mass_le_of_row_caps I V (fun ω => cell r (point ω))
    (fun ω => cell a (point ω)) tag p E hVI (fun ω hω => hp ω (hVI hω)) hM hH hcaps hlabels j
  exact neighboring_cell_mass_le I V point p ha har hVI hp hmass hC hL hupper j hfloor

/-- A scalar interval of radius at most h occupies at most three h-bins. -/
theorem floor_image_card_le_three {Ω : Type*} (F : Finset Ω) (v : Ω → ℝ)
    {h z : ℝ} (hh : 0 < h) (hclose : ∀ ω ∈ F, |v ω - z| ≤ h) :
    (F.image (fun ω => ⌊v ω / h⌋)).card ≤ 3 := by
  classical
  have hsub : F.image (fun ω => ⌊v ω / h⌋) ⊆
      Finset.Icc (⌊z / h⌋ - 1) (⌊z / h⌋ + 1) := by
    intro n hn
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr (Submission.Lib.BR3TwoSided.Cells.floor_div_close hh (hclose ω hω))
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  omega

/-- Observation caps yield a conditional scalar interval estimate in a
fixed coarse cell, including when the point grids are not nested. -/
theorem neighboring_cell_interval_mass_le {Ω : Type*} [DecidableEq Ω]
    (I V : Finset Ω) (point : Ω → Plane) (v p : Ω → ℝ)
    {a r h R z d C L H : ℝ} (ha : 0 < a) (har : a ≤ r)
    (hh : 0 < h) (hRh : R ≤ h)
    (hVI : V ⊆ I) (hp : ∀ ω ∈ I, 0 ≤ p ω)
    (hmass : 0 < ∑ ω ∈ I, p ω) (hC : 0 ≤ C) (hL : 0 < L) (hH : 0 ≤ H)
    (hupper : ∀ z : Plane,
      (∑ ω ∈ I.filter (fun ω => dist (point ω) z ≤ 4 * r), p ω) ≤
        C * (4 * r) ^ d * (∑ ω ∈ I, p ω))
    (hcaps : ∀ b k, fiberSum V (fun ω => (cell a (point ω), ⌊v ω / h⌋)) p (b, k) ≤
      H * fiberSum V (fun ω => cell a (point ω)) p b)
    (j : ℤ × ℤ)
    (hfloor : L * r ^ d * (∑ ω ∈ I, p ω) ≤ fiberSum V (fun ω => cell r (point ω)) p j) :
    (∑ ω ∈ V.filter (fun ω => cell r (point ω) = j ∧ |v ω - z| ≤ R), p ω) ≤
      3 * H * (C * (4 : ℝ) ^ d / L) * fiberSum V (fun ω => cell r (point ω)) p j := by
  apply neighboring_cell_event_mass_le I V point (fun ω => ⌊v ω / h⌋)
    p (fun ω => |v ω - z| ≤ R) ha har hVI hp hmass hC hL (by norm_num) hH hupper hcaps
      (fun b => ?_) j hfloor
  exact_mod_cast floor_image_card_le_three
    (V.filter (fun ω => cell a (point ω) = b ∧ |v ω - z| ≤ R)) v hh (by
      intro ω hω
      exact (Finset.mem_filter.mp hω).2.2.trans hRh)

end Submission.Lib.BR3IncidenceBounds

-- Original CollisionFloors helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3PacketScore (fiberSum)

/-- Add one independent reference-law floor to all varying-row caps.
This allows a uniform coarse-cell floor without assuming that each raw
occupied coarse bin has the population predicted by a ball lower bound. -/
theorem exists_varying_collision_caps_and_floor
    {Ω K J A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J] [DecidableEq A]
    (I U₀ : Finset Ω) (hU₀I : U₀ ⊆ I) (S : Finset K) (p : Ω → ℝ)
    (row : K → Ω → J) (f : K → Ω → A) (θ : K → ℝ)
    (coarse : Ω → J) (w : J → ℝ) {τ : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hrowpos : ∀ k ∈ S, ∀ j ∈ I.image (row k), 0 < fiberSum I (row k) p j)
    (hθ : ∀ k ∈ S, 0 < θ k) (hτ : 0 < τ)
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∀ F : Finset J, ∑ j ∈ F, w j ≤ 1) :
    ∃ V ⊆ U₀,
      (∑ ω ∈ U₀, p ω) -
        (∑ k ∈ S, ∑ a ∈ I.image (fun ω => (row k ω, f k ω)),
          (fiberSum I (fun ω => (row k ω, f k ω)) p a) ^ 2 /
            (θ k * fiberSum I (row k) p a.1)) -
        τ * (S.card + 1) * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      (∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ j a,
        fiberSum U (fun ω => (row k ω, f k ω)) p (j, a) ≤
          (θ k / τ) * fiberSum V (row k) p j) ∧
      (∀ j, fiberSum V coarse p j = 0 ∨
        τ * (∑ ω ∈ I, p ω) * w j ≤ fiberSum V coarse p j) := by
  classical
  let M := ∑ ω ∈ I, p ω
  have hM : 0 < M := hmass
  let joint := fun k ω => (row k ω, f k ω)
  let cap := fun k (a : J × A) => θ k * fiberSum I (row k) p a.1
  have hcap0 : ∀ k ∈ S, ∀ a, 0 ≤ cap k a := by
    intro k hk a
    exact mul_nonneg (hθ k hk).le
      (Submission.Lib.BR3PacketScore.fiberSum_nonneg (fun ω _ => hp ω) a.1)
  have hcap : ∀ k ∈ S, ∀ a ∈ I.image (joint k), 0 < cap k a := by
    intro k hk a ha
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
    exact mul_pos (hθ k hk) (hrowpos k hk (row k ω) (Finset.mem_image_of_mem _ hω))
  obtain ⟨W, hWI, hmassW, hbounds⟩ :=
    exists_simultaneous_collision_caps I S p joint cap (fun ω _ => hp ω) hcap0 hcap
  let W₀ := U₀ ∩ W
  have hW₀W : W₀ ⊆ W := Finset.inter_subset_right
  have hprevious : (∑ ω ∈ U₀, p ω) - (∑ ω ∈ W₀, p ω) ≤
      (∑ ω ∈ I, p ω) - (∑ ω ∈ W, p ω) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.union_subset hU₀I hWI) (fun ω _ _ => hp ω)
    have hid := Finset.sum_union_inter (s₁ := U₀) (s₂ := W) (f := p)
    dsimp only [W₀]
    linarith
  let F : Option S → Ω → J
    | none => coarse
    | some k => row k
  let v : Option S → J → ℝ
    | none => w
    | some k => fun j => fiberSum I (row k) p j / M
  have hv : ∀ k j, 0 ≤ v k j := by
    intro k j
    cases k with
    | none => exact hw j
    | some k =>
      exact div_nonneg
        (Submission.Lib.BR3PacketScore.fiberSum_nonneg (fun ω _ => hp ω) j) hM.le
  have hv1 : ∀ k (F₀ : Finset J), ∑ j ∈ F₀, v k j ≤ 1 := by
    intro k F₀
    cases k with
    | none => exact hw1 F₀
    | some k =>
      dsimp only [v]
      rw [← Finset.sum_div]
      apply (div_le_one hM).mpr
      unfold fiberSum
      rw [Finset.sum_fiberwise_eq_sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ω _ _ => hp ω)
  obtain ⟨V, hVW, hfloors, hcost⟩ :=
    Submission.Lib.BR3FiniteCore.exists_floor_restriction (ι := Option S)
      p hp F v hv hv1 (mul_nonneg hτ.le hM.le) W₀
  simp only [Submission.Lib.BR3FiniteCore.setMass, Fintype.card_option,
    Fintype.card_coe, Nat.cast_add, Nat.cast_one] at hcost
  refine ⟨V, hVW.trans Finset.inter_subset_left, by
    dsimp [joint, cap] at hmassW
    dsimp only [M] at hcost
    nlinarith, ?_, ?_⟩
  · intro U hUV k hk j a
    have hbound : fiberSum U (joint k) p (j, a) ≤ θ k * fiberSum I (row k) p j :=
      hbounds U ((hUV.trans hVW).trans hW₀W) k hk (j, a)
    have hh := hfloors (some ⟨k, hk⟩) j
    change fiberSum V (row k) p j = 0 ∨
      (τ * M) * (fiberSum I (row k) p j / M) ≤ fiberSum V (row k) p j at hh
    have heq : (τ * M) * (fiberSum I (row k) p j / M) =
        τ * fiberSum I (row k) p j := by field_simp
    rw [heq] at hh
    rcases hh with hzero | hret
    · have hsub : U.filter (fun ω => joint k ω = (j, a)) ⊆
          V.filter (fun ω => row k ω = j) := by
        intro ω hω
        obtain ⟨hωU, hpair⟩ := Finset.mem_filter.mp hω
        exact Finset.mem_filter.mpr ⟨hUV hωU, congrArg Prod.fst hpair⟩
      have hle : fiberSum U (joint k) p (j, a) ≤ fiberSum V (row k) p j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hp ω)
      rw [hzero] at hle ⊢
      simpa only [mul_zero] using hle
    · calc
        fiberSum U (fun ω => (row k ω, f k ω)) p (j, a) ≤
            θ k * fiberSum I (row k) p j := hbound
        _ = (θ k / τ) * (τ * fiberSum I (row k) p j) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hret (div_nonneg (hθ k hk).le hτ.le)
  · exact hfloors none

end Submission.Lib.BR3IncidenceBounds

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3PacketScore (fiberSum)

/-- An occupied-cell count bound supplies a valid UNIFORM reference law.
All active coarse rows then have the expected power-scale mass floor. -/
theorem exists_varying_collision_caps_and_power_floor
    {Ω K J A : Type*} [DecidableEq Ω] [DecidableEq K] [DecidableEq J] [DecidableEq A]
    (I U₀ : Finset Ω) (hU₀I : U₀ ⊆ I) (S : Finset K) (p : Ω → ℝ)
    (row : K → Ω → J) (f : K → Ω → A) (θ : K → ℝ)
    (coarse : Ω → J) {τ r d B : ℝ}
    (hp : ∀ ω, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hrowpos : ∀ k ∈ S, ∀ j ∈ I.image (row k), 0 < fiberSum I (row k) p j)
    (hθ : ∀ k ∈ S, 0 < θ k) (hτ : 0 < τ) (hr : 0 < r) (hB : 0 < B)
    (hcover : ((I.image coarse).card : ℝ) * r ^ d ≤ B) :
    ∃ V ⊆ U₀,
      (∑ ω ∈ U₀, p ω) -
        (∑ k ∈ S, ∑ a ∈ I.image (fun ω => (row k ω, f k ω)),
          (fiberSum I (fun ω => (row k ω, f k ω)) p a) ^ 2 /
            (θ k * fiberSum I (row k) p a.1)) -
        τ * (S.card + 1) * (∑ ω ∈ I, p ω) ≤ ∑ ω ∈ V, p ω ∧
      (∀ U : Finset Ω, U ⊆ V → ∀ k ∈ S, ∀ j a,
        fiberSum U (fun ω => (row k ω, f k ω)) p (j, a) ≤
          (θ k / τ) * fiberSum V (row k) p j) ∧
      (∀ j ∈ I.image coarse, fiberSum V coarse p j = 0 ∨
        (τ / B) * r ^ d * (∑ ω ∈ I, p ω) ≤ fiberSum V coarse p j) := by
  classical
  let J₀ := I.image coarse
  let w := fun j => if j ∈ J₀ then r ^ d / B else (0 : ℝ)
  have hw : ∀ j, 0 ≤ w j := by
    intro j
    dsimp only [w]
    split_ifs <;> positivity
  have hw1 : ∀ F : Finset J, ∑ j ∈ F, w j ≤ 1 := by
    intro F
    have hsum : (∑ j ∈ F, w j) = ((F ∩ J₀).card : ℝ) * (r ^ d / B) := by
      simp [w]
    rw [hsum]
    calc
      ((F ∩ J₀).card : ℝ) * (r ^ d / B) ≤ (J₀.card : ℝ) * (r ^ d / B) :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)) (by positivity)
      _ ≤ 1 := by
        simpa only [mul_div_assoc] using (div_le_one hB).mpr hcover
  obtain ⟨V, hVU, hmassV, hcaps, hfloors⟩ :=
    exists_varying_collision_caps_and_floor I U₀ hU₀I S p row f θ coarse w
      hp hmass hrowpos hθ hτ hw hw1
  refine ⟨V, hVU, hmassV, hcaps, ?_⟩
  intro j hj
  have h := hfloors j
  have heq : τ * (∑ ω ∈ I, p ω) * w j =
      (τ / B) * r ^ d * (∑ ω ∈ I, p ω) := by
    rw [show w j = r ^ d / B by simp [w, show j ∈ J₀ from hj]]
    ring
  simpa only [heq] using h

end Submission.Lib.BR3IncidenceBounds

-- Original ObservationNC helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketScore (fiberSum)
open Submission.Lib.BR3TwoSided.Cells (cell)

/-- A finite scale cover is enough for one conditional interval law.
The large-radius hypothesis explicitly records the cost of not observing
radii above R₀. All masses come from the SAME V. -/
theorem conditional_interval_nc_of_observation_caps
    {Ω K : Type*} [DecidableEq Ω]
    (I V : Finset Ω) (S : Finset K) (point : Ω → Plane) (v p : Ω → ℝ)
    (a h : K → ℝ) {r δ R₀ g d C L τ A : ℝ}
    (hVI : V ⊆ I) (hp : ∀ ω ∈ I, 0 ≤ p ω) (hmass : 0 < ∑ ω ∈ I, p ω)
    (hC : 0 ≤ C) (hL : 0 < L) (hτ : 0 < τ) (hg : 0 ≤ g) (hR₀ : 0 < R₀)
    (ha : ∀ k ∈ S, 0 < a k) (har : ∀ k ∈ S, a k ≤ r)
    (hh : ∀ k ∈ S, 0 < h k)
    (hscales : ∀ R : ℝ, δ ≤ R → R ≤ R₀ →
      ∃ k ∈ S, R ≤ h k ∧ h k ≤ 2 * R)
    (hupper : ∀ z : Plane,
      (∑ ω ∈ I.filter (fun ω => dist (point ω) z ≤ 4 * r), p ω) ≤
        C * (4 * r) ^ d * (∑ ω ∈ I, p ω))
    (hcaps : ∀ k ∈ S, ∀ b j,
      fiberSum V (fun ω => (cell (a k) (point ω), ⌊v ω / h k⌋)) p (b, j) ≤
        ((h k) ^ g / τ) * fiberSum V (fun ω => cell (a k) (point ω)) p b)
    (hδ : 0 < δ)
    (hA : 3 * (2 : ℝ) ^ g * (C * (4 : ℝ) ^ d / L) / τ ≤ A)
    (hlarge : 1 ≤ A * R₀ ^ g)
    (j : ℤ × ℤ)
    (hfloor : L * r ^ d * (∑ ω ∈ I, p ω) ≤
      fiberSum V (fun ω => cell r (point ω)) p j) :
    ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      (∑ ω ∈ V.filter (fun ω => cell r (point ω) = j ∧ |v ω - z| ≤ R), p ω) ≤
        A * R ^ g * fiberSum V (fun ω => cell r (point ω)) p j := by
  classical
  have hA0 : 0 ≤ A :=
    (by positivity : 0 ≤ 3 * (2 : ℝ) ^ g * (C * (4 : ℝ) ^ d / L) / τ).trans hA
  have hrow0 : 0 ≤ fiberSum V (fun ω => cell r (point ω)) p j :=
    Submission.Lib.BR3PacketScore.fiberSum_nonneg (fun ω hω => hp ω (hVI hω)) j
  intro z R hδR _hR1
  have hR : 0 < R := hδ.trans_le hδR
  by_cases hRR₀ : R ≤ R₀
  · obtain ⟨k, hk, hRh, hhR⟩ := hscales R hδR hRR₀
    have hb := neighboring_cell_interval_mass_le I V point v p (z := z)
      (ha k hk) (har k hk) (hh k hk) hRh hVI hp hmass hC hL
      (div_nonneg (Real.rpow_nonneg (hh k hk).le g) hτ.le) hupper (hcaps k hk) j hfloor
    have hpw : (h k) ^ g ≤ (2 : ℝ) ^ g * R ^ g := by
      calc
        (h k) ^ g ≤ (2 * R) ^ g := Real.rpow_le_rpow (hh k hk).le hhR hg
        _ = _ := Real.mul_rpow (by norm_num) hR.le
    have hcoef : 3 * ((h k) ^ g / τ) * (C * (4 : ℝ) ^ d / L) ≤ A * R ^ g := by
      calc
        3 * ((h k) ^ g / τ) * (C * (4 : ℝ) ^ d / L) ≤
            3 * (((2 : ℝ) ^ g * R ^ g) / τ) * (C * (4 : ℝ) ^ d / L) := by
          gcongr
        _ = (3 * (2 : ℝ) ^ g * (C * (4 : ℝ) ^ d / L) / τ) * R ^ g := by ring
        _ ≤ A * R ^ g := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hR.le g)
    exact hb.trans (mul_le_mul_of_nonneg_right hcoef hrow0)
  · have hmassle :
        (∑ ω ∈ V.filter (fun ω => cell r (point ω) = j ∧ |v ω - z| ≤ R), p ω) ≤
          fiberSum V (fun ω => cell r (point ω)) p j := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro ω hω
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hω).1, (Finset.mem_filter.mp hω).2.1⟩
      · intro ω hω _
        exact hp ω (hVI (Finset.mem_filter.mp hω).1)
    have hlargeR : 1 ≤ A * R ^ g := hlarge.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR₀.le (le_of_not_ge hRR₀) hg) hA0)
    exact hmassle.trans (le_mul_of_one_le_left hrow0 hlargeR)

end Submission.Lib.BR3IncidenceBounds

-- Original ConditionalCollision helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

open scoped BigOperators
open Submission.Lib.BR3PacketScore (fiberSum)

/-- The collision quantity used for deleting joint atoms equals the
original-row weighted average of conditional collision probabilities.
Zero-mass rows contribute zero on both sides. -/
theorem conditional_collision_eq_weighted_average
    {Ω J A : Type*} [DecidableEq J] [DecidableEq A]
    (I : Finset Ω) (row : Ω → J) (tag : Ω → A) (p : Ω → ℝ) :
    (∑ a ∈ I.image (fun ω => (row ω, tag ω)),
      (fiberSum I (fun ω => (row ω, tag ω)) p a) ^ 2 / fiberSum I row p a.1) =
    ∑ j ∈ I.image row, fiberSum I row p j *
      (∑ a ∈ (I.filter (fun ω => row ω = j)).image tag,
        (fiberSum I (fun ω => (row ω, tag ω)) p (j, a) / fiberSum I row p j) ^ 2) := by
  classical
  let S := I.image (fun ω => (row ω, tag ω))
  have hmap : ∀ a ∈ S, a.1 ∈ I.image row := by
    intro a ha
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image_of_mem _ hω
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j _
  have himage : S.filter (fun a => a.1 = j) =
      ((I.filter (fun ω => row ω = j)).image tag).image (fun a => (j, a)) := by
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨ω, hω, hpair⟩, hj⟩
      refine ⟨tag ω, ⟨ω, ⟨hω, ?_⟩, rfl⟩, ?_⟩
      · exact (congrArg Prod.fst hpair).trans hj
      · have ht : tag ω = a.2 := congrArg (fun z : J × A => z.2) hpair
        exact Prod.ext hj.symm ht
    · rintro ⟨b, ⟨ω, ⟨hω, hrow⟩, htag⟩, hpair⟩
      refine ⟨⟨ω, hω, ?_⟩, ?_⟩
      · exact (Prod.ext hrow htag).trans hpair
      · exact (congrArg Prod.fst hpair).symm
  rw [himage, Finset.sum_image (by intro a _ b _ hab; exact (congrArg Prod.snd hab))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hj : fiberSum I row p j = 0
  · simp [hj]
  · field_simp

end Submission.Lib.BR3IncidenceBounds

-- Original GlobalThreshold helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

/-- Bounds on all compact windows give the corresponding global middle
bound. The window may be chosen after the parameter pair. -/
theorem softWindowBound_of_all_windows {γ : ℝ}
    (h : ∀ κ : ℝ, 0 < κ → WindowBound κ γ) : SoftWindowBound γ := by
  intro s d hs hs1 hsd hd
  let κ := min s (min (1-s) (d-s))
  have hκ : 0 < κ := lt_min hs (lt_min (by linarith) (by linarith))
  have hκs : κ ≤ s := min_le_left _ _
  have hκ1 : κ ≤ 1-s := (min_le_right _ _).trans (min_le_left _ _)
  have hκd : κ ≤ d-s := (min_le_right _ _).trans (min_le_right _ _)
  exact h κ hκ s d hκs (by linarith) (by linarith) hd

/-- A globally quantified restricted-window step gives deficiency ZERO,
not just the strict gain needed for one frozen window step. -/
theorem windowBound_zero_of_scaled_step {c : ℝ} (hc : 0 < c)
    (hstep : ∀ κ γ : ℝ, 0 < κ → 0 < γ → c * κ < γ → WindowBound κ γ →
      ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ-e))
    {κ : ℝ} (hκ : 0 < κ) : WindowBound κ 0 := by
  intro s d hs hs1 hsd hd
  simp only [sub_zero]
  apply IncidenceBound.closed_exponent
  intro ε hε
  obtain ⟨e, he, h⟩ := window_gain_of_scaled_threshold hc hstep κ ε hκ hε
  exact (h s d hs hs1 hsd hd).mono (by linarith)

/-- Pure global sharp closure from the restricted analytic step. -/
theorem softSharp_of_scaled_step {c : ℝ} (hc : 0 < c)
    (hstep : ∀ κ γ : ℝ, 0 < κ → 0 < γ → c * κ < γ → WindowBound κ γ →
      ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ-e)) : SoftWindowBound 0 :=
  softWindowBound_of_all_windows (fun _ hκ => windowBound_zero_of_scaled_step hc hstep hκ)

end Submission.Lib.BR3IncidenceBounds

-- Original Frozen helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

open Submission.Lib.BR3Incidence (Plane Nonconcentrated)

/-- The literal quantified estimate appearing in the frozen statement. -/
def RawEstimate (s d b α : ℝ) : Prop := by
  classical
  exact ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
    ∀ P : Finset Plane, P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
          ρ ^ (-η) * r ^ d * P.card) →
    ∀ (m : ℕ) (T : Plane → Finset Plane), 0 < m →
      (∀ x ∈ P, (T x).card = m ∧
        (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
        (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
        (∀ (z : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
          (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
            ρ ^ (-η) * r ^ s * (T x).card) ∧
        (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) →
      c * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ)

def RawIncidenceBound (s d b : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → RawEstimate s d b α

theorem Configuration.frozen_fibers {ρ η s d : ℝ} {m : ℕ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (h : Configuration ρ η s d m P T) :
    ∀ x ∈ P, (T x).card = m ∧
      (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
      Nonconcentrated ρ s (ρ ^ (-η)) (T x) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ) := by
  intro x hx
  exact ⟨h.card_eq x hx, h.line_bound x hx, h.line_sep x hx,
    h.line_nc x hx, h.incident x hx⟩

theorem rawEstimate_iff {s d b α : ℝ} :
    RawEstimate s d b α ↔ Estimate s d b α := by
  classical
  constructor
  · rintro ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩
    refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
    intro ρ hρ hρsmall P m T hm hcfg
    exact h ρ hρ hρsmall P hcfg.nonempty hcfg.point_bound hcfg.point_sep
      hcfg.point_nc m T hm hcfg.frozen_fibers
  · rintro ⟨η, ρ₀, c, hη, hρ₀, hc, h⟩
    refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
    intro ρ hρ hρsmall P hne hb hs hn m T hm hT
    exact h ρ hρ hρsmall P m T hm (Configuration.of_frozen hne hb hs hn hT)

theorem rawIncidenceBound_iff {s d b : ℝ} :
    RawIncidenceBound s d b ↔ IncidenceBound s d b := by
  simp only [RawIncidenceBound, IncidenceBound, rawEstimate_iff]

end Submission.Lib.BR3IncidenceBounds

-- Original Assembly helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

/-- The first input, with exactly the quantifiers of the frozen statement. -/
def RawEpsilonGain : Prop := (∀ κ : ℝ, 0 < κ → ∃ e η ρ₀ c : ℝ, 0 < e ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s → ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-s - e) * m ≤ ((P.biUnion T).card : ℝ))

/-- The critical endpoint input, with the frozen quantifier order. -/
def RawCriticalEndpoint : Prop := (∀ s α : ℝ, 0 < s → s < 1 → 0 < α → ∃ η ρ₀ c : ℝ, 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ (2 - s) * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-1 + α) * m ≤ ((P.biUnion T).card : ℝ))

def RawWindowBound (κ γ : ℝ) : Prop :=
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
    RawIncidenceBound s d ((d + s) / 2 - γ)

/-- The analytic task remaining after the elementary and compactness
reductions. Its gain is allowed to depend on the parameter pair. -/
def SmallDeficiencyCore : Prop :=
  RawEpsilonGain → RawCriticalEndpoint → ∀ κ γ : ℝ,
    0 < κ → 0 < γ → WindowBound κ γ →
    ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)

/-- The pointwise recurrence interface uses only incidence exponents for
its epsilon and endpoint inputs. -/
def RawPointwiseCore : Prop :=
  (∀ κ' : ℝ, 0 < κ' → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, κ' ≤ s → s ≤ 1 - κ' → s + κ' ≤ d → d ≤ 2 - s →
      RawIncidenceBound s d (s + e)) →
  (∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1) →
  ∀ κ γ : ℝ, 0 < κ → 0 < γ → RawWindowBound κ γ →
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
    γ ≤ (d - s) / 2 → γ ≤ s / 2 →
    ∃ e : ℝ, 0 < e ∧ RawIncidenceBound s d ((d + s) / 2 - γ + e)

theorem RawEpsilonGain.to_rawBounds (hgain : RawEpsilonGain) :
    ∀ κ : ℝ, 0 < κ → ∃ e : ℝ, 0 < e ∧
      ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        RawIncidenceBound s d (s + e) := by
  classical
  intro κ hκ
  obtain ⟨e, η, ρ₀, c, he, hη, hρ₀, hc, h⟩ := hgain κ hκ
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  apply rawIncidenceBound_iff.mpr
  apply Estimate.to_incidenceBound
  refine ⟨η, ρ₀, c, hη, hρ₀, hc, ?_⟩
  intro ρ hρ hρsmall P m T hm hcfg
  have hbound := h s d hs hs1 hsd hd ρ hρ hρsmall P
    hcfg.nonempty hcfg.point_bound hcfg.point_sep hcfg.point_nc m T hm
      hcfg.frozen_fibers
  simpa only [show -(s + e) + (0 : ℝ) = -s - e by ring] using hbound

theorem smallDeficiencyCore_of_raw (hcore : RawPointwiseCore) :
    SmallDeficiencyCore := by
  intro hgain hend κ γ hκ hγ hbase s d hs hs1 hsd hd hγd hγs
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1 := by
    intro s hs hs1 α hα
    exact hend s α hs hs1 hα
  have hbase' : RawWindowBound κ γ := by
    intro s d hs hs1 hsd hd
    exact rawIncidenceBound_iff.mpr (hbase s d hs hs1 hsd hd)
  obtain ⟨e, he, h⟩ := hcore hgain.to_rawBounds hendpoint κ γ hκ hγ hbase'
    s d hs hs1 hsd hd hγd hγs
  exact ⟨e, he, rawIncidenceBound_iff.mp h⟩

/-- A factored form of the complete frozen proposition. -/
def FrozenStep : Prop :=
  RawEpsilonGain → RawCriticalEndpoint → ∀ κ γ : ℝ, 0 < κ → 0 < γ →
    RawWindowBound κ γ →
    ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
      κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d ≤ 2 - s →
        RawIncidenceBound s d ((d + s) / 2 - γ + e)

/-- Exact assembly of the frozen conclusion from the strict subcritical
small-deficiency core. No analytic input is supplied by this lemma. -/
theorem frozenStep_of_core (hcore : SmallDeficiencyCore) : FrozenStep := by
  intro hgain hend κ γ hκ hγ hbase
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1 := by
    intro s hs hs1 α hα
    exact rawEstimate_iff.mp (hend s α hs hs1 hα)
  have hbase' : WindowBound κ γ := by
    intro s d hs hs1 hsd hd
    exact rawIncidenceBound_iff.mp (hbase s d hs hs1 hsd hd)
  obtain ⟨e, he, h⟩ := uniform_step_of_small_deficiency_core hκ hγ hendpoint
    (hcore hgain hend κ γ hκ hγ hbase')
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  exact rawIncidenceBound_iff.mpr (h s d hs hs1 hsd hd)

end Submission.Lib.BR3IncidenceBounds

-- Original ThresholdInduction helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

/-- It suffices to improve deficiencies strictly above half the window
width. This statement has a smaller domain than the frozen step. -/
def ThresholdStep : Prop :=
  RawEpsilonGain → RawCriticalEndpoint → ∀ κ γ : ℝ,
    0 < κ → 0 < γ → κ < 2 * γ → WindowBound κ γ →
    ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ - e)

/-- A step above half the window width reaches that stopping threshold. -/
theorem windowBound_half_of_thresholdStep (hstep : ThresholdStep)
    (hgain : RawEpsilonGain) (hend : RawCriticalEndpoint)
    {κ : ℝ} (hκ : 0 < κ) : WindowBound κ (κ / 2) := by
  apply windowBound_threshold_of_step hκ (by positivity)
  intro γ hκγ hbase
  exact hstep hgain hend κ γ hκ (by linarith) (by linarith) hbase

/-- The smaller-domain step already implies the EXACT original frozen
proposition. One runs its induction at min(kappa,gamma), then gains gamma/2
on the original window. The original base-window premise is unnecessary. -/
theorem frozenStep_of_thresholdStep (hstep : ThresholdStep) : FrozenStep := by
  intro hgain hend κ γ hκ hγ _hbase
  let κ' := min κ γ
  have hκ' : 0 < κ' := lt_min hκ hγ
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hκ'γ : κ' ≤ γ := min_le_right _ _
  have hbound := windowBound_half_of_thresholdStep hstep hgain hend hκ'
  refine ⟨γ / 2, half_pos hγ, ?_⟩
  intro s d hs hs1 hsd hd
  apply rawIncidenceBound_iff.mpr
  exact (hbound s d (by linarith) (by linarith) (by linarith) hd).mono (by linarith)

/-- The same restricted domain is enough in the strict pointwise analytic
core. Compactness and the elementary bounds supply a uniform step. -/
def ThresholdPointwiseCore : Prop :=
  RawEpsilonGain → RawCriticalEndpoint → ∀ κ γ : ℝ,
    0 < κ → 0 < γ → κ < 2 * γ → WindowBound κ γ →
    ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
      γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)

/-- This is the literal recurrence interface with only kappa<2gamma
added to its hypotheses; all estimates retain their original quantifiers. -/
def ThresholdRawPointwiseCore : Prop :=
  (∀ κ' : ℝ, 0 < κ' → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, κ' ≤ s → s ≤ 1 - κ' → s + κ' ≤ d → d ≤ 2 - s →
      RawIncidenceBound s d (s + e)) →
  (∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1) →
  ∀ κ γ : ℝ, 0 < κ → 0 < γ → κ < 2 * γ → RawWindowBound κ γ →
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
    γ ≤ (d - s) / 2 → γ ≤ s / 2 →
    ∃ e : ℝ, 0 < e ∧ RawIncidenceBound s d ((d + s) / 2 - γ + e)

theorem thresholdPointwiseCore_of_raw (hcore : ThresholdRawPointwiseCore) :
    ThresholdPointwiseCore := by
  intro hgain hend κ γ hκ hγ hκγ hbase s d hs hs1 hsd hd hγd hγs
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1 := by
    intro s hs hs1 α hα
    exact hend s α hs hs1 hα
  have hbase' : RawWindowBound κ γ := by
    intro s d hs hs1 hsd hd
    exact rawIncidenceBound_iff.mpr (hbase s d hs hs1 hsd hd)
  obtain ⟨e, he, h⟩ := hcore hgain.to_rawBounds hendpoint κ γ hκ hγ hκγ hbase'
    s d hs hs1 hsd hd hγd hγs
  exact ⟨e, he, rawIncidenceBound_iff.mp h⟩

theorem thresholdStep_of_core (hcore : ThresholdPointwiseCore) : ThresholdStep := by
  intro hgain hend κ γ hκ hγ hκγ hbase
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1 := by
    intro s hs hs1 α hα
    exact rawEstimate_iff.mp (hend s α hs hs1 hα)
  obtain ⟨e, he, h⟩ := uniform_step_of_small_deficiency_core hκ hγ hendpoint
    (hcore hgain hend κ γ hκ hγ hκγ hbase)
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  convert h s d hs hs1 hsd hd using 1 <;> ring

/-- A restricted recurrence alone implies the full original frozen step,
without changing any ancestor statement or assuming an outside-window base. -/
theorem frozenStep_of_thresholdRawCore (hcore : ThresholdRawPointwiseCore) : FrozenStep :=
  frozenStep_of_thresholdStep (thresholdStep_of_core (thresholdPointwiseCore_of_raw hcore))

end Submission.Lib.BR3IncidenceBounds

-- Original SoftInduction helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

/-- Any fixed positive ratio between the stopping deficiency and the
window width is enough for the original theorem. -/
def ScaledThresholdStep (c : ℝ) : Prop :=
  RawEpsilonGain → RawCriticalEndpoint → ∀ κ γ : ℝ,
    0 < κ → 0 < γ → c * κ < γ → WindowBound κ γ →
    ∃ e : ℝ, 0 < e ∧ WindowBound κ (γ - e)

/-- Restricted-domain version of the literal raw pointwise recurrence.
Its epsilon and endpoint inputs are incidence families, as in o088. -/
def ScaledRawPointwiseCore (c : ℝ) : Prop :=
  (∀ κ' : ℝ, 0 < κ' → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, κ' ≤ s → s ≤ 1 - κ' → s + κ' ≤ d → d ≤ 2 - s →
      RawIncidenceBound s d (s + e)) →
  (∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1) →
  ∀ κ γ : ℝ, 0 < κ → 0 < γ → c * κ < γ → RawWindowBound κ γ →
  ∀ s d : ℝ, κ ≤ s → s ≤ 1 - κ → s + κ ≤ d → d < 2 - s →
    γ ≤ (d - s) / 2 → γ ≤ s / 2 →
    ∃ e : ℝ, 0 < e ∧ RawIncidenceBound s d ((d + s) / 2 - γ + e)

/-- The restricted analytic recurrence implies the EXACT unrestricted
raw recurrence. No uniformly quantified raw epsilon estimate is needed. -/
theorem rawPointwiseCore_of_scaledCore {c : ℝ} (hc : 0 < c)
    (hcore : ScaledRawPointwiseCore c) : RawPointwiseCore := by
  intro hgain hend κ γ hκ hγ _hbase s d hs hs1 hsd hd _hγd _hγs
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1 := by
    intro s hs hs1
    exact rawIncidenceBound_iff.mp (hend s hs hs1)
  have hstep : ∀ κ' γ' : ℝ, 0 < κ' → 0 < γ' → c * κ' < γ' →
      WindowBound κ' γ' → ∃ e : ℝ, 0 < e ∧ WindowBound κ' (γ' - e) := by
    intro κ' γ' hκ' hγ' hcγ hbase
    have hbase' : RawWindowBound κ' γ' := by
      intro s d hs hs1 hsd hd
      exact rawIncidenceBound_iff.mpr (hbase s d hs hs1 hsd hd)
    obtain ⟨e, he, h⟩ := uniform_step_of_small_deficiency_core hκ' hγ' hendpoint (by
      intro s d hs hs1 hsd hd hγd hγs
      obtain ⟨e, he, h⟩ := hcore hgain hend κ' γ' hκ' hγ' hcγ hbase'
        s d hs hs1 hsd hd hγd hγs
      exact ⟨e, he, rawIncidenceBound_iff.mp h⟩)
    refine ⟨e, he, ?_⟩
    intro s d hs hs1 hsd hd
    convert h s d hs hs1 hsd hd using 1 <;> ring
  obtain ⟨e, he, h⟩ := window_gain_of_scaled_threshold hc hstep κ γ hκ hγ
  exact ⟨e, he, rawIncidenceBound_iff.mpr (h s d hs hs1 hsd hd.le)⟩

theorem frozenStep_of_scaledRawCore {c : ℝ} (hc : 0 < c)
    (hcore : ScaledRawPointwiseCore c) : FrozenStep :=
  frozenStep_of_core (smallDeficiencyCore_of_raw (rawPointwiseCore_of_scaledCore hc hcore))

/-- The analytic work may be restricted to strict window interiors and
strictly below the classical threshold. A fixed factor c>=1 suffices. -/
def InteriorRawPointwiseCore (c : ℝ) : Prop :=
  (∀ κ' : ℝ, 0 < κ' → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, κ' ≤ s → s ≤ 1 - κ' → s + κ' ≤ d → d ≤ 2 - s →
      RawIncidenceBound s d (s + e)) →
  (∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1) →
  ∀ κ γ : ℝ, 0 < κ → 0 < γ → c * κ < γ → RawWindowBound κ γ →
  ∀ s d : ℝ, κ ≤ s → s < 1 - κ → s + κ < d → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 →
    ∃ e : ℝ, 0 < e ∧ RawIncidenceBound s d ((d + s) / 2 - γ + e)

theorem scaledCore_of_interiorCore {c : ℝ} (hc : 1 ≤ c)
    (hcore : InteriorRawPointwiseCore c) : ScaledRawPointwiseCore c := by
  intro hgain hend κ γ hκ hγ hcγ hbase s d hs hs1 hsd hd hγd hγs
  have hκγ : κ < γ := by nlinarith
  by_cases hstrict : γ < (d - s) / 2
  · exact hcore hgain hend κ γ hκ hγ hcγ hbase s d hs
      (by linarith) (by linarith) hd hstrict hγs
  · obtain ⟨e, he, hgain'⟩ := hgain κ hκ
    refine ⟨e / 2, half_pos he, ?_⟩
    apply rawIncidenceBound_iff.mpr
    exact (rawIncidenceBound_iff.mp (hgain' s d hs hs1 hsd hd.le)).mono (by linarith)

/-- In particular the original unrestricted recurrence follows from a
globally quantified c>=1 interior recurrence. -/
theorem rawPointwiseCore_of_interiorCore {c : ℝ} (hc : 1 ≤ c)
    (hcore : InteriorRawPointwiseCore c) : RawPointwiseCore :=
  rawPointwiseCore_of_scaledCore (by linarith) (scaledCore_of_interiorCore hc hcore)

theorem frozenStep_of_interiorRawCore {c : ℝ} (hc : 1 ≤ c)
    (hcore : InteriorRawPointwiseCore c) : FrozenStep :=
  frozenStep_of_scaledRawCore (by linarith) (scaledCore_of_interiorCore hc hcore)

theorem frozenStep_of_scaledThresholdStep {c : ℝ} (hc : 0 < c)
    (hstep : ScaledThresholdStep c) : FrozenStep := by
  intro hgain hend κ γ hκ hγ _hbase
  obtain ⟨e, he, h⟩ :=
    window_gain_of_scaled_threshold hc (hstep hgain hend) κ γ hκ hγ
  exact ⟨e, he, fun s d hs hs1 hsd hd =>
    rawIncidenceBound_iff.mpr (h s d hs hs1 hsd hd)⟩

/-- A global-baseline pointwise analytic core. This permits the base bound
at every strict middle parameter pair created by a geometric argument. -/
def SoftPointwiseCore : Prop :=
  RawEpsilonGain → RawCriticalEndpoint → ∀ γ : ℝ,
    0 < γ → SoftWindowBound γ →
    ∀ s d : ℝ, 0 < s → s < 1 → s < d → d < 2 - s →
      γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ IncidenceBound s d ((d + s) / 2 - γ + e)

theorem scaledThresholdStep_of_softCore (hcore : SoftPointwiseCore) :
    ScaledThresholdStep 1 := by
  intro hgain hend κ γ hκ hγ hκγ hbase
  have hglobal : SoftWindowBound γ :=
    softWindowBound_of_windowBound hκ (by linarith) hbase
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2 - s) 1 := by
    intro s hs hs1 α hα
    exact rawEstimate_iff.mp (hend s α hs hs1 hα)
  obtain ⟨e, he, h⟩ := uniform_step_of_small_deficiency_core hκ hγ hendpoint (by
    intro s d hs hs1 hsd hd hγd hγs
    exact hcore hgain hend γ hγ hglobal s d (by linarith) (by linarith)
      (by linarith) hd hγd hγs)
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  convert h s d hs hs1 hsd hd using 1 <;> ring

/-- A soft-window analytic core implies the unchanged original frozen
statement through the smaller-window induction. -/
theorem frozenStep_of_softCore (hcore : SoftPointwiseCore) : FrozenStep :=
  frozenStep_of_scaledThresholdStep zero_lt_one (scaledThresholdStep_of_softCore hcore)

/-- Raw incidence version of the soft core, suitable for a closed frozen
type using the same R predicate as the existing recurrence. -/
def RawSoftPointwiseCore : Prop :=
  (∀ κ' : ℝ, 0 < κ' → ∃ e : ℝ, 0 < e ∧
    ∀ s d : ℝ, κ' ≤ s → s ≤ 1 - κ' → s + κ' ≤ d → d ≤ 2 - s →
      RawIncidenceBound s d (s + e)) →
  (∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1) →
  ∀ γ : ℝ, 0 < γ →
    (∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
      RawIncidenceBound s d ((d + s) / 2 - γ)) →
    ∀ s d : ℝ, 0 < s → s < 1 → s < d → d < 2 - s →
      γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ RawIncidenceBound s d ((d + s) / 2 - γ + e)

theorem softPointwiseCore_of_raw (hcore : RawSoftPointwiseCore) : SoftPointwiseCore := by
  intro hgain hend γ hγ hbase s d hs hs1 hsd hd hγd hγs
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2 - s) 1 := by
    intro s hs hs1 α hα
    exact hend s α hs hs1 hα
  have hbase' : ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
      RawIncidenceBound s d ((d + s) / 2 - γ) := by
    intro s d hs hs1 hsd hd
    exact rawIncidenceBound_iff.mpr (hbase s d hs hs1 hsd hd)
  obtain ⟨e, he, h⟩ := hcore hgain.to_rawBounds hendpoint γ hγ hbase'
    s d hs hs1 hsd hd hγd hγs
  exact ⟨e, he, rawIncidenceBound_iff.mp h⟩

theorem frozenStep_of_rawSoftCore (hcore : RawSoftPointwiseCore) : FrozenStep :=
  frozenStep_of_softCore (softPointwiseCore_of_raw hcore)


end Submission.Lib.BR3IncidenceBounds

-- Original GlobalInduction helpers from here:o078, session x0283.

namespace Submission.Lib.BR3IncidenceBounds

/-- The epsilon family used literally in the frozen recurrence. -/
def RawEpsilonFamily : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ,
    κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d ≤ 2-s → RawIncidenceBound s d (s+e)

/-- The endpoint family used literally in the frozen recurrence. -/
def RawEndpointFamily : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 → RawIncidenceBound s (2-s) 1

/-- The actual sharp incidence bound on every strict middle pair. -/
def RawGlobalSharp : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2-s →
    RawIncidenceBound s d ((d+s)/2)

/-- Global sharp closure uses only the literal raw families and a
pointwise core. This file imports no ancestor frozen theorem. -/
theorem windowBound_zero_of_rawCore (hcore : RawPointwiseCore)
    (hε : RawEpsilonFamily) (hend : RawEndpointFamily)
    {κ : ℝ} (hκ : 0 < κ) : WindowBound κ 0 := by
  have hendpoint : ∀ s : ℝ, 0 < s → s < 1 → IncidenceBound s (2-s) 1 := by
    intro s hs hs1
    exact rawIncidenceBound_iff.mp (hend s hs hs1)
  apply windowBound_threshold_of_step hκ (le_refl 0)
  intro γ hγ hbase
  have hbase' : RawWindowBound κ γ := by
    intro s d hs hs1 hsd hd
    exact rawIncidenceBound_iff.mpr (hbase s d hs hs1 hsd hd)
  obtain ⟨e, he, h⟩ := uniform_step_of_small_deficiency_core hκ hγ hendpoint (by
    intro s d hs hs1 hsd hd hγd hγs
    obtain ⟨e, he, h⟩ := hcore hε hend κ γ hκ hγ hbase' s d hs hs1 hsd hd hγd hγs
    exact ⟨e, he, rawIncidenceBound_iff.mp h⟩)
  refine ⟨e, he, ?_⟩
  intro s d hs hs1 hsd hd
  convert h s d hs hs1 hsd hd using 1 <;> ring

theorem globalSharp_of_rawCore (hcore : RawPointwiseCore)
    (hε : RawEpsilonFamily) (hend : RawEndpointFamily) : RawGlobalSharp := by
  have h := softWindowBound_of_all_windows (fun _ hκ =>
    windowBound_zero_of_rawCore hcore hε hend hκ)
  intro s d hs hs1 hsd hd
  exact rawIncidenceBound_iff.mpr (by simpa only [sub_zero] using h s d hs hs1 hsd hd)

/-- The restricted strict-interior core yields a global sharp rate,
using exactly the same epsilon and endpoint families as o088/o191. -/
theorem globalSharp_of_interiorCore {c : ℝ} (hc : 1 ≤ c)
    (hcore : InteriorRawPointwiseCore c)
    (hε : RawEpsilonFamily) (hend : RawEndpointFamily) : RawGlobalSharp :=
  globalSharp_of_rawCore (rawPointwiseCore_of_interiorCore hc hcore) hε hend

/-- The alternative global-baseline pointwise core gives the same sharp
closure and requires no artificial window-edge estimate. -/
theorem globalSharp_of_softCore (hcore : RawSoftPointwiseCore)
    (hε : RawEpsilonFamily) (hend : RawEndpointFamily) : RawGlobalSharp := by
  have hrestricted : InteriorRawPointwiseCore 1 := by
    intro hε' hend' κ γ hκ hγ hκγ hbase s d hs hs1 hsd hd hγd hγs
    have hbase' : SoftWindowBound γ :=
      softWindowBound_of_windowBound hκ (by linarith) (by
        intro s d hs hs1 hsd hd
        exact rawIncidenceBound_iff.mp (hbase s d hs hs1 hsd hd))
    exact hcore hε' hend' γ hγ (by
      intro s d hs hs1 hsd hd
      exact rawIncidenceBound_iff.mpr (hbase' s d hs hs1 hsd hd))
      s d (hκ.trans_le hs) (by linarith) (by linarith) hd hγd.le hγs
  exact globalSharp_of_interiorCore (le_refl 1) hrestricted hε hend

end Submission.Lib.BR3IncidenceBounds
