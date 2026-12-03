import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.OutgoingState

/-!
# Retention of the incoming credit under conditioning (paper Lemma 11.1)

`exists_retained_condition`: conditioning a finite extended law on an event `A` of
probability `p_A`, after removing the key fibers on which `P(A | key) < p_A z`, keeps at
least `p_A (1 - z)` of the mass and turns a pointwise credit bound `u` into `u / (p_A z)`.

`hasGeometricCredit_condition` repackages the fields of a chain state for the conditioned
law (the conditioned test has the same system, root bound and apertures, and the physical
table of the conditioned law), and `retained_credit_exponent` converts `u / (p_A z)` into
the exponent form `ε^(k - η - log(1/(p_A z))/ℓ)`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information (fiberMass)

section Retention

variable {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]

/-- The mass of `A` on one key fiber. -/
noncomputable def fiberEventMass (x : ExtendedLaw S D Ω) {Key : Type*} [DecidableEq Key]
    (key : Ω → Key)
    (A : Ω → Prop) [DecidablePred A] (κ : Key) : ℝ :=
  ∑ ω, if A ω ∧ key ω = κ then x.probability ω else 0

/-- **Credit retention.** -/
theorem exists_retained_condition (x : ExtendedLaw S D Ω) {Key Wt : Type*} [DecidableEq Key]
    [DecidableEq Wt] (key : Ω → Key) (fine : Ω → Wt) {u : ℝ} (hu : 0 ≤ u)
    (hcredit : ∀ ω, 0 < x.probability ω →
      fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
        u * fiberMass x.probability key (key ω))
    (A : Ω → Prop) [DecidablePred A] (hA : 0 < x.eventMass A) {z : ℝ} (hz : 0 < z)
    (hz1 : z < 1) :
    ∃ (good : Key → Prop) (_ : DecidablePred good)
      (hE : 0 < x.eventMass (fun ω => A ω ∧ good (key ω))),
      x.eventMass A * (1 - z) ≤ x.eventMass (fun ω => A ω ∧ good (key ω)) ∧
      ∀ ω, 0 < (x.condition (fun ω => A ω ∧ good (key ω)) hE).probability ω →
        fiberMass (x.condition (fun ω => A ω ∧ good (key ω)) hE).probability
            (fun v => (fine v, key v)) (fine ω, key ω) ≤
          (u / (x.eventMass A * z)) *
            fiberMass (x.condition (fun ω => A ω ∧ good (key ω)) hE).probability key
              (key ω) := by
  classical
  set pA := x.eventMass A with hpA
  let good : Key → Prop := fun κ =>
    pA * z * fiberMass x.probability key κ ≤ fiberEventMass x key A κ
  set E : Ω → Prop := fun ω => A ω ∧ good (key ω) with hEdef
  -- the removed mass
  have hbad : x.eventMass A - x.eventMass E ≤ pA * z := by
    have h1 : x.eventMass A - x.eventMass E =
        ∑ ω, if A ω ∧ ¬ good (key ω) then x.probability ω else 0 := by
      unfold ExtendedLaw.eventMass
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hAω : A ω <;> by_cases hg : good (key ω) <;> simp [hEdef, hAω, hg]
    rw [h1]
    -- group by keys
    have h2 : (∑ ω, if A ω ∧ ¬ good (key ω) then x.probability ω else 0) =
        ∑ κ ∈ Finset.univ.image key,
          if ¬ good κ then fiberEventMass x key A κ else 0 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image key)
        (g := key) (fun ω _ => Finset.mem_image_of_mem key (Finset.mem_univ ω))]
      apply Finset.sum_congr rfl
      intro κ _
      unfold fiberEventMass
      by_cases hg : good κ
      · rw [if_neg (not_not_intro hg)]
        apply Finset.sum_eq_zero
        intro ω hω
        have hk : key ω = κ := (Finset.mem_filter.mp hω).2
        rw [if_neg (fun h => h.2 (hk ▸ hg))]
      · rw [if_pos hg, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω => key ω = κ)]
        rw [show (∑ ω ∈ Finset.univ.filter (fun ω => ¬ key ω = κ),
            (if A ω ∧ key ω = κ then x.probability ω else 0)) = 0 from
          Finset.sum_eq_zero (fun ω hω => if_neg (fun h => (Finset.mem_filter.mp hω).2 h.2)),
          add_zero]
        apply Finset.sum_congr rfl
        intro ω hω
        have hk : key ω = κ := (Finset.mem_filter.mp hω).2
        by_cases hAω : A ω
        · rw [if_pos ⟨hAω, hk ▸ hg⟩, if_pos ⟨hAω, hk⟩]
        · rw [if_neg (fun h => hAω h.1), if_neg (fun h => hAω h.1)]
    rw [h2]
    have h3 : ∀ κ ∈ Finset.univ.image key,
        (if ¬ good κ then fiberEventMass x key A κ else 0) ≤
          pA * z * fiberMass x.probability key κ := by
      intro κ _
      by_cases hg : good κ
      · rw [if_neg (not_not_intro hg)]
        have : 0 ≤ fiberMass x.probability key κ :=
          Finset.sum_nonneg fun ω _ => by split_ifs; exact x.nonneg ω; exact le_rfl
        have hpA0 : 0 ≤ pA := x.eventMass_nonneg A
        positivity
      · rw [if_pos hg]
        exact (not_le.mp hg).le
    have h4 : (∑ κ ∈ Finset.univ.image key, fiberMass x.probability key κ) = 1 := by
      rw [← x.total]
      unfold fiberMass
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.sum_eq_single (key ω)]
      · rw [if_pos rfl]
      · intro κ _ hκ
        rw [if_neg (fun h => hκ h.symm)]
      · intro h
        exact absurd (Finset.mem_image_of_mem key (Finset.mem_univ ω)) h
    calc (∑ κ ∈ Finset.univ.image key, if ¬ good κ then fiberEventMass x key A κ else 0)
        ≤ ∑ κ ∈ Finset.univ.image key, pA * z * fiberMass x.probability key κ :=
          Finset.sum_le_sum h3
      _ = pA * z := by rw [← Finset.mul_sum, h4, mul_one]
  have hEmass : pA * (1 - z) ≤ x.eventMass E := by linarith
  have hEpos : 0 < x.eventMass E := lt_of_lt_of_le (by nlinarith) hEmass
  refine ⟨good, inferInstance, hEpos, hEmass, ?_⟩
  intro ω hω
  obtain ⟨hEω, hpω⟩ := x.condition_support E hEpos hω
  have hgω : good (key ω) := hEω.2
  set q := x.condition E hEpos
  have hqdef : ∀ v, q.probability v = if E v then x.probability v / x.eventMass E else 0 :=
    fun v => rfl
  set pE := x.eventMass E
  -- the conditioned joint fiber
  have hjoint : fiberMass q.probability (fun v => (fine v, key v)) (fine ω, key ω) ≤
      fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) / pE := by
    unfold fiberMass
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro v _
    rw [hqdef v]
    by_cases hv : (fine v, key v) = (fine ω, key ω)
    · rw [if_pos hv, if_pos hv]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (x.nonneg v) hEpos.le
    · rw [if_neg hv, if_neg hv, zero_div]
  -- the conditioned key fiber
  have hkey : fiberEventMass x key A (key ω) / pE = fiberMass q.probability key (key ω) := by
    unfold fiberEventMass fiberMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    rw [hqdef v]
    by_cases hk : key v = key ω
    · rw [if_pos hk]
      by_cases hAv : A v
      · rw [if_pos (show A v ∧ key v = key ω from ⟨hAv, hk⟩),
          if_pos (show E v from ⟨hAv, hk ▸ hgω⟩)]
      · rw [if_neg (show ¬ (A v ∧ key v = key ω) from fun h => hAv h.1),
          if_neg (show ¬ E v from fun h => hAv h.1), zero_div]
    · rw [if_neg (show ¬ (A v ∧ key v = key ω) from fun h => hk h.2),
        if_neg (show ¬ key v = key ω from hk), zero_div]
  have hpAz : 0 < pA * z := mul_pos hA hz
  calc fiberMass q.probability (fun v => (fine v, key v)) (fine ω, key ω)
      ≤ fiberMass x.probability (fun v => (fine v, key v)) (fine ω, key ω) / pE := hjoint
    _ ≤ u * fiberMass x.probability key (key ω) / pE :=
        div_le_div_of_nonneg_right (hcredit ω hpω) hEpos.le
    _ ≤ u * (fiberEventMass x key A (key ω) / (pA * z)) / pE := by
        apply div_le_div_of_nonneg_right _ hEpos.le
        apply mul_le_mul_of_nonneg_left _ hu
        rw [le_div_iff₀ hpAz, mul_comm]
        exact hgω
    _ = (u / (pA * z)) * (fiberEventMass x key A (key ω) / pE) := by ring
    _ = (u / (pA * z)) * fiberMass q.probability key (key ω) := by rw [hkey]

end Retention

/-- The retained credit factor in exponent form. -/
theorem retained_credit_exponent {ε k η c : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) :
    ε ^ (k - η) / c = ε ^ (k - Real.log (1 / c) / Real.log (1 / ε) - η) := by
  have hℓ : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hlogε : Real.log ε < 0 := Real.log_neg hε hε1
  have h1 : ε ^ (-(Real.log (1 / c) / Real.log (1 / ε))) = 1 / c := by
    rw [Real.rpow_def_of_pos hε, hℓ]
    have : Real.log ε * -(Real.log (1 / c) / -Real.log ε) = Real.log (1 / c) := by
      rw [div_neg, neg_neg]
      exact mul_div_cancel₀ _ hlogε.ne
    rw [this, Real.exp_log (by positivity)]
  rw [show k - Real.log (1 / c) / Real.log (1 / ε) - η =
      (k - η) + -(Real.log (1 / c) / Real.log (1 / ε)) by ring, Real.rpow_add hε, h1]
  field_simp

/-- **The conditioned chain state.** The fields of a geometric credit survive conditioning
of its extended law (support properties and tag counts only shrink); the pointwise credit
is supplied for the conditioned law. -/
theorem hasGeometricCredit_condition {T : ScoreTest} {k η h C : ℝ} {Ω : Type} [Fintype Ω]
    (x : ExtendedLaw T.system T.aperture Ω) (j : Fin 16) {Key : Type} [DecidableEq Key]
    (key : Ω → Key) (keyGeo : Key → ℝ × (Fin 4 → ℤ)) (frame : Key → ℂ)
    (hframe : ∀ κ, ‖frame κ‖ = 1)
    (hgeo : ∀ ω, 0 < x.probability ω →
      keyGeo (key ω) = PacketSystem.bufferedKey T.system C T.system.t
        ((T.system.HP - T.system.t) / 2 - h) j (T.system.c (x.site ω))
        (T.system.W (x.site ω)) (T.system.Y (x.site ω)))
    (hangle : ∀ ω, 0 < x.probability ω →
      |(apertureFrame (T.aperture (x.label ω)) / frame (key ω)).im| ≤ C * T.system.ε ^ h)
    (htag : ∀ ω₀, (((Finset.univ.filter fun ω => 0 < x.probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key).card : ℝ) ≤ C * T.system.ε ^ (-η))
    (E : Ω → Prop) [DecidablePred E] (hE : 0 < x.eventMass E) {k' : ℝ}
    (hpoint : ∀ ω, 0 < (x.condition E hE).probability ω →
      fiberMass (x.condition E hE).probability
          (fun v => (normalBin (frame (key v))
              (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site v)), key v))
          (normalBin (frame (key ω))
              (T.system.ε ^ ((T.system.HP - T.system.t) / 2)) (T.system.W (x.site ω)), key ω) ≤
        T.system.ε ^ (k' - η) * fiberMass (x.condition E hE).probability key (key ω)) :
    HasGeometricCredit ⟨T.system, T.rootBound, T.labels, (x.condition E hE).physicalTable,
      T.aperture⟩ k' η h C := by
  classical
  have hsupp : ∀ ω, 0 < (x.condition E hE).probability ω → 0 < x.probability ω :=
    fun ω hω => (x.condition_support E hE hω).2
  refine ⟨Ω, inferInstance, x.condition E hE, j, Key, inferInstance, key, keyGeo, frame,
    rfl, hframe, fun ω hω => hgeo ω (hsupp ω hω), fun ω hω => hangle ω (hsupp ω hω), ?_,
    hpoint⟩
  intro ω₀
  refine le_trans ?_ (htag ω₀)
  have hsub : ((Finset.univ.filter fun ω => 0 < (x.condition E hE).probability ω ∧
      keyGeo (key ω) = keyGeo (key ω₀)).image key) ⊆
      ((Finset.univ.filter fun ω => 0 < x.probability ω ∧
        keyGeo (key ω) = keyGeo (key ω₀)).image key) := by
    intro κ hκ
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨-, hpos, hg⟩ := Finset.mem_filter.mp hω
    exact Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp ω hpos, hg⟩, rfl⟩
  exact_mod_cast Finset.card_le_card hsub

/-- The conditioned test is valid. -/
theorem conditioned_valid {T : ScoreTest} {B : ClassBounds} {γ : ℝ} (hT : T.Valid B γ)
    {Ω : Type} [Fintype Ω] (x : ExtendedLaw T.system T.aperture Ω) (E : Ω → Prop)
    [DecidablePred E] (hE : 0 < x.eventMass E) :
    ScoreTest.Valid ⟨T.system, T.rootBound, T.labels, (x.condition E hE).physicalTable,
      T.aperture⟩ B γ :=
  ⟨hT.1, hT.2.1, (x.condition E hE).physical_endpointLaw⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
