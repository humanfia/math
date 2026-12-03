/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SharpSoftCore.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
-- Adapted from this tree, o005, branch x0093, commit6043ef3, Submission/Obl/br3_ren_wang/SharpSoftCore.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSparseTransfer
import Submission.Lib.BR3TwoSided.Basic
import Submission.Obl.br3_discrete_high_low

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoft

open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal
  (RawIncidenceBound rawIncidenceBound_iff)

/-- Exactly the frozen o140 statement, kept as an explicit analytic input. -/
def FrozenSparseInput : Prop := by
  classical
  exact (fun (E : Type) [MetricSpace E] [DecidableEq E] (u : E → Fin 2 → ℝ) => (fun C : ℝ → ℝ → ℝ → ℝ → Finset E → ℕ → (E → Finset E) → Prop => (fun R A : ℝ → ℝ → ℝ → Prop => (∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ s d : ℝ, k ≤ s → s ≤ 1-k → s+k ≤ d → d ≤ 2-s → R s d (s+e)) → (∀ s : ℝ, 0 < s → s < 1 → R s (2-s) 1) → (∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ ρ K : ℝ, 0 < ρ → 2 ≤ K → K*ρ ≤ 1 → ∀ P L : Finset E, (∀ S ∈ ({P,L} : Finset (Finset E)), (∀ x ∈ S, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y)) → (P.sum fun x => ((L.filter (fun l => |u x 1-u l 0*u x 0-u l 1| ≤ ρ)).card : ℝ)) ≤ K₀*K^2*Real.sqrt ((P.card : ℝ)*L.card/ρ) + K₀/K* (P.sum fun x => ((L.filter (fun l => |u x 1-u l 0*u x 0-u l 1| ≤ K*ρ)).card : ℝ))) → ∀ κ γ : ℝ, 0 < κ → 0 < γ → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d ≤ 2-s → R s d ((d+s)/2-γ)) → (∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → ∃ e : ℝ, 0 < e ∧ A s d ((d+s)/2-γ+e)) → ∀ s d : ℝ, κ ≤ s → s ≤ 1-κ → s+κ ≤ d → d < 2-s → γ < (d-s)/2 → γ ≤ s/2 → ∃ e η : ℝ, 0 < e ∧ 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ n : ℕ, 1/(2:ℝ)^(N*n) ≤ ρ/4 → ρ/4 < 1/(2:ℝ)^(N*(n-1)) → ∀ q : ℕ → E → Fin 2 → ℤ, (∀ (k : ℕ) (x : E) (i : Fin 2), q k x i=⌊(2:ℝ)^(N*k)*u x i⌋) → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (P.card : ℝ) ≤ ρ^(-d-η) → (m : ℝ) ≤ ρ^(-s-η) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, (P.filter (fun z => q k z=q k x)).card=(P.filter (fun z => q k z=q k y)).card) → (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y, ((T x).filter (fun z => q k z=q k l)).card=((T y).filter (fun z => q k z=q k l')).card) → c*ρ^(-((d+s)/2-γ+e))*m ≤ ((P.biUnion T).card : ℝ)) (fun s d b : ℝ => ∀ α : ℝ, 0 < α → ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → c*ρ^(-b+α)*m ≤ ((P.biUnion T).card : ℝ)) (fun s d b : ℝ => ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 → ∀ (P : Finset E) (m : ℕ) (T : E → Finset E), C ρ η s d P m T → (∀ x ∈ P, ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ρ^η*r^d*P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ)) → (∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 → ρ^η*r^s*m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ)) → c*ρ^(-b)*m ≤ ((P.biUnion T).card : ℝ))) (fun ρ η s d P m T => P.Nonempty ∧ (∀ x ∈ P, |u x 0| ≤ 1 ∧ |u x 1| ≤ 1) ∧ (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^d*P.card) ∧ 0 < m ∧ (∀ x ∈ P, (T x).card=m ∧ (∀ l ∈ T x, |u l 0| ≤ 1 ∧ |u l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : E) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ^(-η)*r^s*(T x).card) ∧ (∀ l ∈ T x, |u x 1-u l 0*u x 0-u l 1| ≤ ρ)))) (EuclideanSpace ℝ (Fin 2)) (fun x i => x i)

/-- A baseline on every strict middle pair, with constants depending on the pair. -/
def SoftWindow (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s →
    Submission.Lib.BR3TwoSided.Rate s d ((d + s) / 2 - γ)

/-- The homogeneous conclusion supplied by the actual reverse/collision argument. -/
def HomogeneousGain (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → d < 2 - s →
    γ < (d - s) / 2 → γ ≤ s / 2 →
      Submission.Lib.BR3TwoSided.FixedGain s d ((d + s) / 2 - γ)

/-- The unrestricted pointwise incidence improvement used by soft induction. -/
def PointwiseGain (γ : ℝ) : Prop :=
  ∀ s d : ℝ, 0 < s → s < 1 → s < d → d < 2 - s →
    γ ≤ (d - s) / 2 → γ ≤ s / 2 →
      ∃ e : ℝ, 0 < e ∧ Gain s d ((d + s) / 2 - γ + e)

/-- The exact positive integer-fiber predicate in the frozen sparse transfer. -/
def AhlforsPower (s d b : ℝ) : Prop :=
  ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
    Submission.Lib.BR3TwoSided.Configuration ρ η s d P m T →
    (∀ x ∈ P, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ d * P.card ≤ ((P.filter (fun y => dist y x ≤ r)).card : ℝ)) →
    (∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ)) →
    c * ρ ^ (-b) * m ≤ ((P.biUnion T).card : ℝ)

/-- Regroup the frozen hypotheses into the accepted two-sided configuration type. -/
theorem rate_of_raw {s d b : ℝ} (h : RawIncidenceBound s d b) :
    Submission.Lib.BR3TwoSided.Rate s d b := by
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, h⟩ := h α hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T cfg
  exact h ρ hρ hρD P cfg.1 cfg.2.1 cfg.2.2.1 cfg.2.2.2.1 m T
    cfg.2.2.2.2.1 cfg.2.2.2.2.2

/-- The accepted fixed-gain predicate supplies the frozen homogeneous input
with coefficient one. Original exact fiber populations are retained. -/
theorem ahlfors_power_of_fixed_gain {s d t : ℝ}
    (h : Submission.Lib.BR3TwoSided.FixedGain s d t) :
    ∃ e : ℝ, 0 < e ∧ AhlforsPower s d (t + e) := by
  obtain ⟨e, η, D, he, hη, hD, h⟩ := h
  refine ⟨e, he, η, D, 1, hη, hD, zero_lt_one, ?_⟩
  intro ρ hρ hρD hρ1 P m T cfg hpoint hline
  have hline' : ∀ x ∈ P, Submission.Lib.BR3TwoSided.Lower ρ η s (T x) := by
    intro x hx l hl r hρr hr1
    rw [(cfg.2.2.2.2.2 x hx).1]
    exact hline x hx l hl r hρr hr1
  simpa only [one_mul] using h ρ hρ hρD hρ1 P m T cfg hpoint hline'

/-- The exact frozen sparse transfer and homogeneous gains on the full soft
range imply the unrestricted pointwise recurrence. The analytic hypotheses
are explicit; all normalization, sampling and regularization are accepted. -/
theorem pointwise_gain_of_homogeneous (hSparse : FrozenSparseInput)
    {γ : ℝ} (hγ : 0 < γ) (hbase : SoftWindow γ)
    (hHom : HomogeneousGain γ) : PointwiseGain γ := by
  intro s d hs hs1 hsd hd hγd hγs
  let κ := min (s / 2) (min ((1 - s) / 2) ((d - s) / 2))
  have hκ : 0 < κ := lt_min (by positivity)
    (lt_min (by positivity) (by positivity))
  have hκs : κ ≤ s / 2 := min_le_left _ _
  have hκ1 : κ ≤ (1 - s) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκd : κ ≤ (d - s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  by_cases hstrict : γ < (d - s) / 2
  · have hE : ∀ k : ℝ, 0 < k → ∃ e : ℝ, 0 < e ∧ ∀ u v : ℝ,
        k ≤ u → u ≤ 1 - k → u + k ≤ v → v ≤ 2 - u →
          Submission.Lib.BR3TwoSided.Rate u v (u + e) := by
      intro k hk
      obtain ⟨e, he, h⟩ := Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.uniform_epsilon_raw_incidence hk
      exact ⟨e, he, fun u v hu hu1 huv hv => rate_of_raw (h u v hu hu1 huv hv)⟩
    have hEnd : ∀ u : ℝ, 0 < u → u < 1 →
        Submission.Lib.BR3TwoSided.Rate u (2 - u) 1 :=
      fun u hu hu1 => rate_of_raw
        (Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.critical_raw_incidence hu hu1)
    have hR : ∀ u v : ℝ, κ ≤ u → u ≤ 1 - κ → u + κ ≤ v → v ≤ 2 - u →
        Submission.Lib.BR3TwoSided.Rate u v ((v + u) / 2 - γ) := by
      intro u v hu hu1 huv hv
      exact hbase u v (by linarith) (by linarith) (by linarith) hv
    have hA : ∀ u v : ℝ, κ ≤ u → u ≤ 1 - κ → u + κ ≤ v → v < 2 - u →
        γ < (v - u) / 2 → γ ≤ u / 2 →
        ∃ e : ℝ, 0 < e ∧ AhlforsPower u v ((v + u) / 2 - γ + e) := by
      intro u v hu hu1 _huv hv hγv hγu
      exact ahlfors_power_of_fixed_gain (hHom u v (by linarith) (by linarith) hv hγv hγu)
    obtain ⟨e, η, he, hη, h⟩ := hSparse hE hEnd Submission.br3_discrete_high_low
      κ γ hκ hγ hR hA s d (by linarith) (by linarith) (by linarith) hd hstrict hγs
    apply gain_of_sparse_regular_power hs (by linarith) (hs.trans hsd) (by linarith)
    refine ⟨e, η, he, hη, ?_⟩
    intro N hN
    obtain ⟨D, c, hD, hc, hNbound⟩ := h N hN
    refine ⟨D, c, hD, hc, ?_⟩
    intro ρ hρ hρD hρ1 n hn hn' q hq P hP hbox hsep hnc hcard m T hm hT
      hmcard hPreg hTreg
    exact hNbound ρ hρ hρD hρ1 n hn hn' q hq P m T
      ⟨hP, hbox, hsep, hnc, hm, hT⟩ hcard hmcard hPreg hTreg
  · obtain ⟨e, he, h⟩ :=
      Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpInputs.uniform_epsilon_raw_incidence hκ
    refine ⟨e / 2, half_pos he, rawIncidenceBound_iff.mpr ?_⟩
    exact (rawIncidenceBound_iff.mp
      (h s d (by linarith) (by linarith) (by linarith) hd.le)).mono (by linarith)

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SharpSoft
