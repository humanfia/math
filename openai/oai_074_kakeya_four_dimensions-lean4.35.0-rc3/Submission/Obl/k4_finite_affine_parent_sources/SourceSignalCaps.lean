-- Adapted from o232 (k4_finite_positive_prepared_models), session branches merged: x0891 1eea2098, x0807 96b53fe0, x0812 ed32fd12, x0923 e804508c; namespace and module path renamed to k4_finite_affine_parent_sources.
import Submission.Obl.k4_finite_affine_parent_sources.SignalUpgrade.FiniteSignalCapBudget
import Submission.Obl.k4_finite_affine_parent_sources.EStages
import Submission.Obl.k4_finite_affine_parent_sources.PaletteNumerics

namespace Submission.Obl.k4_finite_affine_parent_sources

open MeasureTheory Set MvPolynomial

noncomputable section

/-- The generic cap upgrade uses exactly the model's original point coordinates. -/
theorem signalUpgrade_point_eq_exS {α : Type} (b : α → Fin 6 → ℝ) (p : α × ℝ) :
    SignalUpgrade.candidatePoint b p = exS b p.1 p.2 := rfl

/-- The generic base mesh is the model's exact original base bin. -/
theorem signalUpgrade_baseMesh_eq_zS {α : Type} (b : α → Fin 6 → ℝ)
    (N r : ℝ) (p : α × ℝ) :
    Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
        (fun i : Fin 3 => exS b p.1 p.2 i.castSucc) = zS b N r p := by
  change Submission.Lib.K4AffineMeshCaps.baseMesh (N ^ (-r))
      (fun i : Fin 3 => SignalUpgrade.candidatePoint b p i.castSucc) = _
  rw [SignalUpgrade.candidate_base_mesh_eq]
  rfl

/-- The full generic cell caps are the literal frozen `EH2` fields. -/
theorem signalUpgrade_fullCellCaps_iff_eh2 {α : Type} [MeasurableSpace α]
    (d S : ℝ) (st : EStage α) (R : ℝ) :
    SignalUpgrade.FullCellCaps st.N st.K d S R st.μ st.π
        (SignalUpgrade.candidatePoint st.b) st.P (fun p => st.b p.1 3) ↔
      EH2 d S st R := by
  simp only [SignalUpgrade.FullCellCaps, EH2, signalUpgrade_point_eq_exS,
    signalUpgrade_baseMesh_eq_zS]

/-- Reserve the native signal range and input power before all stage data.
The output is both Boolean cap alternatives at the prescribed model budget,
with the original prior, incidence law, polynomial and palette. -/
theorem finite_native_stage_caps_upgrade (R θ : ℝ) (hR : 1 < R) (hθ : 0 < θ) :
    ∃ T η N₀ : ℝ, R < T ∧ 1 < T ∧ 0 < η ∧ η ≤ 1 ∧ 2 ≤ N₀ ∧
      ∀ {α : Type} [MeasurableSpace α] (st : EStage α) (input d S : ℝ),
        N₀ ≤ st.N → 1 ≤ input → input ≤ st.N ^ η → 0 ≤ d → d ≤ 1 →
        st.K = st.N ^ θ →
        IsProbabilityMeasure st.ν → IsProbabilityMeasure st.π → Measurable st.b →
        st.P.totalDegree ≤ 2 →
        st.μ ≤ ENNReal.ofReal input • (st.ν.prod volume) →
        st.μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 →
        (∀ᵐ l ∂st.ν, |st.b l 0| + |st.b l 1| + |st.b l 3| + |st.b l 4| ≤ input) →
        (∀ᵐ p ∂st.μ, ∀ t ∈ Icc (0 : ℝ) 1,
          |eval (exS st.b p.1 t) st.P| ≤ input ∧
          |eval (exS st.b p.1 t) (pderiv (3 : Fin 4) st.P)| ≤ input ∧
          |eval (exS st.b p.1 t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) st.P))| ≤ input) →
        SignalUpgrade.NativeCellCaps st.N input d S T st.μ st.π
          (SignalUpgrade.candidatePoint st.b) st.P (fun p => st.b p.1 3) →
        EH2 d S st R := by
  obtain ⟨T, η, N₀, hRT, hT, hη, hη1, hN₀, hcap⟩ :=
    SignalUpgrade.finite_candidate_caps_upgrade_with_budget.{0} R θ hR hθ
  refine ⟨T, η, N₀, hRT, hT, hη, hη1, hN₀, ?_⟩
  intro α _ st input d S hN hinput hinputN hd hd1 hK hν hπ hb hP hdom hsupp hbase hupper hnative
  letI : IsProbabilityMeasure st.ν := hν
  letI : IsProbabilityMeasure st.π := hπ
  have hupper' : ∀ᵐ p ∂st.μ, ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (SignalUpgrade.candidatePoint st.b (p.1, t)) st.P| ≤ input ∧
      |eval (SignalUpgrade.candidatePoint st.b (p.1, t)) (pderiv (3 : Fin 4) st.P)| ≤ input ∧
      |eval (SignalUpgrade.candidatePoint st.b (p.1, t))
        (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) st.P))| ≤ input := by
    simpa only [signalUpgrade_point_eq_exS] using hupper
  apply (signalUpgrade_fullCellCaps_iff_eh2 d S st R).mp
  simpa only [hK] using
    hcap st.N input d S hN hinput hinputN hd hd1 α st.ν st.μ st.π st.b hb st.P hP
      hdom hsupp hbase hupper' hnative

/-- The input power is explicit, so a previously fixed geometric exponent
can be compared directly with it when choosing the source schedule. -/
theorem finite_native_stage_caps_upgrade_fixed_power (R θ : ℝ) (hR : 1 < R) (hθ : 0 < θ) :
    ∃ T N₀ : ℝ, R < T ∧ 1 < T ∧ 2 ≤ N₀ ∧
      ∀ {α : Type} [MeasurableSpace α] (st : EStage α) (input d S : ℝ),
        N₀ ≤ st.N → 1 ≤ input → input ≤ st.N ^ (min 1 (θ / 4)) → 0 ≤ d → d ≤ 1 →
        st.K = st.N ^ θ →
        IsProbabilityMeasure st.ν → IsProbabilityMeasure st.π → Measurable st.b →
        st.P.totalDegree ≤ 2 →
        st.μ ≤ ENNReal.ofReal input • (st.ν.prod volume) →
        st.μ (univ ×ˢ Icc (0 : ℝ) 1)ᶜ = 0 →
        (∀ᵐ l ∂st.ν, |st.b l 0| + |st.b l 1| + |st.b l 3| + |st.b l 4| ≤ input) →
        (∀ᵐ p ∂st.μ, ∀ t ∈ Icc (0 : ℝ) 1,
          |eval (exS st.b p.1 t) st.P| ≤ input ∧
          |eval (exS st.b p.1 t) (pderiv (3 : Fin 4) st.P)| ≤ input ∧
          |eval (exS st.b p.1 t) (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) st.P))| ≤ input) →
        SignalUpgrade.NativeCellCaps st.N input d S T st.μ st.π
          (SignalUpgrade.candidatePoint st.b) st.P (fun p => st.b p.1 3) →
        EH2 d S st R := by
  obtain ⟨T, N₁, hRT, hT, hN₁, hcap⟩ :=
    SignalUpgrade.finite_candidate_caps_upgrade.{0} R hR
  obtain ⟨N₂, hN₂, hbudget⟩ := explicit_quadratic_cap_budget θ hθ
  refine ⟨T, max N₁ N₂, hRT, hT, hN₁.trans (le_max_left _ _), ?_⟩
  intro α _ st input d S hN hinput hinputN hd hd1 hK hν hπ hb hP hdom hsupp hbase hupper hnative
  letI : IsProbabilityMeasure st.ν := hν
  letI : IsProbabilityMeasure st.π := hπ
  obtain ⟨hinput_le_N, hcost⟩ :=
    hbudget st.N input ((le_max_right _ _).trans hN) hinput hinputN
  have hN0 : 0 ≤ st.N := by linarith [hN₁, (le_max_left N₁ N₂).trans hN]
  have hupper' : ∀ᵐ p ∂st.μ, ∀ t ∈ Icc (0 : ℝ) 1,
      |eval (SignalUpgrade.candidatePoint st.b (p.1, t)) st.P| ≤ input ∧
      |eval (SignalUpgrade.candidatePoint st.b (p.1, t)) (pderiv (3 : Fin 4) st.P)| ≤ input ∧
      |eval (SignalUpgrade.candidatePoint st.b (p.1, t))
        (pderiv (3 : Fin 4) (pderiv (3 : Fin 4) st.P))| ≤ input := by
    simpa only [signalUpgrade_point_eq_exS] using hupper
  have hfull := hcap st.N input d S ((le_max_left _ _).trans hN) hinput hinput_le_N hd hd1
    α st.ν st.μ st.π st.b hb st.P hP hdom hsupp hbase hupper' hnative
  apply (signalUpgrade_fullCellCaps_iff_eh2 d S st R).mp
  apply SignalUpgrade.fullCellCaps_mono_budget hN0 _ hfull
  simpa only [hK] using hcost

end

end Submission.Obl.k4_finite_affine_parent_sources
