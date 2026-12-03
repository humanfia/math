-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/AlignmentGeometry.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootReverseInformation
import Submission.Lib.BR3RootAlignment.AssignedEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.AssignedCellEntropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.TransverseEntropy
import Submission.Lib.BR3PacketCut.AlignmentEntropy

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

def rootGridIndex (q : (ℤ × ℤ) × (ℤ × ℤ)) : Fin 4 → ℤ :=
  ![q.1.1, q.1.2, q.2.1, q.2.2]

theorem rootGridIndex_injective : Function.Injective rootGridIndex := by
  intro q q' hq
  exact Prod.ext
    (Prod.ext (congrFun hq 0) (congrFun hq 1))
    (Prod.ext (congrFun hq 2) (congrFun hq 3))

theorem rootGridIndex_key (w : ℝ) (v x : E2) (k : Fin 4) :
    rootGridIndex (rootGridKey w v x) k = ⌊rootColumns v x k / w⌋ := by
  fin_cases k <;> rfl

theorem complexRealFrame_normal (r : ℂ) (hr : ‖r‖ = 1) (v : E2) (z : ℂ) :
    |(complexRealFrame r hr (v - planeComplex.symm z)) 1| =
      |((planeComplex v - z) * r).im| := by
  rw [← planeComplex_im, planeComplex_complexRealFrame, map_sub,
    planeComplex.apply_symm_apply, mul_comm]

end Cut

namespace PacketSystem

/-- Alignment from the actual source geometry on a biased full sample
law. Whole assigned fibers, physical normal strips, the predictor and
literal cap counts determine all four entropy inputs. The isotropic root
grid and reverse coarsening are constructed, including their finite
encodings. Only the two source entropy lower bounds from the score
comparison remain as entropy hypotheses. -/
theorem exists_alignment_geometry_precision {R Cstrip Cpredict h η : ℝ}
    (hR : 0 ≤ R) (hstrip : 0 < Cstrip) (hpredict : 0 ≤ Cpredict)
    (hh : 0 < h) (hη : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : PacketSystem, 0 < S.ε → S.ε < min ε₀ 1 →
      ∀ γ g e j l δ errT errTD errE : ℝ,
      γ < 1 → 0 ≤ j → j ≤ e → j ≤ S.HP / 2 →
      0 ≤ e - 2 * h - η → e - 2 * h - η ≤ S.HP / 2 → l ≤ e + h + η →
      (∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ),
        0 ≤ b → b ≤ a → a ≤ S.HP / 2 →
        ((activeRootCap S U z w b a).card : ℝ) ≤ (1 / S.ε) ^ (g - apWeight γ b a)) →
      ∀ {Ω D A : Type} [Fintype Ω] [Fintype D] [Fintype A] [DecidableEq A]
        [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
        [MeasurableSpace D] [MeasurableSingletonClass D]
        [MeasurableSpace A] [MeasurableSingletonClass A]
        (p : Ω → ℝ) (atom : Ω → Fin S.n) (oldD : Ω → D) (assign : Fin S.n → A)
        (whole retained : Finset (Fin S.n)) (assigned : A → Aperture)
        (rD zvD zxD : D → ℂ) (rE zvE zxE : A → ℂ) (predict : Ω → ℂ),
        (∀ ω, 0 ≤ p ω) → (∑ ω, p ω) = 1 → retained ⊆ whole →
        (∀ ω, 0 < p ω → atom ω ∈ retained ∧ S.co (atom ω) ≠ 0) →
        (∀ i ∈ retained,
          (g - ((1 + γ) * j + (1 - γ) * l) - errE) * S.ℓ ≤
            Real.log ((whole.filter (fun i' => assign i' = assign i)).card : ℝ)) →
        (Real.log (retained.card : ℝ) - (δ + errT) * S.ℓ ≤ entropy (tableMeasure p) atom) →
        ((g - (1 - γ) * e - 2 * δ - errTD) * S.ℓ ≤ conditional (tableMeasure p) atom oldD) →
        (∀ d, ‖rD d‖ = 1) → (∀ a, ‖rE a‖ = 1) →
        (∀ ω, 0 < p ω → ‖predict ω‖ = 1) →
        (∀ ω, 0 < p ω → ‖S.V (atom ω)‖ ≤ R ∧ ‖S.X (atom ω)‖ ≤ R) →
        (∀ ω, 0 < p ω → j ≤ (assigned (assign (atom ω))).b ∧
          (assigned (assign (atom ω))).b ≤ (assigned (assign (atom ω))).a) →
        (∀ ω, 0 < p ω →
          InRect (assigned (assign (atom ω))).U (assigned (assign (atom ω))).z
            (S.ε ^ (assigned (assign (atom ω))).b) (S.ε ^ (assigned (assign (atom ω))).a) (S.V (atom ω)) ∧
          InRect (assigned (assign (atom ω))).U (assigned (assign (atom ω))).w
            (S.ε ^ (assigned (assign (atom ω))).b) (S.ε ^ (assigned (assign (atom ω))).a) (S.X (atom ω))) →
        (∀ ω, 0 < p ω →
          |((planeComplex (S.V (atom ω)) - zvD (oldD ω)) * rD (oldD ω)).im| ≤ Cstrip * S.ε ^ e ∧
          |((planeComplex (S.V (atom ω)) - zvE (assign (atom ω))) * rE (assign (atom ω))).im| ≤ Cstrip * S.ε ^ e ∧
          |((planeComplex (S.X (atom ω)) - zxD (oldD ω)) * rD (oldD ω)).im| ≤ Cstrip * S.ε ^ e ∧
          |((planeComplex (S.X (atom ω)) - zxE (assign (atom ω))) * rE (assign (atom ω))).im| ≤ Cstrip * S.ε ^ e) →
        (∀ ω, 0 < p ω → S.ε ^ h ≤ |(rE (assign (atom ω)) / predict ω).im|) →
        (∀ ω, 0 < p ω → |(rD (oldD ω) / predict ω).im| ≤ Cpredict * S.ε ^ (4 * h)) →
        2 * γ * (e - j) ≤ Real.log ((whole.card : ℝ) / retained.card) / S.ℓ +
          3 * δ + errT + errE + errTD + 4 * h + 4 * η + (1 - γ) * (h + η) := by
  classical
  obtain ⟨ε₁, hε₁, hintersection⟩ := exists_predicted_transverse_entropy_precision hh hη hstrip hpredict
  obtain ⟨ε₂, hε₂, hreverse⟩ := exists_root_reverse_information_precision hR hstrip.le hη
  obtain ⟨ε₃, hε₃, hlistCost⟩ := Submission.Lib.BR3Transport.exists_precision_threshold
    (C := 4 * Real.log 9) hη
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), ?_⟩
  intro S hε hsmall γ g e j l δ errT errTD errE hγ hj hje hjHP he heHP hl hcounts
    Ω D A _ _ _ _ _ _ _ _ _ _ p atom oldD assign whole retained assigned rD zvD zxD rE zvE zxE
    predict hp hsum hsub hsupp hfloor hT hTD hrD hrE hnorm hdomain hshape hgeom hstrips hfar hclose
  have hsmall₁ : S.ε < min ε₁ 1 := lt_min
    ((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (hsmall.trans_le (min_le_right _ _))
  have hsmall₂ : S.ε < min ε₂ 1 := lt_min
    (((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)).trans_le (min_le_left _ _))
    (hsmall.trans_le (min_le_right _ _))
  have hsmall₃ : S.ε < min ε₃ 1 := lt_min
    (((hsmall.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
    (hsmall.trans_le (min_le_right _ _))
  have hε1 : S.ε < 1 := hsmall.trans_le (min_le_right _ _)
  have hell : 0 < S.ℓ := Real.log_pos (one_lt_one_div hε hε1)
  haveI : MeasureTheory.IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  let key (i : Fin S.n) := Cut.rootGridKey (S.ε ^ j) (S.V i) (S.X i)
  let cells : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := Finset.univ.image key
  let M := {q // q ∈ cells}
  letI : MeasurableSpace M := ⊤
  let cell (i : Fin S.n) : M := ⟨key i, Finset.mem_image_of_mem key (Finset.mem_univ _)⟩
  let index (q : M) := Cut.rootGridIndex q.val
  have hindexInj : Function.Injective index :=
    fun _ _ hh => Subtype.val_injective (Cut.rootGridIndex_injective hh)
  have hindex (ω : Ω) (k : Fin 4) : index (cell (atom ω)) k =
      ⌊Cut.rootColumns (S.V (atom ω)) (S.X (atom ω)) k / S.ε ^ j⌋ :=
    Cut.rootGridIndex_key _ _ _ _
  have hcell (i i' : Fin S.n) (hh : cell i = cell i') : key i = key i' :=
    congrArg Subtype.val hh
  have hTE := Submission.Lib.BR3RootAlignment.Cut.biased_assigned_entropy_of_whole_fibers p hp hsum atom assign whole retained
    hsub (fun ω hω => (hsupp ω hω).1) hfloor hT
  have hint := hintersection S hε hsmall₁ γ g e he heHP
    (fun U z w => hcounts U z w _ _ he (by rfl) heHP)
    p atom (fun ω => (oldD ω, assign (atom ω)))
    (fun q : D × A => rD q.1) (fun q => rE q.2)
    (fun q => zvD q.1) (fun q => zvE q.2) (fun q => zxD q.1) (fun q => zxE q.2)
    predict hp hsum (fun q => ⟨hrD _, hrE _⟩) hnorm (fun ω hω => (hsupp ω hω).2)
    hstrips hfar hclose
  let frame (d : D) := complexRealFrame (rD d) (hrD d)
  have hstripJ (ω : Ω) (hω : 0 < p ω) :
      |(frame (oldD ω) (S.V (atom ω) - planeComplex.symm (zvD (oldD ω)))) 1| ≤ Cstrip * S.ε ^ j ∧
      |(frame (oldD ω) (S.X (atom ω) - planeComplex.symm (zxD (oldD ω)))) 1| ≤ Cstrip * S.ε ^ j := by
    have hscale : S.ε ^ e ≤ S.ε ^ j := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hje
    dsimp only [frame]
    rw [Cut.complexRealFrame_normal, Cut.complexRealFrame_normal]
    exact ⟨(hstrips ω hω).1.trans (mul_le_mul_of_nonneg_left hscale hstrip.le),
      (hstrips ω hω).2.2.1.trans (mul_le_mul_of_nonneg_left hscale hstrip.le)⟩
  have hrev := hreverse S hε hsmall₂ γ g j hj
    (fun U z w => hcounts U z w 0 j (by norm_num) hj hjHP)
    p atom oldD cell frame (fun d => planeComplex.symm (zvD d))
    (fun d => planeComplex.symm (zxD d)) hp hsum
    (fun ω hω => (hsupp ω hω).2) hcell hdomain hstripJ
  have hlists := Cut.assigned_cell_entropy_of_root_caps p hp hsum atom assign cell S.V S.X
    assigned index hindexInj hε hε1.le hindex hshape hgeom
  have hcost : 4 * Real.log 9 ≤ η * S.ℓ :=
    (div_le_iff₀ hell).mp (hlistCost S.ε hε hsmall₃).le
  have hfiber : g - ((1 + γ) * j + (1 - γ) * l) -
      Real.log ((whole.card : ℝ) / retained.card) / S.ℓ - δ - (errT + errE) ≤
      conditional (tableMeasure p) atom (fun ω => assign (atom ω)) / S.ℓ := by
    apply (le_div_iff₀ hell).mpr
    have hid : (g - ((1 + γ) * j + (1 - γ) * l) -
        Real.log ((whole.card : ℝ) / retained.card) / S.ℓ - δ - (errT + errE)) * S.ℓ =
        (g - ((1 + γ) * j + (1 - γ) * l) - errE) * S.ℓ -
          Real.log ((whole.card : ℝ) / retained.card) - (δ + errT) * S.ℓ := by
      field_simp
      ring
    rwa [hid]
  have hinter : conditional (tableMeasure p) atom (fun ω => (oldD ω, assign (atom ω))) / S.ℓ ≤
      g - 2 * e + (4 * h + 2 * η) := by
    apply (div_le_iff₀ hell).mpr
    linarith
  have hupper : information (tableMeasure p) atom oldD (fun ω => cell (atom ω)) / S.ℓ ≤
      (1 - γ) * (e - j) + 2 * δ + (η + errTD) := by
    apply (div_le_iff₀ hell).mpr
    nlinarith
  have hlist : (conditional (tableMeasure p) (fun ω => cell (atom ω)) (fun ω => assign (atom ω)) +
      conditional (tableMeasure p) (fun ω => assign (atom ω))
        (fun ω => (atom ω, cell (atom ω)))) / S.ℓ ≤ η :=
    (div_le_iff₀ hell).mpr (hlists.trans hcost)
  have hfinal := Submission.Lib.BR3PacketCut.alignment_gap_of_entropy_bounds
    (tableMeasure p) atom oldD (fun ω => assign (atom ω)) (fun ω => cell (atom ω))
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    hell hγ hl hfiber hinter hupper hlist
  linarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
