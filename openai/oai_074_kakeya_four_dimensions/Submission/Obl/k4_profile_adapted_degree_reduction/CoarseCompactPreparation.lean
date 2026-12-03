import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseQueryPruning
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalQueryCensus

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4ObservedSourceShares

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- Real coarse-query shares/densities give a joint census for every
current original atlas chart. The compact omissions are one measurable
world exception of arbitrarily small TOTAL original mass. -/
theorem AtlasData.Valid.coarse_compact_preparation
    [∀ w, IsFiniteMeasure (originalLaw ν E w)]
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hHm : ∀ w, MeasurableSet (H w)) (hωcap : ∀ w, ω w ≤ 1)
    (depth : ℝ) (g : Fin W → Ob → ENNReal) (hg : ∀ w, Measurable (g w))
    (hmap : ∀ w, (originalLaw ν E w).map (obs (B w) (δ Nk depth)) =
      (volume.prod Measure.count).withDensity (g w))
    {θ β ceiling loss : ENNReal} (hθ0 : θ ≠ 0) (hθt : θ ≠ ⊤)
    (hβ0 : β ≠ 0) (hβt : β ≠ ⊤) (hloss : loss ≠ 0) :
    let S := fun a => d.F₂ a ∩ H (γ (d.Χ a))
    let O := fun w => obs (B w) (δ Nk depth)
    let good := fun a => goodObservations (originalLaw ν E (γ (d.Χ a)))
      (O (γ (d.Χ a))) (S a) (g (γ (d.Χ a))) θ β ceiling
    let Query := fun a => NativeObservation.transform (d.frameOf T j a) ∘ O (γ (d.Χ a))
    ∃ bad : Fin W → Set Ev, ∃ K : Fin d.C₂ → Set CompactGridCensus.Observation,
      (∀ w, MeasurableSet (bad w)) ∧
      (∑ w,ENNReal.ofReal (ω w)*originalLaw ν E w (bad w)) ≤ loss ∧
      ∀ a, IsCompact (K a) ∧
        (∀ p ∈ S a, O (γ (d.Χ a)) p ∈ good a → p ∉ bad (γ (d.Χ a)) → Query a p ∈ K a) ∧
        ∃ meshMax : ℝ, 0 < meshMax ∧ ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
          ∃ cells : Finset CompactGridCensus.Code,
            (↑cells : Set CompactGridCensus.Code) = CompactGridCensus.code mesh '' K a ∧
            ((θ*β)*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹*|Matrix.det (d.Q₂ a)|))*
              ENNReal.ofReal ((cells.card : ℝ)*mesh^3) ≤
                2*originalLaw ν E (γ (d.Χ a)) (S a) := by
  classical
  dsimp only
  let μ := originalLaw ν E
  let world a := γ (d.Χ a)
  let S a := d.F₂ a ∩ H (world a)
  let O w := obs (B w) (δ Nk depth)
  let good a := goodObservations (μ (world a)) (O (world a)) (S a) (g (world a)) θ β ceiling
  let Query a := NativeObservation.transform (d.frameOf T j a) ∘ O (world a)
  let denom : ENNReal := (d.C₂ : ENNReal)+1
  let ε := loss/denom
  have hden0 : denom ≠ 0 := by positivity
  have hdent : denom ≠ ⊤ := by finiteness
  have hε : ε ≠ 0 := by simp only [ε,ne_eq,ENNReal.div_eq_zero_iff]; tauto
  have hSm a : MeasurableSet (S a) := by
    convert hd.selectedEvents_measurable (fun _ => True) hHm a using 1
    ext p
    simp only [S,world,AtlasData.selectedEvents,mem_inter_iff,mem_ofPred_eq,true_and]
  have hC a : MeasurableSet (good a) :=
    measurableSet_goodObservations (μ (world a)) (O (world a)) (S a) (hSm a) _ (hg _) θ β ceiling
  have hQ a : Measurable (Query a) :=
    (NativeObservation.continuous_transform _).measurable.comp
      (Submission.Lib.K4AngularCharge.measurable_gobs _ _)
  have hq a : (d.frameOf T j a).q ≠ 0 := by dsimp [AtlasData.frameOf]; positivity
  have hD a : IsUnit (d.frameOf T j a).D.det :=
    isUnit_iff_ne_zero.mpr (hd.2.2.2.2.2.2.2.2.1 a).2.1.1
  have hdata a := OriginalQueryCensus.exists_compact_census (μ (world a)) (O (world a))
    (Submission.Lib.K4AngularCharge.measurable_gobs _ _) (S a) (hSm a) (g (world a)) (hg _) (hmap _)
    (d.frameOf T j a) (hq a) (hD a) (ceiling := ceiling) hθ0 hθt hβ0 hβt hε
  choose K hKC hK hLoss meshMax hmax hgrid using hdata
  let Omitted a := (S a ∩ (O (world a)) ⁻¹' good a) \ (Query a) ⁻¹' K a
  have hOm a : MeasurableSet (Omitted a) :=
    ((hSm a).inter ((hC a).preimage (Submission.Lib.K4AngularCharge.measurable_gobs _ _))).diff
      ((hK a).measurableSet.preimage (hQ a))
  let bad := worldOmission world Omitted
  have hweight a : ENNReal.ofReal (ω (world a)) ≤ 1 := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (hωcap (world a))
  have hbudget : (∑ a,ENNReal.ofReal (ω (world a))*μ (world a) (Omitted a)) ≤ loss := by
    calc
      _ ≤ ∑ _a : Fin d.C₂, ε := Finset.sum_le_sum (fun a _ =>
        (mul_le_mul' (hweight a) (hLoss a)).trans_eq (one_mul _))
      _ = (d.C₂ : ENNReal)*ε := by simp
      _ ≤ denom*ε := mul_le_mul' (by dsimp [denom]; exact le_add_right le_rfl) le_rfl
      _ = loss := by dsimp only [ε]; exact ENNReal.mul_div_cancel hden0 hdent
  refine ⟨bad,K,worldOmission_measurable world Omitted hOm,
    (worldOmission_mass μ (fun w => ENNReal.ofReal (ω w)) world Omitted).trans hbudget,?_⟩
  intro a
  refine ⟨hK a,?_,meshMax a,hmax a,?_⟩
  · intro p hp hgood hnot
    by_contra hn
    exact hnot ⟨a,rfl,⟨hp,hgood⟩,hn⟩
  · intro mesh hm hsmall
    obtain ⟨cells,hcells,hcount⟩ := hgrid a mesh hm hsmall
    refine ⟨cells,hcells,?_⟩
    simpa only [AtlasData.frameOf,abs_of_pos (by positivity : 0 < ((2 : ℝ)^T d.i)⁻¹)] using hcount

end
end Submission.Obl.k4_profile_adapted_degree_reduction
