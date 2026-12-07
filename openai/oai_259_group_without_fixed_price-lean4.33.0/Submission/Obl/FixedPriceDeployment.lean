import Mathlib
import ChallengeDeps
import Submission.Obl.DeploymentSmallComplete
import Submission.Obl.DeploymentCompression
import Submission.Obl.DeploymentSubdivision
import Submission.Obl.DeploymentIteration
import Submission.Obl.DeploymentProjection
import Submission.Obl.FixedPriceDeployment.Finish

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

open MeasureTheory
open Submission.Lib.DeploymentCore
open Submission.Obl.FixedPriceDeployment

theorem Submission.FixedPriceDeployment : ∀ (J : Subgroup (FreeGroup (Fin 100))) (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : (FreeGroup (Fin 100)) →* Γ) (t : Γ) (L H B : Subgroup Γ), L = ι.range → H = J.map ι → B = Subgroup.closure (Set.insert t (H : Set Γ)) → Group.FG Γ → Infinite H → L ⊓ B = H → Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) = ⊤ → (∀ l : List Γ, 2 ≤ l.length → (∀ z ∈ l, z ∉ H ∧ (z ∈ L ∨ z ∈ B)) → List.IsChain (fun x y : Γ => (x ∈ L ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ L)) l → l.prod ∉ L ∧ l.prod ∉ B) → ∀ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (μ : MeasureTheory.Measure X) (_ : MeasureTheory.IsProbabilityMeasure μ) (_ : MulAction Γ X), FixedPrice.IsPMPAction Γ μ → FixedPrice.IsEssentiallyFree Γ μ → ∀ δ : ENNReal, δ = (⨅ (E : FixedPrice.Graphing μ) (_ : (∀ (i : ℕ) (x : X), x ∈ (E i).dom → ∃ a : FreeGroup (Fin 100), ι a • x = (E i).toFun x) ∧ Filter.Eventually (fun x : X => ∀ a : FreeGroup (Fin 100), Relation.EqvGen (fun y z : X => (∃ h : J, ι h • y = z) ∨ FixedPrice.Graphing.Step E y z) x (ι a • x)) (MeasureTheory.ae μ)), FixedPrice.Graphing.cost E) → 1 + δ ≤ FixedPrice.actionCost Γ μ := by
  intro J Γ gΓ cΓ ι t L H B hL hH hB hFG hInfinite hinter hclosure hnormal
  intro X mX bX μ pμ aΓ hPMP hfree δ hδ
  letI : Group Γ := gΓ
  letI : Countable Γ := cΓ
  letI : MeasurableSpace X := mX
  letI : StandardBorelSpace X := bX
  letI : IsProbabilityMeasure μ := pμ
  letI : MulAction Γ X := aΓ
  letI : Infinite H := hInfinite
  unfold FixedPrice.actionCost
  refine le_iInf fun E => le_iInf fun hE => ?_
  by_cases htop : FixedPrice.Graphing.cost E = ⊤
  · simp [htop]
  apply deployment_bound_of_approximations
  intro ρ hρ
  have hρ' : 0 < (ρ : ENNReal) := by exact_mod_cast hρ
  obtain ⟨Z, mZ, bZ, ν, fν, m, D, V, P, R, RL, RB, RH, ψ, EA0, EB0, c,
    hsheets, hpb, hborel, henum, hEA0, hEB0, hjoin0, hEAfin, hEBfin, hcfin, hc, hbalance⟩ :=
    Submission.DeploymentSubdivision Γ gΓ cΓ L H B X mX bX μ pμ aΓ
      hPMP hfree hFG hclosure E (ρ : ENNReal) hE htop hρ' ENNReal.coe_ne_top
  letI : MeasurableSpace Z := mZ
  letI : StandardBorelSpace Z := bZ
  letI : IsFiniteMeasure ν := fν
  change Sheets (Γ := Γ) μ ν m D V P at hsheets
  change Pullbacks L H B P R RL RB RH at hpb
  have hsmall : SmallSets ν R :=
    Submission.DeploymentSmallComplete Z mZ bZ ν fν R ψ henum
  have hcomp : Compressor ν R :=
    Submission.DeploymentCompression Z mZ bZ ν fν R ψ henum hsmall
  obtain ⟨hHRL, hHRB, hRLR, hRBR⟩ := pullbacks_le hpb hinter
  refine ⟨c, hc, ?_⟩
  intro ε hε
  have hε' : 0 < (ε : ENNReal) := by exact_mod_cast hε
  obtain ⟨S, QA, QB, EA, EB, hst⟩ :=
    Submission.DeploymentIteration Z mZ bZ ν fν R ψ henum hcomp RL RB RH EA0 EB0
      (ε : ENNReal) hHRL hHRB hRLR hRBR hborel.2.1 hborel.2.2.1 hborel.2.2.2
      hEA0 hEB0 hjoin0 hEAfin hEBfin hε' ENNReal.coe_ne_top
  change Stages ν R RL RB RH EA0 EB0 (ε : ENNReal) S QA QB EA EB at hst
  have hlim := stages_limit ν hpb hsheets.2.2.2.2.2.2.1 hsheets.2.2.2.2.2.2.2
    hinter hnormal hst hsmall
  apply deployment_limit_bound hlim
  intro n
  rcases hst with ⟨hzero, hmonoS, hmonoA, hmonoB, hborelS, hinc, hgen, hcap, hbound⟩
  obtain ⟨F, hFedge, hFgen, hFcost⟩ :=
    Submission.DeploymentProjection Γ gΓ cΓ L H B X mX bX μ pμ aΓ hPMP hinter hnormal
      Z mZ bZ ν fν m D V P R RL RB RH hsheets hpb (S n) (QA n) (QB n) (EA n) (EB n)
      (hinc n).1 (hinc n).2.2.2.1 (hinc n).2.2.2.2
      (hgen n).1 (hgen n).2.1 (hgen n).2.2
  have hδF : δ ≤ FixedPrice.Graphing.cost F := by
    rw [hδ]
    exact relative_inf_le J ι L H hL hH μ F hFedge hFgen
  have hδAB : δ ≤ FixedPrice.Graphing.cost (EA n) + FixedPrice.Graphing.cost (EB n) :=
    (hδF.trans hFcost).trans le_self_add
  apply (ENNReal.add_le_add_iff_right (measure_ne_top ν Set.univ)).mp
  calc
    (1 + δ) + ν Set.univ ≤
        (1 + (FixedPrice.Graphing.cost (EA n) + FixedPrice.Graphing.cost (EB n))) + ν Set.univ :=
      add_le_add (add_le_add le_rfl hδAB) le_rfl
    _ = (FixedPrice.Graphing.cost (EA n) + FixedPrice.Graphing.cost (EB n) + ν Set.univ) + 1 := by
      ac_rfl
    _ ≤ (FixedPrice.Graphing.cost EA0 + FixedPrice.Graphing.cost EB0 +
        IntegralSize ν (S n) + (ε : ENNReal)) + 1 := add_le_add (hbound n) le_rfl
    _ = (FixedPrice.Graphing.cost EA0 + FixedPrice.Graphing.cost EB0 + 1) +
        IntegralSize ν (S n) + (ε : ENNReal) := by ac_rfl
    _ = (c + ν Set.univ) + IntegralSize ν (S n) + (ε : ENNReal) := by rw [hbalance]
    _ = (c + IntegralSize ν (S n) + (ε : ENNReal)) + ν Set.univ := by ac_rfl
