import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic.NormNum
import ChallengeDeps
import Submission.Obl.TransferLabelledGraphing
import Submission.Obl.TransferCylinderApproximation
import Submission.Obl.FixedPriceTransfer.BernoulliSampling
import Submission.Obl.FixedPriceTransfer.FiniteGeneration
set_option linter.unusedVariables false

/-!
# `Submission.FixedPriceTransfer`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FixedPriceTransfer`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FixedPriceTransfer/`
belong to this obligation.
-/

theorem Submission.FixedPriceTransfer : ∀ (u : Fin 100 → FreeGroup (Fin 100)), u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i) → ∀ (J : Subgroup (FreeGroup (Fin 100))), J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0) (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))) → ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : (FreeGroup (Fin 100)) →* Γ), Function.Injective ι → ∀ (μ : MeasureTheory.Measure (Γ → unitInterval)) (_ : MulAction Γ (Γ → unitInterval)), μ = MeasureTheory.Measure.infinitePi (fun _ : Γ => (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) → (∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) → ∀ (n : ℕ → ℕ) (σ : (k : ℕ) → (FreeGroup (Fin 100)) →* Equiv.Perm (Fin (n k))), (∀ k : ℕ, 0 < n k) → Filter.Tendsto n Filter.atTop Filter.atTop → (∀ g : FreeGroup (Fin 100), g ≠ 1 → Filter.Tendsto (fun k : ℕ => (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) / (n k : ℝ)) Filter.atTop (nhds (0 : ℝ))) → ∀ r : ℝ, (∀ (k : ℕ) (S : Finset (PresentedGroup (Set.range (fun v : Fin (n k) => (List.ofFn (fun i : Fin 100 => FreeGroup.of (σ k ((u i)⁻¹) v))).prod)))), Subgroup.closure (S : Set (PresentedGroup (Set.range (fun v : Fin (n k) => (List.ofFn (fun i : Fin 100 => FreeGroup.of (σ k ((u i)⁻¹) v))).prod)))) = ⊤ → r * (n k : ℝ) ≤ (S.card : ℝ)) → ∀ δ : ENNReal, δ = (⨅ (E : FixedPrice.Graphing μ) (_ : (∀ (i : ℕ) (x : (Γ → unitInterval)), x ∈ (E i).dom → ∃ a : FreeGroup (Fin 100), ι a • x = (E i).toFun x) ∧ Filter.Eventually (fun x : (Γ → unitInterval) => ∀ a : FreeGroup (Fin 100), Relation.EqvGen (fun y z : (Γ → unitInterval) => (∃ h : J, ι h • y = z) ∨ FixedPrice.Graphing.Step E y z) x (ι a • x)) (MeasureTheory.ae μ)), FixedPrice.Graphing.cost E) → ENNReal.ofReal r ≤ δ := by
  classical
  intro u hu J hJ Γ instG instC ι hι μ instAct hμ hshift n σ hn hnlim hfix r hr δ hδ
  rw [hδ]
  refine le_iInf fun E => le_iInf fun hE => ?_
  obtain ⟨hprob, hpmp, g₀, L₀, hL₀, hcost₀, hreach⟩ :=
    Submission.TransferLabelledGraphing Γ instG instC ι hι μ instAct hμ hshift
      J (FreeGroup.of 0) E hE.1 hE.2
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε hfinite
  have hhalf : 0 < (ε : ℝ) / 2 := half_pos (by exact_mod_cast hε)
  obtain ⟨m, g, L, P, F, hL, hP, hLF, hPF, hcost, hpath⟩ :=
    Submission.TransferCylinderApproximation Γ instG instC ι μ instAct hprob hshift hpmp
      J (FreeGroup.of 0) g₀ L₀ hL₀ hreach ((ε : ℝ) / 2) hhalf
  have hcostE : (∑ i : Fin m, μ (L i)) + μ Pᶜ ≤
      FixedPrice.Graphing.cost E + ENNReal.ofReal ((ε : ℝ) / 2) :=
    hcost.trans (add_le_add hcost₀ le_rfl)
  obtain ⟨k, ξ, hξ, hcount⟩ :=
    Submission.Obl.FixedPriceTransfer.bernoulliSampling Γ instG instC ι hι μ instAct hμ hshift
      n σ hn hnlim hfix m L P F hL hP hLF hPF ((ε : ℝ) / 2) hhalf
  obtain ⟨θ, hθone, hθmul, hθa, hθJ⟩ :=
    Submission.Obl.FixedPriceTransfer.modelCocycle_exists u hu J hJ (n k) (σ k)
  let rels : Set (FreeGroup (Fin (n k))) :=
    Set.range (fun v : Fin (n k) =>
      (List.ofFn (fun i : Fin 100 => FreeGroup.of (σ k ((u i)⁻¹) v))).prod)
  let d : Fin (n k) → PresentedGroup rels := PresentedGroup.of
  obtain ⟨S, hS, hcard⟩ :=
    Submission.Obl.FixedPriceTransfer.finite_generator_bound_of_group_paths
      (σ k) J (FreeGroup.of 0) d
      { toFun := θ, map_one := hθone, map_mul := hθmul }
      (PresentedGroup.closure_range_of rels) hθa hθJ
      (fun q x => ι (q⁻¹) • x) g L P hpath ξ hξ
  let N : ℕ := (∑ i : Fin m, Set.ncard {v : Fin (n k) | ξ v ∈ L i}) +
    Set.ncard {v : Fin (n k) | ξ v ∉ P}
  have hnreal : 0 < (n k : ℝ) := by exact_mod_cast hn k
  have hbound : r * (n k : ℝ) ≤ (N : ℝ) :=
    (hr k S hS).trans (by exact_mod_cast hcard)
  have hreal : r ≤ (N : ℝ) / (n k : ℝ) := (le_div_iff₀ hnreal).2 hbound
  have hENN : ENNReal.ofReal r ≤ (N : ENNReal) / (n k : ENNReal) := by
    simpa only [ENNReal.ofReal_div_of_pos hnreal, ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal hreal
  calc
    ENNReal.ofReal r ≤ (N : ENNReal) / (n k : ENNReal) := hENN
    _ ≤ (∑ i : Fin m, μ (L i)) + μ Pᶜ + ENNReal.ofReal ((ε : ℝ) / 2) := hcount
    _ ≤ (FixedPrice.Graphing.cost E + ENNReal.ofReal ((ε : ℝ) / 2)) +
        ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add hcostE le_rfl
    _ = FixedPrice.Graphing.cost E + (ε : ENNReal) := by
      rw [add_assoc, ← ENNReal.ofReal_add hhalf.le hhalf.le]
      simp
