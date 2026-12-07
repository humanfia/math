import Submission.Obl.FixedPriceConstruction.Imports
import Submission.Obl.FixedPriceConstruction.Alternating
import Submission.Obl.FixedPriceConstruction.Height
import Submission.Obl.FixedPriceConstruction.HeightAction
import Submission.Obl.FixedPriceConstruction.WholeCost

set_option linter.unusedVariables false

namespace Submission.Obl.FixedPriceConstruction

/-- Adding a generator after taking subgroup closure does not change the result. -/
theorem closure_insert_closure {Γ : Type*} [Group Γ] (t : Γ) (s : Set Γ) :
    Subgroup.closure (Set.insert t (Subgroup.closure s : Set Γ)) =
      Subgroup.closure (Set.insert t s) := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl | hx)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.closure_mono (Set.subset_insert _ _) hx
  · apply Subgroup.closure_mono
    rintro x (rfl | hx)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Subgroup.subset_closure hx)

end Submission.Obl.FixedPriceConstruction

open Submission.Obl.FixedPriceConstruction
open scoped Submission.Obl.FixedPriceConstruction

theorem Submission.FixedPriceConstruction : ∀ (u : Fin 100 → FreeGroup (Fin 100)), u = (fun i : Fin 100 => if i = 0 then 1 else FreeGroup.of i) → ∀ (J : Subgroup (FreeGroup (Fin 100))), J = Subgroup.closure (Set.range (Fin.lastCases (u 99 * FreeGroup.of 0) (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ))) → ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (ι : (FreeGroup (Fin 100)) →* Γ) (t : Γ) (L H B : Subgroup Γ), L = ι.range ∧ H = J.map ι ∧ B = Subgroup.closure (Set.insert t (H : Set Γ)) ∧ Group.FG Γ ∧ Function.Injective ι ∧ Infinite H ∧ L ⊓ B = H ∧ Subgroup.closure ((L : Set Γ) ∪ (B : Set Γ)) = ⊤ ∧ (∀ l : List Γ, 2 ≤ l.length → (∀ z ∈ l, z ∉ H ∧ (z ∈ L ∨ z ∈ B)) → List.IsChain (fun x y : Γ => (x ∈ L ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ L)) l → l.prod ∉ L ∧ l.prod ∉ B) ∧ ∃ (μ : MeasureTheory.Measure (Γ → unitInterval)) (_ : MeasureTheory.IsProbabilityMeasure μ) (_ : MulAction Γ (Γ → unitInterval)), μ = MeasureTheory.Measure.infinitePi (fun _ : Γ => (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) ∧ (∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) ∧ FixedPrice.IsPMPAction Γ μ ∧ FixedPrice.IsEssentiallyFree Γ μ ∧ (∀ ε : ℝ, 0 < ε → ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (ν : MeasureTheory.Measure Y) (_ : MeasureTheory.IsProbabilityMeasure ν) (_ : MulAction Γ Y), FixedPrice.IsPMPAction Γ ν ∧ FixedPrice.IsEssentiallyFree Γ ν ∧ FixedPrice.actionCost Γ ν < ENNReal.ofReal (1 + ε)) := by
  classical
  intro u hu J hJ
  refine ⟨Amalgam J, inferInstance, inferInstance, iota J, stableLetter J,
    leftFactor J, edgeGroup J, rightFactor J, rfl, rfl, rightFactor_eq_closure J,
    amalgam_fg J, iota_injective J, edgeGroup_infinite u hu J hJ,
    factor_intersection J, factors_generate J, alternating_prod_not_mem J, ?_⟩
  obtain ⟨μ, hμprob, μaction, hμ, hshift, hpmp, hfree⟩ := exists_bernoulli (Amalgam J)
  letI := hμprob
  letI := μaction
  refine ⟨μ, hμprob, μaction, hμ, hshift, hpmp, hfree, ?_⟩
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max (100 : ℝ) (99 / ε))
  have hM100real : (100 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hM100 : 100 < M := by exact_mod_cast hM100real
  have hMpos : (0 : ℝ) < M := (by norm_num : (0 : ℝ) < 100).trans hM100real
  have hMbound : 99 / ε < (M : ℝ) := (le_max_right _ _).trans_lt hM
  have hsmall : 99 / (M : ℝ) < ε := by
    apply (div_lt_iff₀ hMpos).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hMbound
  let χ : Amalgam J →* Multiplicative ℤ := extendHeight J ambientHeight
  letI : NeZero M := ⟨by omega⟩
  let ν := finiteHeightMeasure (Amalgam J) M
  have hνprob : MeasureTheory.IsProbabilityMeasure ν := finiteHeight_probability (Amalgam J) M
  let νaction := finiteHeightAction (Amalgam J) χ M
  letI := hνprob
  letI := νaction
  have hBorel : StandardBorelSpace ((Amalgam J → unitInterval) × ZMod M) := inferInstance
  have hmap : MeasureTheory.Measure.map
      (Prod.fst : ((Amalgam J → unitInterval) × ZMod M) → (Amalgam J → unitInterval)) ν =
      MeasureTheory.Measure.infinitePi
        (fun _ : Amalgam J => (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) :=
    (finiteHeight_fst_preserving (Amalgam J) M).map_eq
  have hshiftν (g : Amalgam J) (z : (Amalgam J → unitInterval) × ZMod M) (h : Amalgam J) :
      (g • z).1 h = z.1 (g⁻¹ * h) := rfl
  have hheight (g : Amalgam J) (z : (Amalgam J → unitInterval) × ZMod M) :
      (g • z).2 = z.2 - ((Multiplicative.toAdd (χ g) : ℤ) : ZMod M) := rfl
  have hfibers (s : Finset (ZMod M)) :
      ν {z : (Amalgam J → unitInterval) × ZMod M | z.2 ∈ s} =
        ENNReal.ofReal ((s.card : ℝ) / (M : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hMpos]
    simpa only [ENNReal.ofReal_natCast] using finiteHeight_fibers (Amalgam J) M s
  have hpmpν : FixedPrice.IsPMPAction (Amalgam J) ν := finiteHeight_pmp (Amalgam J) χ M
  have hfreeν : FixedPrice.IsEssentiallyFree (Amalgam J) ν := finiteHeight_free (Amalgam J) χ M
  let b : Fin 100 → Ambient := Fin.lastCases (u 99 * FreeGroup.of 0)
    (fun i : Fin 99 => (FreeGroup.of 0)⁻¹ * (u i.castSucc)⁻¹ * u i.succ)
  have hbJ (i : Fin 100) : b i ∈ J := by
    rw [hJ]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have hHgen : edgeGroup J = Subgroup.closure (Set.range (fun i => iota J (b i))) := by
    change J.map (iota J) = _
    rw [hJ, MonoidHom.map_closure, ← Set.range_comp']
  have hBgen : rightFactor J =
      Subgroup.closure (Set.insert (stableLetter J) (Set.range (fun i => iota J (b i)))) := by
    rw [rightFactor_eq_closure, hHgen]
    exact closure_insert_closure _ _
  have hmemB (x : Ambient) (hx : x ∈ J) : iota J x ∈ rightFactor J :=
    ⟨(⟨x, hx⟩, 1), rightInclusion_pair_one J ⟨x, hx⟩⟩
  have hu0 : iota J (u 0) = 1 := by simp [hu]
  have hb_image (i : Fin 99) :
      (iota J (FreeGroup.of 0))⁻¹ * (iota J (u i.castSucc))⁻¹ * iota J (u i.succ)
        ∈ rightFactor J := by
    simpa only [map_mul, map_inv] using hmemB _ (b_mem_subgroup u J hJ i)
  have hw_image : iota J (u 99) * iota J (FreeGroup.of 0) ∈ rightFactor J := by
    simpa only [map_mul] using hmemB _ (w_mem_subgroup u J hJ)
  have hχa : χ (iota J (FreeGroup.of 0)) = Multiplicative.ofAdd (1 : ℤ) := by
    exact (extendHeight_iota J ambientHeight (FreeGroup.of 0)).trans ambientHeight_a
  have hχu (i : Fin 100) : χ (iota J (u i)) = Multiplicative.ofAdd (i.val : ℤ) := by
    exact (extendHeight_iota J ambientHeight (u i)).trans (ambientHeight_u u hu i)
  have huheight (i : Fin 100) (z : (Amalgam J → unitInterval) × ZMod M) :
      (rightTranslate z (iota J (u i))).2 = z.2 + (i.val : ZMod M) := by
    simp [rightTranslate, hheight, hχu]
  have hcost : FixedPrice.actionCost (Amalgam J) ν ≤ ENNReal.ofReal (1 + 99 / (M : ℝ)) :=
    whole_action_cost_le_height hpmpν (iota J (FreeGroup.of 0))
      (fun i => iota J (u i)) (rightFactor J) hu0 hb_image hw_image
      (a_rightFactor_generate u hu J hJ) M hM100 Prod.snd measurable_snd huheight hfibers
      (stableLetter J) (fun i => iota J (b i)) hBgen (stableLetter_zpow_injective J)
      (fun i => stableLetter_commute J ⟨b i, hbJ i⟩) Prod.fst measurable_fst hmap hshiftν
  refine ⟨((Amalgam J → unitInterval) × ZMod M), inferInstance, hBorel, ν, hνprob,
    νaction, hpmpν, hfreeν, hcost.trans_lt ?_⟩
  apply (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 1 + ε)).mpr
  linarith
