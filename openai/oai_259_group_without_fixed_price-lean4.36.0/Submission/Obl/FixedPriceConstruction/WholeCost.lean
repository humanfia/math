import Submission.Obl.FixedPriceConstruction.MarkerBound
import Submission.Obl.FixedPriceConstruction.HeightGraphing
import Mathlib.MeasureTheory.MeasurableSpace.Instances

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory

def initialHeights (M : ℕ) : Finset (ZMod M) :=
  Finset.univ.image (fun i : Fin 99 => (i.val : ZMod M))

theorem initialHeights_injective (M : ℕ) (hM : 99 ≤ M) :
    Function.Injective (fun i : Fin 99 => (i.val : ZMod M)) := by
  intro i j hij
  have hh := congrArg ZMod.val hij
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hM),
    ZMod.val_natCast_of_lt (j.isLt.trans_le hM)] at hh
  exact Fin.ext hh

theorem initialHeights_card (M : ℕ) (hM : 99 ≤ M) : (initialHeights M).card = 99 := by
  rw [initialHeights, Finset.card_image_of_injective _ (initialHeights_injective M hM)]
  simp

theorem mem_initialHeights (M : ℕ) [NeZero M] (hM : 99 ≤ M) (z : ZMod M) :
    z ∈ initialHeights M ↔ z.val < 99 := by
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hM)]
    exact i.isLt
  · intro hz
    exact Finset.mem_image.mpr ⟨⟨z.val, hz⟩, Finset.mem_univ _, ZMod.natCast_zmod_val z⟩

variable {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
  {μ : Measure X} [IsProbabilityMeasure μ]

/-- Proposition 2.4 for an action with a uniform finite height and a Bernoulli factor. -/
theorem whole_action_cost_le_height
    (hμ : FixedPrice.IsPMPAction Γ μ) (a : Γ) (u : Fin 100 → Γ) (B : Subgroup Γ)
    (hu0 : u 0 = 1)
    (hb : ∀ i : Fin 99, a⁻¹ * (u i.castSucc)⁻¹ * u i.succ ∈ B)
    (hw : u 99 * a ∈ B)
    (hgen : Subgroup.closure (Set.insert a (B : Set Γ)) = ⊤)
    (M : ℕ) (hM : 100 < M) (height : X → ZMod M) (hheight : Measurable height)
    (huheight : ∀ (i : Fin 100) (x : X),
      height (rightTranslate x (u i)) = height x + (i.val : ZMod M))
    (hfibers : ∀ s : Finset (ZMod M), μ {x : X | height x ∈ s} =
      ENNReal.ofReal ((s.card : ℝ) / (M : ℝ)))
    (t : Γ) (j : Fin 100 → Γ)
    (hB : B = Subgroup.closure (Set.insert t (Set.range j)))
    (ht : Function.Injective (fun n : ℤ => t ^ n)) (hcomm : ∀ i, Commute t (j i))
    (π : X → (Γ → unitInterval)) (hπ : Measurable π)
    (hmap : μ.map π = bernoulliMeasure Γ)
    (hshift : ∀ (g : Γ) (x : X) (h : Γ), π (g • x) h = π x (g⁻¹ * h)) :
    FixedPrice.actionCost Γ μ ≤ ENNReal.ofReal (1 + 99 / (M : ℝ)) := by
  letI : NeZero M := ⟨by omega⟩
  have h99M : 99 ≤ M := by omega
  have hset : {x : X | (height x).val < 99} =
      {x : X | height x ∈ initialHeights M} := by
    ext x
    exact (mem_initialHeights M h99M (height x)).symm
  have hD : MeasurableSet {x : X | (height x).val < 99} := by
    rw [hset]
    exact (initialHeights M).measurableSet.preimage hheight
  have hμD : μ {x : X | (height x).val < 99} = ENNReal.ofReal (99 / (M : ℝ)) := by
    rw [hset, hfibers, initialHeights_card M h99M]
    norm_num
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one]
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hεreal : 0 < (ε : ℝ) := hε
  let r : ℝ := min (1 / 2) ((ε : ℝ) / 100)
  have hr : 0 < r := lt_min (by norm_num) (div_pos hεreal (by norm_num))
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let p : unitInterval := ⟨r, hr.le, hr1⟩
  obtain ⟨C, hC, hμC, hcover⟩ := exists_factor_marker t ht π hπ hmap hshift p hr
  obtain ⟨E, hEsub, hEA, hEcost⟩ := exists_marker_graphing hμ t j B hB hcomm C hC hcover
  obtain ⟨F, hFgen, hFcost⟩ :=
    augment_height_graphing hμ a u B hu0 hb hw hgen M height huheight hD E hEsub hEA
  have hreal : 100 * r ≤ (ε : ℝ) := by
    have hh : r ≤ (ε : ℝ) / 100 := min_le_right _ _
    have hh' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mp hh
    linarith
  have hscale : (100 : ENNReal) * ENNReal.ofReal r ≤ ε := by
    have hh := ENNReal.ofReal_le_ofReal hreal
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] using hh
  have hbound : FixedPrice.actionCost Γ μ ≤ F.cost :=
    iInf_le_of_le F (iInf_le_of_le hFgen le_rfl)
  calc
    FixedPrice.actionCost Γ μ ≤ F.cost := hbound
    _ = (1 + ENNReal.ofReal (99 / (M : ℝ))) + 100 * ENNReal.ofReal r := by
      rw [hFcost, hμD, hEcost, hμC]
      change ENNReal.ofReal (99 / (M : ℝ)) + (1 + 100 * ENNReal.ofReal r) = _
      ac_rfl
    _ ≤ (1 + ENNReal.ofReal (99 / (M : ℝ))) + ε := add_le_add le_rfl hscale

end Submission.Obl.FixedPriceConstruction
