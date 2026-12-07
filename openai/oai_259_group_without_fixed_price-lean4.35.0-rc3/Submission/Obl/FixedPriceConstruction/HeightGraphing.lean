import Submission.Obl.FixedPriceConstruction.MarkerGraphing
import Submission.Obl.FixedPriceConstruction.Propagation

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory

variable {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
  {μ : Measure X}

def prependGraphing (φ : FixedPrice.PartialPMPBij μ) (E : FixedPrice.Graphing μ) :
    FixedPrice.Graphing μ
  | 0 => φ
  | n + 1 => E n

theorem prependGraphing_cost (φ : FixedPrice.PartialPMPBij μ) (E : FixedPrice.Graphing μ) :
    (prependGraphing φ E).cost = μ φ.dom + E.cost := by
  unfold FixedPrice.Graphing.cost
  rw [tsum_eq_zero_add' ENNReal.summable]
  rfl

theorem prependGraphing_rel (φ : FixedPrice.PartialPMPBij μ) (E : FixedPrice.Graphing μ)
    {x y : X} (h : E.Rel x y) : (prependGraphing φ E).Rel x y := by
  apply Relation.EqvGen.mono (r := E.Step) (p := (prependGraphing φ E).Step) ?_ x y h
  rintro x y ⟨i, hx, hxy⟩
  exact ⟨i + 1, hx, hxy⟩

/-- Adding the first 99 height-fiber a-edges to an everywhere B-generating graphing
generates the whole group. -/
theorem augment_height_graphing
    (hμ : FixedPrice.IsPMPAction Γ μ) (a : Γ) (u : Fin 100 → Γ) (B : Subgroup Γ)
    (hu0 : u 0 = 1)
    (hb : ∀ i : Fin 99, a⁻¹ * (u i.castSucc)⁻¹ * u i.succ ∈ B)
    (hw : u 99 * a ∈ B)
    (hgen : Subgroup.closure (Set.insert a (B : Set Γ)) = ⊤)
    (M : ℕ) [NeZero M] (height : X → ZMod M)
    (huheight : ∀ (i : Fin 100) (x : X),
      height (rightTranslate x (u i)) = height x + (i.val : ZMod M))
    (hD : MeasurableSet {x : X | (height x).val < 99})
    (E : FixedPrice.Graphing μ) (hsub : E.IsSubOrbit B)
    (hBA : B ≤ translationAvailable (Γ := Γ) E) :
    ∃ F : FixedPrice.Graphing μ, F.Generates Γ ∧
      F.cost = μ {x : X | (height x).val < 99} + E.cost := by
  let φ := partialTranslate hμ a⁻¹ {x : X | (height x).val < 99} hD
  let F := prependGraphing φ E
  have hEF {x y : X} (h : E.Rel x y) : F.Rel x y := prependGraphing_rel φ E h
  have hBF : B ≤ translationAvailable (Γ := Γ) F := by
    intro b hb x
    exact hEF (hBA hb x)
  have hinit (x : X) (hx : (height x).val < 99) :
      F.Rel x (rightTranslate x a) :=
    Relation.EqvGen.rel _ _ ⟨0, hx, rfl⟩
  have hprop := height_propagation a (u 99 * a) u
    (fun i : Fin 99 => a⁻¹ * (u i.castSucc)⁻¹ * u i.succ) hu0
    (fun i => by simp [mul_assoc]) rfl M height huheight F.Rel
    (Relation.EqvGen.is_equivalence F.Step)
    (fun i x => hBF (B.inv_mem (hb i)) x)
    (fun x => hBF (B.inv_mem hw) x) hinit
  have hai : a⁻¹ ∈ translationAvailable (Γ := Γ) F := hprop
  have ha : a ∈ translationAvailable (Γ := Γ) F := by
    simpa only [inv_inv] using (translationAvailable F).inv_mem hai
  have htop : (⊤ : Subgroup Γ) ≤ translationAvailable F := by
    rw [← hgen]
    exact (Subgroup.closure_le _).mpr (by rintro g (rfl | hg); exact ha; exact hBF hg)
  have hFsub : F.IsSubOrbit Γ := by
    intro n x hx
    cases n with
    | zero => exact ⟨a⁻¹, rfl⟩
    | succ n =>
      obtain ⟨b, hbx⟩ := hsub n x hx
      exact ⟨b, hbx⟩
  refine ⟨F, ⟨hFsub, Filter.Eventually.of_forall (fun x g => htop (Subgroup.mem_top g) x)⟩, ?_⟩
  exact prependGraphing_cost φ E

end Submission.Obl.FixedPriceConstruction
