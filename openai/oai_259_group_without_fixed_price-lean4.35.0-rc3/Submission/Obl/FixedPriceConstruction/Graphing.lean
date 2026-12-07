import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.BigOperators.Fin
import ChallengeDeps

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory Set

variable {Γ X : Type*} [Group Γ] [MeasurableSpace X] [MulAction Γ X]
variable {μ : Measure X}

/-- A translation in a p.m.p. action, bundled as a measurable equivalence. -/
def actionMeasurableEquiv (hμ : FixedPrice.IsPMPAction Γ μ) (g : Γ) : X ≃ᵐ X where
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  measurable_toFun := (hμ g).measurable
  measurable_invFun := (hμ g⁻¹).measurable

/-- Restrict one action translation to a measurable domain. -/
noncomputable def partialTranslate (hμ : FixedPrice.IsPMPAction Γ μ) (g : Γ)
    (s : Set X) (hs : MeasurableSet s) : FixedPrice.PartialPMPBij μ where
  dom := s
  cod := (g • ·) '' s
  toFun := (g • ·)
  invFun := (g⁻¹ • ·)
  measurableSet_dom := hs
  measurableSet_cod := (actionMeasurableEquiv hμ g).measurableSet_image.mpr hs
  measurable_invFun := (hμ g⁻¹).measurable
  mapsTo_toFun := mapsTo_image _ _
  mapsTo_invFun := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  invOn := ⟨fun x _ => inv_smul_smul g x, fun x _ => smul_inv_smul g x⟩
  measurePreserving := (hμ g).restrict_image_emb
    (actionMeasurableEquiv hμ g).measurableEmbedding s

/-- The empty partial identity pads a finite graphing. -/
def emptyPartial : FixedPrice.PartialPMPBij μ where
  dom := ∅
  cod := ∅
  toFun := id
  invFun := id
  measurableSet_dom := MeasurableSet.empty
  measurableSet_cod := MeasurableSet.empty
  measurable_invFun := measurable_id
  mapsTo_toFun := by simp [MapsTo]
  mapsTo_invFun := by simp [MapsTo]
  invOn := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  measurePreserving := by simpa using (MeasurePreserving.id (0 : Measure X))

/-- Pad a finite family of partial bijections with empty partial identities. -/
def finiteGraphing {N : ℕ} (E : Fin N → FixedPrice.PartialPMPBij μ) : FixedPrice.Graphing μ :=
  fun n => if h : n < N then E ⟨n, h⟩ else emptyPartial

@[simp] theorem finiteGraphing_apply {N : ℕ} (E : Fin N → FixedPrice.PartialPMPBij μ)
    (i : Fin N) : finiteGraphing E i = E i := by simp [finiteGraphing]

theorem finiteGraphing_step {N : ℕ} (E : Fin N → FixedPrice.PartialPMPBij μ)
    (i : Fin N) (x : X) (hx : x ∈ (E i).dom) :
    (finiteGraphing E).Rel x ((E i).toFun x) :=
  Relation.EqvGen.rel _ _ ⟨i, by simpa, by simp⟩

theorem finiteGraphing_cost {N : ℕ} (E : Fin N → FixedPrice.PartialPMPBij μ) :
    (finiteGraphing E).cost = ∑ i, μ (E i).dom := by
  unfold FixedPrice.Graphing.cost
  calc
    (∑' n, μ ((finiteGraphing E) n).dom) =
        ∑ n ∈ Finset.range N, μ ((finiteGraphing E) n).dom := by
      apply tsum_eq_sum
      intro n hn
      have h : ¬n < N := by simpa using hn
      simp [finiteGraphing, h, emptyPartial]
    _ = ∑ i : Fin N, μ ((finiteGraphing E) i).dom :=
      (Fin.sum_univ_eq_sum_range _ _).symm
    _ = _ := by simp

/-- Once every generator is available at every point, all orbit edges are available. -/
theorem graphing_generates_of_generators (E : FixedPrice.Graphing μ) (S : Set Γ)
    (hsub : E.IsSubOrbit Γ) (hS : Subgroup.closure S = ⊤)
    (hstep : ∀ g ∈ S, ∀ x, E.Rel x (g • x)) : E.Generates Γ := by
  refine ⟨hsub, Filter.Eventually.of_forall ?_⟩
  intro x g
  have hg : g ∈ Subgroup.closure S := hS.symm ▸ Subgroup.mem_top g
  have h : ∀ y, E.Rel y (g • y) := by
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hstep g hg
    | one =>
        intro y
        simpa only [one_smul, FixedPrice.Graphing.Rel] using (Relation.EqvGen.refl (r := E.Step) y)
    | mul g k hg hk ihg ihk =>
        intro y
        rw [mul_smul]
        exact Relation.EqvGen.trans _ _ _ (ihk y) (ihg (k • y))
    | inv g hg ih =>
        intro y
        have ht := Relation.EqvGen.symm _ _ (ih (g⁻¹ • y))
        simpa only [smul_inv_smul, FixedPrice.Graphing.Rel] using ht
  exact h x

/-- A conull property holds along almost every full orbit of a countable p.m.p. action. -/
theorem ae_forall_smul [Countable Γ] (hμ : FixedPrice.IsPMPAction Γ μ)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂μ, ∀ g : Γ, P (g • x) := by
  rw [ae_all_iff]
  intro g
  exact (hμ g).quasiMeasurePreserving.ae hP

end Submission.Obl.FixedPriceConstruction
