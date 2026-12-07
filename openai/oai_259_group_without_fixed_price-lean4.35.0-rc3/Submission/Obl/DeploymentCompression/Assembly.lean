import Submission.Obl.DeploymentCompression.Deletion
import Submission.Obl.DeploymentCompression.Retained

set_option autoImplicit false

namespace Submission.Obl.DeploymentCompression

open MeasureTheory Set
open Submission.Lib.GraphingTools Submission.Lib.DeploymentCore
open scoped ENNReal

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
variable {S T Q : Setoid Z} {E F : FixedPrice.Graphing ν} {Y : Set Z}

/-- The exact indexed description of a graphing transported by a map. -/
def IsPush (f : Z → Z) (E F : FixedPrice.Graphing ν) : Prop :=
  ∀ x y, FixedPrice.Graphing.Step F x y ↔
    ∃ i z, z ∈ (E i).dom ∧ f z = x ∧ f ((E i).toFun z) = y

theorem push_edges (G : EdgeForest S Q E Y)
    (hEQ : ∀ i x, x ∈ (E i).dom → Q.r x ((E i).toFun x))
    (hpush : IsPush G.descent.root G.residual F) :
    ∀ i x, x ∈ (F i).dom → Q.r x ((F i).toFun x) := by
  intro i x hx
  obtain ⟨j, z, hz, hzx, hzy⟩ := (hpush _ _).mp ⟨i, hx, rfl⟩
  rw [← hzy, ← hzx]
  exact Q.trans (Q.symm (G.descent.root_rel z))
    (Q.trans (hEQ j z hz.1) (G.descent.root_rel ((E j).toFun z)))

theorem recover_relation (G : EdgeForest S Q E Y)
    (hST : S ≤ T) (hTQ : T ≤ Q)
    (hEQ : ∀ i x, x ∈ (E i).dom → Q.r x ((E i).toFun x))
    (hQ : Q = S ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step E))
    (hcomplete : ∀ x, ∃ y ∈ Y, T.r x y)
    (hpush : IsPush G.descent.root G.residual F) :
    Q = T ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step F) := by
  let J := T ⊔ Relation.EqvGen.setoid (FixedPrice.Graphing.Step F)
  have hTJ : T ≤ J := le_sup_left
  have hFJ : Relation.EqvGen.setoid (FixedPrice.Graphing.Step F) ≤ J := le_sup_right
  have hmap : Q ≤ Setoid.comap G.descent.root J := by
    apply le_trans (le_of_eq hQ)
    apply sup_le
    · intro x y hxy
      exact hTJ (hST (G.descent.root_class hxy))
    · apply Setoid.eqvGen_le
      intro x y hxy
      obtain ⟨i, hx, rfl⟩ := hxy
      by_cases hd : x ∈ G.deleted i
      · change J.r (G.descent.root x) (G.descent.root ((E i).toFun x))
        rw [G.root_deleted i hd]
      · apply hFJ
        apply Relation.EqvGen.rel
        exact (hpush _ _).mpr ⟨i, x, ⟨hx, hd⟩, rfl, rfl⟩
  apply le_antisymm
  · intro x x' hxx'
    obtain ⟨y, hy, hxy⟩ := hcomplete x
    obtain ⟨y', hy', hx'y'⟩ := hcomplete x'
    have hyy' : Q.r y y' := Q.trans (Q.symm (hTQ hxy)) (Q.trans hxx' (hTQ hx'y'))
    have hj : J.r y y' := by
      have h := hmap hyy'
      change J.r (G.descent.root y) (G.descent.root y') at h
      rwa [G.descent.root_eq_self hy, G.descent.root_eq_self hy'] at h
    exact J.trans (hTJ hxy) (J.trans hj (J.symm (hTJ hx'y')))
  · exact sup_le hTQ (Setoid.eqvGen_le fun x y h => by
      obtain ⟨i, hi, rfl⟩ := h
      exact push_edges G hEQ hpush i x hi)

namespace EdgeForest

variable [MeasurableEq Z] (G : EdgeForest S Q E Y)

theorem sat_origins : sat S G.origins = Yᶜ := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact fun hx => G.origins_outside hy ((G.descent.invariant hxy).mp hx)
  · exact G.complete x

theorem origins_measure (A : FixedPrice.Graphing ν)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    (hfinite : ∀ x ∉ Y, {y | S.r x y}.Finite) :
    ν G.origins = ∫⁻ x in Yᶜ, classMass S.r x ∂ν := by
  rw [← G.sat_origins]
  exact (integral_sat_transversal A S hA G.measurable_origins G.transversal
    (fun x hx => hfinite x (G.origins_outside hx))).symm

theorem cost_mass_balance (A : FixedPrice.Graphing ν)
    (hA : ∀ x y, FixedPrice.Graphing.Step A x y ↔ S.r x y)
    (hYm : MeasurableSet Y) (hfinite : ∀ x ∉ Y, {y | S.r x y}.Finite) :
    FixedPrice.Graphing.cost G.residual + kappa ν S.r =
      FixedPrice.Graphing.cost E + ∫⁻ x in Y, classMass S.r x ∂ν := by
  have hm : (∫⁻ x in Y, classMass S.r x ∂ν) + ν G.origins = kappa ν S.r := by
    rw [G.origins_measure A hA hfinite]
    exact lintegral_add_compl _ hYm
  rw [← hm, ← G.cost_residual_add]
  ac_rfl

end EdgeForest

end Submission.Obl.DeploymentCompression
