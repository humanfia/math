import Submission.Lib.CurvePicard.Cartier
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace OpenPicard
open AlgebraicGeometry CategoryTheory Filter Topology
open Submission.Lib.CurvePicard Picard
noncomputable section
universe u
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
theorem regular_of_pull {a : Families X} {y : Y}
    (ha : pullFamilies j a ∈ regularAt Y y) : a ∈ regularAt X (j y) := by
  obtain ⟨U, hy, s, hs⟩ := ha
  let V := j ''ᵁ U
  have hV : j ⁻¹ᵁ V = U := j.preimage_image_eq U
  let t := unitRes hV.le s
  let v := Units.map (inv (j.app V)).hom.toMonoidHom t
  refine ⟨V, Set.mem_image_of_mem j hy, v, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  apply Units.ext
  apply (ConcreteCategory.bijective_of_isIso (j.stalkMap z)).injective
  change j.stalkMap z (a (j z)).val = j.stalkMap z (X.presheaf.germ V (j z) _ v.val)
  erw [j.germ_stalkMap_apply V z (Set.mem_image_of_mem j hz) v.val]
  have hv : j.app V v.val = t.val :=
    congr($(IsIso.inv_hom_id (j.app V)) t.val)
  rw [hv]
  exact (congrArg Units.val (hs z hz)).trans
    (congrArg Units.val (unitGerm_res hV.le z (Set.mem_image_of_mem j hz : j z ∈ V) s)).symm
theorem extend_family (b : Families Y) : ∃ a : Families X, pullFamilies j a = b := by
  classical
  let v (z : Y) := Units.map (inv (j.stalkMap z)).hom.toMonoidHom (b z)
  have h (x : X) : ∃ a : (X.presheaf.stalk x)ˣ, ∀ (y : Y) (e : x = j y), e ▸ a = v y := by
    by_cases hx : x ∈ Set.range j
    · obtain ⟨z, rfl⟩ := hx
      refine ⟨v z, fun y e => ?_⟩
      obtain rfl := j.isOpenEmbedding.injective e
      rfl
    · exact ⟨1, fun y e => (hx ⟨y,e.symm⟩).elim⟩
  choose a ha using h
  refine ⟨a, funext fun y => Units.ext ?_⟩
  change j.stalkMap y (a (j y)).val = _
  have he : a (j y) = v y := ha (j y) y rfl
  rw [he]
  exact congr($(IsIso.inv_hom_id (j.stalkMap y)) (b y).val)
variable [IsIntegral X]
/-- A Cartier presentation of a line bundle trivialized on an open,
with every equation a unit at the points of that open. -/
theorem exists_supported_equations (L : Picard.Group X) (hL : pull j L = 1) :
    ∃ D : LocalEquations.equations (fun x : X => (rationalUnit x).range),
      QuotientGroup.mk D = Cartier.ofPicard X L ∧ ∀ z : Y, D.val (j z) ∈ (rationalUnit (j z)).range := by
  induction L using QuotientGroup.induction_on with
  | H e =>
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp hL
    obtain ⟨a, ha⟩ := extend_family j b
    let z := Cartier.genericValue X a
    let D₀ : LocalEquations.equations (fun x : X => (rationalUnit x).range) := LocalEquations.pullEquations (H := fun x : X => (rationalUnit x).range) (J := regularAt X) id continuous_id (Cartier.genericValue X)
      (fun x _ hr => ⟨_, (Cartier.genericValue_eq (x := x) hr).symm⟩) e
    let c : LocalEquations.equations (fun x : X => (rationalUnit x).range) :=
      ⟨fun _ => z, fun x => .of_forall fun y => by simp⟩
    have hc : QuotientGroup.mk (s := LocalEquations.principal (fun x : X => (rationalUnit x).range)) c = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨z, fun x => by change z / z ∈ _; simp⟩
    refine ⟨D₀ / c, ?_, fun y => ?_⟩
    · change (QuotientGroup.mk D₀ : Cartier.ClassGroup X) / (QuotientGroup.mk c : Cartier.ClassGroup X) = QuotientGroup.mk D₀
      rw [hc, div_one]
    · have h : pullFamilies j (e.val (j y) / a) ∈ regularAt Y y := by
        rw [map_div, ha]
        exact hb y
      change Cartier.genericValue X (e.val (j y)) / z ∈ _
      rw [show z = Cartier.genericValue X a from rfl, ← map_div]
      exact ⟨_, (Cartier.genericValue_eq (regular_of_pull j h)).symm⟩
end
end OpenPicard
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
