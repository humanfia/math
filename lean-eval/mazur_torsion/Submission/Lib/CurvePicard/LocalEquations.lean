import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Continuous
namespace Submission.Lib.CurvePicard
open Filter Topology
namespace LocalEquations
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
/-- At each point, its chosen equation is valid throughout some neighborhood. -/
def equations (H : X → Subgroup A) : Subgroup (X → A) where
  carrier := {e | ∀ x, ∀ᶠ y in 𝓝 x, e y / e x ∈ H y}
  one_mem' x := Eventually.of_forall fun y => by simp
  mul_mem' {e f} he hf x := by
    filter_upwards [he x, hf x] with y hy hz
    simpa only [Pi.mul_apply, mul_div_mul_comm] using (H y).mul_mem hy hz
  inv_mem' {e} he x := by
    filter_upwards [he x] with y hy
    simpa only [Pi.inv_apply, inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_inv_rev, mul_comm,
      inv_inv] using (H y).inv_mem hy
/-- Systems admitting one global equation, up to a unit at each point. -/
def principal (H : X → Subgroup A) : Subgroup (equations H) where
  carrier := {e | ∃ c : A, ∀ x, e.val x / c ∈ H x}
  one_mem' := ⟨1, fun x => by simp⟩
  mul_mem' {e f} := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, fun x => ?_⟩
    simpa only [Subgroup.coe_mul, Pi.mul_apply, mul_div_mul_comm] using (H x).mul_mem (hc x) (hd x)
  inv_mem' {e} := by
    rintro ⟨c, hc⟩
    refine ⟨c⁻¹, fun x => ?_⟩
    simpa only [Subgroup.coe_inv, Pi.inv_apply, inv_div, div_inv_eq_mul, div_eq_mul_inv,
      mul_inv_rev, mul_comm, inv_inv] using (H x).inv_mem (hc x)
/-- Classes of local equations modulo globally principal systems. -/
abbrev Classes (H : X → Subgroup A) := equations H ⧸ principal H
variable {H : X → Subgroup A} {J : Y → Subgroup B} {L : Z → Subgroup C}
def pullEquations (f : X → Y) (hf : Continuous f) (g : B →* A)
    (hg : ∀ x, ∀ b ∈ J (f x), g b ∈ H x) : equations J →* equations H where
  toFun e := ⟨fun x => g (e.val (f x)), fun x => by
    filter_upwards [(hf.tendsto x).eventually (e.property (f x))] with y hy
    rw [← map_div]
    exact hg y _ hy⟩
  map_one' := Subtype.ext <| funext fun _ => g.map_one
  map_mul' e d := Subtype.ext <| funext fun _ => g.map_mul _ _
/-- Pull back both the neighborhoods and their equations. -/
def pull (f : X → Y) (hf : Continuous f) (g : B →* A)
    (hg : ∀ x, ∀ b ∈ J (f x), g b ∈ H x) : Classes J →* Classes H :=
  QuotientGroup.map _ _ (pullEquations f hf g hg) <| by
    rintro e ⟨c, hc⟩
    exact ⟨g c, fun x => (g.map_div _ _).symm ▸ hg x _ (hc (f x))⟩
theorem pull_id (x : Classes H) :
    pull id continuous_id (MonoidHom.id _) (fun _ _ h => h) x = x := by
  induction x using QuotientGroup.induction_on with
  | H e => rfl
theorem pull_comp (f : X → Y) (f' : Y → Z) (hf : Continuous f) (hf' : Continuous f')
    (g : B →* A) (g' : C →* B)
    (hg : ∀ x, ∀ b ∈ J (f x), g b ∈ H x)
    (hg' : ∀ y, ∀ c ∈ L (f' y), g' c ∈ J y) (x : Classes L) :
    pull f hf g hg (pull f' hf' g' hg' x) =
      pull (f' ∘ f) (hf'.comp hf) (g.comp g')
        (fun z c h => hg z _ (hg' _ c h)) x := by
  induction x using QuotientGroup.induction_on with
  | H e => rfl
end LocalEquations
end Submission.Lib.CurvePicard
