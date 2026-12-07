import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.InvariantFrames
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace DeckAction
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard FrameDescent RegularFamilies
universe u
noncomputable section
variable {X Y : Scheme.{u}} {q : Y ⟶ X} {G : Type*} [Group G] (A : DeckAction q G)
/-- Invariant regular units on an inverse image are pulled back from base units. -/
def DescendsUnits : Prop :=
  ∀ (U : X.Opens) (d : Families Y) (_ : ∀ y ∈ q ⁻¹ᵁ U, d ∈ regularAt Y y)
    (_ : ∀ g y, y ∈ q ⁻¹ᵁ U → d y = pullFamilies (A.hom g) d y),
    ∃ b : Families X, (∀ x ∈ U, b ∈ regularAt X x) ∧
      ∀ y ∈ q ⁻¹ᵁ U, pullFamilies q b y = d y
variable (D : ActionFrames A.hom) (units : A.DescendsUnits)
include units in
theorem InvariantFrame.ratio {U V : X.Opens} (F : A.InvariantFrame D U) (H : A.InvariantFrame D V) :
    ∃ b : Families X, (∀ x ∈ U ⊓ V, b ∈ regularAt X x) ∧
      ∀ y ∈ q ⁻¹ᵁ (U ⊓ V), pullFamilies q b y = F.frame y / H.frame y := by
  apply units (U ⊓ V) (F.frame / H.frame)
  · intro y hy
    convert (regularAt Y y).div_mem (H.regular y hy.2) (F.regular y hy.1) using 1
    apply Additive.ofMul.injective
    simp
  · intro g y hy
    change F.frame y / H.frame y = _
    rw [F.fixed g y hy.1, H.fixed g y hy.2, mul_div_mul_left_eq_div, map_div]
    rfl
variable (inj : ∀ y : Y, Function.Injective (q.stalkMap y).hom) [Surjective q]
include units inj in
theorem descend_of_frames (U : X → X.Opens) (hU : ∀ x, x ∈ U x)
    (F : ∀ x, A.InvariantFrame D (U x)) :
    ∃ L : Picard.Group X, Picard.pull q L = QuotientGroup.mk D.equations := by
  classical
  choose b reg hb using fun i j => (F i).ratio A D units (F j)
  have ratio (i j k : X) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) :
      b i k x / b j k x = b i j x := by
    obtain ⟨y,rfl⟩ := q.surjective x
    apply Units.ext
    apply inj y
    change (pullFamilies q (b i k / b j k) y).val = (pullFamilies q (b i j) y).val
    apply congrArg Units.val
    rw [map_div]
    change pullFamilies q (b i k) y / pullFamilies q (b j k) y = _
    rw [hb i k y ⟨hi,hk⟩, hb j k y ⟨hj,hk⟩, hb i j y ⟨hi,hj⟩, div_div_div_cancel_right]
  let e : Frames X := fun i z => b i z z
  have coh (x : X) : ∀ᶠ y in 𝓝 x, e y / e x ∈ regularAt X y := by
    filter_upwards [(U x).isOpen.mem_nhds (hU x)] with y hy
    apply regular_of_eventuallyEq (b := b y x) _ (reg y x y ⟨hU y, hy⟩)
    filter_upwards [(U y ⊓ U x).isOpen.mem_nhds ⟨hU y,hy⟩] with z hz
    exact ratio y x z z hz.1 hz.2 (hU z)
  let E : LocalEquations.equations (regularAt X) := ⟨e,coh⟩
  let v : Families Y := fun z => (F (q z)).frame z
  have hv : Identifies ⊤ D.equations.val (pullFrames q e) v := by
    intro y _
    apply regular_of_eventuallyEq _ ((F (q y)).regular y (hU (q y)))
    filter_upwards [(q ⁻¹ᵁ U (q y)).isOpen.mem_nhds (hU (q y))] with z hz
    have h : pullFrames q e y z = (F (q y)).frame z / (F (q z)).frame z :=
      hb (q y) (q z) z ⟨hz,hU (q z)⟩
    change D.equations.val y z / pullFrames q e y z / (F (q z)).frame z = _
    rw [h]
    apply Additive.ofMul.injective
    simp
    abel
  refine ⟨QuotientGroup.mk E, ?_⟩
  have hq : Represents (𝟙 Y) (pullFrames q e) (Picard.pull q (QuotientGroup.mk E)) := by
    apply Represents.pullFrames
    simpa only [Category.id_comp] using pull_represents q E
  exact ((identifies_iff_eq _ (mk_represents D.equations) hq).mp
    ⟨v, fun y _ => hv y trivial⟩).symm
include units inj in
theorem descend [Fintype G] {ι : Type*} [Fintype ι] {a b : ι → Γ(Y,⊤)} (split : A.SplitsDiagonal a b)
    (orbit : ∀ y z : Y, q y = q z → ∃ g, A.hom g y = z) [IsAffineHom q] (hopen : IsOpenMap q) :
    ∃ L : Picard.Group X, Picard.pull q L = QuotientGroup.mk D.equations := by
  classical
  choose U hU hF using A.exists_invariantFrame D split orbit hopen
  exact A.descend_of_frames D units inj U hU fun x => (hF x).some
end
end DeckAction
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
