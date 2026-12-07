import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameRestriction
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace FrameDescent
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard
noncomputable section
universe u
variable {X Y Z : Scheme.{u}}
theorem Identifies.pull {U : X.Opens} {e f : Frames X} {d : Families X} (h : Identifies U e f d)
    (v : Z ⟶ X) : Identifies (v ⁻¹ᵁ U) (pullFrames v e) (pullFrames v f) (pullFamilies v d) := by
  intro z hz
  simpa only [pullFrames, MonoidHom.coe_mk, OneHom.coe_mk, map_div] using
    regular_pull v z _ (h (v z) hz)
def IsMarked (c : Y ⟶ X) (e : Frames X) : Prop := ∀ y, pullFamilies c (e (c y)) = 1
theorem IsMarked.normalize_eq {c : Y ⟶ X} {e : Frames X} (h : IsMarked c e) (p : X ⟶ Y) :
    normalize p c e = e := funext fun x => by simp [normalize, h (p x)]
theorem IsMarked.pull {c : Y ⟶ X} {e : Frames X} (h : IsMarked c e)
    (v : X ⟶ X) (w : Y ⟶ Y) (hw : c ≫ v = w ≫ c) : IsMarked c (pullFrames v e) := by
  intro y
  change pullFamilies c (pullFamilies v (e (v (c y)))) = 1
  rw [RegularFamilies.pull_comp, hw, ← RegularFamilies.pull_comp,
    show v (c y) = c (w y) from congr($(hw) y), h, map_one]
variable (p : X ⟶ Y) (c : Y ⟶ X) (hc : c ≫ p = 𝟙 _)
variable (hp : Mazur__abelian_hom_connected_finite_factor.IsoOnSections p)
include hc in
theorem exists_marked (L : Picard.Group X) (hL : Picard.pull c L = 1) :
    ∃ E : LocalEquations.equations (regularAt X), IsMarked c E.val ∧ QuotientGroup.mk E = L := by
  induction L using QuotientGroup.induction_on with | H A
  let h := (mk_represents A).normalize (p := p) (c := c) (p' := p) (c' := c) (j := 𝟙 Y)
    (by simp) (by simp)
  obtain ⟨E,he,hE⟩ := h
  rw [pullFrames_id] at he
  rw [hL, map_one, div_one] at hE
  exact ⟨E, he ▸ normalize_mark p c hc A.val, hE⟩
include hc hp in
theorem unique_marked_change {e f : Frames X} (he : IsMarked c e) (hf : IsMarked c f)
    (h : ∃ a, Identifies ⊤ e f a) :
    ∃! a, Identifies ⊤ e f a ∧ pullFamilies c a = 1 := by
  obtain ⟨a, ha⟩ := h
  have ha' : Identifies (p ⁻¹ᵁ ⊤) e f a := fun x _ => ha x trivial
  have hn := ha'.normalized p c hc
  rw [he.normalize_eq p, hf.normalize_eq p] at hn
  refine ⟨normalized p c a, ⟨fun x _ => hn x trivial, normalized_pull p c hc a⟩, ?_⟩
  rintro b ⟨hb, hm⟩
  exact funext fun x => unique_change p c hc hp (U := ⊤) (e := e) (f := f)
    (fun z _ => hb z trivial) hn hm (normalized_pull p c hc a) x trivial
/-- Right actions on the space act on sections by pullback on the left.
The changes of stalk frames in this identity give the semilinear action
on a marked bundle. -/
structure ActionFrames {G : Type*} [Group G] (σ : G → (X ⟶ X)) where
  equations : LocalEquations.equations (regularAt X)
  change : G → Families X
  identifies (g) : Identifies ⊤ equations.val (pullFrames (σ g) equations.val) (change g)
  one : change 1 = 1
  mul (g h) : change (g * h) = change g * pullFamilies (σ g) (change h)
include hc hp in
theorem exists_actionFrames {G : Type*} [Group G] (σ : G → (X ⟶ X)) (τ : G → (Y ⟶ Y))
    (s₁ : σ 1 = 𝟙 X) (sₘ : ∀ g h, σ (g * h) = σ g ≫ σ h)
    (cm : ∀ g, c ≫ σ g = τ g ≫ c) (L : Picard.Group X) (hL : Picard.pull c L = 1)
    (inv : ∀ g, Picard.pull (σ g) L = L) :
    ∃ A : ActionFrames σ, QuotientGroup.mk A.equations = L ∧ IsMarked c A.equations.val ∧
      ∀ g, pullFamilies c (A.change g) = 1 := by
  classical
  obtain ⟨E, hm, he⟩ := exists_marked p c hc L hL
  have changes (g) : ∃! a, Identifies ⊤ E.val (pullFrames (σ g) E.val) a ∧ pullFamilies c a = 1 := by
    apply unique_marked_change p c hc hp hm (hm.pull _ _ (cm g))
    have h₁ := mk_represents E
    have h₂ : Represents (𝟙 X) (pullFrames (σ g) E.val) (Picard.pull (σ g) (QuotientGroup.mk E)) := by
      apply Represents.pullFrames
      simpa only [Category.id_comp] using pull_represents (σ g) E
    obtain ⟨a, ha⟩ := (identifies_iff_eq _ h₁ h₂).mpr (by rw [he, inv])
    exact ⟨a, fun x _ => ha x ⟨x,rfl⟩⟩
  choose d hd using fun g => (changes g).exists
  refine ⟨⟨E, d, fun g => (hd g).1, ?_, ?_⟩, he, hm, fun g => (hd g).2⟩
  · apply (changes 1).unique (hd 1)
    rw [s₁, pullFrames_id, map_one]
    exact ⟨Identifies.refl _ _, rfl⟩
  · intro g k
    apply (changes (g * k)).unique (hd _)
    have z := ((hd k).1).pull (σ g)
    rw [pullFrames_comp, ← sₘ] at z
    refine ⟨(hd g).1.trans (fun x _ => z x trivial), ?_⟩
    rw [map_mul, (hd g).2, RegularFamilies.pull_comp, cm, ← RegularFamilies.pull_comp,
      (hd k).2, map_one, one_mul]
end
end FrameDescent
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
