import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.RegularFamilies
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace FrameDescent
open AlgebraicGeometry CategoryTheory TopologicalSpace Filter Topology
open Submission.Lib.CurvePicard Picard RegularFamilies
noncomputable section
universe u
variable {X Y : Scheme.{u}}
abbrev Frames (X : Scheme.{u}) := X → Families X
def CoherentOn (W : X.Opens) (e : Frames X) : Prop :=
  ∀ x ∈ W, ∀ᶠ y in 𝓝 x, e y / e x ∈ regularAt X y
/-- A fixed change of stalk frames identifies two systems on an open. -/
def Identifies (W : X.Opens) (e f : Frames X) (d : Families X) : Prop :=
  ∀ x ∈ W, e x / f x / d ∈ regularAt X x
theorem Identifies.refl (W : X.Opens) (e : Frames X) : Identifies W e e 1 := by
  intro x _; simp
theorem Identifies.trans {W : X.Opens} {e f g : Frames X} {a b : Families X}
    (h : Identifies W e f a) (k : Identifies W f g b) : Identifies W e g (a * b) := by
  intro x hx
  convert (regularAt X x).mul_mem (h x hx) (k x hx) using 1
  apply Additive.ofMul.injective
  simp
  abel
theorem Identifies.symm {W : X.Opens} {e f : Frames X} {a : Families X}
    (h : Identifies W e f a) : Identifies W f e a⁻¹ := by
  intro x hx
  convert (regularAt X x).inv_mem (h x hx) using 1
  apply Additive.ofMul.injective
  simp
  abel
variable (p : X ⟶ Y) (c : Y ⟶ X) (hc : c ≫ p = 𝟙 Y)
def normalized (d : Families X) : Families X := d / pullFamilies p (pullFamilies c d)
include hc in
theorem normalized_pull (d : Families X) : pullFamilies c (normalized p c d) = 1 := by
  rw [normalized, map_div, pull_comp, hc, pull_id, div_self']
/-- Normalize every local equation by the one at the marked point over its
base point. This subtracts the pullback of the restriction to the mark. -/
def normalize (e : Frames X) : Frames X :=
  fun x => e x / pullFamilies p (pullFamilies c (e (c (p x))))
include hc
theorem normalize_mark (e : Frames X) (y : Y) : pullFamilies c (normalize p c e (c y)) = 1 := by
  change pullFamilies c (e _ / _) = 1
  rw [map_div, pull_comp, show p (c y) = y from congr($(hc) y), hc, pull_id, div_self']
theorem CoherentOn.normalize {U : Y.Opens} {e : Frames X} (he : CoherentOn (p ⁻¹ᵁ U) e) :
    CoherentOn (p ⁻¹ᵁ U) (normalize p c e) := by
  intro x hx
  have hm : c (p x) ∈ p ⁻¹ᵁ U := by
    change p (c (p x)) ∈ U
    rwa [show p (c (p x)) = p x from congr($(hc) (p x))]
  filter_upwards [he x hx, ((c.continuous.comp p.continuous).tendsto x).eventually (he _ hm)] with y hy hz
  have h := Picard.regular_pull (p ≫ c) y _ hz
  simp only [map_div, ← pull_comp] at h
  convert (regularAt X y).div_mem hy h using 1
  dsimp only [FrameDescent.normalize]
  apply Additive.ofMul.injective
  simp
  abel
theorem Identifies.normalized {U : Y.Opens} {e f : Frames X} {d : Families X}
    (hd : Identifies (p ⁻¹ᵁ U) e f d) :
    Identifies (p ⁻¹ᵁ U) (normalize p c e) (normalize p c f) (normalized p c d) := by
  intro x hx
  have hm : c (p x) ∈ p ⁻¹ᵁ U := by
    change p (c (p x)) ∈ U
    rwa [show p (c (p x)) = p x from congr($(hc) (p x))]
  have h := Picard.regular_pull (p ≫ c) x _ (hd _ hm)
  simp only [map_div, ← pull_comp] at h
  convert (regularAt X x).div_mem (hd x hx) h using 1
  dsimp only [normalize, FrameDescent.normalized]
  apply Additive.ofMul.injective
  simp
  abel
variable (hp : Mazur__abelian_hom_connected_finite_factor.IsoOnSections p)
include hp in
/-- Two identifications trivial at the mark coincide over the entire open. -/
theorem unique_change {U : Y.Opens} {e f : Frames X} {a b : Families X}
    (ha : Identifies (p ⁻¹ᵁ U) e f a) (hb : Identifies (p ⁻¹ᵁ U) e f b)
    (h₁ : pullFamilies c a = 1) (h₂ : pullFamilies c b = 1) :
    ∀ x ∈ p ⁻¹ᵁ U, a x = b x := by
  have h := eq_pull_mark p c hc hp (U := U) (a / b) fun x hx => by
    convert (regularAt X x).div_mem (hb x hx) (ha x hx) using 1
    apply Additive.ofMul.injective
    simp
  rw [map_div, h₁, h₂, div_self', map_one] at h
  exact fun x hx => div_eq_one.mp (h x hx)
omit hc in
private theorem regular_of_agree {U : X.Opens} {a b : Families X}
    (h : ∀ y ∈ U, a y = b y) (x : X) (hx : x ∈ U) (hb : b ∈ regularAt X x) :
    a ∈ regularAt X x := regular_of_eventuallyEq (Filter.mem_of_superset (U.isOpen.mem_nhds hx) h) hb
variable {ι : Type*} (U : ι → Y.Opens) (hU : ∀ y : Y, ∃ i, y ∈ U i)
include hc hp hU in
theorem glue_changes {e f : Frames X} (d : ι → Families X)
    (hd : ∀ i, Identifies (p ⁻¹ᵁ U i) e f (d i)) (hm : ∀ i, pullFamilies c (d i) = 1) :
    ∃ a : Families X, Identifies ⊤ e f a := by
  classical
  let idx (x : X) := (hU (p x)).choose
  have mem (x : X) : p x ∈ U (idx x) := (hU (p x)).choose_spec
  have agree (i j : ι) (x : X) (hi : p x ∈ U i) (hj : p x ∈ U j) : d i x = d j x :=
    unique_change p c hc hp (U := U i ⊓ U j) (e := e) (f := f)
      (fun y h => hd i y h.1) (fun y h => hd j y h.2) (hm i) (hm j) x ⟨hi,hj⟩
  let a : Families X := fun x => d (idx x) x
  refine ⟨a, fun x _ => regular_of_agree (U := p ⁻¹ᵁ U (idx x)) ?_ x (mem x) (hd (idx x) x (mem x))⟩
  intro y hy
  change _ / a y = _ / d (idx x) y
  rw [show a y = d (idx x) y from agree _ _ y (mem y) hy]
include hc hp hU in
/-- Glue compatible normalized local systems. Choose one chart over each
base point. On any fixed chart the cocycle gives a single change from the
chosen representatives to its own frames. -/
theorem glue_frames (e : ι → Frames X) (coh : ∀ i, CoherentOn (p ⁻¹ᵁ U i) (e i))
    (d : ι → ι → Families X)
    (hd : ∀ i j, Identifies (p ⁻¹ᵁ (U i ⊓ U j)) (e i) (e j) (d i j))
    (hm : ∀ i j, pullFamilies c (d i j) = 1) :
    ∃ E : LocalEquations.equations (regularAt X),
      ∀ i, ∃ a, Identifies (p ⁻¹ᵁ U i) (e i) E.val a := by
  classical
  let idx (x : X) := (hU (p x)).choose
  have mem (x : X) : p x ∈ U (idx x) := (hU (p x)).choose_spec
  have coc (i j k : ι) (x : X) (hi : p x ∈ U i) (hj : p x ∈ U j) (hk : p x ∈ U k) :
      d i j x * d j k x = d i k x := by
    let W := U i ⊓ U j ⊓ U k
    have a : Identifies (p ⁻¹ᵁ W) (e i) (e j) (d i j) := fun y h => hd i j y h.1
    have b : Identifies (p ⁻¹ᵁ W) (e j) (e k) (d j k) := fun y h => hd j k y ⟨h.1.2,h.2⟩
    exact unique_change p c hc hp (U := W) (a.trans b) (fun y h => hd i k y ⟨h.1.1,h.2⟩)
      (by rw [map_mul, hm, hm, one_mul]) (hm i k) x ⟨⟨hi,hj⟩,hk⟩
  let a (i : ι) : Families X := fun x => d i (idx x) x
  let v (i : ι) (x : X) := e i x / a i
  let E (x : X) := v (idx x) x
  have transition (i j : ι) (x : X) (hi : p x ∈ U i) (hj : p x ∈ U j) :
      v i x / v j x ∈ regularAt X x := by
    apply regular_of_agree (U := p ⁻¹ᵁ (U i ⊓ U j)) _ x ⟨hi,hj⟩ (hd i j x ⟨hi,hj⟩)
    intro z hz
    have h : d i j z * a j z = a i z := coc i j _ z hz.1 hz.2 (mem z)
    change (e i x z / a i z) / (e j x z / a j z) = (e i x z / e j x z) / d i j z
    rw [← h]
    apply Additive.ofMul.injective
    simp
    abel
  have loc (i : ι) (x : X) (hx : p x ∈ U i) : E x / v i x ∈ regularAt X x :=
    transition _ _ x (mem x) hx
  have reg (x : X) : ∀ᶠ y in 𝓝 x, E y / E x ∈ regularAt X y := by
    let i := idx x
    filter_upwards [(p ⁻¹ᵁ U i).isOpen.mem_nhds (mem x), coh i x (mem x)] with y hy h
    have b : v i y / E x ∈ regularAt X y := by
      simpa only [v, E, i, div_div_div_cancel_right] using h
    simpa using (regularAt X y).mul_mem (loc i y hy) b
  refine ⟨⟨E, reg⟩, fun i => ⟨a i, fun x hx => ?_⟩⟩
  have m := (regularAt X x).inv_mem (loc i x hx)
  convert m using 1
  dsimp only [v]
  apply Additive.ofMul.injective
  simp
  abel
end
end FrameDescent
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
