import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.SemistablePicard.PicardExcision
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
open AlgebraicGeometry CategoryTheory Filter Topology
open Submission.Lib.CurvePicard Picard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open FrameDescent
noncomputable section
universe u
variable {X Y : Scheme.{u}} {U : X.Opens}
/-- Classes trivialized on each branch. -/
def relative {ι : Type*} {B : ι → Scheme.{u}} (b : ∀ i, B i ⟶ X) : Subgroup (Picard.Group X) :=
  ⨅ i, (Picard.pull (b i)).ker
theorem mem_relative {ι : Type*} {B : ι → Scheme.{u}} (b : ∀ i, B i ⟶ X) (L : Picard.Group X) :
    L ∈ relative b ↔ ∀ i, Picard.pull (b i) L = 1 := by simp only [relative,Subgroup.mem_iInf,MonoidHom.mem_ker]
variable {ι : Type*} {B : ι → Scheme.{u}} (b : ∀ i, B i ⟶ X) (U)
/-- Restriction from the complete curve to the chart, with its branch markings. -/
def res : relative b →* relative (fun i ↦ b i ∣_ U) :=
  ((pull U.ι).comp (relative b).subtype).codRestrict _ fun L ↦ by
    apply (mem_relative _ _).mpr
    intro i
    change pull (b i ∣_ U) (pull U.ι L.val) = 1
    rw [← pull_comp_apply,morphismRestrict_ι,pull_comp_apply,(mem_relative b _).mp L.prop i,map_one]
variable {b U}
/-- Extend a branch trivialization from its open to a family of stalk
units on the entire branch. Coherence is only needed over the chart. -/
private theorem branch_frame {B : Scheme.{u}} (b : B ⟶ X) (e : Frames X)
    {L : Picard.Group U.toScheme} (he : Represents U.ι e L) (h : pull (b ∣_ U) L = 1) :
    ∃ d : Families B, ∀ z, b z ∈ U → pullFamilies b (e (b z)) / d ∈ regularAt B z := by
  let A := b ⁻¹ᵁ U
  have H := he.pull (b ∣_ U)
  rw [morphismRestrict_ι,h] at H
  obtain ⟨E,hE,hclass⟩ := H.pullFrames
  obtain ⟨a,ha⟩ := (QuotientGroup.eq_one_iff _).mp hclass
  obtain ⟨d,hd⟩ := OpenPicard.extend_family A.ι a
  refine ⟨d,fun z hz ↦ ?_⟩
  let y : A.toScheme := ⟨z,hz⟩
  apply OpenPicard.regular_of_pull A.ι (y := y)
  rw [map_div,hd]
  have eq := congrFun hE y
  change E.val y = pullFamilies A.ι (pullFamilies b (e (b z))) at eq
  rw [← eq]
  exact ha y
private theorem regular_from_open {V : X.Opens} (a : Families X)
    {x : X} (hx : x ∈ V) (h : ∀ y ∈ V, a y = 1) : a ∈ regularAt X x := by
  apply RegularFamilies.regular_of_eventuallyEq _ (regularAt X x).one_mem
  filter_upwards [V.isOpen.mem_nhds hx] with y hy
  exact h y hy
/-- If the branch map is monic, a lift on an open set recovers the entire
preimage. This transports a gauge from the open back to the branch. -/
private theorem branch_agreement {B : Scheme.{u}} (b : B ⟶ X) [Mono b] (V : X.Opens)
    (v : V.toScheme ⟶ B) (fac : v ≫ b = V.ι) (d : Families B) (c : Families X)
    (hc : pullFamilies V.ι c = pullFamilies v d) :
    ∀ z, b z ∈ V → pullFamilies b c z = d z := by
  let A := b ⁻¹ᵁ V
  let t := b ∣_ V
  have ht : t ≫ v = A.ι := by
    rw [← cancel_mono b, Category.assoc, fac, morphismRestrict_ι]
  have eq : pullFamilies A.ι (pullFamilies b c) = pullFamilies A.ι d := by
    rw [RegularFamilies.pull_comp,← morphismRestrict_ι,← RegularFamilies.pull_comp,hc,
      RegularFamilies.pull_comp,ht]
  intro z hz
  let y : A.toScheme := ⟨z,hz⟩
  exact Units.map_injective (ConcreteCategory.bijective_of_isIso (A.ι.stalkMap y)).injective (congrFun eq y)
/-- An invertible class on the chart, trivial on the affine branches,
extends to a class trivial on the complete branches. The open boundary
neighborhoods may overlap inside the chart. -/
theorem res_surjective [∀ i, Mono (b i)] (N : Neighborhoods U b)
    (outside : ∀ i (z : B i), b i z ∉ U → b i z ∈ N.V i) : Function.Surjective (res (b := b) (U := U)) := by
  classical
  intro L
  obtain ⟨e,coh,he⟩ := exists_represents U.ι L.val
  have hU : U.ι.opensRange = U := Scheme.Opens.opensRange_ι _
  rw [hU] at coh
  choose d hd using fun i ↦ branch_frame (b i) e he ((mem_relative _ _).mp L.prop i)
  choose c hc using fun i ↦ OpenPicard.extend_family (N.V i).ι (pullFamilies (N.lift i) (d i))
  have onBoth (i) (x : X) (hV : x ∈ N.V i) (hu : x ∈ U) : e x / c i ∈ regularAt X x := by
    let z : (N.V i).toScheme := ⟨x,hV⟩
    have hx : b i (N.lift i z) = x := congrArg (fun f : (N.V i).toScheme ⟶ X ↦ f z) (N.fac i)
    have reg := regular_pull (N.lift i) z _ (hd i (N.lift i z) (hx.symm ▸ hu))
    rw [map_div,RegularFamilies.pull_comp,N.fac,hx,← hc] at reg
    exact OpenPicard.regular_of_pull (N.V i).ι (y := z) (by rw [map_div]; exact reg)
  let idx (x : X) (h : x ∉ U) := (N.cover x h).choose
  let F (x : X) := if hx : x ∈ U then e x else c (idx x hx)
  have onU (x : X) (hx : x ∈ U) : F x = e x := dite_eq_left hx
  have onV (i) (x : X) (hx : x ∉ U) (hV : x ∈ N.V i) : F x = c i := by
    change (if h : x ∈ U then _ else _) = _
    rw [dite_eq_right hx,N.unique (idx x hx) i hx (N.cover x hx).choose_spec hV]
  have frame : ∀ x, ∀ᶠ y in 𝓝 x, F y / F x ∈ regularAt X y := by
    intro x
    by_cases hx : x ∈ U
    · filter_upwards [U.isOpen.mem_nhds hx,coh x hx] with y hy h
      rwa [onU y hy,onU x hx]
    · obtain ⟨i,hi⟩ := N.cover x hx
      filter_upwards [(N.V i).isOpen.mem_nhds hi] with y hy
      rw [onV i x hx hi]
      by_cases h : y ∈ U
      · rw [onU y h]; exact onBoth i y hy h
      · simp [onV i y h hy]
  let E : FrameSections.Frames X := ⟨F,frame⟩
  have hB (i) : pull (b i) (QuotientGroup.mk E) = 1 := by
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨d i,fun z ↦ ?_⟩
    change pullFamilies (b i) (F (b i z)) / d i ∈ regularAt (B i) z
    by_cases h : b i z ∈ U
    · rw [onU _ h]; exact hd i z h
    · have hv := outside i z h
      rw [onV i _ h hv]
      apply regular_from_open _ (V := b i ⁻¹ᵁ N.V i) hv
      intro y hy
      exact div_eq_one.mpr (branch_agreement _ _ _ (N.fac i) _ _ (hc i) y hy)
  refine ⟨⟨QuotientGroup.mk E,(mem_relative _ _).mpr hB⟩,Subtype.ext ?_⟩
  obtain ⟨G,hG,hL⟩ := he
  change pull U.ι (QuotientGroup.mk E) = L.val
  rw [← hL]
  apply congrArg QuotientGroup.mk
  apply Subtype.ext
  rw [hG]
  exact funext fun y ↦ congrArg (pullFamilies U.ι) (onU y.val y.prop)
/-- Restriction identifies the two relative Picard groups when the affine
branch units extend across their compactifications. -/
def equivalence [∀ i, Mono (b i)] (N : Neighborhoods U b)
    (outside : ∀ i (z : B i), b i z ∉ U → b i z ∈ N.V i)
    (units : ∀ i, Function.Surjective (unitRes (le_top : b i ⁻¹ᵁ U ≤ ⊤))) :
    relative b ≃* relative (fun i ↦ b i ∣_ U) :=
  MulEquiv.ofBijective (res (b := b) (U := U)) ⟨(injective_iff_map_eq_one _).mpr (fun L h ↦
    Subtype.ext (eq_one N units _ (congrArg Subtype.val h) ((mem_relative _ _).mp L.prop))),res_surjective N outside⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.PicardExcision
