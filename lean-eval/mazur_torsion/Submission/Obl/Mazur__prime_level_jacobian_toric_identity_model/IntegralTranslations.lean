import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.ChartCoverage
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction.SmoothTrait
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.IntegralTranslations
open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five OpenChart
open Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.ToricReduction
noncomputable section
universe u
variable {S : Scheme.{u}} (G : (Over S)ᵒᵖ ⥤ GrpCat.{u})
abbrev base (S : Scheme.{u}) := Over.mk (𝟙 S)
def toBase (T : Over S) : T ⟶ base S := Over.homMk T.hom
def restriction (T : Over S) := (G.map (toBase T).op).hom
theorem restriction_map {V T : Over S} (f : V ⟶ T) (a : G.obj (op (base S))) :
    G.map f.op (restriction G T a) = restriction G V a := by
  change G.map f.op (G.map (toBase T).op a) = _
  rw [group_pull_comp,show f ≫ toBase T = toBase V from Over.OverMorphism.ext f.w]
  rfl
def sectionChart (H : OpenChart (underlying G)) (a : G.obj (op (base S))) : OpenChart (underlying G) :=
  translate G H (fun T ↦ restriction G T a) (fun f ↦ restriction_map G f a)
theorem sectionChart_value (H : OpenChart (underlying G)) (a : G.obj (op (base S))) {V : Over S}
    (f : V ⟶ H.space) :
    G.map f.op (sectionChart G H a).value = G.map f.op H.value * (restriction G V a)⁻¹ := by
  change G.map f.op (_ * (restriction G H.space a)⁻¹) = _
  rw [map_mul,map_inv,restriction_map]
theorem point_factors {F : (Over S)ᵒᵖ ⥤ Type u} (H : OpenChart F)
    {k : Type u} [Field k] {t : Spec (.of k) ⟶ S} {T : Over S} (f : Over.mk t ⟶ T) (a : F.obj (op T)) :
    f.left (closedPoint k) ∈ H.locus a ↔ ∃ g : Over.mk t ⟶ H.space, F.map g.op H.value = F.map f.op a := by
  rw [H.factors]
  constructor
  · rintro h _ ⟨z,rfl⟩
    exact (Subsingleton.elim (α := Spec (.of k)) z (closedPoint k)) ▸ h
  · exact fun h ↦ h ⟨_,rfl⟩
variable (R : Type u) [CommRing R] [IsLocalRing R]
abbrev residueMap := Spec.map (CommRingCat.ofHom (residue R))
abbrev residueBase := (Over.map (residueMap R)).obj (base (Spec (.of (ResidueField R))))
variable (G : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u}) (H : OpenChart (underlying G))
/-- A single irreducible family on the special fiber containing every geometric class. -/
structure Parameters (R : Type u) [CommRing R] [IsLocalRing R]
    (G : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u}) where
  space : Over (Spec (.of (ResidueField R)))
  ft : LocallyOfFiniteType space.hom
  irreducible : IrreducibleSpace space.left
  value : G.obj (op ((Over.map (residueMap R)).obj space))
  surj (E : Type u) [Field E] [IsAlgClosed E] (v : Spec (.of E) ⟶ (Spec (.of (ResidueField R)))) :
    Function.Surjective (fun x : Over.mk v ⟶ space ↦ G.map ((Over.map (residueMap R)).map x).op value)
variable [complete : IsAdicComplete (maximalIdeal R) R]
include complete in
theorem lift_chart_value (sm : Smooth H.space.hom) (x : (residueBase R) ⟶ H.space) :
    G.map x.op H.value ∈ (restriction G (residueBase R)).range := by
  obtain ⟨z,hz,eq⟩ := lift_smooth_residue_section R H.space.hom x.left (x.w.trans (Category.id_comp _))
  let g : base (Spec (.of R)) ⟶ H.space := Over.homMk z hz
  refine ⟨G.map g.op H.value,?_⟩
  change G.map (toBase (residueBase R)).op (G.map g.op H.value) = _
  rw [group_pull_comp]
  exact congrArg (fun j : (residueBase R) ⟶ H.space ↦ G.map j.op H.value)
    (Over.OverMorphism.ext (show (𝟙 (Spec (.of (ResidueField R))) ≫ (residueMap R)) ≫ z = x.left by rw [Category.id_comp,eq]))
variable [closed : IsAlgClosed (ResidueField R)] (P : Parameters R G)
include complete closed P in
/-- Every residue class lifts integrally. For a given class, intersect the
two nonempty open loci where the parameter and its translate enter the chart. -/
theorem reduction_surjective (sm : Smooth H.space.hom)
    (unitChart : ∃ x : (residueBase R) ⟶ H.space, G.map x.op H.value = 1) :
    Function.Surjective (restriction G (residueBase R)) := by
  let Z := P.space
  let a₀ := (Over.map (residueMap R)).map (toBase Z)
  let pull (a : G.obj (op (residueBase R))) := G.map a₀.op a
  let V (a : G.obj (op (residueBase R))) : Z.left.Opens := H.locus (T := (Over.map (residueMap R)).obj Z) (productAt G _ P.value (pull a))
  have eq (x : base (Spec (.of (ResidueField R))) ⟶ Z) (a : G.obj (op (residueBase R))) :
      G.map ((Over.map (residueMap R)).map x).op (productAt G _ P.value (pull a)) = G.map ((Over.map (residueMap R)).map x).op P.value * a := by
    change G.map _ (_ * G.map ((Over.map (residueMap R)).map (toBase Z)).op a) = _
    rw [map_mul,group_pull_comp,← (Over.map (residueMap R)).map_comp,show x ≫ toBase Z = 𝟙 _ from
      (Over.mkIdTerminal (X := (Spec (.of (ResidueField R))))).hom_ext _ _,(Over.map (residueMap R)).map_id]
    exact congrArg (_ * ·) congr($(G.map_id (op (residueBase R))) a)
  have mem (x : base (Spec (.of (ResidueField R))) ⟶ Z) (a : G.obj (op (residueBase R))) :
      x.left (closedPoint (ResidueField R)) ∈ V a ↔ ∃ y : (residueBase R) ⟶ H.space,
        G.map y.op H.value = G.map ((Over.map (residueMap R)).map x).op P.value * a := by
    exact (point_factors H ((Over.map (residueMap R)).map x) _).trans (by rw [← eq]; rfl)
  have non (a : G.obj (op (residueBase R))) : (V a).1.Nonempty := by
    obtain ⟨x,hx⟩ := P.surj (ResidueField R) (𝟙 _) a⁻¹
    dsimp only at hx
    obtain ⟨y,hy⟩ := unitChart
    exact ⟨_,(mem x a).mpr ⟨y,by rw [hx,inv_mul_cancel,hy]⟩⟩
  have : IrreducibleSpace Z.left := P.irreducible
  have : LocallyOfFiniteType Z.hom := P.ft
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  intro a
  have hne := nonempty_preirreducible_inter (V 1).isOpen (V a).isOpen (non 1) (non a)
  obtain ⟨z,⟨hz,hza⟩,hc⟩ := nonempty_inter_closedPoints hne ((V 1).isOpen.inter (V a).isOpen).isLocallyClosed
  let x : base (Spec (.of (ResidueField R))) ⟶ Z := Over.homMk (pointOfClosedPoint Z.hom z hc) (pointOfClosedPoint_comp ..)
  have hpoint : x.left (closedPoint (ResidueField R)) = z := pointOfClosedPoint_apply ..
  obtain ⟨y,hy⟩ := (mem x 1).mp (hpoint ▸ hz)
  obtain ⟨y',hy'⟩ := (mem x a).mp (hpoint ▸ hza)
  rw [mul_one] at hy
  have h₁ := hy ▸ lift_chart_value R G H sm y
  have h₂ := hy' ▸ lift_chart_value R G H sm y'
  exact ((restriction G (residueBase R)).range.mul_mem_cancel_left h₁).mp h₂
include complete closed P in
/-- Translates by integral sections cover every geometric class of the special fiber. -/
theorem geometric_cover (sm : Smooth H.space.hom)
    (unitChart : ∃ x : residueBase R ⟶ H.space, G.map x.op H.value = 1)
    (E : Type u) [Field E] [IsAlgClosed E] (v : Spec (.of E) ⟶ Spec (.of (ResidueField R)))
    (L : G.obj (op (Over.mk (v ≫ residueMap R)))) :
    ∃ Q : OpenChart (underlying G), Smooth Q.space.hom ∧
      ∃ f : Over.mk (v ≫ residueMap R) ⟶ Q.space, G.map f.op Q.value = L := by
  classical
  let i := Over.map (residueMap R)
  let Z := P.space
  let U (a : G.obj (op (base (Spec (.of R))))) : Z.left.Opens := (sectionChart G H a).locus (T := i.obj Z) P.value
  have hr := reduction_surjective R G H P sm unitChart
  have : LocallyOfFiniteType Z.hom := P.ft
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have cov (z : Z.left) : ∃ a, z ∈ U a := by
    by_contra! hz
    let V : Z.left.Opens := ⨆ a, U a
    have hne : (V : Set Z.left)ᶜ.Nonempty := ⟨z,by simpa [V,TopologicalSpace.Opens.mem_iSup] using hz⟩
    obtain ⟨z',hz',hc⟩ := nonempty_inter_closedPoints hne V.isOpen.isClosed_compl.isLocallyClosed
    let x : base (Spec (.of (ResidueField R))) ⟶ Z := Over.homMk (pointOfClosedPoint Z.hom z' hc) (pointOfClosedPoint_comp ..)
    let b := G.map (i.map x).op P.value
    obtain ⟨a,ha⟩ := hr b⁻¹
    obtain ⟨f,hf⟩ := unitChart
    have hf' : G.map f.op (sectionChart G H a).value = b := by
      rw [sectionChart_value,hf,ha,inv_inv,one_mul]
    have hu := (point_factors (sectionChart G H a) (i.map x) P.value).mpr ⟨f,hf'⟩
    have eq : x.left (closedPoint (ResidueField R)) = z' := pointOfClosedPoint_apply ..
    exact hz' <| (le_iSup U a : U a ≤ V) <| eq ▸ hu
  obtain ⟨x,hx⟩ := P.surj E v L
  obtain ⟨a,ha⟩ := cov (x.left (closedPoint E))
  let Q := sectionChart G H a
  obtain ⟨f,hf⟩ := (point_factors Q (i.map x) P.value).mp ha
  exact ⟨Q,sm,f,hf.trans hx⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.IntegralTranslations
