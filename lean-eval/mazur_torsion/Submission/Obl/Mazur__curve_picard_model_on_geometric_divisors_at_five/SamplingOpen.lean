import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.SamplingTransfer
import Submission.Lib.ClosedFiberImmersion
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace GeometricSampling
open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
variable {S : Scheme.{u}} {V : Over S}
theorem Samples.with_extra (h : Samples V) {ι : Type} [Fintype ι] (K : ι → Type u)
    [∀ i, Field (K i)] [∀ i, IsAlgClosed (K i)] (t : ∀ i, Spec (.of (K i)) ⟶ S)
    (U : ∀ i, (pullback V.hom (t i)).Opens) (non : ∀ i, (U i).1.Nonempty)
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ S) (O : (pullback V.hom s).Opens) (hn : O.1.Nonempty) :
    ∃ (B : Over S) (_ : IsFinite B.hom) (_ : Etale B.hom) (_ : Surjective B.hom) (v : B ⟶ V),
      (∀ i (b : Over.mk (t i) ⟶ B), fiberLift (b ≫ v) (IsLocalRing.closedPoint (K i)) ∈ U i) ∧
      (∀ b : Over.mk s ⟶ B, fiberLift (b ≫ v) (IsLocalRing.closedPoint k) ∈ O) := by
  let L : Option ι → Type u | none => k | some i => K i
  let fld : ∀ i, Field (L i) | none => ‹Field k› | some i => inferInstanceAs (Field (K i))
  let alg : ∀ i, IsAlgClosed (L i) | none => ‹IsAlgClosed k› | some i => inferInstanceAs (IsAlgClosed (K i))
  let r : ∀ i, Spec (.of (L i)) ⟶ S | none => s | some i => t i
  let W : ∀ i, (pullback V.hom (r i)).Opens | none => O | some i => U i
  obtain ⟨B,fin,et,sur,b,hb⟩ := h L r W (fun | none => hn | some i => non i)
  exact ⟨B,fin,et,sur,b,fun i => hb (some i),hb none⟩
variable {R : CommRingCat.{u}} [IsLocalRing R] {X Y : Over (Spec R)}
theorem top_of_geometric_closed (B : Over (Spec R)) [IsFinite B.hom] (U : B.left.Opens)
    {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ Spec R)
    (hs : s (IsLocalRing.closedPoint k) = IsLocalRing.closedPoint R)
    (h : ∀ b : Over.mk s ⟶ B, b.left (IsLocalRing.closedPoint k) ∈ U) : U = ⊤ := by
  apply Submission.Lib.ClosedFiberImmersion.opens_eq_top_of_closed_fiber B.hom
  intro x hx
  let p := pullback.snd B.hom s
  let j := pullback.fst B.hom s
  obtain ⟨y,hy,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := B.hom) (g := s) x
    (IsLocalRing.closedPoint k) (hx.trans hs.symm)
  have : DiscreteTopology ↥(pullback B.hom s) := isDiscrete_univ_iff.mp (by
    simpa only [Set.preimage_univ] using p.isDiscrete_preimage (isDiscrete_univ_iff.mpr (inferInstanceAs (DiscreteTopology (Spec (.of k))))))
  let q := pointOfClosedPoint p y (isClosed_singleton (x := y))
  have b : q ≫ j ≫ B.hom = s := by rw [pullback.condition,← Category.assoc,show q ≫ p = 𝟙 _ from pointOfClosedPoint_comp ..,Category.id_comp]
  have H := h (Over.homMk (q ≫ j) (by rw [Category.assoc]; exact b))
  change j (q (IsLocalRing.closedPoint k)) ∈ U at H
  rwa [show q (IsLocalRing.closedPoint k) = y from pointOfClosedPoint_apply ..,show j y = x from hy] at H
theorem Samples.open_subscheme (j : X ⟶ Y) [IsOpenImmersion j.left]
    (closed : IsLocalRing.closedPoint R ∈ Set.range X.hom) (h : Samples Y) : Samples X := by
  intro ι _ K _ _ t O non
  let f {T : Scheme.{u}} (s : T ⟶ Spec R) := ((Over.pullback s).map j).left
  have isOpen {T : Scheme.{u}} (s : T ⟶ Spec R) : IsOpenImmersion (f s) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (Submission.Lib.GroupHomExtension.base_change_square s j).flip
      (inferInstanceAs (IsOpenImmersion j.left))
  obtain ⟨k,_,_,s,hs⟩ := EtaleEquality.geometricPoint (Spec R) (IsLocalRing.closedPoint R)
  obtain ⟨x,hx⟩ := closed
  obtain ⟨y,hy,-⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.hom) (g := s) x (IsLocalRing.closedPoint k) (hx.trans (hs _).symm)
  obtain ⟨B,fin,et,sur,v,hv,hv₀⟩ := h.with_extra K t (fun i => f (t i) ''ᵁ O i)
    (fun i => (non i).image _) s (f s).opensRange ⟨_,y,rfl⟩
  have top : v.left ⁻¹ᵁ j.left.opensRange = ⊤ := top_of_geometric_closed B _ s (hs _) (fun b => by
    obtain ⟨z,hz⟩ := hv₀ b
    refine ⟨pullback.fst X.hom s z,?_⟩
    have w := congrArg (pullback.fst Y.hom s) hz
    change (f s ≫ pullback.fst Y.hom s) z = (fiberLift (b ≫ v) ≫ pullback.fst Y.hom s) _ at w
    rw [fiberLift_fst,show f s ≫ pullback.fst Y.hom s = pullback.fst X.hom s ≫ j.left from
      (Submission.Lib.GroupHomExtension.base_change_square s j).w] at w
    exact w)
  have inc : Set.range v.left ⊆ Set.range j.left := by rintro _ ⟨z,rfl⟩; exact (show z ∈ v.left ⁻¹ᵁ j.left.opensRange by rw [top]; trivial)
  let l := IsOpenImmersion.lift j.left v.left inc
  have e : l ≫ j.left = v.left := IsOpenImmersion.lift_fac ..
  let l' : B ⟶ X := Over.homMk l (by rw [← j.w,← Category.assoc,e,v.w])
  have ll : l' ≫ j = v := Over.OverMorphism.ext e
  refine ⟨B,fin,et,sur,l',fun i b => ?_⟩
  apply ((f (t i)).apply_mem_image_iff (U := O i)).mp
  change (fiberLift (b ≫ l') ≫ f (t i)) _ ∈ _
  rw [fiberLift_natural,Category.assoc,ll]
  exact hv i b
end
end GeometricSampling
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
