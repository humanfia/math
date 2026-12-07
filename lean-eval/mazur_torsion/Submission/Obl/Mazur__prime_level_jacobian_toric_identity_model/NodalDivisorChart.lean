import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicardSheaf
import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.DivisorOpenChart
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalDivisorChart
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open Submission.Lib.CurvePicard
open Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
open NodalPicardFunctor HilbertChart FrameSections
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
abbrev full {S : Scheme.{u}} (C : Over S) : FiberCondition C := fun _ _ _ _ => ⊤
variable {R A T : Type u} [CommRing R] [CommRing A] [CommRing T] [Algebra R A] [Algebra R T]
    {C : Over (Spec (.of R))} [IsProper C.hom] [IsNoetherianRing R] [Algebra.FiniteType R A]
    {a : A} {n : ℕ} (W : AffineOpen C A) (P : PencilCover C.hom)
    (hu : (Polynomial.aeval (R := R) a).toRingHom.FormallyUnramified)
    (hf : (Polynomial.aeval (R := R) a).toRingHom.Flat)
    (c : Over.mk (𝟙 (Spec (.of R))) ⟶ C) (hm : W.AvoidsMark c)
local notation "H" => W.parameterSpace (n := n) P hu hf
local notation "ιH" => W.parameterInclusion (n := n) P hu hf
def markedPoint (p : Point R (powers a n) T) : classes c (full C) (affineTest R T) :=
  ⟨W.lineClass hu hf p, (mem_classes ..).mpr ⟨W.lineClass_at_mark c hu hf hm p,fun _ _ _ _ _ => trivial⟩⟩
def value : classes c (full C) H :=
  pull c (full C) ιH (markedPoint W hu hf c hm (universal (powers a n)))
theorem pull_comp {S : Scheme.{u}} {C : Over S} (c : Over.mk (𝟙 S) ⟶ C) (D : FiberCondition C)
    {T U V : Over S} (f : T ⟶ U) (g : U ⟶ V) (L : classes c D V) :
    pull c D f (pull c D g L) = pull c D (f ≫ g) L := by
  apply Subtype.ext
  change Picard.pull (C ◁ f).left (Picard.pull (C ◁ g).left L.val) = _
  rw [← Picard.pull_comp_apply, ← Over.comp_left, ← whiskerLeft_comp]
  rfl
theorem pull_value {f : affineTest R T ⟶ H} {p : Point R (powers a n) T}
    (h : f ≫ ιH = testMap (classify p)) :
    pull c (full C) f (value W P hu hf c hm) = markedPoint W hu hf c hm p := by
  rw [value, pull_comp, h]
  apply Subtype.ext
  change Picard.pull (C ◁ testMap (classify p)).left (W.lineClass hu hf (universal (powers a n))) = _
  rw [W.pull_lineClass, show (universal (powers a n)).map _ (classify p) = p from homEquiv.apply_symm_apply p]
  rfl
theorem affine_factors (L : classes c (full C) (affineTest R T)) :
    (∃ f : affineTest R T ⟶ H, pull c (full C) f (value W P hu hf c hm) = L) ↔
      ∃ p : Point R (powers a n) T, W.nonspecialOpen P hu hf p = ⊤ ∧ W.lineClass hu hf p = L.val := by
  constructor
  · rintro ⟨f,rfl⟩
    obtain ⟨p,he,hn⟩ := W.point_of_map P hu hf f
    exact ⟨p,hn,congrArg Subtype.val (pull_value W P hu hf c hm he).symm⟩
  · rintro ⟨p,hn,hp⟩
    obtain ⟨f,he⟩ := (W.lift_iff P hu hf p).mpr hn
    exact ⟨f,(pull_value W P hu hf c hm he).trans (Subtype.ext hp)⟩
theorem affine_injective :
    Function.Injective (fun f : affineTest R T ⟶ H => pull c (full C) f (value W P hu hf c hm)) := by
  intro f g he
  obtain ⟨p,hp,hn⟩ := W.point_of_map P hu hf f
  obtain ⟨q,hq,hn'⟩ := W.point_of_map P hu hf g
  dsimp only at he
  rw [pull_value W P hu hf c hm hp, pull_value W P hu hf c hm hq] at he
  have eq := W.ideal_injective (SectionIdeal.eq_of_lineClass _ _ (W.chart_generates P hu hf c hm p hn)
    (W.chart_generates P hu hf c hm q hn') (congrArg Subtype.val he))
  have : Mono ιH := (Over.forget _).mono_of_mono_map (by
    exact inferInstanceAs (Mono (W.nonspecialOpen P hu hf (universal (powers a n))).ι))
  apply (cancel_mono ιH).mp
  rw [hp,hq,eq]
theorem injective_over (T : Over (Spec (.of R))) [IsAffine T.left] :
    Function.Injective (fun f : T ⟶ H => pull c (full C) f (value W P hu hf c hm)) := by
  intro f g h
  let e := T.left.isoSpec
  let := (Spec.preimage (e.inv ≫ T.hom)).hom.toAlgebra
  let i : affineTest R Γ(T.left,⊤) ⟶ T := Over.homMk e.inv (Spec.map_preimage _).symm
  let j : T ⟶ affineTest R Γ(T.left,⊤) := Over.homMk e.hom (by
    rw [← i.w,← Category.assoc]
    change (e.hom ≫ e.inv) ≫ T.hom = T.hom
    rw [e.hom_inv_id,Category.id_comp])
  have hj : j ≫ i = 𝟙 T := Over.OverMorphism.ext e.hom_inv_id
  have hfg : i ≫ f = i ≫ g := affine_injective W P hu hf c hm (by
    change pull c _ (i ≫ f) _ = pull c _ (i ≫ g) _
    rw [← pull_comp, ← pull_comp]
    exact congrArg (pull c (full C) i) h)
  simpa only [← Category.assoc,hj,Category.id_comp] using congrArg (j ≫ ·) hfg
variable (hw : Set.range W.j ⊆ (P.l.U : Set C.left))
include hw in
theorem spreads_over (T : Over (Spec (.of R))) (L : classes c (full C) T)
    (k : Type u) [Field k] (t : Spec (.of k) ⟶ Spec (.of R)) (b : Over.mk t ⟶ T) (f : Over.mk t ⟶ H)
    (he : pull c (full C) f (value W P hu hf c hm) = pull c (full C) b L) :
    ∃ U : T.left.Opens, b.left (IsLocalRing.closedPoint k) ∈ U ∧
      ∃ l : PicardDescent.openObject T U ⟶ H, pull c (full C) l (value W P hu hf c hm) =
        pull c (full C) (PicardDescent.inclusion T U) L := by
  obtain ⟨t,rfl⟩ := Spec.map_surjective t
  let := t.hom.toAlgebra
  obtain ⟨p,hn,hp⟩ := (affine_factors W P hu hf c hm _).mp ⟨f,he⟩
  obtain ⟨B,_,_,i,hi,v,hv,q,hq,hL⟩ := W.spread_line P hu hf hw c hm L.val b p hn hp.symm
  obtain ⟨l,hl⟩ := (affine_factors W P hu hf c hm (pull c (full C) i L)).mpr ⟨q,hq,hL⟩
  let U := i.left.opensRange
  let j := PicardDescent.inclusion T U
  have hU : Set.range j.left ⊆ Set.range i.left := by
    change Set.range U.ι ⊆ _
    rw [Scheme.Opens.range_ι]
    exact Set.Subset.rfl
  let z := PicardDescent.lift i j hU
  have hj : z ≫ i = j := PicardDescent.lift_fac ..
  refine ⟨U,⟨v.left (IsLocalRing.closedPoint k),congr($(congrArg Over.Hom.left hv) (IsLocalRing.closedPoint k))⟩,z ≫ l,?_⟩
  rw [← pull_comp,hl,pull_comp,hj]
/-- An open chart of the full rigidified Picard functor on the nonspecial
locus of the scheme of effective divisors in the chosen affine open. -/
def chart (scalar : UniversallyScalar C) : OpenChart (relFunctor c (full C)) :=
  AffineSpreading.ofRelative (isSheaf c _ scalar) H (value W P hu hf c hm)
    (injective_over W P hu hf c hm)
    (fun T _ L k _ _ t b f => spreads_over W P hu hf c hm hw T L k t b f)
/-- Smoothness only requires a smooth coordinate on the affine chart. -/
theorem chart_smooth (scalar : UniversallyScalar C) [Algebra.Smooth R A] :
    Smooth (chart W P hu hf c hm hw (n := n) scalar).space.hom := by
  have hs := smooth_powers (R := R) a n
  have : Smooth (affineTest R (AffineOpen.parameterRing R a n)).hom :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hs)
  change Smooth (_ ≫ (affineTest R (AffineOpen.parameterRing R a n)).hom)
  infer_instance
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalDivisorChart
