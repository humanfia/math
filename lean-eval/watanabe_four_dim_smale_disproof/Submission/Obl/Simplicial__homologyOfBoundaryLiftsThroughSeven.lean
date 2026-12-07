import Mathlib

/-! # Homology in a range from lifting simplex boundaries -/

namespace Submission.Obl.Simplicial__homologyOfBoundaryLiftsThroughSeven

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomotopicalAlgebra SSet Opposite MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

/-- Boundary lifts up to dimension d give lifting for every monomorphism
into a simplicial set whose nondegenerate simplices have dimension at most d. -/
theorem bounded_lifting {E B A Y : SSet.{0}} (q : E ⟶ B) (i : A ⟶ Y) [Mono i]
    (d : ℕ) [Y.HasDimensionLT (d+1)]
    (h : ∀ n : ℕ, n ≤ d → HasLiftingProperty (boundary n).ι q) :
    HasLiftingProperty i q := by
  let I := MorphismProperty.ofHoms (fun n : Fin (d+1) ↦ (boundary n.val).ι)
  have hq : I.rlp q := by
    rintro _ _ _ ⟨n⟩
    exact h n (by omega)
  apply transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp.{0} I ℕ i _ q hq
  refine ⟨(relativeCellComplexOfMono i).transfiniteCompositionOfShape' ?_⟩
  intro s
  let c : relativeCellComplexOfMono.Cell i s.j := s.k
  let n : Fin (d+1) := ⟨s.j, Y.dim_lt_of_nonDegenerate ⟨c.simplex, c.nonDegenerate⟩ (d+1)⟩
  exact MorphismProperty.ofHoms.mk n

private theorem dim_skeleton (X : SSet.{0}) (d : ℕ) : (X.skeleton d : SSet).HasDimensionLT d := by
  change HasDimensionLT (⨆ (i : Fin d) (x : X.nonDegenerate i), Subcomplex.ofSimplex x.val :) d
  simp only [hasDimensionLT_iSup_iff]
  intro i x
  have : HasDimensionLT (Δ[i.val] : SSet.{0}) d :=
    (Δ[i.val] : SSet.{0}).hasDimensionLT_of_le (i.val+1) d (by omega)
  have he : Subcomplex.range (SSet.yonedaEquiv.symm x.val) = Subcomplex.ofSimplex x.val :=
    (Subcomplex.range_eq_ofSimplex _).trans (congrArg Subcomplex.ofSimplex (Equiv.apply_symm_apply _ _))
  rw [← he]
  infer_instance

/-- In each dimension below d the inclusion of the d-filtration term is an isomorphism
of simplex sets and hence induces an isomorphism of singular chain modules. -/
private theorem chain_skeleton_iso (X : SSet.{0}) (d n : ℕ) (h : n < d) :
    IsIso ((SSet.chainComplexMap (X.skeleton d).ι (ModuleCat.of ℤ ℤ)).f n) := by
  have : IsIso ((X.skeleton d).ι.app (op ⦋n⦌)) := (isIso_iff_bijective _).2
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, X.mem_skeleton x h⟩, rfl⟩⟩
  change IsIso ((sigmaConst.obj (ModuleCat.of ℤ ℤ)).map ((X.skeleton d).ι.app (op ⦋n⦌)))
  infer_instance

private def ends (X : SSet.{0}) : SSet.{0} where
  obj v := Bool × X.obj v
  map f := ↾fun z ↦ (z.1, X.map f z.2)
  map_id v := by ext ⟨b,x⟩ <;> simp
  map_comp f g := by ext ⟨b,x⟩ <;> simp

private def atEnds {X Y : SSet.{0}} (f g : X ⟶ Y) : ends X ⟶ Y where
  app v := ↾fun z ↦ if z.1 then g.app v z.2 else f.app v z.2
  naturality i j m := by
    ext ⟨b,x⟩
    cases b
    · exact ConcreteCategory.congr_hom (f.naturality m) x
    · exact ConcreteCategory.congr_hom (g.naturality m) x

private def endpoint (X : SSet.{0}) (b : Bool) : X ⟶ ends X where
  app _ := ↾fun x ↦ (b,x)
  naturality _ _ _ := rfl

private noncomputable def endsInclusion (X : SSet.{0}) : ends X ⟶ X ⊗ Δ[1] := atEnds ι₀ ι₁

private theorem ends_mono (X : SSet.{0}) : Mono (endsInclusion X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro v
  apply (mono_iff_injective _).2
  rintro ⟨b,u⟩ ⟨c,w⟩ h
  let hv (z : (X ⊗ Δ[1]).obj v) : Fin 2 := z.2.down.toOrderHom 0
  cases b <;> cases c
  · exact Prod.ext rfl (congrArg Prod.fst h)
  · have h' : (0 : Fin 2) = 1 := congrArg hv h
    exact absurd h' (by decide)
  · have h' : (1 : Fin 2) = 0 := congrArg hv h
    exact absurd h' (by decide)
  · exact Prod.ext rfl (congrArg Prod.fst h)

/-- Two lifts of a map with source of dimension at most six are homotopic. -/
private theorem homotopy_lifts {X E B : SSet.{0}} [X.HasDimensionLT 7] (q : E ⟶ B)
    (hq : ∀ n : ℕ, n ≤ 7 → HasLiftingProperty (boundary n).ι q)
    (f g : X ⟶ E) (eq : f ≫ q = g ≫ q) : Nonempty (SSet.Homotopy f g) := by
  let :=  ends_mono X
  let : (X ⊗ Δ[1]).HasDimensionLT 8 := hasDimensionLT_prod X Δ[1] 7 2 8
  let :=  bounded_lifting q (endsInclusion X) 7 hq
  let b := CartesianMonoidalCategory.fst X Δ[1] ≫ f ≫ q
  have sq : CommSq (atEnds f g) (endsInclusion X) q b := by
    constructor
    ext v ⟨t,x⟩
    cases t
    · rfl
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app eq v) x).symm
  refine ⟨{ h := sq.lift
            h₀ := congrArg (endpoint X false ≫ ·) sq.fac_left
            h₁ := congrArg (endpoint X true ≫ ·) sq.fac_left
            rel := ?_ }⟩
  ext n x
  exact x.1.prop.elim

private theorem exists_skeleton_lift {Y S : SSet.{0}} (n : ℕ) [Y.HasDimensionLT n] (f : Y ⟶ S) :
    ∃ b : Y ⟶ (S.skeleton n : SSet), b ≫ (S.skeleton n).ι = f := by
  have eq : (S.skeleton n).preimage f = ⊤ :=
    (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2 fun i hi x _ ↦ S.mem_skeleton _ hi
  refine ⟨Subcomplex.lift f ?_, rfl⟩
  rintro v _ ⟨z,rfl⟩
  change z ∈ ((S.skeleton n).preimage f).obj v
  simp [eq]

private abbrev Z := ModuleCat.of ℤ ℤ

private theorem skeleton_homology_surj (X : SSet.{0}) {n d : ℕ} (hn : n < d) :
    Function.Surjective (SSet.homologyMap (X.skeleton d).ι Z n).hom := by
  let m := SSet.chainComplexMap (X.skeleton d).ι Z
  let f := (HomologicalComplex.shortComplexFunctor _ _ n).map m
  have hnext : (ComplexShape.down ℕ).next n < d := by cases n <;> simp_all <;> omega
  have : IsIso f.τ₂ := chain_skeleton_iso X d n hn
  have : IsIso f.τ₃ := chain_skeleton_iso X d _ hnext
  exact (ModuleCat.epi_iff_surjective _).1 (inferInstanceAs (Epi (ShortComplex.homologyMap f)))

private theorem skeleton_homology_inj (X : SSet.{0}) {n d : ℕ} (hn : n+1 < d) :
    Function.Injective (SSet.homologyMap (X.skeleton d).ι Z n).hom := by
  let m := SSet.chainComplexMap (X.skeleton d).ι Z
  let f := (HomologicalComplex.shortComplexFunctor _ _ n).map m
  have hprev : (ComplexShape.down ℕ).prev n < d := by simpa using hn
  have hnext : (ComplexShape.down ℕ).next n < d := by cases n <;> simp_all <;> omega
  have : IsIso f.τ₁ := chain_skeleton_iso X d _ hprev
  have : IsIso f.τ₂ := chain_skeleton_iso X d n (by omega)
  have : IsIso f.τ₃ := chain_skeleton_iso X d _ hnext
  exact (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (ShortComplex.homologyMap f)))

/-- A map lifting boundaries through dimension seven induces an isomorphism on
integral homology through dimension six. -/
theorem homology_of_boundary_lifts (K S : SSet.{0}) (q : K ⟶ S)
    (hq : ∀ n : ℕ, n ≤ 7 → HasLiftingProperty (boundary n).ι q) (j : ℕ) (hj : j ≤ 6) :
    Function.Bijective (SSet.homologyMap q (ModuleCat.of ℤ ℤ) j).hom := by
  let A := S.skeleton 8
  let D := K.skeleton 7
  let : A.toSSet.HasDimensionLT 8 := dim_skeleton S 8
  let : D.toSSet.HasDimensionLT 7 := dim_skeleton K 7
  let : D.toSSet.HasDimensionLT 8 := D.toSSet.hasDimensionLT_of_le 7 8
  let I := (⊥ : A.toSSet.Subcomplex)
  let := bounded_lifting q I.ι 7 hq
  have sq : CommSq (Subcomplex.isInitialBot.to K) I.ι q A.ι :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let a := sq.lift
  have ha : a ≫ q = A.ι := sq.fac_right
  obtain ⟨b, hb⟩ := exists_skeleton_lift 8 (D.ι ≫ q)
  have hcomp : (b ≫ a) ≫ q = D.ι ≫ q := by rw [Category.assoc, ha, hb]
  obtain ⟨H⟩ := homotopy_lifts q hq (b ≫ a) D.ι hcomp
  let F := SSet.homologyFunctor Z j
  have he : F.map (b ≫ a) = F.map D.ι := H.congr_homologyMap _ _
  have surjA := skeleton_homology_surj S (d := 8) (n := j) (by omega)
  have injA := skeleton_homology_inj S (d := 8) (n := j) (by omega)
  have surjD := skeleton_homology_surj K (d := 7) (n := j) (by omega)
  constructor
  · intro x y h
    obtain ⟨v,hv⟩ := surjD x
    obtain ⟨w,hw⟩ := surjD y
    have eq : F.map b v = F.map b w := by
      apply injA
      change (F.map b ≫ F.map A.ι) v = (F.map b ≫ F.map A.ι) w
      rw [← F.map_comp, hb, F.map_comp]
      exact (congrArg (F.map q) hv).trans (h.trans (congrArg (F.map q) hw).symm)
    have eq' := congrArg (F.map a) eq
    change (F.map b ≫ F.map a) v = (F.map b ≫ F.map a) w at eq'
    rw [← F.map_comp, he] at eq'
    exact hv.symm.trans (eq'.trans hw)
  · intro y
    obtain ⟨v,hv⟩ := surjA y
    exact ⟨F.map a v, (congrArg (fun h : F.obj A.toSSet ⟶ F.obj S ↦ h v)
      ((F.map_comp a q).symm.trans (congrArg F.map ha))).trans hv⟩

end Submission.Obl.Simplicial__homologyOfBoundaryLiftsThroughSeven

/-- Lifting every simplex boundary through dimension seven gives an isomorphism
on integral simplicial homology through degree six. -/
theorem Submission.Simplicial.homologyOfBoundaryLiftsThroughSeven :
    ∀ (K S : SSet.{0}) (q : K ⟶ S),
      (∀ n : ℕ, n ≤ 7 → CategoryTheory.HasLiftingProperty (SSet.boundary n).ι q) →
      ∀ j : ℕ, j ≤ 6 → Function.Bijective (SSet.homologyMap q (ModuleCat.of ℤ ℤ) j).hom :=
  Submission.Obl.Simplicial__homologyOfBoundaryLiftsThroughSeven.homology_of_boundary_lifts
