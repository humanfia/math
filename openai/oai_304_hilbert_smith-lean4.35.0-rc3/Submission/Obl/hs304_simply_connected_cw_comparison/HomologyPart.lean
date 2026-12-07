import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.LiftFamily

/-!
# Singular homology of a cellular model

For a cellular model `f : W → Y`, the chain map `f_#` of singular chains is a chain
homotopy equivalence with inverse the cellular section `s_#`:
* `f_# ∘ s_# = id`, since `f ∘ s σ = σ`;
* `s_# ∘ f_# ≃ id`, through the cellular approximations `c`:
  `id ≃ c ≃ s_# ∘ f_# ∘ c ≃ s_# ∘ f_#`.
Hence `f` induces isomorphisms on integral singular homology in every degree.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Convexity Opposite
open scoped Simplicial unitInterval

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {f : C(W, Y)}
  {skel : ℕ → Set W}

/-- The chain map of `f` as a semi-simplicial map. -/
noncomputable def fMap (f : C(W, Y)) :
    SemiMap (TopCat.toSSet.obj (TopCat.of W)) (TopCat.toSSet.obj (TopCat.of Y)) :=
  SemiMap.ofHom (TopCat.toSSet.map (TopCat.ofHom f))

namespace SCData

variable (D : SCData f skel)

/-- The section as a semi-simplicial map. -/
noncomputable def sMap :
    SemiMap (TopCat.toSSet.obj (TopCat.of Y)) (TopCat.toSSet.obj (TopCat.of W)) :=
  ⟨D.s, fun n i sg => (D.hs n).2 sg i⟩

/-- The cellular approximation as a semi-simplicial map. -/
noncomputable def cMap :
    SemiMap (TopCat.toSSet.obj (TopCat.of W)) (TopCat.toSSet.obj (TopCat.of W)) :=
  ⟨D.cc, fun n i τ => D.cc_δ n τ i⟩

/-- The cellular approximation homotopies, as a homotopy family. -/
noncomputable def cellFamily : HomotopyFamily (SemiMap.id _) D.cMap where
  H τ := D.C _ τ
  zero τ t := (D.hC _).1.1 τ t
  one τ t := (D.smap_cc _ τ t).symm
  face_compat i τ' t s := (D.hC _).2 τ' i t s

/-- The lifted homotopies, as a homotopy family. -/
noncomputable def liftFamily (L : ∀ n, Sing (TopCat.of W) n → C(Simplex n × I, W))
    (hL : ∀ n, D.LiftGood n (L n) ∧
      ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (r : I),
        L n ((TopCat.toSSet.obj _).δ i τ') (t, r) = L (n + 1) τ' (face i t, r)) :
    HomotopyFamily D.cMap (D.cMap.comp ((fMap f).comp D.sMap)) where
  H τ := L _ τ
  zero τ t := by rw [(hL _).1.1]; exact (D.smap_cc _ τ t).symm
  one τ t := by rw [(hL _).1.2.1]; rfl
  face_compat i τ' t s := (hL _).2 τ' i t s

end SCData

variable (R : ModuleCat.{0} ℤ)

theorem section_chainMap (D : SCData f skel) :
    D.sMap.chainMap R ≫ (fMap f).chainMap R = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply SSet.chainComplex_hom_ext
  intro x
  simp only [HomologicalComplex.comp_f, SemiMap.ι_chainMap_f_assoc, SemiMap.ι_chainMap_f,
    HomologicalComplex.id_f, Category.comp_id]
  congr 1
  apply smap_injective; ext t
  exact (D.hs n).1.1 x t

/-- `f_#` is a chain homotopy equivalence, with inverse the cellular section. -/
noncomputable def chainHomotopyEquiv (D : SCData f skel)
    (L : ∀ n, Sing (TopCat.of W) n → C(Simplex n × I, W))
    (hL : ∀ n, D.LiftGood n (L n) ∧
      ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (r : I),
        L n ((TopCat.toSSet.obj _).δ i τ') (t, r) = L (n + 1) τ' (face i t, r)) :
    HomotopyEquiv ((TopCat.toSSet.obj (TopCat.of W)).chainComplex R)
      ((TopCat.toSSet.obj (TopCat.of Y)).chainComplex R) where
  hom := (fMap f).chainMap R
  inv := D.sMap.chainMap R
  homotopyHomInvId := by
    let A := (fMap f).chainMap R ≫ D.sMap.chainMap R
    let K1 := (D.cellFamily.toSemiHomotopy).toChainHomotopy R
    let K2 := ((D.liftFamily L hL).toSemiHomotopy).toChainHomotopy R
    have e1 : (D.cMap.comp ((fMap f).comp D.sMap)).chainMap R = D.cMap.chainMap R ≫ A := by
      rw [SemiMap.chainMap_comp, SemiMap.chainMap_comp]
    have e0 : (SemiMap.id (TopCat.toSSet.obj (TopCat.of W))).chainMap R = 𝟙 _ :=
      SemiMap.chainMap_id (K := TopCat.toSSet.obj (TopCat.of W)) R
    have e2 : A = (SemiMap.id _).chainMap R ≫ A := by rw [e0, Category.id_comp]
    exact (Homotopy.ofEq e2).trans ((K1.symm.compRight A).symm.trans
      ((Homotopy.ofEq e1.symm).trans (K2.symm.trans (K1.symm.trans (Homotopy.ofEq e0)))))
  homotopyInvHomId := Homotopy.ofEq (section_chainMap R D)

/-- A cellular model induces isomorphisms on integral singular homology. -/
theorem CellularModel.homology_bijective (hM : CellularModel f skel) (k : ℕ) :
    Function.Bijective (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f)).hom := by
  obtain ⟨s, hs⟩ := hM.exists_section
  obtain ⟨C, hC⟩ := hM.exists_cellFamily
  let D : SCData f skel := ⟨s, hs, C, hC⟩
  obtain ⟨L, hL⟩ := D.exists_liftFamily hM
  let he := chainHomotopyEquiv (ModuleCat.of ℤ ℤ) D L hL
  have heq : ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1}
      (ModuleCat.{0} ℤ) k).obj (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom f) =
      HomologicalComplex.homologyMap he.hom k := by
    change HomologicalComplex.homologyMap (SSet.chainComplexMap _ _) k = _
    rw [← SemiMap.chainMap_ofHom]
    rfl
  rw [heq]
  exact ((he.toHomologyIso k).toLinearEquiv).bijective

end Submission.Obl.hs304_simply_connected_cw_comparison
