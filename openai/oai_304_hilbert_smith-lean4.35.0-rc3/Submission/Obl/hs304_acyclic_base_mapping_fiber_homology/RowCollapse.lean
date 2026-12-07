import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Collapse

/-!
# Collapse onto the bottom row

The projection onto vertical degree-zero homology has a kernel bicomplex.
Its zeroth vertical homology vanishes; in higher vertical degrees it agrees
with the original bicomplex. If the original second page is concentrated in
the bottom row, this kernel has acyclic total complex.
-/

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

open CategoryTheory Limits
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {R : Type} [CommRing R]

namespace RowCollapse

abbrev Complex := ChainComplex (ModuleCat.{0} R) ℕ

local instance diagonalFintype (n : ℕ) : Fintype (Diagonal n) :=
  Fintype.ofEquiv (Fin (n + 1)) (diagonalEquivFin n).symm

theorem coordinate_total_map {K L : Bicomplex (R := R)} (f : K ⟶ L)
    (n p q : ℕ) (z : (total K).X n) :
    coordinate L n p q (((HomologicalComplex₂.total.map f (ComplexShape.down ℕ)).f n).hom z) =
      ((f.f p).f q).hom (coordinate K n p q z) := by
  have hc : (HomologicalComplex₂.total.map f (ComplexShape.down ℕ)).f n ≫
        ModuleCat.ofHom (coordinate L n p q) =
      ModuleCat.ofHom (coordinate K n p q) ≫ (f.f p).f q := by
    apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℕ)
    intro i j hij
    dsimp only [coordinate]
    simp only [ModuleCat.ofHom_hom]
    rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc,
      L.ι_totalDesc, K.ι_totalDesc_assoc]
    by_cases h : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [h]
  exact congrArg (fun g => g.hom z) hc

theorem totalMap_inclusion {K L : Bicomplex (R := R)} (f : K ⟶ L)
    (n p q : ℕ) (hpq : p + q = n) (a : (K.X p).X q) :
    ((HomologicalComplex₂.total.map f (ComplexShape.down ℕ)).f n).hom
        ((K.ιTotal (ComplexShape.down ℕ) p q n hpq).hom a) =
      (L.ιTotal (ComplexShape.down ℕ) p q n hpq).hom (((f.f p).f q).hom a) := by
  exact congrArg (fun g => g.hom a)
    (HomologicalComplex₂.ιTotal_map K L f (ComplexShape.down ℕ) p q n hpq)

/-- Coordinatewise preimages on the finite total-degree diagonal combine to a preimage. -/
theorem totalMap_lift {K L : Bicomplex (R := R)} (f : K ⟶ L)
    (n : ℕ) (y : (total L).X n)
    (h : ∀ p q : ℕ, p + q = n → ∃ a : (K.X p).X q,
      ((f.f p).f q).hom a = coordinate L n p q y) :
    ∃ a : (total K).X n,
      ((HomologicalComplex₂.total.map f (ComplexShape.down ℕ)).f n).hom a = y := by
  classical
  choose a ha using h
  refine ⟨∑ d : Diagonal n,
    (K.ιTotal (ComplexShape.down ℕ) d.val.1 d.val.2 n d.property).hom
      (a d.val.1 d.val.2 d.property), ?_⟩
  rw [map_sum]
  simp_rw [totalMap_inclusion, ha]
  simpa only [totalReconstruction, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.id_apply] using LinearMap.congr_fun (totalReconstruction_eq_id L n) y

local instance totalFunctor_preservesZeroMorphisms :
    (HomologicalComplex₂.totalFunctor (ModuleCat.{0} R)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)).PreservesZeroMorphisms where
  map_zero K L := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex₂.total.hom_ext (K := K) (ComplexShape.down ℕ)
    intro p q hpq
    change K.ιTotal (ComplexShape.down ℕ) p q n hpq ≫
      (HomologicalComplex₂.total.map (0 : K ⟶ L) (ComplexShape.down ℕ)).f n = _
    rw [HomologicalComplex₂.ιTotal_map]
    simp

/-- Totalization preserves short exact sequences of module bicomplexes.
Each degree is a finite direct sum of exact sequences. -/
theorem total_shortExact (S : ShortComplex (Bicomplex (R := R))) (hS : S.ShortExact) :
    (S.map (HomologicalComplex₂.totalFunctor (ModuleCat.{0} R)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hcoord (p q : ℕ) :
      ((S.map (HomologicalComplex.eval (Complex (R := R)) (ComplexShape.down ℕ) p)).map
        (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) q)).ShortExact := by
    have hp := hS.map (HomologicalComplex.eval (Complex (R := R)) (ComplexShape.down ℕ) p)
    have := hp.mono_f
    have := hp.epi_g
    exact hp.map _
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let T := (S.map (HomologicalComplex₂.totalFunctor (ModuleCat.{0} R)
    (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))).map
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n)
  change T.ShortExact
  apply ModuleCat.shortComplex_shortExact
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp
    apply (ShortComplex.moduleCat_exact_iff T).mpr
    intro y hy
    apply totalMap_lift S.f n y
    intro p q hpq
    apply (ShortComplex.moduleCat_exact_iff _).mp (hcoord p q).exact
    change ((S.g.f p).f q).hom (coordinate S.X₂ n p q y) = 0
    rw [← coordinate_total_map S.g n p q y]
    change coordinate S.X₃ n p q (T.g.hom y) = 0
    rw [hy, map_zero]
  · intro a b hab
    apply coordinate_ext S.X₁ n
    intro p q
    apply (hcoord p q).moduleCat_injective_f
    change ((S.f.f p).f q).hom (coordinate S.X₁ n p q a) =
      ((S.f.f p).f q).hom (coordinate S.X₁ n p q b)
    rw [← coordinate_total_map S.f n p q a, ← coordinate_total_map S.f n p q b]
    exact congrArg (coordinate S.X₂ n p q) hab
  · intro y
    apply totalMap_lift S.g n y
    intro p q hpq
    exact (hcoord p q).moduleCat_surjective_g (coordinate S.X₃ n p q y)

/-- The functor putting degree-zero homology in a single degree. -/
abbrev bottomFunctor : Complex (R := R) ⥤ Complex (R := R) :=
  HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ) 0 ⋙
    ChainComplex.single₀ (ModuleCat.{0} R)

/-- The canonical augmentation of a nonnegative complex to its degree-zero homology. -/
def bottomProjection (K : Complex (R := R)) : K ⟶ bottomFunctor.obj K :=
  (ChainComplex.toSingle₀Equiv K (K.homology 0)).symm
    ⟨K.pOpcycles 0 ≫ K.isoHomologyι₀.inv, by simp⟩

@[simp] theorem bottomProjection_f_zero (K : Complex (R := R)) :
    (bottomProjection K).f 0 = K.pOpcycles 0 ≫ K.isoHomologyι₀.inv :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

def bottomProjectionNatTrans : 𝟭 (Complex (R := R)) ⟶ bottomFunctor where
  app := bottomProjection
  naturality {K L} f := by
    apply HomologicalComplex.to_single_hom_ext
    change f.f 0 ≫ (bottomProjection L).f 0 =
      (bottomProjection K).f 0 ≫
        ((ChainComplex.single₀ (ModuleCat.{0} R)).map
          (HomologicalComplex.homologyMap f 0)).f 0
    rw [bottomProjection_f_zero, bottomProjection_f_zero,
      ChainComplex.single₀_map_f_zero]
    exact (calc
      f.f 0 ≫ (L.pOpcycles 0 ≫ L.isoHomologyι₀.inv) =
          K.pOpcycles 0 ≫ HomologicalComplex.opcyclesMap f 0 ≫
            L.isoHomologyι₀.inv := by
        rw [← Category.assoc, ← HomologicalComplex.p_opcyclesMap, Category.assoc]
      _ = (K.pOpcycles 0 ≫ K.isoHomologyι₀.inv) ≫
          HomologicalComplex.homologyMap f 0 := by
        rw [Category.assoc, ChainComplex.isoHomologyι₀_inv_naturality])

local instance bottomProjection_epi (K : Complex (R := R)) : Epi (bottomProjection K) := by
  apply HomologicalComplex.epi_of_epi_f
  intro q
  cases q with
  | zero =>
      rw [bottomProjection_f_zero]
      infer_instance
  | succ q =>
      exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)).epi _

/-- Apply the augmentation separately to every vertical column. -/
def bottomBicomplex (D : Bicomplex (R := R)) : Bicomplex (R := R) :=
  (bottomFunctor.mapHomologicalComplex (ComplexShape.down ℕ)).obj D

def bicomplexProjection (D : Bicomplex (R := R)) : D ⟶ bottomBicomplex D :=
  (Functor.mapHomologicalComplexIdIso (Complex (R := R))
    (ComplexShape.down ℕ)).inv.app D ≫
    (bottomProjectionNatTrans.mapHomologicalComplex (ComplexShape.down ℕ)).app D

@[simp] theorem bicomplexProjection_f (D : Bicomplex (R := R)) (p : ℕ) :
    (bicomplexProjection D).f p = bottomProjection (D.X p) := by
  simp [bicomplexProjection]
  rfl

local instance bicomplexProjection_epi (D : Bicomplex (R := R)) :
    Epi (bicomplexProjection D) := by
  apply HomologicalComplex.epi_of_epi_f
  intro p
  rw [bicomplexProjection_f]
  infer_instance

/-- The positive part, keeping degree zero as the image of the first vertical differential. -/
abbrev positiveBicomplex (D : Bicomplex (R := R)) := kernel (bicomplexProjection D)

def bicomplexSequence (D : Bicomplex (R := R)) : ShortComplex (Bicomplex (R := R)) :=
  ShortComplex.kernelSequence (bicomplexProjection D)

theorem bicomplexSequence_shortExact (D : Bicomplex (R := R)) :
    (bicomplexSequence D).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := by
    change Mono (kernel.ι (bicomplexProjection D))
    infer_instance
  epi_g := by
    change Epi (bicomplexProjection D)
    infer_instance

theorem bottomProjection_homology_comp (K : Complex (R := R)) :
    HomologicalComplex.homologyMap (bottomProjection K) 0 ≫
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0
        (K.homology 0)).hom = 𝟙 _ := by
  dsimp only [bottomFunctor, Functor.comp_obj, HomologicalComplex.homologyFunctor_obj]
  apply (cancel_epi (K.homologyπ 0)).mp
  rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    HomologicalComplex.cyclesMap_i]
  simp only [ChainComplex.single₀ObjXSelf, Iso.refl_hom, Category.comp_id]
  rw [bottomProjection_f_zero, ← Category.assoc, ← HomologicalComplex.homology_π_ι,
    Category.assoc]
  change K.homologyπ 0 ≫ K.isoHomologyι₀.hom ≫ K.isoHomologyι₀.inv = K.homologyπ 0
  rw [K.isoHomologyι₀.hom_inv_id, Category.comp_id]

local instance bottomProjection_homology_isIso (K : Complex (R := R)) :
    IsIso (HomologicalComplex.homologyMap (bottomProjection K) 0) := by
  let e := HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0
    (K.homology 0)
  have he : HomologicalComplex.homologyMap (bottomProjection K) 0 = e.inv := by
    apply (cancel_mono e.hom).mp
    rw [bottomProjection_homology_comp, e.inv_hom_id]
  rw [he]
  infer_instance

/-- The kernel sequence remains short exact in each vertical column. -/
theorem columnSequence_shortExact (D : Bicomplex (R := R)) (p : ℕ) :
    ((bicomplexSequence D).map
      (HomologicalComplex.eval (Complex (R := R)) (ComplexShape.down ℕ) p)).ShortExact := by
  have hS := bicomplexSequence_shortExact D
  have := hS.mono_f
  have := hS.epi_g
  exact hS.map _

theorem positive_column_homology_isIso (D : Bicomplex (R := R))
    (p q : ℕ) (hq : 0 < q) :
    IsIso (HomologicalComplex.homologyMap ((kernel.ι (bicomplexProjection D)).f p) q) := by
  let S := (bicomplexSequence D).map
    (HomologicalComplex.eval (Complex (R := R)) (ComplexShape.down ℕ) p)
  have hS : S.ShortExact := columnSequence_shortExact D p
  have hz : IsZero (S.X₃.homology q) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
      ((D.X p).homology 0) q (by omega)
  have hz' : IsZero (S.X₃.homology (q + 1)) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
      ((D.X p).homology 0) (q + 1) (by omega)
  have hm : Mono (HomologicalComplex.homologyMap S.f q) :=
    (hS.homology_exact₁ (q + 1) q rfl).mono_g (hz'.eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap S.f q) :=
    (hS.homology_exact₂ q).epi_f (hz.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi (HomologicalComplex.homologyMap S.f q)

theorem positive_column_homology_zero (D : Bicomplex (R := R)) (p : ℕ) :
    IsZero (((positiveBicomplex D).X p).homology 0) := by
  let S := (bicomplexSequence D).map
    (HomologicalComplex.eval (Complex (R := R)) (ComplexShape.down ℕ) p)
  have hS : S.ShortExact := columnSequence_shortExact D p
  have hz : IsZero (S.X₃.homology 1) :=
    HomologicalComplex.isZero_single_obj_homology (ComplexShape.down ℕ) 0
      ((D.X p).homology 0) 1 (by omega)
  have hm : Mono (HomologicalComplex.homologyMap S.f 0) :=
    (hS.homology_exact₁ 1 0 rfl).mono_g (hz.eq_of_src _ _)
  have he : IsIso (HomologicalComplex.homologyMap S.g 0) := by
    change IsIso (HomologicalComplex.homologyMap ((bicomplexProjection D).f p) 0)
    rw [bicomplexProjection_f]
    infer_instance
  have hzero : HomologicalComplex.homologyMap S.f 0 = 0 := by
    rw [← cancel_mono (HomologicalComplex.homologyMap S.g 0), zero_comp,
      ← HomologicalComplex.homologyMap_comp, S.zero, HomologicalComplex.homologyMap_zero]
  change IsZero (S.X₁.homology 0)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (HomologicalComplex.homologyMap S.f 0),
    Category.id_comp, zero_comp, hzero]

def positiveColumnHomologyIso (D : Bicomplex (R := R)) (q : ℕ) (hq : 0 < q) :
    columnHomology (positiveBicomplex D) q ≅ columnHomology D q := by
  let φ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R)
    (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).map
      (kernel.ι (bicomplexProjection D))
  haveI (p : ℕ) : IsIso (φ.f p) := positive_column_homology_isIso D p q hq
  haveI : IsIso φ := HomologicalComplex.Hom.isIso_of_components φ
  exact asIso φ

theorem positiveColumnHomologyZero (D : Bicomplex (R := R)) :
    IsZero (columnHomology (positiveBicomplex D) 0) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext p
  exact (positive_column_homology_zero D p).eq_of_src _ _

theorem positive_secondPage_zero (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < q → Subsingleton (secondPage D p q)) (p q : ℕ) :
    IsZero (secondPage (positiveBicomplex D) p q) := by
  cases q with
  | zero =>
      exact (HomologicalComplex.homologyFunctor _ _ p).map_isZero
        (positiveColumnHomologyZero D)
  | succ q =>
      have := hD p (q + 1) (by omega)
      exact (ModuleCat.isZero_of_subsingleton (secondPage D p (q + 1))).of_iso
        ((HomologicalComplex.homologyFunctor _ _ p).mapIso
          (positiveColumnHomologyIso D (q + 1) (by omega)))

theorem positive_total_homology_zero (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < q → Subsingleton (secondPage D p q)) (n : ℕ) :
    IsZero ((total (positiveBicomplex D)).homology n) := by
  have hE (p q : ℕ) (_ : 0 < p) :
      Subsingleton (secondPage (positiveBicomplex D) p q) :=
    ModuleCat.subsingleton_of_isZero (positive_secondPage_zero D hD p q)
  exact (positive_secondPage_zero D hD 0 n).of_iso
    (zeroColumnCollapse (positiveBicomplex D) hE n)

/-- A bicomplex supported in vertical degree zero has the same total complex
as its nonzero row. -/
def bottomTotalXIso (D : Bicomplex (R := R)) (n : ℕ) :
    (columnHomology D 0).X n ≅ (total (bottomBicomplex D)).X n where
  hom := (bottomBicomplex D).ιTotal (ComplexShape.down ℕ) n 0 n (Nat.add_zero n)
  inv := ModuleCat.ofHom (coordinate (bottomBicomplex D) n n 0)
  hom_inv_id := by
    apply ModuleCat.hom_ext
    ext a
    exact coordinate_inclusion (bottomBicomplex D) n n 0 (Nat.add_zero n) a
  inv_hom_id := by
    apply HomologicalComplex₂.total.hom_ext (K := bottomBicomplex D) (ComplexShape.down ℕ)
    intro p q hpq
    by_cases hq : q = 0
    · subst q
      have hp : p = n := by change p + 0 = n at hpq; omega
      subst p
      simp [coordinate]
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        ((D.X p).homology 0) q hq).eq_of_src _ _

def bottomTotalIso (D : Bicomplex (R := R)) :
    columnHomology D 0 ≅ total (bottomBicomplex D) := by
  refine HomologicalComplex.Hom.isoOfComponents (bottomTotalXIso D) ?_
  intro i j hij
  change j + 1 = i at hij
  subst i
  change (bottomBicomplex D).ιTotal (ComplexShape.down ℕ) (j + 1) 0 (j + 1)
      (Nat.add_zero _) ≫ (total (bottomBicomplex D)).d (j + 1) j =
    (columnHomology D 0).d (j + 1) j ≫
      (bottomBicomplex D).ιTotal (ComplexShape.down ℕ) j 0 j (Nat.add_zero _)
  rw [total_d_inclusion_succ_zero]
  change ((ChainComplex.single₀ (ModuleCat.{0} R)).map
      ((columnHomology D 0).d (j + 1) j)).f 0 ≫ _ = _
  rw [ChainComplex.single₀_map_f_zero]

/-- Acyclicity of the positive part makes projection onto the bottom-row
total complex an isomorphism in homology. -/
def totalProjectionHomologyIso (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < q → Subsingleton (secondPage D p q)) (n : ℕ) :
    (total D).homology n ≅ (total (bottomBicomplex D)).homology n := by
  let T := (bicomplexSequence D).map
    (HomologicalComplex₂.totalFunctor (ModuleCat.{0} R)
      (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ))
  have hT : T.ShortExact := total_shortExact _ (bicomplexSequence_shortExact D)
  have hz (m : ℕ) : IsZero (T.X₁.homology m) := positive_total_homology_zero D hD m
  have hm : Mono (HomologicalComplex.homologyMap T.g n) :=
    (hT.homology_exact₂ n).mono_g ((hz n).eq_of_src _ _)
  have he : Epi (HomologicalComplex.homologyMap T.g n) := by
    cases n with
    | zero =>
        have := hT.epi_g
        exact HomologicalComplex.epi_homologyMap_of_epi_of_not_rel T.g 0 (by simp)
    | succ n =>
        exact (hT.homology_exact₃ (n + 1) n rfl).epi_f ((hz n).eq_of_tgt _ _)
  haveI : IsIso (HomologicalComplex.homologyMap T.g n) :=
    isIso_of_mono_of_epi _
  exact asIso (HomologicalComplex.homologyMap T.g n)

end RowCollapse

/-- A first-quadrant bicomplex whose second page is concentrated in vertical
degree zero has total homology equal to the surviving bottom-row second page. -/
def bottomRowCollapse (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < q → Subsingleton (secondPage D p q)) (n : ℕ) :
    (total D).homology n ≅ secondPage D n 0 :=
  RowCollapse.totalProjectionHomologyIso D hD n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (RowCollapse.bottomTotalIso D).symm

theorem rowCollapse (D : Bicomplex (R := R))
    (hD : ∀ p q : ℕ, 0 < q → Subsingleton (secondPage D p q)) (n : ℕ) :
    Nonempty ((total D).homology n ≅ secondPage D n 0) :=
  ⟨bottomRowCollapse D hD n⟩

end

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
