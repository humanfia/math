/-
Adapted from the shared own-tree o102 code of session x0358,
commit f3a8aa1b7332383147a07afa1b8d3d02b00a5783, file Submission/Lib/HS304RationalBar/NativeBar.lean.
The author's original attribution comments are retained below.
This adaptation uses the published source while the shared-library intake is full.
-/
/-
Adapted from: here:o102
Developed on the o102 desk by session x0358. The native functor composite also
matches the readability abbreviation shared by x0394 in SimplicialBar.lean.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.Functors
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar.QuasiIso
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial BigOperators
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar

variable {G : Type} [CommMonoid G]

lemma singleObj_eqToHom_one {x y : SingleObj G} (h : x = y) :
    (eqToHom h : x ⟶ y) = (1 : G) := by
  cases h
  rfl

/-- A nerve arrow viewed in the fixed underlying monoid. -/
def singleObjMap {n : ℕ} (F : ComposableArrows (SingleObj G) n)
    (a b : Fin (n + 1)) (h : a ≤ b) : G := F.map (homOfLE h)

/-- Read a simplex in the nerve of a one-object category as its adjacent arrows. -/
def nerveEdges {n : ℕ} (F : ComposableArrows (SingleObj G) n) : Fin n → G :=
  fun i => F.map (homOfLE (show i.castSucc ≤ i.succ from Nat.le_succ i.val))

/-- A tuple of arrows determines a simplex of the one-object nerve. -/
def nerveMk : (n : ℕ) → (Fin n → G) → ComposableArrows (SingleObj G) n
  | 0, _ => ComposableArrows.mk₀ (SingleObj.star G)
  | n + 1, g => (nerveMk n (g ∘ Fin.succ)).precomp (X := SingleObj.star G) (g 0)

lemma nerveEdges_mk (n : ℕ) (g : Fin n → G) : nerveEdges (nerveMk n g) = g := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · change nerveEdges (nerveMk n (g ∘ Fin.succ)) k = g k.succ
      exact congr_fun (ih (g ∘ Fin.succ)) k

lemma nerveMk_edges {n : ℕ} (F : ComposableArrows (SingleObj G) n) :
    nerveMk n (nerveEdges F) = F := by
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  simp only [singleObj_eqToHom_one, SingleObj.comp_as_mul, one_mul, mul_one]
  exact congr_fun (nerveEdges_mk n (nerveEdges F)) ⟨i, hi⟩

/-- Simplices in a one-object nerve are tuples of monoid elements. -/
def nerveEdgesEquiv (n : ℕ) : (nerve (SingleObj G)) _⦋n⦌ ≃ (Fin n → G) where
  toFun := nerveEdges
  invFun := nerveMk n
  left_inv := nerveMk_edges
  right_inv := nerveEdges_mk n

lemma nerveEdges_δ_zero {n : ℕ} (F : ComposableArrows (SingleObj G) (n + 1)) :
    nerveEdges ((nerve (SingleObj G)).δ 0 F) = nerveEdges F ∘ Fin.succ := by
  rfl


lemma nerveEdges_δ_succ {n : ℕ} (F : ComposableArrows (SingleObj G) (n + 1))
    (j : Fin (n + 1)) :
    nerveEdges ((nerve (SingleObj G)).δ j.succ F) =
      Fin.contractNth j (· * ·) (nerveEdges F) := by
  apply funext
  intro k
  change Fin n at k
  have hle : j.succ.succAbove k.castSucc ≤ j.succ.succAbove k.succ :=
    (Fin.strictMono_succAbove j.succ).monotone (Nat.le_succ k.val)
  rcases lt_trichotomy k.val j.val with hlt | heq | hgt
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt]
    change singleObjMap F (j.succ.succAbove k.castSucc) (j.succ.succAbove k.succ) hle = _
    have ha : j.succ.succAbove k.castSucc = k.castSucc.castSucc := by
      exact Fin.succAbove_of_castSucc_lt _ _ (by
        change k.val < j.val + 1
        omega)
    have hb : j.succ.succAbove k.succ = k.succ.castSucc := by
      exact Fin.succAbove_of_castSucc_lt _ _ (by
        change k.val + 1 < j.val + 1
        omega)
    simp only [ha, hb]
    rfl
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ heq]
    change singleObjMap F (j.succ.succAbove k.castSucc) (j.succ.succAbove k.succ) hle = _
    have ha : j.succ.succAbove k.castSucc = k.castSucc.castSucc := by
      exact Fin.succAbove_of_castSucc_lt _ _ (by
        change k.val < j.val + 1
        omega)
    have hb : j.succ.succAbove k.succ = k.succ.succ := by
      exact Fin.succAbove_of_le_castSucc _ _ (by
        change j.val + 1 ≤ k.val + 1
        omega)
    simp only [ha, hb]
    have hm := F.map_comp
      (homOfLE (show k.castSucc.castSucc ≤ k.castSucc.succ from Nat.le_succ k.val))
      (homOfLE (show k.castSucc.succ ≤ k.succ.succ from Nat.le_succ (k.val + 1)))
    change singleObjMap F k.castSucc.castSucc k.succ.succ _ =
      singleObjMap F k.castSucc.succ k.succ.succ _ *
      singleObjMap F k.castSucc.castSucc k.castSucc.succ _ at hm
    rw [hm]
    change nerveEdges F k.succ * nerveEdges F k.castSucc = _
    exact mul_comm _ _
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt]
    change singleObjMap F (j.succ.succAbove k.castSucc) (j.succ.succAbove k.succ) hle = _
    have ha : j.succ.succAbove k.castSucc = k.castSucc.succ := by
      exact Fin.succAbove_of_le_castSucc _ _ (by
        change j.val + 1 ≤ k.val
        omega)
    have hb : j.succ.succAbove k.succ = k.succ.succ := by
      exact Fin.succAbove_of_le_castSucc _ _ (by
        change j.val + 1 ≤ k.val + 1
        omega)
    simp only [ha, hb]
    rfl

variable (R H : Type) [CommRing R] [CommGroup H]

/-- Native chains on the one-object nerve and inhomogeneous bar chains have
canonically isomorphic modules in each degree. -/
def nerveBarDegreeIso (n : ℕ) :
    ((nerve (SingleObj H)).chainComplex (ModuleCat.of R R)).X n ≅
      ModuleCat.of R ((Fin n → H) →₀ R) :=
  ((nerve (SingleObj H)).isColimitChainComplexXCofan (ModuleCat.of R R) n).coconePointUniqueUpToIso
      (ModuleCat.finsuppCoconeIsColimit R R ((nerve (SingleObj H)) _⦋n⦌)) ≪≫
    (Finsupp.domLCongr (R := R) (M := R) (nerveEdgesEquiv (G := H) n)).toModuleIso

@[reassoc]
lemma ι_nerveBarDegreeIso (n : ℕ) (F : ComposableArrows (SingleObj H) n) :
    (nerve (SingleObj H)).ιChainComplex (R := ModuleCat.of R R) F ≫
      (nerveBarDegreeIso R H n).hom = ModuleCat.ofHom (Finsupp.lsingle (nerveEdges F)) := by
  change _ ≫ (_ ≫ _) = _
  have h := ((nerve (SingleObj H)).isColimitChainComplexXCofan (ModuleCat.of R R) n).comp_coconePointUniqueUpToIso_hom
      (ModuleCat.finsuppCoconeIsColimit R R ((nerve (SingleObj H)) _⦋n⦌)) (Discrete.mk F)
  change (nerve (SingleObj H)).ιChainComplex F ≫ _ = _ at h
  rw [← Category.assoc, h]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  simp [ModuleCat.finsuppCocone, nerveEdgesEquiv]

lemma nerveBarDegreeIso_d (n : ℕ) :
    (nerveBarDegreeIso R H (n + 1)).hom ≫
        (groupHomology.inhomogeneousChains (Rep.trivial R H R)).d (n + 1) n =
      ((nerve (SingleObj H)).chainComplex (ModuleCat.of R R)).d (n + 1) n ≫
        (nerveBarDegreeIso R H n).hom := by
  symm
  apply SSet.chainComplex_hom_ext
  intro F
  rw [SSet.ιChainComplex_d_assoc, ι_nerveBarDegreeIso_assoc,
    groupHomology.inhomogeneousChains.d_def]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ι_nerveBarDegreeIso]
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ModuleCat.hom_ofHom, Finsupp.lsingle_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change (∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
      Finsupp.single (nerveEdges ((nerve (SingleObj H)).δ i F)) 1) =
    groupHomology.inhomogeneousChains.d (Rep.trivial R H R) n
      (Finsupp.single (nerveEdges F) 1)
  rw [groupHomology.inhomogeneousChains.d_single, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ,
    nerveEdges_δ_zero, nerveEdges_δ_succ, Representation.trivial_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Int.cast_smul_eq_zsmul R]
  simp

/-- Native simplicial chains on a discrete abelian group nerve coincide with
its inhomogeneous group-homology bar complex. -/
def nerveBarChainIso :
    (nerve (SingleObj H)).chainComplex (ModuleCat.of R R) ≅
      groupHomology.inhomogeneousChains (Rep.trivial R H R) :=
  HomologicalComplex.Hom.isoOfComponents (nerveBarDegreeIso R H) (by
    intro i j hij
    have hi : j + 1 = i := hij
    subst i
    exact nerveBarDegreeIso_d R H j)

variable {R H}
variable {K : Type} [CommGroup K]

lemma nerveEdges_map {n : ℕ} (f : H →* K) (F : ComposableArrows (SingleObj H) n) :
    nerveEdges ((nerveMap (SingleObj.mapHom H K f)).app (op ⦋n⦌) F) =
      f ∘ nerveEdges F := rfl

lemma nerveBarChainIso_natural (f : H →* K) :
    SSet.chainComplexMap (nerveMap (SingleObj.mapHom H K f)) (ModuleCat.of R R) ≫
        (nerveBarChainIso R K).hom =
      (nerveBarChainIso R H).hom ≫ groupHomology.chainsMap (A := Rep.trivial R H R) (B := Rep.trivial R K R) f
        (𝟙 (Rep.trivial R H R)) := by
  ext n : 1
  change (SSet.chainComplexMap (nerveMap (SingleObj.mapHom H K f))
      (ModuleCat.of R R)).f n ≫ (nerveBarDegreeIso R K n).hom =
    (nerveBarDegreeIso R H n).hom ≫ (groupHomology.chainsMap (A := Rep.trivial R H R) (B := Rep.trivial R K R) f
      (𝟙 (Rep.trivial R H R))).f n
  apply SSet.chainComplex_hom_ext
  intro F
  rw [SSet.ι_chainComplexMap_f_assoc, ι_nerveBarDegreeIso,
    ι_nerveBarDegreeIso_assoc]
  have h := groupHomology.lsingle_comp_chainsMap_f (A := Rep.trivial R H R)
    (B := Rep.trivial R K R) f (𝟙 (Rep.trivial R H R)) n (nerveEdges F)
  simpa [nerveEdges_map, Representation.IntertwiningMap.id] using! h.symm

/-- The native additive nerve functor using only the standard forgetful,
additive-to-multiplicative, one-object, and nerve functors. -/
def nativeAdditiveNerveFunctor (R : Type) [CommRing R] : ModuleCat R ⥤ SSet :=
  forget₂ (ModuleCat R) AddCommGrpCat ⋙ AddCommGrpCat.toCommGrp ⋙
    forget₂ CommGrpCat GrpCat ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat ⋙ nerveFunctor

/-- Native simplicial chains on the additive nerve. -/
def nativeAdditiveBarFunctor (R : Type) [CommRing R] :
    ModuleCat R ⥤ ChainComplex (ModuleCat R) ℕ :=
  nativeAdditiveNerveFunctor R ⋙
    (SSet.chainComplexFunctor (ModuleCat R)).obj (ModuleCat.of R R)

/-- Native additive nerve chains and inhomogeneous additive bar chains agree
naturally as chain complexes. -/
def nativeAdditiveBarIso (R : Type) [CommRing R] :
    nativeAdditiveBarFunctor R ≅ additiveBarFunctor R :=
  NatIso.ofComponents (fun V => nerveBarChainIso R (Multiplicative V)) (by
    intro V W l
    exact nerveBarChainIso_natural (R := R) l.hom.toAddMonoidHom.toMultiplicative)

/-- The exterior projection, expressed on native additive nerve chains. -/
def nativeExteriorBarNatTrans (R : Type) [CommRing R] :
    nativeAdditiveBarFunctor R ⟶ exteriorBarComplexFunctor R :=
  (nativeAdditiveBarIso R).hom ≫ exteriorBarNatTrans R

lemma nativeExteriorBarNatTrans_quasiIso_iff (R : Type) [CommRing R] (V : ModuleCat R) :
    QuasiIso ((nativeExteriorBarNatTrans R).app V) ↔
      ∀ n, Function.Bijective (exteriorBarHomologyMap (R := R) (V := V) n) := by
  change QuasiIso ((nativeAdditiveBarIso R).hom.app V ≫
    exteriorBarProjection (R := R) (V := V)) ↔ _
  rw [quasiIso_iff_comp_left, exteriorBarProjection_quasiIso_iff]

end Submission.Obl.hs304_rational_additive_bar_natural_formality.Bar
