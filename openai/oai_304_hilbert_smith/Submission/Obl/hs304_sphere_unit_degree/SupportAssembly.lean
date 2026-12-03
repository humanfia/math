import Submission.Obl.hs304_sphere_unit_degree.SupportPartition
import Submission.Obl.hs304_sphere_unit_degree.FormSums
import Submission.Obl.hs304_sphere_unit_degree.SupportDegree

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_sphere_unit_degree

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304SemialgebraicWitt

noncomputable section

local instance supportAssemblyDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) :=
  derivedChoice X
local instance supportAssemblyTestTriangulated (X : TopCat.{0}) :
    (testObjects X).IsTriangulated := testObjects_triangulated X
local instance supportAssemblyLocalTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The actual restriction of a core form, retaining both specified duality
comparisons. -/
def coreFormOverOpen {j : ℕ} (T : Geometry j) (X : TestSpace) (N : Opens X.top)
    (A : (T.duality X).Form) : (T.localTheory.duality (openSpace X N)).Form :=
  (T.localTheory.restrict X (openSpace X N) (openSpaceInclusion X N)
    (openSpaceInclusion_open X N)).toDualityFunctor.mapForm
    ((T.inclusionDuality X).toDualityFunctor.mapForm A)

/-- The precise local form relation needed for a two-piece clopen source,
retained as an explicit geometric hypothesis of the assembly. -/
def ClopenOrthogonalSplitting {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X}
    (M : LocalTheory j L) : Prop :=
  ∀ (W P Q : TestSpace) (a : C(P.top, W.top)) (k : C(Q.top, W.top))
    (ha : Topology.IsOpenEmbedding a) (hk : Topology.IsOpenEmbedding k)
    (haP : IsProperMap a) (hkP : IsProperMap k),
    Disjoint (Set.range a) (Set.range k) →
    Set.range a ∪ Set.range k = Set.univ →
    ∀ E : (M.duality W).Form,
    (((M.restrict W P a ha).toDualityFunctor.comp
      (M.proper P W a haP).toDualityFunctor).mapForm E).IsOrthogonalSum
    (((M.restrict W Q k hk).toDualityFunctor.comp
      (M.proper Q W k hkP).toDualityFunctor).mapForm E) E

/-- Isometric restrictions away from one point detect the global Witt class.
The germ/localization proof can supply this independently of the assembly. -/
def PunctureFormDetection {j : ℕ} (T : Geometry j) (Y : TestSpace) : Prop :=
  ∀ (b : Y.top) (A B : (T.duality Y).Form),
    Nonempty ((coreFormOverOpen T Y (puncturedOpen Y b) A).Isometry
      (coreFormOverOpen T Y (puncturedOpen Y b) B)) →
    wittClass (T.duality Y) A = wittClass (T.duality Y) B

/-- Proper composition and restriction composition identify one extended
clopen piece with the restriction of its actual global pushforward. -/
def geometryPartitionPieceFormIsometry {j : ℕ} (T : Geometry j)
    (X Y : TestSpace) (f F : C(X.top, Y.top)) (N : Opens Y.top)
    (hf : IsProperMap f) (hF : IsProperMap F)
    (a : C((openSpace X (mapPreimageOpen X Y f N)).top,
      (openSpace X (mapPreimageOpen X Y F N)).top))
    (ha : Topology.IsOpenEmbedding a) (haP : IsProperMap a)
    (hbase : (openSpaceInclusion X (mapPreimageOpen X Y F N)).comp a =
      openSpaceInclusion X (mapPreimageOpen X Y f N))
    (hover : (mapOverOpen X Y F N).comp a = mapOverOpen X Y f N)
    (A : (T.duality X).Form) :
    let M := T.localTheory
    let W := openSpace X (mapPreimageOpen X Y F N)
    let P := openSpace X (mapPreimageOpen X Y f N)
    let V := openSpace Y N
    ((M.proper W V (mapOverOpen X Y F N) (mapOverOpen_proper X Y F hF N)).toDualityFunctor.mapForm
      (((M.restrict W P a ha).toDualityFunctor.comp
        (M.proper P W a haP).toDualityFunctor).mapForm
        (coreFormOverOpen T X (mapPreimageOpen X Y F N) A))).Isometry
      (coreFormOverOpen T Y N ((T.push X Y f).mapForm A)) := by
  let M := T.localTheory
  let W := openSpace X (mapPreimageOpen X Y F N)
  let P := openSpace X (mapPreimageOpen X Y f N)
  let V := openSpace Y N
  let E := coreFormOverOpen T X (mapPreimageOpen X Y F N) A
  let e₁ := mapFormIsometry
    (M.proper W V (mapOverOpen X Y F N) (mapOverOpen_proper X Y F hF N)).toDualityFunctor
    (compFormIsometry (M.restrict W P a ha).toDualityFunctor
      (M.proper P W a haP).toDualityFunctor E)
  let e₂ := localPiecePushFormIsometry M X W P V
    (openSpaceInclusion X (mapPreimageOpen X Y F N)) a
    (openSpaceInclusion X (mapPreimageOpen X Y f N))
    (mapOverOpen X Y F N) (mapOverOpen X Y f N)
    (openSpaceInclusion_open X (mapPreimageOpen X Y F N)) ha
    (openSpaceInclusion_open X (mapPreimageOpen X Y f N))
    haP (mapOverOpen_proper X Y F hF N) (mapOverOpen_proper X Y f hf N)
    hbase hover ((T.inclusionDuality X).toDualityFunctor.mapForm A)
  let e₃ := geometryOpenPushFormIsometry T X Y P V f (mapOverOpen X Y f N)
    (openSpaceInclusion X (mapPreimageOpen X Y f N)) (openSpaceInclusion Y N)
    hf (mapOverOpen_proper X Y f hf N)
    (openSpaceInclusion_open X (mapPreimageOpen X Y f N))
    (openSpaceInclusion_open Y N) (mapOverOpen_pullback X Y f N) A
  exact formIsometryTrans e₁ (formIsometryTrans e₂ (formIsometrySymm e₃))

/-- Disjoint source gluing gives additive actual Witt pushforward, provided
the two independent geometric inputs are supplied. -/
theorem binarySupportWittPush_add {j : ℕ} (T : Geometry j)
    (hC : ClopenOrthogonalSplitting T.localTheory)
    (X Y : TestSpace) (hD : PunctureFormDetection T Y)
    (U V : Set X.top) (f g F : C(X.top, Y.top)) (b : Y.top)
    (hfP : IsProperMap f) (hgP : IsProperMap g) (hFP : IsProperMap F)
    (hd : Disjoint U V)
    (hf : ∀ x, x ∉ U → f x = b) (hg : ∀ x, x ∉ V → g x = b)
    (hFU : ∀ x, x ∈ U → F x = f x) (hFV : ∀ x, x ∈ V → F x = g x)
    (hFoff : ∀ x, x ∉ U → x ∉ V → F x = b)
    (A : (T.duality X).Form) :
    T.wittPush X Y F (wittClass (T.duality X) A) =
      T.wittPush X Y f (wittClass (T.duality X) A) +
      T.wittPush X Y g (wittClass (T.duality X) A) := by
  let N := puncturedOpen Y b
  let W := openSpace X (mapPreimageOpen X Y F N)
  let P := openSpace X (mapPreimageOpen X Y f N)
  let Q := openSpace X (mapPreimageOpen X Y g N)
  let Z := openSpace Y N
  let M := T.localTheory
  let p := binarySupportPreimagePartition X Y U V f g F b hd hf hg hFU hFV hFoff N
    (by change ¬ b ≠ b; exact fun h => h rfl)
  let E := coreFormOverOpen T X (mapPreimageOpen X Y F N) A
  let H := (M.proper W Z (mapOverOpen X Y F N) (mapOverOpen_proper X Y F hFP N))
  have hs := hC W P Q p.left p.right p.left_open p.right_open
    p.left_proper p.right_proper p.disjoint p.cover E
  have ht := nativeMapOrthogonal H.toDualityFunctor H.additive hs
  let ef := geometryPartitionPieceFormIsometry T X Y f F N hfP hFP p.left
    p.left_open p.left_proper p.left_inclusion p.left_map A
  let eg := geometryPartitionPieceFormIsometry T X Y g F N hgP hFP p.right
    p.right_open p.right_proper p.right_inclusion p.right_map A
  let eF := geometryOpenPushFormIsometry T X Y W Z F (mapOverOpen X Y F N)
    (openSpaceInclusion X (mapPreimageOpen X Y F N)) (openSpaceInclusion Y N)
    hFP (mapOverOpen_proper X Y F hFP N)
    (openSpaceInclusion_open X (mapPreimageOpen X Y F N))
    (openSpaceInclusion_open Y N) (mapOverOpen_pullback X Y F N) A
  let Af := (T.push X Y f).mapForm A
  let Ag := (T.push X Y g).mapForm A
  let B := orthogonalSumForm Af Ag
  have hB : Af.IsOrthogonalSum Ag B := orthogonalSumForm_isSum Af Ag
  have hiB := nativeMapOrthogonal (T.inclusionDuality Y).toDualityFunctor
    (T.inclusionDuality Y).additive hB
  have hrB := nativeMapOrthogonal
    (M.restrict Y Z (openSpaceInclusion Y N) (openSpaceInclusion_open Y N)).toDualityFunctor
    (M.restrict Y Z (openSpaceInclusion Y N) (openSpaceInclusion_open Y N)).additive hiB
  let e := formIsometryTrans eF
    (formIsometryTrans (orthogonalSumFormIsometry ht)
      (formIsometryTrans (orthogonalSumMapIsometry ef eg)
        (formIsometrySymm (orthogonalSumFormIsometry hrB))))
  have hclass := hD b ((T.push X Y F).mapForm A) B ⟨e⟩
  rw [T.wittPush_class, T.wittPush_class, T.wittPush_class]
  exact hclass.trans (nativeWittClass_orthogonal (T.duality Y) hB)

/-- The assembly specializes to the binary support hypothesis used by the
checked homotopy-group degree argument. -/
theorem sphere_binarySupportAdditivity {j : ℕ} (T : Geometry j)
    (hC : ClopenOrthogonalSplitting T.localTheory)
    (hD : PunctureFormDetection T (TestSpace.sphere (2 * j + 3))) :
    BinarySupportAdditivity (fun f => spherePush T f (sphereUnit T)) := by
  intro U V f g F b _hU _hV hd hf hg hFU hFV hFoff
  let X := TestSpace.sphere (2 * j + 3)
  letI : CompactSpace X.top := (sphereTest (2 * j + 3)).compact
  letI : T2Space X.top := testT2 X
  exact binarySupportWittPush_add T hC X X hD U V f g F b
    f.continuous.isProperMap g.continuous.isProperMap F.continuous.isProperMap
    hd hf hg hFU hFV hFoff T.orientation

/-- The two geometric inputs suffice for the actual integral degree law. -/
theorem sphere_unit_degree_of_splitting_and_detection {j : ℕ} (T : Geometry j)
    (hC : ClopenOrthogonalSplitting T.localTheory)
    (hD : PunctureFormDetection T (TestSpace.sphere (2 * j + 3)))
    (f : C(Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3),
      Submission.Lib.HS304LocalInterfaces.Sphere (2 * j + 3))) :
    spherePush T f (sphereUnit T) =
      Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) f • sphereUnit T :=
  sphere_unit_degree_of_binary_support_additivity T
    (sphere_binarySupportAdditivity T hC hD) f

end

end Submission.Obl.hs304_sphere_unit_degree
