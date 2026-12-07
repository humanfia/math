import Submission.Obl.hs304_semialgebraic_regular_thick_closure.ExtensionStep
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Generic regularity of actual derived sheaves

`RegOn A W` says that the actual bounded-below derived real sheaf `A` has
bounded cohomology at the points of `W`, and that each cohomology sheaf is
constant on `W` with finite-dimensional stalks. For a family of "balls"
(nonempty preconnected opens, inside every nonempty open), `GenReg` says that
every nonempty open contains a ball on which `A` is regular.

`GenReg` contains zero and is stable under isomorphisms, shifts, extensions
(distinguished triangles) and retracts. Hence it holds on the whole
triangulated envelope of any class of objects on which it holds, and finitely
many such objects are regular on one common ball inside any nonempty open.
-/

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_regular_thick_closure

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt
open scoped ZeroObject

noncomputable section

local instance regularityDerivedChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X

variable {X : TopCat.{0}}

/-- Bounded, finite constant cohomology on `W`. -/
def RegOn (A : Ambient X) (W : Opens X) : Prop :=
  (∃ a b : ℤ, ∀ r : ℤ, r < a ∨ b < r → ∀ x : X, x ∈ W →
    Subsingleton ((cohomologySheaf X A r).presheaf.stalk x)) ∧
  ∀ r : ℤ, IsConstOn (cohomologySheaf X A r) W

theorem RegOn.mono {A : Ambient X} {W W' : Opens X} (h : RegOn A W) (hW : W' ≤ W) :
    RegOn A W' := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := h
  exact ⟨⟨a, b, fun r hr x hx => hab r hr x (hW hx)⟩, fun r => (hc r).mono hW⟩

/-- Cohomology sheaves of isomorphic objects are isomorphic. -/
def cohomologySheafIso {A B : Ambient X} (e : A ≅ B) (r : ℤ) :
    cohomologySheaf X A r ≅ cohomologySheaf X B r :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r).mapIso e

theorem stalk_subsingleton_of_iso {F G : RealSheaf X} (e : F ≅ G) (x : X)
    (h : Subsingleton (F.presheaf.stalk x)) : Subsingleton (G.presheaf.stalk x) := by
  constructor
  intro u v
  have hu : u = stalkL e.hom x (stalkL e.inv x u) := by
    rw [← stalkL_comp, e.inv_hom_id, stalkL_id]
  have hv : v = stalkL e.hom x (stalkL e.inv x v) := by
    rw [← stalkL_comp, e.inv_hom_id, stalkL_id]
  rw [hu, hv, Subsingleton.elim (stalkL e.inv x u) (stalkL e.inv x v)]

theorem RegOn.ofIso {A B : Ambient X} {W : Opens X} (h : RegOn A W) (e : A ≅ B) :
    RegOn B W := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := h
  exact ⟨⟨a, b, fun r hr x hx => stalk_subsingleton_of_iso (cohomologySheafIso e r) x
    (hab r hr x hx)⟩, fun r => (hc r).ofIso (cohomologySheafIso e r)⟩

theorem regOn_of_isZero {A : Ambient X} (hA : IsZero A) (W : Opens X) : RegOn A W := by
  have hz : ∀ r, IsZero (cohomologySheaf X A r) := fun r =>
    Functor.map_isZero (DerivedCategory.Plus.homologyFunctor (RealSheaf X) r) hA
  exact ⟨⟨0, 0, fun r _ x _ => stalk_subsingleton_of_isZero (hz r) x⟩,
    fun r => isConstOn_of_isZero (hz r) W⟩

/-- The cohomology of a shift is a shifted cohomology. -/
def cohomologySheafShiftIso (A : Ambient X) (n r : ℤ) :
    cohomologySheaf X ((shiftFunctor (Ambient X) n).obj A) r ≅
      cohomologySheaf X A (r + n) :=
  ((DerivedCategory.Plus.homologyFunctor (RealSheaf X) 0).shiftIso n r (r + n)
    (by ring)).app A

theorem RegOn.shift {A : Ambient X} {W : Opens X} (h : RegOn A W) (n : ℤ) :
    RegOn ((shiftFunctor (Ambient X) n).obj A) W := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := h
  refine ⟨⟨a - n, b - n, fun r hr x hx => ?_⟩, fun r => ?_⟩
  · refine stalk_subsingleton_of_iso (cohomologySheafShiftIso A n r).symm x
      (hab (r + n) ?_ x hx)
    omega
  · exact (hc (r + n)).ofIso (cohomologySheafShiftIso A n r).symm

/-- Exactness of a short complex of sheaves, on stalks. -/
theorem stalk_exact {S : ShortComplex (RealSheaf X)} (hS : S.Exact) (x : X)
    (v : S.X₂.presheaf.stalk x) (hv : stalkL S.g x v = 0) : ∃ u, stalkL S.f x u = v := by
  have h := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS x
  exact (ShortComplex.moduleCat_exact_iff _).mp h v hv

section Triangle

variable (T : Triangle (Ambient X)) (hT : T ∈ distTriang (Ambient X))

/-- The image triangle in the unbounded derived category. -/
abbrev plusTriangle : Triangle (DerivedCategory (RealSheaf X)) :=
  DerivedCategory.Plus.ι.mapTriangle.obj T

include hT in
theorem plusTriangle_distinguished : plusTriangle T ∈ distTriang _ :=
  DerivedCategory.Plus.ι.map_distinguished T hT

/-- The connecting map of the cohomology sequence. -/
def connecting (q₀ q₁ : ℤ) (h : q₀ + 1 = q₁) :
    cohomologySheaf X T.obj₃ q₀ ⟶ cohomologySheaf X T.obj₁ q₁ :=
  DerivedCategory.HomologySequence.δ (plusTriangle T) q₀ q₁ h

/-- The map induced on cohomology. -/
abbrev hmap {A B : Ambient X} (f : A ⟶ B) (q : ℤ) :
    cohomologySheaf X A q ⟶ cohomologySheaf X B q :=
  (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map f

include hT in
theorem connecting_comp (q₀ q₁ : ℤ) (h : q₀ + 1 = q₁) :
    connecting T q₀ q₁ h ≫ hmap T.mor₁ q₁ = 0 :=
  DerivedCategory.HomologySequence.δ_comp _ (plusTriangle_distinguished T hT) q₀ q₁ h

include hT in
theorem comp_connecting (q₀ q₁ : ℤ) (h : q₀ + 1 = q₁) :
    hmap T.mor₂ q₀ ≫ connecting T q₀ q₁ h = 0 :=
  DerivedCategory.HomologySequence.comp_δ _ (plusTriangle_distinguished T hT) q₀ q₁ h

include hT in
theorem hmap_comp (q : ℤ) : hmap T.mor₁ q ≫ hmap T.mor₂ q = 0 := by
  show (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map T.mor₁ ≫
    (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map T.mor₂ = 0
  rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero]

include hT in
theorem exact_at₁ (q₀ q₁ : ℤ) (h : q₀ + 1 = q₁) (x : X)
    (v : (cohomologySheaf X T.obj₁ q₁).presheaf.stalk x)
    (hv : stalkL (hmap T.mor₁ q₁) x v = 0) :
    ∃ u, stalkL (connecting T q₀ q₁ h) x u = v :=
  stalk_exact (DerivedCategory.HomologySequence.exact₁ _ (plusTriangle_distinguished T hT)
    q₀ q₁ h) x v hv

include hT in
theorem exact_at₂ (q : ℤ) (x : X)
    (v : (cohomologySheaf X T.obj₂ q).presheaf.stalk x)
    (hv : stalkL (hmap T.mor₂ q) x v = 0) :
    ∃ u, stalkL (hmap T.mor₁ q) x u = v :=
  stalk_exact (DerivedCategory.HomologySequence.exact₂ _ (plusTriangle_distinguished T hT) q)
    x v hv

include hT in
theorem exact_at₃ (q₀ q₁ : ℤ) (h : q₀ + 1 = q₁) (x : X)
    (v : (cohomologySheaf X T.obj₃ q₀).presheaf.stalk x)
    (hv : stalkL (connecting T q₀ q₁ h) x v = 0) :
    ∃ u, stalkL (hmap T.mor₂ q₀) x u = v :=
  stalk_exact (DerivedCategory.HomologySequence.exact₃ _ (plusTriangle_distinguished T hT)
    q₀ q₁ h) x v hv

include hT in
/-- One degree of the extension step. -/
theorem extension_degree {W : Opens X} (hW : IsPreconnected (W : Set X))
    (h₁ : RegOn T.obj₁ W) (h₃ : RegOn T.obj₃ W) (q : ℤ) (x₀ : X) (hx₀ : x₀ ∈ W) :
    ∃ N : Opens X, x₀ ∈ N ∧ N ≤ W ∧
      ∀ W' : Opens X, W' ≤ N → IsConstOn (cohomologySheaf X T.obj₂ q) W' :=
  isConstOn_of_exact hW (connecting T (q - 1) q (by ring)) (hmap T.mor₁ q) (hmap T.mor₂ q)
    (connecting T q (q + 1) rfl) (connecting_comp T hT _ _ _) (hmap_comp T hT q)
    (comp_connecting T hT _ _ _)
    (fun x _ v hv => exact_at₁ T hT _ _ _ x v hv)
    (fun x _ v hv => exact_at₂ T hT q x v hv)
    (fun x _ v hv => exact_at₃ T hT _ _ _ x v hv)
    (h₃.2 (q - 1)) (h₁.2 q) (h₃.2 q) (h₁.2 (q + 1)) x₀ hx₀

include hT in
/-- The middle term has zero cohomology stalks where both outer terms do. -/
theorem extension_stalk_subsingleton (q : ℤ) (x : X)
    (h₁ : Subsingleton ((cohomologySheaf X T.obj₁ q).presheaf.stalk x))
    (h₃ : Subsingleton ((cohomologySheaf X T.obj₃ q).presheaf.stalk x)) :
    Subsingleton ((cohomologySheaf X T.obj₂ q).presheaf.stalk x) := by
  constructor
  intro u v
  suffices h : ∀ w : (cohomologySheaf X T.obj₂ q).presheaf.stalk x, w = 0 by
    rw [h u, h v]
  intro w
  obtain ⟨u', hu'⟩ := exact_at₂ T hT q x w (Subsingleton.elim _ _)
  rw [← hu', Subsingleton.elim u' 0, map_zero]

end Triangle

/-- A family of balls: nonempty preconnected opens, found inside every nonempty open. -/
structure BallFamily (X : TopCat.{0}) where
  balls : Set (Opens X)
  nonempty : ∀ W ∈ balls, (W : Set X).Nonempty
  preconnected : ∀ W ∈ balls, IsPreconnected (W : Set X)
  exists_le : ∀ V : Opens X, (V : Set X).Nonempty → ∃ W ∈ balls, W ≤ V

/-- Every nonempty open contains a ball on which the object is regular. -/
def GenReg (B : BallFamily X) (A : Ambient X) : Prop :=
  ∀ V : Opens X, (V : Set X).Nonempty → ∃ W ∈ B.balls, W ≤ V ∧ RegOn A W

variable (B : BallFamily X)

theorem genReg_of_isZero {A : Ambient X} (hA : IsZero A) : GenReg B A := by
  intro V hV
  obtain ⟨W, hW, hWV⟩ := B.exists_le V hV
  exact ⟨W, hW, hWV, regOn_of_isZero hA W⟩

theorem GenReg.ofIso {A A' : Ambient X} (h : GenReg B A) (e : A ≅ A') : GenReg B A' := by
  intro V hV
  obtain ⟨W, hW, hWV, hA⟩ := h V hV
  exact ⟨W, hW, hWV, hA.ofIso e⟩

theorem GenReg.shift {A : Ambient X} (h : GenReg B A) (n : ℤ) :
    GenReg B ((shiftFunctor (Ambient X) n).obj A) := by
  intro V hV
  obtain ⟨W, hW, hWV, hA⟩ := h V hV
  exact ⟨W, hW, hWV, hA.shift n⟩

/-- The extension step: regularity of the outer terms of a distinguished triangle
gives regularity of the middle term on a smaller ball. -/
theorem GenReg.ext₂ (T : Triangle (Ambient X)) (hT : T ∈ distTriang (Ambient X))
    (h₁ : GenReg B T.obj₁) (h₃ : GenReg B T.obj₃) : GenReg B T.obj₂ := by
  intro V hV
  obtain ⟨W₁, hW₁, hW₁V, hr₁⟩ := h₁ V hV
  obtain ⟨W₂, hW₂, hW₂W₁, hr₃⟩ := h₃ W₁ (B.nonempty W₁ hW₁)
  obtain ⟨a₁, b₁, hab₁⟩ := (hr₁.mono hW₂W₁).1
  obtain ⟨a₃, b₃, hab₃⟩ := hr₃.1
  set a := min a₁ a₃
  set b := max b₁ b₃
  -- degrees outside `[a, b]` vanish on `W₂`, hence on every smaller open set
  have hout : ∀ q : ℤ, q < a ∨ b < q → ∀ x : X, x ∈ W₂ →
      Subsingleton ((cohomologySheaf X T.obj₂ q).presheaf.stalk x) := by
    intro q hq x hx
    refine extension_stalk_subsingleton T hT q x (hab₁ q ?_ x hx) (hab₃ q ?_ x hx)
    · rcases hq with hq | hq
      · left; exact lt_of_lt_of_le hq (min_le_left _ _)
      · right; exact lt_of_le_of_lt (le_max_left _ _) hq
    · rcases hq with hq | hq
      · left; exact lt_of_lt_of_le hq (min_le_right _ _)
      · right; exact lt_of_le_of_lt (le_max_right _ _) hq
  -- shrink once for each degree in `[a, b]`
  have key : ∀ k : ℕ, ∃ W ∈ B.balls, W ≤ W₂ ∧
      ∀ q : ℤ, q < a + k → IsConstOn (cohomologySheaf X T.obj₂ q) W := by
    intro k
    induction k with
    | zero =>
      refine ⟨W₂, hW₂, le_rfl, fun q hq => isConstOn_of_stalk_subsingleton fun x hx => ?_⟩
      exact hout q (Or.inl (by simpa using hq)) x hx
    | succ k ih =>
      obtain ⟨W, hW, hWW₂, hcW⟩ := ih
      obtain ⟨x₀, hx₀⟩ := B.nonempty W hW
      obtain ⟨N, hxN, hNW, hN⟩ := extension_degree T hT (B.preconnected W hW)
        (hr₁.mono (hWW₂.trans hW₂W₁)) (hr₃.mono hWW₂) (a + k) x₀ hx₀
      obtain ⟨W', hW', hW'N⟩ := B.exists_le N ⟨x₀, hxN⟩
      refine ⟨W', hW', (hW'N.trans hNW).trans hWW₂, fun q hq => ?_⟩
      by_cases hqk : q < a + k
      · exact (hcW q hqk).mono (hW'N.trans hNW)
      · have : q = a + k := by push_cast at hq; omega
        rw [this]
        exact hN W' hW'N
  obtain ⟨W, hW, hWW₂, hcW⟩ := key (b - a + 1).toNat
  refine ⟨W, hW, (hWW₂.trans hW₂W₁).trans hW₁V, ⟨a, b, fun q hq x hx => hout q hq x (hWW₂ hx)⟩,
    fun q => ?_⟩
  by_cases hqb : q ≤ b
  · by_cases hqa : a ≤ q
    · apply hcW q
      have : ((b - a + 1).toNat : ℤ) = b - a + 1 := Int.toNat_of_nonneg (by omega)
      rw [this]
      omega
    · exact isConstOn_of_stalk_subsingleton fun x hx =>
        hout q (Or.inl (by omega)) x (hWW₂ hx)
  · exact isConstOn_of_stalk_subsingleton fun x hx =>
      hout q (Or.inr (by omega)) x (hWW₂ hx)

/-- Retracts of regular objects are regular on the same ball. -/
theorem RegOn.ofRetract {A Y : Ambient X} {W : Opens X} (hW : IsPreconnected (W : Set X))
    (r : Retract A Y) (h : RegOn Y W) : RegOn A W := by
  obtain ⟨⟨a, b, hab⟩, hc⟩ := h
  have hret : ∀ q, hmap r.i q ≫ hmap r.r q = 𝟙 _ := fun q => by
    show (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map r.i ≫
      (DerivedCategory.Plus.homologyFunctor (RealSheaf X) q).map r.r = 𝟙 _
    rw [← Functor.map_comp, r.retract, CategoryTheory.Functor.map_id]
  refine ⟨⟨a, b, fun q hq x hx => ?_⟩, fun q => ?_⟩
  · have := hab q hq x hx
    constructor
    intro u v
    have hu : u = stalkL (hmap r.r q) x (stalkL (hmap r.i q) x u) := by
      rw [← stalkL_comp, hret, stalkL_id]
    have hv : v = stalkL (hmap r.r q) x (stalkL (hmap r.i q) x v) := by
      rw [← stalkL_comp, hret, stalkL_id]
    rw [hu, hv, Subsingleton.elim (stalkL (hmap r.i q) x u) (stalkL (hmap r.i q) x v)]
  · exact isConstOn_of_retract hW (hmap r.i q) (hmap r.r q) (hret q) (hc q)

theorem GenReg.ofRetract {A Y : Ambient X} (r : Retract A Y) (h : GenReg B Y) :
    GenReg B A := by
  intro V hV
  obtain ⟨W, hW, hWV, hY⟩ := h V hV
  exact ⟨W, hW, hWV, hY.ofRetract (B.preconnected W hW) r⟩

/-- `GenReg` as an object property. -/
def genRegProperty : ObjectProperty (Ambient X) := fun A => GenReg B A

theorem genRegProperty_isClosedUnderIsomorphisms :
    (genRegProperty B).IsClosedUnderIsomorphisms where
  of_iso e h := GenReg.ofIso B h e

theorem genRegProperty_isTriangulated : (genRegProperty B).IsTriangulated := by
  have := genRegProperty_isClosedUnderIsomorphisms B
  have h₀ : (genRegProperty B).ContainsZero :=
    ⟨⟨0, isZero_zero _, genReg_of_isZero B (isZero_zero _)⟩⟩
  have h₁ : (genRegProperty B).IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n => { le_shift := fun _ h => GenReg.shift B h n } }
  have h₂ : (genRegProperty B).IsTriangulatedClosed₂ :=
    ObjectProperty.IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => GenReg.ext₂ B T hT h₁ h₃
  exact { }

theorem genRegProperty_isStableUnderRetracts : (genRegProperty B).IsStableUnderRetracts where
  of_retract r h := GenReg.ofRetract B r h

/-- Generic regularity passes from a class of objects to its triangulated envelope. -/
theorem genReg_of_triangEnvelope (P : ObjectProperty (Ambient X))
    (hP : ∀ A, P A → GenReg B A) (A : Ambient X) (hA : P.triangEnvelope A) :
    GenReg B A := by
  have := genRegProperty_isTriangulated B
  have := genRegProperty_isStableUnderRetracts B
  exact ((ObjectProperty.triangEnvelope_le_iff P (Q := genRegProperty B)).mpr hP) A hA

/-- Finitely many generically regular objects are regular on one common ball inside any
nonempty open set. -/
theorem exists_common_ball {ι : Type*} (O : Finset ι) (A : ι → Ambient X)
    (hO : ∀ i ∈ O, GenReg B (A i)) (V : Opens X) (hV : (V : Set X).Nonempty) :
    ∃ W ∈ B.balls, W ≤ V ∧ ∀ i ∈ O, RegOn (A i) W := by
  classical
  induction O using Finset.induction_on generalizing V with
  | empty =>
    obtain ⟨W, hW, hWV⟩ := B.exists_le V hV
    exact ⟨W, hW, hWV, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert i O hiO ih =>
    obtain ⟨W₀, hW₀, hW₀V, hO₀⟩ := ih (fun k hk => hO k (Finset.mem_insert_of_mem hk)) V hV
    obtain ⟨W, hW, hWW₀, hAi⟩ := hO i (Finset.mem_insert_self i O) W₀ (B.nonempty W₀ hW₀)
    refine ⟨W, hW, hWW₀.trans hW₀V, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hAi
    · exact (hO₀ k hk).mono hWW₀

end

end Submission.Obl.hs304_semialgebraic_regular_thick_closure
