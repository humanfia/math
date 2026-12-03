-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/ConstantAcyclic/ExhaustionAcyclic.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/ConstantAcyclic/ExhaustionAcyclic.lean.
-- Adapted from this LOT tree, o201/session x0734, commit 2ffd69c,
-- Submission/Lib/HS304ConstantSheafAcyclic/ExhaustionAcyclic.lean.
-- Accepted o167 helpers are imported rather than copied.
-- Adapted from: here:o201, session x0734, commit f099211;
-- Submission/Obl/hs304_local_point_normalization/ExhaustionAcyclic.lean.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic.ConvexAcyclic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic

open Submission.Obl.hs304_compact_source_bounded

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

variable {X : TopCat.{0}}
  (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) X) ℤ)

/-- Positive cocycles have primitives on neighborhoods of this subset. -/
def PositivePrimitivesNear (Z : Set X) : Prop :=
  ∀ (p q : ℤ), p + 1 = q → 0 < q → ∀ (W : Opens X), Z ⊆ W →
    ∀ s : (I.X q).obj.obj (op W), IsCocycle I s →
      ∃ (V : Opens X) (hVW : V ≤ W), Z ⊆ V ∧ IsCoboundaryOn I p s V hVW

/-- A section over `U` is a primitive on a neighborhood of `Z`. -/
def IsPrimitiveNear {p q : ℤ} {U : Opens X} (s : (I.X q).obj.obj (op U))
    (Z : Set X) (a : (I.X p).obj.obj (op U)) : Prop :=
  ∃ (V : Opens X) (hVU : V ≤ U), Z ⊆ V ∧
    (I.X q).obj.map (homOfLE hVU).op ((I.d p q).hom.app (op U) a) =
      (I.X q).obj.map (homOfLE hVU).op s

/-- Two sections agree on a neighborhood of a subset. -/
def SectionsAgreeNear {p : ℤ} {U : Opens X} (Z : Set X)
    (a b : (I.X p).obj.obj (op U)) : Prop :=
  ∃ (V : Opens X) (hVU : V ≤ U), Z ⊆ V ∧
    (I.X p).obj.map (homOfLE hVU).op a = (I.X p).obj.map (homOfLE hVU).op b

variable {I}

/-- Flasqueness extends a local primitive to a section on its entire domain. -/
theorem exists_primitiveNear (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    {Z : Set X} (hnear : PositivePrimitivesNear I Z)
    {p q : ℤ} (hpq : p + 1 = q) (hq : 0 < q)
    (U : Opens X) (hZU : Z ⊆ U) (s : (I.X q).obj.obj (op U)) (hs : IsCocycle I s) :
    ∃ a : (I.X p).obj.obj (op U), IsPrimitiveNear I s Z a := by
  obtain ⟨V, hVU, hZV, t, ht⟩ := hnear p q hpq hq U hZU s hs
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).mp ((hfl p).epi (homOfLE hVU).op) t
  exact ⟨a, V, hVU, hZV, by rw [← d_res, ha, ht]⟩

/-- A primitive near the next stage of an exhaustion can be adjusted to
agree with the previous primitive near the preceding preconnected stage. -/
theorem improve_primitiveNear
    (ε : locallyConstantModuleSheaf ℝ X ⟶ I.X 0) (hε : ε ≫ I.d 0 1 = 0)
    (hzero : ∀ (W : Opens X) (s : (I.X 0).obj.obj (op W)),
      IsCocycle I s → ∃ f : LocallyConstant W ℝ, ε.hom.app (op W) f = s)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    {K L : Set X} (hKL : K ⊆ L) (hK : IsPreconnected K)
    (hnearK : PositivePrimitivesNear I K) (hnearL : PositivePrimitivesNear I L)
    {p q : ℤ} (hpq : p + 1 = q) (hq : 0 < q)
    (U : Opens X) (hLU : L ⊆ U) (s : (I.X q).obj.obj (op U)) (hs : IsCocycle I s)
    (a : (I.X p).obj.obj (op U)) (ha : IsPrimitiveNear I s K a) :
    ∃ b : (I.X p).obj.obj (op U), IsPrimitiveNear I s L b ∧ SectionsAgreeNear I K b a := by
  obtain ⟨b, Vb, hbU, hLVb, hb⟩ := exists_primitiveNear hfl hnearL hpq hq U hLU s hs
  obtain ⟨Va, haU, hKVa, ha⟩ := ha
  let D : Opens X := Va ⊓ Vb
  have hDU : D ≤ U := inf_le_left.trans haU
  have hKD : K ⊆ D := fun x hx => ⟨hKVa hx, hLVb (hKL hx)⟩
  let e : (I.X p).obj.obj (op D) :=
    (I.X p).obj.map (homOfLE hDU).op b - (I.X p).obj.map (homOfLE hDU).op a
  have hdb : (I.X q).obj.map (homOfLE hDU).op ((I.d p q).hom.app (op U) b) =
      (I.X q).obj.map (homOfLE hDU).op s := by
    simpa only [res_res] using congrArg ((I.X q).obj.map
      (homOfLE (show D ≤ Vb from inf_le_right)).op) hb
  have hda : (I.X q).obj.map (homOfLE hDU).op ((I.d p q).hom.app (op U) a) =
      (I.X q).obj.map (homOfLE hDU).op s := by
    simpa only [res_res] using congrArg ((I.X q).obj.map
      (homOfLE (show D ≤ Va from inf_le_left)).op) ha
  have he : IsCocycle I e := by
    intro r
    by_cases hr : p + 1 = r
    · have hrq : r = q := hr.symm.trans hpq
      rw [hrq]
      simp only [e, map_sub, d_res, hdb, hda, sub_self]
    · exact d_shape hr e
  by_cases hp : p = 0
  · subst p
    simp only [zero_add] at hpq
    subst q
    obtain ⟨c, V, hVD, hKV, hc⟩ :=
      zeroCocycle_constant_near_preconnected ε hzero K hK D hKD e he
    let b' : (I.X 0).obj.obj (op U) := b - constantSection ε U c
    refine ⟨b', ⟨Vb, hbU, hLVb, ?_⟩, V, hVD.trans hDU, hKV, ?_⟩
    · simpa only [b', map_sub, constantSection_cocycle ε hε U c 1, sub_zero] using hb
    · have hc' : (I.X 0).obj.map (homOfLE (hVD.trans hDU)).op b -
          (I.X 0).obj.map (homOfLE (hVD.trans hDU)).op a = constantSection ε V c := by
        simpa only [e, map_sub, res_res] using hc
      simp only [b', map_sub, constantSection_res]
      rw [← hc']
      abel
  · obtain ⟨V, hVD, hKV, c, hc⟩ := hnearK (p - 1) p (by ring) (by omega) D hKD e he
    have hVU : V ≤ U := hVD.trans hDU
    obtain ⟨c', hc'⟩ := (ModuleCat.epi_iff_surjective _).mp
      ((hfl (p - 1)).epi (homOfLE hVU).op) c
    let b' : (I.X p).obj.obj (op U) := b - (I.d (p - 1) p).hom.app (op U) c'
    refine ⟨b', ⟨Vb, hbU, hLVb, ?_⟩, V, hVU, hKV, ?_⟩
    · simpa only [b', map_sub, d_d, sub_zero] using hb
    · have hcorr : (I.X p).obj.map (homOfLE hVU).op ((I.d (p - 1) p).hom.app (op U) c') =
          (I.X p).obj.map (homOfLE hVU).op b - (I.X p).obj.map (homOfLE hVU).op a := by
        rw [← d_res, hc', hc]
        simp only [e, map_sub, res_res]
      simp only [b', map_sub, hcorr]
      abel

/-- Compatible adjustment along a countable exhaustion turns primitives
near its stages into a primitive on the whole open set. -/
theorem global_primitive_of_exhaustion
    (ε : locallyConstantModuleSheaf ℝ X ⟶ I.X 0) (hε : ε ≫ I.d 0 1 = 0)
    (hzero : ∀ (W : Opens X) (s : (I.X 0).obj.obj (op W)),
      IsCocycle I s → ∃ f : LocallyConstant W ℝ, ε.hom.app (op W) f = s)
    (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (K : ℕ → Set X) (hKmono : Monotone K) (hKconn : ∀ n, IsPreconnected (K n))
    (hnear : ∀ n, PositivePrimitivesNear I (K n))
    (U : Opens X) (hKU : ∀ n, K n ⊆ U)
    (V : ℕ → Opens X) (hVK : ∀ n, (V n : Set X) ⊆ K n) (hcover : U ≤ iSup V)
    {p q : ℤ} (hpq : p + 1 = q) (hq : 0 < q)
    (s : (I.X q).obj.obj (op U)) (hs : IsCocycle I s) :
    ∃ a : (I.X p).obj.obj (op U), (I.d p q).hom.app (op U) a = s := by
  classical
  let Good (n : ℕ) (a : (I.X p).obj.obj (op U)) := IsPrimitiveNear I s (K n) a
  obtain ⟨a₀, ha₀⟩ := exists_primitiveNear hfl (hnear 0) hpq hq U (hKU 0) s hs
  have step_exists (n : ℕ) (a : {a // Good n a}) :
      ∃ b : (I.X p).obj.obj (op U), Good (n + 1) b ∧ SectionsAgreeNear I (K n) b a.val :=
    improve_primitiveNear ε hε hzero hfl (hKmono (Nat.le_succ n)) (hKconn n)
      (hnear n) (hnear (n + 1)) hpq hq U (hKU (n + 1)) s hs a.val a.property
  let step (n : ℕ) (a : {a // Good n a}) :
      {b // Good (n + 1) b ∧ SectionsAgreeNear I (K n) b a.val} :=
    ⟨(step_exists n a).choose, (step_exists n a).choose_spec⟩
  let seq : ∀ n : ℕ, {a // Good n a} :=
    fun n => Nat.rec ⟨a₀, ha₀⟩ (fun n a => ⟨(step n a).val, (step n a).property.1⟩) n
  have hseq (n : ℕ) : SectionsAgreeNear I (K n) (seq (n + 1)).val (seq n).val :=
    (step n (seq n)).property.2
  have hVU (n : ℕ) : V n ≤ U := (hVK n).trans (hKU n)
  have agree : ∀ n m : ℕ, n ≤ m →
      (I.X p).obj.map (homOfLE (hVU n)).op (seq m).val =
        (I.X p).obj.map (homOfLE (hVU n)).op (seq n).val := by
    intro n m
    induction m with
    | zero =>
      intro hnm
      obtain rfl : n = 0 := by omega
      rfl
    | succ m ih =>
      intro hnm
      by_cases h : n = m + 1
      · subst n
        rfl
      · have hnm' : n ≤ m := by omega
        obtain ⟨O, hOU, hKO, heq⟩ := hseq m
        have hVO : V n ≤ O := (hVK n).trans ((hKmono hnm').trans hKO)
        have heq' := congrArg ((I.X p).obj.map (homOfLE hVO).op) heq
        have heq'' : (I.X p).obj.map (homOfLE (hVU n)).op (seq (m + 1)).val =
            (I.X p).obj.map (homOfLE (hVU n)).op (seq m).val := by
          simpa only [res_res] using heq'
        exact heq''.trans (ih hnm')
  let a (n : ℕ) : (I.X p).obj.obj (op (V n)) :=
    (I.X p).obj.map (homOfLE (hVU n)).op (seq n).val
  have hcompat : TopCat.Presheaf.IsCompatible (I.X p).obj V a := by
    intro n m
    change (I.X p).obj.map (homOfLE (inf_le_left : V n ⊓ V m ≤ V n)).op (a n) =
      (I.X p).obj.map (homOfLE (inf_le_right : V n ⊓ V m ≤ V m)).op (a m)
    rcases le_total n m with hnm | hmn
    · have heq := congrArg ((I.X p).obj.map
        (homOfLE (inf_le_left : V n ⊓ V m ≤ V n)).op) (agree n m hnm)
      simpa only [a, res_res] using heq.symm
    · have heq := congrArg ((I.X p).obj.map
        (homOfLE (inf_le_right : V n ⊓ V m ≤ V m)).op) (agree m n hmn)
      simpa only [a, res_res] using heq
  obtain ⟨t, ht, _⟩ := (I.X p).existsUnique_gluing' V U (fun n => homOfLE (hVU n)) hcover a hcompat
  refine ⟨t, ?_⟩
  apply (I.X q).eq_of_locally_eq' V U (fun n => homOfLE (hVU n)) hcover
  intro n
  obtain ⟨O, hOU, hKO, hn⟩ := (seq n).property
  have hVO : V n ≤ O := (hVK n).trans hKO
  have hn' : (I.X q).obj.map (homOfLE (hVU n)).op
      ((I.d p q).hom.app (op U) (seq n).val) =
        (I.X q).obj.map (homOfLE (hVU n)).op s := by
    simpa only [res_res] using congrArg ((I.X q).obj.map (homOfLE hVO).op) hn
  rw [← d_res, ht n]
  exact (d_res (I := I) (hVU n) (seq n).val).trans hn'

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.ConstantAcyclic
