-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/NumericalOrigin/LocalCohomology/SupportLine.lean. Original source credits are retained below.
-- Adapted from this LOT tree, obligation o225, session x0880, commit f239a3257911, Submission/Obl/hs304_euclidean_origin_costalk/LocalCohomology/SupportLine.lean.
-- Adapted from this LOT tree, o181/session x0840, commit 6d4f582,
-- Submission/Lib/HS304LocalCohomology/SupportLine.lean.
-- Inherited support induction is by session x0663 (b52fa39);
-- accepted o167 section bookkeeping is imported rather than copied.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology.SupportInduction

/-!
# The real line in the top degree of coordinate local cohomology

The support Mayer–Vietoris step retains a scalar coordinate as well as vanishing.
A coordinate on supported cocycles has exactly the supported boundaries as kernel.
Choosing two half-supported primitives raises that coordinate by one degree.
-/

set_option autoImplicit false

open CategoryTheory TopologicalSpace Opposite
open Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology

open Submission.Obl.hs304_compact_source_bounded

noncomputable section

variable {K : TopCat.{0}} {I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ}

/-- Cocycles whose sections vanish on the specified open set. -/
def supportedCocycles (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ)
    (O V : Opens K) (q : ℤ) : Submodule ℝ ((I.X q).obj.obj (op V)) where
  carrier := {s | VanishesOn I O s ∧ IsCocycle I s}
  zero_mem' := ⟨vanishesOn_zero, isCocycle_zero⟩
  add_mem' hs ht := ⟨hs.1.add ht.1, isCocycle_add hs.2 ht.2⟩
  smul_mem' r s hs := ⟨hs.1.smul r, fun q' => by rw [map_smul, hs.2 q', smul_zero]⟩

/-- A scalar coordinate identifying supported cohomology with the real line. -/
structure SupportCoordinate (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ)
    (O V : Opens K) (q : ℤ) where
  coord : supportedCocycles I O V q →ₗ[ℝ] ℝ
  surjective : Function.Surjective coord
  exact : ∀ s, coord s = 0 ↔ ∃ t : (I.X (q - 1)).obj.obj (op V),
    VanishesOn I O t ∧ (I.d (q - 1) q).hom.app (op V) t = s.val

variable {O P N V : Opens K} {j : ℤ}

lemma SupportCoordinate.eq_of_boundary_difference (D : SupportCoordinate I O V j)
    (s t : supportedCocycles I O V j)
    (h : ∃ b : (I.X (j - 1)).obj.obj (op V), VanishesOn I O b ∧
      (I.d (j - 1) j).hom.app (op V) b = s.val - t.val) : D.coord s = D.coord t := by
  have hz : D.coord (s - t) = 0 := (D.exact _).mpr h
  rw [map_sub, sub_eq_zero] at hz
  exact hz

/-- Two primitives of a section, vanishing on the opposite coordinate halves. -/
structure HalfPrimitives (I : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℝ) K) ℤ)
    (O P N V : Opens K) (j : ℤ) (u : (I.X (j + 1)).obj.obj (op V)) where
  left : (I.X j).obj.obj (op V)
  right : (I.X j).obj.obj (op V)
  left_support : VanishesOn I (O ⊔ N) left
  right_support : VanishesOn I (O ⊔ P) right
  left_d : (I.d j (j + 1)).hom.app (op V) left = u
  right_d : (I.d j (j + 1)).hom.app (op V) right = u

def HalfPrimitives.difference {u : (I.X (j + 1)).obj.obj (op V)}
    (a : HalfPrimitives I O P N V j u) : supportedCocycles I O V j :=
  ⟨a.left - a.right, (a.left_support.mono le_sup_left).sub
    (a.right_support.mono le_sup_left),
    isCocycle_of_d_eq rfl (a.left_d.trans a.right_d.symm)⟩

lemma exists_halfPrimitives (hA₁ : AcyclicOff I (O ⊔ N) V)
    (hA₂ : AcyclicOff I (O ⊔ P) V)
    (u : supportedCocycles I (O ⊔ (P ⊔ N)) V (j + 1)) :
    Nonempty (HalfPrimitives I O P N V j u.val) := by
  obtain ⟨a₁, ha₁, hd₁⟩ := hA₁ j (j + 1) rfl u.val
    (u.property.1.mono (sup_le_sup_left le_sup_right _)) u.property.2
  obtain ⟨a₂, ha₂, hd₂⟩ := hA₂ j (j + 1) rfl u.val
    (u.property.1.mono (sup_le_sup_left le_sup_left _)) u.property.2
  exact ⟨⟨a₁, a₂, ha₁, ha₂, hd₁, hd₂⟩⟩

/-- The preceding scalar coordinate does not depend on the half-primitives. -/
lemma coordinate_independent (D : SupportCoordinate I O V j)
    (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V)
    {u : (I.X (j + 1)).obj.obj (op V)}
    (a b : HalfPrimitives I O P N V j u) :
    D.coord a.difference = D.coord b.difference := by
  obtain ⟨c₁, hc₁, hd₁⟩ := hA₁ (j - 1) j (by ring) (a.left - b.left)
    (a.left_support.sub b.left_support)
    (isCocycle_of_d_eq rfl (a.left_d.trans b.left_d.symm))
  obtain ⟨c₂, hc₂, hd₂⟩ := hA₂ (j - 1) j (by ring) (a.right - b.right)
    (a.right_support.sub b.right_support)
    (isCocycle_of_d_eq rfl (a.right_d.trans b.right_d.symm))
  apply D.eq_of_boundary_difference
  refine ⟨c₁ - c₂, (hc₁.mono le_sup_left).sub (hc₂.mono le_sup_left), ?_⟩
  rw [map_sub, hd₁, hd₂]
  change a.left - b.left - (a.right - b.right) =
    (a.left - a.right) - (b.left - b.right)
  abel

def chosenHalfPrimitives (hA₁ : AcyclicOff I (O ⊔ N) V)
    (hA₂ : AcyclicOff I (O ⊔ P) V)
    (u : supportedCocycles I (O ⊔ (P ⊔ N)) V (j + 1)) :
    HalfPrimitives I O P N V j u.val :=
  Classical.choice (exists_halfPrimitives hA₁ hA₂ u)

/-- The scalar of the difference of two half-primitives, as a linear map. -/
def supportConnectingCoordinate (D : SupportCoordinate I O V j)
    (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V) :
    supportedCocycles I (O ⊔ (P ⊔ N)) V (j + 1) →ₗ[ℝ] ℝ where
  toFun u := D.coord (chosenHalfPrimitives hA₁ hA₂ u).difference
  map_add' u v := by
    let a := chosenHalfPrimitives hA₁ hA₂ u
    let b := chosenHalfPrimitives hA₁ hA₂ v
    let c : HalfPrimitives I O P N V j (u + v).val :=
      ⟨a.left + b.left, a.right + b.right, a.left_support.add b.left_support,
        a.right_support.add b.right_support,
        by rw [map_add, a.left_d, b.left_d]; rfl,
        by rw [map_add, a.right_d, b.right_d]; rfl⟩
    rw [coordinate_independent D hA₁ hA₂ _ c]
    have hc : c.difference = a.difference + b.difference := by
      apply Subtype.ext
      change (a.left + b.left) - (a.right + b.right) =
        (a.left - a.right) + (b.left - b.right)
      abel
    rw [hc, map_add]
  map_smul' r u := by
    let a := chosenHalfPrimitives hA₁ hA₂ u
    let c : HalfPrimitives I O P N V j (r • u).val :=
      ⟨r • a.left, r • a.right, a.left_support.smul r, a.right_support.smul r,
        by rw [map_smul, a.left_d]; rfl,
        by rw [map_smul, a.right_d]; rfl⟩
    rw [coordinate_independent D hA₁ hA₂ _ c]
    have hc : c.difference = r • a.difference := by
      apply Subtype.ext
      exact smul_sub r a.left a.right |>.symm
    rw [hc, map_smul]
    rfl

lemma supportConnectingCoordinate_apply (D : SupportCoordinate I O V j)
    (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V)
    (u : supportedCocycles I (O ⊔ (P ⊔ N)) V (j + 1))
    (a : HalfPrimitives I O P N V j u.val) :
    supportConnectingCoordinate D hA₁ hA₂ u = D.coord a.difference :=
  coordinate_independent D hA₁ hA₂ _ a

theorem supportConnectingCoordinate_surjective (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hPN : P ⊓ N = ⊥) (D : SupportCoordinate I O V j)
    (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V) :
    Function.Surjective (supportConnectingCoordinate D hA₁ hA₂) := by
  intro r
  obtain ⟨s, hs⟩ := D.surjective r
  obtain ⟨a₁, a₂, ha₁, ha₂, ha⟩ := exists_mv_split hfl
    (O₁ := O ⊔ N) (O₂ := O ⊔ P) s.val (s.property.1.mono (inf_halves_le hPN))
  have hd : (I.d j (j + 1)).hom.app (op V) a₁ =
      (I.d j (j + 1)).hom.app (op V) a₂ := by
    have hc := s.property.2 (j + 1)
    rw [ha, map_sub, sub_eq_zero] at hc
    exact hc
  let u : supportedCocycles I (O ⊔ (P ⊔ N)) V (j + 1) :=
    ⟨(I.d j (j + 1)).hom.app (op V) a₁,
      (VanishesOn.sup ha₁.d (by rw [hd]; exact ha₂.d)).mono le_sup_halves,
      isCocycle_d _⟩
  let a : HalfPrimitives I O P N V j u.val := ⟨a₁, a₂, ha₁, ha₂, rfl, hd.symm⟩
  refine ⟨u, ?_⟩
  rw [supportConnectingCoordinate_apply D hA₁ hA₂ u a]
  have he : a.difference = s := by
    apply Subtype.ext
    exact ha.symm
  rw [he, hs]

theorem supportConnectingCoordinate_eq_zero_iff (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hPN : P ⊓ N = ⊥) (D : SupportCoordinate I O V j)
    (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V)
    (u : supportedCocycles I (O ⊔ (P ⊔ N)) V (j + 1)) :
    supportConnectingCoordinate D hA₁ hA₂ u = 0 ↔
      ∃ t : (I.X j).obj.obj (op V), VanishesOn I (O ⊔ (P ⊔ N)) t ∧
        (I.d j (j + 1)).hom.app (op V) t = u.val := by
  constructor
  · intro hu
    let a := chosenHalfPrimitives hA₁ hA₂ u
    have hz : D.coord a.difference = 0 := hu
    obtain ⟨b, hb, hdb⟩ := (D.exact _).mp hz
    obtain ⟨t, ht, b₁, rfl⟩ := glue_halves hfl hPN a.left_support a.right_support hb hdb
    refine ⟨_, ht, ?_⟩
    rw [map_sub, d_d, sub_zero, a.left_d]
  · rintro ⟨t, ht, hdt⟩
    let a : HalfPrimitives I O P N V j u.val :=
      ⟨t, t, ht.mono (sup_le_sup_left le_sup_right _),
        ht.mono (sup_le_sup_left le_sup_left _), hdt, hdt⟩
    rw [supportConnectingCoordinate_apply D hA₁ hA₂ u a]
    have ha : a.difference = 0 := by
      apply Subtype.ext
      exact sub_self t
    rw [ha, map_zero]

/-- The support Mayer–Vietoris connecting isomorphism, in scalar-coordinate form. -/
def stepSupportCoordinate (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (hPN : P ⊓ N = ⊥) (D : SupportCoordinate I O V j)
    (hA₁ : AcyclicOff I (O ⊔ N) V) (hA₂ : AcyclicOff I (O ⊔ P) V) :
    SupportCoordinate I (O ⊔ (P ⊔ N)) V (j + 1) where
  coord := supportConnectingCoordinate D hA₁ hA₂
  surjective := supportConnectingCoordinate_surjective hfl hPN D hA₁ hA₂
  exact u := by
    have he : j + 1 - 1 = j := by omega
    change supportConnectingCoordinate D hA₁ hA₂ u = 0 ↔
      ∃ t : (I.X (j + 1 - 1)).obj.obj (op V), VanishesOn I (O ⊔ (P ⊔ N)) t ∧
        (I.d (j + 1 - 1) (j + 1)).hom.app (op V) t = u.val
    rw [he]
    exact supportConnectingCoordinate_eq_zero_iff hfl hPN D hA₁ hA₂ u

/-- Iterating the support connecting isomorphism preserves the nonzero real line.
The acyclicity of the two half-supports is supplied by `half_vanishing` from the
vanishing and restriction parts of `supports_induction`. -/
theorem supports_coordinate_induction (hfl : ∀ n : ℤ, (I.X n).IsFlasque)
    (Pos Neg : ℕ → Opens K) (hPN : ∀ j, Pos j ⊓ Neg j = ⊥)
    (Adm : ℕ → Opens K → Prop)
    (hA : ∀ j V, Adm (j + 1) V → Adm j V)
    (hhalf : ∀ j V, Adm (j + 1) V →
      AcyclicOff I (coordOpens Pos Neg j ⊔ Neg j) V ∧
        AcyclicOff I (coordOpens Pos Neg j ⊔ Pos j) V)
    (hbase : ∀ V, Adm 0 V → Nonempty (SupportCoordinate I ⊥ V 0)) :
    ∀ j V, Adm j V → Nonempty (SupportCoordinate I (coordOpens Pos Neg j) V j) := by
  intro j
  induction j with
  | zero => exact hbase
  | succ j ih =>
    intro V hV
    obtain ⟨D⟩ := ih V (hA j V hV)
    obtain ⟨h₁, h₂⟩ := hhalf j V hV
    have hcast : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by omega
    rw [hcast]
    exact ⟨stepSupportCoordinate hfl (hPN j) D h₁ h₂⟩

/-- A surjective scalar coordinate on cycles with boundary kernel gives
an isomorphism of the actual categorical homology with the real line. -/
def scalarHomologyEquiv (S : ShortComplex (ModuleCat.{0} ℝ))
    (c : LinearMap.ker S.g.hom →ₗ[ℝ] ℝ) (hc : Function.Surjective c)
    (hker : LinearMap.ker c = S.moduleCatToCycles.range) : S.homology ≃ₗ[ℝ] ℝ :=
  S.moduleCatHomologyIso.toLinearEquiv.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (c.quotKerEquivOfSurjective hc))

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.NumericalOrigin.LocalCohomology
