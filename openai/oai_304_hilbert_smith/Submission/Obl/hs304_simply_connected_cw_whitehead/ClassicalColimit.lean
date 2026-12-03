-- Adapted from LOT session x0445, o123 branch x0445, commit 57e7e4d; Submission/Obl/hs304_cw_integral_em_homotopy_equiv/ClassicalColimit.lean
import Submission.Obl.hs304_simply_connected_cw_whitehead.ClassicalAttachment

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_simply_connected_cw_whitehead
namespace ClassicalCW

open Set Metric Topology CategoryTheory Limits
open _root_.TopCat

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable (C : Set X) [Topology.CWComplex C]

/-- A classical complex is the union of its finite dimensional skeleta. -/
def skInclusion (n : ℕ) : C(Sk C n, C) :=
  ⟨fun x => ⟨x, (Topology.CWComplex.skeletonLT C n).subset_complex x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

noncomputable def skCocone : Cocone (Functor.ofSequence (skSuccHom C)) where
  pt := _root_.TopCat.of C
  ι := NatTrans.ofSequence (fun n => ofHom (skInclusion C n)) (fun n => by
    simp only [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map, Category.comp_id]
    rfl)

/-- The coproduct of all skeleta maps onto the complex. -/
def skSum : (Σ n, Sk C n) → C := fun ⟨n, x⟩ => skInclusion C n x

theorem continuous_skSum : Continuous (skSum C) :=
  continuous_sigma (fun n => (skInclusion C n).continuous)

theorem surjective_skSum : Function.Surjective (skSum C) := by
  rintro ⟨x, hx⟩
  rw [← Topology.CWComplex.iUnion_skeletonLT_eq_complex (C := C)] at hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨n, x, hn⟩, rfl⟩

theorem isQuotientMap_skSum : IsQuotientMap (skSum C) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨surjective_skSum C, fun A => ⟨fun h => h.preimage (continuous_skSum C), fun h => ?_⟩⟩
  apply isClosed_of_characteristic C A
  intro n j
  exact h.preimage (show Continuous (fun x : closedBall (0 : Fin n → ℝ) 1 =>
      (⟨n + 1, skCharacteristic C (n + 1) n j (by omega) x⟩ : Σ n, Sk C n)) from
    continuous_sigmaMk.comp (skCharacteristic C (n + 1) n j (by omega)).continuous)

theorem skSequence_map_coe {n m : ℕ} (h : n ≤ m) (x : Sk C n) :
    Subtype.val (p := fun t : X => t ∈ Sk C m)
      (((Functor.ofSequence (skSuccHom C)).map (homOfLE h)) x) = x := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [show (homOfLE (Nat.le_refl n) : n ⟶ n) = 𝟙 n from rfl, CategoryTheory.Functor.map_id]
    rfl
  | succ m h ih =>
    rw [← homOfLE_comp h (Nat.le_succ m), CategoryTheory.Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ]
    exact ih

noncomputable def skColimitDesc (s : Cocone (Functor.ofSequence (skSuccHom C))) :
    _root_.TopCat.of C ⟶ s.pt := by
  let g : C((Σ n, Sk C n), s.pt) :=
    ⟨fun ⟨n, x⟩ => s.ι.app n x, continuous_sigma (fun n => (s.ι.app n).hom.continuous)⟩
  have hg : ∀ a b, skSum C a = skSum C b → g a = g b := by
    rintro ⟨n, x⟩ ⟨m, y⟩ h
    let k := max n m
    let x' : Sk C k := (Functor.ofSequence (skSuccHom C)).map (homOfLE (le_max_left n m)) x
    let y' : Sk C k := (Functor.ofSequence (skSuccHom C)).map (homOfLE (le_max_right n m)) y
    have hxy : x' = y' := by
      apply Subtype.ext
      exact (skSequence_map_coe C (le_max_left n m) x).trans
        ((congrArg (fun z : C => (z : X)) h).trans
          (skSequence_map_coe C (le_max_right n m) y).symm)
    have hx := ConcreteCategory.congr_hom (s.w (homOfLE (le_max_left n m))) x
    have hy := ConcreteCategory.congr_hom (s.w (homOfLE (le_max_right n m))) y
    change s.ι.app k x' = s.ι.app n x at hx
    change s.ι.app k y' = s.ι.app m y at hy
    exact hx.symm.trans ((congrArg (s.ι.app k) hxy).trans hy)
  exact ofHom (quotientDesc (skSum C) (isQuotientMap_skSum C) g hg)

theorem skColimitDesc_apply
    (s : Cocone (Functor.ofSequence (skSuccHom C))) (n : ℕ) (x : Sk C n) :
    (skColimitDesc C s).hom (skInclusion C n x) = (s.ι.app n).hom x := by
  simp only [skColimitDesc, hom_ofHom]
  exact quotientDesc_apply _ _ _ _ (⟨n, x⟩ : Σ n, Sk C n)

/-- The usual classical complex is the topological colimit of its skeleta. -/
noncomputable def skIsColimit : IsColimit (skCocone C) where
  desc := skColimitDesc C
  fac s n := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact skColimitDesc_apply C s n x
  uniq s f h := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    obtain ⟨⟨n, y⟩, rfl⟩ := surjective_skSum C x
    have hn := ConcreteCategory.congr_hom (h n) y
    exact hn.trans (skColimitDesc_apply C s n y).symm

end ClassicalCW
end Submission.Obl.hs304_simply_connected_cw_whitehead
