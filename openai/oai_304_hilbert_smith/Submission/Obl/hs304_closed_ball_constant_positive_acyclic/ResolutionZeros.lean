import Submission.Obl.hs304_closed_ball_constant_positive_acyclic.SliceAcyclic
import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison
import Submission.Lib.HS304SheafCharacters.ModuleSheafExactSections

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Submission.Obl.hs304_closed_ball_constant_positive_acyclic

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters
open Submission.Obl.hs304_compact_source_bounded

noncomputable section

/-- A locally constant function is constant on a neighbourhood of a preconnected subset. -/
lemma locallyConstant_eq_const_near_preconnected {X : Type} [TopologicalSpace X]
    (W : Opens X) (f : LocallyConstant W ℝ) (Z : Set X) (hZ : IsPreconnected Z)
    (hZW : Z ⊆ (W : Set X)) :
    ∃ (r : ℝ) (V : Opens X) (hVW : V ≤ W), Z ⊆ (V : Set X) ∧
      ∀ x : V, f ⟨x.val, hVW x.property⟩ = r := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, ⊥, bot_le, Set.empty_subset _, fun x => False.elim x.property⟩
  letI : PreconnectedSpace Z := isPreconnected_iff_preconnectedSpace.mp hZ
  let fZ : LocallyConstant Z ℝ := f.comap
    ⟨fun z => ⟨z.val, hZW z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : ℝ := f ⟨z₀, hZW hz₀⟩
  have hfZ : ∀ z : Z, f ⟨z.val, hZW z.property⟩ = r := by
    intro z
    exact fZ.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ
      (Set.mem_univ z) (Set.mem_univ (⟨z₀, hz₀⟩ : Z))
  let V : Opens X := ⟨Subtype.val '' {x : W | f x = r},
    W.isOpen.isOpenMap_subtype_val _ (f.isLocallyConstant.isOpen_fiber r)⟩
  have hVW : V ≤ W := by
    rintro x ⟨w, _, rfl⟩
    exact w.property
  refine ⟨r, V, hVW, ?_, ?_⟩
  · intro z hz
    exact ⟨⟨z, hZW hz⟩, hfZ ⟨z, hz⟩, rfl⟩
  · intro x
    obtain ⟨w, hw, hwx⟩ := x.property
    change f w = r at hw
    have heq : w = (⟨x.val, hVW x.property⟩ : W) := Subtype.ext hwx
    simpa only [heq] using hw

/-- Degree-zero cocycles in any resolution of the actual constant sheaf are
locally constant, so they extend as global constant cocycles near preconnected sets. -/
theorem resolution_zeroCocyclesNearConnected (X : TopCat.{0})
    (R : InjectiveResolution (realConstant X)) :
    ZeroCocyclesNearConnected R.cochainComplex := by
  intro W e he Z _ hZ hZW
  let e₀ := R.cochainComplexXIso 0 0 rfl
  let e₁ := R.cochainComplexXIso 1 1 rfl
  let eN := e₀.hom.hom.app (op W) e
  have heN : (R.cocomplex.d 0 1).hom.app (op W) eN = 0 := by
    have hh := he 1
    rw [R.cochainComplex_d 0 1 0 1 rfl rfl] at hh
    have hi : Function.Injective (e₁.inv.hom.app (op W)) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hi
    change e₁.inv.hom.app (op W)
      ((R.cocomplex.d 0 1).hom.app (op W) (e₀.hom.hom.app (op W) e)) = 0 at hh
    simpa only [map_zero] using hh
  let S := ShortComplex.mk (R.ι.f 0) (R.cocomplex.d 0 1) R.ι_f_zero_comp_complex_d
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S R.isLimitKernelFork
  obtain ⟨u, hu⟩ := moduleSheaf_sections_exact_of_left_exact hS inferInstance W eN heN
  let φ := constantSheafLocallyConstantIso ℝ X
  let f : LocallyConstant W ℝ := φ.hom.hom.app (op W) u
  obtain ⟨r, V, hVW, hZV, hf⟩ := locallyConstant_eq_const_near_preconnected W f Z hZ hZW
  let cF : (realConstant X).obj.obj (op ⊤) :=
    φ.inv.hom.app (op ⊤) (LocallyConstant.const _ r)
  let cN := (R.ι.f 0).hom.app (op ⊤) cF
  let c := e₀.inv.hom.app (op ⊤) cN
  refine ⟨V, hVW, c, ?_, hZV, ?_⟩
  · intro q
    by_cases hq : 0 + 1 = q
    · subst q
      change (R.cochainComplex.d 0 1).hom.app (op ⊤) c = 0
      rw [R.cochainComplex_d 0 1 0 1 rfl rfl]
      change e₁.inv.hom.app (op ⊤)
        ((R.cocomplex.d 0 1).hom.app (op ⊤)
          (e₀.hom.hom.app (op ⊤) (e₀.inv.hom.app (op ⊤) cN))) = 0
      have hcancel : e₀.hom.hom.app (op ⊤) (e₀.inv.hom.app (op ⊤) cN) = cN := by
        exact congrArg (fun g => g.hom.app (op ⊤) cN) e₀.inv_hom_id
      rw [hcancel]
      have hzero : (R.cocomplex.d 0 1).hom.app (op ⊤) cN = 0 := by
        change (R.ι.f 0 ≫ R.cocomplex.d 0 1).hom.app (op ⊤) cF = 0
        rw [R.ι_f_zero_comp_complex_d]
        rfl
      rw [hzero, map_zero]
    · exact d_shape hq c
  · have hFu : (realConstant X).obj.map (homOfLE (le_top : V ≤ ⊤)).op cF =
        (realConstant X).obj.map (homOfLE hVW).op u := by
      have hinj : Function.Injective (φ.hom.hom.app (op V)) :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hinj
      have hleft := congrArg (fun g => g cF)
        (φ.hom.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op)
      have hright := congrArg (fun g => g u)
        (φ.hom.hom.naturality (homOfLE hVW).op)
      simp only [ConcreteCategory.comp_apply] at hleft hright
      refine hleft.trans (Eq.trans ?_ hright.symm)
      have hφ : φ.hom.hom.app (op ⊤) cF = LocallyConstant.const _ r := by
        exact congrArg (fun g => g.hom.app (op ⊤) (LocallyConstant.const _ r)) φ.inv_hom_id
      rw [hφ]
      apply LocallyConstant.ext
      intro x
      exact (hf x).symm
    have hinj : Function.Injective (e₀.hom.hom.app (op V)) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hinj
    have hleft := congrArg (fun g => g c)
      (e₀.hom.hom.naturality (homOfLE (le_top : V ≤ ⊤)).op)
    have hright := congrArg (fun g => g e)
      (e₀.hom.hom.naturality (homOfLE hVW).op)
    simp only [ConcreteCategory.comp_apply] at hleft hright
    rw [hleft, hright]
    have hcancel : e₀.hom.hom.app (op ⊤) c = cN := by
      exact congrArg (fun g => g.hom.app (op ⊤) cN) e₀.inv_hom_id
    rw [hcancel]
    change (R.cocomplex.X 0).obj.map (homOfLE (le_top : V ≤ ⊤)).op
      ((R.ι.f 0).hom.app (op ⊤) cF) =
        (R.cocomplex.X 0).obj.map (homOfLE hVW).op eN
    rw [← ConcreteCategory.comp_apply, ← (R.ι.f 0).hom.naturality,
      ConcreteCategory.comp_apply]
    change (R.ι.f 0).hom.app (op V)
      ((realConstant X).obj.map (homOfLE (le_top : V ≤ ⊤)).op cF) = _
    rw [hFu]
    have hn := congrArg (fun g => g u) ((R.ι.f 0).hom.naturality (homOfLE hVW).op)
    simp only [ConcreteCategory.comp_apply] at hn
    exact hn.trans (congrArg ((R.cocomplex.X 0).obj.map (homOfLE hVW).op) hu)

end
end Submission.Obl.hs304_closed_ball_constant_positive_acyclic
