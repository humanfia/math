import Submission.Obl.hs304_regular_ball_global_form_normalization.CoefficientMaps
import Submission.Obl.hs304_regular_ball_global_form_normalization.GradedComplexes
import Submission.Lib.HS304TestTopology.OpenExtension

/-! A finite constant cohomology frame lifts to an actual local formal model. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_regular_ball_global_form_normalization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304TestTopology
open Submission.Obl.hs304_semialgebraic_regular_thick_closure

noncomputable section

variable {X : TopCat.{0}}

local instance (N : Opens X) : (coefficientRestriction ℝ N).Additive where
  map_add := by intro F G f g; rfl
local instance (N : Opens X) : (coefficientRestriction ℝ N).PreservesHomology :=
  openRestriction_exact ℝ (openInclusion N) (openInclusion_isOpenEmbedding N)

/-- A frame of a zero stalk has no basis vectors. -/
theorem frame_index_isEmpty (F : RealSheaf X) (W : Opens X) (x : X) (hx : x ∈ W)
    {ι : Type} [Fintype ι] (s : ι → F.obj.obj (op W)) (hs : IsFrame F W s)
    [Subsingleton (F.presheaf.stalk x)] : IsEmpty ι := by
  have : Subsingleton (ι → ℝ) := (hs x hx).injective.subsingleton
  constructor
  intro i
  have h : (0 : ι → ℝ) = 1 := Subsingleton.elim _ _
  have hi := congrFun h i
  norm_num at hi

/-- Finite cohomology frames lift simultaneously to actual cycle sections
on one neighbourhood. Keeping these sections allows any smaller open chart. -/
theorem finite_cycle_frames_near
    (K : CochainComplex (RealSheaf X) ℤ) (S : Finset ℤ) (W : Opens X)
    (x : X) (hx : x ∈ W)
    (hframe : ∀ r : ℤ, IsConstOn (K.homology r) W)
    (hzero : ∀ r : ℤ, r ∉ S → ∀ y : X, y ∈ W →
      Subsingleton ((K.homology r).presheaf.stalk y)) :
    ∃ (N : Opens X) (_hNW : N ≤ W) (_hxN : x ∈ N)
      (I : ℤ → Type) (hI : ∀ r, Fintype (I r)),
      (∀ r, r ∉ S → IsEmpty (I r)) ∧
      ∃ t : ∀ r, I r → (cycleData K r).K.obj.obj (op N),
        ∀ r, @IsFrame X (K.homology r) N (I r) (hI r)
          (fun i => appL (cycleData K r).π N (t r i)) := by
  classical
  choose I hI s hs using hframe
  letI (r : ℤ) : Fintype (I r) := hI r
  have hIempty (r : ℤ) (hr : r ∉ S) : IsEmpty (I r) := by
    letI := hzero r hr x hx
    exact frame_index_isEmpty (K.homology r) W x hx (s r) (hs r)
  have hlift (r : S) : ∃ (N : Opens X) (hNW : N ≤ W) (_hxN : x ∈ N)
      (t : I r.val → (cycleData K r.val).K.obj.obj (op N)),
      ∀ i, appL (cycleData K r.val).π N (t i) =
        resL (K.homology r.val) hNW (s r.val i) := by
    apply finite_sections_lift_near (cycleData K r.val).π W x hx
    exact (Submission.Lib.HS304SheafCharacters.moduleSheaf_epi_iff_surjective_stalks
      (cycleData K r.val).π).mp inferInstance x
  choose N hNW hxN t ht using hlift
  let V := W ⊓ Finset.univ.inf N
  have hVW : V ≤ W := inf_le_left
  have hVN (r : S) : V ≤ N r :=
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ r))
  have hxV : x ∈ V := by
    refine ⟨hx, ?_⟩
    rw [Opens.coe_finset_inf]
    simpa using hxN
  let tV (r : ℤ) : I r → (cycleData K r).K.obj.obj (op V) :=
    if hr : r ∈ S then fun i => resL (cycleData K r).K (hVN ⟨r, hr⟩) (t ⟨r, hr⟩ i)
    else fun i => (hIempty r hr).false i |>.elim
  have htV (r : ℤ) (i : I r) :
      appL (cycleData K r).π V (tV r i) =
        resL (K.homology r) hVW (s r i) := by
    by_cases hr : r ∈ S
    · simp only [tV, dite_eq_left hr]
      rw [appL_resL]
      change resL (K.homology r) (hVN ⟨r, hr⟩)
          (appL (cycleData K r).π (N ⟨r, hr⟩) (t ⟨r, hr⟩ i)) = _
      rw [ht ⟨r, hr⟩ i]
      change ((K.homology r).presheaf.map (homOfLE (hNW ⟨r, hr⟩)).op ≫
        (K.homology r).presheaf.map (homOfLE (hVN ⟨r, hr⟩)).op).hom (s r i) = _
      rw [← Functor.map_comp]
      rfl
    · exact ((hIempty r hr).false i).elim
  refine ⟨V, hVW, hxV, I, hI, hIempty, tV, ?_⟩
  intro r
  have heq : (fun i => appL (cycleData K r).π V (tV r i)) =
      fun i => resL (K.homology r) hVW (s r i) := funext (htV r)
  rw [heq]
  exact (hs r).mono hVW

/-- Finite support and finite constant cohomology give an actual local
quasi-isomorphism from a zero-differential complex of finite constant sheaves.
The statement retains the coefficient index sets and their finite support. -/
theorem finite_constant_complex_formal_near
    (K : CochainComplex (RealSheaf X) ℤ) (S : Finset ℤ) (W : Opens X)
    (x : X) (hx : x ∈ W)
    (hframe : ∀ r : ℤ, IsConstOn (K.homology r) W)
    (hzero : ∀ r : ℤ, r ∉ S → ∀ y : X, y ∈ W →
      Subsingleton ((K.homology r).presheaf.stalk y)) :
    ∃ (N : Opens X) (_hNW : N ≤ W) (_hxN : x ∈ N)
      (I : ℤ → Type) (_hI : ∀ r, Fintype (I r)),
      (∀ r, r ∉ S → IsEmpty (I r)) ∧
      ∃ f : gradedComplex (fun r =>
          (constantSheaf (Opens.grothendieckTopology (TopCat.of N)) (ModuleCat.{0} ℝ)).obj
            (ModuleCat.of ℝ (I r → ℝ))) ⟶
          ((coefficientRestriction ℝ N).mapHomologicalComplex (ComplexShape.up ℤ)).obj K,
        QuasiIso f := by
  obtain ⟨N, hNW, hxN, I, hI, hIS, t, ht⟩ :=
    finite_cycle_frames_near K S W x hx hframe hzero
  letI (r : ℤ) : Fintype (I r) := hI r
  let coeff (r : ℤ) : RealSheaf (TopCat.of N) :=
    (constantSheaf (Opens.grothendieckTopology (TopCat.of N)) (ModuleCat.{0} ℝ)).obj
      (ModuleCat.of ℝ (I r → ℝ))
  let b (r : ℤ) : coeff r ⟶ (coefficientRestriction ℝ N).obj (cycleData K r).K :=
    localCoefficientMap (cycleData K r).K N (t r)
  have hb (r : ℤ) : IsIso (b r ≫ (coefficientRestriction ℝ N).map (cycleData K r).π) := by
    dsimp only [b]
    rw [localCoefficientMap_comp]
    exact localCoefficientMap_isIso_of_frame _ _ _ (ht r)
  exact ⟨N, hNW, hxN, I, hI, hIS, fromGraded (coefficientRestriction ℝ N) K coeff b,
    fromGraded_quasiIso _ _ _ _ hb⟩

end
end Submission.Obl.hs304_regular_ball_global_form_normalization
