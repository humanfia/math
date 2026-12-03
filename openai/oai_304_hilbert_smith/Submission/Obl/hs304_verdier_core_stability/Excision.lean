import Submission.Obl.hs304_verdier_core_stability.VanishingSheaf

set_option autoImplicit false

/-!
# Excision for a closed cover by two closed sets

If `Y = A ∪ B` with `A` and `B` closed, a locally constant function on an open
set vanishing on `A` is the same as a locally constant function on its trace on
`B` vanishing on `A ∩ B`: restriction and extension by zero are inverse.
-/

namespace Submission.Obl.hs304_verdier_core_stability

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology Filter
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304SheafCharacters

noncomputable section

variable {Y : TopCat.{0}} {A B : Set Y}

/-- The trace of `A` on the subspace `B`. -/
def traceOn (A B : Set Y) : Set (TopCat.of B) := ((↑) : B → Y) ⁻¹' A

theorem traceOn_isClosed (hA : IsClosed A) : IsClosed (traceOn A B) :=
  hA.preimage continuous_subtype_val

variable (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = Set.univ)

open Classical in
/-- Extension by zero across the closed set `B`. -/
def extendAcross (V : Opens Y)
    (g : LocallyConstant ((Opens.map (TopCat.closedIncl hB)).obj V) ℝ) : V → ℝ :=
  fun x => if h : x.1 ∈ B then g ⟨⟨x.1, h⟩, x.2⟩ else 0

theorem extendAcross_of_mem {V : Opens Y}
    (g : LocallyConstant ((Opens.map (TopCat.closedIncl hB)).obj V) ℝ) (x : V) (h : x.1 ∈ B) :
    extendAcross hB V g x = g ⟨⟨x.1, h⟩, x.2⟩ := by
  simp [extendAcross, h]

theorem extendAcross_of_not_mem {V : Opens Y}
    (g : LocallyConstant ((Opens.map (TopCat.closedIncl hB)).obj V) ℝ) (x : V) (h : x.1 ∉ B) :
    extendAcross hB V g x = 0 := by
  simp [extendAcross, h]

include hA hAB in
theorem extendAcross_isLocallyConstant (V : Opens Y)
    (g : LocallyConstant ((Opens.map (TopCat.closedIncl hB)).obj V) ℝ)
    (hg : g ∈ vanishingSubmodule (traceOn A B) ((Opens.map (TopCat.closedIncl hB)).obj V)) :
    IsLocallyConstant (extendAcross hB V g) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let φ := closedPreimageMap hB V
  have hφ : IsInducing φ := by
    apply IsInducing.of_comp (g := (Subtype.val : V → Y))
    · exact φ.continuous
    · exact continuous_subtype_val
    · exact ((TopCat.closedIncl_isInducing hB).comp IsInducing.subtypeVal)
  by_cases hxB : x.1 ∈ B
  · let p : (Opens.map (TopCat.closedIncl hB)).obj V := ⟨⟨x.1, hxB⟩, x.2⟩
    have hp : φ p = x := rfl
    have hev : ∀ᶠ w in 𝓝 p, g w = g p := g.isLocallyConstant.eventually_eq p
    rw [hφ.nhds_eq_comap, hp] at hev
    obtain ⟨T, hT, hTS⟩ := hev
    have hAc : ∀ᶠ y in 𝓝 x, x.1 ∉ A → y.1 ∉ A := by
      by_cases hxA : x.1 ∈ A
      · exact Eventually.of_forall (fun y h => absurd hxA h)
      · have : IsOpen ((Subtype.val : V → Y) ⁻¹' Aᶜ) :=
          hA.isOpen_compl.preimage continuous_subtype_val
        filter_upwards [this.mem_nhds hxA] with y hy _ using hy
    filter_upwards [hT, hAc] with y hyT hyAc
    rw [extendAcross_of_mem hB g x hxB]
    by_cases hyB : y.1 ∈ B
    · rw [extendAcross_of_mem hB g y hyB]
      exact hTS hyT
    · rw [extendAcross_of_not_mem hB g y hyB]
      have hyA : y.1 ∈ A := by
        have := Set.mem_univ y.1
        rw [← hAB] at this
        exact this.resolve_right hyB
      by_cases hxA : x.1 ∈ A
      · exact (hg p hxA).symm
      · exact absurd hyA (hyAc hxA)
  · have hO : IsOpen ((Subtype.val : V → Y) ⁻¹' Bᶜ) :=
      hB.isOpen_compl.preimage continuous_subtype_val
    filter_upwards [hO.mem_nhds hxB] with y hy
    rw [extendAcross_of_not_mem hB g y hy, extendAcross_of_not_mem hB g x hxB]

/-- Sections of the excision isomorphism: restriction to `B`, with inverse
extension by zero. -/
def excisionEquiv (V : Opens Y) :
    vanishingSubmodule A V ≃ₗ[ℝ]
      vanishingSubmodule (traceOn A B) ((Opens.map (TopCat.closedIncl hB)).obj V) where
  toFun f := ⟨f.1.comap (closedPreimageMap hB V), fun w hw => f.2 _ hw⟩
  invFun g := ⟨⟨extendAcross hB V g.1,
      extendAcross_isLocallyConstant hA hB hAB V g.1 g.2⟩, by
    intro x hx
    change extendAcross hB V g.1 x = 0
    by_cases hxB : x.1 ∈ B
    · rw [extendAcross_of_mem hB g.1 x hxB]
      exact g.2 _ hx
    · exact extendAcross_of_not_mem hB g.1 x hxB⟩
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro x
    change extendAcross hB V _ x = f.1 x
    by_cases hxB : x.1 ∈ B
    · rw [extendAcross_of_mem hB _ x hxB]
      rfl
    · rw [extendAcross_of_not_mem hB _ x hxB]
      have hxA : x.1 ∈ A := by
        have := Set.mem_univ x.1
        rw [← hAB] at this
        exact this.resolve_right hxB
      exact (f.2 x hxA).symm
  right_inv g := by
    apply Subtype.ext
    apply LocallyConstant.ext
    intro w
    change extendAcross hB V g.1 _ = g.1 w
    rw [extendAcross_of_mem hB g.1 _ w.1.2]
    rfl

/-- Excision: functions vanishing on `A` are the direct image of functions on `B`
vanishing on the trace of `A`. -/
def excisionIso : vanishingSheaf A ≅ (TopCat.Sheaf.pushforward (ModuleCat.{0} ℝ)
    (TopCat.closedIncl hB)).obj (vanishingSheaf (traceOn A B)) :=
  ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun V => (excisionEquiv hA hB hAB V.unop).toModuleIso) (by intros; rfl))

end

end Submission.Obl.hs304_verdier_core_stability
