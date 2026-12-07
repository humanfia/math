import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.SupportedStackTransport
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.SelectedLayerModels
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.BarycentricHomeomorph
import Submission.Obl.hs304_semialgebraic_generic_simplicial_product.SimultaneousStackModels

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Convexity Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace ParametricStacks

/-- A simultaneous finite model for a reference stack lifts to a product
model for any parameter family with the same collision pattern. -/
theorem parameter_model_of_reference
    {B : Type} [TopologicalSpace B] [T2Space B] {n k m : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(B × realization K, ℝ))
    (s : Fin (k + 2) → C(realization K, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z)) (hs : ∀ w, Monotone (fun i => s i w))
    (heq : ∀ b w i j, r i (b, w) = r j (b, w) ↔ s i w = s j w)
    (L : PreAbstractSimplicialComplex (Fin m))
    (c : SupportedStacks.region s (fun _ => Set.univ) ≃ₜ realization L)
    (hc : ∀ (E : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)), (∀ j, E j ≤ K) →
      ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
        ∀ x, x.val ∈ SupportedStacks.region s
          (fun j => {w | w.val ∈ realization (E j)}) ↔ (c x).val ∈ realization S) :
    ∃ e : SupportedStacks.region r (fun _ => Set.univ) ≃ₜ (B × realization L),
      (∀ z, (e z).1 = z.val.1.1) ∧
      ∀ (E : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)), (∀ j, E j ≤ K) →
        ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
          ∀ z, z.val ∈ SupportedStacks.region r
            (fun j => {p | p.2.val ∈ realization (E j)}) ↔
              ((e z).2).val ∈ realization S := by
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  let p : SupportedStacks.region r (fun _ => Set.univ) ≃ₜ
      (B × SupportedStacks.region s (fun _ => Set.univ)) :=
    SupportedStacks.parameterHomeomorph r s hr hs heq (fun _ => Set.univ)
  let e := p.trans ((Homeomorph.refl B).prodCongr c)
  refine ⟨e, ?_, ?_⟩
  · exact SupportedStacks.parameterHomeomorph_fst r s hr hs heq (fun _ => Set.univ)
  · intro E hE
    obtain ⟨S, hSL, hS⟩ := hc E hE
    refine ⟨S, hSL, fun z => ?_⟩
    exact (SupportedStacks.parameterHomeomorph_mem_region r s hr hs heq
      (fun _ => Set.univ) (fun j => {w | w.val ∈ realization (E j)}) z).trans (hS (p z).2)

/-- A single finite product model simultaneously recognizes all choices of
base-subcomplex supports. This version assumes full collision subcomplexes. -/
theorem exists_simultaneous_model_of_full_collisions
    {B : Type} [TopologicalSpace B] [T2Space B] {n k : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(B × realization K, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z))
    (A : Fin (k + 1) → Finset (Fin n))
    (hzero : ∀ j b (w : realization K),
      r j.castSucc (b, w) = r j.succ (b, w) ↔ ∀ v ∈ A j, w.val.weights v = 0) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m))
      (e : SupportedStacks.region r (fun _ => Set.univ) ≃ₜ (B × realization L)),
      (∀ z, (e z).1 = z.val.1.1) ∧
      ∀ (E : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)), (∀ j, E j ≤ K) →
        ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
          ∀ z, z.val ∈ SupportedStacks.region r
            (fun j => {p | p.2.val ∈ realization (E j)}) ↔
              ((e z).2).val ∈ realization S := by
  classical
  have : T2Space (StdSimplex ℝ (Fin n)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).t2Space
  let H := LayeredBand.cumulativeLevels A
  let s : Fin (k + 2) → C(realization K, ℝ) := LayeredBand.levelHeight K H
  have hgap := LayeredBand.cumulativeLevels_gap A
  have horder : ∀ v, Monotone (fun j => H j v) :=
    LayeredBand.cumulativeLevels_monotone A
  have hs : ∀ w, Monotone (fun j => s j w) := by
    intro w i j hij
    change coefficientHeight (fun v => (H i v : ℝ)) w.val ≤
      coefficientHeight (fun v => (H j v : ℝ)) w.val
    apply coefficientHeight_mono
    intro v
    exact_mod_cast horder v hij
  have hadj (j : Fin (k + 1)) (b : B) (w : realization K) :
      r j.castSucc (b, w) = r j.succ (b, w) ↔ s j.castSucc w = s j.succ w := by
    have hgap' : s j.succ w = s j.castSucc w + StaircaseBand.height (A j) w.val :=
      LayeredBand.levelHeight_gap K H (A j) j (hgap j) w
    have heq : s j.castSucc w = s j.succ w ↔ StaircaseBand.height (A j) w.val = 0 := by
      rw [hgap']
      constructor <;> intro h <;> linarith
    exact (hzero j b w).trans (heq.trans
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => w.val.weights_nonneg i))).symm
  have heq (b : B) (w : realization K) :
      ∀ i j, r i (b, w) = r j (b, w) ↔ s i w = s j w :=
    monotone_fin_coincidences_of_adjacent (fun i => r i (b, w)) (fun i => s i w)
      (hr (b, w)) (hs w) (fun j => hadj j b w)
  obtain ⟨m, L, g, hg⟩ := LayeredBand.exists_simultaneous_support_model K H A hgap horder
  let c : SupportedStacks.region s (fun _ => Set.univ) ≃ₜ realization L :=
    (Homeomorph.setCongr (SupportedStacks.region_univ_eq s)).trans g
  obtain ⟨e, he, hmodel⟩ := parameter_model_of_reference K r s hr hs heq L c (by
    intro E hE
    obtain ⟨S, hSL, hS⟩ := hg E hE
    refine ⟨S, hSL, fun x => ?_⟩
    exact hS ((Homeomorph.setCongr (SupportedStacks.region_univ_eq s)) x))
  exact ⟨m, L, e, he, hmodel⟩

/-- Arbitrary subcomplex collision loci give one finite parameter product
model, simultaneously compatible with every family of base-dependent band
supports. A reference parameter is used only to choose the static model. -/
theorem exists_simultaneous_model_of_subcomplex_collisions
    {B : Type} [TopologicalSpace B] [T2Space B] {n k : ℕ} (b₀ : B)
    (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(B × realization K, ℝ))
    (hr : ∀ z, Monotone (fun i => r i z))
    (D : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
    (hzero : ∀ j b (w : realization K),
      r j.castSucc (b, w) = r j.succ (b, w) ↔ w.val ∈ realization (D j)) :
    ∃ (m : ℕ) (L : PreAbstractSimplicialComplex (Fin m))
      (e : SupportedStacks.region r (fun _ => Set.univ) ≃ₜ (B × realization L)),
      (∀ z, (e z).1 = z.val.1.1) ∧
      ∀ (E : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n)), (∀ j, E j ≤ K) →
        ∃ S : PreAbstractSimplicialComplex (Fin m), S ≤ L ∧
          ∀ z, z.val ∈ SupportedStacks.region r
            (fun j => {p | p.2.val ∈ realization (E j)}) ↔
              ((e z).2).val ∈ realization S := by
  let s := SupportedStacks.sliceSections r b₀
  have hs : ∀ w, Monotone (fun i => s i w) := fun w => hr (b₀, w)
  have heq : ∀ b w i j, r i (b, w) = r j (b, w) ↔ s i w = s j w :=
    SupportedStacks.slice_coincidences r hr b₀
      (fun b w j => (hzero j b w).trans (hzero j b₀ w).symm)
  obtain ⟨m, L, g, hg⟩ := RelativeStacks.exists_simultaneous_model_of_subcomplex_collisions
    K s hs D (fun j w => hzero j b₀ w)
  let c : SupportedStacks.region s (fun _ => Set.univ) ≃ₜ realization L :=
    (Homeomorph.setCongr (SupportedStacks.region_univ_eq s)).trans g
  obtain ⟨e, he, hmodel⟩ := parameter_model_of_reference K r s hr hs heq L c (by
    intro E hE
    obtain ⟨S, hSL, hS⟩ := hg E hE
    exact ⟨S, hSL, fun x => hS ((Homeomorph.setCongr (SupportedStacks.region_univ_eq s)) x)⟩)
  exact ⟨m, L, e, he, hmodel⟩

end ParametricStacks

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
