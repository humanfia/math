-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CellHomology.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, CellHomology.lean.
import Submission.Lib.ModTwoCompactSupports.Excision
import Submission.Lib.ModTwoRectangleHomology.RelativeBox

/-! # Homology across an isolated cell -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology

open Submission.Lib.ModTwoSingularChains Submission.Lib.RelativeModTwoChains
open Submission.Lib.ModTwoCompactSupports
open Submission.Lib.ModTwoRectangleHomology.BoxShell
open Submission.Lib.ModTwoRectangleHomology.ReducedChains (induced_id homologous_of_homotopy)
open Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- All cycles in positive degree n+1 bound. -/
def Exact (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∀ z : Chains X (n+1), bd X n z = 0 → z ∈ (bd X (n+1)).range

theorem exact_retract (p : C(X,Y)) (i : C(Y,X)) (h : (i.comp p).Homotopy (.id _))
    {n : ℕ} (he : Exact Y n) : Exact X n := by
  intro z hz
  obtain ⟨u,hu⟩ := he (inducedChain p (n+1) z) (by rw [← inducedChain_boundary,hz,map_zero])
  obtain ⟨v,hv⟩ := homologous_of_homotopy h n z hz
  rw [Submission.Lib.ModTwoRectangleHomology.ReducedChains.induced_id,inducedChain_comp,LinearMap.comp_apply,← hu,inducedChain_boundary] at hv
  exact ⟨inducedChain i _ u - v,by rw [map_sub,hv,sub_sub_cancel]⟩

private theorem exact_of_homeomorph (e : X ≃ₜ Y) (n : ℕ) : Exact X n → Exact Y n := by
  let i : C(X,Y) := ⟨e,e.continuous⟩
  let p : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  apply exact_retract p i
  have eqn : i.comp p = ContinuousMap.id Y := ContinuousMap.ext e.apply_symm_apply
  rw [eqn]
  exact ContinuousMap.Homotopy.refl _

theorem exact_homeomorph (e : X ≃ₜ Y) (n : ℕ) : Exact X n ↔ Exact Y n :=
  ⟨exact_of_homeomorph e n,exact_of_homeomorph e.symm n⟩

private abbrev incl (A : Set X) (n : ℕ) := inducedChain (subtypeMap A) n

private theorem lift_cycle {A : Set X} {n : ℕ} (z : Chains X (n+1)) (hc : z ∈ carried A (n+1))
    (hd : bd X n z = 0) : ∃ w, bd A n w = 0 ∧ incl A (n+1) w = z := by
  rw [← range_induced_subtype] at hc
  obtain ⟨w,rfl⟩ := hc
  refine ⟨w,induced_subtype_injective A n ?_,rfl⟩
  rw [inducedChain_boundary,hd,map_zero]

/-- If the open complement and the relative group vanish in degree n+1,
so does the absolute group. -/
theorem exact_of_relative {K : Set X} {n : ℕ} (hc : Exact (Kᶜ : Set X) n) (hr : RelativeVanishes K n) :
    Exact X n := by
  intro z hz
  obtain ⟨b,hb⟩ := mem_relBoundaries.mp (hr z (hz ▸ (carried Kᶜ n).zero_mem))
  obtain ⟨w,hw,he⟩ := lift_cycle (z - bd X (n+1) b) hb (by rw [map_sub,hz,Submission.Lib.RelativeModTwoChains.bd_bd,sub_zero])
  obtain ⟨u,hu⟩ := hc w hw
  refine ⟨incl Kᶜ _ u + b, ?_⟩
  change bd X _ (inducedChain _ _ u + b) = z
  rw [map_add,← inducedChain_boundary,hu,show inducedChain _ _ w = _ from he,sub_add_cancel]

/-- If the relative group vanishes in degree n+2, a nonzero class of the
punctured space in degree n+1 survives inclusion. -/
theorem exact_complement_of_above {K : Set X} {n : ℕ} (hx : Exact X n)
    (hr : RelativeVanishes K (n+1)) : Exact (Kᶜ : Set X) n := by
  intro z hz
  obtain ⟨c,hc⟩ := hx (incl Kᶜ _ z) (by
    change bd X _ (inducedChain _ _ _) = _
    rw [← inducedChain_boundary,hz,map_zero])
  have hb : bd X (n+1) c ∈ carried Kᶜ (n+1) := by rw [hc,← range_induced_subtype]; exact ⟨_,rfl⟩
  obtain ⟨u,hu⟩ := mem_relBoundaries.mp (hr c hb)
  rw [← range_induced_subtype] at hu
  obtain ⟨b,he⟩ := hu
  refine ⟨b,induced_subtype_injective Kᶜ (n+1) ?_⟩
  rw [inducedChain_boundary,he,map_sub,Submission.Lib.RelativeModTwoChains.bd_bd,sub_zero,hc]

/-- A nonzero relative cell class in degree n+2 lifts to an absolute class
if the complement has vanishing homology in degree n+1. -/
theorem relative_of_below {K : Set X} {n : ℕ} (hx : Exact X (n+1)) (hc : Exact (Kᶜ : Set X) n) :
    RelativeVanishes K (n+1) := by
  intro z hz
  obtain ⟨w,hw,he⟩ := lift_cycle _ hz (Submission.Lib.RelativeModTwoChains.bd_bd ..)
  obtain ⟨b,hb⟩ := hc w hw
  have he' : bd X (n+1) (incl Kᶜ _ b) = bd X (n+1) z := by
    change bd X _ (inducedChain _ _ b) = _
    rw [← inducedChain_boundary,hb]
    exact he
  obtain ⟨u,hu⟩ := hx (z - incl Kᶜ _ b) (by rw [map_sub,he',sub_self])
  apply mem_relBoundaries.mpr
  refine ⟨u,?_⟩
  rw [hu,sub_sub_cancel,← range_induced_subtype]
  exact ⟨_,rfl⟩

private def originBox (d : ℕ) : Box (Fin d) where
  window _ := univ
  isOpen_window _ := isOpen_univ
  convex_window _ := convex_univ
  lo _ := 0
  hi _ := 0
  le _ := le_rfl
  below _ := ⟨-1,mem_univ _,by norm_num⟩
  above _ := ⟨1,mem_univ _,by norm_num⟩

private theorem origin_domain (d : ℕ) : (originBox d).domain = univ := by ext; simp [Box.domain,originBox]
private theorem origin_shell (d : ℕ) : (originBox d).shell Finset.univ = {0}ᶜ := by
  ext v
  rw [Box.shell,origin_domain,univ_inter]
  change (∃ i ∈ Finset.univ, v i < 0 ∨ 0 < v i) ↔ v ≠ 0
  simp only [Finset.mem_univ, true_and, Ne, funext_iff, Pi.zero_apply, not_forall]
  exact exists_congr fun i => ⟨fun h => h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩

private theorem rel_top (K : Set X) (n : ℕ) : pairBounds univ Kᶜ n = relBoundaries K n := by
  have ht : carried (univ : Set X) (n+1) = ⊤ := eq_top_iff.mpr fun _ _ _ _ _ => trivial
  change (carried univ (n+1)).map (bd X n) ⊔ _ = (bd X n).range ⊔ _
  rw [ht,Submodule.map_top]
  rfl

private theorem cycles_top (K : Set X) (n : ℕ) (z : Chains X (n+1)) :
    z ∈ pairCycles univ Kᶜ (n+1) ↔ bd X n z ∈ carried Kᶜ n :=
  ⟨fun h => h.2,fun h => ⟨fun _ _ _ => trivial,h⟩⟩

/-- The two relative classes at a Euclidean point are represented already
in top degree by the rectangular fundamental chain construction. -/
theorem origin_classifies (d : ℕ) : ∃ R : F → Chains (Fin d → ℝ) d,
    PairClassifies univ ({0}ᶜ : Set (Fin d → ℝ)) d R := by
  have h := (originBox d).relative_nested (D := originBox d)
    ⟨fun _ => Subset.rfl,fun _ => le_rfl,fun _ => le_rfl⟩
  rw [Fintype.card_fin,origin_domain,origin_shell] at h
  obtain ⟨R,hR,_⟩ := h
  exact ⟨R,hR⟩

/-- The relative homology supported at a Euclidean point is nonzero exactly
in its ambient dimension. -/
theorem relative_origin (d n : ℕ) :
    RelativeVanishes ({0} : Set (Fin d → ℝ)) n ↔ n+1 ≠ d := by
  let B := originBox d
  constructor
  · intro h hn
    subst d
    have H := (originBox (n+1)).relative_nested (D := originBox (n+1))
      ⟨fun _ => Subset.rfl,fun _ => le_rfl,fun _ => le_rfl⟩
    rw [Fintype.card_fin] at H
    obtain ⟨R,hR,_⟩ := H
    rw [show B.domain = univ from origin_domain _,show B.shell Finset.univ = {0}ᶜ from origin_shell _] at hR
    obtain ⟨i,_,hu⟩ := hR.2 0 (Submodule.zero_mem _)
    have all_eq (j : F) : j = i := hu _ (by
      change 0 - R j ∈ pairBounds univ {0}ᶜ (n+1)
      rw [zero_sub,Submodule.neg_mem_iff,rel_top]
      exact h _ ((cycles_top _ _ _).mp (hR.1 j)))
    exact zero_ne_one ((all_eq 0).trans (all_eq 1).symm)
  · intro hn z hz
    have h := B.relative_exact (n+1) (by simpa using hn)
    rw [show B.domain = univ from origin_domain _,show B.shell Finset.univ = {0}ᶜ from origin_shell _,
      rel_top] at h
    exact h ((cycles_top _ _ _).mpr hz)

/-- Excision in an actual chart transfers the point-supported group to any
space, with no dimension bound on the surrounding space. -/
theorem relative_chart (d : ℕ) (f : C(Fin d → ℝ,X)) (hf : IsOpenEmbedding f)
    (hclosed : IsClosed ({f 0} : Set X)) (n : ℕ) :
    RelativeVanishes ({f 0} : Set X) n ↔ n+1 ≠ d := by
  have he : f '' ({0} : Set (Fin d → ℝ)) = {f 0} := image_singleton
  rw [← he,relativeVanishes_openEmbedding_iff f hf (he ▸ hclosed)]
  exact relative_origin _ _

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CellHomology
