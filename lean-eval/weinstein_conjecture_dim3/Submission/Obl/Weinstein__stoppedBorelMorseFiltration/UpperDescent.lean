-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, UpperDescent.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.PuncturedDescent

/-! The upper half of a critical band enters local critical charts under a
single stopped time map. A local deformation there gives the upper retraction. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow

open Set Topology Function
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X) (p : Parameter)

theorem narrow {c : ℝ} (strict : Strict S p) {U : Set (S.Space p)}
    (hU : IsOpen U) (covered : center S p c ⊆ U) :
    ∃ ε > 0, MapsTo (forward S p 1) (level S p (c+ε)) (level S p c ∪ U) := by
  let B := IndexChart.region (S.flow p) S.block S.T
  let j := IndexChart.chart (S.flow p) S.block S.T S.time_nonneg
  let A := (Subtype.val : B → X) '' (j ⁻¹' U)
  have hA : IsOpen A := (IndexChart.region_open _ _ _).isOpenEmbedding_subtypeVal.isOpenMap _ (hU.preimage j.continuous)
  let f : C(X,X) := ⟨S.flow p 1,(S.flow p).continuous continuous_const continuous_id⟩
  have hc (x : X) (hx : x ∈ survivors S p 1) (h₁ : S.action p x = c) (h₂ : S.action p (f x) = c) :
      f x ∈ A := by
    have hr := strict x hx (h₂.trans h₁.symm)
    have hi := resting_interior S p (initial_mem S p zero_le_one hx) hr
    let w : B := ⟨x,IndexChart.resting_mem _ _ _ hi hr⟩
    exact ⟨w,covered ⟨⟨x,fun t _ => (hr t).symm ▸ interior_subset hi⟩,rfl,hr,h₁⟩,(hr 1).symm⟩
  obtain ⟨ε,hε,hn⟩ := MorseFiltration.narrow_band (survivors_compact S p zero_le_one) hA
    (S.action p) f c (fun x hx => S.descends p x 1 zero_le_one hx) hc
  refine ⟨ε,hε,?_⟩
  intro v hv
  by_cases h : forward S p 1 v ∈ level S p c
  · exact Or.inl h
  right
  have hy : forward S p 1 v ≠ indexPoint S p := fun he => h (he ▸ (S.filtration p).exit_subset c rfl)
  obtain ⟨x,y,hx,hy',hxl,hyl,heq,hs⟩ := track S p hy
  have hxc : S.action p x.val ≤ c+ε := by
    have hx₁ : v ≠ indexPoint S p := fun he => hxl (include_eq_point_iff.mp (hx.trans he))
    have upper := hv hx₁
    change action _ _ _ (S.action p) v ≤ _ at upper
    rwa [← hx,action_include _ _ hxl] at upper
  have hyc : c ≤ S.action p (f x.val) := by
    by_contra! hl
    apply h
    intro _
    change action _ _ _ (S.action p) _ ≤ c
    rw [← hy',action_include _ _ hyl,heq]
    exact hl.le
  obtain ⟨w,hw,he⟩ := hn x.val hs hxc hyc
  have eqn : j w = includeState S p y := by
    apply congrArg (includeState S p)
    exact Subtype.ext (he.trans heq.symm)
  exact (eqn.trans hy') ▸ hw

/-- A homotopy preserving the central and higher sublevels, stationary at
the critical locus and taking a patch into the central sublevel. -/
structure Clip (c : ℝ) (K : Set (S.Space p)) where
  map : C(S.Space p,S.Space p)
  deform : (ContinuousMap.id (S.Space p)).Homotopy map
  descends : ∀ t a, c ≤ a → ∀ x, x ∈ level S p a → deform (t,x) ∈ level S p a
  fixes : ∀ t x, x ∈ center S p c → deform (t,x) = x
  patch : Set (S.Space p)
  isOpen : IsOpen patch
  covers : K ⊆ patch
  takes : MapsTo map patch (level S p c)

namespace Clip

variable {S p} {c : ℝ} {K J : Set (S.Space p)}

def empty : Clip S p c ∅ where
  map := .id _
  deform := .refl _
  descends := fun _ _ _ _ h => h
  fixes := fun _ _ _ => rfl
  patch := ∅
  isOpen := isOpen_empty
  covers := Subset.rfl
  takes := empty_subset _

def join (a : Clip S p c K) (b : Clip S p c J) (hj : J ⊆ center S p c) : Clip S p c (K ∪ J) where
  map := b.map.comp a.map
  deform := ((b.deform.comp a.deform).cast rfl rfl)
  descends t u hu x hx := b.descends t u hu _ (a.descends t u hu x hx)
  fixes t x hx := by
    change b.deform (t,a.deform (t,x)) = x
    rw [a.fixes t x hx,b.fixes t x hx]
  patch := a.patch ∪ a.map ⁻¹' b.patch
  isOpen := a.isOpen.union (b.isOpen.preimage a.map.continuous)
  covers := by
    intro x hx
    rcases hx with h | h
    · exact Or.inl (a.covers h)
    · right
      have he : a.map x = x := (a.deform.map_one_left x).symm.trans (a.fixes 1 x (hj h))
      change a.map x ∈ b.patch
      rw [he]
      exact b.covers h
  takes := by
    intro x hx
    rcases hx with h | h
    · exact (b.deform.map_one_left _ ) ▸ b.descends 1 c le_rfl _ (a.takes h)
    · exact b.takes h

end Clip

theorem upper_deformation {c : ℝ} (strict : Strict S p) (a : Clip S p c (center S p c)) :
    ∃ ε > 0, ∃ f : C(S.Space p,S.Space p), ∃ H : (ContinuousMap.id _).Homotopy f,
      MapsTo f (level S p (c+ε)) (level S p c) ∧
      ∀ t u, c ≤ u → ∀ x, x ∈ level S p u → H (t,x) ∈ level S p u := by
  obtain ⟨ε,hε,h⟩ := narrow S p strict a.isOpen a.covers
  refine ⟨ε,hε,a.map.comp (forward S p 1),((a.deform.comp (homotopy S p 1)).cast rfl rfl),?_,?_⟩
  · intro v hv
    rcases h hv with h | h
    · exact (a.deform.map_one_left _) ▸ a.descends 1 c le_rfl _ h
    · exact a.takes h
  · intro t u hu x hx
    exact a.descends t u hu _ (forward_level S p (shrink t 1) u hx)

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow
