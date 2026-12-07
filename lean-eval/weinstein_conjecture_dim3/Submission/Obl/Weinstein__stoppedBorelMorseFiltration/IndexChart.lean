-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, IndexChart.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, IndexChart.lean.
import Submission.Lib.IsolatedRampIndex.IndexAction

/-! Local charts for critical orbits inside the stopped flow index. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.IndexChart

open Set Topology
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.IsolatedRampIndex.FiniteIsolation

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
private theorem include_injective_at {D : Set X} (x y : X) (hx : x ∉ D)
    (hxy : includePoint D x = includePoint D y) : x = y := by
  classical
  have hy : y ∉ D := fun h => hx (include_eq_point_iff.mp (hxy.trans (include_of_exit h)))
  exact Option.some.inj (by simpa [state_include,hx,hy] using congrArg (state D) hxy)

/-- An open patch of ambient states whose carrier representatives avoid
the exit embeds as an open patch of the quotient. -/
def embed {K : Set X} {D : Set K} {U : Set X} (h : U ⊆ K) : C(U,Space D) :=
  ⟨fun x => includePoint D ⟨x.val,h x.property⟩,(continuous_include D).comp (continuous_subtype_val.subtype_mk _)⟩

theorem embed_open {K : Set X} {D : Set K} {U : Set X} (hU : IsOpen U) (h : U ⊆ K)
    (outside : ∀ x : U, (⟨x.val,h x.property⟩ : K) ∉ D) :
    IsOpenEmbedding (embed (D := D) h) := by
  let f := embed (D := D) h
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap f.continuous
  · intro x y he
    have hxy := include_injective_at (⟨x.val,h x.property⟩ : K) (⟨y.val,h y.property⟩ : K) (outside x) he
    exact Subtype.ext (congrArg (fun z : K => z.val) hxy)
  · intro V hV
    apply isQuotientMap_quot_mk.isOpen_preimage.mp
    rw [isOpen_sum_iff]
    have top : Sum.inl ⁻¹' ((Quot.mk (Rel D)) ⁻¹' f '' V) =
        (Subtype.val : K → X) ⁻¹' (Subtype.val '' V) := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨x,hx,congrArg Subtype.val (include_injective_at _ _ (outside x) he)⟩
      · rintro ⟨x,hx,he⟩
        have e : (⟨x.val,h x.property⟩ : K) = y := Subtype.ext he
        exact ⟨x,hx,congrArg (includePoint D) e⟩
    have bot : Sum.inr ⁻¹' ((Quot.mk (Rel D)) ⁻¹' f '' V) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨⟩ ⟨x,_,he⟩
      exact outside x (include_eq_point_iff.mp he)
    rw [top,bot]
    exact ⟨(hU.isOpenEmbedding_subtypeVal.isOpenMap _ hV).preimage continuous_subtype_val,isOpen_empty⟩

variable (φ : Flow ℝ X) (N : Set X) (T : ℝ)

def region := staying φ (interior N) (Icc (-T) T)

theorem region_open : IsOpen (region φ N T) := staying_open isOpen_interior isCompact_Icc φ.cont'

private theorem carrier_of_region (hT : 0 ≤ T) : region φ N T ⊆ carrier φ N T :=
  fun _ hx t ht => interior_subset (hx t ⟨ht.1,ht.2.trans hT⟩)

private theorem not_exit_of_region (hT : 0 ≤ T) (x : region φ N T) :
    (⟨x.val,carrier_of_region φ N T hT x.property⟩ : carrier φ N T) ∉ exit φ N T := by
  change ¬ ¬ _
  exact not_not.mpr fun t ht => x.property t ⟨(neg_nonpos.mpr hT).trans ht.1,ht.2⟩

def chart (hT : 0 ≤ T) : C(region φ N T,PointedIndex φ N T) :=
  embed (carrier_of_region φ N T hT)

theorem chart_isOpenEmbedding (hT : 0 ≤ T) : IsOpenEmbedding (chart φ N T hT) :=
  embed_open (region_open φ N T) _ (not_exit_of_region φ N T hT)

theorem chart_live (hT : 0 ≤ T) (x : region φ N T) : chart φ N T hT x ∈ live φ N T :=
  fun he => not_exit_of_region φ N T hT x (include_eq_point_iff.mp he)

theorem chart_action (hT : 0 ≤ T) (a : X → ℝ) (x : region φ N T) :
    action φ N T a (chart φ N T hT x) = a x.val :=
  action_include a _ (not_exit_of_region φ N T hT x)

theorem resting_mem {x : X} (hx : x ∈ interior N) (hrest : ∀ t, φ t x = x) :
    x ∈ region φ N T := fun t _ => (hrest t).symm ▸ hx

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.IndexChart
