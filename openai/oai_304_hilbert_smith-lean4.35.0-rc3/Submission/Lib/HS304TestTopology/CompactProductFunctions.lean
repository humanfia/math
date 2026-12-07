-- Adapted from: here:o028
import Mathlib.Topology.LocallyConstant.Algebra
import Mathlib.Topology.Maps.Proper.Basic

namespace Submission.Lib.HS304TestTopology

open Set Topology

variable {F V A : Type*} [TopologicalSpace F] [TopologicalSpace V]

/-- Compactness makes local constancy uniform along an entire fibre. -/
theorem locallyConstant_compact_product_uniform [CompactSpace F]
    (f : LocallyConstant (F × V) A) (v : V) :
    ∃ U : Set V, IsOpen U ∧ v ∈ U ∧
      ∀ w ∈ U, ∀ x : F, f (x, w) = f (x, v) := by
  classical
  let Z : Set (F × V) := {p | f p ≠ f (p.1, v)}
  have hloc : IsLocallyConstant (fun p : F × V => decide (f p = f (p.1, v))) :=
    f.isLocallyConstant.comp₂
      (f.isLocallyConstant.comp_continuous (by fun_prop)) (fun a b => decide (a = b))
  have hZ : IsClosed Z := by
    simpa [Z] using hloc.isClosed_fiber false
  refine ⟨(Prod.snd '' Z)ᶜ,
    (isClosedMap_snd_of_compactSpace Z hZ).isOpen_compl, ?_, ?_⟩
  · rintro ⟨⟨x, w⟩, hw, rfl⟩
    exact hw rfl
  · intro w hw x
    by_contra h
    exact hw ⟨(x, w), h, rfl⟩

/-- A locally constant function on a compact product is a locally constant
family of locally constant fibre functions. -/
def compactProductCurry [CompactSpace F] (f : LocallyConstant (F × V) A) :
    LocallyConstant V (LocallyConstant F A) where
  toFun v := f.comap ⟨fun x => (x, v), by fun_prop⟩
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr (by
    intro v
    obtain ⟨U, hU, hv, hf⟩ := locallyConstant_compact_product_uniform f v
    refine ⟨U, hU, hv, ?_⟩
    intro w hw
    exact LocallyConstant.ext (hf w hw))

def productUncurry (f : LocallyConstant V (LocallyConstant F A)) :
    LocallyConstant (F × V) A where
  toFun p := f p.2 p.1
  isLocallyConstant := (IsLocallyConstant.iff_exists_open _).mpr (by
    rintro ⟨x, v⟩
    obtain ⟨U, hU, hv, hf⟩ := f.isLocallyConstant.exists_open v
    obtain ⟨N, hN, hx, hg⟩ := (f v).isLocallyConstant.exists_open x
    refine ⟨N ×ˢ U, hN.prod hU, ⟨hx, hv⟩, ?_⟩
    rintro ⟨y, w⟩ ⟨hy, hw⟩
    change f w y = f v x
    exact (congrArg (fun g : LocallyConstant F A => g y) (hf w hw)).trans (hg y hy))

def compactProductCurryLinearEquiv (R : Type*) [Ring R] [AddCommGroup A] [Module R A]
    [CompactSpace F] :
    LocallyConstant (F × V) A ≃ₗ[R] LocallyConstant V (LocallyConstant F A) where
  toFun := compactProductCurry
  invFun := productUncurry
  left_inv f := by ext p; rfl
  right_inv f := by ext v x; rfl
  map_add' f g := by ext v x; rfl
  map_smul' r f := by ext v x; rfl

end Submission.Lib.HS304TestTopology
