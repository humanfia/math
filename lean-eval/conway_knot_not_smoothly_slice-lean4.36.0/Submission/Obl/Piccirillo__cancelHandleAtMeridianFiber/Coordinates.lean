import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Lib.MeridianModels

namespace Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber

open Set Function Filter
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Smooth coordinates between specified sets, with regular ambient germs. -/
structure Coord (S : Set E) (T : Set F) where
  f : E → F
  g : F → E
  fm : MapsTo f S T
  gm : MapsTo g T S
  left : LeftInvOn g f S
  right : RightInvOn g f T
  reg : ∀ x ∈ S, RegularAt f x
  ireg : ∀ x ∈ T, RegularAt g x

namespace Coord

variable {S : Set E} {T : Set F} {U : Set G}

def symm (e : Coord S T) : Coord T S :=
  ⟨e.g, e.f, e.gm, e.fm, e.right, e.left, e.ireg, e.reg⟩

def trans (e : Coord S T) (h : Coord T U) : Coord S U :=
  ⟨h.f ∘ e.f, e.g ∘ h.g, h.fm.comp e.fm, e.gm.comp h.gm,
    fun x hx => by simp [comp_apply,h.left (e.fm hx),e.left hx],
    fun x hx => by simp [comp_apply,e.right (h.gm hx),h.right hx],
    fun x hx => (h.reg _ (e.fm hx)).comp (e.reg _ hx),
    fun _ hx => (e.ireg _ (h.gm hx)).comp (h.ireg _ hx)⟩

theorem inj (e : Coord S T) : InjOn e.f S := e.left.injOn

theorem image (e : Coord S T) : e.f '' S = T :=
  e.fm.image_subset.antisymm fun _ hx => ⟨_, e.gm hx, e.right hx⟩

def restrict (e : Coord S T) {S' : Set E} {T' : Set F} (hs : S' ⊆ S) (ht : T' ⊆ T)
    (h : ∀ x ∈ S, x ∈ S' ↔ e.f x ∈ T') : Coord S' T' :=
  ⟨e.f, e.g, fun x hx => (h x (hs hx)).mp hx,
    fun x hx => (h _ (e.gm (ht hx))).mpr (by rwa [e.right (ht hx)]),
    e.left.mono hs, e.right.mono ht, fun x hx => e.reg _ (hs hx),
    fun x hx => e.ireg _ (ht hx)⟩

def chart (e : Coord S T) (hs : IsOpen S) (ht : IsOpen T) : OpenPartialHomeomorph E F where
  toFun := e.f
  invFun := e.g
  source := S
  target := T
  map_source' := fun _ h => e.fm h
  map_target' := fun _ h => e.gm h
  left_inv' := fun _ h => e.left h
  right_inv' := fun _ h => e.right h
  open_source := hs
  open_target := ht
  continuousOn_toFun := fun x hx => (e.reg x hx).smooth.continuousAt.continuousWithinAt
  continuousOn_invFun := fun x hx => (e.ireg x hx).smooth.continuousAt.continuousWithinAt

def ofRegular [FiniteDimensional ℝ E] [Nonempty E] {S T : Set E} (f : E → E)
    (hs : IsOpen S) (hi : InjOn f S) (hr : ∀ x ∈ S, RegularAt f x)
    (him : f '' S = T) : Coord S T where
  f := f
  g := invFunOn f S
  fm := fun _ hx => him ▸ mem_image_of_mem f hx
  gm := fun x hx => invFunOn_mem (him ▸ hx : x ∈ f '' S)
  left := hi.leftInvOn_invFunOn
  right := fun x hx => invFunOn_eq (him ▸ hx : x ∈ f '' S)
  reg := hr
  ireg := fun x hx => (inverse_chart hs hi hr).2 x (him ▸ hx)

end Coord

theorem regular_cle (e : E ≃L[ℝ] F) (x : E) : RegularAt e x :=
  ⟨e.contDiff.contDiffAt, by rw [e.fderiv]; exact e.injective⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [Nonempty E]

/-- An injective regular map in equal dimensions gives coordinates on its image. -/
theorem chart_of_regular (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    {S : Set E} {f : E → F} (hs : IsOpen S) (hi : InjOn f S) (hr : ∀ x ∈ S, RegularAt f x) :
    ∃ T : Set F, IsOpen T ∧ ∃ e : Coord S T, e.f = f := by
  let L := ContinuousLinearEquiv.ofFinrankEq dim
  let k := L.symm ∘ f
  have ki : InjOn k S := fun x hx y hy hxy => hi hx hy (L.symm.injective hxy)
  have kr (x) (hx : x ∈ S) : RegularAt k x := (regular_cle L.symm _).comp (hr x hx)
  let e := Coord.ofRegular k hs ki kr rfl
  refine ⟨L.symm ⁻¹' (k '' S), (inverse_chart hs ki kr).1.preimage L.symm.continuous,
    ⟨f, e.g ∘ L.symm, fun x hx => ⟨x,hx,rfl⟩, fun x hx => e.gm hx,
      fun x hx => e.left hx, ?_, hr, fun x hx => (e.ireg _ hx).comp (regular_cle L.symm x)⟩, rfl⟩
  intro y hy
  exact L.symm.injective (e.right hy)

end
end Submission.Obl.Piccirillo__cancelHandleAtMeridianFiber
