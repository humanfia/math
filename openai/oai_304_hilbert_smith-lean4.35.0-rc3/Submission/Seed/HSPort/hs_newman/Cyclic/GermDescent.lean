-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/GermDescent.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from this tree’s o008 branch, commit ced747d, GermDescent.lean.
   Namespace/import paths are changed; legacy files use public module exports. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.CoverPushforward
public import Submission.Seed.HSPort.hs_newman.Cyclic.GermRestriction

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [T1Space X] [T1Space Y] [RegularSpace X]
variable {ι : Type} [Nonempty ι] {n : ℕ}

/-- A local family on the target of a covering is coherent if every sheet
transports a coherent source family to it. -/
theorem locallyRepresented_of_cover_transport (f : C(X, Y))
    (hc : ∀ y : Y, Nonempty (CoverChart f y ι))
    (s : LocalFamily X n) (hs : LocallyRepresented s) (t : LocalFamily Y n)
    (ht : ∀ (y : Y) (c : CoverChart f y ι) (i : ι),
      c.pointEquiv i n (s (c.point i)) = t y) : LocallyRepresented t := by
  apply locallyRepresented_of_open_cover t
  intro y
  let c := Classical.choice (hc y)
  let i : ι := Classical.choice inferInstance
  let e := c.sheetHomeomorph i
  let u := restrictLocalFamily s (c.sheet i) (c.open_sheet i)
  let v := pushLocalFamily e.symm u
  refine ⟨c.base, c.open_base, c.mem_base, v,
    locallyRepresented_push (locallyRepresented_restrict hs _ (c.open_sheet i)) e.symm, ?_⟩
  intro z
  let d := c.recenter z.val z.property
  have hfun : (subtypeMap c.base).comp (e.symm : C(c.sheet i, c.base)) =
      f.comp (subtypeMap (c.sheet i)) := by
    ext w
    exact c.sheetHomeomorph_fst i w
  have hdiag : openPointMap c.base z.val z.property n (v z) =
      pointMapOn f (d.point i) z.val (d.sheet i) (d.point_mem_sheet i)
        (d.sheet_unique_fiber i) n (u (e z)) := by
    change homologyMap (subtypeMap c.base) ({z}ᶜ) ({z.val}ᶜ) _ n
      (homologyMap (e.symm : C(c.sheet i, c.base)) ({e z}ᶜ) ({z}ᶜ) _ n (u (e z))) = _
    rw [← LinearMap.comp_apply, homologyMap_comp]
    simp only [hfun]
    rfl
  rw [hdiag]
  have hcomp := localPushOn_openPointMap f (d.point i) z.val (d.sheet i)
    (d.open_sheet i) (d.point_mem_sheet i) (d.sheet_unique_fiber i) n
  calc
    _ = localPushOn f (d.point i) z.val (d.sheet i) (d.open_sheet i)
        (d.point_mem_sheet i) (d.sheet_unique_fiber i) n
        (openPointMap (d.sheet i) (d.point i) (d.point_mem_sheet i) n (u (e z))) :=
      (congrArg (fun k => k (u (e z))) hcomp).symm
    _ = localPushOn f (d.point i) z.val (d.sheet i) (d.open_sheet i)
        (d.point_mem_sheet i) (d.sheet_unique_fiber i) n (s (d.point i)) := by
      have heval := openPointMap_restrictLocalFamily s (c.sheet i) (c.open_sheet i) (e z)
      exact congrArg _ heval
    _ = t z.val := by
      rw [← d.pointEquiv_eq_localPushOn]
      exact ht z.val d i

omit [T1Space Y] [RegularSpace X] in
private theorem localPushOn_source_congr (f : C(X, Y)) (y : Y) (U : Set X) (hU : IsOpen U)
    (s : LocalFamily X n) (x x' : X) (hxx : x = x') (hx : x ∈ U) (hx' : x' ∈ U)
    (hu : ∀ z ∈ U, f z = y → z = x) (hu' : ∀ z ∈ U, f z = y → z = x') :
    localPushOn f x y U hU hx hu n (s x) = localPushOn f x' y U hU hx' hu' n (s x') := by
  subst x'
  rfl

omit [Nonempty ι] [RegularSpace X] in
/-- Symmetries acting transitively on a fiber and preserving the local family
make all sheet transports agree, regardless of the covering chart chosen. -/
theorem cover_transport_eq (f : C(X, Y)) (s : LocalFamily X n)
    (hsym : ∀ x x', f x = f x' → ∃ g : X ≃ₜ X,
      (∀ z, f (g z) = f z) ∧ g x = x' ∧ pushLocalFamily g s = s)
    (y : Y) (c d : CoverChart f y ι) (i j : ι) :
    c.pointEquiv i n (s (c.point i)) = d.pointEquiv j n (s (d.point j)) := by
  obtain ⟨g, hgf, hgx, hgs⟩ := hsym (c.point i) (d.point j)
    ((c.point_maps i).trans (d.point_maps j).symm)
  have hgu : g (c.point i) ∈ d.sheet j := hgx.symm ▸ d.point_mem_sheet j
  have hu : ∀ z ∈ d.sheet j, f z = y → z = g (c.point i) := by
    intro z hz hzy
    exact (d.sheet_unique_fiber j z hz hzy).trans hgx.symm
  have h := localPushOn_invariant f g hgf (c.point i) y (d.sheet j) (c.sheet i)
    (d.open_sheet j) (c.open_sheet i) hgu (c.point_mem_sheet i) hu (c.sheet_unique_fiber i) n
  have hval := congrArg (fun k => k (s (c.point i))) h
  change localPushOn f (g (c.point i)) y (d.sheet j) (d.open_sheet j) hgu hu n
    (homeomorphPointEquiv g (c.point i) n (s (c.point i))) =
    localPushOn f (c.point i) y (c.sheet i) (c.open_sheet i) (c.point_mem_sheet i)
      (c.sheet_unique_fiber i) n (s (c.point i)) at hval
  rw [homeomorphPointEquiv_apply_of_push_eq g s hgs] at hval
  calc
    _ = localPushOn f (c.point i) y (c.sheet i) (c.open_sheet i) (c.point_mem_sheet i)
        (c.sheet_unique_fiber i) n (s (c.point i)) :=
      congrArg (fun k => k (s (c.point i))) (c.pointEquiv_eq_localPushOn i n)
    _ = localPushOn f (g (c.point i)) y (d.sheet j) (d.open_sheet j) hgu hu n
        (s (g (c.point i))) := hval.symm
    _ = localPushOn f (d.point j) y (d.sheet j) (d.open_sheet j) (d.point_mem_sheet j)
        (d.sheet_unique_fiber j) n (s (d.point j)) :=
      localPushOn_source_congr f y (d.sheet j) (d.open_sheet j) s _ _ hgx hgu
        (d.point_mem_sheet j) hu (d.sheet_unique_fiber j)
    _ = _ := (congrArg (fun k => k (s (d.point j))) (d.pointEquiv_eq_localPushOn j n)).symm

/-- An invariant coherent orientation descends through a covering whose
symmetries act transitively on every fiber. -/
theorem exists_descended_orientation (f : C(X, Y))
    (hc : ∀ y : Y, Nonempty (CoverChart f y ι))
    (e : ∀ x : X, homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] ℤ)
    (he : LocallyRepresented (fun x => (e x).symm 1))
    (hsym : ∀ x x', f x = f x' → ∃ g : X ≃ₜ X,
      (∀ z, f (g z) = f z) ∧ g x = x' ∧
        pushLocalFamily g (fun x => (e x).symm 1) = fun x => (e x).symm 1) :
    ∃ e' : ∀ y : Y, homology ({y}ᶜ : Set Y) n ≃ₗ[ℤ] ℤ,
      LocallyRepresented (fun y => (e' y).symm 1) ∧
      ∀ (y : Y) (c : CoverChart f y ι) (i : ι),
        c.pointEquiv i n ((e (c.point i)).symm 1) = (e' y).symm 1 := by
  let c : ∀ y : Y, CoverChart f y ι := fun y => Classical.choice (hc y)
  let i : ι := Classical.choice inferInstance
  let e' : ∀ y : Y, homology ({y}ᶜ : Set Y) n ≃ₗ[ℤ] ℤ :=
    fun y => ((c y).pointEquiv i n).symm.trans (e ((c y).point i))
  have hcompat (y : Y) (d : CoverChart f y ι) (j : ι) :
      d.pointEquiv j n ((e (d.point j)).symm 1) = (e' y).symm 1 :=
    cover_transport_eq f (fun x => (e x).symm 1) hsym y d (c y) j i
  refine ⟨e', ?_, hcompat⟩
  exact locallyRepresented_of_cover_transport f hc _ he _ hcompat

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
