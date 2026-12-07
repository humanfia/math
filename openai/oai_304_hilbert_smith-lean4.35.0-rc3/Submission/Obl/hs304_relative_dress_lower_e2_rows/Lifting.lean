/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/Lifting.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Mathlib.Topology.Homotopy.Equiv

/-!
Continuous lifting functions, extracted from the full homotopy lifting
property. No separation or local hypotheses on the total or base space are
used here.
-/

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {E B : Type} [TopologicalSpace E] [TopologicalSpace B]

/-- The homotopy lifting property with arbitrary parameter spaces, exactly
as in the frozen statement. -/
def HasFullHLP (p : C(E, B)) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (g : C(Z, E)) (H : C(unitInterval × Z, B)),
    (∀ z, p (g z) = H (0, z)) →
    ∃ L : C(unitInterval × Z, E),
      (∀ z, L (0, z) = g z) ∧ ∀ t z, p (L (t, z)) = H (t, z)

/-- A point together with a base path starting at its projection. -/
abbrev LiftData (p : C(E, B)) :=
  {eg : E × C(unitInterval, B) // p eg.1 = eg.2 0}

/-- Continuous path lifts with the prescribed initial point. -/
structure PathLifting (p : C(E, B)) where
  lift : C(unitInterval × LiftData p, E)
  initial : ∀ d, lift (0, d) = d.val.1
  projects : ∀ t d, p (lift (t, d)) = d.val.2 t

/-- Applying HLP once to its universal parameter space gives a lifting
function continuous jointly in the path and the initial point. -/
theorem HasFullHLP.nonempty_pathLifting {p : C(E, B)} (hp : HasFullHLP p) :
    Nonempty (PathLifting p) := by
  let g : C(LiftData p, E) :=
    ⟨fun d => d.val.1, continuous_fst.comp continuous_subtype_val⟩
  let H : C(unitInterval × LiftData p, B) :=
    ⟨fun td => td.2.val.2 td.1,
      ((continuous_subtype_val.comp continuous_snd).snd).eval continuous_fst⟩
  obtain ⟨L, hL₀, hLp⟩ := hp (LiftData p) g H (fun d => d.property)
  exact ⟨⟨L, hL₀, hLp⟩⟩

/-- A fixed choice of continuous lifting function. -/
def HasFullHLP.pathLifting {p : C(E, B)} (hp : HasFullHLP p) : PathLifting p :=
  hp.nonempty_pathLifting.some

variable {Z : Type} [TopologicalSpace Z]

/-- The ordinary pullback of `p` along a continuous map. -/
abbrev PullbackSpace (p : C(E, B)) (f : C(Z, B)) :=
  {ze : Z × E // p ze.2 = f ze.1}

namespace PathLifting

variable {p : C(E, B)} (P : PathLifting p) {f g : C(Z, B)}

/-- The path in the base associated with a parameter of a homotopy. -/
def homotopyPath (H : f.Homotopy g) : C(Z, C(unitInterval, B)) :=
  (H.toContinuousMap.comp (ContinuousMap.prodSwap)).curry

@[simp]
theorem homotopyPath_apply (H : f.Homotopy g) (z : Z) (t : unitInterval) :
    homotopyPath H z t = H (t, z) := rfl

/-- Initial data for lifting a homotopy from its pullback at time zero. -/
def homotopyLiftData (H : f.Homotopy g) : C(PullbackSpace p f, LiftData p) where
  toFun ze := ⟨(ze.val.2, homotopyPath H ze.val.1),
    ze.property.trans (H.apply_zero _).symm⟩
  continuous_toFun :=
    ((continuous_subtype_val.snd).prodMk
      ((homotopyPath H).continuous.comp continuous_subtype_val.fst)).subtype_mk _

/-- The lift of a homotopy, parametrized by all points over its source. -/
def homotopyLift (H : f.Homotopy g) : C(unitInterval × PullbackSpace p f, E) :=
  P.lift.comp ((ContinuousMap.id unitInterval).prodMap (homotopyLiftData (p := p) H))

@[simp]
theorem homotopyLift_zero (H : f.Homotopy g) (ze : PullbackSpace p f) :
    P.homotopyLift H (0, ze) = ze.val.2 :=
  P.initial _

@[simp]
theorem homotopyLift_projects (H : f.Homotopy g) (t : unitInterval)
    (ze : PullbackSpace p f) : p (P.homotopyLift H (t, ze)) = H (t, ze.val.1) :=
  P.projects _ _

/-- Transport is the endpoint of the chosen lift and retains the parameter
in `Z`. -/
def transport (H : f.Homotopy g) : C(PullbackSpace p f, PullbackSpace p g) where
  toFun ze := ⟨(ze.val.1, P.homotopyLift H (1, ze)),
    (P.homotopyLift_projects H 1 ze).trans (H.apply_one _)⟩
  continuous_toFun := (continuous_subtype_val.fst.prodMk
    ((P.homotopyLift H).continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

@[simp]
theorem transport_fst (H : f.Homotopy g) (ze : PullbackSpace p f) :
    (P.transport H ze).val.1 = ze.val.1 := rfl

@[simp]
theorem transport_snd (H : f.Homotopy g) (ze : PullbackSpace p f) :
    (P.transport H ze).val.2 = P.homotopyLift H (1, ze) := rfl

/-- The reversed initial segment of a homotopy, with continuously varying
segment length. -/
def reversePrefix (H : f.Homotopy g) : C(unitInterval × Z, C(unitInterval, B)) :=
  (⟨fun su => H (unitInterval.symm su.2 * su.1.1, su.1.2), by
    apply H.continuous.comp
    apply Continuous.prodMk _ continuous_fst.snd
    apply continuous_induced_rng.mpr
    exact ((unitInterval.continuous_symm.comp continuous_snd).subtype_val).mul
      continuous_fst.fst.subtype_val⟩ :
    C((unitInterval × Z) × unitInterval, B)).curry

@[simp]
theorem reversePrefix_apply (H : f.Homotopy g) (s t : unitInterval) (z : Z) :
    reversePrefix H (s, z) t = H (unitInterval.symm t * s, z) := rfl

@[simp]
theorem reversePrefix_zero (H : f.Homotopy g) (z : Z) :
    reversePrefix H (0, z) = ContinuousMap.const unitInterval (f z) := by
  ext t
  simp

@[simp]
theorem reversePrefix_one (H : f.Homotopy g) (z : Z) :
    reversePrefix H (1, z) = homotopyPath H.symm z := by
  ext t
  change H (unitInterval.symm t * 1, z) = H (unitInterval.symm t, z)
  rw [mul_one]

theorem reversePrefix_start (H : f.Homotopy g) (s : unitInterval) (z : Z) :
    reversePrefix H (s, z) 0 = H (s, z) := by simp

theorem reversePrefix_end (H : f.Homotopy g) (s : unitInterval) (z : Z) :
    reversePrefix H (s, z) 1 = f z := by simp

/-- Start at the lifted point at time `s` and return along the reversed
initial segment of length `s`. -/
def returnLiftData (H : f.Homotopy g) :
    C(unitInterval × PullbackSpace p f, LiftData p) where
  toFun sz := ⟨(P.homotopyLift H sz, reversePrefix H (sz.1, sz.2.val.1)),
    (P.homotopyLift_projects H sz.1 sz.2).trans
      (reversePrefix_start H sz.1 sz.2.val.1).symm⟩
  continuous_toFun := ((P.homotopyLift H).continuous.prodMk
    ((reversePrefix H).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd).fst))).subtype_mk _

@[simp]
theorem returnLiftData_zero (H : f.Homotopy g) (ze : PullbackSpace p f) :
    P.returnLiftData H (0, ze) = homotopyLiftData (p := p) (Homotopy.refl f) ze := by
  apply Subtype.ext
  apply Prod.ext
  · exact P.homotopyLift_zero H ze
  · change reversePrefix H (0, ze.val.1) = homotopyPath (Homotopy.refl f) ze.val.1
    rw [reversePrefix_zero]
    rfl

@[simp]
theorem returnLiftData_one (H : f.Homotopy g) (ze : PullbackSpace p f) :
    P.returnLiftData H (1, ze) = homotopyLiftData (p := p) H.symm (P.transport H ze) := by
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact reversePrefix_one H ze.val.1

/-- Varying the length of the outgoing and returning paths contracts their
transport to transport along the constant path. -/
def returnHomotopy (H : f.Homotopy g) :
    (P.transport (Homotopy.refl f)).Homotopy
      ((P.transport H.symm).comp (P.transport H)) where
  toFun sz := ⟨(sz.2.val.1, P.lift (1, P.returnLiftData H sz)),
    (P.projects 1 _).trans (reversePrefix_end H sz.1 sz.2.val.1)⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_snd).fst.prodMk
    (P.lift.continuous.comp
      (continuous_const.prodMk (P.returnLiftData H).continuous))).subtype_mk _
  map_zero_left ze := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change P.lift (1, P.returnLiftData H (0, ze)) = _
      rw [returnLiftData_zero]
      rfl
  map_one_left ze := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change P.lift (1, P.returnLiftData H (1, ze)) = _
      rw [returnLiftData_one]
      rfl

/-- Transport along the constant homotopy is homotopic to the identity,
even when the chosen lifting function need not fix constant base paths. -/
def transportReflHomotopy (f : C(Z, B)) :
    (ContinuousMap.id (PullbackSpace p f)).Homotopy (P.transport (Homotopy.refl f)) where
  toFun tz := ⟨(tz.2.val.1, P.homotopyLift (Homotopy.refl f) tz),
    P.homotopyLift_projects (Homotopy.refl f) tz.1 tz.2⟩
  continuous_toFun := ((continuous_subtype_val.comp continuous_snd).fst.prodMk
    (P.homotopyLift (Homotopy.refl f)).continuous).subtype_mk _
  map_zero_left ze := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact P.homotopyLift_zero _ ze
  map_one_left _ := rfl

/-- A homotopy between base maps induces a homotopy equivalence between
their strict pullbacks. -/
def pullbackHomotopyEquiv (H : f.Homotopy g) :
    PullbackSpace p f ≃ₕ PullbackSpace p g where
  toFun := P.transport H
  invFun := P.transport H.symm
  left_inv := ⟨((P.transportReflHomotopy f).trans (P.returnHomotopy H)).symm⟩
  right_inv := by
    have h := ((P.transportReflHomotopy g).trans (P.returnHomotopy H.symm)).symm
    exact ⟨by simpa using h⟩

end PathLifting

/-- Postcomposition on compact-open mapping spaces. -/
def postcompMap {A : Type} [TopologicalSpace A] (p : C(E, B)) :
    C(C(A, E), C(A, B)) :=
  ⟨fun f => p.comp f, ContinuousMap.continuous_postcomp p⟩

/-- Exponentiating a Hurewicz fibration by a locally compact space retains
the full homotopy lifting property. -/
theorem HasFullHLP.postcomp {p : C(E, B)} (hp : HasFullHLP p)
    (A : Type) [TopologicalSpace A] [LocallyCompactSpace A] :
    HasFullHLP (postcompMap (A := A) p) := by
  intro Z _ g H h₀
  let g' : C(Z × A, E) := g.uncurry
  let H' : C(unitInterval × (Z × A), B) :=
    ⟨fun tza => H (tza.1, tza.2.1) tza.2.2, by fun_prop⟩
  obtain ⟨L, hL₀, hLp⟩ := hp (Z × A) g' H' (fun za => congrArg (fun f => f za.2) (h₀ za.1))
  let L' : C(unitInterval × Z, C(A, E)) :=
    (L.comp ⟨Homeomorph.prodAssoc unitInterval Z A,
      (Homeomorph.prodAssoc unitInterval Z A).continuous⟩).curry
  refine ⟨L', ?_, ?_⟩
  · intro z
    ext a
    exact hL₀ (z, a)
  · intro t z
    ext a
    exact hLp t (z, a)

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
