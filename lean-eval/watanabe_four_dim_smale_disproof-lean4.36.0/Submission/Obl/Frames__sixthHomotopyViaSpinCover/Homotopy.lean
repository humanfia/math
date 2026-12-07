import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Lifting
import Mathlib

/-! Based maps, products, and covering maps on cubical homotopy groups. -/
namespace Submission.Obl.Frames__sixthHomotopyViaSpinCover

open scoped Topology unitInterval
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

def mapLoop {N : Type*} (f : C(X, Y)) (h : f x = y) (a : GenLoop N X x) : GenLoop N Y y :=
  ⟨f.comp a.val, fun z hz ↦ (congrArg f (a.property z hz)).trans h⟩

/-- Postcomposition on based cubes preserves concatenation in any coordinate. -/
def piMap {N : Type*} [DecidableEq N] [Nonempty N] (f : C(X, Y)) (h : f x = y) :
    HomotopyGroup N X x →* HomotopyGroup N Y y where
  toFun := Quotient.map (mapLoop f h) fun {_ _} e ↦
    ContinuousMap.HomotopicRel.comp_continuousMap e f
  map_one' := congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ ↦ h)
  map_mul' := by
    rintro ⟨a⟩ ⟨b⟩
    let i := Classical.arbitrary N
    refine (congrArg _ (HomotopyGroup.mul_spec (i := i) (p := a) (q := b))).trans ?_
    refine Eq.trans ?_ (HomotopyGroup.mul_spec (i := i)
      (p := mapLoop f h a) (q := mapLoop f h b)).symm
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    intro z
    change f (GenLoop.transAt i b a z) = GenLoop.transAt i (mapLoop f h b) (mapLoop f h a) z
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl

def piHomeomorph {N : Type*} [DecidableEq N] [Nonempty N] (e : X ≃ₜ Y) (h : e x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y :=
  MonoidHom.toMulEquiv (piMap (ContinuousMap.ofClass e) h)
    (piMap (ContinuousMap.ofClass e.symm) (e.symm_apply_eq.mpr h.symm)) (by
      ext ⟨a⟩; apply congrArg Quotient.mk''; apply GenLoop.ext
      intro z; exact e.symm_apply_apply _) (by
      ext ⟨a⟩; apply congrArg Quotient.mk''; apply GenLoop.ext
      intro z; exact e.apply_symm_apply _)

/-- A based retraction with a deformation fixing the basepoint gives an equivalence. -/
def piDeformation {N : Type*} [DecidableEq N] [Nonempty N]
    (r : C(X, Y)) (s : C(Y, X)) (hr : r x = y) (hs : s y = x)
    (hrs : ∀ b, r (s b) = b) (H : (s.comp r).HomotopyRel (ContinuousMap.id X) {x}) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y :=
  MonoidHom.toMulEquiv (piMap r hr) (piMap s hs) (by
    ext ⟨a⟩
    apply Quotient.sound
    exact ⟨{
      toFun := fun z ↦ H (z.1, a z.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (a.val.continuous.comp continuous_snd))
      map_zero_left := fun z ↦ H.apply_zero (a z)
      map_one_left := fun z ↦ H.apply_one (a z)
      prop' := fun t z hz ↦ H.eq_fst t (Set.mem_singleton_iff.mpr (a.property z hz)) }⟩) (by
    ext ⟨a⟩; apply congrArg Quotient.mk''; apply GenLoop.ext
    intro z; exact hrs _)

/-- A cube or relative homotopy in a product is a pair of cubes or homotopies. -/
def piProduct {N : Type*} [DecidableEq N] [Nonempty N] (x : X) (y : Y) :
    HomotopyGroup N (X × Y) (x, y) ≃* HomotopyGroup N X x × HomotopyGroup N Y y := by
  let p := (piMap (N := N) (ContinuousMap.fst : C(X × Y, X)) (x := (x, y)) rfl).prod
    (piMap (ContinuousMap.snd : C(X × Y, Y)) (x := (x, y)) rfl)
  apply MulEquiv.ofBijective p
  constructor
  · rintro ⟨a⟩ ⟨b⟩ e
    obtain ⟨H⟩ := Quotient.exact (congrArg Prod.fst e)
    obtain ⟨K⟩ := Quotient.exact (congrArg Prod.snd e)
    apply Quotient.sound
    exact ⟨{
      toFun := fun z ↦ (H z, K z)
      continuous_toFun := H.continuous.prodMk K.continuous
      map_zero_left := fun z ↦ Prod.ext (H.apply_zero z) (K.apply_zero z)
      map_one_left := fun z ↦ Prod.ext (H.apply_one z) (K.apply_one z)
      prop' := fun t z hz ↦ Prod.ext (H.eq_fst t hz) (K.eq_fst t hz) }⟩
  · rintro ⟨⟨a⟩, ⟨b⟩⟩
    exact ⟨⟦(⟨a.val.prodMk b.val, fun z hz ↦ Prod.ext (a.property z hz) (b.property z hz)⟩ :
      GenLoop N (X × Y) (x, y))⟧, rfl⟩

private theorem cubeContractible (N : Type*) : ContractibleSpace (N → I) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨0, ⟨{ toFun := fun z i ↦ σ z.1 * z.2 i
                continuous_toFun := by fun_prop
                map_zero_left := by intro a; ext i : 1; simp
                map_one_left := by intro a; ext i : 1; simp }⟩⟩

/-- When at least two cube coordinates are present, every face meets a zero face.
Consequently a lift of a based cube takes the whole boundary to its chosen lift of zero. -/
private theorem lift_boundary {N : Type*} [DecidableEq N] [Nontrivial N]
    (p : C(X, Y)) (hp : IsCoveringMap p) (a : GenLoop N Y y) (F : C(N → I, X))
    (hl : p ∘ F = a.val) (z : N → I) (hz : z ∈ Cube.boundary N) : F z = F 0 := by
  have face (i : N) (c : I) (hc : c = 0 ∨ c = 1) (u v : N → I) :
      F (Function.update u i c) = F (Function.update v i c) := by
    apply hp.const_of_comp (g := fun w ↦ F (Function.update w i c)) _ _ u v
    · apply F.continuous.comp
      apply continuous_pi
      intro j
      by_cases h : j = i <;> simp [Function.update, h, continuous_apply, continuous_const]
    · intro s t
      exact (congrFun hl _).trans ((a.property _ ⟨i, by simpa using hc⟩).trans
        ((a.property _ ⟨i, by simpa using hc⟩).symm.trans (congrFun hl _).symm))
  obtain ⟨i, h⟩ := hz
  let w := Function.update (0 : N → I) i (z i)
  have e : F z = F w := by simpa [w] using face i (z i) h z 0
  obtain ⟨j, hji⟩ := exists_ne i
  have hj : w j = 0 := by simp [w, Function.update_of_ne hji]
  have hw : Function.update w j 0 = w := hj ▸ Function.update_eq_self ..
  exact e.trans (by simpa [hw, Function.update_zero] using face j 0 (.inl rfl) w 0)

/-- Coverings induce isomorphisms on higher homotopy groups. -/
def piCover {N : Type*} [DecidableEq N] [Finite N] [Nontrivial N]
    (p : C(X, Y)) (hp : IsCoveringMap p) (h : p x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y := by
  have hzero : (0 : N → I) ∈ Cube.boundary N := ⟨Classical.arbitrary N, Or.inl rfl⟩
  apply MulEquiv.ofBijective (piMap p h)
  constructor
  · rintro ⟨a⟩ ⟨b⟩ e
    apply Quotient.sound
    exact (hp.homotopicRel_iff_comp ⟨0, hzero, (a.property _ hzero).trans
      (b.property _ hzero).symm⟩).mpr (Quotient.exact e)
  · rintro ⟨a⟩
    have := cubeContractible N
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨F, ⟨hF, hl⟩, _⟩ := hp.existsUnique_continuousMap_lifts a.val 0 x
      (h.trans (a.property _ hzero).symm)
    let b : GenLoop N X x := ⟨F, fun z hz ↦ (lift_boundary p hp a F hl z hz).trans hF⟩
    refine ⟨⟦b⟧, congrArg Quotient.mk'' (GenLoop.ext _ _ fun z ↦ congrFun hl z)⟩

end
end Submission.Obl.Frames__sixthHomotopyViaSpinCover
