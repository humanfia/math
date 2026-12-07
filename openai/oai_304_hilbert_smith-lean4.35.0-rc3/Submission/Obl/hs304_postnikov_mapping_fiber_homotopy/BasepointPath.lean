/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia
-/
import Submission.Obl.hs304_postnikov_mapping_fiber_homotopy.CubeHEP
import Submission.Lib.HS304HomotopyMaps

/-!
Original work from o029, session x0165, commits 8e0acde and dc89936.
The allowed pinned-source adaptation in BasepointPath retains its own attribution.

# Change of basepoint for cubical homotopy groups

Adapted from LeanPool.WhiteheadTheorem, file
`LeanPool/WhiteheadTheorem/HomotopyGroup/ChangeBasePt.lean`.
The pinned module cannot be imported alongside Mathlib because of duplicate
disk declarations. This adaptation uses our cube-cylinder retraction in place
of its disk/cube cofibration imports; all declarations stay in this namespace.
-/

namespace Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
namespace BasepointPath

open scoped unitInterval Topology Topology.Homotopy

local notation "∂I^" n => (_root_.Cube.boundary (Fin n))

universe u

variable {n : ℕ}
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
variable {x₀ x₁ x₂ : X}

namespace GenLoop

open _root_.GenLoop

/-- A level homotopy along a path `p` is a continuous function `H : I × (I^ Fin n) → X`
such that `H ⟨t, y⟩ = p t` for all `y ∈ ∂I^n`.
Note: cannot extend `HomotopyWith` because it would require intermediate maps satisfy
a predicate that does not depend on `t`. -/
structure LevelHomotopy (f₀ : Ω^ (Fin n) X x₀) (f₁ : Ω^ (Fin n) X x₁) (p : Path x₀ x₁)
    extends ContinuousMap.Homotopy f₀.val f₁.val where
  prop' : ∀ t, ∀ y ∈ ∂I^n, toFun ⟨t, y⟩ = p t


namespace LevelHomotopy

variable {f₀ g₀ : Ω^ (Fin n) X x₀} {f₁ : Ω^ (Fin n) X x₁} {f₂ : Ω^ (Fin n) X x₂}
variable {p : Path x₀ x₁} {q : Path x₁ x₂}

/-- A level homotopy along the constant path -/
noncomputable def reflOfGenLoopHomotopic (H : GenLoop.Homotopic f₀ g₀) :
    LevelHomotopy f₀ g₀ (Path.refl _) where
  toHomotopy := H.some.toHomotopy
  prop' t y hy := by
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.HomotopyWith.coe_toHomotopy, Path.refl_apply]
    have := H.some.prop' t y hy
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.Homotopy.coe_toContinuousMap,
      ContinuousMap.HomotopyWith.coe_toHomotopy, ContinuousMap.coe_mk] at this
    rw [this, f₀.property y hy]

/-- The reverse of a level homotopy along `p`,
as a level homotopy along the reversed path `p.symm` -/
def symm (L : LevelHomotopy f₀ f₁ p) : LevelHomotopy f₁ f₀ p.symm where
  toHomotopy := L.toHomotopy.symm
  prop' t y hy := L.prop' (σ t) y hy

/-- The concatenation of two level homotopies -/
noncomputable def trans (K : LevelHomotopy f₀ f₁ p) (L : LevelHomotopy f₁ f₂ q) :
    LevelHomotopy f₀ f₂ (p.trans q) where
  toHomotopy := K.toHomotopy.trans L.toHomotopy
  prop' t y hy := by
    simp only [ContinuousMap.Homotopy.trans, one_div, ContinuousMap.toFun_eq_coe,
      ContinuousMap.coe_mk, Path.trans, Path.coe_mk_mk, Function.comp_apply]
    by_cases ht : t ≤ (2⁻¹ : ℝ)
    all_goals simp only [ht, ↓reduceIte,
      ContinuousMap.Homotopy.extend, ContinuousMap.coe_IccExtend, Path.extend]
    · have t_mem : 2 * t.val ∈ I := ⟨by linarith only [t.property.left], by linarith only [ht]⟩
      simp only [Set.IccExtend_of_mem _ _ t_mem, ContinuousMap.Homotopy.curry_apply,
        ContinuousMap.coe_mk]
      exact K.prop' ⟨2 * t, t_mem⟩ y hy
    · have t_mem : 2 * t.val - 1 ∈ I := ⟨by linarith only [ht], by linarith only [t.property.right]⟩
      simp only [Set.IccExtend_of_mem _ _ t_mem, ContinuousMap.Homotopy.curry_apply,
        ContinuousMap.coe_mk]
      exact L.prop' ⟨2 * t - 1, t_mem⟩ y hy

/-- A level homotopy whose intermediate maps are constant `GenLoop`s -/
def constLoops : LevelHomotopy (@const (Fin n) _ _ _) const p where
  toContinuousMap := ⟨fun ⟨t, y⟩ ↦ p t, by fun_prop⟩
  map_zero_left y := by simp only [Path.source, const, ContinuousMap.const_apply]
  map_one_left y := by simp only [Path.target, const, ContinuousMap.const_apply]
  prop' t y hy := rfl

/-- Given a level homotopy from `f₀` to `f₁`,
produce a level homotopy from `g ∘ f₀` to `g ∘ f₁`. -/
def map (g : C(X, Y)) (L : LevelHomotopy f₀ f₁ p) :
    LevelHomotopy (GenLoop.inducedMap n x₀ g f₀) (GenLoop.inducedMap n x₁ g f₁)
      (p.map g.continuous) where
  toHomotopy := (ContinuousMap.Homotopy.refl g).comp L.toHomotopy
  prop' t y hy := by
    simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.Homotopy.coe_toContinuousMap, Path.map_coe,
      Function.comp_apply]
    change ((ContinuousMap.Homotopy.refl g).comp L.toHomotopy) (t, y) = _
    simp only [ContinuousMap.Homotopy.comp_apply, ContinuousMap.Homotopy.refl_apply]
    congr 1
    exact L.prop' t y hy

/-- Concatenation in a cube coordinate commutes with a level homotopy.
This part is new: it supplies the multiplicative API absent from the pinned file. -/
noncomputable def transAt (i : Fin n) {a b : Ω^ (Fin n) X x₀} {a' b' : Ω^ (Fin n) X x₁}
    (K : LevelHomotopy a a' p) (L : LevelHomotopy b b' p) :
    LevelHomotopy (_root_.GenLoop.transAt i a b) (_root_.GenLoop.transAt i a' b') p where
  toFun z := if (z.2 i : ℝ) ≤ 1 / 2 then
    K.toFun (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i)))
    else L.toFun (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i - 1)))
  continuous_toFun := by
    apply Continuous.if_le
    · exact K.toContinuousMap.continuous.comp (by fun_prop)
    · exact L.toContinuousMap.continuous.comp (by fun_prop)
    · fun_prop
    · exact continuous_const
    · intro z hz
      have h₁ : Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i)) ∈ ∂I^n := by
        refine ⟨i, Or.inr ?_⟩
        rw [Function.update_self]
        apply Subtype.ext
        norm_num [hz]
      have h₂ : Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * z.2 i - 1)) ∈ ∂I^n := by
        refine ⟨i, Or.inl ?_⟩
        rw [Function.update_self]
        apply Subtype.ext
        norm_num [hz]
      exact (K.prop' z.1 _ h₁).trans (L.prop' z.1 _ h₂).symm
  map_zero_left z := by
    change (if (z i : ℝ) ≤ 1 / 2 then K.toFun (0, _) else L.toFun (0, _)) =
      (if (z i : ℝ) ≤ 1 / 2 then a _ else b _)
    split_ifs
    · exact K.apply_zero _
    · exact L.apply_zero _
  map_one_left z := by
    change (if (z i : ℝ) ≤ 1 / 2 then K.toFun (1, _) else L.toFun (1, _)) =
      (if (z i : ℝ) ≤ 1 / 2 then a' _ else b' _)
    split_ifs
    · exact K.apply_one _
    · exact L.apply_one _
  prop' t z hz := by
    let aₜ : Ω^ (Fin n) X (p t) :=
      ⟨⟨fun u => K.toFun (t, u), K.toContinuousMap.continuous.comp (by fun_prop)⟩, K.prop' t⟩
    let bₜ : Ω^ (Fin n) X (p t) :=
      ⟨⟨fun u => L.toFun (t, u), L.toContinuousMap.continuous.comp (by fun_prop)⟩, L.prop' t⟩
    exact (_root_.GenLoop.transAt i aₜ bₜ).property z hz

end LevelHomotopy



/-- If `f` and `g` are `GenLoop`s at `x₀` such that there is a `LevelHomotopy` from `f` to `g`
along a null-homotopic loop `p`, then `f` and `g` are homotopic as `GenLoop`s
(i.e., homotopic rel `∂I^n`). -/
theorem homotopic_of_levelHomotopy_along_null_loop {f g : Ω^ (Fin n) X x₀}
    {p : Ω X x₀} (H : LevelHomotopy f g p) (pnull : Path.Homotopic p (Path.refl _)) :
    GenLoop.Homotopic f g := by
  let P := pnull.some
  let A : C(CubeHEP.Cube n, C(I, X)) :=
    (H.toContinuousMap.comp ContinuousMap.prodSwap).curry
  let B : C(I × (_root_.Cube.boundary (Fin n)), C(I, X)) :=
    ⟨fun z => ⟨fun t => P (z.1, t), by fun_prop⟩, by
      apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun z : (I × (_root_.Cube.boundary (Fin n))) × I => P (z.1.1, z.2))
      fun_prop⟩
  have h₀ (z : _root_.Cube.boundary (Fin n)) : B (0, z) = A z.val := by
    apply ContinuousMap.ext
    intro t
    exact (P.apply_zero t).trans (H.prop' t z.val z.property).symm
  let F := CubeHEP.extension n A B h₀
  have hF (s : I) (z : CubeHEP.Cube n) (hz : z ∈ _root_.Cube.boundary (Fin n)) (t : I) :
      F (s, z) t = P (s, t) :=
    ContinuousMap.congr_fun (CubeHEP.extension_boundary n A B h₀ s ⟨z, hz⟩) t
  have hF₀ (z : CubeHEP.Cube n) (t : I) : F (0, z) t = H.toFun (t, z) :=
    ContinuousMap.congr_fun (CubeHEP.extension_initial n A B h₀ z) t
  let f' : Ω^ (Fin n) X x₀ :=
    ⟨⟨fun z => F (1, z) 0, by fun_prop⟩, fun z hz => (hF 1 z hz 0).trans (P.source 1)⟩
  let g' : Ω^ (Fin n) X x₀ :=
    ⟨⟨fun z => F (1, z) 1, by fun_prop⟩, fun z hz => (hF 1 z hz 1).trans (P.target 1)⟩
  have hf : GenLoop.Homotopic f f' := ⟨{
    toFun z := F (z.1, z.2) 0
    continuous_toFun := by fun_prop
    map_zero_left z := (hF₀ z 0).trans (H.apply_zero z)
    map_one_left _ := rfl
    prop' s z hz := ((hF s z hz 0).trans (P.source s)).trans (f.property z hz).symm }⟩
  have hg : GenLoop.Homotopic g g' := ⟨{
    toFun z := F (z.1, z.2) 1
    continuous_toFun := by fun_prop
    map_zero_left z := (hF₀ z 1).trans (H.apply_one z)
    map_one_left _ := rfl
    prop' s z hz := ((hF s z hz 1).trans (P.target s)).trans (g.property z hz).symm }⟩
  have hfg : GenLoop.Homotopic f' g' := ⟨{
    toFun z := F (1, z.2) z.1
    continuous_toFun := by fun_prop
    map_zero_left _ := rfl
    map_one_left _ := rfl
    prop' t z hz := ((hF 1 z hz t).trans (P.apply_one t)).trans (f'.property z hz).symm }⟩
  exact hf.trans (hfg.trans hg.symm)

/-- Suppose `f`, `g` and `h` are `GenLoop`s,
`K` is a level homotopy from `f` to `g` along a path `p`, and
`L` is a level homotopy from `f` to `h` along a path `q`.
If `p` and `q` are homotopic as paths (i.e., rel endpoints),
then `g` and `h` are homotopic as `GenLoop`s (i.e., rel `∂I^n`). -/
theorem homotopic_of_levelHomotopy_along_homotopic_paths
    {f : Ω^ (Fin n) X x₀} {g h : Ω^ (Fin n) X x₁} {p q : Path x₀ x₁}
    (K : LevelHomotopy f g p) (L : LevelHomotopy f h q) (pq : Path.Homotopic p q) :
    GenLoop.Homotopic g h := by
  apply homotopic_of_levelHomotopy_along_null_loop (K.symm.trans L)
  have pq_pp : (p.symm.trans q).Homotopic (p.symm.trans p) :=
    (Path.Homotopic.refl p.symm).hcomp pq.symm
  have pp_0 : (p.symm.trans p).Homotopic (Path.refl _) :=
    Nonempty.intro (Path.Homotopy.reflSymmTrans p).symm
  exact pq_pp.trans pp_0


/-- `ChangeBasePt` -/
structure ChangeBasePt (f₀ : Ω^ (Fin n) X x₀) (p : Path x₀ x₁) where
  /-- `res` -/
  res : Ω^ (Fin n) X x₁
  /-- `levelHomotopy` -/
  levelHomotopy : LevelHomotopy f₀ res p

namespace ChangeBasePt

/-- `get` -/
noncomputable def get
    (f₀ : Ω^ (Fin n) X x₀) (p : Path x₀ x₁) : ChangeBasePt f₀ p := by
  let h : C(I × (_root_.Cube.boundary (Fin n)), X) := ⟨fun z => p z.1, by fun_prop⟩
  have h₀ (z : _root_.Cube.boundary (Fin n)) : h (0, z) = f₀.val z.val :=
    p.source.trans (f₀.property z.val z.property).symm
  let H := CubeHEP.extension n f₀.val h h₀
  let f₁ : Ω^ (Fin n) X x₁ := ⟨⟨fun z => H (1, z), by fun_prop⟩,
    fun z hz => (CubeHEP.extension_boundary n f₀.val h h₀ 1 ⟨z, hz⟩).trans p.target⟩
  exact ⟨f₁, {
    toContinuousMap := H
    map_zero_left z := CubeHEP.extension_initial n f₀.val h h₀ z
    map_one_left _ := rfl
    prop' t z hz := CubeHEP.extension_boundary n f₀.val h h₀ t ⟨z, hz⟩ }⟩

end ChangeBasePt

/-- `«term(_#_)»` -/
local notation "(" p " # " f₀ ")" =>
  GenLoop.ChangeBasePt.res (GenLoop.ChangeBasePt.get f₀ p)
/-- `«term(_#~_)»` -/
local notation "(" p " #~ " f₀ ")" =>
  GenLoop.ChangeBasePt.levelHomotopy (GenLoop.ChangeBasePt.get f₀ p)

namespace ChangeBasePt

/-- If `p` and `q` are homotopic paths (rel endpoints), then `p# = q#`
in the sense that `(p # f)` and `(q # f)` are homotopic `GenLoop`s for all `f`.
See also `HomotopyGroup.changeBasePt.eq_of_path_homotopic`. -/
lemma homotopic_of_path_homotopic {f₀ : Ω^ (Fin n) X x₀}
    {p q : Path x₀ x₁} (pq : Path.Homotopic p q) :
    GenLoop.Homotopic (p # f₀) (q # f₀) :=
  homotopic_of_levelHomotopy_along_homotopic_paths (p #~ f₀) (q #~ f₀) pq

/-- `p#` sends (the homotopy class of) the const loop at `x₀` to
(the homotopy class of) the const loop at `x₁`. -/
lemma apply_const {p : Path x₀ x₁} :
    GenLoop.Homotopic (p # const) <| @const (Fin n) _ _ _ :=
  homotopic_of_levelHomotopy_along_homotopic_paths
    (p #~ const) GenLoop.LevelHomotopy.constLoops (Path.Homotopic.refl p)

/-- Changing base point along the constant path `Path.refl _` does nothing. -/
lemma along_const {f : Ω^ (Fin n) X x₀} :
    GenLoop.Homotopic f (Path.refl _ # f) :=
  Nonempty.intro
    { toHomotopy := (Path.refl _ #~ f).toHomotopy
      prop' t y hy := by
        change (_ #~ _).toFun _ = _
        rw [(Path.refl _ #~ f).prop' t y hy, f.property y hy]
        rfl }

/-- Changing base point along a null-homotopic loop `p` does nothing. -/
lemma along_null_path {f : Ω^ (Fin n) X x₀}
    {p : Ω X x₀} (pnull : Path.Homotopic p (Path.refl _)) :
    GenLoop.Homotopic f (p # f) :=
  along_const.trans <| homotopic_of_path_homotopic pnull.symm

/-- `(q # (p # f)) ≈ (p.trans q # f)` -/
lemma trans {p : Path x₀ x₁} {q : Path x₁ x₂} {f : Ω^ (Fin n) X x₀} :
    GenLoop.Homotopic (q # (p # f)) (p.trans q # f) :=
  homotopic_of_levelHomotopy_along_homotopic_paths
    (GenLoop.LevelHomotopy.trans (p #~ f) (q #~ (p # f))) (p.trans q #~ f) (Path.Homotopic.refl _)

/-- `(q # (p # f)) ≈ (r # f)` if `r ≈ p.trans q`. -/
lemma trans' {p : Path x₀ x₁} {q : Path x₁ x₂} {r : Path x₀ x₂} {f : Ω^ (Fin n) X x₀}
    (r_pq : Path.Homotopic r (p.trans q)) :
    GenLoop.Homotopic (q # (p # f)) (r # f) :=
  trans.trans <| homotopic_of_path_homotopic r_pq.symm

/-- Transport commutes with concatenation of based cubes, up to relative homotopy. -/
theorem transAt_homotopic (i : Fin n) (p : Path x₀ x₁) (a b : Ω^ (Fin n) X x₀) :
    GenLoop.Homotopic (p # _root_.GenLoop.transAt i a b)
      (_root_.GenLoop.transAt i (p # a) (p # b)) :=
  homotopic_of_levelHomotopy_along_homotopic_paths
    (p #~ _root_.GenLoop.transAt i a b)
    (LevelHomotopy.transAt i (p #~ a) (p #~ b)) (Path.Homotopic.refl p)

end ChangeBasePt

/-- `ChangeBasePt` commutes with the induced map, up to homotopy:
```
Ω^ (Fin n) X x₀  ------ f* ---->  Ω^ (Fin n) Y (f x₀)
      |                                    |
      p#                                (f ∘ p)#
      |                                    |
      v                                    v
Ω^ (Fin n) X x₁  ------ f* ---->  Ω^ (Fin n) Y (f x₁)
```
See also `HomotopyGroup.map_changeBasePt_eq_changeBasePt_map`.
-/
lemma map_changeBasePt_homotopic_changeBasePt_map
    {p : Path x₀ x₁} {α : Ω^ (Fin n) X x₀} (f : C(X, Y)) :
    GenLoop.Homotopic (GenLoop.inducedMap n x₁ f (p # α))
      (p.map f.continuous # GenLoop.inducedMap n x₀ f α) :=
  homotopic_of_levelHomotopy_along_homotopic_paths (GenLoop.LevelHomotopy.map f (p #~ α))
    (_ #~ _) (Path.Homotopic.refl _)

end GenLoop



local notation "(" p " # " f₀ ")" => GenLoop.ChangeBasePt.res (GenLoop.ChangeBasePt.get f₀ p)
local notation "(" p " #~ " f₀ ")" => GenLoop.ChangeBasePt.levelHomotopy (GenLoop.ChangeBasePt.get f₀ p)

/-- Transport an element of `π_ n X (p 0)` along the path `p`. -/
noncomputable def HomotopyGroup.changeBasePt (n : ℕ) (p : Path x₀ x₁) :
    π_ n X x₀ → π_ n X x₁ := by
  apply Quotient.map fun f₀ ↦ (p # f₀)
  intro f₀ g₀ eq₀
  let Hf := (p #~ f₀)
  let Hg := (p #~ g₀)
  let L := GenLoop.LevelHomotopy.reflOfGenLoopHomotopic eq₀
  apply GenLoop.homotopic_of_levelHomotopy_along_homotopic_paths Hf (L.trans Hg)
  exact Nonempty.intro <| (Path.Homotopy.reflTrans _).symm


namespace HomotopyGroup

/-- Changing basepoint along the constant path fixes every homotopy class. -/
theorem changeBasePt_refl (n : ℕ) (a : π_ n X x₀) :
    changeBasePt n (Path.refl x₀) a = a := by
  induction a using Quotient.inductionOn with
  | h f => exact Quotient.sound GenLoop.ChangeBasePt.along_const.symm

/-- Transport is compatible with concatenation of the basepoint paths. -/
theorem changeBasePt_trans (n : ℕ) (p : Path x₀ x₁) (q : Path x₁ x₂)
    (a : π_ n X x₀) :
    changeBasePt n q (changeBasePt n p a) = changeBasePt n (p.trans q) a := by
  induction a using Quotient.inductionOn with
  | h f => exact Quotient.sound GenLoop.ChangeBasePt.trans

/-- Homotopic basepoint paths induce the same map. -/
theorem changeBasePt_eq_of_path_homotopic {p q : Path x₀ x₁}
    (hpq : p.Homotopic q) : changeBasePt n p = changeBasePt n q := by
  funext a
  induction a using Quotient.inductionOn with
  | h f => exact Quotient.sound (GenLoop.ChangeBasePt.homotopic_of_path_homotopic hpq)

/-- Changing basepoint is an equivalence on actual Mathlib homotopy groups. -/
noncomputable def piEquiv (n : ℕ) (p : Path x₀ x₁) : π_ n X x₀ ≃ π_ n X x₁ where
  toFun := changeBasePt n p
  invFun := changeBasePt n p.symm
  left_inv a := by
    rw [changeBasePt_trans]
    have hp := changeBasePt_eq_of_path_homotopic (n := n)
      (show (p.trans p.symm).Homotopic (Path.refl x₀) from
        ⟨(Path.Homotopy.reflTransSymm p).symm⟩)
    rw [hp, changeBasePt_refl]
  right_inv a := by
    rw [changeBasePt_trans]
    have hp := changeBasePt_eq_of_path_homotopic (n := n)
      (show (p.symm.trans p).Homotopic (Path.refl x₁) from
        ⟨(Path.Homotopy.reflSymmTrans p).symm⟩)
    rw [hp, changeBasePt_refl]

/-- Vanishing of a homotopy group is invariant under a path of basepoints. -/
theorem subsingleton_of_path (n : ℕ) (p : Path x₀ x₁)
    [Subsingleton (π_ n X x₀)] : Subsingleton (π_ n X x₁) :=
  (piEquiv n p).symm.injective.subsingleton

/-- A vanishing homotopy group of a path-connected space vanishes at every point. -/
theorem subsingleton_at_all_basepoints (n : ℕ) (x₀ : X) [PathConnectedSpace X]
    [Subsingleton (π_ n X x₀)] (x₁ : X) : Subsingleton (π_ n X x₁) :=
  subsingleton_of_path n (PathConnectedSpace.somePath x₀ x₁)

/-- Transport along a path is a homomorphism in every positive degree. -/
noncomputable def changeBasePtHom (n : ℕ) (p : Path x₀ x₁) :
    π_ (n + 1) X x₀ →* π_ (n + 1) X x₁ where
  toFun := changeBasePt (n + 1) p
  map_one' := Quotient.sound GenLoop.ChangeBasePt.apply_const
  map_mul' := by
    intro a b
    induction a using Quotient.inductionOn with
    | h f =>
      induction b using Quotient.inductionOn with
      | h g =>
        have hs := _root_.HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := f) (q := g)
        have ht := _root_.HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
          (p := (p # f)) (q := (p # g))
        exact (congrArg (changeBasePt (n + 1) p) hs).trans
          ((Quotient.sound (GenLoop.ChangeBasePt.transAt_homotopic 0 p g f)).trans ht.symm)

/-- Positive homotopy groups at path-connected basepoints are isomorphic as groups. -/
noncomputable def piMulEquiv (n : ℕ) (p : Path x₀ x₁) :
    π_ (n + 1) X x₀ ≃* π_ (n + 1) X x₁ where
  toEquiv := piEquiv (n + 1) p
  map_mul' := (changeBasePtHom n p).map_mul

/-- Finiteness transfers along a path of basepoints. -/
theorem finite_of_path (n : ℕ) (p : Path x₀ x₁) [Finite (π_ n X x₀)] :
    Finite (π_ n X x₁) := Finite.of_equiv _ (piEquiv n p)

/-- Finite generation transfers along a path of basepoints. -/
theorem fg_of_path (n : ℕ) (p : Path x₀ x₁) [Group.FG (π_ (n + 1) X x₀)] :
    Group.FG (π_ (n + 1) X x₁) :=
  Group.fg_of_surjective (f := (piMulEquiv n p).toMonoidHom) (piMulEquiv n p).surjective

/-- Torsion transfers along a path of basepoints. -/
theorem torsion_of_path (n : ℕ) (p : Path x₀ x₁) (h : IsMulTorsion (π_ (n + 1) X x₀)) :
    IsMulTorsion (π_ (n + 1) X x₁) :=
  IsMulTorsion.of_surjective (f := (piMulEquiv n p).toMonoidHom) (piMulEquiv n p).surjective h

/-- The transport map is natural with respect to continuous maps. -/
theorem changeBasePt_naturality (n : ℕ) (p : Path x₀ x₁) (f : C(X, Y))
    (a : π_ n X x₀) :
    _root_.HomotopyGroup.inducedMap n x₁ f (changeBasePt n p a) =
      changeBasePt n (p.map f.continuous) (_root_.HomotopyGroup.inducedMap n x₀ f a) := by
  induction a using Quotient.inductionOn with
  | h q => exact Quotient.sound (GenLoop.map_changeBasePt_homotopic_changeBasePt_map f)

end HomotopyGroup

end BasepointPath
end Submission.Obl.hs304_postnikov_mapping_fiber_homotopy
