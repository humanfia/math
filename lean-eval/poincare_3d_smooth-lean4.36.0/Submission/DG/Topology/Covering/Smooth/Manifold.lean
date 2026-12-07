-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Covering/Truncation/Homotopy.lean, DifferentialGeometry/Topology/Covering/FundamentalGroup/Countability.lean, DifferentialGeometry/Topology/Covering/Smooth/Manifold.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Path
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Subpath
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Submission.DG.Topology.Covering.CoveringMap
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Covering/Truncation/Homotopy.lean ======
section


noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

open Set unitInterval

def concatTrans {X : Type*} [TopologicalSpace X]
    {k : ℕ} {p : Fin (k + 1) → X}
    (F : (i : Fin k) → _root_.Path (p i.castSucc) (p i.succ)) :
    _root_.Path (p 0) (p (Fin.last k)) :=
  _root_.Path.concat p F

namespace TruncateHomotopy

variable {X : Type*} [TopologicalSpace X]


private def truncParam (t₀ t₁ : ℝ) (s : I) : ℝ := min (max (s : ℝ) t₀) t₁


private def linParam (t₀ t₁ : ℝ) (s : I) : ℝ := (1 - (s : ℝ)) * t₀ + (s : ℝ) * t₁

private lemma continuous_truncParam (t₀ t₁ : ℝ) :
    Continuous (truncParam t₀ t₁) := by
  unfold truncParam
  exact (continuous_subtype_val.max continuous_const).min continuous_const

private lemma continuous_linParam (t₀ t₁ : ℝ) :
    Continuous (linParam t₀ t₁) := by
  unfold linParam
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private lemma truncParam_zero {t₀ t₁ : ℝ} (h0 : 0 ≤ t₀) (h : t₀ ≤ t₁) :
    truncParam t₀ t₁ (0 : I) = t₀ := by
  unfold truncParam
  rw [Icc.coe_zero, max_eq_right h0, min_eq_left h]

private lemma truncParam_one {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (h1 : t₁ ≤ 1) :
    truncParam t₀ t₁ (1 : I) = t₁ := by
  unfold truncParam
  rw [Icc.coe_one]
  have h_max : max (1 : ℝ) t₀ = 1 := max_eq_left (h.trans h1)
  rw [h_max, min_eq_right h1]

private lemma linParam_zero (t₀ t₁ : ℝ) :
    linParam t₀ t₁ (0 : I) = t₀ := by
  unfold linParam
  rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]

private lemma linParam_one (t₀ t₁ : ℝ) :
    linParam t₀ t₁ (1 : I) = t₁ := by
  unfold linParam
  rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]

end TruncateHomotopy

open TruncateHomotopy in
lemma truncateOfLE_homotopic_subpath
    {X : Type*} [TopologicalSpace X] {a b : X} (γ : _root_.Path a b)
    {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (ht₀ : t₀ ∈ I) (ht₁ : t₁ ∈ I) :
    (γ.truncateOfLE h).Homotopic
      ((γ.subpath ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩).cast
        (_root_.Path.extend_extends' γ ⟨t₀, ht₀⟩)
        (_root_.Path.extend_extends' γ ⟨t₁, ht₁⟩)) := by
  refine ⟨{
    toFun := fun ut => γ.extend
      ((1 - (ut.1 : ℝ)) * truncParam t₀ t₁ ut.2 + (ut.1 : ℝ) * linParam t₀ t₁ ut.2)
    continuous_toFun := ?cont
    map_zero_left := ?mz
    map_one_left := ?mo
    prop' := ?prop }⟩
  case cont =>
    refine γ.continuous_extend.comp ?_
    refine ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_truncParam t₀ t₁).comp continuous_snd)).add ?_
    exact (continuous_subtype_val.comp continuous_fst).mul
      ((continuous_linParam t₀ t₁).comp continuous_snd)
  case mz =>
    intro s
    change γ.extend ((1 - ((0 : I) : ℝ)) * truncParam t₀ t₁ s
        + ((0 : I) : ℝ) * linParam t₀ t₁ s)
      = (γ.truncateOfLE h).toContinuousMap s
    rw [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    change γ.extend (truncParam t₀ t₁ s) = (γ.truncateOfLE h) s
    unfold truncParam
    have hcoe :
        ((γ.truncateOfLE h) s : X) = ((γ.truncate t₀ t₁) s : X) := by
      simp [_root_.Path.truncateOfLE, _root_.Path.cast_coe]
    rw [hcoe]
    rfl
  case mo =>
    intro s
    change γ.extend ((1 - ((1 : I) : ℝ)) * truncParam t₀ t₁ s
        + ((1 : I) : ℝ) * linParam t₀ t₁ s)
      = ((γ.subpath ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩).cast _ _).toContinuousMap s
    rw [Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    change γ.extend (linParam t₀ t₁ s) = ((γ.subpath ⟨t₀, ht₀⟩ ⟨t₁, ht₁⟩).cast _ _) s
    rw [_root_.Path.cast_coe]
    change γ.extend (linParam t₀ t₁ s)
        = γ (Icc.convexComb (⟨t₀, ht₀⟩ : I) ⟨t₁, ht₁⟩ s)
    unfold linParam
    have hmem : ((1 - (s : ℝ)) * t₀ + (s : ℝ) * t₁) ∈ (Icc 0 1 : Set ℝ) :=
      (Icc.convexComb (⟨t₀, ht₀⟩ : I) ⟨t₁, ht₁⟩ s).2
    rw [_root_.Path.extend_apply _ hmem]
    congr
  case prop =>
    intro u s hs
    rcases hs with hs0 | hs1
    · subst hs0
      change γ.extend ((1 - (u : ℝ)) * truncParam t₀ t₁ 0 + (u : ℝ) * linParam t₀ t₁ 0)
          = (γ.truncateOfLE h).toContinuousMap 0
      rw [truncParam_zero ht₀.1 h, linParam_zero]
      have hcomb : (1 - (u : ℝ)) * t₀ + (u : ℝ) * t₀ = t₀ := by ring
      rw [hcomb]
      change γ.extend t₀ = (γ.truncateOfLE h) 0
      rw [_root_.Path.source]
    · rw [Set.mem_singleton_iff] at hs1
      subst hs1
      change γ.extend ((1 - (u : ℝ)) * truncParam t₀ t₁ 1 + (u : ℝ) * linParam t₀ t₁ 1)
          = (γ.truncateOfLE h).toContinuousMap 1
      rw [truncParam_one h ht₁.2, linParam_one]
      have hcomb : (1 - (u : ℝ)) * t₁ + (u : ℝ) * t₁ = t₁ := by ring
      rw [hcomb]
      change γ.extend t₁ = (γ.truncateOfLE h) 1
      rw [_root_.Path.target]

lemma Path_concat_cast_eq {X : Type*} [TopologicalSpace X] :
    ∀ {k : ℕ} {p p' : Fin (k + 1) → X} (heq : ∀ i, p i = p' i)
      (F : (i : Fin k) → _root_.Path (p i.castSucc) (p i.succ)),
      _root_.Path.concat p' (fun i =>
          (F i).cast (heq i.castSucc).symm (heq i.succ).symm) =
        (_root_.Path.concat p F).cast (heq 0).symm (heq (Fin.last k)).symm
  | 0, _, _, heq, F => by
      rw [_root_.Path.concat_zero, _root_.Path.concat_zero]
      apply _root_.Path.ext
      ext s
      change _root_.Path.refl _ s = _root_.Path.refl _ s
      simp only [_root_.Path.refl_apply]
      exact (heq 0).symm
  | n + 1, p, p', heq, F => by
      rw [_root_.Path.concat_succ, _root_.Path.concat_succ]
      have ih := Path_concat_cast_eq (k := n)
        (p := p ∘ Fin.castSucc) (p' := p' ∘ Fin.castSucc)
        (fun i => heq i.castSucc)
        (fun i => F i.castSucc)
      apply _root_.Path.ext
      ext s
      change (_root_.Path.trans _ _) s = (_root_.Path.trans _ _) s
      simp only [_root_.Path.trans_apply]
      split_ifs with hs
      · have h2s_mem : 2 * (s : ℝ) ∈ I :=
          (mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩
        have key := congr_fun (congr_arg DFunLike.coe ih) ⟨2 * (s : ℝ), h2s_mem⟩
        rw [_root_.Path.cast_coe] at key
        exact key
      · rfl

lemma Path.trans_truncate_homotopic
    {X : Type*} [TopologicalSpace X] {a b : X} (γ : _root_.Path a b)
    {k : ℕ} (t : Fin (k + 1) → unitInterval)
    (ht0 : t 0 = 0) (htlast : t (Fin.last k) = 1)
    (htmono : Monotone t) :
    γ.Homotopic
      ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ))
          (fun i : Fin k => γ.truncateOfLE
            (show ((t i.castSucc : I) : ℝ) ≤ ((t i.succ : I) : ℝ) from
              htmono (Fin.castSucc_le_succ i)))).cast
        (by
          show a = γ.extend ((t 0 : I) : ℝ)
          rw [ht0]
          simp)
        (by
          show b = γ.extend ((t (Fin.last k) : I) : ℝ)
          rw [htlast]
          simp)) := by
  set F : (i : Fin k) →
      _root_.Path (γ.extend ((t i.castSucc : I) : ℝ)) (γ.extend ((t i.succ : I) : ℝ)) :=
    fun i => γ.truncateOfLE
      (show ((t i.castSucc : I) : ℝ) ≤ ((t i.succ : I) : ℝ) from
        htmono (Fin.castSucc_le_succ i)) with hFdef
  set G : (i : Fin k) →
      _root_.Path (γ (t i.castSucc : I)) (γ (t i.succ : I)) :=
    fun i => γ.subpath (t i.castSucc) (t i.succ) with hGdef
  have hpEq : ∀ i : Fin (k + 1),
      γ.extend ((t i : I) : ℝ) = γ (t i : I) :=
    fun i => _root_.Path.extend_extends' γ (t i : (Icc 0 1 : Set ℝ))
  set G' : (i : Fin k) →
      _root_.Path (γ.extend ((t i.castSucc : I) : ℝ)) (γ.extend ((t i.succ : I) : ℝ)) :=
    fun i => (G i).cast (hpEq i.castSucc) (hpEq i.succ) with hG'def
  have hFG' : ∀ i : Fin k, (F i).Homotopic (G' i) := by
    intro i
    have hbridge := truncateOfLE_homotopic_subpath γ
      (h := htmono (Fin.castSucc_le_succ i))
      (ht₀ := (t i.castSucc).2) (ht₁ := (t i.succ).2)
    convert hbridge using 2
  have hConcat_FG' :
      (concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) F).Homotopic
        (concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) G') := by
    unfold concatTrans
    exact _root_.Path.Homotopic.concat_hcomp (n := k)
      (fun i => γ.extend ((t i : I) : ℝ)) F G' hFG'
  have hConcat_G'_G :
      (concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) G' : _root_.Path _ _)
        = (_root_.Path.concat (fun i => γ (t i : I)) G).cast (hpEq 0) (hpEq (Fin.last k)) := by
    have hpEq' : ∀ i : Fin (k + 1), γ (t i : I) = γ.extend ((t i : I) : ℝ) :=
      fun i => (hpEq i).symm
    have := Path_concat_cast_eq (k := k)
      (p := fun i => γ (t i : I))
      (p' := fun i => γ.extend ((t i : I) : ℝ))
      hpEq' G
    simpa only [concatTrans, hG'def] using this
  have hConcat_G_subpath :
      (_root_.Path.concat (fun i => γ (t i : I)) G).Homotopic
        (γ.subpath (t 0) (t (Fin.last k))) := by
    have := _root_.Path.Homotopic.concat_subpath γ t
    simpa only [hGdef, Function.comp_def] using this
  have h0 : a = γ.extend ((t 0 : I) : ℝ) := by rw [ht0]; simp
  have hk : b = γ.extend ((t (Fin.last k) : I) : ℝ) := by rw [htlast]; simp
  have h0' : a = γ (t 0 : I) := by rw [ht0]; simp
  have hk' : b = γ (t (Fin.last k) : I) := by rw [htlast]; simp
  have step4 :
      ((γ.subpath (t 0) (t (Fin.last k))).cast h0' hk' : _root_.Path a b) = γ := by
    apply _root_.Path.ext
    ext s
    rw [_root_.Path.cast_coe]
    change γ (Icc.convexComb (t 0 : I) (t (Fin.last k) : I) s) = γ s
    congr 1
    apply Subtype.ext
    simp [ht0, htlast]
  have step1 :
      ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) F).cast h0 hk).Homotopic
        ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) G').cast h0 hk) :=
    _root_.Path.Homotopic.pathCast hConcat_FG' h0 hk
  have step2 :
      ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) G').cast h0 hk : _root_.Path a b)
        = (_root_.Path.concat (fun i => γ (t i : I)) G).cast h0' hk' := by
    apply _root_.Path.ext
    ext s
    rw [hConcat_G'_G]
    simp [_root_.Path.cast_coe]
  have step3 :
      ((_root_.Path.concat (fun i => γ (t i : I)) G).cast h0' hk').Homotopic
        ((γ.subpath (t 0) (t (Fin.last k))).cast h0' hk') :=
    _root_.Path.Homotopic.pathCast hConcat_G_subpath h0' hk'
  have chain1 :
      ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) F).cast h0 hk).Homotopic
        ((_root_.Path.concat (fun i => γ (t i : I)) G).cast h0' hk') := by
    rw [← step2]; exact step1
  have chain2 :
      ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) F).cast h0 hk).Homotopic
        ((γ.subpath (t 0) (t (Fin.last k))).cast h0' hk') :=
    chain1.trans step3
  have step4_h :
      ((γ.subpath (t 0) (t (Fin.last k))).cast h0' hk').Homotopic γ := by
    rw [step4]
  have chain3 :
      ((concatTrans (p := fun i => γ.extend ((t i : I) : ℝ)) F).cast h0 hk).Homotopic γ :=
    chain2.trans step4_h
  exact chain3.symm

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Topology/Covering/Truncation/Homotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/FundamentalGroup/Countability.lean ======
section


open Set Function

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

theorem uc_pi1_countable_basis_refinement
    (X : Type*) [TopologicalSpace X] [Nonempty X]
    [SecondCountableTopology X]
    [LocallyPathConnectedSpace X]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace X] :
    ∃ B : ℕ → Set X,
      (∀ n, IsOpen (B n)) ∧
      (∀ n, IsPathConnected (B n)) ∧
      (∀ n, ∀ (x : X) (_ : x ∈ B n) (γ : _root_.Path x x),
        Set.range γ.toContinuousMap ⊆ B n →
          (⟦γ⟧ : _root_.Path.Homotopic.Quotient x x) = ⟦_root_.Path.refl x⟧) ∧
      TopologicalSpace.IsTopologicalBasis (Set.range B) := by
  classical
  let Good : Set (Set X) :=
    { V : Set X |
        IsOpen V ∧ IsPathConnected V ∧
        ∃ y ∈ V, ∃ Wy ∈ nhds y, V ⊆ Wy ∧
          (∀ γ : _root_.Path y y,
              Set.range γ.toContinuousMap ⊆ Wy →
                (⟦γ⟧ : _root_.Path.Homotopic.Quotient y y)
                  = ⟦_root_.Path.refl y⟧) }
  have hGood_null :
      ∀ V ∈ Good, ∀ (x : X) (_ : x ∈ V) (γ : _root_.Path x x),
        Set.range γ.toContinuousMap ⊆ V →
          (⟦γ⟧ : _root_.Path.Homotopic.Quotient x x) = ⟦_root_.Path.refl x⟧ := by
    rintro V ⟨_hVopen, hVpc, y, hyV, Wy, _hWynhd, hVWy, hWynull⟩ x hxV γ hγV
    have hγV' : ∀ t : unitInterval, γ t ∈ V := by
      intro t
      have ht : (γ t : X) ∈ Set.range γ.toContinuousMap :=
        ⟨t, by simp [Path.coe_toContinuousMap]⟩
      exact hγV ht
    obtain ⟨α, hα⟩ : JoinedIn V y x := hVpc.joinedIn y hyV x hxV
    set δ : _root_.Path y y := α.trans (γ.trans α.symm) with hδdef
    have hδRange : Set.range δ.toContinuousMap ⊆ Wy := by
      have hα_range : Set.range (α : unitInterval → X) ⊆ V := by
        rintro _ ⟨t, rfl⟩; exact hα t
      have hαsymm_range : Set.range (α.symm : unitInterval → X) ⊆ V := by
        rw [Path.symm_range]; exact hα_range
      have hγ_range : Set.range (γ : unitInterval → X) ⊆ V := by
        rintro _ ⟨t, rfl⟩; exact hγV' t
      have hinner : Set.range ((γ.trans α.symm) : unitInterval → X) ⊆ V := by
        rw [Path.trans_range]
        exact Set.union_subset hγ_range hαsymm_range
      have houter : Set.range (δ : unitInterval → X) ⊆ V := by
        change Set.range ((α.trans (γ.trans α.symm)) : unitInterval → X) ⊆ V
        rw [Path.trans_range]
        exact Set.union_subset hα_range hinner
      intro z hz
      rcases hz with ⟨t, ht⟩
      have hzV : z ∈ Set.range (δ : unitInterval → X) :=
        ⟨t, by simpa [Path.coe_toContinuousMap] using ht⟩
      exact hVWy (houter hzV)
    have hδnull :
        (⟦δ⟧ : _root_.Path.Homotopic.Quotient y y)
            = ⟦_root_.Path.refl y⟧ := hWynull δ hδRange
    set A : _root_.Path.Homotopic.Quotient y x := ⟦α⟧ with hAdef
    set G : _root_.Path.Homotopic.Quotient x x := ⟦γ⟧ with hGdef
    set Asym : _root_.Path.Homotopic.Quotient x y :=
      _root_.Path.Homotopic.Quotient.symm A with hAsymdef
    have hδ_quot :
        (⟦δ⟧ : _root_.Path.Homotopic.Quotient y y)
          = _root_.Path.Homotopic.Quotient.trans A
              (_root_.Path.Homotopic.Quotient.trans G Asym) := by
      have e1 :
          (⟦α.trans (γ.trans α.symm)⟧ : _root_.Path.Homotopic.Quotient y y)
            = _root_.Path.Homotopic.Quotient.trans
                (⟦α⟧ : _root_.Path.Homotopic.Quotient y x)
                (⟦γ.trans α.symm⟧ : _root_.Path.Homotopic.Quotient x y) :=
        _root_.Path.Homotopic.Quotient.mk_trans α (γ.trans α.symm)
      have e2 :
          (⟦γ.trans α.symm⟧ : _root_.Path.Homotopic.Quotient x y)
            = _root_.Path.Homotopic.Quotient.trans
                (⟦γ⟧ : _root_.Path.Homotopic.Quotient x x)
                (⟦α.symm⟧ : _root_.Path.Homotopic.Quotient x y) :=
        _root_.Path.Homotopic.Quotient.mk_trans γ α.symm
      have e3 :
          (⟦α.symm⟧ : _root_.Path.Homotopic.Quotient x y)
            = _root_.Path.Homotopic.Quotient.symm
                (⟦α⟧ : _root_.Path.Homotopic.Quotient y x) :=
        _root_.Path.Homotopic.Quotient.mk_symm α
      change (⟦α.trans (γ.trans α.symm)⟧ : _root_.Path.Homotopic.Quotient y y)
            = _root_.Path.Homotopic.Quotient.trans A
                (_root_.Path.Homotopic.Quotient.trans G
                  (_root_.Path.Homotopic.Quotient.symm A))
      rw [e1, e2, e3]
    have href :
        (⟦_root_.Path.refl y⟧ : _root_.Path.Homotopic.Quotient y y)
          = _root_.Path.Homotopic.Quotient.refl y :=
      _root_.Path.Homotopic.Quotient.mk_refl y
    have hconj :
        _root_.Path.Homotopic.Quotient.trans A
            (_root_.Path.Homotopic.Quotient.trans G Asym)
          = _root_.Path.Homotopic.Quotient.refl y := by
      rw [← hδ_quot, hδnull, href]
    have hAsymA :
        _root_.Path.Homotopic.Quotient.trans Asym A
          = _root_.Path.Homotopic.Quotient.refl x := by
      simp [hAsymdef, _root_.Path.Homotopic.Quotient.symm_trans]
    have h_AG_eq_A :
        _root_.Path.Homotopic.Quotient.trans A G = A := by
      have hassoc :
          _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.trans A G) Asym
            = _root_.Path.Homotopic.Quotient.trans A
                (_root_.Path.Homotopic.Quotient.trans G Asym) :=
        _root_.Path.Homotopic.Quotient.trans_assoc A G Asym
      have h_AGAsym_refl :
          _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.trans A G) Asym
            = _root_.Path.Homotopic.Quotient.refl y := by
        rw [hassoc]; exact hconj
      have step :
          _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.trans
                (_root_.Path.Homotopic.Quotient.trans A G) Asym) A
            = _root_.Path.Homotopic.Quotient.trans
                (_root_.Path.Homotopic.Quotient.refl y) A := by
        rw [h_AGAsym_refl]
      have hAG_simpl :
          _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.trans
                (_root_.Path.Homotopic.Quotient.trans A G) Asym) A
            = _root_.Path.Homotopic.Quotient.trans A G := by
        calc _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.trans
                (_root_.Path.Homotopic.Quotient.trans A G) Asym) A
            = _root_.Path.Homotopic.Quotient.trans
                (_root_.Path.Homotopic.Quotient.trans A G)
                (_root_.Path.Homotopic.Quotient.trans Asym A) := by
              rw [_root_.Path.Homotopic.Quotient.trans_assoc]
          _ = _root_.Path.Homotopic.Quotient.trans
                (_root_.Path.Homotopic.Quotient.trans A G)
                (_root_.Path.Homotopic.Quotient.refl x) := by rw [hAsymA]
          _ = _root_.Path.Homotopic.Quotient.trans A G :=
              _root_.Path.Homotopic.Quotient.trans_refl _
      have h_refl_A :
          _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.refl y) A = A :=
        _root_.Path.Homotopic.Quotient.refl_trans A
      rw [← hAG_simpl, step, h_refl_A]
    have hG_eq :
        G = _root_.Path.Homotopic.Quotient.trans Asym
              (_root_.Path.Homotopic.Quotient.trans A G) := by
      calc G
          = _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.refl x) G :=
            (_root_.Path.Homotopic.Quotient.refl_trans G).symm
        _ = _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.trans Asym A) G := by rw [hAsymA]
        _ = _root_.Path.Homotopic.Quotient.trans Asym
              (_root_.Path.Homotopic.Quotient.trans A G) := by
            rw [_root_.Path.Homotopic.Quotient.trans_assoc]
    rw [hG_eq, h_AG_eq_A]; exact hAsymA
  have hGood_basis : TopologicalSpace.IsTopologicalBasis Good := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · intro V hV; exact hV.1
    · intro x W hxW hWopen
      obtain ⟨Wx, hWxNhd, hWxNull⟩ :=
        DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace.out
          (X := X) x
      have hWxW : Wx ∩ W ∈ nhds x := Filter.inter_mem hWxNhd (hWopen.mem_nhds hxW)
      have hbasis := isOpen_isPathConnected_basis (x := x)
      obtain ⟨V, ⟨hVopen, hxV, hVpc⟩, hVsub⟩ := hbasis.mem_iff.mp hWxW
      refine ⟨V, ?_, hxV, hVsub.trans Set.inter_subset_right⟩
      refine ⟨hVopen, hVpc, x, hxV, Wx, hWxNhd, ?_, ?_⟩
      · exact fun z hz => (hVsub hz).1
      · intro γ hγ; exact hWxNull γ hγ
  obtain ⟨s, hs_sub, hs_count, hs_basis⟩ := hGood_basis.exists_countable
  have hs_nonempty : s.Nonempty := by
    have huniv : (⋃₀ s) = (Set.univ : Set X) := hs_basis.sUnion_eq
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀ : x₀ ∈ ⋃₀ s := by rw [huniv]; trivial
    rcases hx₀ with ⟨V, hVs, _⟩; exact ⟨V, hVs⟩
  obtain ⟨B, hBrange⟩ := hs_count.exists_eq_range hs_nonempty
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro n
    have : B n ∈ s := by rw [hBrange]; exact ⟨n, rfl⟩
    exact (hs_sub this).1
  · intro n
    have : B n ∈ s := by rw [hBrange]; exact ⟨n, rfl⟩
    exact (hs_sub this).2.1
  · intro n x hxBn γ hγ
    have hBnGood : B n ∈ Good := hs_sub (by rw [hBrange]; exact ⟨n, rfl⟩)
    exact hGood_null (B n) hBnGood x hxBn γ hγ
  · rw [← hBrange]; exact hs_basis

theorem uc_pi1_countable_anchors
    (X : Type*) [Nonempty X]
    (B : ℕ → Set X) :
    ∃ anchor : ℕ × ℕ → X,
      ∀ p : ℕ × ℕ, (B p.1 ∩ B p.2).Nonempty → anchor p ∈ B p.1 ∩ B p.2 := by
  classical
  refine ⟨fun p => if h : (B p.1 ∩ B p.2).Nonempty then h.choose
                   else Classical.arbitrary X, ?_⟩
  intro p hp
  simp only [hp, dite_eq_left]
  exact hp.choose_spec

theorem uc_pi1_countable_lebesgue_subdivision
    (X : Type*) [TopologicalSpace X]
    (B : ℕ → Set X) (hBopen : ∀ n, IsOpen (B n))
    (hBcov : (⋃ n, B n) = Set.univ)
    {x : X} (γ : _root_.Path x x) :
    ∃ (k : ℕ) (t : Fin (k + 1) → unitInterval) (idx : Fin k → ℕ),
      t 0 = 0 ∧ t (Fin.last k) = 1 ∧
      (∀ i : Fin k, (t i.castSucc : ℝ) ≤ (t i.succ : ℝ)) ∧
      (∀ i : Fin k,
        ∀ s : unitInterval,
          (t i.castSucc : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (t i.succ : ℝ) →
            γ s ∈ B (idx i)) := by
  classical
  have hγ : Continuous (γ : unitInterval → X) := map_continuous γ
  have hUopen : ∀ n, IsOpen (γ ⁻¹' B n) := fun n => (hBopen n).preimage hγ
  have hUcov : (Set.univ : Set unitInterval) ⊆ ⋃ n, γ ⁻¹' B n := by
    intro s _
    have : (γ s : X) ∈ (⋃ n, B n) := by rw [hBcov]; trivial
    rcases Set.mem_iUnion.mp this with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hcpt : IsCompact (Set.univ : Set unitInterval) :=
    CompactSpace.isCompact_univ
  obtain ⟨δ, hδpos, hδ⟩ :=
    lebesgue_number_lemma_of_metric hcpt hUopen hUcov
  set k : ℕ := ⌊1 / δ⌋₊ + 1 with hkdef
  have hkpos : 0 < k := Nat.succ_pos _
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hkinv : 1 / (k : ℝ) < δ := by
    have hk_gt : (1 / δ : ℝ) < (k : ℝ) := by
      have := Nat.lt_floor_add_one (1 / δ)
      simpa [hkdef, Nat.cast_add, Nat.cast_one] using this
    have hδ_inv_pos : 0 < 1 / δ := by positivity
    have : 1 / (k : ℝ) < 1 / (1 / δ) := by
      apply one_div_lt_one_div_of_lt hδ_inv_pos hk_gt
    simpa using this
  have hmem : ∀ i : Fin (k + 1), (i : ℝ) / k ∈ unitInterval := by
    intro i
    refine ⟨div_nonneg (by positivity) hkR.le, ?_⟩
    have hle : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp i.isLt
    have : ((i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
    exact (div_le_one hkR).mpr this
  let t : Fin (k + 1) → unitInterval := fun i => ⟨(i : ℝ) / k, hmem i⟩
  have hchoose : ∀ i : Fin k, ∃ n, ∀ s : unitInterval,
      (t i.castSucc : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (t i.succ : ℝ) →
        γ s ∈ B n := by
    intro i
    have hmemU : t i.castSucc ∈ (Set.univ : Set unitInterval) := Set.mem_univ _
    obtain ⟨n, hn⟩ := hδ (t i.castSucc) hmemU
    refine ⟨n, ?_⟩
    intro s hs₁ hs₂
    have hd : dist s (t i.castSucc) < δ := by
      rw [Subtype.dist_eq]
      have hcast :
          (t i.castSucc : ℝ) = ((i : ℕ) : ℝ) / k := by
        simp [t]
      have hsucc :
          (t i.succ : ℝ) = (((i : ℕ) + 1 : ℕ) : ℝ) / k := by
        simp [t, Fin.val_succ]
      have hdiff : (t i.succ : ℝ) - (t i.castSucc : ℝ) = 1 / k := by
        rw [hcast, hsucc]
        push_cast
        field_simp
        ring
      have habs : |(s : ℝ) - (t i.castSucc : ℝ)| ≤ 1 / k := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · linarith
        · have : (s : ℝ) ≤ (t i.castSucc : ℝ) + 1 / k := by linarith
          linarith
      have : |(s : ℝ) - (t i.castSucc : ℝ)| < δ := lt_of_le_of_lt habs hkinv
      simpa [Real.dist_eq] using this
    have hball : s ∈ Metric.ball (t i.castSucc) δ := hd
    exact hn hball
  let idx : Fin k → ℕ := fun i => (hchoose i).choose
  have hidx : ∀ i : Fin k, ∀ s : unitInterval,
      (t i.castSucc : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ (t i.succ : ℝ) →
        γ s ∈ B (idx i) := fun i => (hchoose i).choose_spec
  refine ⟨k, t, idx, ?_, ?_, ?_, hidx⟩
  · apply Subtype.ext
    simp [t]
  · apply Subtype.ext
    change ((Fin.last k : ℕ) : ℝ) / k = 1
    rw [Fin.val_last]
    exact div_self hkR.ne'
  · intro i
    have hcast : (t i.castSucc : ℝ) = ((i : ℕ) : ℝ) / k := by
      simp [t]
    have hsucc : (t i.succ : ℝ) = (((i : ℕ) + 1 : ℕ) : ℝ) / k := by
      simp [t, Fin.val_succ]
    rw [hcast, hsucc]
    apply div_le_div_of_nonneg_right _ hkR.le
    · exact_mod_cast Nat.le_succ _

theorem uc_pi1_countable_piece_homotopy
    (X : Type*) [TopologicalSpace X]
    (B : ℕ → Set X)
    (hBnull : ∀ n, ∀ (x : X) (_ : x ∈ B n) (γ : _root_.Path x x),
        Set.range γ.toContinuousMap ⊆ B n →
          (⟦γ⟧ : _root_.Path.Homotopic.Quotient x x) = ⟦_root_.Path.refl x⟧)
    (n : ℕ) {a b : X} (γ₁ γ₂ : _root_.Path a b)
    (_h₁ : Set.range γ₁.toContinuousMap ⊆ B n)
    (_h₂ : Set.range γ₂.toContinuousMap ⊆ B n) :
    (⟦γ₁⟧ : _root_.Path.Homotopic.Quotient a b) = ⟦γ₂⟧ := by
  have hr₁ : Set.range (γ₁ : unitInterval → X) ⊆ B n := by
    intro y hy
    rcases hy with ⟨t, ht⟩
    refine _h₁ ⟨t, ?_⟩
    simpa [Path.coe_toContinuousMap] using ht
  have hr₂ : Set.range (γ₂ : unitInterval → X) ⊆ B n := by
    intro y hy
    rcases hy with ⟨t, ht⟩
    refine _h₂ ⟨t, ?_⟩
    simpa [Path.coe_toContinuousMap] using ht
  have haB : a ∈ B n := by
    have h0 : (γ₁ 0 : X) ∈ Set.range (γ₁ : unitInterval → X) := ⟨0, rfl⟩
    have : (γ₁ 0 : X) ∈ B n := hr₁ h0
    simpa using this
  set δ : _root_.Path a a := γ₁.trans γ₂.symm with hδdef
  have hδrange : Set.range δ.toContinuousMap ⊆ B n := by
    intro y hy
    rcases hy with ⟨t, ht⟩
    have hy' : y ∈ Set.range (δ : unitInterval → X) :=
      ⟨t, by simpa [Path.coe_toContinuousMap] using ht⟩
    have hrange : Set.range (δ : unitInterval → X)
        = Set.range (γ₁ : unitInterval → X)
            ∪ Set.range (γ₂.symm : unitInterval → X) := by
      simpa [hδdef] using Path.trans_range γ₁ γ₂.symm
    rw [hrange] at hy'
    rcases hy' with hy₁ | hy₂
    · exact hr₁ hy₁
    · have : y ∈ Set.range (γ₂ : unitInterval → X) := by
        rwa [Path.symm_range] at hy₂
      exact hr₂ this
  have hnull :
      (⟦δ⟧ : _root_.Path.Homotopic.Quotient a a) = ⟦_root_.Path.refl a⟧ :=
    hBnull n a haB δ hδrange
  let Trans : _root_.Path.Homotopic.Quotient a b →
              _root_.Path.Homotopic.Quotient b a →
              _root_.Path.Homotopic.Quotient a a :=
    _root_.Path.Homotopic.Quotient.trans
  set A : _root_.Path.Homotopic.Quotient a b := ⟦γ₁⟧ with hAdef
  set Bq : _root_.Path.Homotopic.Quotient a b := ⟦γ₂⟧ with hBdef
  let Bsym : _root_.Path.Homotopic.Quotient b a :=
    _root_.Path.Homotopic.Quotient.symm Bq
  have h1 :
      (⟦δ⟧ : _root_.Path.Homotopic.Quotient a a)
        = _root_.Path.Homotopic.Quotient.trans A Bsym := by
    have eq₁ :
        (⟦γ₁.trans γ₂.symm⟧ : _root_.Path.Homotopic.Quotient a a)
          = _root_.Path.Homotopic.Quotient.trans
              (⟦γ₁⟧ : _root_.Path.Homotopic.Quotient a b)
              (⟦γ₂.symm⟧ : _root_.Path.Homotopic.Quotient b a) :=
      _root_.Path.Homotopic.Quotient.mk_trans γ₁ γ₂.symm
    have eq₂ :
        (⟦γ₂.symm⟧ : _root_.Path.Homotopic.Quotient b a)
          = _root_.Path.Homotopic.Quotient.symm
              (⟦γ₂⟧ : _root_.Path.Homotopic.Quotient a b) :=
      _root_.Path.Homotopic.Quotient.mk_symm γ₂
    change (⟦γ₁.trans γ₂.symm⟧ : _root_.Path.Homotopic.Quotient a a)
        = _root_.Path.Homotopic.Quotient.trans A
            (_root_.Path.Homotopic.Quotient.symm Bq)
    rw [eq₁, eq₂]
  have h2 :
      (⟦_root_.Path.refl a⟧ : _root_.Path.Homotopic.Quotient a a)
        = _root_.Path.Homotopic.Quotient.refl a :=
    _root_.Path.Homotopic.Quotient.mk_refl a
  have hkey :
      _root_.Path.Homotopic.Quotient.trans A Bsym
        = _root_.Path.Homotopic.Quotient.refl a := by
    rw [← h1, ← h2]; exact hnull
  have hsymm :
      _root_.Path.Homotopic.Quotient.trans Bsym Bq
        = _root_.Path.Homotopic.Quotient.refl b :=
    _root_.Path.Homotopic.Quotient.symm_trans Bq
  calc A
      = _root_.Path.Homotopic.Quotient.trans A
          (_root_.Path.Homotopic.Quotient.refl b) :=
        (_root_.Path.Homotopic.Quotient.trans_refl A).symm
    _ = _root_.Path.Homotopic.Quotient.trans A
          (_root_.Path.Homotopic.Quotient.trans Bsym Bq) := by rw [hsymm]
    _ = _root_.Path.Homotopic.Quotient.trans
          (_root_.Path.Homotopic.Quotient.trans A Bsym) Bq := by
        rw [_root_.Path.Homotopic.Quotient.trans_assoc]
    _ = _root_.Path.Homotopic.Quotient.trans
          (_root_.Path.Homotopic.Quotient.refl a) Bq := by rw [hkey]
    _ = Bq := _root_.Path.Homotopic.Quotient.refl_trans Bq

lemma uc_pi1_countable_concat_quot_congr
    {Y : Type*} [TopologicalSpace Y] {n : ℕ} {p : Fin (n + 1) → Y}
    (F G : (i : Fin n) → _root_.Path (p i.castSucc) (p i.succ))
    (h : ∀ i : Fin n,
      (⟦F i⟧ : _root_.Path.Homotopic.Quotient (p i.castSucc) (p i.succ))
        = ⟦G i⟧) :
    (⟦_root_.Path.concat p F⟧
        : _root_.Path.Homotopic.Quotient (p 0) (p (Fin.last n)))
      = ⟦_root_.Path.concat p G⟧ := by
  have hH : ∀ i : Fin n, (F i).Homotopic (G i) := by
    intro i
    have := h i
    rwa [Quotient.eq] at this
  exact Quotient.sound
    (_root_.Path.Homotopic.concat_hcomp (n := n) p F G hH)

lemma uc_pi1_countable_telescope
    {Y : Type*} [TopologicalSpace Y] :
    ∀ {k : ℕ} (p q : Fin (k + 1) → Y)
      (F : (i : Fin k) → _root_.Path (p i.castSucc) (p i.succ))
      (G : (i : Fin k) → _root_.Path (q i.castSucc) (q i.succ))
      (c : (i : Fin (k + 1)) → _root_.Path (p i) (q i)),
      (∀ i : Fin k,
        _root_.Path.Homotopic.Quotient.trans
            (⟦F i⟧ : _root_.Path.Homotopic.Quotient (p i.castSucc) (p i.succ))
            (⟦c i.succ⟧ : _root_.Path.Homotopic.Quotient (p i.succ) (q i.succ))
          = _root_.Path.Homotopic.Quotient.trans
              (⟦c i.castSucc⟧
                : _root_.Path.Homotopic.Quotient (p i.castSucc) (q i.castSucc))
              (⟦G i⟧ : _root_.Path.Homotopic.Quotient (q i.castSucc) (q i.succ))) →
      _root_.Path.Homotopic.Quotient.trans
          (⟦c 0⟧ : _root_.Path.Homotopic.Quotient (p 0) (q 0))
          (⟦_root_.Path.concat q G⟧
            : _root_.Path.Homotopic.Quotient (q 0) (q (Fin.last k)))
        = _root_.Path.Homotopic.Quotient.trans
            (⟦_root_.Path.concat p F⟧
              : _root_.Path.Homotopic.Quotient (p 0) (p (Fin.last k)))
            (⟦c (Fin.last k)⟧
              : _root_.Path.Homotopic.Quotient (p (Fin.last k)) (q (Fin.last k))) := by
  intro k
  induction k with
  | zero =>
    intro p q F G c _hsq
    have hpc : (⟦_root_.Path.concat p F⟧
        : _root_.Path.Homotopic.Quotient (p 0) (p (Fin.last 0)))
        = _root_.Path.Homotopic.Quotient.refl (p 0) := by
      rw [_root_.Path.concat_zero]; exact _root_.Path.Homotopic.Quotient.mk_refl _
    have hqc : (⟦_root_.Path.concat q G⟧
        : _root_.Path.Homotopic.Quotient (q 0) (q (Fin.last 0)))
        = _root_.Path.Homotopic.Quotient.refl (q 0) := by
      rw [_root_.Path.concat_zero]; exact _root_.Path.Homotopic.Quotient.mk_refl _
    change _root_.Path.Homotopic.Quotient.trans
        (⟦c 0⟧ : _root_.Path.Homotopic.Quotient (p 0) (q 0))
        (⟦_root_.Path.concat q G⟧
          : _root_.Path.Homotopic.Quotient (q 0) (q (Fin.last 0)))
      = _root_.Path.Homotopic.Quotient.trans
          (⟦_root_.Path.concat p F⟧
            : _root_.Path.Homotopic.Quotient (p 0) (p (Fin.last 0)))
          (⟦c 0⟧ : _root_.Path.Homotopic.Quotient (p 0) (q 0))
    rw [hpc, hqc]
    simp
  | succ n ih =>
    intro p q F G c hsq
    have hpsucc :
        (⟦_root_.Path.concat p F⟧
            : _root_.Path.Homotopic.Quotient (p 0) (p (Fin.last (n + 1))))
          = _root_.Path.Homotopic.Quotient.trans
              (⟦_root_.Path.concat (p ∘ Fin.castSucc)
                  (fun i => F i.castSucc)⟧
                : _root_.Path.Homotopic.Quotient
                    ((p ∘ Fin.castSucc) 0) ((p ∘ Fin.castSucc) (Fin.last n)))
              (⟦F (Fin.last n)⟧
                : _root_.Path.Homotopic.Quotient
                    (p (Fin.last n).castSucc) (p (Fin.last n).succ)) := by
      have := _root_.Path.concat_succ (n := n) p F
      rw [this]
      exact _root_.Path.Homotopic.Quotient.mk_trans _ _
    have hqsucc :
        (⟦_root_.Path.concat q G⟧
            : _root_.Path.Homotopic.Quotient (q 0) (q (Fin.last (n + 1))))
          = _root_.Path.Homotopic.Quotient.trans
              (⟦_root_.Path.concat (q ∘ Fin.castSucc)
                  (fun i => G i.castSucc)⟧
                : _root_.Path.Homotopic.Quotient
                    ((q ∘ Fin.castSucc) 0) ((q ∘ Fin.castSucc) (Fin.last n)))
              (⟦G (Fin.last n)⟧
                : _root_.Path.Homotopic.Quotient
                    (q (Fin.last n).castSucc) (q (Fin.last n).succ)) := by
      have := _root_.Path.concat_succ (n := n) q G
      rw [this]
      exact _root_.Path.Homotopic.Quotient.mk_trans _ _
    have ihapp := ih (p ∘ Fin.castSucc) (q ∘ Fin.castSucc)
      (fun i => F i.castSucc) (fun i => G i.castSucc)
      (fun i : Fin (n + 1) => (c i.castSucc :
        _root_.Path ((p ∘ Fin.castSucc) i) ((q ∘ Fin.castSucc) i)))
      (by intro i; exact hsq i.castSucc)
    have hsqlast := hsq (Fin.last n)
    have ihapp' :
        _root_.Path.Homotopic.Quotient.trans
            (⟦c 0⟧ : _root_.Path.Homotopic.Quotient
              ((p ∘ Fin.castSucc) 0) ((q ∘ Fin.castSucc) 0))
            (⟦_root_.Path.concat (q ∘ Fin.castSucc) (fun i => G i.castSucc)⟧
              : _root_.Path.Homotopic.Quotient
                  ((q ∘ Fin.castSucc) 0) ((q ∘ Fin.castSucc) (Fin.last n)))
          = _root_.Path.Homotopic.Quotient.trans
              (⟦_root_.Path.concat (p ∘ Fin.castSucc) (fun i => F i.castSucc)⟧
                : _root_.Path.Homotopic.Quotient
                    ((p ∘ Fin.castSucc) 0) ((p ∘ Fin.castSucc) (Fin.last n)))
              (⟦c (Fin.last n).castSucc⟧
                : _root_.Path.Homotopic.Quotient
                    (p (Fin.last n).castSucc) (q (Fin.last n).castSucc)) := ihapp
    rw [hpsucc, hqsucc]
    refine Eq.trans
      (_root_.Path.Homotopic.Quotient.trans_assoc
        (⟦c 0⟧) (⟦_root_.Path.concat (q ∘ Fin.castSucc) (fun i => G i.castSucc)⟧)
        (⟦G (Fin.last n)⟧)).symm ?_
    refine Eq.trans
      (congrArg
        (fun z => _root_.Path.Homotopic.Quotient.trans z (⟦G (Fin.last n)⟧))
        ihapp') ?_
    refine Eq.trans
      (_root_.Path.Homotopic.Quotient.trans_assoc
        (⟦_root_.Path.concat (p ∘ Fin.castSucc) (fun i => F i.castSucc)⟧)
        (⟦c (Fin.last n).castSucc⟧) (⟦G (Fin.last n)⟧)) ?_
    refine Eq.trans
      (congrArg
        (fun z => _root_.Path.Homotopic.Quotient.trans
          (⟦_root_.Path.concat (p ∘ Fin.castSucc) (fun i => F i.castSucc)⟧) z)
        hsqlast.symm) ?_
    exact (_root_.Path.Homotopic.Quotient.trans_assoc
      (⟦_root_.Path.concat (p ∘ Fin.castSucc) (fun i => F i.castSucc)⟧)
      (⟦F (Fin.last n)⟧) (⟦c (Fin.last n).succ⟧)).symm

theorem fundamentalGroup_countable_surjection_of_nullHomotopic_basis
    (X : Type*) [TopologicalSpace X]
    [hsecond : SecondCountableTopology X] [hconnected : ConnectedSpace X]
    [hlocPath : LocallyPathConnectedSpace X]
    [hsemilocally :
      DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace X]
    (x : X)
    (B : ℕ → Set X)
    (hBopen : ∀ n, IsOpen (B n))
    (hBpc : ∀ n, IsPathConnected (B n))
    (hBnull : ∀ n, ∀ (y : X) (_ : y ∈ B n) (γ : _root_.Path y y),
      Set.range γ.toContinuousMap ⊆ B n →
        (⟦γ⟧ : _root_.Path.Homotopic.Quotient y y) = ⟦_root_.Path.refl y⟧)
    (hBbasis : TopologicalSpace.IsTopologicalBasis (Set.range B)) :
    ∃ (S : Type) (_ : Countable S) (f : S → FundamentalGroup X x),
      Function.Surjective f := by
  classical
  let _ := hsecond
  let _ := hconnected
  let _ := hlocPath
  let _ := hsemilocally
  have : Nonempty X := ⟨x⟩
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have hBcov : (⋃ n, B n) = (Set.univ : Set X) := by
    have hsu : ⋃₀ (Set.range B) = (Set.univ : Set X) := hBbasis.sUnion_eq
    rw [Set.sUnion_range] at hsu; exact hsu
  let anchor : ℕ → X := fun n => (hBpc n).nonempty.choose
  have hanchor : ∀ n, anchor n ∈ B n :=
    fun n => (hBpc n).nonempty.choose_spec
  let S : Type := Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)
  have hScount : Countable S := inferInstance
  let polyVertex : ∀ {k : ℕ}, (Fin k → ℕ) → (Fin k → ℕ) →
      Fin (k + 1) → X :=
    fun {k} _idx ref i =>
      if h : 0 < (i : ℕ) ∧ (i : ℕ) < k then
        anchor (ref ⟨(i : ℕ), h.2⟩)
      else x
  have polyVertex_zero :
      ∀ {k : ℕ} (idx ref : Fin k → ℕ),
        polyVertex idx ref (0 : Fin (k + 1)) = x := by
    intro k idx ref
    simp [polyVertex]
  have polyVertex_last :
      ∀ {k : ℕ} (idx ref : Fin k → ℕ),
        polyVertex idx ref (Fin.last k) = x := by
    intro k idx ref
    simp [polyVertex, Fin.val_last]
  let f : S → FundamentalGroup X x := fun s =>
    let k := s.fst
    let idx := s.snd.1
    let ref := s.snd.2
    if hvalid :
        ∀ i : Fin k,
          (polyVertex idx ref i.castSucc ∈ B (idx i)) ∧
          (polyVertex idx ref i.succ ∈ B (idx i)) then
      let segment : (i : Fin k) → _root_.Path
          (polyVertex idx ref i.castSucc) (polyVertex idx ref i.succ) :=
        fun i =>
          ((hBpc (idx i)).joinedIn _ (hvalid i).1 _ (hvalid i).2).somePath
      let p₀ : Fin (k + 1) → X := fun j => polyVertex idx ref j
      let polyLoop : _root_.Path x x :=
        (_root_.Path.concat p₀ segment).cast
          (show x = p₀ 0 from (polyVertex_zero idx ref).symm)
          (show x = p₀ (Fin.last k) from (polyVertex_last idx ref).symm)
      FundamentalGroup.fromPath ⟦polyLoop⟧
    else
      FundamentalGroup.fromPath ⟦_root_.Path.refl x⟧
  refine ⟨S, hScount, f, ?_⟩
  intro g
  let q : _root_.Path.Homotopic.Quotient x x := FundamentalGroup.toPath g
  obtain ⟨γ, hγ⟩ : ∃ γ : _root_.Path x x,
      (⟦γ⟧ : _root_.Path.Homotopic.Quotient x x) = q :=
    Quotient.exists_rep q
  obtain ⟨k, t, idx, ht0, htlast, htmono', hidx⟩ :=
    uc_pi1_countable_lebesgue_subdivision X B hBopen hBcov γ
  have htmono : Monotone t := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    exact Subtype.coe_le_coe.mp (htmono' i)
  have hγ0 : γ (t 0 : unitInterval) = x := by rw [ht0]; exact γ.source
  have hγlast : γ (t (Fin.last k) : unitInterval) = x := by
    rw [htlast]; exact γ.target
  have hExtend : ∀ i : Fin (k + 1),
      γ.extend ((t i : unitInterval) : ℝ) = γ (t i : unitInterval) :=
    fun i => _root_.Path.extend_extends' γ (t i : (Icc (0 : ℝ) 1 : Set ℝ))
  have htle : ∀ i : Fin k,
      ((t i.castSucc : unitInterval) : ℝ) ≤ ((t i.succ : unitInterval) : ℝ) :=
    fun i => htmono' i
  have hγ_castSucc_in : ∀ i : Fin k, γ (t i.castSucc) ∈ B (idx i) :=
    fun i => hidx i (t i.castSucc) (le_refl _) (htle i)
  have hγ_succ_in : ∀ i : Fin k, γ (t i.succ) ∈ B (idx i) :=
    fun i => hidx i (t i.succ) (htle i) (le_refl _)
  have href_exists :
      ∀ i : Fin k, 0 < (i : ℕ) →
        ∃ n, γ (t i.castSucc) ∈ B n ∧
          B n ⊆ B (idx ⟨(i : ℕ) - 1, by omega⟩) ∩ B (idx i) := by
    intro i hi
    let ip : Fin k := ⟨(i : ℕ) - 1, by omega⟩
    have hip_succ : ip.succ = i.castSucc := by
      apply Fin.ext
      change (i : ℕ) - 1 + 1 = (i : ℕ)
      omega
    have hγ_prev : γ (t i.castSucc) ∈ B (idx ip) := by
      have := hγ_succ_in ip
      rwa [hip_succ] at this
    have hγ_curr : γ (t i.castSucc) ∈ B (idx i) :=
      hγ_castSucc_in i
    have hγ_inter :
        γ (t i.castSucc) ∈ B (idx ip) ∩ B (idx i) :=
      ⟨hγ_prev, hγ_curr⟩
    obtain ⟨V, ⟨n, rfl⟩, hγV, hVsub⟩ :=
      hBbasis.exists_subset_of_mem_open
        hγ_inter ((hBopen (idx ip)).inter (hBopen (idx i)))
    exact ⟨n, hγV, by simpa [ip] using hVsub⟩
  let ref : Fin k → ℕ := fun i =>
    if hi : 0 < (i : ℕ) then (href_exists i hi).choose else 0
  have href_mem :
      ∀ (i : Fin k) (hi : 0 < (i : ℕ)),
        γ (t i.castSucc) ∈ B (ref i) := by
    intro i hi
    simp only [ref, dite_eq_left hi]
    exact (href_exists i hi).choose_spec.1
  have href_sub :
      ∀ (i : Fin k) (hi : 0 < (i : ℕ)),
        B (ref i) ⊆
          B (idx ⟨(i : ℕ) - 1, by omega⟩) ∩ B (idx i) := by
    intro i hi
    simp only [ref, dite_eq_left hi]
    exact (href_exists i hi).choose_spec.2
  refine ⟨⟨k, idx, ref⟩, ?_⟩
  let T : (i : Fin k) →
      _root_.Path (γ.extend ((t i.castSucc : unitInterval) : ℝ))
                  (γ.extend ((t i.succ : unitInterval) : ℝ)) :=
    fun i => γ.truncateOfLE (htle i)
  have ha_eq : x = γ.extend ((t 0 : unitInterval) : ℝ) := by rw [ht0]; simp
  have hb_eq : x = γ.extend ((t (Fin.last k) : unitInterval) : ℝ) := by
    rw [htlast]; simp
  let concatT : _root_.Path x x :=
    (concatTrans (p := fun i => γ.extend ((t i : unitInterval) : ℝ)) T).cast
      ha_eq hb_eq
  have hγ_concatT : γ.Homotopic concatT :=
    Path.trans_truncate_homotopic γ t ht0 htlast htmono
  have hquot_γ_concatT :
      (⟦γ⟧ : _root_.Path.Homotopic.Quotient x x) = ⟦concatT⟧ :=
    Quotient.sound hγ_concatT
  have hT_range : ∀ i : Fin k,
      ∀ s : unitInterval, (T i s : X) ∈ B (idx i) := by
    intro i s
    set u : ℝ := min (max (s : ℝ) ((t i.castSucc : unitInterval) : ℝ))
        ((t i.succ : unitInterval) : ℝ) with hudef
    have hu_lo : ((t i.castSucc : unitInterval) : ℝ) ≤ u := by
      rw [hudef]; exact le_min (le_max_right _ _) (htle i)
    have hu_hi : u ≤ ((t i.succ : unitInterval) : ℝ) := by
      rw [hudef]; exact min_le_right _ _
    have hu_mem : u ∈ (Icc 0 1 : Set ℝ) := by
      refine ⟨?_, ?_⟩
      · exact (t i.castSucc : unitInterval).2.1.trans hu_lo
      · exact hu_hi.trans (t i.succ : unitInterval).2.2
    have hTval : ((T i) s : X) = γ ⟨u, hu_mem⟩ := by
      have hcoe : ((T i) s : X) = ((γ.truncate
          ((t i.castSucc : unitInterval) : ℝ)
          ((t i.succ : unitInterval) : ℝ)) s : X) := by
        simp [T, _root_.Path.truncateOfLE]
      have hext : γ.extend u = γ ⟨u, hu_mem⟩ := _root_.Path.extend_apply _ hu_mem
      have htr : ((γ.truncate
          ((t i.castSucc : unitInterval) : ℝ)
          ((t i.succ : unitInterval) : ℝ)) s : X) = γ.extend u := by
        simp [_root_.Path.truncate, hudef]
      rw [hcoe, htr, hext]
    rw [hTval]
    exact hidx i ⟨u, hu_mem⟩ hu_lo hu_hi
  have hcast_val : ∀ i : Fin k, (i.castSucc : ℕ) = (i : ℕ) := fun i => rfl
  have hsucc_val : ∀ i : Fin k, (i.succ : ℕ) = (i : ℕ) + 1 := fun i => rfl
  have hVertex_castSucc : ∀ i : Fin k,
      polyVertex idx ref i.castSucc ∈ B (idx i) := by
    intro i
    by_cases h0 : (i : ℕ) = 0
    · have hpv : polyVertex idx ref i.castSucc = x := by
        change (if h : 0 < (i.castSucc : ℕ) ∧ (i.castSucc : ℕ) < k
              then anchor _ else x) = x
        rw [dite_eq_right]
        intro ⟨hpos, _⟩
        rw [hcast_val] at hpos
        omega
      rw [hpv]
      have ht_eq : t i.castSucc = t 0 := by
        apply congrArg
        apply Fin.ext
        rw [hcast_val, h0]; rfl
      have hxγ : γ (t i.castSucc) = x := by rw [ht_eq, hγ0]
      rw [← hxγ]
      exact hγ_castSucc_in i
    · have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero h0
      have hpos' : 0 < (i.castSucc : ℕ) := by simpa [hcast_val]
      have hlt : (i.castSucc : ℕ) < k := by
        simp
      have hpv : polyVertex idx ref i.castSucc = anchor (ref i) := by
        change (if h : 0 < (i.castSucc : ℕ) ∧ (i.castSucc : ℕ) < k
              then anchor (ref ⟨(i.castSucc : ℕ), h.2⟩) else x)
            = anchor (ref i)
        rw [dite_eq_left ⟨hpos', hlt⟩]
      rw [hpv]
      exact ((href_sub i hpos) (hanchor (ref i))).2
  have hVertex_succ : ∀ i : Fin k,
      polyVertex idx ref i.succ ∈ B (idx i) := by
    intro i
    by_cases hk : (i : ℕ) + 1 = k
    · have hpv : polyVertex idx ref i.succ = x := by
        change (if h : 0 < (i.succ : ℕ) ∧ (i.succ : ℕ) < k
              then anchor _ else x) = x
        rw [dite_eq_right]
        intro ⟨_, hlt⟩
        rw [hsucc_val] at hlt
        omega
      rw [hpv]
      have ht_eq : t i.succ = t (Fin.last k) := by
        apply congrArg; apply Fin.ext
        rw [Fin.val_last, hsucc_val]; exact hk
      have hxγ : γ (t i.succ) = x := by rw [ht_eq, hγlast]
      rw [← hxγ]
      exact hγ_succ_in i
    · have hi_next_lt_k : (i : ℕ) + 1 < k := by
        rw [← hsucc_val] at hk ⊢
        omega
      let i_next : Fin k := ⟨(i : ℕ) + 1, hi_next_lt_k⟩
      have hnext_pos : 0 < (i_next : ℕ) := by
        change 0 < (i : ℕ) + 1
        omega
      have hpv : polyVertex idx ref i.succ = anchor (ref i_next) := by
        change (if h : 0 < (i.succ : ℕ) ∧ (i.succ : ℕ) < k
              then anchor (ref ⟨(i.succ : ℕ), h.2⟩) else x)
            = anchor (ref i_next)
        rw [dite_eq_left ⟨by rw [hsucc_val]; omega, by simpa [hsucc_val]⟩]
      rw [hpv]
      have hprev_eq : (⟨(i_next : ℕ) - 1, by omega⟩ : Fin k) = i := by
        apply Fin.ext
        change ((i : ℕ) + 1) - 1 = (i : ℕ)
        omega
      have hmem := ((href_sub i_next hnext_pos) (hanchor (ref i_next))).1
      rwa [hprev_eq] at hmem
  have hvalid : ∀ i : Fin k,
      (polyVertex idx ref i.castSucc ∈ B (idx i)) ∧
      (polyVertex idx ref i.succ ∈ B (idx i)) :=
    fun i => ⟨hVertex_castSucc i, hVertex_succ i⟩
  let segment : (i : Fin k) → _root_.Path
      (polyVertex idx ref i.castSucc) (polyVertex idx ref i.succ) :=
    fun i =>
      ((hBpc (idx i)).joinedIn _ (hvalid i).1 _ (hvalid i).2).somePath
  have hseg_range : ∀ i : Fin k, ∀ s : unitInterval,
      (segment i s : X) ∈ B (idx i) := by
    intro i s
    exact ((hBpc (idx i)).joinedIn _ (hvalid i).1 _ (hvalid i).2).somePath_mem s
  let p₀ : Fin (k + 1) → X := fun j => polyVertex idx ref j
  let polyLoop : _root_.Path x x :=
    (_root_.Path.concat p₀ segment).cast
      (show x = p₀ 0 from (polyVertex_zero idx ref).symm)
      (show x = p₀ (Fin.last k) from (polyVertex_last idx ref).symm)
  have hf_unfold :
      f ⟨k, (idx, ref)⟩ = FundamentalGroup.fromPath ⟦polyLoop⟧ := by
    change (if hv :
        ∀ i : Fin k,
          (polyVertex idx ref i.castSucc ∈ B (idx i)) ∧
          (polyVertex idx ref i.succ ∈ B (idx i)) then
      let segment' : (i : Fin k) → _root_.Path
          (polyVertex idx ref i.castSucc) (polyVertex idx ref i.succ) :=
        fun i =>
          ((hBpc (idx i)).joinedIn _ (hv i).1 _ (hv i).2).somePath
      let p₀' : Fin (k + 1) → X := fun j => polyVertex idx ref j
      let polyLoop' : _root_.Path x x :=
        (_root_.Path.concat p₀' segment').cast
          (show x = p₀' 0 from (polyVertex_zero idx ref).symm)
          (show x = p₀' (Fin.last k) from (polyVertex_last idx ref).symm)
      FundamentalGroup.fromPath ⟦polyLoop'⟧
    else
      FundamentalGroup.fromPath ⟦_root_.Path.refl x⟧)
      = FundamentalGroup.fromPath ⟦polyLoop⟧
    rw [dite_eq_left hvalid]
  rw [hf_unfold]
  have hg_unfold : g = FundamentalGroup.fromPath q := rfl
  rw [hg_unfold]
  have hgoal_red :
      (⟦polyLoop⟧ : _root_.Path.Homotopic.Quotient x x) = q ↔
        (⟦polyLoop⟧ : _root_.Path.Homotopic.Quotient x x) = ⟦concatT⟧ := by
    rw [← hγ, hquot_γ_concatT]
  suffices hquot : (⟦polyLoop⟧ : _root_.Path.Homotopic.Quotient x x) = ⟦concatT⟧ by
    have : (⟦polyLoop⟧ : _root_.Path.Homotopic.Quotient x x) = q :=
      hgoal_red.mpr hquot
    exact congrArg FundamentalGroup.fromPath this
  let γv : Fin (k + 1) → X := fun i => γ.extend ((t i : unitInterval) : ℝ)
  have hγv_eq : ∀ i : Fin (k + 1), γv i = γ (t i) := fun i => hExtend i
  have hp0 : p₀ (0 : Fin (k + 1)) = x := polyVertex_zero idx ref
  have hplast : p₀ (Fin.last k) = x := polyVertex_last idx ref
  have hγv0 : γv (0 : Fin (k + 1)) = x := by
    change γ.extend ((t 0 : unitInterval) : ℝ) = x; rw [← ha_eq]
  have hγvlast : γv (Fin.last k) = x := by
    change γ.extend ((t (Fin.last k) : unitInterval) : ℝ) = x; rw [← hb_eq]
  have hγv_castSucc_in : ∀ i : Fin k, γv i.castSucc ∈ B (idx i) := by
    intro i; rw [hγv_eq]; exact hγ_castSucc_in i
  have hγv_succ_in : ∀ i : Fin k, γv i.succ ∈ B (idx i) := by
    intro i; rw [hγv_eq]; exact hγ_succ_in i
  have hp0_castSucc_in : ∀ i : Fin k, p₀ i.castSucc ∈ B (idx i) :=
    fun i => hVertex_castSucc i
  have hp0_succ_in : ∀ i : Fin k, p₀ i.succ ∈ B (idx i) :=
    fun i => hVertex_succ i
  have hconn :
      ∃ c : (i : Fin (k + 1)) → _root_.Path (p₀ i) (γv i),
        (∀ i : Fin k, ∀ s : unitInterval, (c i.castSucc s : X) ∈ B (idx i)) ∧
        (∀ i : Fin k, ∀ s : unitInterval, (c i.succ s : X) ∈ B (idx i)) ∧
        (c 0 = (_root_.Path.refl x).cast hp0 hγv0) ∧
        (c (Fin.last k) = (_root_.Path.refl x).cast hplast hγvlast) := by
    have buildVertex : ∀ j : Fin (k + 1),
        ∃ cj : _root_.Path (p₀ j) (γv j),
          (∀ (hj : (j : ℕ) < k) (s : unitInterval),
            (cj s : X) ∈ B (idx ⟨(j : ℕ), hj⟩)) ∧
          (∀ (hj : 0 < (j : ℕ)) (s : unitInterval),
            (cj s : X) ∈ B (idx ⟨(j : ℕ) - 1, by omega⟩)) ∧
          (∀ (_hbd : (j : ℕ) = 0 ∨ (j : ℕ) = k),
            ∃ (hpjx : p₀ j = x) (hgjx : γv j = x),
              cj = (_root_.Path.refl x).cast hpjx hgjx) := by
      intro j
      by_cases hb0 : (j : ℕ) = 0
      · have hjeq : j = (0 : Fin (k + 1)) := Fin.ext (by rw [hb0]; rfl)
        have hpj : p₀ j = x := by rw [hjeq]; exact hp0
        have hgj : γv j = x := by rw [hjeq]; exact hγv0
        refine ⟨(_root_.Path.refl x).cast hpj hgj, ?_, ?_, ?_⟩
        · intro hj s
          have hval : ((((_root_.Path.refl x).cast hpj hgj) s) : X) = x := by
            rw [_root_.Path.cast_coe]; rfl
          rw [hval]
          have hidx0 : (⟨(j : ℕ), hj⟩ : Fin k).castSucc = (j : Fin (k + 1)) := by
            apply Fin.ext; rfl
          have hpv : p₀ (⟨(j : ℕ), hj⟩ : Fin k).castSucc = x := by
            rw [hidx0, hpj]
          have := hp0_castSucc_in ⟨(j : ℕ), hj⟩
          rwa [hpv] at this
        · intro hj s; omega
        · intro _hbd; exact ⟨hpj, hgj, rfl⟩
      · by_cases hblast : (j : ℕ) = k
        · have hjeq : j = Fin.last k := Fin.ext (by rw [hblast, Fin.val_last])
          have hpj : p₀ j = x := by rw [hjeq]; exact hplast
          have hgj : γv j = x := by rw [hjeq]; exact hγvlast
          refine ⟨(_root_.Path.refl x).cast hpj hgj, ?_, ?_, ?_⟩
          · intro hj s; omega
          · intro hj s
            have hval : ((((_root_.Path.refl x).cast hpj hgj) s) : X) = x := by
              rw [_root_.Path.cast_coe]; rfl
            rw [hval]
            have hjb_lt : (j : ℕ) - 1 < k := by omega
            have hidxs : (⟨(j : ℕ) - 1, hjb_lt⟩ : Fin k).succ = (j : Fin (k + 1)) := by
              apply Fin.ext
              change ((j : ℕ) - 1) + 1 = (j : ℕ); omega
            have hpv : p₀ (⟨(j : ℕ) - 1, hjb_lt⟩ : Fin k).succ = x := by
              rw [hidxs, hpj]
            have := hp0_succ_in ⟨(j : ℕ) - 1, hjb_lt⟩
            rwa [hpv] at this
          · intro _hbd; exact ⟨hpj, hgj, rfl⟩
        · have hjpos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hb0
          have hjlt : (j : ℕ) < k := by have := j.isLt; omega
          have hjb_lt : (j : ℕ) - 1 < k := by omega
          set jf : Fin k := ⟨(j : ℕ), hjlt⟩ with hjf_def
          set jb : Fin k := ⟨(j : ℕ) - 1, hjb_lt⟩ with hjb_def
          have hjf_cast : jf.castSucc = (j : Fin (k + 1)) := by apply Fin.ext; rfl
          have hjf_pos : 0 < (jf : ℕ) := by simpa [jf] using hjpos
          have hp0_ref : p₀ j ∈ B (ref jf) := by
            change (if h : 0 < (j : ℕ) ∧ (j : ℕ) < k then
                anchor (ref ⟨(j : ℕ), h.2⟩) else x) ∈ B (ref jf)
            rw [dite_eq_left (And.intro hjpos hjlt)]
            simpa [jf] using hanchor (ref jf)
          have hgv_ref : γv j ∈ B (ref jf) := by
            rw [hγv_eq]
            have := href_mem jf hjf_pos
            rwa [hjf_cast] at this
          have href_adj : B (ref jf) ⊆ B (idx jb) ∩ B (idx jf) := by
            simpa [jf, jb] using href_sub jf hjf_pos
          have hjoin : JoinedIn (B (ref jf)) (p₀ j) (γv j) :=
            (hBpc (ref jf)).joinedIn _ hp0_ref _ hgv_ref
          refine ⟨hjoin.somePath, ?_, ?_, ?_⟩
          · intro hj s
            have hidxeq : (⟨(j : ℕ), hj⟩ : Fin k) = jf := by apply Fin.ext; rfl
            rw [hidxeq]
            exact (href_adj (hjoin.somePath_mem s)).2
          · intro hj s
            have hidxeq : (⟨(j : ℕ) - 1, by omega⟩ : Fin k) = jb := by
              apply Fin.ext; rfl
            rw [hidxeq]
            exact (href_adj (hjoin.somePath_mem s)).1
          · intro hbd; omega
    choose c hc_f hc_b hc_bdry using buildVertex
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro i s
      have hlt : ((i.castSucc : Fin (k + 1)) : ℕ) < k := by
        change (i : ℕ) < k; exact i.isLt
      have := hc_f i.castSucc hlt s
      have hidxeq : (⟨((i.castSucc : Fin (k + 1)) : ℕ), hlt⟩ : Fin k) = i := by
        apply Fin.ext; rfl
      rwa [hidxeq] at this
    · intro i s
      have hpos : 0 < ((i.succ : Fin (k + 1)) : ℕ) := by
        change 0 < (i : ℕ) + 1; omega
      have := hc_b i.succ hpos s
      have hidxeq : (⟨((i.succ : Fin (k + 1)) : ℕ) - 1, by
          change (i : ℕ) + 1 - 1 < k; omega⟩ : Fin k) = i := by
        apply Fin.ext
        change (i : ℕ) + 1 - 1 = (i : ℕ); omega
      rwa [hidxeq] at this
    · obtain ⟨hpjx, hgjx, heq⟩ := hc_bdry 0 (Or.inl rfl)
      rw [heq]
    · obtain ⟨hpjx, hgjx, heq⟩ := hc_bdry (Fin.last k) (Or.inr (by simp [Fin.val_last]))
      rw [heq]
  obtain ⟨c, hc_cs, hc_su, hc0, hclast⟩ := hconn
  let T' : (i : Fin k) → _root_.Path (γv i.castSucc) (γv i.succ) := fun i => T i
  have range_subset_of_mem :
      ∀ {a b : X} (u : _root_.Path a b) (n : ℕ),
        (∀ s : unitInterval, (u s : X) ∈ B n) →
        Set.range u.toContinuousMap ⊆ B n := by
    intro a b u n hu z hz
    rcases hz with ⟨s, hs⟩
    have : (u s : X) ∈ B n := hu s
    simpa [Path.coe_toContinuousMap] using hs ▸ this
  have hT'_range : ∀ i : Fin k,
      Set.range (T' i).toContinuousMap ⊆ B (idx i) :=
    fun i => range_subset_of_mem (T' i) (idx i) (fun s => hT_range i s)
  have hseg_range' : ∀ i : Fin k,
      Set.range (segment i).toContinuousMap ⊆ B (idx i) :=
    fun i => range_subset_of_mem (segment i) (idx i) (fun s => hseg_range i s)
  have hc_cs_range : ∀ i : Fin k,
      Set.range (c i.castSucc).toContinuousMap ⊆ B (idx i) :=
    fun i => range_subset_of_mem (c i.castSucc) (idx i) (hc_cs i)
  have hc_su_range : ∀ i : Fin k,
      Set.range (c i.succ).toContinuousMap ⊆ B (idx i) :=
    fun i => range_subset_of_mem (c i.succ) (idx i) (hc_su i)
  have htrans_range_subset :
      ∀ {a b d : X} (u : _root_.Path a b) (v : _root_.Path b d) (n : ℕ),
        Set.range u.toContinuousMap ⊆ B n →
        Set.range v.toContinuousMap ⊆ B n →
        Set.range (u.trans v).toContinuousMap ⊆ B n := by
    intro a b d u v n hu hv z hz
    rcases hz with ⟨s, hs⟩
    have hz' : z ∈ Set.range ((u.trans v) : unitInterval → X) :=
      ⟨s, by simpa [Path.coe_toContinuousMap] using hs⟩
    rw [Path.trans_range] at hz'
    rcases hz' with h1 | h2
    · rcases h1 with ⟨s', hs'⟩
      exact hu ⟨s', by simpa [Path.coe_toContinuousMap] using hs'⟩
    · rcases h2 with ⟨s', hs'⟩
      exact hv ⟨s', by simpa [Path.coe_toContinuousMap] using hs'⟩
  have hsquare : ∀ i : Fin k,
      _root_.Path.Homotopic.Quotient.trans
          (⟦segment i⟧ : _root_.Path.Homotopic.Quotient (p₀ i.castSucc) (p₀ i.succ))
          (⟦c i.succ⟧ : _root_.Path.Homotopic.Quotient (p₀ i.succ) (γv i.succ))
        = _root_.Path.Homotopic.Quotient.trans
            (⟦c i.castSucc⟧
              : _root_.Path.Homotopic.Quotient (p₀ i.castSucc) (γv i.castSucc))
            (⟦T' i⟧ : _root_.Path.Homotopic.Quotient (γv i.castSucc) (γv i.succ)) := by
    intro i
    have hpiece :
        (⟦(segment i).trans (c i.succ)⟧
            : _root_.Path.Homotopic.Quotient (p₀ i.castSucc) (γv i.succ))
          = ⟦(c i.castSucc).trans (T' i)⟧ :=
      uc_pi1_countable_piece_homotopy X B hBnull (idx i)
        ((segment i).trans (c i.succ)) ((c i.castSucc).trans (T' i))
        (htrans_range_subset (segment i) (c i.succ) (idx i)
          (hseg_range' i) (hc_su_range i))
        (htrans_range_subset (c i.castSucc) (T' i) (idx i)
          (hc_cs_range i) (hT'_range i))
    exact (_root_.Path.Homotopic.Quotient.mk_trans (segment i) (c i.succ)).symm.trans
      (hpiece.trans (_root_.Path.Homotopic.Quotient.mk_trans (c i.castSucc) (T' i)))
  have htel :
      _root_.Path.Homotopic.Quotient.trans
          (⟦c 0⟧ : _root_.Path.Homotopic.Quotient (p₀ 0) (γv 0))
          (⟦_root_.Path.concat γv T'⟧
            : _root_.Path.Homotopic.Quotient (γv 0) (γv (Fin.last k)))
        = _root_.Path.Homotopic.Quotient.trans
            (⟦_root_.Path.concat p₀ segment⟧
              : _root_.Path.Homotopic.Quotient (p₀ 0) (p₀ (Fin.last k)))
            (⟦c (Fin.last k)⟧
              : _root_.Path.Homotopic.Quotient (p₀ (Fin.last k)) (γv (Fin.last k))) :=
    uc_pi1_countable_telescope p₀ γv segment T' c hsquare
  have htel' :
      (⟦(c 0).trans (_root_.Path.concat γv T')⟧
        : _root_.Path.Homotopic.Quotient (p₀ 0) (γv (Fin.last k)))
        = ⟦(_root_.Path.concat p₀ segment).trans (c (Fin.last k))⟧ :=
    (_root_.Path.Homotopic.Quotient.mk_trans (c 0) (_root_.Path.concat γv T')).trans
      (htel.trans
        (_root_.Path.Homotopic.Quotient.mk_trans
          (_root_.Path.concat p₀ segment) (c (Fin.last k))).symm)
  have qtrans_cast :
      ∀ {a₁ a₂ b₁ b₂ d₁ d₂ : X}
        (A : _root_.Path.Homotopic.Quotient a₂ b₂)
        (Bq : _root_.Path.Homotopic.Quotient b₂ d₂)
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hd : d₁ = d₂),
        _root_.Path.Homotopic.Quotient.cast
            (_root_.Path.Homotopic.Quotient.trans A Bq) ha hd
          = _root_.Path.Homotopic.Quotient.trans
              (_root_.Path.Homotopic.Quotient.cast A ha hb)
              (_root_.Path.Homotopic.Quotient.cast Bq hb hd) := by
    intro a₁ a₂ b₁ b₂ d₁ d₂ A Bq ha hb hd
    induction A using Quotient.ind with | _ a =>
    induction Bq using Quotient.ind with | _ b =>
    rfl
  have htelcast :
      _root_.Path.Homotopic.Quotient.trans
          (_root_.Path.Homotopic.Quotient.cast
            (⟦c 0⟧ : _root_.Path.Homotopic.Quotient (p₀ 0) (γv 0)) hp0.symm hγv0.symm)
          (_root_.Path.Homotopic.Quotient.cast
            (⟦_root_.Path.concat γv T'⟧
              : _root_.Path.Homotopic.Quotient (γv 0) (γv (Fin.last k)))
            hγv0.symm hb_eq)
        = _root_.Path.Homotopic.Quotient.trans
            (_root_.Path.Homotopic.Quotient.cast
              (⟦_root_.Path.concat p₀ segment⟧
                : _root_.Path.Homotopic.Quotient (p₀ 0) (p₀ (Fin.last k)))
              hp0.symm hplast.symm)
            (_root_.Path.Homotopic.Quotient.cast
              (⟦c (Fin.last k)⟧
                : _root_.Path.Homotopic.Quotient (p₀ (Fin.last k)) (γv (Fin.last k)))
              hplast.symm hb_eq) := by
    have hbase :
        _root_.Path.Homotopic.Quotient.cast
            (⟦(c 0).trans (_root_.Path.concat γv T')⟧
              : _root_.Path.Homotopic.Quotient (p₀ 0) (γv (Fin.last k))) hp0.symm hb_eq
          = _root_.Path.Homotopic.Quotient.cast
              (⟦(_root_.Path.concat p₀ segment).trans (c (Fin.last k))⟧
                : _root_.Path.Homotopic.Quotient (p₀ 0) (γv (Fin.last k))) hp0.symm hb_eq :=
      congrArg
        (fun w => _root_.Path.Homotopic.Quotient.cast w hp0.symm hb_eq) htel'
    exact hbase
  have hc0cast :
      _root_.Path.Homotopic.Quotient.cast
          (⟦c 0⟧ : _root_.Path.Homotopic.Quotient (p₀ 0) (γv 0)) hp0.symm hγv0.symm
        = _root_.Path.Homotopic.Quotient.refl x := by
    rw [hc0]
    change (⟦((_root_.Path.refl x).cast hp0 hγv0).cast hp0.symm hγv0.symm⟧
        : _root_.Path.Homotopic.Quotient x x) = ⟦_root_.Path.refl x⟧
    exact congrArg (fun p : _root_.Path x x => (⟦p⟧ : _root_.Path.Homotopic.Quotient x x))
      (Path.ext rfl)
  have hclastcast :
      _root_.Path.Homotopic.Quotient.cast
          (⟦c (Fin.last k)⟧
            : _root_.Path.Homotopic.Quotient (p₀ (Fin.last k)) (γv (Fin.last k)))
          hplast.symm hb_eq
        = _root_.Path.Homotopic.Quotient.refl x := by
    rw [hclast]
    change (⟦((_root_.Path.refl x).cast hplast hγvlast).cast hplast.symm hb_eq⟧
        : _root_.Path.Homotopic.Quotient x x) = ⟦_root_.Path.refl x⟧
    exact congrArg (fun p : _root_.Path x x => (⟦p⟧ : _root_.Path.Homotopic.Quotient x x))
      (Path.ext rfl)
  rw [hc0cast, hclastcast,
      _root_.Path.Homotopic.Quotient.refl_trans,
      _root_.Path.Homotopic.Quotient.trans_refl] at htelcast
  have hLq : _root_.Path.Homotopic.Quotient.cast
      (⟦_root_.Path.concat γv T'⟧
        : _root_.Path.Homotopic.Quotient (γv 0) (γv (Fin.last k))) hγv0.symm hb_eq
        = (⟦concatT⟧ : _root_.Path.Homotopic.Quotient x x) := by
    change (⟦(_root_.Path.concat γv T').cast hγv0.symm hb_eq⟧
        : _root_.Path.Homotopic.Quotient x x) = ⟦concatT⟧
    exact congrArg (fun p : _root_.Path x x => (⟦p⟧ : _root_.Path.Homotopic.Quotient x x))
      (Path.ext rfl)
  have hRq : _root_.Path.Homotopic.Quotient.cast
      (⟦_root_.Path.concat p₀ segment⟧
        : _root_.Path.Homotopic.Quotient (p₀ 0) (p₀ (Fin.last k))) hp0.symm hplast.symm
        = (⟦polyLoop⟧ : _root_.Path.Homotopic.Quotient x x) := by
    change (⟦(_root_.Path.concat p₀ segment).cast hp0.symm hplast.symm⟧
        : _root_.Path.Homotopic.Quotient x x) = ⟦polyLoop⟧
    exact congrArg (fun p : _root_.Path x x => (⟦p⟧ : _root_.Path.Homotopic.Quotient x x))
      (Path.ext rfl)
  rw [hLq, hRq] at htelcast
  exact htelcast.symm

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Topology/Covering/FundamentalGroup/Countability.lean ======

-- ====== begin DifferentialGeometry/Topology/Covering/Smooth/Manifold.lean ======
section


open Set Function Filter
open scoped Topology ContDiff Manifold

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Topology
namespace UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M]
  [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace M]
  [Inhabited M]

noncomputable def localSection
    (xt : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    OpenPartialHomeomorph
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) M :=
  Classical.choose
    ((UniversalCover.proj_isCoveringMap (X := M)).isLocalHomeomorph xt)

omit [T2Space M] [SigmaCompactSpace M] in
omit [ConnectedSpace M] in
lemma mem_source_localSection
    (xt : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    xt ∈ (localSection xt).source :=
  (Classical.choose_spec
    ((UniversalCover.proj_isCoveringMap (X := M)).isLocalHomeomorph xt)).1

omit [T2Space M] [SigmaCompactSpace M] in
omit [ConnectedSpace M] in
lemma proj_eq_localSection
    (xt : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    (proj :
        DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M)
      = localSection xt :=
  (Classical.choose_spec
    ((UniversalCover.proj_isCoveringMap (X := M)).isLocalHomeomorph xt)).2

noncomputable def coverChartAt
    (xt : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    OpenPartialHomeomorph
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H :=
  (localSection xt).trans (chartAt H (proj xt))

noncomputable instance instChartedSpace :
    ChartedSpace H
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) where
  atlas := Set.range
    (fun xt : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M
      => coverChartAt xt)
  chartAt := coverChartAt
  mem_chart_source xt := by
    rw [coverChartAt, OpenPartialHomeomorph.trans_source]
    refine ⟨mem_source_localSection xt, ?_⟩
    have hfun := proj_eq_localSection xt
    have h1 : localSection xt xt = proj xt := by
      have := congrArg (fun f => f xt) hfun
      simpa using this.symm
    simp only [Set.mem_preimage, h1]
    exact mem_chart_source H (proj xt)
  chart_mem_atlas xt := Set.mem_range_self xt

omit [T2Space M] [SigmaCompactSpace M] in
omit [ConnectedSpace M] in
lemma coverChartAt_target_eq
    (a : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    ((coverChartAt a) :
        OpenPartialHomeomorph
          (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H).target
      = (chartAt H (proj a)).target ∩
        (chartAt H (proj a)).symm ⁻¹' (localSection a).target := by
  unfold coverChartAt
  exact OpenPartialHomeomorph.trans_target _ _

omit [T2Space M] [SigmaCompactSpace M] in
omit [ConnectedSpace M] in
lemma coverChartAt_source_eq
    (b : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    ((coverChartAt b) :
        OpenPartialHomeomorph
          (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H).source
      = (localSection b).source ∩
        (localSection b) ⁻¹' (chartAt H (proj b)).source := by
  unfold coverChartAt
  exact OpenPartialHomeomorph.trans_source _ _

omit [T2Space M] [SigmaCompactSpace M] in
omit [ConnectedSpace M] in
lemma localSection_collapse
    (a b : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M)
    {y : M} (hy : y ∈ (localSection a).target) :
    (localSection b) ((localSection a).symm y) = y := by
  have hfun_b := proj_eq_localSection b
  have hfun_a := proj_eq_localSection a
  have h_b_to_proj :
      (localSection b) ((localSection a).symm y)
        = proj ((localSection a).symm y) := by
    have := congrArg (fun f => f ((localSection a).symm y)) hfun_b
    simpa using this.symm
  have h_proj_to_a :
      proj ((localSection a).symm y)
        = (localSection a) ((localSection a).symm y) := by
    have := congrArg (fun f => f ((localSection a).symm y)) hfun_a
    simpa using this
  rw [h_b_to_proj, h_proj_to_a, (localSection a).right_inv hy]

instance instIsManifold :
    IsManifold I ∞
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) where
  compatible := by
    rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
    set CovT : OpenPartialHomeomorph H H :=
      (coverChartAt a).symm.trans (coverChartAt b) with hCovT_def
    set MTrans : OpenPartialHomeomorph H H :=
      (chartAt H (proj a)).symm.trans (chartAt H (proj b)) with hMTrans_def
    have hMTrans_in : MTrans ∈ contDiffGroupoid ∞ I :=
      StructureGroupoid.compatible (contDiffGroupoid ∞ I)
        (chart_mem_atlas H (proj a)) (chart_mem_atlas H (proj b))
    have hCovT_open : IsOpen CovT.source := CovT.open_source
    have hsub : CovT.source ⊆ MTrans.source := by
      intro h hh
      rw [hCovT_def, OpenPartialHomeomorph.trans_source] at hh
      obtain ⟨hhCa, hhCb⟩ := hh
      rw [OpenPartialHomeomorph.symm_source, coverChartAt_target_eq] at hhCa
      obtain ⟨hhCaH, hhCaTarget⟩ := hhCa
      rw [hMTrans_def, OpenPartialHomeomorph.trans_source]
      refine ⟨hhCaH, ?_⟩
      rw [Set.mem_preimage, coverChartAt_source_eq] at hhCb
      obtain ⟨_, hin⟩ := hhCb
      rw [Set.mem_preimage] at hin
      have hSymm : (coverChartAt a).symm h
          = (localSection a).symm ((chartAt H (proj a)).symm h) := rfl
      rw [hSymm] at hin
      rwa [localSection_collapse a b hhCaTarget] at hin
    have hMTrans_restr_source :
        (MTrans.restrOpen CovT.source hCovT_open).source = CovT.source := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact Set.inter_eq_right.mpr hsub
    have hRestrIn :
        MTrans.restrOpen CovT.source hCovT_open ∈ contDiffGroupoid ∞ I := by
      have hCR : ClosedUnderRestriction (contDiffGroupoid ∞ I) := inferInstance
      have hMR := closedUnderRestriction' (G := contDiffGroupoid ∞ I)
        hMTrans_in hCovT_open
      have h_eq : MTrans.restr CovT.source =
          MTrans.restrOpen CovT.source hCovT_open := by
        apply OpenPartialHomeomorph.toPartialEquiv_injective
        exact (MTrans.restr_toPartialEquiv' CovT.source hCovT_open).trans
          (MTrans.restrOpen_toPartialEquiv CovT.source hCovT_open).symm
      rw [h_eq] at hMR
      exact hMR
    have hEq : CovT ≈ MTrans.restrOpen CovT.source hCovT_open := by
      refine ⟨?_, ?_⟩
      · rw [hMTrans_restr_source]
      · intro h hh
        simp only [OpenPartialHomeomorph.coe_restrOpen]
        rw [hCovT_def, OpenPartialHomeomorph.trans_source] at hh
        obtain ⟨hhCa, _⟩ := hh
        rw [OpenPartialHomeomorph.symm_source, coverChartAt_target_eq] at hhCa
        obtain ⟨_, hhCaTarget⟩ := hhCa
        have hCovT_h : CovT h =
            (chartAt H (proj b)) (localSection b ((coverChartAt a).symm h)) := rfl
        have hMTrans_h : MTrans h =
            (chartAt H (proj b)) ((chartAt H (proj a)).symm h) := rfl
        rw [hCovT_h, hMTrans_h]
        have hSymm : (coverChartAt a).symm h
            = (localSection a).symm ((chartAt H (proj a)).symm h) := rfl
        rw [hSymm]
        congr 1
        exact localSection_collapse a b hhCaTarget
    exact StructureGroupoid.mem_of_eqOnSource _ hRestrIn hEq

instance instIsManifoldTop [IsManifold I (⊤ : WithTop ℕ∞) M] :
    IsManifold I (⊤ : WithTop ℕ∞)
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) where
  compatible := by
    rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
    set CovT : OpenPartialHomeomorph H H :=
      (coverChartAt a).symm.trans (coverChartAt b) with hCovT_def
    set MTrans : OpenPartialHomeomorph H H :=
      (chartAt H (proj a)).symm.trans (chartAt H (proj b)) with hMTrans_def
    have hMTrans_in : MTrans ∈ contDiffGroupoid (⊤ : WithTop ℕ∞) I :=
      StructureGroupoid.compatible (contDiffGroupoid (⊤ : WithTop ℕ∞) I)
        (chart_mem_atlas H (proj a)) (chart_mem_atlas H (proj b))
    have hCovT_open : IsOpen CovT.source := CovT.open_source
    have hsub : CovT.source ⊆ MTrans.source := by
      intro h hh
      rw [hCovT_def, OpenPartialHomeomorph.trans_source] at hh
      obtain ⟨hhCa, hhCb⟩ := hh
      rw [OpenPartialHomeomorph.symm_source, coverChartAt_target_eq] at hhCa
      obtain ⟨hhCaH, hhCaTarget⟩ := hhCa
      rw [hMTrans_def, OpenPartialHomeomorph.trans_source]
      refine ⟨hhCaH, ?_⟩
      rw [Set.mem_preimage, coverChartAt_source_eq] at hhCb
      obtain ⟨_, hin⟩ := hhCb
      rw [Set.mem_preimage] at hin
      have hSymm : (coverChartAt a).symm h =
          (localSection a).symm ((chartAt H (proj a)).symm h) := rfl
      rw [hSymm] at hin
      rwa [localSection_collapse a b hhCaTarget] at hin
    have hMTrans_restr_src :
        (MTrans.restrOpen CovT.source hCovT_open).source = CovT.source := by
      rw [OpenPartialHomeomorph.restrOpen_source]
      exact Set.inter_eq_right.mpr hsub
    have hRestrIn :
        MTrans.restrOpen CovT.source hCovT_open ∈
          contDiffGroupoid (⊤ : WithTop ℕ∞) I := by
      have hCR : ClosedUnderRestriction
          (contDiffGroupoid (⊤ : WithTop ℕ∞) I) := inferInstance
      have hMR := closedUnderRestriction'
        (G := contDiffGroupoid (⊤ : WithTop ℕ∞) I) hMTrans_in hCovT_open
      have h_eq : MTrans.restr CovT.source =
          MTrans.restrOpen CovT.source hCovT_open := by
        apply OpenPartialHomeomorph.toPartialEquiv_injective
        exact (MTrans.restr_toPartialEquiv' CovT.source hCovT_open).trans
          (MTrans.restrOpen_toPartialEquiv CovT.source hCovT_open).symm
      rw [h_eq] at hMR
      exact hMR
    have hEq : CovT ≈ MTrans.restrOpen CovT.source hCovT_open := by
      refine ⟨?_, ?_⟩
      · rw [hMTrans_restr_src]
      · intro h hh
        simp only [OpenPartialHomeomorph.coe_restrOpen]
        rw [hCovT_def, OpenPartialHomeomorph.trans_source] at hh
        obtain ⟨hhCa, _⟩ := hh
        rw [OpenPartialHomeomorph.symm_source, coverChartAt_target_eq] at hhCa
        obtain ⟨_, hhCaTarget⟩ := hhCa
        have hCovT_h : CovT h =
            (chartAt H (proj b)) (localSection b ((coverChartAt a).symm h)) := rfl
        have hMTrans_h : MTrans h =
            (chartAt H (proj b)) ((chartAt H (proj a)).symm h) := rfl
        rw [hCovT_h, hMTrans_h]
        have hSymm : (coverChartAt a).symm h =
            (localSection a).symm ((chartAt H (proj a)).symm h) := rfl
        rw [hSymm]
        congr 1
        exact localSection_collapse a b hhCaTarget
    exact StructureGroupoid.mem_of_eqOnSource _ hRestrIn hEq

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
lemma extChartAt_proj_eq
    (a : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M)
    (x : DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :
    extChartAt I a x =
      extChartAt I (proj (X := M) a) (proj (X := M) x) := by
  change ((coverChartAt a).extend I) x =
    ((chartAt H (proj (X := M) a)).extend I) (proj (X := M) x)
  rw [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe,
    Function.comp_apply, Function.comp_apply]
  unfold coverChartAt
  rw [OpenPartialHomeomorph.trans_apply]
  have h : (proj (X := M) x) = (localSection a) x :=
    congrArg (fun f => f x) (proj_eq_localSection a)
  rw [h.symm]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] in
theorem proj_contMDiff :
    ContMDiff I I ∞
      (proj :
        DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M) := by
  apply contMDiff_of_locally_contMDiffOn
  intro xt
  refine ⟨((coverChartAt xt) :
      OpenPartialHomeomorph
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H).source,
    ((coverChartAt xt) :
      OpenPartialHomeomorph
        (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H).open_source,
    ?_, ?_⟩
  · exact (mem_chart_source H
      (M :=
        DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) xt)
  have hcongr :
      ∀ z ∈ ((coverChartAt xt) :
          OpenPartialHomeomorph
            (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H).source,
        ((chartAt H (proj xt)).symm ∘ (coverChartAt xt)) z = proj z := by
    intro z hz
    rw [coverChartAt_source_eq] at hz
    obtain ⟨hzLS, hzLSproj⟩ := hz
    rw [Set.mem_preimage] at hzLSproj
    have hCovApp : (coverChartAt xt) z
        = (chartAt H (proj xt)) ((localSection xt) z) := by
      unfold coverChartAt
      rw [OpenPartialHomeomorph.trans_apply]
    have hLSproj : (localSection xt) z = proj z := by
      have hfun := proj_eq_localSection xt
      have := congrArg (fun f => f z) hfun
      simpa using this.symm
    have hprojSource : proj z ∈ (chartAt H (proj xt)).source := by
      rw [← hLSproj]; exact hzLSproj
    change (chartAt H (proj xt)).symm ((coverChartAt xt) z) = proj z
    rw [hCovApp, hLSproj]
    exact (chartAt H (proj xt)).left_inv hprojSource
  set CXT : OpenPartialHomeomorph
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) H :=
    coverChartAt xt with hCXT_def
  have h_chart_xt : ContMDiffOn I I ∞ (CXT : _ → H) CXT.source := by
    have hgoal :
        ContMDiffOn I I ∞
          (chartAt H
            (M :=
              DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M)
            xt :
            _ → H)
          (chartAt H
            (M :=
              DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M)
            xt).source :=
      contMDiffOn_chart
    exact hgoal
  have h_chart_symm : ContMDiffOn I I ∞
      (chartAt H (M := M) (proj xt)).symm
      (chartAt H (M := M) (proj xt)).target := contMDiffOn_chart_symm
  have hMapsTo :
      CXT.source ⊆ (CXT : _ → H) ⁻¹' (chartAt H (M := M) (proj xt)).target := by
    intro z hz
    have hmap : CXT z ∈ CXT.target := CXT.map_source hz
    rw [hCXT_def, coverChartAt_target_eq] at hmap
    exact hmap.1
  have hcomp : ContMDiffOn I I ∞
      ((chartAt H (M := M) (proj xt)).symm ∘ (CXT : _ → H))
      CXT.source :=
    h_chart_symm.comp h_chart_xt hMapsTo
  rw [hCXT_def] at hcomp
  refine hcomp.congr ?_
  intro z hz
  exact (hcongr z hz).symm

instance instT2Space :
    T2Space
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) := by
  have hSep : IsSeparatedMap
      (proj :
        DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M) :=
    UniversalCover.proj_isCoveringMap.isSeparatedMap
  refine ⟨?_⟩
  intro a b hab
  by_cases h : proj a = proj b
  · obtain ⟨U, V, hUopen, hVopen, haU, hbV, hUVdisj⟩ := hSep a b h hab
    exact ⟨U, V, hUopen, hVopen, haU, hbV, hUVdisj⟩
  · obtain ⟨U, V, hUopen, hVopen, hpaU, hpbV, hUVdisj⟩ := t2_separation h
    have hpcont : Continuous
        (proj :
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M) :=
      UniversalCover.proj_isCoveringMap.continuous
    refine ⟨proj ⁻¹' U, proj ⁻¹' V,
      hUopen.preimage hpcont, hVopen.preimage hpcont, hpaU, hpbV, ?_⟩
    rw [Set.disjoint_iff] at hUVdisj ⊢
    rintro z ⟨hzU, hzV⟩
    exact hUVdisj ⟨hzU, hzV⟩

theorem fundamentalGroup_countable_of_secondCountable
    (X : Type*) [TopologicalSpace X]
    [SecondCountableTopology X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X]
    [DifferentialGeometry.Geometry.Riemannian.Topology.SemilocallySimplyConnectedSpace X]
    (x : X)
    (B : ℕ → Set X)
    (hBopen : ∀ n, IsOpen (B n))
    (hBpc : ∀ n, IsPathConnected (B n))
    (hBnull : ∀ n, ∀ (y : X) (_ : y ∈ B n) (γ : _root_.Path y y),
      Set.range γ.toContinuousMap ⊆ B n →
        (⟦γ⟧ : _root_.Path.Homotopic.Quotient y y) = ⟦_root_.Path.refl y⟧)
    (hBbasis : TopologicalSpace.IsTopologicalBasis (Set.range B)) :
    Countable (FundamentalGroup X x) := by
  obtain ⟨S, hS, f, hf⟩ :=
    fundamentalGroup_countable_surjection_of_nullHomotopic_basis
      X x B hBopen hBpc hBnull hBbasis
  exact Function.Surjective.countable hf

omit [T2Space M] [SigmaCompactSpace M] in
theorem fibre_countable
    [SecondCountableTopology M]
    (x : M) :
    Countable
      ((proj :
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M)
        ⁻¹' {x}) := by
  obtain ⟨B, hBopen, hBpc, hBnull, hBbasis⟩ :=
    uc_pi1_countable_basis_refinement M
  have h_pi1_countable :
      Countable (FundamentalGroup M (default : M)) :=
    fundamentalGroup_countable_of_secondCountable
      M default B hBopen hBpc hBnull hBbasis
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have hpath : Path (default : M) x := PathConnectedSpace.somePath default x
  let e_fibre :
      ((proj :
          DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M)
        ⁻¹' {x}) ≃ Path.Homotopic.Quotient (default : M) x :=
    { toFun := fun p => by
        rcases p with ⟨⟨y, q⟩, hy⟩
        change y = x at hy
        subst hy
        exact q
      invFun := fun q => ⟨⟨x, q⟩, by
        change x = x
        rfl⟩
      left_inv := by
        rintro ⟨⟨y, q⟩, hy⟩
        change y = x at hy
        subst hy
        rfl
      right_inv := fun q => rfl }
  let e_pathTrans :
      Path.Homotopic.Quotient (default : M) x ≃
        Path.Homotopic.Quotient (default : M) (default : M) :=
    { toFun := fun q =>
        Path.Homotopic.Quotient.trans q (Path.Homotopic.Quotient.mk hpath.symm)
      invFun := fun q =>
        Path.Homotopic.Quotient.trans q (Path.Homotopic.Quotient.mk hpath)
      left_inv := by
        intro q
        induction q using Path.Homotopic.Quotient.ind with | mk a =>
        simp only [Path.Homotopic.Quotient.mk_symm]
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.trans_refl]
      right_inv := by
        intro q
        induction q using Path.Homotopic.Quotient.ind with | mk a =>
        simp only [Path.Homotopic.Quotient.mk_symm]
        rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.trans_refl] }
  have hPHQ_countable :
      Countable (Path.Homotopic.Quotient (default : M) (default : M)) :=
    Countable.of_equiv (FundamentalGroup M (default : M)) CategoryTheory.End.homEquiv
  exact Countable.of_equiv _ (e_fibre.trans e_pathTrans).symm

theorem sigmaCompact_from_countable_fibre
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SigmaCompactSpace X] [T2Space X]
    {p : E → X} (hp : IsCoveringMap p)
    (hfib : ∀ x, Countable (p ⁻¹' {x})) :
    SigmaCompactSpace E := by
  rw [← isSigmaCompact_univ_iff]
  obtain ⟨K, hKcomp, hKcov⟩ :=
    SigmaCompactSpace.exists_compact_covering (X := X)
  have hunion : (Set.univ : Set E) = ⋃ n, p ⁻¹' (K n) := by
    rw [← Set.preimage_iUnion, hKcov, Set.preimage_univ]
  rw [hunion]
  refine isSigmaCompact_iUnion _ ?_
  intro n
  let U : X → Set X := fun x => Classical.choose (hp x).2
  have hUspec : ∀ x, x ∈ U x ∧ IsOpen (U x) ∧ IsOpen (p ⁻¹' U x) ∧
      ∃ H : (p ⁻¹' U x) ≃ₜ (U x) × (p ⁻¹' {x}), ∀ y, (H y).1.1 = p y :=
    fun x => Classical.choose_spec (hp x).2
  have hKsub : K n ⊆ ⋃ x : X, U x := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, (hUspec y).1⟩
  obtain ⟨J, hJ⟩ :=
    (hKcomp n).elim_finite_subcover U (fun x => (hUspec x).2.1) hKsub
  have hKnCompact : CompactSpace ↥(K n) :=
    isCompact_iff_compactSpace.mp (hKcomp n)
  have : NormalSpace ↥(K n) := inferInstance
  have hJ_finite : Finite ↥(↑J : Set X) := (J.finite_toSet).to_subtype
  let V : ↥(↑J : Set X) → Set ↥(K n) := fun j =>
    Subtype.val ⁻¹' (U (j : X))
  have hVopen : ∀ j : ↥(↑J : Set X), IsOpen (V j) := fun j =>
    (hUspec (j : X)).2.1.preimage continuous_subtype_val
  have hVcover : (Set.univ : Set ↥(K n)) ⊆ ⋃ j : ↥(↑J : Set X), V j := by
    intro y _
    have hpy : (y : X) ∈ K n := y.2
    have hbig : (y : X) ∈ ⋃ j ∈ J, U j := hJ hpy
    rcases Set.mem_iUnion₂.mp hbig with ⟨j, hjJ, hjy⟩
    refine Set.mem_iUnion.mpr ⟨⟨j, hjJ⟩, ?_⟩
    exact hjy
  have hVptfin :
      ∀ x ∈ (Set.univ : Set ↥(K n)),
        {j : ↥(↑J : Set X) | x ∈ V j}.Finite := by
    intro x _
    exact Set.toFinite _
  obtain ⟨W, hWcov, hWclosed, hWsub⟩ :=
    exists_subset_iUnion_closed_subset (s := (Set.univ : Set ↥(K n)))
      (u := V) isClosed_univ hVopen hVptfin hVcover
  let Wproj : ↥(↑J : Set X) → Set X := fun j => Subtype.val '' (W j)
  have hWproj_compact : ∀ j, IsCompact (Wproj j) := by
    intro j
    have hWj_compact : IsCompact (W j) := (hWclosed j).isCompact
    exact hWj_compact.image continuous_subtype_val
  have hWproj_sub_U : ∀ j, Wproj j ⊆ U (j : X) := by
    intro j y hy
    rcases hy with ⟨w, hw, rfl⟩
    exact hWsub j hw
  have hWproj_sub_Kn : ∀ j, Wproj j ⊆ K n := by
    intro j y hy
    rcases hy with ⟨w, _, rfl⟩
    exact w.2
  have hWproj_cover : K n ⊆ ⋃ j : ↥(↑J : Set X), Wproj j := by
    intro y hy
    have hyKn : (⟨y, hy⟩ : ↥(K n)) ∈ (Set.univ : Set ↥(K n)) := trivial
    rcases Set.mem_iUnion.mp (hWcov hyKn) with ⟨j, hyj⟩
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    exact ⟨⟨y, hy⟩, hyj, rfl⟩
  have hpKn_eq : p ⁻¹' (K n) = ⋃ j : ↥(↑J : Set X), p ⁻¹' (Wproj j) := by
    ext e
    constructor
    · intro he
      have hpeKn : p e ∈ K n := he
      rcases Set.mem_iUnion.mp (hWproj_cover hpeKn) with ⟨j, hje⟩
      exact Set.mem_iUnion.mpr ⟨j, hje⟩
    · intro he
      rcases Set.mem_iUnion.mp he with ⟨j, hje⟩
      exact hWproj_sub_Kn j hje
  rw [hpKn_eq]
  refine isSigmaCompact_iUnion _ ?_
  intro j
  obtain ⟨H, hHproj⟩ := (hUspec (j : X)).2.2.2
  set S : Set ↥(U (j : X)) := Subtype.val ⁻¹' (Wproj j) with hS_def
  have hS_compact : IsCompact S := by
    have hsubsetrange :
        Wproj j ⊆ Set.range (Subtype.val : ↥(U (j : X)) → X) := by
      rw [Subtype.range_val]
      exact hWproj_sub_U j
    have himg : Subtype.val '' S = Wproj j := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hy
        rcases hsubsetrange hy with ⟨z, rfl⟩
        exact ⟨z, hy, rfl⟩
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
    exact hWproj_compact j
  let g : (p ⁻¹' ({(j : X)} : Set X)) → ↥(U (j : X)) → E :=
    fun i u => (H.symm (u, i) : ↥(p ⁻¹' U (j : X)))
  have hg_cont : ∀ i, Continuous (g i) := by
    intro i
    have h₁ : Continuous (fun u : ↥(U (j : X)) => (u, i)) :=
      continuous_id.prodMk continuous_const
    have h₂ : Continuous
        (fun y : (↥(U (j : X))) × (p ⁻¹' ({(j : X)} : Set X)) =>
          (H.symm y : ↥(p ⁻¹' U (j : X)))) := H.symm.continuous
    have h₃ : Continuous (fun y : ↥(p ⁻¹' U (j : X)) => (y : E)) :=
      continuous_subtype_val
    exact h₃.comp (h₂.comp h₁)
  have hgS_compact : ∀ i, IsCompact (g i '' S) :=
    fun i => hS_compact.image (hg_cont i)
  have hp_eq :
      p ⁻¹' (Wproj j)
        = ⋃ i : (p ⁻¹' ({(j : X)} : Set X)), g i '' S := by
    ext e
    constructor
    · intro he
      have hpeU : p e ∈ U (j : X) := hWproj_sub_U j he
      have heU : e ∈ p ⁻¹' (U (j : X)) := hpeU
      let eU : ↥(p ⁻¹' U (j : X)) := ⟨e, heU⟩
      set pair := H eU with hpair_def
      have hpair1 : (pair.1 : X) = p e := hHproj eU
      have hpair_back : H.symm pair = eU := H.symm_apply_apply eU
      refine Set.mem_iUnion.mpr ⟨pair.2, ?_⟩
      refine ⟨pair.1, ?_, ?_⟩
      · change (pair.1 : X) ∈ Wproj j
        rw [hpair1]
        exact he
      · change ((H.symm (pair.1, pair.2) : ↥(p ⁻¹' U (j : X))) : E) = e
        have hsplit : (pair.1, pair.2) = pair := rfl
        rw [hsplit, hpair_back]
    · intro he
      rcases Set.mem_iUnion.mp he with ⟨i, hi⟩
      rcases hi with ⟨u, hu, rfl⟩
      change p ((H.symm (u, i) : ↥(p ⁻¹' U (j : X))) : E) ∈ Wproj j
      have heq1 :
          (H (H.symm (u, i))).1.1
            = p ((H.symm (u, i) : ↥(p ⁻¹' U (j : X))) : E) :=
        hHproj (H.symm (u, i))
      have heq2 : H (H.symm (u, i)) = (u, i) := H.apply_symm_apply (u, i)
      rw [heq2] at heq1
      rw [← heq1]
      exact hu
  rw [hp_eq]
  have : Countable (p ⁻¹' ({(j : X)} : Set X)) := hfib (j : X)
  exact isSigmaCompact_iUnion_of_isCompact _ hgS_compact

variable [SecondCountableTopology M] [Nonempty M]

instance instSigmaCompactSpace :
    SigmaCompactSpace
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) :=
  sigmaCompact_from_countable_fibre UniversalCover.proj_isCoveringMap fibre_countable

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]
    [SecondCountableTopology M] [Nonempty M] in
theorem locallyCompactSpaceBase (I : ModelWithCorners ℝ E H) :
    LocallyCompactSpace M :=
  Manifold.locallyCompact_of_finiteDimensional I

instance instLocallyCompactSpace [LocallyCompactSpace M] :
    LocallyCompactSpace
      (DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M) := by
  have hLH : IsLocalHomeomorph (proj :
      DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover M → M) :=
    UniversalCover.proj_isCoveringMap.isLocalHomeomorph
  refine ⟨fun xt n hn => ?_⟩
  obtain ⟨e, hxte, _hfe⟩ := hLH xt
  have hSourceNhd : e.source ∈ 𝓝 xt := e.open_source.mem_nhds hxte
  have hInterNhd : n ∩ e.source ∈ 𝓝 xt := Filter.inter_mem hn hSourceNhd
  have himg : e '' (n ∩ e.source) ∈ 𝓝 (e xt) :=
    e.image_mem_nhds hxte hInterNhd
  obtain ⟨K, hK_nhd, hKsub, hKcomp⟩ :=
    LocallyCompactSpace.local_compact_nhds (e xt) (e '' (n ∩ e.source)) himg
  have hKtgt : K ⊆ e.target := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := hKsub hy
    exact e.map_source ha.2
  have hSymmComp : IsCompact (e.symm '' K) :=
    hKcomp.image_of_continuousOn (e.continuousOn_symm.mono hKtgt)
  refine ⟨e.symm '' K, ?_, ?_, hSymmComp⟩
  · rw [← e.symm_map_nhds_eq hxte]
    exact Filter.image_mem_map hK_nhd
  · rintro _ ⟨y, hyK, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hKsub hyK
    rw [e.left_inv ha.2]
    exact ha.1

end UniversalCover
end Topology
end Riemannian
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Topology/Covering/Smooth/Manifold.lean ======
