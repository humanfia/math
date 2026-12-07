-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Chart/Density.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Compactness/GeometricDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Submission.DG.Analysis.Parabolic.TimeSobolev.Chart.H1
import Submission.DG.Analysis.Parabolic.TimeSobolev.Curve.Partition

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Chart/Density.lean ======
section


set_option autoImplicit false

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

def flatExtend {X : Type*} (f : ℝ → X) (a b : ℝ) : ℝ → X :=
  Set.piecewise (Iic a) (fun _ ↦ f a)
    (Set.piecewise (Iic b) f (fun _ ↦ f b))

theorem flatExtend_of_mem {X : Type*} (f : ℝ → X) {a b s : ℝ}
    (hs : s ∈ Icc a b) : flatExtend f a b s = f s := by
  by_cases hsa : s ≤ a
  · have hsa' : s = a := le_antisymm hsa hs.1
    subst s
    simp only [flatExtend, Set.piecewise_eq_of_mem, mem_Iic, le_rfl]
  · rw [flatExtend, (Iic a).piecewise_eq_of_notMem _ _ hsa,
      (Iic b).piecewise_eq_of_mem _ _ hs.2]

theorem flatExtend_self {X : Type*} (f : ℝ → X) (a : ℝ) :
    flatExtend f a a = fun _ ↦ f a := by
  funext s
  by_cases hs : s ≤ a
  · exact (Iic a).piecewise_eq_of_mem (fun _ ↦ f a)
      (Set.piecewise (Iic a) f (fun _ ↦ f a)) hs
  · rw [flatExtend, (Iic a).piecewise_eq_of_notMem _ _ hs,
      (Iic a).piecewise_eq_of_notMem _ _ hs]

theorem flatExtend_mapsTo {X : Type*} (f : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) {U : Set X} (hf : MapsTo f (Icc a b) U) :
    MapsTo (flatExtend f a b) univ U := by
  intro s _hs
  by_cases hsa : s ≤ a
  · rw [flatExtend, (Iic a).piecewise_eq_of_mem _ _ hsa]
    exact hf ⟨le_rfl, hab⟩
  · rw [flatExtend, (Iic a).piecewise_eq_of_notMem _ _ hsa]
    by_cases hsb : s ≤ b
    · rw [(Iic b).piecewise_eq_of_mem _ _ hsb]
      exact hf ⟨le_of_not_ge hsa, hsb⟩
    · rw [(Iic b).piecewise_eq_of_notMem _ _ hsb]
      exact hf ⟨hab, le_rfl⟩

theorem flatExtend_cont {X : Type*} [TopologicalSpace X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) :
    Continuous (flatExtend f a b) := by
  let tail : ℝ → X := Set.piecewise (Iic b) f (fun _ ↦ f b)
  have htail : Continuous tail := by
    apply hf.piecewise (s := Iic b) ?_ continuous_const
    intro s hs
    have hs' : s = b := by
      simpa only [frontier_Iic, Set.mem_singleton_iff] using hs
    subst s
    rfl
  have htaila : tail a = f a := by
    exact ((Iic b).piecewise_eq_of_mem f (fun _ ↦ f b) hab)
  change Continuous (Set.piecewise (Iic a) (fun _ ↦ f a) tail)
  apply continuous_const.piecewise (s := Iic a) ?_ htail
  intro s hs
  have hs' : s = a := by
    simpa only [frontier_Iic, Set.mem_singleton_iff] using hs
  subst s
  exact htaila.symm

theorem flatExtend_contDiff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ → X) {a b : ℝ} (hab : a ≤ b) (hf : ContDiff ℝ 1 f)
    (ha : f =ᶠ[𝓝 a] fun _ ↦ f a) (hb : f =ᶠ[𝓝 b] fun _ ↦ f b) :
    ContDiff ℝ 1 (flatExtend f a b) := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [flatExtend_self]
    exact contDiff_const
  let tail : ℝ → X := Set.piecewise (Iic b) f (fun _ ↦ f b)
  have htail : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, X) 1 tail := by
    exact ContMDiff.piecewise_Iic hf.contMDiff contMDiff_const hb
  have htail_f : tail =ᶠ[𝓝 a] f := by
    filter_upwards [eventually_lt_nhds hab] with s hs
    exact (Iic b).piecewise_eq_of_mem f (fun _ ↦ f b) hs.le
  have hjoin : (fun _ : ℝ ↦ f a) =ᶠ[𝓝 a] tail :=
    ha.symm.trans htail_f.symm
  change ContDiff ℝ 1 (Set.piecewise (Iic a) (fun _ ↦ f a) tail)
  exact (ContMDiff.piecewise_Iic contMDiff_const htail hjoin).contDiff

theorem flatExtend_left {X : Type*} (f : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (ha : f =ᶠ[𝓝 a] fun _ ↦ f a) :
    flatExtend f a b =ᶠ[𝓝 a] fun _ ↦ f a := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [flatExtend_self]
  filter_upwards [ha, eventually_lt_nhds hab] with s hsa hsb
  by_cases hle : s ≤ a
  · exact (Iic a).piecewise_eq_of_mem (fun _ ↦ f a)
      (Set.piecewise (Iic b) f (fun _ ↦ f b)) hle
  · rw [flatExtend, (Iic a).piecewise_eq_of_notMem _ _ hle,
      (Iic b).piecewise_eq_of_mem _ _ hsb.le, hsa]

theorem flatExtend_right {X : Type*} (f : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hb : f =ᶠ[𝓝 b] fun _ ↦ f b) :
    flatExtend f a b =ᶠ[𝓝 b] fun _ ↦ f b := by
  rcases hab.eq_or_lt with rfl | hab
  · rw [flatExtend_self]
  filter_upwards [hb, eventually_gt_nhds hab] with s hsb hsa
  have hnot : ¬ s ≤ a := not_le.mpr hsa
  rw [flatExtend, (Iic a).piecewise_eq_of_notMem _ _ hnot]
  by_cases hle : s ≤ b
  · rw [(Iic b).piecewise_eq_of_mem _ _ hle, hsb]
  · exact (Iic b).piecewise_eq_of_notMem f (fun _ ↦ f b) hle

def flatJoin {X : Type*} (x : X) (t : ℕ → ℝ) (f : ℕ → ℝ → X) : ℕ → ℝ → X
  | 0 => fun _ ↦ x
  | n + 1 => Set.piecewise (Iic (t n)) (flatJoin x t f n) (f n)

theorem flatJoin_eq {X : Type*} (x : X) (t : ℕ → ℝ) (f : ℕ → ℝ → X)
    (ht : Monotone t) {n i : ℕ} (hi : i < n) {s : ℝ}
    (hleft : t i < s) (hright : s ≤ t (i + 1)) :
    flatJoin x t f n s = f i s := by
  induction n generalizing i s with
  | zero => exact (Nat.not_lt_zero i hi).elim
  | succ n hn =>
      by_cases hin : i = n
      · subst i
        exact (Iic (t n)).piecewise_eq_of_notMem
          (flatJoin x t f n) (f n) (not_le.mpr hleft)
      · have hinle : i ≤ n := Nat.lt_succ_iff.mp hi
        have hi' : i < n := lt_of_le_of_ne hinle hin
        have hs : s ≤ t n := hright.trans (ht (Nat.succ_le_iff.mpr hi'))
        rw [flatJoin, (Iic (t n)).piecewise_eq_of_mem _ _ hs]
        exact hn hi' hleft hright

theorem flatJoin_contMDiff
    {E₁ H₁ M₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    (x : M₁) (t : ℕ → ℝ) (f : ℕ → ℝ → M₁) (ht : Monotone t)
    (hf : ∀ n, ContMDiff 𝓘(ℝ, ℝ) I₁ 1 (f n))
    (hzero : (fun _ : ℝ ↦ x) =ᶠ[𝓝 (t 0)] f 0)
    (hjoin : ∀ n, f n =ᶠ[𝓝 (t (n + 1))] f (n + 1)) :
    ∀ n, ContMDiff 𝓘(ℝ, ℝ) I₁ 1 (flatJoin x t f n) := by
  have hmain : ∀ n, ContMDiff 𝓘(ℝ, ℝ) I₁ 1 (flatJoin x t f n) ∧
      flatJoin x t f n =ᶠ[𝓝 (t n)] f n := by
    intro n
    induction n with
    | zero => exact ⟨contMDiff_const, hzero⟩
    | succ n hn =>
        have hsmooth : ContMDiff 𝓘(ℝ, ℝ) I₁ 1 (flatJoin x t f (n + 1)) := by
          exact ContMDiff.piecewise_Iic hn.1 (hf n) hn.2
        refine ⟨hsmooth, ?_⟩
        rcases (ht (Nat.le_succ n)).eq_or_lt with heq | hlt
        · have hpiece : flatJoin x t f (n + 1) =ᶠ[𝓝 (t n)] f n := by
            filter_upwards [hn.2] with s hs
            by_cases hle : s ≤ t n
            · exact ((Iic (t n)).piecewise_eq_of_mem
                (flatJoin x t f n) (f n) hle).trans hs
            · exact (Iic (t n)).piecewise_eq_of_notMem
                (flatJoin x t f n) (f n) hle
          have hj : f n =ᶠ[𝓝 (t n)] f (n + 1) := by
            simpa only [heq] using hjoin n
          simpa only [heq] using hpiece.trans hj
        · have hselect : flatJoin x t f (n + 1) =ᶠ[𝓝 (t (n + 1))] f n := by
            filter_upwards [eventually_gt_nhds hlt] with s hs
            exact (Iic (t n)).piecewise_eq_of_notMem
              (flatJoin x t f n) (f n) (not_le.mpr hs)
          exact hselect.trans (hjoin n)
  exact fun n ↦ (hmain n).1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {M : Type*} [TopologicalSpace M]

noncomputable def chartFlatLift
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) (f : ℝ → E) (a b : ℝ) : ℝ → M :=
  (extChartAt I p).symm ∘ flatExtend f a b

theorem chartLift_continuous
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f)
    (htar : MapsTo f (Icc a b) (extChartAt I p).target) :
    Continuous (chartFlatLift I p f a b) := by
  rw [← continuousOn_univ]
  exact (continuousOn_extChartAt_symm p).comp
    (flatExtend_cont f hab hf).continuousOn
    (flatExtend_mapsTo f hab htar)

theorem chartLift_contMDiff
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M] [IsManifold I 1 M]
    (p : M) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiff ℝ 1 f)
    (ha : f =ᶠ[𝓝 a] fun _ ↦ f a) (hb : f =ᶠ[𝓝 b] fun _ ↦ f b)
    (htar : MapsTo f (Icc a b) (extChartAt I p).target) :
    ContMDiff 𝓘(ℝ, ℝ) I 1 (chartFlatLift I p f a b) := by
  rw [← contMDiffOn_univ]
  exact (contMDiffOn_extChartAt_symm (I := I) (n := 1) p).comp
    (flatExtend_contDiff f hab hf ha hb).contMDiff.contMDiffOn
    (flatExtend_mapsTo f hab htar)

theorem chartLift_coord
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) (f : ℝ → E) {a b : ℝ}
    (htar : MapsTo f (Icc a b) (extChartAt I p).target) :
    EqOn ((extChartAt I p) ∘ chartFlatLift I p f a b) f (Icc a b) := by
  intro s hs
  rw [Function.comp_apply, chartFlatLift, Function.comp_apply,
    flatExtend_of_mem f hs]
  exact (extChartAt I p).right_inv (htar hs)

theorem chartLift_left
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (ha : f =ᶠ[𝓝 a] fun _ ↦ f a) :
    chartFlatLift I p f a b =ᶠ[𝓝 a]
      fun _ ↦ (extChartAt I p).symm (f a) := by
  exact (flatExtend_left f hab ha).fun_comp (extChartAt I p).symm

theorem chartLift_right
    (I : ModelWithCorners ℝ E H) [ChartedSpace H M]
    (p : M) (f : ℝ → E) {a b : ℝ} (hab : a ≤ b)
    (hb : f =ᶠ[𝓝 b] fun _ ↦ f b) :
    chartFlatLift I p f a b =ᶠ[𝓝 b]
      fun _ ↦ (extChartAt I p).symm (f b) := by
  exact (flatExtend_right f hab hb).fun_comp (extChartAt I p).symm

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry

end


open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}

theorem flatJoin_eventuallyEq_right (x : X) (t : ℕ → ℝ) (f : ℕ → ℝ → X)
    (ht : Monotone t) (hzero : (fun _ : ℝ ↦ x) =ᶠ[𝓝 (t 0)] f 0)
    (hjoin : ∀ n, f n =ᶠ[𝓝 (t (n + 1))] f (n + 1)) (n : ℕ) :
    flatJoin x t f n =ᶠ[𝓝 (t n)] f n := by
  induction n with
  | zero => exact hzero
  | succ n hn =>
    rcases (ht (Nat.le_succ n)).eq_or_lt with heq | hlt
    · have hp : flatJoin x t f (n + 1) =ᶠ[𝓝 (t n)] f n := by
        filter_upwards [hn] with s hs
        by_cases hle : s ≤ t n
        · exact ((Iic (t n)).piecewise_eq_of_mem (flatJoin x t f n) (f n) hle).trans hs
        · exact (Iic (t n)).piecewise_eq_of_notMem (flatJoin x t f n) (f n) hle
      have hj : f n =ᶠ[𝓝 (t n)] f (n + 1) := by simpa only [heq] using hjoin n
      simpa only [heq] using hp.trans hj
    · have hp : flatJoin x t f (n + 1) =ᶠ[𝓝 (t (n + 1))] f n := by
        filter_upwards [eventually_gt_nhds hlt] with s hs
        exact (Iic (t n)).piecewise_eq_of_notMem (flatJoin x t f n) (f n) (not_le.mpr hs)
      exact hp.trans (hjoin n)

theorem flatJoin_eventuallyEq_left (x : X) (t : ℕ → ℝ) (f : ℕ → ℝ → X)
    (ht : Monotone t) (hzero : (fun _ : ℝ ↦ x) =ᶠ[𝓝 (t 0)] f 0)
    (hjoin : ∀ n, f n =ᶠ[𝓝 (t (n + 1))] f (n + 1)) (n : ℕ) :
    flatJoin x t f n =ᶠ[𝓝 (t 0)] (fun _ : ℝ ↦ x) := by
  induction n with
  | zero => exact Filter.EventuallyEq.rfl
  | succ n hn =>
    rcases (ht (Nat.zero_le n)).eq_or_lt with heq | hlt
    · have hr : flatJoin x t f n =ᶠ[𝓝 (t 0)] f n := by
        simpa only [← heq] using flatJoin_eventuallyEq_right x t f ht hzero hjoin n
      have hf := hr.symm.trans hn
      filter_upwards [hn, hf] with s hs hfs
      by_cases hle : s ≤ t n
      · exact ((Iic (t n)).piecewise_eq_of_mem (flatJoin x t f n) (f n) hle).trans hs
      · exact ((Iic (t n)).piecewise_eq_of_notMem (flatJoin x t f n) (f n) hle).trans hfs
    · filter_upwards [eventually_lt_nhds hlt, hn] with s hs hns
      exact ((Iic (t n)).piecewise_eq_of_mem (flatJoin x t f n) (f n) hs.le).trans hns

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/TimeSobolev/Chart/Density.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Compactness/GeometricDensity.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter Function Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

universe u uE uH

private theorem flatJoin_stable
    {X : Type*} (x : X) (t : Nat → Real) (f : Nat → Real → X)
    (ht : Monotone t) {k n : Nat} (hkn : k ≤ n) {s : Real}
    (hs : s ≤ t k) :
    flatJoin x t f n s = flatJoin x t f k s := by
  induction n with
  | zero => simp only [Nat.le_zero.mp hkn, flatJoin]
  | succ n hn =>
      rcases hkn.eq_or_lt with rfl | hkn
      · rfl
      · rw [flatJoin, (Iic (t n)).piecewise_eq_of_mem]
        · exact hn (Nat.le_of_lt_succ hkn)
        · exact hs.trans (ht (Nat.le_of_lt_succ hkn))

private theorem flatJoin_node
    {X : Type*} (x : X) (t : Nat → Real) (f : Nat → Real → X)
    (ht : Monotone t) (hzero : x = f 0 (t 0))
    (hnode : ∀ i, f i (t (i + 1)) = f (i + 1) (t (i + 1)))
    {n i : Nat} (hi : i < n) :
    flatJoin x t f n (t i) = f i (t i) := by
  have hbase : ∀ j, flatJoin x t f j (t j) = f j (t j) := by
    intro j
    induction j with
    | zero => simpa only [flatJoin] using hzero
    | succ j hj =>
        rw [flatJoin]
        by_cases heq : t (j + 1) ≤ t j
        · have hnodes : t (j + 1) = t j :=
            le_antisymm heq (ht (Nat.le_succ j))
          rw [(Iic (t j)).piecewise_eq_of_mem _ _ heq]
          simpa only [hnodes] using hj.trans (by simpa only [hnodes] using hnode j)
        · exact ((Iic (t j)).piecewise_eq_of_notMem _ _ heq).trans (hnode j)
  calc
    flatJoin x t f n (t i) = flatJoin x t f i (t i) :=
      flatJoin_stable x t f ht (Nat.le_of_lt hi) le_rfl
    _ = f i (t i) := hbase i

private theorem flatJoin_closed
    {X : Type*} (x : X) (t : Nat → Real) (f : Nat → Real → X)
    (ht : Monotone t) (hzero : x = f 0 (t 0))
    (hnode : ∀ i, f i (t (i + 1)) = f (i + 1) (t (i + 1)))
    {n i : Nat} (hi : i < n) {s : Real}
    (hs : s ∈ Icc (t i) (t (i + 1))) :
    flatJoin x t f n s = f i s := by
  rcases hs.1.eq_or_lt with rfl | hlt
  · exact flatJoin_node x t f ht hzero hnode hi
  · exact flatJoin_eq x t f ht hi hlt hs.2

private theorem exists_fin_segment
    {m : Nat} (hm : 0 < m) (t : Fin (m + 1) → Real)
    (ht : Monotone t) {a b s : Real} (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b) (hs : s ∈ Icc a b) :
    ∃ i : Fin m, s ∈ Icc (t i.castSucc) (t i.succ) := by
  let P : Nat → Prop := fun k ↦ ∃ hk : k < m + 1, s ≤ t ⟨k, hk⟩
  have hP : ∃ k, P k := by
    refine ⟨m, Nat.lt_succ_self m, ?_⟩
    have hlast : t ⟨m, Nat.lt_succ_self m⟩ = b := by
      simpa only [Fin.last] using htlast
    simpa only [hlast] using hs.2
  let k := Nat.find hP
  rcases Nat.find_spec hP with ⟨hklt, hks⟩
  by_cases hk0 : k = 0
  · let i : Fin m := ⟨0, hm⟩
    refine ⟨i, ?_⟩
    have hsa : s = a := by
      apply le_antisymm
      · have hidx : (⟨k, hklt⟩ : Fin (m + 1)) = 0 := by
          ext
          exact hk0
        rw [hidx, ht0] at hks
        exact hks
      · exact hs.1
    subst s
    constructor
    · have hidx : i.castSucc = (0 : Fin (m + 1)) := by ext; rfl
      rw [hidx, ht0]
    · rw [← ht0]
      exact ht (Fin.zero_le _)
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkle : k ≤ m := Nat.le_of_lt_succ hklt
    let i : Fin m := ⟨k - 1, by omega⟩
    have hprev : ¬ P (k - 1) := Nat.find_min hP (by omega)
    refine ⟨i, ?_⟩
    constructor
    · have hnot : ¬ s ≤ t ⟨k - 1, by omega⟩ := by
        intro hle
        exact hprev ⟨by omega, hle⟩
      exact le_of_lt (lt_of_not_ge hnot)
    · have hidx : i.succ = (⟨k, hklt⟩ : Fin (m + 1)) := by
        ext
        change k - 1 + 1 = k
        omega
      rw [hidx]
      exact hks

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [UniformSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

omit [CompleteSpace E] in
theorem exists_c1_of_flat_const_nhds_endpoints
    {m : Nat} (a b : Real) (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKtar : ∀ i, K i ⊆ (extChartAt I (p i)).target)
    (v : (i : Fin m) → Nat → Real → E)
    (hvC1 : ∀ i n, ContDiff Real 1 (v i n))
    (hvleft : ∀ i n, v i n =ᶠ[nhds (0 : Real)] fun _ ↦ v i n 0)
    (hvright : ∀ i n, v i n =ᶠ[nhds (partitionIntervalLength t i)]
      fun _ ↦ v i n (partitionIntervalLength t i))
    (hvzero : ∀ i n, v i n 0 = (uLim i).toFun 0)
    (hvlast : ∀ i n, v i n (partitionIntervalLength t i) =
      (uLim i).toFun (partitionIntervalLength t i))
    (hvK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)), v i n r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hvlim : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop) :
    ∃ alpha : Nat → Real → M,
      (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
      (∀ n, alpha n a = gamma a) ∧
      (∀ n, alpha n b = gamma b) ∧
      (∀ i n, EqOn (v i n)
        (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n, MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop ∧
      (∀ n, alpha n =ᶠ[𝓝 a] fun _ ↦ gamma a) ∧
      (∀ n, alpha n =ᶠ[𝓝 b] fun _ ↦ gamma b) := by
  classical
  have hseg (i : Fin m) : t i.castSucc ≤ t i.succ :=
    htmono Fin.castSucc_lt_succ.le
  have hlen (i : Fin m) : 0 ≤ partitionIntervalLength t i :=
    sub_nonneg.mpr (hseg i)
  have hleft (i : Fin m) : a ≤ t i.castSucc := by
    rw [← ht0]
    exact htmono (Fin.zero_le _)
  have hright (i : Fin m) : t i.succ ≤ b := by
    rw [← htlast]
    exact htmono (Fin.le_last _)
  have hlim_lift (i : Fin m) (r : Icc (0 : Real) (partitionIntervalLength t i)) :
      (extChartAt I (p i)).symm ((uLim i).toFun r.1) =
        gamma (t i.castSucc + r.1) := by
    have hs : t i.castSucc + r.1 ∈ Icc (t i.castSucc) (t i.succ) := by
      constructor
      · linarith [r.2.1]
      · calc
          t i.castSucc + r.1 ≤ t i.castSucc + partitionIntervalLength t i :=
            add_le_add_right r.2.2 _
          _ = t i.succ := by simp only [partitionIntervalLength]; ring
    rw [hrepLim i r.2]
    exact (extChartAt I (p i)).left_inv (by
      simpa only [extChartAt_source] using hsrcLim i hs)
  let tNat : Nat → Real := fun k ↦
    t ⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right k m)⟩
  have htNat : Monotone tNat := by
    intro k l hkl
    apply htmono
    apply Fin.mk_le_mk.mpr
    omega
  have htNat_of_le {k : Nat} (hk : k ≤ m) :
      tNat k = t ⟨k, Nat.lt_succ_of_le hk⟩ := by
    simp only [tNat, Nat.min_eq_left hk]
  have htNat_zero : tNat 0 = a := by
    rw [htNat_of_le (Nat.zero_le m)]
    exact ht0
  have htNat_m : tNat m = b := by
    rw [htNat_of_le le_rfl]
    exact htlast
  let lift (i : Fin m) (n : Nat) : Real → M :=
    chartFlatLift I (p i) (fun s ↦ v i n (s - t i.castSucc))
      (t i.castSucc) (t i.succ)
  have hshift_left (i : Fin m) (n : Nat) :
      (fun s ↦ v i n (s - t i.castSucc)) =ᶠ[nhds (t i.castSucc)]
        fun _ ↦ v i n 0 := by
    have htend : Tendsto (fun s : Real ↦ s - t i.castSucc)
        (nhds (t i.castSucc)) (nhds 0) := by
      simpa only [id_eq, sub_self] using
        (tendsto_id.sub tendsto_const_nhds : Tendsto
          (fun s : Real ↦ s - t i.castSucc) (nhds (t i.castSucc))
          (nhds (t i.castSucc - t i.castSucc)))
    exact (hvleft i n).comp_tendsto htend
  have hshift_right (i : Fin m) (n : Nat) :
      (fun s ↦ v i n (s - t i.castSucc)) =ᶠ[nhds (t i.succ)]
        fun _ ↦ v i n (partitionIntervalLength t i) := by
    have htend : Tendsto (fun s : Real ↦ s - t i.castSucc)
        (nhds (t i.succ)) (nhds (partitionIntervalLength t i)) := by
      simpa only [id_eq, partitionIntervalLength] using
        (tendsto_id.sub tendsto_const_nhds : Tendsto
          (fun s : Real ↦ s - t i.castSucc) (nhds (t i.succ))
          (nhds (t i.succ - t i.castSucc)))
    exact (hvright i n).comp_tendsto htend
  have hmaps (i : Fin m) (n : Nat) :
      MapsTo (fun s ↦ v i n (s - t i.castSucc))
        (Icc (t i.castSucc) (t i.succ)) (extChartAt I (p i)).target := by
    intro s hs
    apply hKtar i
    exact hvK i n ⟨s - t i.castSucc, ⟨by linarith [hs.1], by
      simpa only [partitionIntervalLength] using sub_le_sub_right hs.2 (t i.castSucc)⟩⟩
  have hlift_c1 (i : Fin m) (n : Nat) :
      ContMDiff (modelWithCornersSelf Real Real) I 1 (lift i n) := by
    apply chartLift_contMDiff I (p i)
      (fun s ↦ v i n (s - t i.castSucc)) (hseg i)
    · exact (hvC1 i n).comp (contDiff_id.sub contDiff_const)
    · simpa using hshift_left i n
    · simpa only [partitionIntervalLength] using hshift_right i n
    · exact hmaps i n
  have hlift_left (i : Fin m) (n : Nat) :
      lift i n =ᶠ[nhds (t i.castSucc)] fun _ ↦ gamma (t i.castSucc) := by
    have h := chartLift_left I (p i)
      (fun s ↦ v i n (s - t i.castSucc)) (hseg i)
      (by simpa using hshift_left i n)
    have hval : (extChartAt I (p i)).symm (v i n 0) =
        gamma (t i.castSucc) := by
      rw [hvzero i n]
      simpa using hlim_lift i ⟨0, ⟨le_rfl, hlen i⟩⟩
    have h' : lift i n =ᶠ[nhds (t i.castSucc)]
        fun _ ↦ (extChartAt I (p i)).symm (v i n 0) := by
      simpa only [lift, sub_self] using h
    exact h'.trans (Eventually.of_forall fun _ ↦ hval)
  have hlift_right (i : Fin m) (n : Nat) :
      lift i n =ᶠ[nhds (t i.succ)] fun _ ↦ gamma (t i.succ) := by
    have h := chartLift_right I (p i)
      (fun s ↦ v i n (s - t i.castSucc)) (hseg i)
      (by simpa only [partitionIntervalLength] using hshift_right i n)
    have hval : (extChartAt I (p i)).symm (v i n (partitionIntervalLength t i)) =
        gamma (t i.succ) := by
      rw [hvlast i n]
      have hr : (partitionIntervalLength t i : Real) ∈ Icc (0 : Real) (partitionIntervalLength t i) :=
        ⟨hlen i, le_rfl⟩
      have hadd : t i.castSucc + partitionIntervalLength t i = t i.succ := by
        simp only [partitionIntervalLength]
        ring
      simpa only [hadd] using hlim_lift i ⟨partitionIntervalLength t i, hr⟩
    have h' : lift i n =ᶠ[nhds (t i.succ)]
        fun _ ↦ (extChartAt I (p i)).symm (v i n (partitionIntervalLength t i)) := by
      simpa only [lift, partitionIntervalLength] using h
    exact h'.trans (Eventually.of_forall fun _ ↦ hval)
  let pieces (n k : Nat) : Real → M :=
    if hk : k < m then lift ⟨k, hk⟩ n else fun _ ↦ gamma b
  have hpieces_c1 (n k : Nat) :
      ContMDiff (modelWithCornersSelf Real Real) I 1 (pieces n k) := by
    by_cases hk : k < m
    · simpa only [pieces, dite_eq_left hk] using hlift_c1 ⟨k, hk⟩ n
    · simp only [pieces, dite_eq_right hk]
      exact contMDiff_const
  have hpieces_zero (n : Nat) :
      (fun _ : Real ↦ gamma a) =ᶠ[nhds (tNat 0)] pieces n 0 := by
    by_cases hm : 0 < m
    · have h := (hlift_left ⟨0, hm⟩ n).symm
      have hnode : t (⟨0, hm⟩ : Fin m).castSucc = a := by
        rw [← ht0]
        congr
      rw [htNat_zero]
      simp only [pieces, dite_eq_left hm]
      simpa only [hnode] using h
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      have hab : a = b := by
        subst m
        simpa only [Fin.last_zero] using ht0.symm.trans htlast
      simp only [pieces, dite_eq_right hm]
      with_unfolding_all exact
        (Eventually.of_forall fun _ : Real ↦ congrArg gamma hab)
  have hpieces_join (n k : Nat) :
      pieces n k =ᶠ[nhds (tNat (k + 1))] pieces n (k + 1) := by
    by_cases hk : k < m
    · by_cases hks : k + 1 < m
      · let i : Fin m := ⟨k, hk⟩
        let j : Fin m := ⟨k + 1, hks⟩
        have hnode : tNat (k + 1) = t i.succ := by
          rw [htNat_of_le (Nat.le_of_lt hks)]
          congr
        have hleftNode : t j.castSucc = t i.succ := by congr
        rw [hnode]
        have hr := hlift_right i n
        have hl := hlift_left j n
        rw [hleftNode] at hl
        simpa only [pieces, dite_eq_left hk, dite_eq_left hks] using hr.trans hl.symm
      · have hkm : k + 1 = m := by omega
        let i : Fin m := ⟨k, hk⟩
        have hnode : tNat (k + 1) = b := by simpa only [hkm] using htNat_m
        have hiRight : t i.succ = b := by
          rw [← htlast]
          congr
          ext
          simpa only [i, Fin.last, hkm]
        rw [hnode]
        have hr := hlift_right i n
        rw [hiRight] at hr
        simpa only [pieces, dite_eq_left hk, dite_eq_right hks] using hr
    · have hks : ¬ k + 1 < m := by omega
      simp only [pieces, dite_eq_right hk, dite_eq_right hks, EventuallyEq.rfl]
  let alpha : Nat → Real → M := fun n ↦
    flatJoin (gamma a) tNat (pieces n) m
  have halpha_c1 (n : Nat) :
      ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n) := by
    exact flatJoin_contMDiff I (gamma a) tNat (pieces n) htNat
      (hpieces_c1 n) (hpieces_zero n) (hpieces_join n) m
  have hzero_val (n : Nat) : gamma a = pieces n 0 (tNat 0) :=
    (hpieces_zero n).eq_of_nhds
  have hnode_val (n k : Nat) :
      pieces n k (tNat (k + 1)) = pieces n (k + 1) (tNat (k + 1)) :=
    (hpieces_join n k).eq_of_nhds
  have halpha_piece (i : Fin m) (n : Nat) {s : Real}
      (hs : s ∈ Icc (t i.castSucc) (t i.succ)) :
      alpha n s = lift i n s := by
    have hti : tNat i = t i.castSucc := by
      rw [htNat_of_le (Nat.le_of_lt i.2)]
      congr
    have htis : tNat (i + 1) = t i.succ := by
      rw [htNat_of_le (Nat.succ_le_of_lt i.2)]
      congr
    have hclosed := flatJoin_closed (gamma a) tNat (pieces n) htNat
      (hzero_val n) (hnode_val n) i.2
      (show s ∈ Icc (tNat i) (tNat (i + 1)) by simpa only [hti, htis] using hs)
    simpa only [alpha, pieces, dite_eq_left i.2] using hclosed
  have halpha_left (n : Nat) : alpha n a = gamma a := by
    have hstable := flatJoin_stable (gamma a) tNat (pieces n) htNat
      (Nat.zero_le m) (s := a) (by rw [htNat_zero])
    simpa only [alpha, flatJoin] using hstable
  have halpha_right (n : Nat) : alpha n b = gamma b := by
    by_cases hm : 0 < m
    · let i : Fin m := ⟨m - 1, by omega⟩
      have hib : t i.succ = b := by
        rw [← htlast]
        congr
        ext
        change m - 1 + 1 = m
        omega
      have hia : t i.castSucc ≤ b := (hseg i).trans_eq hib
      have hp := halpha_piece i n (s := b) ⟨hia, hib.ge⟩
      have hr := (hlift_right i n).eq_of_nhds
      rw [hib] at hr
      exact hp.trans hr
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      have hab : a = b := by
        subst m
        simpa only [Fin.last_zero] using ht0.symm.trans htlast
      rw [← hab, halpha_left]
  have halpha_rep (i : Fin m) (n : Nat) : EqOn (v i n)
      (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)) := by
    intro r hr
    have hs : t i.castSucc + r ∈ Icc (t i.castSucc) (t i.succ) := by
      constructor
      · linarith [hr.1]
      · have hr' := hr.2
        rw [partitionIntervalLength] at hr'
        linarith
    change v i n r = extChartAt I (p i) (alpha n (t i.castSucc + r))
    rw [halpha_piece i n hs]
    have hcoord := chartLift_coord I (p i)
      (fun s ↦ v i n (s - t i.castSucc)) (hmaps i n) hs
    simpa only [Function.comp_apply, sub_self, add_sub_cancel_left] using hcoord.symm
  have halpha_source (i : Fin m) (n : Nat) : MapsTo (alpha n)
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source := by
    intro s hs
    have htarget := hmaps i n hs
    have hin := (extChartAt I (p i)).map_target htarget
    have hlift : lift i n s = (extChartAt I (p i)).symm
        (v i n (s - t i.castSucc)) := by
      simp only [lift, chartFlatLift, Function.comp_apply,
        flatExtend_of_mem (fun q ↦ v i n (q - t i.castSucc)) hs]
    rw [halpha_piece i n hs, hlift]
    simpa only [extChartAt_source] using hin
  have hinv_uniform (i : Fin m) : TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦
        (extChartAt I (p i)).symm (v i n r.1))
      (fun r ↦ gamma (t i.castSucc + r.1)) atTop := by
    have hcont : ContinuousOn (extChartAt I (p i)).symm (K i) :=
      (continuousOn_extChartAt_symm (I := I) (p i)).mono (hKtar i)
    have huc := (hKc i).uniformContinuousOn_of_continuous hcont
    have hcomp := huc.comp_tendstoUniformly (hvK i) (huLimK i) (hvlim i)
    intro U hU
    filter_upwards [hcomp U hU] with n hn
    intro r
    simpa only [hlim_lift i r] using hn r
  have halpha_uniform : TendstoUniformly
      (fun n (s : Icc a b) ↦ alpha n s.1)
      (fun s ↦ gamma s.1) atTop := by
    by_cases hm : 0 < m
    · intro U hU
      have hall : ∀ᶠ n in atTop, ∀ i : Fin m,
          ∀ r : Icc (0 : Real) (partitionIntervalLength t i),
            (gamma (t i.castSucc + r.1),
              (extChartAt I (p i)).symm (v i n r.1)) ∈ U := by
        exact Filter.eventually_all.mpr fun i ↦ hinv_uniform i U hU
      filter_upwards [hall] with n hn
      intro s
      obtain ⟨i, hs⟩ := exists_fin_segment hm t htmono ht0 htlast s.2
      let r : Icc (0 : Real) (partitionIntervalLength t i) :=
        ⟨s.1 - t i.castSucc, by
          constructor
          · linarith [hs.1]
          · simpa only [partitionIntervalLength] using sub_le_sub_right hs.2 (t i.castSucc)⟩
      have hpiece := halpha_piece i n hs
      have hlift : lift i n s.1 = (extChartAt I (p i)).symm (v i n r.1) := by
        simp only [lift, chartFlatLift, Function.comp_apply,
          flatExtend_of_mem (fun q ↦ v i n (q - t i.castSucc)) hs]
        congr 2
      have htime : t i.castSucc + r.1 = s.1 := by
        simp only [r]
        ring
      rw [hpiece, hlift, ← htime]
      exact hn i r
    · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
      have hab : a = b := by
        subst m
        simpa only [Fin.last_zero] using ht0.symm.trans htlast
      intro U hU
      filter_upwards [] with n
      intro s
      have hsval : s.1 = a := le_antisymm (hab ▸ s.2.2) s.2.1
      rw [hsval, halpha_left]
      exact refl_mem_uniformity hU
  have hflatLeft (n : ℕ) : alpha n =ᶠ[𝓝 a] fun _ ↦ gamma a := by
    simpa only [alpha, htNat_zero] using
      flatJoin_eventuallyEq_left (gamma a) tNat (pieces n) htNat (hpieces_zero n) (hpieces_join n) m
  have hflatRight (n : ℕ) : alpha n =ᶠ[𝓝 b] fun _ ↦ gamma b := by
    simpa only [alpha, htNat_m, pieces, dite_eq_right (Nat.lt_irrefl m)] using
      flatJoin_eventuallyEq_right (gamma a) tNat (pieces n) htNat (hpieces_zero n) (hpieces_join n) m
  exact ⟨alpha, halpha_c1, halpha_left, halpha_right, halpha_rep,
    halpha_source, halpha_uniform, hflatLeft, hflatRight⟩

omit [CompleteSpace E] in
theorem exists_c1_of_flat
    {m : Nat} (a b : Real) (t : Fin (m + 1) → Real)
    (htmono : Monotone t) (ht0 : t 0 = a)
    (htlast : t (Fin.last m) = b)
    (p : Fin m → M) (gamma : Real → M)
    (uLim : (i : Fin m) → timeH1 E (partitionIntervalLength t i))
    (hsrcLim : ∀ i, MapsTo gamma
      (Icc (t i.castSucc) (t i.succ)) (chartAt H (p i)).source)
    (hrepLim : ∀ i, EqOn (uLim i).toFun
      (fun r ↦ extChartAt I (p i) (gamma (t i.castSucc + r)))
      (Icc (0 : Real) (partitionIntervalLength t i)))
    (K : Fin m → Set E) (hKc : ∀ i, IsCompact (K i))
    (hKtar : ∀ i, K i ⊆ (extChartAt I (p i)).target)
    (v : (i : Fin m) → Nat → Real → E)
    (hvC1 : ∀ i n, ContDiff Real 1 (v i n))
    (hvleft : ∀ i n, v i n =ᶠ[nhds (0 : Real)] fun _ ↦ v i n 0)
    (hvright : ∀ i n, v i n =ᶠ[nhds (partitionIntervalLength t i)]
      fun _ ↦ v i n (partitionIntervalLength t i))
    (hvzero : ∀ i n, v i n 0 = (uLim i).toFun 0)
    (hvlast : ∀ i n, v i n (partitionIntervalLength t i) =
      (uLim i).toFun (partitionIntervalLength t i))
    (hvK : ∀ i n (r : Icc (0 : Real) (partitionIntervalLength t i)), v i n r.1 ∈ K i)
    (huLimK : ∀ i (r : Icc (0 : Real) (partitionIntervalLength t i)),
      (uLim i).toFun r.1 ∈ K i)
    (hvlim : ∀ i, TendstoUniformly
      (fun n (r : Icc (0 : Real) (partitionIntervalLength t i)) ↦ v i n r.1)
      (fun r ↦ (uLim i).toFun r.1) atTop) :
    ∃ alpha : Nat → Real → M,
      (∀ n, ContMDiff (modelWithCornersSelf Real Real) I 1 (alpha n)) ∧
      (∀ n, alpha n a = gamma a) ∧
      (∀ n, alpha n b = gamma b) ∧
      (∀ i n, EqOn (v i n)
        (fun r ↦ extChartAt I (p i) (alpha n (t i.castSucc + r)))
        (Icc (0 : Real) (partitionIntervalLength t i))) ∧
      (∀ i n, MapsTo (alpha n) (Icc (t i.castSucc) (t i.succ))
        (chartAt H (p i)).source) ∧
      TendstoUniformly
        (fun n (s : Icc a b) ↦ alpha n s.1)
        (fun s ↦ gamma s.1) atTop := by
  obtain ⟨alpha, halpha, ha, hb, hrep, hsrc, huniform, _, _⟩ :=
    exists_c1_of_flat_const_nhds_endpoints a b t htmono ht0 htlast p gamma uLim
      hsrcLim hrepLim K hKc hKtar v hvC1 hvleft hvright hvzero hvlast hvK huLimK hvlim
  exact ⟨alpha, halpha, ha, hb, hrep, hsrc, huniform⟩

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/LGeometry/Action/Compactness/GeometricDensity.lean ======
