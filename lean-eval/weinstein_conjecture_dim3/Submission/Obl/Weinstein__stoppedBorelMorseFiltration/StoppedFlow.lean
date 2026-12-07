-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, StoppedFlow.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.IndexTopology
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.SublevelDescent
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.CriticalLayer

/-! Autonomous stopped flows preserve the punctured critical sublevel. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow

open Set Topology Function
open Submission.Lib.FiniteMorseApproximation (Parameter)
open Submission.Lib.IsolatedRampIndex.ExitQuotient
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open scoped NNReal

variable {X : Type*} [TopologicalSpace X] (S : CappedSystem X) (p : Parameter)

abbrev Carrier := carrier (S.flow p) S.block S.T
abbrev Exit := exit (S.flow p) S.block S.T
abbrev indexPoint := point (Exit S p)
abbrev includeState := includePoint (Exit S p)
abbrev level := (S.filtration p).sublevel

def Rest (x : X) : Prop := ∀ t, S.flow p t x = x

def center (c : ℝ) : Set (S.Space p) :=
  {v | ∃ x : Carrier S p, includeState S p x = v ∧ Rest S p x.val ∧ S.action p x.val = c}

def punctured (c : ℝ) := level S p c \ center S p c

def segment := Segment.autonomous (S.flow p) (⟨((↑) : ℝ≥0 → ℝ),continuous_subtype_val⟩ : C(ℝ≥0,ℝ))
  (fun t => t.property) (S.segments.isolates_midpoint p)

def forward (t : ℝ≥0) := (segment S p).mapAt S.time_nonneg S.closed t

theorem forward_zero : forward S p 0 = ContinuousMap.id _ :=
  (segment S p).mapAt_zero_length _ _ _ rfl

def shrink (t : unitInterval) (d : ℝ≥0) : ℝ≥0 := ⟨(t:ℝ)*d,mul_nonneg t.property.1 d.property⟩

def homotopy (d : ℝ≥0) : (ContinuousMap.id (S.Space p)).Homotopy (forward S p d) where
  toFun z := forward S p (shrink z.1 d) z.2
  continuous_toFun := (segment S p).timeMap S.time_nonneg S.closed |>.continuous.comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_const).subtype_mk _ |>.prodMk continuous_snd)
  map_zero_left x := by
    rw [show shrink 0 d = 0 by ext; exact zero_mul _]
    exact congrFun (congrArg DFunLike.coe (forward_zero S p)) x
  map_one_left x := by rw [show shrink 1 d = d by ext; exact one_mul _]

theorem track {t : ℝ≥0} {v : S.Space p} (h : forward S p t v ≠ indexPoint S p) :
    ∃ x y : Carrier S p, includeState S p x = v ∧ includeState S p y = forward S p t v ∧
      x ∉ Exit S p ∧ y ∉ Exit S p ∧ y.val = S.flow p t x.val ∧
      x.val ∈ staying (S.flow p) S.block (Icc 0 (t:ℝ)) := by
  obtain ⟨x,hx,rfl,hy,_⟩ := (segment S p).track S.time_nonneg S.closed h
  refine ⟨x,_,rfl,hy.symm,?_,fun he => h (hy.trans (include_of_exit he)),rfl,hx⟩
  intro he
  apply h
  exact congrArg (forward S p t) (include_of_exit he)

theorem forward_level (t : ℝ≥0) (c : ℝ) : MapsTo (forward S p t) (level S p c) (level S p c) := by
  intro v hv he
  obtain ⟨x,y,rfl,hy,hx,hy',heq,hs⟩ := track S p he
  change action _ _ _ (S.action p) _ ≤ c
  rw [← hy,action_include _ _ hy',heq]
  apply (S.descends p _ t t.property hs).trans
  have hh := hv (show includeState S p x ≠ indexPoint S p from fun h => hx (include_eq_point_iff.mp h))
  simpa only [CappedSystem.filtration,action_include _ _ hx] using hh

theorem carrier_mem (x : Carrier S p) : x.val ∈ S.block := by
  simpa using x.property 0 ⟨neg_nonpos.mpr S.time_nonneg,le_rfl⟩

theorem resting_interior {x : X} (hx : x ∈ S.block) (hr : Rest S p x) : x ∈ interior S.block :=
  S.segments.isolates_midpoint p x (fun t _ => (hr t).symm ▸ hx)

theorem resting_live {x : Carrier S p} (hr : Rest S p x.val) : x ∉ Exit S p := by
  change ¬ ¬ _
  exact not_not.mpr (fun t _ => (hr t).symm ▸ resting_interior S p (carrier_mem S p x) hr)

theorem live_unique {x y : Carrier S p} (hx : x ∉ Exit S p)
    (h : includeState S p x = includeState S p y) : x = y := by
  have hy : y ∉ Exit S p := fun he => hx (include_eq_point_iff.mp (h.trans (include_of_exit he)))
  exact Option.some.inj (by simpa [state_include,hx,hy,includeState] using congrArg (state (Exit S p)) h)

theorem forward_punctured (t : ℝ≥0) (c : ℝ) :
    MapsTo (forward S p t) (punctured S p c) (punctured S p c) := by
  intro v hv
  refine ⟨forward_level S p t c hv.1,?_⟩
  rintro ⟨y,hy,hrest,ha⟩
  have he : forward S p t v ≠ indexPoint S p := fun hh =>
    resting_live S p hrest (include_eq_point_iff.mp (hy.trans hh))
  obtain ⟨x,z,hx,hz,_,hz',heq,_⟩ := track S p he
  obtain rfl : z = y := live_unique S p hz' (hz.trans hy.symm)
  have same : x.val = z.val := by
    calc x.val = S.flow p (-(t:ℝ)) (S.flow p (t:ℝ) x.val) := by rw [← Flow.map_add]; simp
         _ = z.val := heq ▸ hrest (-(t:ℝ))
  exact hv.2 ⟨x,hx,same ▸ hrest,same ▸ ha⟩

theorem center_closed [T2Space X] (c : ℝ) : IsClosed (center S p c) := by
  let : T2Space (S.Space p) := IndexTopology.indexHausdorff S p
  let : CompactSpace (Carrier S p) := isCompact_iff_compactSpace.mp
    (carrier_compact _ _ _ S.closed S.compact S.time_nonneg)
  let K := {x : Carrier S p | Rest S p x.val} ∩ {x | S.action p x.val = c}
  have hr : IsClosed {x : Carrier S p | Rest S p x.val} := by
    rw [show {x : Carrier S p | Rest S p x.val} = ⋂ t : ℝ, {x | S.flow p t x.val = x.val} by
      ext; simp [Rest]]
    exact isClosed_iInter fun t => isClosed_eq ((S.flow p).continuous continuous_const continuous_subtype_val)
      continuous_subtype_val
  have hk : IsClosed K := hr.inter (isClosed_eq ((S.action p).continuous.comp continuous_subtype_val) continuous_const)
  convert (hk.isCompact.image (continuous_include (Exit S p))).isClosed using 1
  ext v
  exact ⟨fun ⟨x,hx,hr,hc⟩ => ⟨x,⟨hr,hc⟩,hx⟩,fun ⟨x,hx,he⟩ => ⟨x,he,hx⟩⟩

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.StoppedFlow
