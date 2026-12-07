-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, AutonomousFiber.lean.
import Submission.Lib.FiniteBorelFiltration
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FiberDescent

/-! The stopped autonomous filtration for an arbitrary presentation of the
finite Borel quotient, with rest detected on the original physical orbit. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber

open Set Topology StoppedFlow
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open scoped ContDiff

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y]

abbrev Invariant (K : Set (State b c)) := ∀ z : ℂ, ‖z‖ = 1 → ∀ x ∈ K, rotate z x ∈ K

theorem rotate_one (x : State b c) : rotate 1 x = x := by simp [rotate]

theorem rotate_mul (z w : ℂ) (x : State b c) : rotate z (rotate w x) = rotate (z*w) x := by
  simp [rotate,mul_smul]

theorem orbit_self (x : State b c) : x ∈ orbit x := ⟨1,norm_one,rotate_one x⟩

theorem orbit_invariant (x : State b c) : Invariant (orbit x) := by
  rintro z hz _ ⟨w,hw,rfl⟩
  exact ⟨z*w,by rw [norm_mul,hz,hw,one_mul],(rotate_mul ..).symm⟩

theorem orbit_symm {x y : State b c} (h : y ∈ orbit x) : x ∈ orbit y := by
  obtain ⟨z,hz,rfl⟩ := h
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  exact ⟨z⁻¹,by simp [hz],by rw [rotate_mul,inv_mul_cancel₀ hn,rotate_one]⟩

theorem orbit_congr {x y : State b c} (h : y ∈ orbit x) : orbit y = orbit x := by
  have sub {u v : State b c} (hv : v ∈ orbit u) : orbit v ⊆ orbit u :=
    fun _ ⟨z,hz,he⟩ => he ▸ orbit_invariant u z hz v hv
  exact Subset.antisymm (sub h) (sub (orbit_symm h))

theorem orbit_compact (x : State b c) : IsCompact (orbit x) := by
  let A := Metric.sphere (0:ℂ) 1
  let f (z : ℂ) := rotate z x
  have hf : Continuous f := continuous_const.prodMk (continuous_id.smul continuous_const)
  have he : orbit x = f '' A := by
    ext y
    simp [orbit,A,f]
  rw [he]
  exact (isCompact_sphere _ _).image hf

variable (B : Presentation b c N Y)

theorem project_mem {K : Set (State b c)} (hK : Invariant K) (x : State b c) (w : Sphere N) :
    B.project (x,w) ∈ B.liftSet K ↔ x ∈ K := by
  refine ⟨?_,fun hx => ⟨(x,w),⟨hx,trivial⟩,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  obtain ⟨z,hz,h,_⟩ := (B.fiber _ _).mp he.symm
  change rotate z y.1 = x at h
  exact h ▸ hK z hz y.1 hy.1

theorem lift_compact {K : Set (State b c)} (hc : IsCompact K) : IsCompact (B.liftSet K) :=
  (hc.prod (isCompact_univ (X := Sphere N))).image B.quotient.continuous

include B in
theorem hausdorff : T2Space Y := by
  let E := Fin b → ℝ
  let V := Fin c → ℂ
  let W := Fin N → ℂ
  let j := ProjectiveCell.BorelLift.project E V W
  let : T2Space (ProjectiveCell.BorelLift.Space E V W) := IndexTopology.borelHausdorff
  apply (t2Space_iff_of_isOpenQuotientMap B.quotient).mpr
  have h : {y : (State b c × Sphere N) × (State b c × Sphere N) | B.project y.1 = B.project y.2} =
      {y | j y.1 = j y.2} := by ext y; exact (B.fiber _ _).trans ProjectiveCell.BorelLift.project_eq.symm
  rw [h]
  exact isClosed_eq (j.continuous.comp continuous_fst) (j.continuous.comp continuous_snd)

/-- Fixed data in one physical fiber and its given lifted flow. -/
structure Fiber where
  f : State b c → ℝ
  K : Set (State b c)
  φ : Flow ℝ (State b c)
  ψ : Flow ℝ Y
  a : Y → ℝ
  T : ℝ
  time_nonneg : 0 ≤ T
  compact : IsCompact K
  invariant : Invariant K
  smooth : ContDiff ℝ ∞ f
  action_invariant : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (rotate z x) = f x
  isolates : ∀ x, x ∈ staying φ K (Icc (-T) T) → x ∈ interior K
  stationary : ∀ x ∈ K, critical f x → ∀ t, φ t x = x
  descends : ∀ x t, 0 < t → x ∈ staying φ K (Icc 0 t) →
    f (φ t x) ≤ f x ∧ (f (φ t x) = f x → critical f x)
  flow_project : ∀ t x w, ψ t (B.project (x,w)) = B.project (φ t x,w)
  observes : ∀ x w, a (B.project (x,w)) = f x

variable {B} (F : Fiber B)

def potential : C(Y,ℝ) := ⟨F.a,B.quotient.isQuotientMap.continuous_iff.mpr
  ((F.smooth.continuous.comp continuous_fst).congr (fun x => (F.observes x.1 x.2).symm))⟩

theorem inside {x : State b c} (hx : x ∈ interior F.K) (w : Sphere N) :
    B.project (x,w) ∈ interior (B.liftSet F.K) := by
  apply interior_maximal (image_mono (Set.prod_mono_left (t := (univ : Set (Sphere N))) interior_subset))
    (B.quotient.isOpenMap _ (isOpen_interior.prod isOpen_univ))
  exact ⟨(x,w),⟨hx,trivial⟩,rfl⟩

theorem isolates : ∀ y, y ∈ staying F.ψ (B.liftSet F.K) (Icc (-F.T) F.T) → y ∈ interior (B.liftSet F.K) := by
  intro y hy
  obtain ⟨⟨x,w⟩,rfl⟩ := B.quotient.surjective y
  apply inside F _ w
  apply F.isolates
  intro t ht
  apply (project_mem B F.invariant _ w).mp
  simpa only [F.flow_project] using hy t ht

private def process : RampProcess Unit F.ψ F.ψ 1 where
  evolve _ a b x := F.ψ (b-a) x
  continuous := F.ψ.continuous (by fun_prop) (by fun_prop)
  refl _ _ _ := by rw [sub_self,Flow.map_zero_apply]
  trans _ a b c x := by rw [← Flow.map_add]; congr 1; ring
  left := by intros; rfl
  right := by intros; rfl

private def ramps : RampFamily (fun _ : Parameter => F.ψ) 1 where
  ramp _ _ := process F
  continuous := F.ψ.continuous (by fun_prop) (by fun_prop)
  diagonal := by intros; rfl

private theorem projected_survivor {x : State b c} {w : Sphere N} {t : ℝ}
    (hs : B.project (x,w) ∈ staying F.ψ (B.liftSet F.K) (Icc 0 t)) : x ∈ staying F.φ F.K (Icc 0 t) := by
  intro u hu
  apply (project_mem B F.invariant _ w).mp
  simpa only [F.flow_project] using hs u hu

def system : CappedSystem Y where
  flow _ := F.ψ
  ramps := ramps F
  block := B.liftSet F.K
  compact := lift_compact B F.compact
  closed := @IsCompact.isClosed _ _ (hausdorff B) _ (lift_compact B F.compact)
  T := F.T
  time_nonneg := F.time_nonneg
  window := by
    intro _ _ _ a x hx
    apply isolates F
    intro t ht
    have he := hx (t+a) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    change F.ψ (t+a-a) x ∈ _ at he
    simpa only [add_sub_cancel_right] using he
  action _ := potential F
  descends := by
    intro _ y t ht hs
    rcases ht.eq_or_lt with rfl | ht
    · rw [Flow.map_zero_apply]
    obtain ⟨⟨x,w⟩,rfl⟩ := B.quotient.surjective y
    change F.a (F.ψ t (B.project (x,w))) ≤ F.a (B.project (x,w))
    rw [F.flow_project,F.observes,F.observes]
    exact (F.descends x t ht (projected_survivor F hs)).1

abbrev parameter : Parameter := (0,0)

theorem rest_iff (x : State b c) (w : Sphere N) (hx : x ∈ F.K) :
    Rest (system F) parameter (B.project (x,w)) ↔ critical F.f x := by
  constructor
  · intro hr
    have rest (t : ℝ) : F.ψ t (B.project (x,w)) = B.project (x,w) := hr t
    have hs : B.project (x,w) ∈ staying F.ψ (B.liftSet F.K) (Icc 0 1) := fun t _ =>
      (rest t).symm ▸ (project_mem B F.invariant x w).mpr hx
    apply (F.descends x 1 zero_lt_one (projected_survivor F hs)).2
    have h := congrArg F.a (rest 1)
    rwa [F.flow_project,F.observes,F.observes] at h
  · intro hc t
    change F.ψ t (B.project (x,w)) = _
    rw [F.flow_project,F.stationary x hx hc t]

theorem strict : Strict (system F) parameter := by
  intro y hy he
  obtain ⟨⟨x,w⟩,rfl⟩ := B.quotient.surjective y
  have hs := projected_survivor F hy
  have hx : x ∈ F.K := by simpa only [Flow.map_zero_apply] using hs 0 ⟨le_rfl,zero_le_one⟩
  apply (rest_iff F x w hx).mpr
  apply (F.descends x 1 zero_lt_one hs).2
  change F.a (F.ψ 1 (B.project (x,w))) = F.a (B.project (x,w)) at he
  rwa [F.flow_project,F.observes,F.observes] at he

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
