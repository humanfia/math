-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, AutonomousFiltration.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.OrderedFiltration
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.PhysicalOrbits

/-! Realize the marked filtration in the shared finite Borel presentation. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber

open Set Topology StoppedFlow OrbitExcision MarkedLevels
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open Submission.Lib.IsolatedRampIndex.FiniteIsolation
open scoped Classical

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y] {B : Presentation b c N Y}
  (F : Fiber B) {v : ℝ} (R : Representatives F.K F.f v)

abbrev core (x : State b c) := OrbitExcision.image (system F) parameter (B.liftSet (orbit x))

theorem value_eq {x y : State b c} (hy : y ∈ orbit x) : F.f y = F.f x := by
  obtain ⟨z,hz,rfl⟩ := hy
  exact F.action_invariant z hz x

theorem lift_rest {x : State b c} (hK : x ∈ F.K) (hc : critical F.f x) {z : Y}
    (hz : z ∈ B.liftSet (orbit x)) :
    z ∈ B.liftSet F.K ∧ Rest (system F) parameter z ∧ F.a z = F.f x := by
  obtain ⟨⟨y,w⟩,hy,rfl⟩ := hz
  obtain ⟨g,hg,rfl⟩ := hy.1
  have hy' := F.invariant g hg x hK
  exact ⟨(project_mem B F.invariant _ w).mpr hy',
    (rest_iff F _ w hy').mpr (critical_rotated F.f F.smooth F.action_invariant hc hg),
    (F.observes _ _).trans (F.action_invariant _ hg _)⟩

theorem lift_region {x : State b c} (hK : x ∈ F.K) (hc : critical F.f x) :
    B.liftSet (orbit x) ⊆ region (system F) parameter := by
  intro y hy
  obtain ⟨hk,hr,_⟩ := lift_rest F hK hc hy
  exact IndexChart.resting_mem _ _ _ (resting_interior _ _ hk hr) hr

theorem core_subset {x : State b c} (hK : x ∈ F.K) (hc : critical F.f x) :
    core F x ⊆ center (system F) parameter (F.f x) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hk,hr,he⟩ := lift_rest F hK hc hz
  exact ⟨⟨z.val,fun t _ => (hr t).symm ▸ hk⟩,rfl,hr,he⟩

theorem core_apart {x y : State b c} (h : x ∉ orbit y) : Disjoint (core F x) (core F y) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
  have eqn : z' = z := (IndexChart.chart_isOpenEmbedding _ _ _ (system F).time_nonneg).injective he
  subst z'
  obtain ⟨⟨u,w⟩,hw⟩ := B.quotient.surjective z.val
  have m (j : State b c) (hj : z.val ∈ B.liftSet (orbit j)) : u ∈ orbit j :=
    (project_mem B (orbit_invariant j) u w).mp (hw.symm ▸ hj)
  exact h (((orbit_congr (m x hz)).symm.trans (orbit_congr (m y hz'))) ▸ orbit_self x)

theorem physical_level (x : State b c) : B.criticalSublevel F.f x = {y | F.a y ≤ F.f x} := by
  ext z
  obtain ⟨⟨y,w⟩,rfl⟩ := B.quotient.surjective z
  have inv : Invariant {y | F.f y ≤ F.f x} := fun g hg z hz => (F.action_invariant g hg z).trans_le hz
  change B.project (y,w) ∈ B.liftSet {z | F.f z ≤ F.f x} ↔ F.a _ ≤ F.f x
  rw [project_mem B inv,F.observes]
  rfl

theorem groups {x : State b c} (hK : x ∈ F.K) (hc : critical F.f x) (n : ℕ) :
    Same (level (system F) parameter (F.f x)) (level (system F) parameter (F.f x) \ core F x)
      (B.criticalSublevel F.f x) (B.punctured F.f x) (n+1) := by
  let : T2Space Y := hausdorff B
  have h := chart_pair (system F) parameter (F.f x) (lift_compact B (orbit_compact x)) (lift_region F hK hc) n
  unfold Presentation.punctured
  rw [physical_level F]
  exact h

theorem center_union (u : ℝ) (hu : u ≤ v) : center (system F) parameter u =
    cores (R.all.filter (fun i => F.f i = u)) (core F) := by
  ext z
  constructor
  · rintro ⟨x,hx,hr,he⟩
    obtain ⟨⟨y,w⟩,hy⟩ := B.quotient.surjective x.val
    have hK : y ∈ F.K := (project_mem B F.invariant y w).mp (hy.symm ▸ carrier_mem (system F) parameter x)
    have hc := (rest_iff F y w hK).mp (hy.symm ▸ hr)
    have ha : F.f y = u := (F.observes y w).symm.trans ((congrArg F.a hy).trans he)
    obtain ⟨i,hi,hiy⟩ := R.covers y hK hc (ha.trans_le hu)
    have hyi := orbit_symm hiy
    have hB : x.val ∈ B.liftSet (orbit i) := hy ▸ (project_mem B (orbit_invariant i) y w).mpr hyi
    have hir := lift_region F (R.valid i hi).1 (R.valid i hi).2.1 hB
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,(value_eq F hiy).trans ha⟩,⟨⟨x.val,hir⟩,hB,hx⟩⟩
  · intro h
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp h
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    exact he ▸ core_subset F (R.valid i hi).1 (R.valid i hi).2.1 hz

include R

def orbits (clip : ∀ u ≤ v, Nonempty (Clip (system F) parameter u (center (system F) parameter u))) :
    Orbits (system F) parameter v (B.localExact F.f) (B.localRankAtMostOne F.f) where
  all := R.all
  value := F.f
  core := core F
  compact i hi := image_compact (system F) parameter (lift_compact B (orbit_compact i))
    (lift_region F (R.valid i hi).1 (R.valid i hi).2.1)
  apart i hi j hj he := core_apart F fun h => he (R.separate i hi j hj h)
  center_eq := center_union F R
  rest_value := by
    intro z hz hr he
    obtain ⟨⟨y,w⟩,rfl⟩ := B.quotient.surjective z
    have hy := (project_mem B F.invariant y w).mp hz
    have hc := (rest_iff F y w hy).mp hr
    change F.a _ ≤ v at he
    rw [F.observes] at he
    obtain ⟨i,hi,hh⟩ := R.covers y hy hc he
    exact ⟨i,hi,(value_eq F hh).trans (F.observes y w).symm⟩
  clip := clip
  groups i hi n := let h := groups F (R.valid i hi).1 (R.valid i hi).2.1 n
                   ⟨h.exactness,h.rank.mpr⟩

theorem filtration_of_clips {lo : Option ℝ} (hl : ∀ r, lo = some r → r ≤ v)
    (clip : ∀ u ≤ v, Nonempty (Clip (system F) parameter u (center (system F) parameter u))) :
    Nonempty (Filtration B F.f F.K F.ψ F.T F.a lo v) := by
  let : T2Space Y := hausdorff B
  let O := orbits F R clip
  let M := {i | i ∈ R.all ∧ inBand lo v (F.f i)}
  have hchain : Nonempty (Chain (B.localExact F.f) (B.localRankAtMostOne F.f)
      (stoppedSublevel F.ψ (B.liftSet F.K) F.T F.a lo) (level (system F) parameter v) M) := by
    cases lo with
    | none =>
      change Nonempty (Chain _ _ {indexPoint (system F) parameter} _ _)
      simpa [M,inBand,O,orbits] using from_exit O (strict F)
    | some r =>
      change Nonempty (Chain _ _ (level (system F) parameter r) _ _)
      simpa [M,inBand,O,orbits] using from_level O (strict F) (hl r rfl)
  obtain ⟨G⟩ := hchain
  refine ⟨⟨G.length,G.stage,G.mono,G.first,G.last,G.mark,?_,?_,?_,?_⟩⟩
  · intro j hj x he
    obtain ⟨hx,hb⟩ := G.eligible j hj x he
    exact ⟨(R.valid x hx).1,(R.valid x hx).2.1,hb⟩
  · intro x hx hc hb
    obtain ⟨i,hi,hix⟩ := R.covers x hx hc hb.2
    obtain ⟨j,hj,he⟩ := G.covers i ⟨hi,(value_eq F hix).symm ▸ hb⟩
    refine ⟨⟨j,hj⟩,⟨i,he,hix⟩,?_⟩
    rintro k ⟨y,hy,hyx⟩
    have hiy : y ∈ orbit i := (orbit_congr hix).symm ▸ hyx
    have eqn := R.separate y (G.eligible _ k.isLt y hy).1 i hi hiy
    exact Fin.ext (G.unique _ k.isLt _ hj i (eqn ▸ hy) he)
  · intro j hj n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (G.valid j hj n).1
  · intro j hj n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (G.valid j hj n).2

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
