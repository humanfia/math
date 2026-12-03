import Submission.Obl.hs304_cw_universal_cover_exists.PathCover
import Submission.Obl.hs304_finite_cw_no_edges_loops.PathReplace
import Submission.Obl.hs304_finite_cw_no_edges_loops.LoopsAtPoint

/-! # Canonical lifts and simple connectivity of the path-class covering -/

open Set Topology unitInterval
open scoped Submission.Obl.hs304_cw_universal_cover_exists.PathCover

namespace Submission.Obl.hs304_cw_universal_cover_exists

open Submission.Obl.hs304_finite_cw_no_edges_loops

universe u

noncomputable section

local instance : LocallyPathConnectedSpace I :=
  (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace

variable {X : Type u} [TopologicalSpace X]

namespace PathCover

variable {a : X}

theorem ext_cast (v w : PathCover a) (h : v.point = w.point)
    (hc : v.pathClass = w.pathClass.cast rfl h) : v = w := by
  cases v
  cases w
  dsimp at h hc
  cases h
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl] at hc
  cases hc
  rfl

/-- The initial segment of a path, retaining its original source. -/
def initialSegment {x y : X} (γ : Path x y) (t : I) : Path x (γ t) :=
  (sub γ 0 t).cast γ.source.symm rfl

theorem initialSegment_trans {x y : X} (γ : Path x y) (s t : I) :
    ((initialSegment γ s).trans (sub γ s t)).Homotopic (initialSegment γ t) := by
  simpa only [initialSegment, Path.cast_trans, Path.cast_rfl_rfl] using
    (sub_trans_homotopic γ 0 s t).pathCast γ.source.symm rfl

/-- Extend a point of the path-class space by the initial segments of a path. -/
def lift {y : X} (v : PathCover a) (γ : Path v.point y) (t : I) : PathCover a :=
  ⟨γ t, v.pathClass.trans (.mk (initialSegment γ t))⟩

theorem continuous_lift {y : X} (v : PathCover a) (γ : Path v.point y) :
    Continuous (lift v γ) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply (nhds_basis (lift v γ t)).tendsto_right_iff.mpr
  intro U ⟨hUo, htU⟩
  let J := pathComponentIn (γ ⁻¹' U) t
  have htJ : t ∈ J := mem_pathComponentIn_self htU
  have hJo : IsOpen J := (hUo.preimage γ.continuous).pathComponentIn t
  apply Filter.mem_of_superset (hJo.mem_nhds htJ)
  intro s hs
  obtain ⟨δ, hδ⟩ := hs
  have hδsub : (δ.map γ.continuous).Homotopic (sub γ t s) :=
    (unitInterval_path_homotopic δ (seg t s)).map ⟨γ, γ.continuous⟩
  refine ⟨δ.map γ.continuous, hδ, ?_⟩
  change v.pathClass.trans (.mk (initialSegment γ s)) =
    (v.pathClass.trans (.mk (initialSegment γ t))).trans (.mk (δ.map γ.continuous))
  rw [Path.Homotopic.Quotient.trans_assoc]
  congr 1
  rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  exact ((Path.Homotopic.refl _).hcomp hδsub).trans (initialSegment_trans γ t s) |>.symm

theorem lift_zero {y : X} (v : PathCover a) (γ : Path v.point y) :
    lift v γ 0 = v := by
  apply ext_cast _ _ γ.source
  change v.pathClass.trans (.mk (initialSegment γ 0)) = v.pathClass.cast rfl γ.source
  have hp : initialSegment γ 0 = (Path.refl v.point).cast rfl γ.source := by
    ext t
    dsimp [initialSegment, sub, seg]
    simp
  rw [hp, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_refl]
  induction v.pathClass using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_cast,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.eq]
    have hh := (Path.Homotopic.trans_refl p).pathCast rfl γ.source
    simpa only [Path.cast_trans, Path.cast_rfl_rfl] using hh

theorem lift_one {y : X} (v : PathCover a) (γ : Path v.point y) :
    lift v γ 1 = ⟨y, v.pathClass.trans (.mk γ)⟩ := by
  apply ext_cast _ _ γ.target
  change v.pathClass.trans (.mk (initialSegment γ 1)) =
    (v.pathClass.trans (.mk γ)).cast rfl γ.target
  have hp : (initialSegment γ 1).cast rfl γ.target.symm = γ := sub_zero_one γ
  have hp' : initialSegment γ 1 = γ.cast rfl γ.target := by
    ext t
    exact congrArg (fun p : Path v.point y => p t) hp
  rw [hp']
  induction v.pathClass using Path.Homotopic.Quotient.ind with
  | mk p =>
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_cast,
      Path.cast_trans, Path.cast_rfl_rfl]

/-- The canonical lifted path. -/
def liftPath {y : X} (v : PathCover a) (γ : Path v.point y) :
    Path v ⟨y, v.pathClass.trans (.mk γ)⟩ where
  toFun := lift v γ
  continuous_toFun := continuous_lift v γ
  source' := lift_zero v γ
  target' := lift_one v γ

scoped instance (a : X) : PathConnectedSpace (PathCover a) where
  nonempty := ⟨basepoint a⟩
  joined v w := by
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective
      (v.pathClass.symm.trans w.pathClass)
    have he : v.pathClass.trans (.mk p) = w.pathClass := by
      rw [hp, ← Path.Homotopic.Quotient.trans_assoc]
      simp
    exact ⟨(liftPath v p).cast rfl (by cases w; simp_all)⟩

/-- The homotopy class of the projected path records its two endpoint classes. -/
theorem endpoint_class (cov : IsCoveringMap (point : PathCover a → X))
    {v w : PathCover a} (γ : Path v w) :
    v.pathClass.trans (.mk (γ.map continuous_point)) = w.pathClass := by
  let β := γ.map continuous_point
  have he : (fun t => γ t) = lift v β :=
    cov.eq_of_comp_eq γ.continuous (continuous_lift v β) rfl 0
      (γ.source.trans (lift_zero v β).symm)
  have h := congrFun he 1
  rw [γ.target, lift_one] at h
  cases w with
  | mk y d =>
    exact (PathCover.mk.inj h).2 |> eq_of_heq |>.symm

/-- The path-class covering is simply connected. -/
theorem simplyConnectedSpace (cov : IsCoveringMap (point : PathCover a → X)) :
    SimplyConnectedSpace (PathCover a) := by
  apply simplyConnected_of_loops_at (basepoint a)
  intro γ
  apply Path.Homotopic.Quotient.eq.mp
  apply cov.injective_path_homotopic_map
  have he := endpoint_class cov γ
  change Path.Homotopic.Quotient.mk (γ.map continuous_point) = .refl a
  simpa only [basepoint, Path.Homotopic.Quotient.refl_trans] using he

end PathCover

end

end Submission.Obl.hs304_cw_universal_cover_exists
