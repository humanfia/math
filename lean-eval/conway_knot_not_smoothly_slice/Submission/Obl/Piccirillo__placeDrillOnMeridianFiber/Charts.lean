import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Motion
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Filter Topology Function Metric
open LeanEval.KnotTheory Lib.KnotTrace
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped ContDiff

noncomputable section

/-- A common chart neighborhood for a compact family of disks, each centered
at the origin with horizontally invertible derivative there. -/
theorem uniform_charts (H : ℝ → Plane → R3) (sm : ContDiff ℝ ∞ (uncurry H))
    (center : ∀ s ∈ Icc (0:ℝ) 1, H s 0 = 0)
    (reg : ∀ s ∈ Icc (0:ℝ) 1, Injective (fderiv ℝ (xy ∘ H s) 0)) :
    ∃ V, IsOpen V ∧ (0 : Plane) ∈ V ∧ ∀ s ∈ Icc (0:ℝ) 1,
      InjOn (xy ∘ H s) V ∧ ∀ v ∈ V, RegularAt (xy ∘ H s) v ∧ H s v ∈ closedBall 0 2 := by
  let f (z : ℝ × Plane) := xy (H z.1 z.2)
  have sf : ContDiff ℝ ∞ f := xy.contDiff.comp sm
  let T (z : ℝ × Plane) := (z.1,f z)
  have st : ContDiff ℝ ∞ T := contDiff_fst.prodMk sf
  let K := Icc (0:ℝ) 1 ×ˢ ({0} : Set Plane)
  have hi : InjOn T K := by
    rintro ⟨s,v⟩ ⟨_,rfl⟩ ⟨s',v'⟩ ⟨_,rfl⟩ e
    have ee : s = s' := congrArg Prod.fst e
    exact Prod.ext ee rfl
  have dt (s : ℝ) (hs : s ∈ Icc 0 1) : Injective (fderiv ℝ T (s,0)) := by
    have d := (sf.differentiable (by decide) (s,0)).hasFDerivAt
    have dv := d.comp (0 : Plane) (hasFDerivAt_prodMk_right s 0)
    have eq : fderiv ℝ (xy ∘ H s) 0 = _ := dv.fderiv
    have inj := reg s hs
    rw [eq] at inj
    rw [show fderiv ℝ T (s,0) = _ from (hasFDerivAt_fst.prodMk d).fderiv]
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,v⟩ he
    change (a, fderiv ℝ f (s,0) (a,v)) = (0,0) at he
    obtain ⟨rfl,hv⟩ := Prod.mk.inj he
    exact Prod.ext rfl (inj (hv.trans (map_zero _).symm))
  obtain ⟨W,hW,kW,iw⟩ := hi.exists_isOpen_superset (isCompact_Icc.prod isCompact_singleton)
    (fun _ _ => st.continuous.continuousAt) (by
      rintro ⟨s,v⟩ ⟨hs,rfl⟩
      obtain ⟨g,_,hg⟩ := Lib.TraceGluing.local_left_inverse st.contDiffAt (dt s hs)
      exact ⟨{z | g (T z) = z},hg,(show LeftInvOn g T _ from fun _ h => h).injOn⟩)
  let D (z : ℝ × Plane) := fderiv ℝ (xy ∘ H z.1) z.2
  have dcont : ContDiff ℝ ∞ D :=
    ContDiff.fderiv (f := fun z v => xy (H z.1 v)) (g := Prod.snd)
      (sf.comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by decide)
  have op : IsOpen ((W ∩ {z | Injective (D z)}) ∩ (uncurry H) ⁻¹' ball 0 2) :=
    (hW.inter (ContinuousLinearMap.isOpen_injective.preimage dcont.continuous)).inter
      (isOpen_ball.preimage sm.continuous)
  have inside : K ⊆ (W ∩ {z | Injective (D z)}) ∩ (uncurry H) ⁻¹' ball 0 2 := by
    rintro ⟨s,v⟩ ⟨hs,rfl⟩
    exact (show (s,(0:Plane)) ∈ ((W ∩ {z | Injective (D z)}) ∩ (uncurry H) ⁻¹' ball 0 2) from
      ⟨⟨kW ⟨hs,rfl⟩,reg s hs⟩,by change H s 0 ∈ ball 0 2; rw [center s hs]; exact mem_ball_self (by norm_num)⟩)
  obtain ⟨_,V,_,hV,hu,hv,sub⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton op inside
  refine ⟨V,hV,hv rfl,fun s hs => ⟨?_,fun v h => ?_⟩⟩
  · intro v h v' h' eq
    have he : T (s,v) = T (s,v') := Prod.ext rfl eq
    exact congrArg Prod.snd (iw (sub ⟨hu hs,h⟩).1.1 (sub ⟨hu hs,h'⟩).1.1 he)
  · have atv := sub (show (s,v) ∈ _ ×ˢ V from ⟨hu hs,h⟩)
    exact ⟨⟨(sf.comp (contDiff_const.prodMk contDiff_id)).contDiffAt,atv.1.2⟩,ball_subset_closedBall atv.2⟩

/-- Restrict a horizontal chart to the unit parameter disk after scaling. -/
theorem scaled_chart (f : Plane → R3) {U : Set Plane} (hU : IsOpen U)
    (hi : InjOn (xy ∘ f) U) (hr : ∀ v ∈ U, RegularAt (xy ∘ f) v)
    {r : ℝ} (hpos : 0 < r) (hsub : MapsTo (fun v : Plane => r • v) disk2 U) :
    ∃ V, IsOpen V ∧ disk2 ⊆ V ∧
      InjOn (xy ∘ fun v : Plane => f (r • v)) V ∧
      ∀ v ∈ V, RegularAt (xy ∘ fun v : Plane => f (r • v)) v := by
  let m := r • ContinuousLinearMap.id ℝ Plane
  have inj : Injective m := (smul_right_injective _ hpos.ne')
  exact ⟨m ⁻¹' U,hU.preimage m.continuous,hsub,hi.comp inj.injOn (mapsTo_preimage m U),
    fun v hv => (hr _ hv).comp ⟨m.contDiff.contDiffAt,by rw [m.fderiv]; exact inj⟩⟩

end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
