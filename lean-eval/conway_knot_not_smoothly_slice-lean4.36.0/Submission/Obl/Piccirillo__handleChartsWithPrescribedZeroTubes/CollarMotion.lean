import Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes.GermMotion
import Submission.Lib.TubeGerms
import Submission.Lib.MarkedSuperlevels.Extension
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.PantsBlock (Tube)
open Submission.Lib.TubeGerms
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__compressZeroFramingInCollar (attach_unit)
open scoped ContDiff Topology

noncomputable section
private abbrev Params := Plane × Plane
private abbrev coreSet : Set Params := circle1 ×ˢ {0}

private theorem smooth_family {K : Set R3} {v s : Tube} (P : GermPath K v s) :
    ∃ H : ℝ → Params → FourSpace, ContDiff ℝ ∞ (uncurry H) ∧
      (∀ t p, (H t p).2 = (H 0 p).2) ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ coreSet,
      H t =ᶠ[𝓝 p] attach (P.H t) := by
  let A (p : ℝ × Params) := attach (P.H p.1) p.2
  let U := Ioo (-1:ℝ) 2 ×ˢ collar P.width
  have oc : IsOpen (collar P.width) := by
    change IsOpen ({p : Params | 1 / 2 < radius p.1} ∩
      ({p : Params | radius p.1 < 2} ∩ {p : Params | radius p.2 < P.width}))
    exact (isOpen_lt continuous_const (radius_cont.comp continuous_fst)).inter
      ((isOpen_lt (radius_cont.comp continuous_fst) continuous_const).inter
        (isOpen_lt (radius_cont.comp continuous_snd) continuous_const))
  have sub : Icc (0:ℝ) 1 ×ˢ coreSet ⊆ U := by
    rintro ⟨t,u,w⟩ ⟨ht,hu,hz⟩
    change w = 0 at hz
    change t ∈ Ioo (-1:ℝ) 2 ∧ 1/2 < radius u ∧ radius u < 2 ∧ radius w < P.width
    rw [mem_circle.mp hu,hz,radius_zero]
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by norm_num,by norm_num,P.positive⟩
  obtain ⟨B,sB,_,_,eB⟩ := Submission.Lib.MarkedSuperlevels.compact_germ_extension
    (f := A) (isCompact_Icc.prod (circle_compact.prod isCompact_singleton)) (isOpen_Ioo.prod oc) sub P.smooth
  let H (t : ℝ) (p : Params) : FourSpace := ((B (t,p)).1,(B (0,p)).2)
  refine ⟨H,sB.fst.prodMk ((sB.comp (contDiff_const.prodMk contDiff_snd)).snd),fun _ _ => rfl,?_⟩
  intro t ht p hp
  have sl (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (fun q => B (t,q)) =ᶠ[𝓝 p] fun q => A (t,q) :=
    (eB (t,p) ⟨ht,hp⟩).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  filter_upwards [sl t ht,sl 0 (by simp)] with y et ez
  change ((B (t,y)).1,(B (0,y)).2) = attach (P.H t) y
  rw [et,ez]
  rfl

private theorem small_solid {V : Set Params} (oV : IsOpen V) (kv : coreSet ⊆ V) :
    ∃ r > 0, solid r ⊆ V := by
  obtain ⟨U,W,_,ow,cU,zw,sub⟩ := generalized_tube_lemma circle_compact isCompact_singleton oV kv
  obtain ⟨r,rp,ball⟩ := Metric.mem_nhds_iff.mp (ow.mem_nhds (zw (mem_singleton (0:Plane))))
  refine ⟨r,rp,fun ⟨u,w⟩ hp => sub (Set.mk_mem_prod (cU hp.1) (ball ?_))⟩
  rw [Metric.mem_ball,dist_zero_right]
  exact (Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.norm_le_radius w).trans_lt hp.2

/-- Flatten the height parameter in a smooth height-preserving change of
coordinates, so that its height-zero slice acts on an entire floor collar. -/
private theorem extend_height {W : Set R3} (d : FourSpace ≃ₜ FourSpace)
    (sd : ContDiff ℝ ∞ d) (si : ContDiff ℝ ∞ d.symm)
    (hh : ∀ x, (d x).2 = x.2) (fix : EqOn d id (W ×ˢ Ioi (-2:ℝ))ᶜ) :
    ∃ e : FourSpace ≃ₜ FourSpace, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, (e x).2 = x.2) ∧ EqOn e id (W ×ˢ Ioi (-2:ℝ))ᶜ ∧
      ∀ x : R3, ∀ h ∈ Icc (-1:ℝ) 0, e (x,h) = ((d (x,0)).1,h) := by
  obtain ⟨χ,sχ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_Ioi (a := (-2:ℝ))) (isClosed_Icc (a := (-1:ℝ)) (b := 0))
    (show Icc (-1:ℝ) 0 ⊆ Ioi (-2:ℝ) from fun _ hx => lt_of_lt_of_le (show (-2:ℝ) < -1 by norm_num) hx.1)
  let time (h : ℝ) := -2 + 2*χ h
  have st : ContDiff ℝ ∞ time := contDiff_const.add (contDiff_const.mul sχ)
  let run (f : FourSpace → FourSpace) (p : FourSpace) : FourSpace :=
    ((f (p.1,time p.2)).1,p.2)
  have sr {f : FourSpace → FourSpace} (sf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (run f) :=
    (sf.comp (contDiff_fst.prodMk (st.comp contDiff_snd))).fst.prodMk contDiff_snd
  have ih (p : FourSpace) : (d.symm p).2 = p.2 := (hh (d.symm p)).symm.trans
    (congrArg Prod.snd (d.apply_symm_apply p))
  have pair {f : FourSpace → FourSpace} (h : ∀ p, (f p).2 = p.2) (x : R3) (t : ℝ) :
      ((f (x,t)).1,t) = f (x,t) := Prod.ext rfl (h (x,t)).symm
  let e : FourSpace ≃ₜ FourSpace := {
    toFun := run d
    invFun := run d.symm
    left_inv := by rintro ⟨x,h⟩; simp [run,pair hh]
    right_inv := by rintro ⟨x,h⟩; simp [run,pair ih]
    continuous_toFun := (sr sd).continuous
    continuous_invFun := (sr si).continuous }
  refine ⟨e,sr sd,sr si,fun _ => rfl,?_,?_⟩
  · rintro ⟨x,h⟩ hp
    have he : (x,time h) ∉ W ×ˢ Ioi (-2:ℝ) := by
      rintro ⟨hx,ht⟩
      have hd : h ∉ Ioi (-2:ℝ) := fun h' => hp ⟨hx,h'⟩
      have z : χ h = 0 := notMem_support.mp (supp ▸ hd)
      simp [time,z] at ht
    change ((d (x,time h)).1,h) = (x,h)
    rw [fix he]
    rfl
  · intro x h ht
    change ((d (x,time h)).1,h) = _
    rw [show time h = 0 by simp [time,(one h).mp ht]]

/-- Extend a smooth path of embedded regular tube germs over all attaching
heights in an arbitrarily prescribed open neighborhood of the cores. -/
theorem collar_match_of_path {K W : Set R3} {v s : Tube}
    (P : GermPath K v s) (oW : IsOpen W) (kw : K ⊆ W) : Nonempty (CollarMatch W v s) := by
  obtain ⟨H,sH,ht,eq⟩ := smooth_family P
  have at_unit (τ : ℝ) (hτ : τ ∈ Icc (0:ℝ) 1) {u : Plane} (hu : u ∈ circle1) :
      H τ (u,0) = (P.H τ (u,0),0) := (eq τ hτ (u,0) ⟨hu,rfl⟩).self_of_nhds.trans (attach_unit _ hu _)
  have dim : Module.finrank ℝ Params = Module.finrank ℝ FourSpace := by
    norm_num [Params,Plane,FourSpace,R3,Module.finrank_prod,finrank_euclideanSpace_fin]
  obtain ⟨V,d,oV,kV,sd,si,fix,hh,agree⟩ := extend_germs H sH dim (K := coreSet)
    (circle_compact.prod isCompact_singleton) (oW.prod (isOpen_Ioi (a := (-2:ℝ))))
    (by
      rintro τ hτ ⟨u,w⟩ ⟨hu,rfl⟩
      rw [at_unit τ hτ hu]
      exact ⟨kw (P.core_in τ hτ hu),by norm_num⟩)
    (by
      rintro τ hτ ⟨u,w⟩ ⟨hu,rfl⟩ ⟨u',w'⟩ ⟨hu',rfl⟩ e
      rw [at_unit τ hτ hu,at_unit τ hτ hu'] at e
      exact Prod.ext (P.injective_core τ hτ hu hu' (congrArg Prod.fst e)) rfl)
    (by
      rintro τ hτ ⟨u,w⟩ ⟨hu,rfl⟩
      rw [(eq τ hτ (u,0) ⟨hu,rfl⟩).fderiv_eq]
      exact P.regular τ hτ u hu)
    (ContinuousLinearMap.snd ℝ R3 ℝ) ht
  let A := {p : Params | H 0 p = attach (P.H 0) p ∧ H 1 p = attach (P.H 1) p}
  have ka : coreSet ⊆ interior A := fun p hp => mem_interior_iff_mem_nhds.mpr
    ((eq 0 (by simp) p hp).and (eq 1 (by simp) p hp))
  obtain ⟨r,rp,hsub⟩ := small_solid (oV.inter isOpen_interior) (subset_inter kV ka)
  obtain ⟨e,se,sie,he,fe,run⟩ := extend_height d sd si hh fix
  refine ⟨⟨e,se,sie,he,fe,min r P.width,lt_min rp P.positive,?_⟩⟩
  rintro ⟨u,w⟩ ⟨hu,hw⟩ h hmem
  change radius w < min r P.width at hw
  obtain ⟨hr,hw'⟩ := lt_min_iff.mp hw
  have pm := hsub (show (u,w) ∈ solid r from ⟨hu,hr⟩)
  have ea : (u,w) ∈ A := interior_subset pm.2
  have m := agree _ pm.1
  rw [ea.1,ea.2,attach_unit _ hu,attach_unit _ hu,
    P.start (show (u,w) ∈ solid P.width from ⟨hu,hw'⟩),
    P.finish (show (u,w) ∈ solid P.width from ⟨hu,hw'⟩)] at m
  rw [run _ h hmem,m]

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
