import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Rims
import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.MorseProjection

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff

noncomputable section

/-- Which closed half-line lies on the surface side of a boundary graph. -/
def side (up : Bool) (h y : ℝ) : Prop := if up then h ≤ y else y ≤ h

structure GraphAt (K R : Set Plane) (p : Plane) where
  graph : ℝ → ℝ
  smooth : ContDiff ℝ ∞ graph
  value : graph p.1 = p.2
  up : Bool
  germ : ∀ᶠ w in 𝓝 p, (w ∈ K ↔ side up (graph w.1) w.2) ∧ (w ∈ R ↔ w.2 = graph w.1)

theorem scalar_inverse_germ {f : ℝ → ℝ} (sf : ContDiff ℝ ∞ f) {t : ℝ} (nt : deriv f t ≠ 0) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ L ∘ f =ᶠ[𝓝 t] id ∧ f ∘ L =ᶠ[𝓝 (f t)] id := by
  have sd := sf.contDiffAt (x := t) |>.hasStrictDerivAt_deriv (by decide)
  have eq := sd.eventually_left_inverse nt
  have ne := (isOpen_ne_fun (sf.continuous_deriv (by decide)) continuous_const).mem_nhds nt
  obtain ⟨a,ha,he⟩ := nhds_basis_closedBall.mem_iff.mp (eq.and ne)
  obtain ⟨L,sL,left⟩ := Lib.MarkedSuperlevels.compact_left_inverse sf (isCompact_closedBall t a)
    (fun u hu v hv h => ((he hu).1).symm.trans ((congrArg _ h).trans (he hv).1))
    (fun x hx => by
      rw [(sf.differentiable (by decide) x).hasDerivAt.hasFDerivAt.fderiv]
      exact fun u v h => mul_right_cancel₀ (he hx).2 (show u*_ = v*_ from h))
  have le : L ∘ f =ᶠ[𝓝 t] id := Filter.mem_of_superset (closedBall_mem_nhds t ha) left
  refine ⟨L,sL,le,?_⟩
  rw [← sd.map_nhds_eq nt]
  exact le.mono fun _ h => congrArg f h

private theorem ordered_germ {F : Plane → ℝ} (sF : ContDiff ℝ ∞ F) {p : Plane}
    (ny : fderiv ℝ F p (0,1) ≠ 0) {g : ℝ → ℝ} (cg : Continuous g) (vg : g p.1 = p.2)
    (root : ∀ᶠ x in 𝓝 p.1, F (x,g x) = 0) :
    ∃ up : Bool, ∀ᶠ w in 𝓝 p, (0 ≤ F w ↔ side up (g w.1) w.2) ∧
      (F w = 0 ↔ w.2 = g w.1) := by
  let Y (w : Plane) := fderiv ℝ F w (0,1)
  have cY : Continuous Y := (sF.continuous_fderiv (by decide)).clm_apply continuous_const
  have nz : ∀ᶠ w in 𝓝 p, if 0 < Y p then 0 < Y w else Y w < 0 := by
    by_cases h : 0 < Y p
    · simp only [ite_eq_left h]; exact (isOpen_lt continuous_const cY).mem_nhds h
    · simp only [ite_eq_right h]; exact (isOpen_lt cY continuous_const).mem_nhds (lt_of_le_of_ne (le_of_not_gt h) ny)
  obtain ⟨U,hU,W,hW,ok⟩ := mem_nhds_prod_iff.mp nz
  obtain ⟨a,ha,aw⟩ := Metric.mem_nhds_iff.mp hW
  let J := ball p.2 a
  have nc : J ∈ 𝓝 p.2 := ball_mem_nhds _ ha
  have ev : ∀ᶠ w : Plane in 𝓝 p, w.1 ∈ U ∧ w.2 ∈ J ∧ g w.1 ∈ J ∧ F (w.1,g w.1) = 0 := by
    have cg' : Tendsto (g ∘ Prod.fst : Plane → ℝ) (𝓝 p) (𝓝 p.2) := vg ▸ (cg.comp continuous_fst).continuousAt
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU,
      continuous_snd.continuousAt.preimage_mem_nhds nc,cg'.eventually nc,
      (continuous_fst.continuousAt (x := p)).eventually root] with w a b c d
    exact ⟨a,b,c,d⟩
  have der (x y : ℝ) : deriv (fun s => F (x,s)) y = Y (x,y) :=
    (((sF.differentiable (by decide) (x,y)).hasFDerivAt).comp_hasDerivAt y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv
  have con (x : ℝ) : Continuous (fun s => F (x,s)) := sF.continuous.comp (continuous_const.prodMk continuous_id)
  by_cases h : 0 < Y p
  · refine ⟨true,?_⟩
    filter_upwards [ev] with w ⟨hu,hy,hg,hr⟩
    have mono := strictMonoOn_of_deriv_pos (convex_ball p.2 a) (con w.1).continuousOn (fun y hj => by
      rw [der]; simpa [h] using ok (mk_mem_prod hu (aw (interior_subset hj))))
    exact ⟨hr ▸ mono.le_iff_le hg hy,hr ▸ ⟨fun he => mono.injOn hy hg he,fun he => congrArg (fun s => F (w.1,s)) he⟩⟩
  · refine ⟨false,?_⟩
    filter_upwards [ev] with w ⟨hu,hy,hg,hr⟩
    have mono := strictAntiOn_of_deriv_neg (convex_ball p.2 a) (con w.1).continuousOn (fun y hj => by
      rw [der]; simpa [h] using ok (mk_mem_prod hu (aw (interior_subset hj))))
    exact ⟨hr ▸ mono.le_iff_ge hg hy,hr ▸ ⟨fun he => mono.injOn hy hg he,fun he => congrArg (fun s => F (w.1,s)) he⟩⟩

theorem graph_of_clock {K R : Set Plane} {r : ℝ → Plane} {t : ℝ}
    (df : DefiningAt K R (r t)) (sr : ContDiff ℝ ∞ r) (onR : ∀ s, r s ∈ R)
    (nz : deriv (Prod.fst ∘ r) t ≠ 0) :
    ∃ G : GraphAt K R (r t), G.graph ∘ (Prod.fst ∘ r) =ᶠ[𝓝 t] Prod.snd ∘ r := by
  let X := Prod.fst ∘ r
  let Y := Prod.snd ∘ r
  obtain ⟨L,sL,left,right⟩ := scalar_inverse_germ sr.fst nz
  let g := Y ∘ L
  have gv : g (X t) = Y t := congrArg Y left.self_of_nhds
  have sg : ContDiff ℝ ∞ g := sr.snd.comp sL
  obtain ⟨F,sF,_,nF,germ⟩ := df
  have fr : (F ∘ r) =ᶠ[𝓝 t] fun _ => 0 :=
    (sr.continuous.continuousAt (x := t) |>.eventually germ).mono fun u h => h.2.mp (onR u)
  have root : ∀ᶠ x in 𝓝 (X t), F (x,g x) = 0 := by
    have sl : Tendsto L (𝓝 (X t)) (𝓝 t) := by
      have h : Tendsto L (𝓝 (X t)) (𝓝 (L (X t))) := sL.continuous.continuousAt
      rwa [show L (X t) = t from left.self_of_nhds] at h
    filter_upwards [right,sl.eventually fr] with x h e
    change X (L x) = x at h
    change F (r (L x)) = 0 at e
    convert e using 2
    exact Prod.ext h.symm rfl
  let H := fderiv ℝ F (r t)
  let v := fderiv ℝ r t 1
  have d := (sr.differentiable (by decide) t).hasFDerivAt
  have hn : v.1 ≠ 0 := fun h => nz (d.fst.hasDerivAt.deriv.trans h)
  have hv : H v = 0 := ((sF.differentiable (by decide) (r t)).hasFDerivAt.comp_hasDerivAt t d.hasDerivAt).deriv.symm.trans
    (fr.deriv_eq.trans (deriv_const _ _))
  have ny : H (0,1) ≠ 0 := by
    intro n
    have lin : v = v.1 • ((1,0) : Plane) + v.2 • ((0,1) : Plane) := by ext <;> simp
    rw [lin,map_add,map_smul,map_smul,n,smul_zero,add_zero,smul_eq_mul] at hv
    apply nF
    apply Lib.MorseDisks.partials_zero.mp
    exact Prod.ext ((mul_eq_zero.mp hv).resolve_left hn) n
  obtain ⟨b,hb⟩ := ordered_germ sF ny sg.continuous gv root
  refine ⟨⟨g,sg,gv,b,?_⟩,left.mono fun _ h => congrArg Y h⟩
  filter_upwards [germ,hb] with w hg h
  exact ⟨hg.1.trans h.1,hg.2.trans h.2⟩

theorem DefiningAt.swap {K R : Set Plane} {p : Plane} (hp : DefiningAt K R p) :
    DefiningAt (Prod.swap ⁻¹' K) (Prod.swap ⁻¹' R) p.swap := by
  obtain ⟨F,sF,z,reg,germ⟩ := hp
  have s : ContDiff ℝ ∞ (Prod.swap : Plane → Plane) := contDiff_snd.prodMk contDiff_fst
  have ts : Tendsto (Prod.swap : Plane → Plane) (𝓝 p.swap) (𝓝 p) := s.continuous.continuousAt (x := p.swap)
  refine ⟨F ∘ Prod.swap,sF.comp s,z,?_,ts.eventually germ⟩
  intro h
  have dd := fderiv_comp p ((sF.comp s).differentiable (by decide) p.swap) (s.differentiable (by decide) p)
  change fderiv ℝ F p = _ at dd
  exact reg (by simpa [h] using dd)

theorem graph_of_turn {K R : Set Plane} {r : ℝ → Plane} {t : ℝ}
    (df : DefiningAt K R (r t)) (sr : ContDiff ℝ ∞ r) (onR : ∀ s, r s ∈ R)
    (rr : Injective (fderiv ℝ r t)) (dx : deriv (Prod.fst ∘ r) t = 0)
    (ddx : deriv (deriv (Prod.fst ∘ r)) t ≠ 0) :
    ∃ G : GraphAt (Prod.swap ⁻¹' K) (Prod.swap ⁻¹' R) (r t).swap,
      deriv G.graph (r t).2 = 0 ∧ deriv (deriv G.graph) (r t).2 ≠ 0 := by
  let X := Prod.fst ∘ r
  let Y := Prod.snd ∘ r
  have d := (sr.differentiable (by decide) t).hasFDerivAt
  have ny : deriv Y t ≠ 0 := by
    intro h
    have z : fderiv ℝ r t 1 = 0 := Prod.ext (d.fst.hasDerivAt.deriv.symm.trans dx) (d.snd.hasDerivAt.deriv.symm.trans h)
    exact one_ne_zero (rr (z.trans (map_zero _).symm))
  obtain ⟨G,eq⟩ := graph_of_clock (r := Prod.swap ∘ r) df.swap (sr.snd.prodMk sr.fst) onR ny
  have fun_eq : G.graph ∘ Y =ᶠ[𝓝 t] X := eq
  have dY := sr.snd.differentiable (by decide)
  have dG := G.smooth.differentiable (by decide)
  have jet (u : ℝ) : deriv (G.graph ∘ Y) u = deriv G.graph (Y u)*deriv Y u :=
    ((dG _).hasDerivAt.comp u (dY _).hasDerivAt).deriv
  have d0 : deriv G.graph (Y t) = 0 :=
    (mul_eq_zero.mp ((jet t).symm.trans (fun_eq.deriv_eq.trans dx))).resolve_right ny
  refine ⟨G,d0,?_⟩
  intro hh
  have de : (fun u => deriv G.graph (Y u)*deriv Y u) =ᶠ[𝓝 t] deriv X := by
    filter_upwards [fun_eq.deriv] with u hu using (jet u).symm.trans hu
  have g2 := (contDiff_infty_iff_deriv.mp G.smooth).2.differentiable (by decide)
  have y2 := (contDiff_infty_iff_deriv.mp sr.snd).2.differentiable (by decide)
  have du := (((g2 _).hasDerivAt.comp t (dY _).hasDerivAt).mul (y2 _).hasDerivAt).deriv
  apply ddx
  rw [← de.deriv_eq]
  change deriv (deriv G.graph) (Y t) = 0 at hh
  exact du.trans (by change deriv (deriv G.graph) (Y t)*deriv Y t*deriv Y t + deriv G.graph (Y t)*deriv (deriv Y) t = 0; rw [hh,d0]; ring)

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
