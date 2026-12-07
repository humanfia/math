import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.ArcMotion
import Submission.Lib.RibbonSurface
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Set Function Filter Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff Manifold

noncomputable section

private abbrev I := Icc (0 : ℝ) 1
private abbrev mid : ℝ := 1/2

private def zoom (a t : ℝ) : ℝ := mid + a*(t-mid)

private theorem zoom_maps {a : ℝ} (ha : a ∈ I) : MapsTo (zoom a) I I := by
  rintro t ⟨h0,h1⟩
  obtain ⟨a0,a1⟩ := ha
  constructor <;> dsimp [zoom,mid] <;> nlinarith [mul_nonneg a0 h0, mul_nonneg a0 (sub_nonneg.mpr h1)]

private theorem zoom_deriv (a t : ℝ) : HasDerivAt (zoom a) a t := by
  delta zoom
  convert (((hasDerivAt_id t).sub_const mid).const_mul a).const_add mid using 1 <;> simp

/-- A single embedded regular interval can be put on a vertical line, in its
prescribed neighborhood, avoiding any finite list of abscissas. -/
theorem vertical_arc (f : ℝ → Plane) (sf : ContDiff ℝ ∞ f) (fi : InjOn f I)
    (fr : ∀ t ∈ I, Injective (fderiv ℝ f t)) (O : Set Plane) (ho : IsOpen O)
    (sub : MapsTo f I O) (Z : Set ℝ) (hZ : Z.Finite) :
    ∃ (e : Plane ≃ₘ[ℝ] Plane) (z : ℝ), EqOn e id Oᶜ ∧ z ∉ Z ∧ ∀ t ∈ I, (e (f t)).1 = z := by
  have hm : mid ∈ I := ⟨by norm_num, by norm_num⟩
  let c := f mid
  let v := fderiv ℝ f mid 1
  have vn : v ≠ 0 := fun he => one_ne_zero (fr mid hm (he.trans (map_zero _).symm))
  obtain ⟨b,hb⟩ : ∃ b : ℝ, b*v.1 + v.2 ≠ 0 := by
    by_cases h : v.2 = 0
    · refine ⟨1,?_⟩
      simpa [h] using (fun e => vn (Prod.ext e h) : v.1 ≠ 0)
    · exact ⟨0,by simpa using h⟩
  let L := b • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
  let h := L ∘ f
  have sh : ContDiff ℝ ∞ h := L.contDiff.comp sf
  have hreg : deriv h mid ≠ 0 := by
    rw [← fderiv_apply_one_eq_deriv, fderiv_comp mid L.differentiableAt (sf.differentiable (by decide) _), L.fderiv]
    exact hb
  let V := {t | deriv h t ≠ 0}
  have vo : IsOpen V := isOpen_ne_fun (sh.continuous_deriv (by decide)) continuous_const
  have hd := ((sh.differentiable (by decide)) mid).hasDerivAt
  obtain ⟨inv,_,hinv⟩ := Lib.TraceGluing.local_left_inverse sh.contDiffAt (by
    rw [hd.hasFDerivAt.fderiv]
    exact fun x y e => mul_right_cancel₀ hreg (show x*_ = y*_ from e))
  let W := {r | inv (h r) = r}
  have wn : W ∈ 𝓝 mid := hinv
  have wi : InjOn h W := (show LeftInvOn inv h W from fun _ hx => hx).injOn
  let G (s z u : ℝ) : Plane :=
    let p := f u
    ((1-s)*p.1 + s*z, p.2 + s*b*(p.1-c.1))
  have gcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      G p.2.1 p.1.2 (zoom p.1.1 p.2.2)) := by
    dsimp [G,zoom]
    fun_prop
  have near : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,c.1), ∀ st ∈ I ×ˢ I,
      G st.1 p.2 (zoom p.1 st.2) ∈ O := by
    apply (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro st _
    apply gcont.continuousAt.preimage_mem_nhds
    have he : (1-st.1)*c.1 + st.1*c.1 = c.1 := by ring
    change O ∈ 𝓝 (G st.1 c.1 (zoom 0 st.2))
    rw [show G st.1 c.1 (zoom 0 st.2) = c by
      simp only [zoom,zero_mul,add_zero,G]; change ((1-st.1)*c.1+st.1*c.1,c.2+_*(c.1-c.1))=c
      simp only [he,sub_self,mul_zero,add_zero]]
    exact ho.mem_nhds (sub hm)
  have into : ∀ᶠ p : ℝ × ℝ in 𝓝 (0,c.1), ∀ t ∈ I, zoom p.1 t ∈ W ∩ V := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have cz : Continuous (fun p : (ℝ × ℝ) × ℝ => zoom p.1.1 p.2) := by dsimp [zoom]; fun_prop
    apply cz.continuousAt.preimage_mem_nhds
    simpa [zoom] using inter_mem wn (vo.mem_nhds hreg)
  obtain ⟨U,hU,T,hT,ut⟩ := mem_nhds_prod_iff.mp (near.and into)
  have pick : ∃ a ∈ U, a ∈ Ioo (0 : ℝ) 1 := by
    have hUI := inter_mem hU (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
    obtain ⟨a,⟨ha,ha1⟩,ha0⟩ := mem_closure_iff_nhds.mp
      (show (0:ℝ) ∈ closure (Ioi (0:ℝ)) by simp) _ hUI
    exact ⟨a,ha,ha0,ha1⟩
  obtain ⟨a,ha,a0,a1⟩ := pick
  obtain ⟨z,hz,zn⟩ : ∃ z ∈ T, z ∉ Z := by
    by_contra! H
    exact (infinite_of_mem_nhds _ hT) (hZ.subset H)
  obtain ⟨Gin,zin⟩ := ut (mk_mem_prod ha hz)
  let k (s : ℝ) := 1-s+s*a
  have kI (s : ℝ) (hs : s ∈ I) : 0 < k s ∧ k s ≤ 1 := by
    obtain ⟨hs0,hs1⟩ := hs
    dsimp [k]
    rcases eq_or_lt_of_le hs0 with h | h
    · simp [← h]
    · constructor <;> nlinarith [mul_pos h a0, mul_nonneg hs0 (sub_nonneg.mpr a1.le)]
  let H (s t : ℝ) := f (zoom (k s) t)
  have sH : ContDiff ℝ ∞ (uncurry H) := by dsimp [H,k,zoom,uncurry]; fun_prop
  obtain ⟨d,df,de⟩ := move_compact isCompact_Icc ho H sH
    (fun s hs => sub.comp (zoom_maps ⟨(kI s hs).1.le,(kI s hs).2⟩))
    (fun s hs => fi.comp (fun x _ y _ eq => by
      dsimp only [zoom] at eq
      exact sub_left_injective (mul_left_cancel₀ (kI s hs).1.ne' (add_left_cancel eq)))
      (zoom_maps ⟨(kI s hs).1.le,(kI s hs).2⟩))
    (fun s hs t ht => by
      change Injective (fderiv ℝ (f ∘ zoom (k s)) t)
      rw [fderiv_comp t (sf.differentiable (by decide) _) (zoom_deriv _ _).differentiableAt]
      apply Injective.comp (fr _ (zoom_maps ⟨(kI s hs).1.le,(kI s hs).2⟩ ht))
      rw [(zoom_deriv _ _).hasFDerivAt.fderiv]
      exact fun x y eq => mul_right_cancel₀ (kI s hs).1.ne' (show x*k s = y*k s from eq))
  let J (s t : ℝ) := G s z (zoom a t)
  have sJ : ContDiff ℝ ∞ (uncurry J) := by dsimp [J,G,zoom,uncurry]; fun_prop
  have proj (s t : ℝ) : L (J s t) = h (zoom a t) + s*b*(z-c.1) := by
    change b*((1-s)*_+s*z) + (_+s*b*(_-c.1)) = b*(f (zoom a t)).1 + (f (zoom a t)).2 + _
    ring
  obtain ⟨e,ef,ee⟩ := move_compact isCompact_Icc ho J sJ
    (fun s hs t ht => Gin (s,t) ⟨hs,ht⟩)
    (fun s _ t ht u hu eq => by
      have he := congrArg L eq
      rw [proj,proj] at he
      have zi := wi (zin t ht).1 (zin u hu).1 (add_right_cancel he)
      exact sub_left_injective (mul_left_cancel₀ a0.ne' (add_left_cancel zi)))
    (fun s _ t ht => by
      have dh := (sh.differentiable (by decide) (zoom a t)).hasDerivAt.comp t (zoom_deriv a t)
      have dl : HasDerivAt (L ∘ J s) (deriv h (zoom a t)*a) t := by
        rw [show L ∘ J s = _ from funext (proj s)]
        exact dh.add_const _
      have nz := mul_ne_zero (zin t ht).2 a0.ne'
      have hi : Injective (fderiv ℝ (L ∘ J s) t) := by
        rw [dl.hasFDerivAt.fderiv]
        exact fun x y eq => mul_right_cancel₀ nz (show x*_ = y*_ from eq)
      have sj : ContDiff ℝ ∞ (J s) := sJ.comp (contDiff_const.prodMk contDiff_id)
      rw [fderiv_comp t L.differentiableAt (sj.differentiable (by decide) t)] at hi
      exact Injective.of_comp hi)
  refine ⟨d.trans e,z,fun x hx => (congrArg e (df hx)).trans (ef hx),zn,fun t ht => ?_⟩
  have d0 : d (f t) = f (zoom a t) := by simpa [H,k,zoom] using de t ht
  have e0 : e (f (zoom a t)) = J 1 t := by simpa [J,G] using ee t ht
  change (e (d (f t))).1 = z
  rw [d0,e0]
  simp [J,G]

/-- Disjoint marked arcs can be straightened simultaneously, with a different
first coordinate for each. -/
theorem vertical_arcs {ι : Type*} [Fintype ι] (f : ι → ℝ → Plane)
    (sf : ∀ i, ContDiff ℝ ∞ (f i)) (fi : Injective (fun p : ι × ↥I => f p.1 p.2))
    (fr : ∀ i t, t ∈ I → Injective (fderiv ℝ (f i) t)) :
    ∃ (e : Plane ≃ₘ[ℝ] Plane) (z : ι → ℝ), Injective z ∧
      ∀ i t, t ∈ I → (e (f i t)).1 = z i := by
  classical
  have induction_step (S : Finset ι) : ∃ (e : Plane ≃ₘ[ℝ] Plane) (z : ι → ℝ),
      InjOn z S ∧ (∀ i ∈ S, ∀ t ∈ I, (e (f i t)).1 = z i) ∧
      ∀ i ∉ S, ∀ t ∈ I, e (f i t) = f i t := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl _ _ _,0,by simp,by simp,fun _ _ _ _ => rfl⟩
    | @insert i S hni ih =>
      obtain ⟨e,z,zi,el,fix⟩ := ih
      let F := fun j t => e (f j t)
      let avoid := ⋃ j ∈ ({i}ᶜ : Set ι), F j '' I
      have closed : IsClosed avoid := (Set.toFinite _).isClosed_biUnion
        (fun j _ => (isCompact_Icc.image (e.continuous.comp (sf j).continuous)).isClosed)
      have disj (j : ι) (hj : j ≠ i) (t : ℝ) (ht : t ∈ I) : F j t ∈ avoid :=
        mem_iUnion₂.mpr ⟨j,hj,mem_image_of_mem _ ht⟩
      have into : MapsTo (f i) I avoidᶜ := by
        intro t ht mem
        obtain ⟨j,hj,u,hu,he⟩ := mem_iUnion₂.mp mem
        have eq : F j u = F i t := he.trans (fix i hni t ht).symm
        exact hj (congrArg Prod.fst (fi (a₁ := (j,⟨u,hu⟩)) (a₂ := (i,⟨t,ht⟩))
          (e.injective eq)))
      have inj : InjOn (f i) I := fun t ht u hu eq => congrArg (fun p : ι × ↥I => p.2.val)
        (fi (a₁ := (i,⟨t,ht⟩)) (a₂ := (i,⟨u,hu⟩)) eq)
      obtain ⟨d,w,df,wn,dl⟩ := vertical_arc (f i) (sf i) inj (fr i) avoidᶜ
        closed.isOpen_compl into (z '' S) (S.finite_toSet.image z)
      let z' := update z i w
      refine ⟨e.trans d,z',?_,?_,?_⟩
      · rintro j hj k hk eq
        by_cases ji : j = i
        · subst j
          by_cases ki : k = i
          · exact ki.symm
          · have ks := (Finset.mem_insert.mp hk).resolve_left ki
            exact (wn ⟨k,ks,by simpa [z',ki] using eq.symm⟩).elim
        · have js := (Finset.mem_insert.mp hj).resolve_left ji
          by_cases ki : k = i
          · subst k
            exact (wn ⟨j,js,by simpa [z',ji] using eq⟩).elim
          · exact zi js ((Finset.mem_insert.mp hk).resolve_left ki) (by simpa [z',ji,ki] using eq)
      · intro j hj t ht
        change (d (F j t)).1 = _
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [F,fix j hni t ht,z',update_self] using dl t ht
        · have ne : j ≠ i := fun he => hni (he ▸ hj)
          rw [df (by simpa using disj j ne t ht)]
          simpa [z',ne,F] using el j hj t ht
      · intro j hj t ht
        have ne : j ≠ i := fun he => hj (he ▸ Finset.mem_insert_self _ _)
        change d (F j t) = _
        rw [df (by simpa using disj j ne t ht)]
        exact fix j (fun h => hj (Finset.mem_insert_of_mem h)) t ht
  obtain ⟨e,z,zi,el,_⟩ := induction_step Finset.univ
  exact ⟨e,z,by simpa using zi,fun i => el i (Finset.mem_univ _)⟩

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
