import Submission.Lib.CompactChartMotion
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes

open Set Function Filter Topology
open scoped ContDiff Topology
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem smooth_chart {V : Set E} (oV : IsOpen V) (f : E → F)
    (sf : ContDiff ℝ ∞ f) (df : Module.finrank ℝ E = Module.finrank ℝ F)
    (iv : InjOn f V) (rg : ∀ x ∈ V, Injective (fderiv ℝ f x)) :
    ∃ e : OpenPartialHomeomorph E F, e.source = V ∧ (∀ x, e x = f x) ∧
      ContDiffOn ℝ ∞ e.symm e.target := by
  have de (x : E) (hx : x ∈ V) : ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x :=
    ⟨ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.mpr (rg x hx))
      (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (fderiv ℝ f x).toLinearMap) df).mp (rg x hx))),
      (sf.differentiable (by decide) x).hasFDerivAt⟩
  have loc : IsLocalHomeomorphOn f V := by
    intro x hx
    obtain ⟨D,dD⟩ := de x hx
    exact ⟨sf.contDiffAt.toOpenPartialHomeomorph f dD (by decide),
      sf.contDiffAt.mem_toOpenPartialHomeomorph_source dD (by decide),rfl⟩
  have om : IsOpenMap (V.domRestrict f) := by
    apply IsOpenMap.of_nhds_le
    rintro ⟨x,hx⟩
    change 𝓝 (f x) ≤ map (f ∘ Subtype.val) (𝓝 (⟨x,hx⟩ : V))
    rw [← map_map,oV.isOpenEmbedding_subtypeVal.map_nhds_eq,loc.map_nhds_eq hx]
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict (iv.toPartialEquiv f V)
    sf.continuous.continuousOn om oV
  refine ⟨e,rfl,fun _ => rfl, fun y hy => ?_⟩
  obtain ⟨A,dA⟩ := de (e.symm y) (e.map_target hy)
  exact (e.contDiffAt_symm hy dA sf.contDiffAt).contDiffWithinAt

/-- A smooth family of full-dimensional chart germs along a compact set has
a single source neighborhood on which ambient extension realizes the two
endpoint maps. A coordinate constant during the motion is preserved. -/
theorem extend_germs [Nontrivial F] (H : ℝ → E → F) (sH : ContDiff ℝ ∞ (uncurry H))
    (dim : Module.finrank ℝ E = Module.finrank ℝ F)
    {K : Set E} (kc : IsCompact K) {O : Set F} (oO : IsOpen O)
    (inside : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (H t) K O)
    (inj : ∀ t ∈ Icc (0:ℝ) 1, InjOn (H t) K)
    (reg : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, Injective (fderiv ℝ (H t) x))
    (π : F →L[ℝ] ℝ) (fixed : ∀ t x, π (H t x) = π (H 0 x)) :
    ∃ (V : Set E) (d : F ≃ₜ F), IsOpen V ∧ K ⊆ V ∧ ContDiff ℝ ∞ d ∧
      ContDiff ℝ ∞ d.symm ∧ EqOn d id Oᶜ ∧ (∀ x, π (d x) = π x) ∧
      ∀ x ∈ V, d (H 0 x) = H 1 x := by
  let S := Icc (0:ℝ) 1
  let P (z : ℝ × E) := (z.1,H z.1 z.2)
  have sP : ContDiff ℝ ∞ P := contDiff_fst.prodMk sH
  let D (z : ℝ × E) := (fderiv ℝ (uncurry H) z).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have cd : Continuous D := (sH.continuous_fderiv (by decide)).clm_comp continuous_const
  have dt (t : ℝ) (x : E) : fderiv ℝ (H t) x = D (t,x) :=
    ((sH.differentiable (by decide) (t,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
  have ir : InjOn P (S ×ˢ K) := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩ ⟨s,y⟩ ⟨hs,hy⟩ e
    obtain ⟨rfl,eq⟩ := Prod.mk.inj e
    exact Prod.ext rfl (inj t ht hx hy eq)
  have pr (z : ℝ × E) (hz : z ∈ S ×ˢ K) : Injective (fderiv ℝ P z) := by
    have der := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
      (sH.differentiable (by decide) z).hasFDerivAt).fderiv
    change fderiv ℝ P z = _ at der
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨a,b⟩ eq
    rw [der] at eq
    change (a,fderiv ℝ (uncurry H) z (a,b)) = 0 at eq
    obtain ⟨ae,be⟩ := Prod.mk.inj eq
    change a=0 at ae
    subst a
    have ev : D z b = 0 := be
    have ib := reg z.1 hz.1 z.2 hz.2
    rw [dt] at ib
    exact Prod.ext rfl (ib (ev.trans (map_zero _).symm))
  obtain ⟨U,oU,skU,iU⟩ := ir.exists_isOpen_superset (isCompact_Icc.prod kc)
    (fun x _ => sP.continuous.continuousAt) (fun z hz => by
      obtain ⟨L,_,hL⟩ := Submission.Lib.TraceGluing.local_left_inverse sP.contDiffAt (pr z hz)
      exact ⟨_,hL,fun _ ha _ hb eq => ha.symm.trans ((congrArg L eq).trans hb)⟩)
  let G := U ∩ {p | Injective (D p)} ∩ (uncurry H) ⁻¹' O
  have oG : IsOpen G := (oU.inter (ContinuousLinearMap.isOpen_injective.preimage cd)).inter
    (oO.preimage sH.continuous)
  have skG : S ×ˢ K ⊆ G := fun p hp =>
    ⟨⟨skU hp,by change Injective (D (p.1,p.2)); rw [← dt]; exact reg p.1 hp.1 p.2 hp.2⟩,inside p.1 hp.1 hp.2⟩
  obtain ⟨U₁,V,_,oV,sU,kV,sub⟩ := generalized_tube_lemma isCompact_Icc kc oG skG
  obtain ⟨B,cB,kB,bV⟩ := exists_compact_between kc oV kV
  have good {t : ℝ} (ht : t ∈ S) {x : E} (hx : x ∈ V) : (t,x) ∈ G :=
    sub (Set.mk_mem_prod (sU ht) hx)
  obtain ⟨d,sd,si,fix,hh,eq⟩ := Submission.Lib.CompactChartMotion.extend_on_compact H sH B cB O oO
    (fun t ht x hx => (good ht (bV hx)).2) π fixed (fun t ht => by
      have iV : InjOn (H t) V := fun x hx y hy e =>
        congrArg Prod.snd (iU (good ht hx).1.1 (good ht hy).1.1 (Prod.ext rfl e))
      obtain ⟨e,es,ef,ei⟩ := smooth_chart oV (H t) (sH.comp (contDiff_const.prodMk contDiff_id))
        dim iV (fun x hx => by rw [dt]; exact (good ht hx).1.2)
      exact ⟨e,by rwa [es],fun x _ => ef x,ei⟩)
  exact ⟨interior B,d,isOpen_interior,kB,sd,si,fix,hh,fun x hx => eq x (interior_subset hx)⟩

end
end Submission.Obl.Piccirillo__handleChartsWithPrescribedZeroTubes
