import Mathlib

/-! # Minimizing a maximum using linear inequalities at the active points -/

open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Peak

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {C : Set Z}

theorem uniform_drop (hc : IsCompact C) {F : ℝ × Z → ℝ} (hf : ContDiff ℝ 1 F) {m : ℝ}
    (hb : ∀ z ∈ C, F (0,z) ≤ m)
    (hd : ∀ z ∈ C, F (0,z) = m → deriv (fun t => F (t,z)) 0 < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ C, F (t,z) < m := by
  let D := fun p : ℝ × Z => fderiv ℝ F p (1,0)
  have hD : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd' (t : ℝ) (z : Z) : deriv (fun u => F (u,z)) t = D (t,z) := by
    have h : HasDerivAt (fun u => (u,z)) (1, (0 : Z)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
    exact (((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t h).deriv
  apply hc.induction_on (p := fun s => ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ s, F (t,z) < m)
  · exact Eventually.of_forall fun t z h => (notMem_empty z h).elim
  · exact fun _ _ hst h => h.mono fun _ ht z hz => ht z (hst hz)
  · intro s u hs hu
    filter_upwards [hs,hu] with t hs' hu' z hz
    exact hz.elim (hs' z) (hu' z)
  intro z hz
  rcases (hb z hz).lt_or_eq with h | h
  · obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp
      (hf.continuous.continuousAt (Iio_mem_nhds h))
    exact ⟨v,mem_nhdsWithin_of_mem_nhds hv,
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hu)).mono
        fun _ ht y hy => huv (show (_,y) ∈ u ×ˢ v from ⟨ht,hy⟩)⟩
  have hneg := hd z hz h
  rw [hd'] at hneg
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp
    (hD.continuousAt (Iio_mem_nhds hneg))
  obtain ⟨a,b,hab,hu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  refine ⟨v ∩ C,inter_mem (mem_nhdsWithin_of_mem_nhds hv) self_mem_nhdsWithin,?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab.2)]
    with t ht htb y hy
  have hs : StrictAntiOn (fun r => F (r,y)) (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    intro r hr
    rw [hd']
    exact huv (show (r,y) ∈ u ×ˢ v from ⟨hu' (interior_subset hr),hy.1⟩)
  exact (hs hab ⟨lt_trans hab.1 ht,htb⟩ ht).trans_le (hb y hy.2)

variable {X : Type*} [TopologicalSpace X] {K : Set X} {cost : X → Z → ℝ}

/-- The direction may depend on the graph. Uniform strict decrease is only
required pointwise at each of the contacts of one positive maximum. -/
theorem minimize (hk : IsCompact K) (hne : K.Nonempty) (hc : IsCompact C) (hn : C.Nonempty)
    (hx : ∀ z ∈ C, ContinuousOn (fun x => cost x z) K)
    (hz : ∀ x ∈ K, ContinuousOn (cost x) C)
    (hd : ∀ x ∈ K, ∀ z ∈ C, IsMaxOn (cost x) C z → 0 < cost x z →
      ∃ γ : ℝ → X, γ 0 = x ∧ (∀ᶠ t in 𝓝[>] (0:ℝ), γ t ∈ K) ∧
        ContDiff ℝ 1 (fun p : ℝ × Z => cost (γ p.1) p.2) ∧
        ∀ y ∈ C, cost x y = cost x z → deriv (fun t => cost (γ t) y) 0 < 0) :
    ∃ x ∈ K, ∀ z ∈ C, cost x z ≤ 0 := by
  let peak (x : X) := sSup (cost x '' C)
  have maxAt (x : X) (h : x ∈ K) :
      ∃ z ∈ C, peak x = cost x z ∧ ∀ y ∈ C, cost x y ≤ cost x z := by
    obtain ⟨z,hz',hmax⟩ := hc.exists_isMaxOn hn (hz x h)
    have hh : IsGreatest (cost x '' C) (cost x z) := by
      refine ⟨mem_image_of_mem _ hz', ?_⟩
      rintro _ ⟨_,hy,rfl⟩
      exact hmax hy
    exact ⟨z,hz',hh.csSup_eq,fun _ hy => hmax hy⟩
  have hl : LowerSemicontinuousOn peak K := by
    intro x h b hb
    obtain ⟨z,hz',he,_⟩ := maxAt x h
    rw [he] at hb
    filter_upwards [(hx z hz' x h) (Ioi_mem_nhds hb),self_mem_nhdsWithin] with u hu hu'
    obtain ⟨w,_,hw,hm⟩ := maxAt u hu'
    rw [hw]
    exact lt_of_lt_of_le hu (hm z hz')
  obtain ⟨x,h,hmin⟩ := hl.exists_isMinOn hne hk
  obtain ⟨z,hz',he,hmax⟩ := maxAt x h
  refine ⟨x,h,fun y hy => (hmax y hy).trans ?_⟩
  by_contra! hp
  obtain ⟨γ,h0,hK,hdiff,hneg⟩ := hd x h z hz' (fun _ hu => hmax _ hu) hp
  have drop := uniform_drop hc hdiff (m := cost x z) (by simpa [h0] using hmax)
    (by simpa [h0] using hneg)
  obtain ⟨t,ht,ht'⟩ := (hK.and drop).exists
  obtain ⟨w,hw,he',_⟩ := maxAt _ ht
  have hle : peak x ≤ peak (γ t) := hmin ht
  rw [he,he'] at hle
  exact (ht' w hw).not_ge hle

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Peak
