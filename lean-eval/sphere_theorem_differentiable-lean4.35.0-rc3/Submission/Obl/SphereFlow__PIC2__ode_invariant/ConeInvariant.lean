import Submission.Obl.SphereFlow__PIC2__ode_invariant.LinearInvariant

namespace Submission.Obl.SphereFlow__PIC2__ode_invariant

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strictly inward derivative prevents a curve from leaving an intersection of
half-spaces defined by a compact family of linear functionals. -/
lemma strict_cone_invariant (K : Set (E →L[ℝ] ℝ)) (hK : IsCompact K)
    (u v : ℝ → E) (T : ℝ)
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t)
    (h0 : ∀ f ∈ K, 0 < f (u 0))
    (hin : ∀ t ∈ Icc 0 T, (∀ f ∈ K, 0 ≤ f (u t)) →
      ∀ f ∈ K, f (u t) = 0 → 0 < f (v t)) :
    ∀ t ∈ Icc 0 T, ∀ f ∈ K, 0 < f (u t) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  let m : E → ℝ := fun x => sInf ((fun f : E →L[ℝ] ℝ => f x) '' K)
  have hmc : Continuous m := hK.continuous_sInf (continuous_snd.clm_apply continuous_fst)
  have hm (x : E) : ∃ f ∈ K, m x = f x ∧ ∀ g ∈ K, f x ≤ g x :=
    hK.exists_sInf_image_eq_and_le hne (continuous_id.clm_apply continuous_const).continuousOn
  have hmpos (x : E) : 0 < m x ↔ ∀ f ∈ K, 0 < f x :=
    hK.lt_sInf_iff_of_continuous hne (continuous_id.clm_apply continuous_const).continuousOn 0
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have hc : ContinuousOn (fun t => m (u t)) (Icc 0 T) := hmc.comp_continuousOn huc
  have hstart : 0 < m (u 0) := (hmpos _).mpr h0
  intro t ht
  apply (hmpos _).mp
  by_contra! hbad
  let Z : Set ℝ := Icc 0 T ∩ (fun s => m (u s)) ⁻¹' Iic 0
  have hZc : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  obtain ⟨s, hs, hmin⟩ := hZc.exists_isMinOn ⟨t, ht, hbad⟩ continuousOn_id
  have hsT : s ∈ Icc 0 T := hs.1
  have hsm : m (u s) ≤ 0 := hs.2
  have hspos : 0 < s := by
    refine lt_of_le_of_ne hsT.1 ?_
    intro he
    have : m (u 0) ≤ 0 := by simpa [← he] using hsm
    linarith
  have hbefore : ∀ r ∈ Ico 0 s, 0 < m (u r) := by
    intro r hr
    by_contra! hbad'
    have hmem : r ∈ Z := ⟨⟨hr.1, hr.2.le.trans hsT.2⟩, hbad'⟩
    have : s ≤ r := hmin hmem
    exact (not_le_of_gt hr.2) this
  have hsz : m (u s) = 0 := by
    apply le_antisymm hsm
    by_contra! hneg
    obtain ⟨r, hr, hz⟩ := intermediate_value_Ioo' hspos.le
      (hc.mono (Icc_subset_Icc_right hsT.2)) ⟨hneg, hstart⟩
    have := hbefore r ⟨hr.1.le, hr.2⟩
    linarith
  obtain ⟨f, hf, hfm, hfmin⟩ := hm (u s)
  have hfs : f (u s) = 0 := hfm.symm.trans hsz
  have hnonneg : ∀ g ∈ K, 0 ≤ g (u s) := by
    intro g hg
    simpa [hfs] using hfmin g hg
  have hpositive : 0 < f (v s) := hin s hsT hnonneg f hf hfs
  have hextr : IsMinOn (fun r => f (u r)) (Icc 0 s) s := by
    intro r hr
    change f (u s) ≤ f (u r)
    rw [hfs]
    rcases hr.2.eq_or_lt with he | he
    · simp [he, hfs]
    · exact ((hmpos _).mp (hbefore r ⟨hr.1, he⟩) f hf).le
  have hd := f.hasFDerivAt.comp_hasDerivWithinAt s (hu s hsT)
  have hd' := hd.mono (Icc_subset_Icc_right hsT.2)
  have htan : 0 - s ∈ posTangentConeAt (Icc 0 s) s :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) s).segment_subset ⟨hspos.le, le_rfl⟩ ⟨le_rfl, hspos.le⟩)
  have hh := hextr.isLocalMinOn.hasFDerivWithinAt_nonneg hd'.hasFDerivWithinAt htan
  change 0 ≤ (0 - s) * f (v s) at hh
  nlinarith

/-- The null-vector condition for a locally Lipschitz vector field implies invariance
of a cone cut out by a compact family of linear inequalities, provided the family
has a common strictly positive direction. -/
lemma ode_cone_invariant (K : Set (E →L[ℝ] ℝ)) (hK : IsCompact K)
    (S : Submodule ℝ E) (e : E) (he : e ∈ S) (heK : ∀ f ∈ K, 1 ≤ f e)
    (F : E → E) (hF : LocallyLipschitz F)
    (hnull : ∀ x ∈ S, (∀ f ∈ K, 0 ≤ f x) → ∀ f ∈ K, f x = 0 → 0 ≤ f (F x))
    (u : ℝ → E) (T : ℝ)
    (huS : ∀ t ∈ Icc 0 T, u t ∈ S)
    (hu0 : ∀ f ∈ K, 0 ≤ f (u 0))
    (hu : ∀ t ∈ Icc 0 T, HasDerivWithinAt u (F (u t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ∀ f ∈ K, 0 ≤ f (u t) := by
  have huc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  obtain ⟨C₀, hC₀⟩ := hK.isBounded.exists_norm_le
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hCf : ∀ f ∈ K, ‖f‖ ≤ C := fun f hf => (hC₀ f hf).trans (le_max_left _ _)
  let B : Set E := (fun p : E × ℝ => p.1 + p.2 • e) ''
    ((u '' Icc 0 T) ×ˢ Icc (0 : ℝ) 1)
  have hB : IsCompact B :=
    ((isCompact_Icc.image_of_continuousOn huc).prod isCompact_Icc).image (by fun_prop)
  obtain ⟨L, hL⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hB
  let k : ℝ := C * L * ‖e‖ + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hpert : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T, ∀ f ∈ K,
      0 < f (u t + (δ * Real.exp (k * (t - T))) • e) := by
    intro δ hδ
    let a : ℝ → ℝ := fun t => δ * Real.exp (k * (t - T))
    have hap : ∀ t, 0 < a t := fun t => mul_pos hδ.1 (Real.exp_pos _)
    have hau : ∀ t ∈ Icc 0 T, a t ≤ 1 := by
      intro t ht
      have hexp : Real.exp (k * (t - T)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hk (sub_nonpos.mpr ht.2))
      exact (mul_le_mul_of_nonneg_left hexp hδ.1.le).trans (by simpa using hδ.2)
    have had : ∀ t, HasDerivAt a (k * a t) t := by
      intro t
      convert ((((hasDerivAt_id t).sub_const T).const_mul k).exp.const_mul δ) using 1 <;>
        simp only [id_eq, mul_one, a] <;> ring
    have hy : ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun t => u t + a t • e)
          (F (u t) + (k * a t) • e) (Icc 0 T) t := by
      intro t ht
      exact (hu t ht).add ((had t).hasDerivWithinAt.smul_const e)
    apply strict_cone_invariant K hK (fun t => u t + a t • e)
      (fun t => F (u t) + (k * a t) • e) T hy
    · intro f hf
      simp only [map_add, map_smul, smul_eq_mul]
      have hepos : 0 < f e := lt_of_lt_of_le zero_lt_one (heK f hf)
      exact add_pos_of_nonneg_of_pos (hu0 f hf) (mul_pos (hap 0) hepos)
    · intro t ht hnon f hf hfz
      have hmem : u t + a t • e ∈ S := S.add_mem (huS t ht) (S.smul_mem _ he)
      have hgood : 0 ≤ f (F (u t + a t • e)) := hnull _ hmem hnon f hf hfz
      have huB : u t ∈ B := ⟨(u t, 0), ⟨⟨t, ht, rfl⟩, by simp⟩, by simp⟩
      have hvB : u t + a t • e ∈ B :=
        ⟨(u t, a t), ⟨⟨t, ht, rfl⟩, (hap t).le, hau t ht⟩, rfl⟩
      have hdist : ‖F (u t + a t • e) - F (u t)‖ ≤ L * (a t * ‖e‖) := by
        simpa only [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (hap t)] using hL.dist_le_mul _ hvB _ huB
      have herr : f (F (u t + a t • e)) - f (F (u t)) ≤ C * (L * (a t * ‖e‖)) := by
        calc
          f (F (u t + a t • e)) - f (F (u t)) =
              f (F (u t + a t • e) - F (u t)) := (map_sub f _ _).symm
          _ ≤ ‖f (F (u t + a t • e) - F (u t))‖ := le_abs_self _
          _ ≤ ‖f‖ * ‖F (u t + a t • e) - F (u t)‖ := f.le_opNorm _
          _ ≤ C * (L * (a t * ‖e‖)) := mul_le_mul (hCf f hf) hdist (norm_nonneg _) hC
      have hdir := mul_le_mul_of_nonneg_left (heK f hf) (mul_nonneg hk (hap t).le)
      simp only [map_add, map_smul, smul_eq_mul]
      dsimp [k] at hdir
      nlinarith [hap t]
  intro t ht f hf
  have hc : Continuous (fun δ : ℝ => f (u t + (δ * Real.exp (k * (t - T))) • e)) := by
    fun_prop
  have hcl : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have hh := ContinuousWithinAt.closure_le hcl continuousWithinAt_const hc.continuousWithinAt
    (fun δ hδ => (hpert δ hδ t ht f hf).le)
  simpa using hh

end Submission.Obl.SphereFlow__PIC2__ode_invariant
