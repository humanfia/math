-- Adapted from: here:o011
import Submission.Lib.MorseDisks.MorseHeight

/-! Transverse slicing disks with nondegenerate critical points at distinct heights. -/

namespace Submission.Lib.MorseDisks

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Filter Function
open scoped Topology

/-- Extend arbitrary values on a finite set to a smooth function that is
constant on a neighborhood of each prescribed point. -/
theorem smooth_finite_germs {C : Set Plane} (hC : C.Finite) (v : C → ℝ) :
    ∃ g : Plane → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
      ∀ x : C, ∀ᶠ y in 𝓝 (x : Plane), g y = v x := by
  classical
  let : Fintype C := hC.fintype
  have existsBump (p : C) : ∃ b : ContDiffBump (p : Plane),
      ∀ q : C, q ≠ p → (q : Plane) ∉ tsupport (b : Plane → ℝ) := by
    let V := (C \ {p.val})ᶜ
    have hV : V ∈ 𝓝 p.val := (hC.sdiff (t := {p.val})).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
    let b : ContDiffBump p.val := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
    refine ⟨b, fun q hq h => ?_⟩
    rw [b.tsupport_eq] at h
    exact hrV h ⟨q.2, fun e => hq (Subtype.ext e)⟩
  choose b hb using existsBump
  refine ⟨fun y => ∑ p : C, v p * b p y,
    ContDiff.sum (fun p _ => contDiff_const.mul (b p).contDiff), ?_⟩
  intro p
  have he (q : C) : ∀ᶠ y in 𝓝 p.val, b q y = if q = p then 1 else 0 := by
    by_cases h : q = p
    · subst q
      simpa [Filter.EventuallyEq] using (b p).eventuallyEq_one
    · simpa [h, Filter.EventuallyEq] using notMem_tsupport_iff_eventuallyEq.mp (hb q p (Ne.symm h))
  filter_upwards [eventually_all.mpr he] with y hy
  simp [hy]

private theorem log_values_separate {C : Set Plane} (hC : C.Finite) (h g : Plane → ℝ)
    (pos : ∀ x ∈ C, 0 < h x) (inj : InjOn g C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), InjOn (fun x => h x * Real.exp (t*g x)) C := by
  have hp (p : Plane) (hp : p ∈ C) (q : Plane) (hq : q ∈ C) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), h p * Real.exp (t*g p) = h q * Real.exp (t*g q) → p = q := by
    by_cases he : p = q
    · simp [he]
    let t₀ := (Real.log (h q) - Real.log (h p)) / (g p - g q)
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ t₀ := by
      by_cases e : t₀ = 0
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact e ▸ ne_of_gt hx
      · exact (eventually_ne_nhds (Ne.symm e)).filter_mono nhdsWithin_le_nhds
    filter_upwards [ht] with t ht hh
    exfalso
    apply ht
    apply (eq_div_iff (sub_ne_zero.mpr (fun eq => he (inj hp hq eq)))).mpr
    have eq := congrArg Real.log hh
    simp only [Real.log_mul (pos p hp).ne' (Real.exp_pos _).ne',
      Real.log_mul (pos q hq).ne' (Real.exp_pos _).ne', Real.log_exp] at eq
    linarith
  filter_upwards [hC.eventually_all.mpr fun x hx => hC.eventually_all.mpr (hp x hx)] with t ht
  exact fun x hx y hy => ht x hx y hy

private noncomputable def varied (h g : Plane → ℝ) (t : ℝ) (x : Plane) : ℝ :=
  h x * Real.exp (t * g x)

private theorem varied_deriv {h g : Plane → ℝ} (hh : Differentiable ℝ h)
    (hg : Differentiable ℝ g) (t : ℝ) (x : Plane) :
    fderiv ℝ (varied h g t) x = h x • (Real.exp (t*g x) • (t • fderiv ℝ g x)) +
      Real.exp (t*g x) • fderiv ℝ h x :=
  ((hh x).hasFDerivAt.mul (((hg x).hasFDerivAt.const_mul t).exp)).fderiv

private theorem critical_stable {K : Set Plane} (hK : IsCompact K)
    {h g : Plane → ℝ} (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (flat : ∀ p ∈ K, fderiv ℝ h p = 0 → ∀ᶠ x in 𝓝 p, g x = g p) :
    ∀ᶠ t in 𝓝 (0 : ℝ), {p ∈ K | fderiv ℝ (varied h g t) p = 0} =
      {p ∈ K | fderiv ℝ h p = 0} := by
  let U := {p | ∀ᶠ q in 𝓝 p, fderiv ℝ g q = 0}
  have ho : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hU (p : Plane) (hp : p ∈ K) (hd : fderiv ℝ h p = 0) : p ∈ U := by
    have eg : g =ᶠ[𝓝 p] fun _ => g p := flat p hp hd
    simpa [U, Filter.EventuallyEq] using eg.fderiv (𝕜 := ℝ)
  let F (z : ℝ × Plane) := fderiv ℝ (varied h g z.1) z.2
  have hcont : Continuous F := by
    have dh := hh.continuous_fderiv (by decide)
    have dg := hg.continuous_fderiv (by decide)
    have h₁ := hh.continuous
    have h₂ := hg.continuous
    simp only [F, varied_deriv (hh.differentiable (by decide)) (hg.differentiable (by decide))]
    fun_prop
  let W := {z | F z ≠ 0} ∪ (univ ×ˢ U)
  have hW : IsOpen W := (isOpen_ne_fun hcont continuous_const).union (isOpen_univ.prod ho)
  have s0 : {(0 : ℝ)} ×ˢ K ⊆ W := by
    rintro ⟨_,x⟩ ⟨rfl,hx⟩
    by_cases he : fderiv ℝ h x = 0
    · exact Or.inr ⟨mem_univ _, hU x hx he⟩
    · left
      change fderiv ℝ (varied h g 0) x ≠ 0
      rwa [show varied h g 0 = h by ext z; simp [varied]]
  obtain ⟨V,V',hV,_,hv₀,hV',hprod⟩ := generalized_tube_lemma isCompact_singleton hK hW s0
  filter_upwards [hV.mem_nhds (hv₀ rfl)] with t ht
  ext x
  refine and_congr_right fun hx => ?_
  have at_flat (hdg : fderiv ℝ g x = 0) :
      fderiv ℝ (varied h g t) x = 0 ↔ fderiv ℝ h x = 0 := by
    rw [varied_deriv (hh.differentiable (by decide)) (hg.differentiable (by decide)), hdg]
    simp
  rcases hprod (show (t,x) ∈ V ×ˢ V' from ⟨ht,hV' hx⟩) with hreg | hflat
  · constructor
    · exact fun hcrit => (hreg hcrit).elim
    · intro hcrit
      exact (at_flat (hU x hx hcrit).self_of_nhds).mpr hcrit
  · exact at_flat hflat.2.self_of_nhds

/-- Changing the critical values by independent local height dilations
produces an excellent Morse height. Its critical points and Hessian ranks
are preserved, as are the boundary curve and its transverse derivative sign. -/
theorem exists_distinct_critical_values {J : Knot} (D : TransverseSliceDisk J)
    (hm : MorseOn (fun p => (D.disk p).2) disk2) :
    ∃ D' : TransverseSliceDisk J,
      let h' := fun p => (D'.disk p).2
      let C' := {p ∈ disk2 | fderiv ℝ h' p = 0}
      C' = {p ∈ disk2 | fderiv ℝ (fun q => (D.disk q).2) p = 0} ∧
      InjOn h' C' ∧ ∀ p ∈ C', Injective (fderiv ℝ (fderiv ℝ h') p) := by
  classical
  let h (p : Plane) := (D.disk p).2
  let C := {p ∈ disk2 | fderiv ℝ h p = 0}
  have hh : ContDiff ℝ (⊤ : ℕ∞) h := D.smooth.snd
  have hC : C.Finite := hm.finite_critical hh Lib.SliceHandle.disk2_compact
  let : Fintype C := hC.fintype
  let idx (p : C) : ℝ := ((Fintype.equivFin C p).val : ℝ)
  obtain ⟨g, hg, hgerm⟩ := smooth_finite_germs hC idx
  have hgval (p : C) := (hgerm p).self_of_nhds
  have hinj : InjOn g C := by
    intro x hx y hy heq
    rw [hgval ⟨x,hx⟩, hgval ⟨y,hy⟩] at heq
    have he : (Fintype.equivFin C ⟨x,hx⟩).val = (Fintype.equivFin C ⟨y,hy⟩).val := by
      dsimp only [idx] at heq
      exact_mod_cast heq
    exact congrArg Subtype.val ((Fintype.equivFin C).injective (Fin.ext he))
  have hflat (p : Plane) (hp : p ∈ C) : g =ᶠ[𝓝 p] fun _ => g p := by
    rw [hgval ⟨p,hp⟩]
    exact hgerm ⟨p,hp⟩
  have hpos (p : Plane) (hp : p ∈ C) : 0 < h p := by
    apply (D.height_nonneg p hp.1).lt_of_ne'
    intro hz
    have hd := D.transverse p ((D.height_zero p hp.1).mp hz)
    exact lt_irrefl _ (hp.2 ▸ hd : (0 : Plane →L[ℝ] ℝ) p < 0)
  let f (z : ℝ × Plane) := ((D.disk z.2).1, varied h g z.1 z.2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hD := D.smooth
    dsimp only [f, varied]
    fun_prop (disch := assumption)
  have f0 : (fun p => f (0,p)) = D.disk := by ext p <;> simp [f, varied, h]
  have stable := Lib.TransverseDisks.eventually_embedded_slices Lib.SliceHandle.disk2_compact f
    (hf.of_le (by decide)) (by rw [f0]; exact D.injOn) (by rw [f0]; exact D.immersion)
  have fixedC := critical_stable Lib.SliceHandle.disk2_compact hh hg (fun p hp he => hflat p ⟨hp,he⟩)
  obtain ⟨t, ⟨ht, hcrit⟩, hsep⟩ := ((stable.and fixedC).filter_mono nhdsWithin_le_nhds |>.and
    (log_values_separate hC h g hpos hinj)).exists
  have trans (p : Plane) (hp : p ∈ circle1) : fderiv ℝ (varied h g t) p p < 0 := by
    have hzero : h p = 0 := (D.height_zero p (le_of_eq hp)).mpr hp
    rw [varied_deriv (hh.differentiable (by decide)) (hg.differentiable (by decide)), hzero,
      zero_smul, zero_add]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) (D.transverse p hp)
  let D' : TransverseSliceDisk J := {
    disk := fun p => f (t,p)
    smooth := hf.comp (contDiff_const.prodMk contDiff_id)
    injOn := ht.1
    immersion := ht.2
    height_nonneg := fun p hp => mul_nonneg (D.height_nonneg p hp) (Real.exp_pos _).le
    height_zero := fun p hp => by
      change h p * Real.exp _ = 0 ↔ _
      simpa using (D.height_zero p hp)
    boundary := D.boundary
    transverse := trans
  }
  refine ⟨D', hcrit, ?_⟩
  change InjOn (varied h g t) {p ∈ disk2 | fderiv ℝ (varied h g t) p = 0} ∧
    ∀ p ∈ {p ∈ disk2 | fderiv ℝ (varied h g t) p = 0}, _
  rw [hcrit]
  refine ⟨hsep, ?_⟩
  intro p hp
  let c := Real.exp (t * g p)
  have eq : varied h g t =ᶠ[𝓝 p] c • h := by
    filter_upwards [hflat p hp] with x hx
    simp [varied, hx, c, mul_comm]
  have eqD : fderiv ℝ (varied h g t) =ᶠ[𝓝 p] c • fderiv ℝ h := by
    filter_upwards [eq.fderiv (𝕜 := ℝ)] with x hx
    exact hx.trans (fderiv_const_smul (hh.differentiable (by decide) x) c)
  have hder := (hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide) p
  change Injective (fderiv ℝ (fderiv ℝ (varied h g t)) p)
  rw [eqD.fderiv_eq, fderiv_const_smul hder]
  exact fun u v huv => hm.hessian_injective hh hp.1 hp.2 (smul_right_injective _ (Real.exp_pos _).ne' huv)

/-- Every smooth slice knot bounds a transverse disk with nondegenerate
height critical points at pairwise distinct levels. -/
theorem exists_morse_slice_disk {J : Knot} (hJ : J.SmoothlySlice) :
    ∃ D : TransverseSliceDisk J,
      let h := fun p => (D.disk p).2
      let C := {p ∈ disk2 | fderiv ℝ h p = 0}
      C.Finite ∧ InjOn h C ∧ ∀ p ∈ C, Injective (fderiv ℝ (fderiv ℝ h) p) := by
  obtain ⟨A⟩ := Lib.TransverseDisks.exists_transverse_slice_disk hJ
  obtain ⟨B, _, hm, hfin⟩ := exists_morse_height A
  obtain ⟨D, hcrit, hsep, hess⟩ := exists_distinct_critical_values B hm
  exact ⟨D, hcrit.symm ▸ hfin, hsep, hess⟩

end Submission.Lib.MorseDisks
