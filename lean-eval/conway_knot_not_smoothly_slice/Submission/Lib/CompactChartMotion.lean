-- Adapted from: here:o051
import Mathlib

/-! Extension of a smooth path of equal-dimensional charts on a compact subset. -/

namespace Submission.Lib.CompactChartMotion

open Set Filter Function
open scoped NNReal Topology ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]

/-- A small Lipschitz perturbation of the identity is a global smooth diffeomorphism. -/
theorem smooth_displacement {v : F → F} {c : ℝ≥0} (hc : c < 1)
    (hv : LipschitzWith c v) (sv : ContDiff ℝ ∞ v) :
    ∃ e : F ≃ₜ F, (∀ x, e x = x + v x) ∧ ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm := by
  let f (x : F) := x + v x
  let I := ContinuousLinearEquiv.refl ℝ F
  have app : ApproximatesLinearOn f (I : F →L[ℝ] F) univ c := by
    intro x _ y _
    change ‖(x+v x)-(y+v y)-(x-y)‖ ≤ _
    rw [show (x+v x)-(y+v y)-(x-y) = v x-v y by abel]
    simpa only [dist_eq_norm] using hv.dist_le_mul x y
  let e := app.toHomeomorph f (.inr (by simpa [I] using hc))
  have sf : ContDiff ℝ ∞ f := contDiff_id.add sv
  have inj (x) : Injective (fderiv ℝ f x) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    have df := ((hasFDerivAt_id x (𝕜 := ℝ)).add (sv.differentiable (by decide) x).hasFDerivAt).fderiv
    change fderiv ℝ (id + v) x u = 0 at hu
    rw [df] at hu
    change u + fderiv ℝ v x u = 0 at hu
    by_contra hn
    have he : fderiv ℝ v x u = -u := eq_neg_of_add_eq_zero_right hu
    have bound := (fderiv ℝ v x).le_opNorm u
    rw [he,norm_neg] at bound
    exact (lt_irrefl ‖u‖) <| bound.trans_lt <|
      (mul_lt_mul_of_pos_right ((norm_fderiv_le_of_lipschitz ℝ hv).trans_lt
        (show (c:ℝ)<1 from hc)) (norm_pos_iff.mpr hn)).trans_eq (one_mul _)
  let D (x) := ContinuousLinearEquiv.ofBijective (fderiv ℝ f x) (LinearMap.ker_eq_bot.mpr (inj x))
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_of_injective (f := (fderiv ℝ f x).toLinearMap) (inj x)))
  exact ⟨e,fun _ => rfl,sf,e.contDiff_symm (f₀' := D) (fun x => (sf.differentiable (by decide) x).hasFDerivAt) sf⟩

omit [FiniteDimensional ℝ F] [Nontrivial F] in
private theorem small_slices (D : ℝ × F → F) (sd : ContDiff ℝ ∞ D) (L : Set F) (cl : IsCompact L)
    (supported : ∀ t, EqOn (fun x => D (t,x)) 0 Lᶜ) {t : ℝ} (base : ∀ x, D (t,x) = 0) :
    ∀ᶠ s in 𝓝 t, LipschitzWith (1/2 : ℝ≥0) (fun x => D (s,x)) := by
  let A := ContinuousLinearMap.inr ℝ ℝ F
  let grad (p : ℝ × F) := (fderiv ℝ D p).comp A
  have cg : Continuous grad := (sd.continuous_fderiv (by decide)).clm_comp continuous_const
  have fd (s : ℝ) (x : F) : fderiv ℝ (fun y => D (s,y)) x = grad (s,x) := by
    exact ((sd.differentiable (by decide) (s,x)).hasFDerivAt.comp x
      ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))).fderiv
  have z (x : F) : grad (t,x) = 0 := by rw [← fd]; simp_rw [base]; simp
  have openG : IsOpen {p : ℝ × F | ‖grad p‖ < 1/2} := isOpen_lt cg.norm continuous_const
  obtain ⟨O,_,o,_,hO,hL,good⟩ := generalized_tube_lemma (isCompact_singleton (x:=t)) cl openG (by
    rintro ⟨_,x⟩ ⟨rfl,hx⟩
    simp [z])
  filter_upwards [o.mem_nhds (hO (mem_singleton t))] with s hs
  apply lipschitzWith_of_nnNorm_fderiv_le (sd.comp (contDiff_const.prodMk contDiff_id) |>.differentiable (by decide))
  intro x
  by_cases hx : x ∈ L
  · have h : ‖grad (s,x)‖ < 1/2 := good (show (s,x) ∈ _ ×ˢ _ from ⟨hs,hL hx⟩)
    exact_mod_cast (fd s x ▸ h.le : ‖fderiv ℝ (fun y => D (s,y)) x‖ ≤ 1/2)
  · have ev : (fun y => D (s,y)) =ᶠ[𝓝 x] (0 : F → F) :=
      Filter.mem_of_superset (cl.isClosed.isOpen_compl.mem_nhds hx) fun y hy => supported s hy
    change ‖fderiv ℝ (fun y => D (s,y)) x‖₊ ≤ 1/2
    rw [ev.fderiv_eq]
    simp

/-- A compact part of a smooth chart family can be carried from time zero to
time one by an ambient diffeomorphism supported in a prescribed open region.
If the family preserves a linear coordinate, so does the diffeomorphism. -/
theorem extend_on_compact (H : ℝ → E → F) (sH : ContDiff ℝ ∞ (uncurry H))
    (K : Set E) (kc : IsCompact K) (O : Set F) (oo : IsOpen O)
    (inside : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (H t) K O)
    (π : F →L[ℝ] ℝ) (fixed : ∀ t x, π (H t x) = π (H 0 x))
    (charts : ∀ t ∈ Icc (0:ℝ) 1, ∃ e : OpenPartialHomeomorph E F, K ⊆ e.source ∧
      EqOn e (H t) e.source ∧ ContDiffOn ℝ ∞ e.symm e.target) :
    ∃ d : F ≃ₜ F, ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ d.symm ∧ EqOn d id Oᶜ ∧
      (∀ x, π (d x) = π x) ∧ ∀ x ∈ K, d (H 0 x) = H 1 x := by
  let P (t s : ℝ) := ∃ d : F ≃ₜ F, ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ d.symm ∧ EqOn d id Oᶜ ∧
    (∀ x, π (d x) = π x) ∧ ∀ x ∈ K, d (H t x) = H s x
  have trans (t s q : ℝ) (p : P t s) (r : P s q) : P t q := by
    obtain ⟨b,sb,ib,fb,pb,eb⟩ := p
    obtain ⟨c,sc,ic,fc,pc,ec⟩ := r
    exact ⟨b.trans c,sc.comp sb,ib.comp ic,fun x hx => by change c (b x) = x; rw [fb hx]; exact fc hx,
      fun x => (pc _).trans (pb x),fun x hx => by change c (b _) = _; rw [eb x hx,ec x hx]⟩
  have symm (t s : ℝ) (p : P t s) : P s t := by
    obtain ⟨b,sb,ib,fb,pb,eb⟩ := p
    exact ⟨b.symm,ib,sb,fun x hx => b.symm_apply_eq.mpr (fb hx).symm,
      fun x => (pb (b.symm x)).symm.trans (by rw [b.apply_symm_apply]),
      fun x hx => b.symm_apply_eq.mpr (eb x hx).symm⟩
  apply isPreconnected_Icc.induction₂ P _ (fun t s q _ _ _ => trans t s q) (fun t s _ _ => symm t s)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  intro t ht
  obtain ⟨e,ks,ef,se⟩ := charts t ht
  let B := e '' K
  have bc : IsCompact B := kc.image_of_continuousOn (e.continuousOn.mono ks)
  have bsub : B ⊆ e.target ∩ O := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨e.map_source (ks hx),ef (ks hx) ▸ inside t ht hx⟩
  obtain ⟨L,cl,BL,LU⟩ := exists_compact_between bc (e.open_target.inter oo) bsub
  obtain ⟨β,sβ,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior bc.isClosed BL
  let D (p : ℝ × F) := β p.2 • (H p.1 (e.symm p.2) - p.2)
  have suppD (s) : EqOn (fun x => D (s,x)) 0 Lᶜ := by
    intro x hx
    have hb := notMem_support.mp (supp ▸ fun h => hx (interior_subset h))
    simp [D,hb]
  have sd : ContDiff ℝ ∞ D := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hy : p.2 ∈ e.target
    · exact (sβ.contDiffAt.comp p contDiffAt_snd).smul
        ((sH.contDiffAt.comp p (contDiffAt_fst.prodMk ((se.contDiffAt
          (e.open_target.mem_nhds hy)).comp p contDiffAt_snd))).sub contDiffAt_snd)
    · have notL : p.2 ∉ L := fun h => hy (LU h).1
      apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [(cl.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds notL] with q hq
      exact suppD q.1 hq
  have slice {y : F} (hy : y ∈ e.target) : H t (e.symm y) = y :=
    (ef (e.map_target hy)).symm.trans (e.right_inv hy)
  have zero (y : F) : D (t,y) = 0 := by
    by_cases h : y ∈ L
    · simp [D,slice (LU h).1]
    · exact suppD t h
  filter_upwards [(small_slices D sd L cl suppD zero).filter_mono nhdsWithin_le_nhds] with s lip
  obtain ⟨d,eq,sf,si⟩ := smooth_displacement (by norm_num : (1/2 : ℝ≥0)<1) lip
    (sd.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨d,sf,si,fun x hx => by simp [eq,show D (s,x) = 0 from suppD s (fun h => hx (LU h).2)],?_,?_⟩
  · intro x
    by_cases h : x ∈ L
    · have pv := (fixed s (e.symm x)).trans (fixed t (e.symm x)).symm
      rw [slice (LU h).1] at pv
      simp [eq,D,pv]
    · simp [eq,show D (s,x) = 0 from suppD s h]
  · intro x hx
    have he : H t x = e x := (ef (ks hx)).symm
    have hb : β (e x) = 1 := (one _).mp (mem_image_of_mem _ hx)
    rw [eq,he]
    simp [D,hb,e.left_inv (ks hx)]

end
end Submission.Lib.CompactChartMotion
