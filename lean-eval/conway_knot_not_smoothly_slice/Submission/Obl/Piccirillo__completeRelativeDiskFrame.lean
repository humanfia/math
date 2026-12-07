import Mathlib
import ChallengeDeps
import Submission.Lib.SliceHandle

namespace Submission.Obl.Piccirillo__completeRelativeDiskFrame

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Filter Function Topology
open ContinuousLinearMap

private theorem extend_circle_values {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Plane → E) (hf : ∀ u ∈ circle1, ContDiffAt ℝ (⊤ : ℕ∞) f u) :
    ∃ g : Plane → E, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ p, ∃ u ∈ circle1, ∃ t ∈ Icc (0 : ℝ) 1, g p = (1-t) • f (1,0) + t • f u) ∧
      EqOn g f circle1 := by
  let mag (p : Plane) := p.1^2 + p.2^2
  let unit (p : Plane) := (Real.sqrt (mag p))⁻¹ • p
  have mag_pos {p : Plane} (hp : p ≠ 0) : 0 < mag p := by
    by_contra! h
    apply hp
    apply Prod.ext <;> dsimp [mag] at * <;> nlinarith only [h, sq_nonneg p.1, sq_nonneg p.2]
  have unit_mem {p : Plane} (hp : p ≠ 0) : unit p ∈ circle1 := by
    change ((Real.sqrt (mag p))⁻¹ * p.1)^2 + ((Real.sqrt (mag p))⁻¹ * p.2)^2 = 1
    rw [mul_pow,mul_pow,← mul_add, inv_pow, Real.sq_sqrt (mag_pos hp).le]
    exact inv_mul_cancel₀ (mag_pos hp).ne'
  have unit_eq {u : Plane} (hu : u ∈ circle1) : unit u = u := by
    change mag u = 1 at hu
    simp [unit, hu]
  have unit_smooth {p : Plane} (hp : p ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) unit p :=
    (((Real.contDiffAt_sqrt (mag_pos hp).ne').comp p
      (show ContDiffAt ℝ (⊤ : ℕ∞) mag p by dsimp [mag]; fun_prop)).inv
        (Real.sqrt_pos.mpr (mag_pos hp)).ne').smul contDiffAt_id
  have hu0 {u : Plane} (hu : u ∈ circle1) : u ≠ 0 := by
    rintro rfl
    norm_num [circle1] at hu
  let u₀ : Plane := (1,0)
  have hu₀ : u₀ ∈ circle1 := by norm_num [u₀,circle1]
  let k (p : Plane) := Real.smoothTransition (2 * mag p - 1)
  have sk : ContDiff ℝ (⊤ : ℕ∞) k := Real.smoothTransition.contDiff.comp (by dsimp [mag]; fun_prop)
  let g (p : Plane) : E := (1-k p) • f u₀ + k p • f (unit p)
  have flat : ∀ᶠ p in 𝓝 (0 : Plane), g p = f u₀ := by
    have cm : Continuous mag := by dsimp [mag]; fun_prop
    filter_upwards [cm.continuousAt.eventually_lt_const (show mag (0 : Plane) < 1/2 by norm_num [mag])]
      with p hp
    simp [g,k,Real.smoothTransition.zero_of_nonpos (show 2 * mag p - 1 ≤ 0 by linarith)]
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun p => ?_), fun p => ?_, fun u hu => ?_⟩
  · by_cases hp : p = 0
    · subst p
      exact contDiffAt_const.congr_of_eventuallyEq flat
    · exact ((contDiffAt_const.sub sk.contDiffAt).smul contDiffAt_const).add
        (sk.contDiffAt.smul ((hf _ (unit_mem hp)).comp p (unit_smooth hp)))
  · by_cases hp : p = 0
    · subst p
      exact ⟨u₀,hu₀,0,by norm_num,by simpa using flat.self_of_nhds⟩
    · exact ⟨unit p,unit_mem hp,k p,⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,rfl⟩
  · have hk : k u = 1 := Real.smoothTransition.one_of_one_le (by change mag u = 1 at hu; linarith)
    simp [g, hk, unit_eq hu]

private theorem extend_half_space_data (f : Plane → Plane × Plane)
    (hf : ∀ u ∈ circle1, ContDiffAt ℝ (⊤ : ℕ∞) f u) (hn : ∀ u ∈ circle1, (f u).2.2 ≠ 0) :
    ∃ g : Plane → Plane × Plane, ContDiff ℝ (⊤ : ℕ∞) g ∧
      (∀ p, (g p).2.2 ≠ 0) ∧ EqOn g f circle1 := by
  let u₀ : Plane := (1,0)
  have hu₀ : u₀ ∈ circle1 := by norm_num [u₀,circle1]
  obtain ⟨g,hg,hline,hb⟩ := extend_circle_values f hf
  refine ⟨g,hg,fun p => ?_,hb⟩
  obtain ⟨u,hu,t,ht,he⟩ := hline p
  let d (v : Plane) := (f v).2.2
  have pre : IsPreconnected circle1 := by
    let z (v : ℂ) : Plane := (v.re,v.im)
    have hdim : 1 < Module.finrank ℝ ℂ := by norm_num
    have hc := isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank hdim) (0 : ℂ) 1
    have im : z '' Metric.sphere (0 : ℂ) 1 = circle1 := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨v,hv,e⟩
        have hv' : ‖v‖ = 1 := by simpa using hv
        change x ^ 2 + y ^ 2 = 1
        have h := Complex.sq_norm v
        rw [hv'] at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        simpa [Complex.normSq_apply, pow_two] using h.symm
      · intro h
        refine ⟨⟨x,y⟩,?_,rfl⟩
        have normsq := Complex.sq_norm (⟨x,y⟩ : ℂ)
        change x ^ 2 + y ^ 2 = 1 at h
        simp [Complex.normSq_apply, ← sq] at normsq
        apply Metric.mem_sphere.mpr
        rw [dist_zero_right]
        nlinarith only [normsq,h,norm_nonneg (⟨x,y⟩ : ℂ)]
    exact im ▸ hc.image z (by dsimp [z]; fun_prop)
  have c : ContinuousOn d circle1 := fun v hv => (hf v hv).continuousAt.snd.snd.continuousWithinAt
  have between (a b : ℝ) (h : a ≤ b) : ∀ t ∈ Icc (0 : ℝ) 1, (1-t)*a + t*b ∈ Icc a b := by
    intro t ht
    constructor <;> nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)]
  rw [he]
  change (1-t)*d u₀ + t*d u ≠ 0
  have mem : (1-t)*d u₀ + t*d u ∈ d '' circle1 := by
    rcases le_total (d u₀) (d u) with hl | hr
    · exact (pre.intermediate_value hu₀ hu c) (between _ _ hl _ ht)
    · apply pre.intermediate_value hu hu₀ c
      have h := between _ _ hr (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      simpa only [sub_sub_cancel, add_comm] using h
  rcases mem with ⟨q,hq,e⟩
  exact e ▸ hn q hq

private theorem product_frame_invertible {C : Plane × Plane →L[ℝ] FourSpace} (hi : Injective C) :
    C.IsInvertible := by
  have dim : Module.finrank ℝ (Plane × Plane) = Module.finrank ℝ FourSpace := by
    norm_num [Module.finrank_prod, Plane, FourSpace, R3, finrank_euclideanSpace_fin]
  exact ⟨ContinuousLinearEquiv.ofBijective C (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hi)),rfl⟩

/-- Extend a tangent frame to smooth coordinates on the disk using radial transport. -/
private theorem disk_coordinates (A : Plane → Plane →L[ℝ] FourSpace)
    (hs : ContDiff ℝ (⊤ : ℕ∞) A) (hi : ∀ p ∈ disk2, Injective (A p)) :
    ∃ C : Plane → Plane × Plane →L[ℝ] FourSpace, ∀ p ∈ disk2,
      ContDiffAt ℝ (⊤ : ℕ∞) C p ∧ (C p).IsInvertible ∧ ∀ x, C p (x,0) = A p x := by
  have star (t : ℝ) (ht : t ∈ Icc 0 1) (p : Plane) (hp : p ∈ disk2) : t • p ∈ disk2 := by
    change (t * p.1)^2 + (t * p.2)^2 ≤ 1
    rw [mul_pow, mul_pow, ← mul_add]
    exact (mul_le_mul_of_nonneg_left hp (sq_nonneg t)).trans (by simpa using pow_le_one₀ (n := 2) ht.1 ht.2)
  obtain ⟨B,hB⟩ := Lib.SliceHandle.transport_frames Lib.SliceHandle.disk2_compact star A hs hi
  obtain ⟨M,hM⟩ := Lib.SliceHandle.complementary_frame (G := Plane)
    (by norm_num [Module.finrank_prod, Plane, FourSpace, R3, finrank_euclideanSpace_fin])
    (A 0) (hi 0 (by norm_num [disk2]))
  exact ⟨fun p => B p ∘L (A 0).coprod M, fun p hp => ⟨(hB p hp).1.clm_comp contDiffAt_const,
    product_frame_invertible ((hB p hp).2.1.comp hM), fun x => by simpa using (hB p hp).2.2 x⟩⟩

/-- Complete three independent columns on the disk, keeping them fixed. In coordinates
adapted to the first two columns, rotate the normal part of the third by a quarter turn. -/
private theorem three_column_coordinates
    (A : Plane → Plane →L[ℝ] FourSpace) (s : Plane → FourSpace)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hi : ∀ p ∈ disk2, Injective (A p))
    (hs : ∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) s p)
    (hn : ∀ p ∈ disk2, s p ∉ Set.range (A p)) :
    ∃ B : Plane → Plane × Plane →L[ℝ] FourSpace, ∀ p ∈ disk2,
      ContDiffAt ℝ (⊤ : ℕ∞) B p ∧ (B p).IsInvertible ∧
      ∀ a r, B p (a,(r,0)) = A p a + r • s p := by
  obtain ⟨C,hC⟩ := disk_coordinates A hA hi
  let z (p : Plane) := (C p).inverse (s p)
  have zact {p : Plane} (hp : p ∈ disk2) : C p (z p) = s p :=
    (hC p hp).2.1.self_apply_inverse _
  have nz {p : Plane} (hp : p ∈ disk2) : (z p).2 ≠ 0 := by
    intro he
    apply hn p hp
    refine ⟨(z p).1, ?_⟩
    rw [← (hC p hp).2.2, ← zact hp]
    congr 1
    exact Prod.ext rfl he.symm
  let j (p : Plane) : Plane × Plane := (0, (-(z p).2.2,(z p).2.1))
  let r₁ := fst ℝ ℝ ℝ ∘L snd ℝ Plane Plane
  let r₂ := snd ℝ ℝ ℝ ∘L snd ℝ Plane Plane
  let R (p : Plane) := (inl ℝ Plane Plane ∘L fst ℝ Plane Plane) +
    r₁.smulRight (z p) + r₂.smulRight (j p)
  have calcR (p : Plane) (v : Plane × Plane) :
      R p v = (v.1,0) + v.2.1 • z p + v.2.2 • j p := rfl
  refine ⟨fun p => C p ∘L R p, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · have sm : ContDiffAt ℝ (⊤ : ℕ∞) z p :=
      (((hC p hp).2.1.contDiffAt_map_inverse.comp p (hC p hp).1)).clm_apply (hs p hp)
    have sj : ContDiffAt ℝ (⊤ : ℕ∞) j p :=
      contDiffAt_const.prodMk ((sm.snd.snd.neg).prodMk sm.snd.fst)
    exact (hC p hp).1.clm_comp
      ((contDiffAt_const.add (contDiffAt_const.smulRight sm)).add (contDiffAt_const.smulRight sj))
  · apply product_frame_invertible
    apply (hC p hp).2.1.injective.comp
    apply (injective_iff_map_eq_zero (R p)).2
    rintro ⟨a,r,b⟩ h
    have h₁ := congrArg (fun w : Plane × Plane => w.2.1) h
    have h₂ := congrArg (fun w : Plane × Plane => w.2.2) h
    change 0 + r*(z p).2.1 + b*(-(z p).2.2) = 0 at h₁
    change 0 + r*(z p).2.2 + b*(z p).2.1 = 0 at h₂
    have full : (z p).2.1 ^ 2 + (z p).2.2 ^ 2 ≠ 0 := by
      intro e
      apply nz hp
      apply Prod.ext <;> change _ = (0 : ℝ) <;>
        nlinarith only [e, sq_nonneg (z p).2.1,sq_nonneg (z p).2.2]
    have hr : r = 0 := (mul_eq_zero.mp (show r * ((z p).2.1^2+(z p).2.2^2) = 0 by
      linear_combination (z p).2.1 * h₁ + (z p).2.2 * h₂)).resolve_right full
    have hb : b = 0 := (mul_eq_zero.mp (show b * ((z p).2.1^2+(z p).2.2^2) = 0 by
      linear_combination -(z p).2.2 * h₁ + (z p).2.1 * h₂)).resolve_right full
    subst r b
    simpa [calcR] using h
  · intro a r
    simp [calcR,(hC p hp).2.2,zact hp]

/-- A nonzero normal section with the prescribed first boundary column extends to a full
frame matching both columns. In the coordinates of the three-column frame, the fourth
coordinate of the missing boundary vector has constant sign. -/
theorem extend_relative_frame
    (A L : Plane → Plane →L[ℝ] FourSpace) (s : Plane → FourSpace)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hi : ∀ p ∈ disk2, Injective (A p))
    (hL : ∀ u ∈ circle1, ContDiffAt ℝ (⊤ : ℕ∞) L u ∧ Injective ((A u).coprod (L u)))
    (hs : ∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) s p)
    (hn : ∀ p ∈ disk2, s p ∉ Set.range (A p))
    (hb : ∀ u ∈ circle1, s u = L u (1,0)) :
    ∃ N : Plane → Plane →L[ℝ] FourSpace,
      (∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) N p) ∧
      (∀ p ∈ disk2, Injective ((A p).coprod (N p))) ∧ ∀ u ∈ circle1, N u = L u := by
  obtain ⟨B,hB⟩ := three_column_coordinates A s hA hi hs hn
  let f (u : Plane) := (B u).inverse (L u (0,1))
  have hd {u : Plane} (hu : u ∈ circle1) : u ∈ disk2 := (show u.1^2+u.2^2=1 from hu).le
  have he {u : Plane} (hu : u ∈ circle1) : B u (f u) = L u (0,1) :=
    (hB u (hd hu)).2.1.self_apply_inverse _
  obtain ⟨g, hg, hgn, hgb⟩ := extend_half_space_data f (fun u hu =>
    (((hB u (hd hu)).2.1.contDiffAt_map_inverse.comp u (hB u (hd hu)).1)).clm_apply
      ((hL u hu).1.clm_apply contDiffAt_const)) (by
    intro u hu hzero
    have eq : f u = ((f u).1,((f u).2.1,0)) := Prod.ext rfl (Prod.ext rfl hzero)
    have h := (congrArg (B u) eq).symm.trans (he hu)
    rw [(hB u (hd hu)).2.2, hb u hu, ← map_smul] at h
    have wrong := (hL u hu).2 (a₁ := ((f u).1,(f u).2.1 • (1,0)))
      (a₂ := (0,(0,1))) (by simpa only [coprod_apply,map_zero,zero_add] using h)
    have := congrArg (fun z : Plane × Plane => z.2.2) wrong
    simp at this)
  let N (p : Plane) := (fst ℝ ℝ ℝ).smulRight (s p) + (snd ℝ ℝ ℝ).smulRight (B p (g p))
  have neval (p : Plane) (v : Plane) : N p v = v.1 • s p + v.2 • B p (g p) := rfl
  refine ⟨N, fun p hp => (contDiffAt_const.smulRight (hs p hp)).add
    (contDiffAt_const.smulRight ((hB p hp).1.clm_apply hg.contDiffAt)), fun p hp => ?_, fun u hu => ?_⟩
  · apply (injective_iff_map_eq_zero _).2
    rintro ⟨a,r,b⟩ h
    have eq : B p ((a,(r,0)) + b • g p) = B p 0 := by
      simpa [map_add,map_smul,(hB p hp).2.2, coprod_apply,neval,add_assoc] using h
    have xy := (hB p hp).2.1.injective eq
    have e := congrArg (fun q : Plane × Plane => q.2.2) xy
    have hzero : b * (g p).2.2 = 0 := by simpa using e
    obtain rfl := (mul_eq_zero.mp hzero).resolve_right (hgn p)
    simpa using xy
  · apply ContinuousLinearMap.ext
    rintro ⟨x,y⟩
    rw [neval, hb u hu, hgb hu, he hu, ← map_smul, ← map_smul, ← map_add]
    simp

/-- Smooth a continuous transverse section while retaining the prescribed boundary values.
Approximate its difference from a smooth boundary extension by a function with smaller
support. This keeps the difference zero on the circle. -/
theorem extend_relative_frame_of_continuous
    (A L : Plane → Plane →L[ℝ] FourSpace) (s : Plane → FourSpace)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A) (hi : ∀ p ∈ disk2, Injective (A p))
    (hL : ∀ u ∈ circle1, ContDiffAt ℝ (⊤ : ℕ∞) L u ∧ Injective ((A u).coprod (L u)))
    (hs : ContinuousOn s disk2) (hn : ∀ p ∈ disk2, s p ∉ Set.range (A p))
    (hb : ∀ u ∈ circle1, s u = L u (1,0)) :
    ∃ N : Plane → Plane →L[ℝ] FourSpace,
      (∀ p ∈ disk2, ContDiffAt ℝ (⊤ : ℕ∞) N p) ∧
      (∀ p ∈ disk2, Injective ((A p).coprod (N p))) ∧ ∀ u ∈ circle1, N u = L u := by
  let mag (p : Plane) := p.1^2 + p.2^2
  let clip (p : Plane) := (max 1 (Real.sqrt (mag p)))⁻¹ • p
  have sits (p : Plane) (hp : p ∈ disk2) : clip p = p := by
    have h : Real.sqrt (mag p) ≤ 1 := Real.sqrt_le_one.mpr hp
    simp [clip, max_eq_left h]
  have maps (p : Plane) : clip p ∈ disk2 := by
    by_cases hp : p ∈ disk2
    · simpa only [sits p hp] using hp
    have h : 1 < mag p := lt_of_not_ge hp
    have hm : 1 < Real.sqrt (mag p) := lt_of_not_ge (fun h' => hp (Real.sqrt_le_one.mp h'))
    change ((max 1 (Real.sqrt (mag p)))⁻¹ * p.1)^2 + ((max 1 (Real.sqrt (mag p)))⁻¹ * p.2)^2 ≤ 1
    rw [max_eq_right hm.le,mul_pow,mul_pow,← mul_add,inv_pow,Real.sq_sqrt (by linarith)]
    exact (inv_mul_cancel₀ (show mag p ≠ 0 by linarith)).le
  let S := s ∘ clip
  have cc : Continuous clip := by
    have cm : Continuous (fun p : Plane => max 1 (Real.sqrt (mag p))) := by dsimp [mag]; fun_prop
    exact (cm.inv₀ (fun p => (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')).smul continuous_id
  have cs : Continuous S := hs.comp_continuous cc maps
  obtain ⟨C,hC⟩ := disk_coordinates A hA hi
  have nz (p : Plane) (hp : p ∈ disk2) : ((C p).inverse (S p)).2 ≠ 0 := by
    intro he
    have e : (C p).inverse (S p) = (((C p).inverse (S p)).1,0) := Prod.ext rfl he
    have e' := congrArg (C p) e
    rw [(hC p hp).2.1.self_apply_inverse, (hC p hp).2.2] at e'
    exact hn p hp ⟨_,by simpa [S,sits p hp] using e'.symm⟩
  have good : ∀ᶠ v in 𝓝 (0 : FourSpace), ∀ p ∈ disk2, ((C p).inverse (S p + v)).2 ≠ 0 := by
    apply Lib.SliceHandle.disk2_compact.eventually_forall_of_forall_eventually
    intro p hp
    have invs := ((hC p hp).2.1.contDiffAt_map_inverse.comp p (hC p hp).1).continuousAt
    have applied : ContinuousAt (fun q : FourSpace × Plane =>
        (C q.2).inverse (S q.2 + q.1)) (0,p) :=
      (invs.comp_of_eq continuousAt_snd rfl).clm_apply ((cs.comp continuous_snd).continuousAt.add continuousAt_fst)
    exact applied.snd.eventually_ne (by simpa using nz p hp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp good
  obtain ⟨E, se, _, he⟩ := extend_circle_values (fun u => L u (1,0)) (fun u hu =>
    (hL u hu).1.clm_apply contDiffAt_const)
  obtain ⟨g,sg,approx,supp⟩ := Continuous.exists_contDiff_approx (⊤ : ℕ∞) (cs.sub se.continuous)
    continuous_const (fun _ => hε)
  apply extend_relative_frame A L (fun p => E p + g p) hA hi hL (fun p _ => (se.add sg).contDiffAt) _ _
  · intro p hp
    have hv : E p + g p - S p ∈ Metric.ball 0 ε := by
      rw [Metric.mem_ball,dist_zero_right]
      have e : E p + g p - S p = g p - (S p - E p) := by abel
      rw [e]
      exact approx p
    have w := hball hv p hp
    rw [add_sub_cancel] at w
    rintro ⟨a,ha⟩
    rw [← ha, ← (hC p hp).2.2, (hC p hp).2.1.inverse_apply_self] at w
    exact w rfl
  · intro u hu
    have hdu : u ∈ disk2 := (show u.1^2+u.2^2=1 from hu).le
    have hg0 : g u = 0 := by
      rw [← notMem_support]
      apply mt (@supp u)
      simp [Function.mem_support, S,sits u hdu, he hu, hb u hu]
    rw [hg0,add_zero,he hu]

end Submission.Obl.Piccirillo__completeRelativeDiskFrame

theorem Submission.Piccirillo.completeRelativeDiskFrame : ∀ (A L : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (LeanEval.KnotTheory.R3 × ℝ)) (s : (ℝ × ℝ) → (LeanEval.KnotTheory.R3 × ℝ)), ContDiff ℝ (⊤ : ℕ∞) A → (∀ p ∈ LeanEval.KnotTheory.disk2, Function.Injective (A p)) → (∀ u ∈ LeanEval.KnotTheory.circle1, ContDiffAt ℝ (⊤ : ℕ∞) L u ∧ Function.Injective ((A u).coprod (L u))) → ContinuousOn s LeanEval.KnotTheory.disk2 → (∀ p ∈ LeanEval.KnotTheory.disk2, s p ∉ Set.range (A p)) → (∀ u ∈ LeanEval.KnotTheory.circle1, s u = L u (1, 0)) → ∃ N : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (LeanEval.KnotTheory.R3 × ℝ), (∀ p ∈ LeanEval.KnotTheory.disk2, ContDiffAt ℝ (⊤ : ℕ∞) N p) ∧ (∀ p ∈ LeanEval.KnotTheory.disk2, Function.Injective ((A p).coprod (N p))) ∧ ∀ u ∈ LeanEval.KnotTheory.circle1, N u = L u :=
  Submission.Obl.Piccirillo__completeRelativeDiskFrame.extend_relative_frame_of_continuous
