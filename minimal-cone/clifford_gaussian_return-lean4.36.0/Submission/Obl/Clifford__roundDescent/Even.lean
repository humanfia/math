/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
import Submission.Obl.Clifford__roundDescent.Glue
import Submission.Obl.Clifford__roundDescent.Integral

/-! Squared radius descent with four parameters and estimates.
The radial identity and descent induction adapt LeanPool.NavierStokesAndEuler,
NavierStokes/EvenSmoothDescent.lean and NavierStokes/ParametricEvenDescent.lean
(neither is prebuilt). We track uniform bounds on the whole parameter disk. -/
noncomputable section
open Set Filter Submission.Lib.CliffordProfile Submission.Lib.CliffordElliptic
open scoped Topology ContDiff
namespace Submission.Obl.Clifford__roundDescent.Half

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Even (f : SpaceTime → V) := ∀ y : Y, Function.Even (fun r => f (r,y))

def descend (f : SpaceTime → V) (z : SpaceTime) := f (Real.sqrt z.1, z.2)

def radial (f : SpaceTime → V) (z : SpaceTime) := fderiv ℝ f z timeVector

def dil (z : SpaceTime × ℝ) : SpaceTime := (z.2 * z.1.1, z.1.2)

/-- The average of the second radial derivative, divided by two. This equals
the derivative with respect to squared radius and stays regular at zero. -/
def reduceRad (f : SpaceTime → V) : SpaceTime → V :=
  fun z => (1/2 : ℝ) • avgInt (radial (radial f) ∘ dil) z

def tang (f : SpaceTime → V) (z : SpaceTime) : Y →L[ℝ] V :=
  (fderiv ℝ f z).comp (.inr ℝ ℝ Y)

def nextD (f : SpaceTime → V) (z : SpaceTime) : SpaceTime →L[ℝ] V :=
  (ContinuousLinearMap.fst ℝ ℝ Y).smulRight (reduceRad f z) +
    (tang f z).comp (.snd ℝ ℝ Y)

variable {f : SpaceTime → V}

theorem sm_radial (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radial f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem sm_dil : ContDiff ℝ ∞ dil :=
  (contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd

theorem sm_nextD (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (nextD f) := by
  have hr : ContDiff ℝ ∞ (reduceRad f) :=
    (avgInt_smooth ((sm_radial (sm_radial hf)).comp sm_dil)).const_smul _
  have ht : ContDiff ℝ ∞ (tang f) := (hf.fderiv_right (by simp)).clm_comp contDiff_const
  exact (contDiff_const.smulRight hr).add (ht.clm_comp contDiff_const)

theorem radial_slice (hf : ContDiff ℝ ∞ f) (y : Y) :
    (fun t => radial f (t,y)) = deriv (fun t => f (t,y)) := by
  funext t
  exact (((hf.differentiable (by simp) (t,y)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv).symm

theorem reduce_slice (hf : ContDiff ℝ ∞ f) (y : Y) (r : ℝ) :
    reduceRad f (r,y) =
    (1/2 : ℝ) • ∫ t in (0 : ℝ)..1, deriv (deriv (fun s => f (s,y))) (t*r) := by
  rw [← radial_slice hf, ← radial_slice (sm_radial hf)]
  rfl

theorem even_nextD (hf : ContDiff ℝ ∞ f) (he : Even f) : Even (nextD f) := by
  intro y r
  have ht (t : ℝ) : tang f (t,y) = fderiv ℝ (fun b => f (t,b)) y :=
    (((hf.differentiable (by simp) (t,y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right t y)).fderiv).symm
  have htan : tang f (-r,y) = tang f (r,y) := by
    rw [ht,ht,show (fun b => f (-r,b)) = (fun b => f (r,b)) from funext (fun b => he b r)]
  have hrad : reduceRad f (-r,y) = reduceRad f (r,y) := by
    rw [reduce_slice hf,reduce_slice hf]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    have h := iteratedDeriv_comp_neg 2 (fun s => f (s,y)) (t*r)
    rw [show (fun s => f (-s,y)) = fun s => f (s,y) from funext (he y)] at h
    dsimp only
    rw [mul_neg]
    simpa [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] using h.symm
  simp only [nextD,hrad,htan]

theorem radial_eq [CompleteSpace V] (hf : ContDiff ℝ ∞ f) (he : Even f) (r : ℝ) (y : Y) :
    (2 * r) • reduceRad f (r,y) = radial f (r,y) := by
  let g := fun s : ℝ => f (s,y)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.prodMk contDiff_const)
  have h := deriv_comp_neg g 0
  rw [show (fun s => g (-s)) = g from funext (he y),neg_zero] at h
  have hz : deriv g 0 = 0 := by
    have : (2 : ℝ) • deriv g 0 = 0 := by
      rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have hd := (contDiff_infty_iff_deriv.mp hg).2
  rw [reduce_slice hf,smul_smul,show 2 * r * (1/2 : ℝ) = r by ring]
  change (r • ∫ t in (0 : ℝ)..1, deriv (deriv g) (t*r)) = _
  rw [intervalIntegral.smul_integral_comp_mul_right,zero_mul,one_mul,
    intervalIntegral.integral_deriv_eq_sub (fun _ _ => hd.differentiable (by simp) _)
      ((contDiff_infty_iff_deriv.mp hd).2.continuous.intervalIntegrable 0 r),hz,sub_zero]
  exact (congrFun (radial_slice hf y) r).symm

theorem desc_pos [CompleteSpace V] (hf : ContDiff ℝ ∞ f) (he : Even f)
    {z : SpaceTime} (hz : 0 < z.1) :
    HasFDerivAt (descend f) (descend (nextD f) z) z := by
  have hs := (Real.hasDerivAt_sqrt hz.ne').comp_hasFDerivAt z
    (hasFDerivAt_fst : HasFDerivAt (fun q : SpaceTime => q.1) (ContinuousLinearMap.fst ℝ ℝ Y) z)
  have hp := hs.prodMk (hasFDerivAt_snd : HasFDerivAt (fun q : SpaceTime => q.2)
    (ContinuousLinearMap.snd ℝ ℝ Y) z)
  let r := Real.sqrt z.1
  have h := (hf.differentiable (by simp) (r,z.2)).hasFDerivAt.comp z hp
  have hL : descend (nextD f) z = (fderiv ℝ f (r,z.2)).comp
      (((1 / (2 * r)) • ContinuousLinearMap.fst ℝ ℝ Y).prod (.snd ℝ ℝ Y)) := by
    apply ContinuousLinearMap.ext
    intro v
    change v.1 • reduceRad f (r,z.2) + fderiv ℝ f (r,z.2) (0,v.2) =
      fderiv ℝ f (r,z.2) ((1/(2*r))*v.1,v.2)
    rw [show ((1/(2*r))*v.1,v.2) = ((1/(2*r))*v.1) • timeVector + (0,v.2) by
          simp [timeVector], map_add,map_smul]
    change _ = _ • radial f (r,z.2) + _
    rw [← radial_eq hf he,smul_smul]
    have hn : r ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
    rw [show 1/(2*r)*v.1*(2*r) = v.1 by field_simp]
  rw [hL]
  exact h

theorem continuous_desc (hf : ContDiff ℝ ∞ f) : Continuous (descend f) :=
  hf.continuous.comp ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd)

theorem desc_deriv [CompleteSpace V] (hf : ContDiff ℝ ∞ f) (he : Even f)
    (z : SpaceTime) :
    HasFDerivWithinAt (descend f) (descend (nextD f) z) (future 0) z := by
  let s : Set SpaceTime := Ioi (0 : ℝ) ×ˢ univ
  have hd : DifferentiableOn ℝ (descend f) s :=
    fun q hq => (desc_pos hf he hq.1).differentiableAt.differentiableWithinAt
  have heq : fderiv ℝ (descend f) =ᶠ[𝓝[s] z] descend (nextD f) := by
    filter_upwards [self_mem_nhdsWithin] with q hq using (desc_pos hf he hq.1).fderiv
  have ht := ((continuous_desc (sm_nextD hf)).tendsto z).mono_left
      (nhdsWithin_le_nhds (s := s))
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv hd
    ((convex_Ioi 0).prod convex_univ) (isOpen_Ioi.prod isOpen_univ)
    (fun _ _ => (continuous_desc hf).continuousAt.continuousWithinAt) (ht.congr' heq.symm)
  simpa only [s,future,closure_prod_eq,closure_Ioi,closure_univ] using h

set_option synthInstance.maxSize 2048 in
theorem smooth_desc_nat (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {g : SpaceTime → F}, ContDiff ℝ ∞ g → Even g →
        ContDiffOn ℝ n (descend g) (future 0) := by
  induction n with
  | zero =>
    intro F _ _ _ g hg _
    exact contDiffOn_zero.mpr (continuous_desc hg).continuousOn
  | succ n ih =>
    intro F _ _ _ g hg he
    have hd := desc_deriv hg he
    have ha : ContDiffOn ℝ n (fderivWithin ℝ (descend g) (future 0)) (future 0) :=
      (ih (sm_nextD hg) (even_nextD hg he)).congr fun z hz =>
        (hd z).fderivWithin (future_uniqueDiff _ _ hz)
    simpa only [Nat.cast_add,Nat.cast_one] using
      (contDiffOn_succ_of_fderivWithin (fun z _ => (hd z).differentiableWithinAt) (by simp) ha)

theorem smooth_desc [CompleteSpace V] (hf : ContDiff ℝ ∞ f) (he : Even f) :
    ContDiffOn ℝ ∞ (descend f) (future 0) :=
  contDiffOn_infty.mpr fun n => smooth_desc_nat n hf he

variable {I : Type} {K : Set Y} {n : ℕ}

def box (K : Set Y) := Icc (-1 : ℝ) 1 ×ˢ K
def posBox (K : Set Y) := Icc (0 : ℝ) 1 ×ˢ K

theorem uj_nextD {F : I → SpaceTime → V} (hK : IsCompact K)
    (hs : ∀ i, ContDiff ℝ ∞ (F i)) (h : UJ (box K) (n+2) F) :
    UJ (box K) n (fun i => nextD (F i)) := by
  have h₁ : UJ (box K) (n+1) (fun i => radial (F i)) := h.dir le_rfl timeVector
  have h₂ : UJ (box K) n (fun i => radial (radial (F i))) := h₁.dir le_rfl timeVector
  have hd := UJ.fixed I n ((isCompact_Icc.prod hK).prod isCompact_Icc)
    (fun _ _ => sm_dil.contDiffAt) (K := box K ×ˢ Icc (0 : ℝ) 1)
  have hm : MapsTo dil (box K ×ˢ Icc (0 : ℝ) 1) (box K) := by
    rintro ⟨⟨r,y⟩,t⟩ ⟨⟨⟨h₁,h₂⟩,hy⟩,ht,ht'⟩
    change (t*r,y) ∈ Icc (-1 : ℝ) 1 ×ˢ K
    exact ⟨abs_le.mp (by rw [abs_mul,abs_of_nonneg ht]
                         exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans (abs_le.mpr ⟨h₁,h₂⟩)),hy⟩
  have hi := avgInt_uj (fun i => (sm_radial (sm_radial (hs i))).comp sm_dil)
    (hd.comp h₂ (fun _ => hm))
  have hr : UJ (box K) n (fun i => reduceRad (F i)) :=
    hi.linear ((1/2 : ℝ) • ContinuousLinearMap.id ℝ V)
  have ht : UJ (box K) n (fun i => tang (F i)) :=
    (h.diff (by omega : n+1 ≤ n+2)).linear ((ContinuousLinearMap.inr ℝ ℝ Y).precomp V)
  have hr' := hr.linear (ContinuousLinearMap.smulRightL ℝ SpaceTime V (.fst ℝ ℝ Y))
  have ht' := ht.linear ((ContinuousLinearMap.snd ℝ ℝ Y).precomp V)
  exact (hr'.pair ht').linear (ContinuousLinearMap.fst ℝ _ _ + ContinuousLinearMap.snd ℝ _ _)

theorem sqrt_mem {z : SpaceTime} (hz : z ∈ posBox K) : (Real.sqrt z.1, z.2) ∈ box K := by
  refine ⟨⟨by linarith [Real.sqrt_nonneg z.1], ?_⟩, hz.2⟩
  exact (Real.sqrt_le_one.mpr hz.1.2)

set_option synthInstance.maxSize 2048 in
theorem bound_desc (j : ℕ) (hK : IsCompact K) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f g : I → SpaceTime → F}, (∀ i, ContDiff ℝ ∞ (f i)) → (∀ i, Even (f i)) →
      UJ (box K) (2*j) f → (∀ i, ContDiff ℝ ∞ (g i)) →
      (∀ i, EqOn (g i) (descend (f i)) (future 0)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ posBox K, ‖iteratedFDeriv ℝ j (g i) x‖ ≤ C := by
  induction j with
  | zero =>
    intro F _ _ _ f g _ _ h _ he
    obtain ⟨C,hC,hb⟩ := h.bound 0 (by simp)
    refine ⟨C,hC,fun i z hz => ?_⟩
    rw [norm_iteratedFDeriv_zero, he i (show z ∈ future 0 from ⟨hz.1.1,mem_univ _⟩)]
    simpa only [norm_iteratedFDeriv_zero, descend] using hb i _ (sqrt_mem hz)
  | succ j ih =>
    intro F _ _ _ f g hf he h hg heq
    have he' (i) : EqOn (fderiv ℝ (g i)) (descend (nextD (f i))) (future 0) := by
      intro z hz
      have hd := (desc_deriv (hf i) (he i) z).congr' (heq i) hz
      exact (future_uniqueDiff 0 z hz).eq ((hg i).differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt hd
    rw [Nat.mul_succ] at h
    obtain ⟨C,hC,hb⟩ := ih (fun i => sm_nextD (hf i)) (fun i => even_nextD (hf i) (he i))
      (uj_nextD hK hf h) (fun i => (hg i).fderiv_right (by simp)) he'
    exact ⟨C,hC,fun i z hz => by rw [← norm_iteratedFDeriv_fderiv]; exact hb i z hz⟩

/-- Uniform bounds through order `2*n` in radius give bounds through order `n`
in squared radius, including the face. -/
theorem descend_family {F : I → SpaceTime → ℝ} (hK : IsCompact K)
    (hs : ∀ i, ContDiff ℝ ∞ (F i)) (he : ∀ i, Even (F i))
    (h : UJ (box K) (2*n) F) :
    ∃ g : I → SpaceTime → ℝ, (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ i, EqOn (g i) (descend (F i)) (future 0)) ∧ UJ (posBox K) n g := by
  choose g hg heq using fun i => extend (smooth_desc (hs i) (he i))
  refine ⟨g,hg,heq,fun i _ _ => (hg i).contDiffAt,fun j hj => ?_⟩
  simpa using bound_desc j hK hs he (h.mono (by omega : 2*j ≤ 2*n)) hg heq

end Submission.Obl.Clifford__roundDescent.Half
