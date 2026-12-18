import Submission.Obl.Clifford__closedOfPhysicalEstimates.Cap

/-! # Eliminating extraneous domain components in a smooth extension

Suppose the physical jets have converged on a strip with a continuous
endpoint function. No convergence of the extensions off the strip is
required. The oriented upper face is outgoing, hence the signed gap is
strictly positive immediately beyond it. A cutoff beyond that collar
eliminates all other components without changing the germ on the strip. -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordGraph
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch

open Cap (arc radius)
abbrev Endpoints := ℝ → ℝ
def region (c : Endpoints) := {z : Base | radius z ∈ Icc (0:ℝ) 1 ∧ |z.2| ≤ c (radius z)}
def height (g : Scalar) (s r y : ℝ) := s * g (arc r y) - (r - y^2)
def speed (g : Scalar) (s r y : ℝ) := s * fderiv ℝ g (arc r y) (-2*y,1) + 2*y

structure Data (g : Scalar) (s : ℝ) (c : Endpoints) : Prop where
  odd : SmoothOdd g
  sign : |s| = 1
  cont : Continuous c
  nonneg : ∀ r ∈ Icc (0:ℝ) 1, 0 ≤ c r
  inner : region c ⊆ domain g
  edge : ∀ r ∈ Icc (0:ℝ) 1, height g s r (c r) = 0
  outward : ∀ r ∈ Icc (0:ℝ) 1, 0 < speed g s r (c r)

variable {g : Scalar} {s : ℝ} {c : Endpoints} {z : Base}

theorem height_d (hg : ContDiff ℝ ∞ g) (s r t : ℝ) :
    HasDerivAt (height g s r) (speed g s r t) t := by
  have ht := hasDerivAt_id' t
  have hd : HasDerivAt (arc r) (-2*t,1) t := by
    simpa [arc] using! ((ht.fun_pow 2).const_sub r).prodMk ht
  have he := (((hg.differentiable (by simp) (arc r t)).hasFDerivAt.comp_hasDerivAt t
    hd).const_mul s).sub ((ht.fun_pow 2).const_sub r)
  simpa [height,speed,Function.comp_def] using! he

theorem Data.collar (h : Data g s c) :
    ∃ d : ℝ, 0 < d ∧ ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Ioc (c r) (c r + d),
      0 < height g s r t := by
  let T := fun r => (r,c r)
  have hc : IsCompact (T '' Icc (0:ℝ) 1) :=
    isCompact_Icc.image (continuous_id.prodMk h.cont)
  have hd := h.odd.1.continuous_fderiv (by simp)
  have ha : Continuous (fun z : Base => arc z.1 z.2) := by unfold arc; fun_prop
  have hs : Continuous (fun z : Base => speed g s z.1 z.2) :=
    (continuous_const.mul ((hd.comp ha).clm_apply
      ((continuous_const.mul continuous_snd).prodMk continuous_const))).add
      (continuous_const.mul continuous_snd)
  have ho : IsOpen {z : Base | 0 < speed g s z.1 z.2} := isOpen_lt continuous_const hs
  obtain ⟨d,hp,hm⟩ := hc.exists_cthickening_subset_open ho
    (by rintro _ ⟨r,hr,rfl⟩; exact h.outward r hr)
  refine ⟨d,hp,fun r hr t ht => ?_⟩
  have hf : Continuous (height g s r) :=
    continuous_iff_continuousAt.mpr fun y => (height_d h.odd.1 s r y).continuousAt
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope (height g s r) (speed g s r) ht.1 hf.continuousOn
    (fun x _ => height_d h.odd.1 s r x)
  have hdist : dist ((r,y) : Base) (T r) ≤ d := by
    rw [dist_eq_norm,Prod.norm_def]
    simpa [T,hp.le,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hy.1)] using
      (show y - c r ≤ d by linarith only [hy.2,ht.2])
  have hv : 0 < speed g s r y :=
    hm (a := (r,y)) (mem_cthickening_of_dist_le (r,y) (T r) d _ (mem_image_of_mem T hr) hdist)
  rw [he,h.edge _ hr,sub_zero] at hv
  exact (div_pos_iff_of_pos_right (sub_pos.mpr ht.1)).mp hv

/-- A one-sided correction identically zero up to and slightly beyond the edge. -/
theorem Data.barrier (h : Data g s c) :
    ∃ b : Scalar, ContDiff ℝ ∞ b ∧
      (∀ z : Base, z.2 ≤ c (radius z) → b =ᶠ[𝓝 z] fun _ => 0) ∧
      ∀ z : Base, radius z ∈ Icc (0:ℝ) 1 → c (radius z) < z.2 → z.1 < s * g z + b z := by
  obtain ⟨d,hd,hc⟩ := h.collar
  let F := fun z : Base => z.2 - c (radius z)
  have hf : Continuous F := continuous_snd.sub (h.cont.comp
    (continuous_fst.add (continuous_snd.pow 2)))
  have ho : IsOpen {z | d/2 < F z} := isOpen_lt continuous_const hf
  have hl : IsClosed {z | d ≤ F z} := isClosed_le continuous_const hf
  obtain ⟨u,hu,hm,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hl
    (fun _ hz => (half_lt_self hd).trans_le hz)
  let b := fun z : Base => u z * (1 + (s * g z - z.1)^2)
  refine ⟨b,hu.mul (contDiff_const.add
    (((contDiff_const.mul h.odd.1).sub contDiff_fst).pow 2)),?_,?_⟩
  · intro z hz
    have hz' : F z < d/2 := (sub_nonpos.mpr hz).trans_lt (half_pos hd)
    filter_upwards [hf.continuousAt (Iio_mem_nhds hz')] with w hw
    have hw' : w ∉ Function.support u := by rw [hs]; exact (show F w < d/2 from hw).not_gt
    simp [b,Function.notMem_support.mp hw']
  · intro z hr hy
    rcases le_or_gt d (F z) with hz|hz
    · have hu' : u z = 1 := (he z).mp hz
      simp only [b,hu',one_mul]
      nlinarith only [sq_nonneg (s*g z-z.1+1/2)]
    · have hb : 0 ≤ b z :=
        mul_nonneg (hm (mem_range_self z)).1 (by positivity)
      have hh := hc _ hr z.2 ⟨hy,by unfold F at hz; linarith only [hz]⟩
      have he' : arc (radius z) z.2 = z := Prod.ext (add_sub_cancel_right _ _) rfl
      rw [height,he',radius,add_sub_cancel_right] at hh
      linarith only [hb,hh]

theorem radius_turn (z : Base) : radius (turn z) = radius z := by
  simp [radius,turn]

theorem Data.patch (h : Data g s c) :
    ∃ G : Scalar, SmoothOdd G ∧ domain G = region c ∧ ∀ z ∈ region c, G =ᶠ[𝓝 z] g := by
  obtain ⟨b,hb,hz,hp⟩ := h.barrier
  let G : Scalar := fun z => g z + s * (b z - b (turn z))
  have ht : ContDiff ℝ ∞ turn := contDiff_fst.prodMk contDiff_snd.neg
  have hG : SmoothOdd G := by
    refine ⟨h.odd.1.add (contDiff_const.mul (hb.sub (hb.comp ht))),fun z => ?_⟩
    simp only [G,h.odd.2,show turn (turn z) = z by simp [turn]]
    ring
  have he (z : Base) (hw : z ∈ region c) : G =ᶠ[𝓝 z] g := by
    have h₁ := hz z ((le_abs_self _).trans hw.2)
    have h₂ := hz (turn z) (by rw [radius_turn]; exact (neg_le_abs _).trans hw.2)
    filter_upwards [h₁, ht.continuous.continuousAt.eventually h₂] with w hw₁ hw₂
    change b (turn w) = 0 at hw₂
    simp [G,hw₁,hw₂]
  have hu (z : Base) (hw : z ∈ domain G) : z.2 ≤ c (radius z) := by
    have hr : radius z ∈ Icc (0:ℝ) 1 :=
      ⟨add_nonneg ((abs_nonneg _).trans hw.1) (sq_nonneg _),hw.2⟩
    by_contra! hy
    have h₁ : b (turn z) = 0 :=
      (hz (turn z) (by rw [radius_turn]; change -z.2 ≤ _; linarith [h.nonneg _ hr])).self_of_nhds
    have h₂ : s * G z ≤ z.1 :=
      (le_abs_self _).trans (by rw [abs_mul,h.sign,one_mul]; exact hw.1)
    have h₃ : s^2 = 1 := by rw [← sq_abs,h.sign,one_pow]
    simp only [G,h₁,sub_zero,mul_add,← mul_assoc,← sq,h₃,one_mul] at h₂
    exact (hp _ hr hy).not_ge h₂
  refine ⟨G,hG,Set.Subset.antisymm ?_ ?_,he⟩
  · intro z hw
    have hw' : turn z ∈ domain G := by
      refine ⟨?_,(radius_turn z).le.trans hw.2⟩
      rw [hG.2,abs_neg]
      exact hw.1
    have ht' := hu _ hw'
    rw [radius_turn] at ht'
    exact ⟨⟨add_nonneg ((abs_nonneg _).trans hw.1) (sq_nonneg _),hw.2⟩,
      abs_le.mpr ⟨neg_le.mp ht',hu _ hw⟩⟩
  · intro z hw
    exact ⟨by rw [(he _ hw).self_of_nhds]; exact (h.inner hw).1,hw.1.2⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
