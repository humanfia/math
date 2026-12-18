import Submission.Lib.CliffordEven.Moments

/-! # Reflection of a smooth function and of its derivatives

Derivatives in the first coordinate change the moment index, while
tangential derivatives preserve it. -/
open Set Filter Metric
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordEven.Seeley

abbrev Plane := ℝ × ℝ
abbrev Space := ℝ × Plane
def pos := {z : Space | 0 ≤ z.1}
def neg := {z : Space | z.1 ≤ 0}
def lower := {z : Space | z.1 < 0}

theorem positive_unique : UniqueDiffOn ℝ pos := by
  apply uniqueDiffOn_convex (convex_halfSpace_ge
    (ContinuousLinearMap.fst ℝ ℝ Plane).isLinear 0)
  exact ⟨(1,0),mem_interior_iff_mem_nhds.mpr
    (continuous_fst.continuousAt (Ici_mem_nhds (show (0:ℝ) < 1 by norm_num)))⟩

theorem lower_open : IsOpen lower := isOpen_lt continuous_fst continuous_const
theorem lower_convex : Convex ℝ lower :=
  convex_halfSpace_lt (ContinuousLinearMap.fst ℝ ℝ Plane).isLinear 0

theorem lower_closure : closure lower = neg := by
  rw [show lower = Iio (0:ℝ) ×ˢ (univ : Set Plane) by ext; simp [lower],
    closure_prod_eq,closure_Iio,closure_univ]
  ext
  simp [neg]

def normal : Space →L[ℝ] Space := (ContinuousLinearMap.fst ℝ ℝ Plane).prod 0
def parallel : Space →L[ℝ] Space := (0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ Plane)
def flip (i : Index) := node i • normal + parallel

theorem flip_apply (i : Index) (z : Space) : flip i z = (node i*z.1,z.2) := by
  change node i • ((z.1,0) : Space) + (0,z.2) = _
  simp

theorem flip_pos (i : Index) {z : Space} (hz : z ∈ neg) : flip i z ∈ pos := by
  rw [flip_apply]
  exact mul_nonneg_of_nonpos_of_nonpos ((node_neg i).trans (by norm_num)) hz

theorem flip_norm (i : Index) : ‖flip i‖ ≤ |node i| := by
  have hn : 1 ≤ |node i| := by linarith [node_neg i,neg_le_abs (node i)]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) ?_
  intro z
  rw [flip_apply,Prod.norm_def,Real.norm_eq_abs,abs_mul]
  exact max_le (mul_le_mul_of_nonneg_left (norm_fst_le z) (abs_nonneg _))
    ((norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg _) hn))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}

structure Ready (f : Space → F) : Prop where
  smooth : ContDiffOn ℝ ∞ f pos
  vanish : ∀ z, 2 < z.1 → f z = 0

def D (f : Space → F) := fderivWithin ℝ f pos

def part (P : Space →L[ℝ] Space) (f : Space → F) (z : Space) := (D f z).comp P

theorem Ready.diff (h : Ready f) : Ready (D f) := by
  refine ⟨h.smooth.fderivWithin positive_unique (by simp),?_⟩
  intro z hz
  have he : f =ᶠ[𝓝 z] fun _ => (0:F) := by
    filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds hz)] with y hy using h.vanish y hy
  have hm : pos ∈ 𝓝 z :=
    continuous_fst.continuousAt (Ici_mem_nhds (by linarith : 0 < z.1))
  rw [D,fderivWithin_of_mem_nhds hm,he.fderiv_eq]
  simp

theorem Ready.part (h : Ready f) (P : Space →L[ℝ] Space) : Ready (part P f) := by
  refine ⟨h.diff.smooth.clm_comp contDiffOn_const,?_⟩
  intro z hz
  rw [Seeley.part,h.diff.vanish z hz]
  rfl

theorem Ready.bound (h : Ready f) (r : ℝ) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ pos, ‖z.2‖ ≤ r → ‖f z‖ ≤ b := by
  let K := Icc (0:ℝ) 2 ×ˢ closedBall (0 : Plane) r
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hs : K ⊆ pos := fun _ h => h.1.1
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn (h.smooth.continuousOn.mono hs)
  refine ⟨max b 0, le_max_right _ _,?_⟩
  intro z hz ht
  rcases le_or_gt z.1 2 with hv | hv
  · exact (hb z ⟨⟨hz,hv⟩,by simpa [Metric.mem_closedBall] using ht⟩).trans (le_max_left _ _)
  · rw [h.vanish z hv,norm_zero]
    exact le_max_right _ _

def coeff (m : ℕ) (i : Index) := weight i * node i^m

theorem coeff_summable (m : ℕ) (b : ℝ) : Summable (fun i => |coeff m i| * b) :=
  (moments m).summable.abs.mul_right b

def term (m : ℕ) (f : Space → F) (i : Index) (z : Space) : F :=
  coeff m i • f (flip i z)

def reflect (m : ℕ) (f : Space → F) (z : Space) : F :=
  if 0 ≤ z.1 then f z else ∑' i, term m f i z

theorem pos_eq (m : ℕ) (f : Space → F) : EqOn (reflect m f) f pos :=
  fun _ hz => ite_eq_left hz

theorem neg_eq (m : ℕ) (f : Space → F) :
    EqOn (reflect m f) (fun z => ∑' i, term m f i z) neg := by
  intro z hz
  rcases (show z.1 ≤ 0 from hz).lt_or_eq with h | h
  · exact ite_eq_right h.not_ge
  rw [pos_eq m f (show z ∈ pos from h.ge)]
  have he (i : Index) : flip i z = z := by
    rw [flip_apply]
    exact Prod.ext (by simp [h]) rfl
  simp only [term,he,coeff,((moments m).smul_const (f z)).tsum_eq,one_smul]

theorem Ready.terms (h : Ready f) (m : ℕ) (R : ℝ) :
    ∃ u : Index → ℝ, Summable u ∧ ∀ i, ∀ z ∈ neg, ‖z‖ ≤ R → ‖term m f i z‖ ≤ u i := by
  obtain ⟨b,_,hb⟩ := h.bound R
  refine ⟨_,coeff_summable m b,?_⟩
  intro i z hz ht
  rw [term,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (hb _ (flip_pos i hz) (by rw [flip_apply]; exact (norm_snd_le z).trans ht)) (abs_nonneg _)

variable [CompleteSpace F]

theorem Ready.series (h : Ready f) (m : ℕ) {z : Space} (hz : z ∈ neg) :
    HasSum (fun i => term m f i z) (reflect m f z) := by
  obtain ⟨u,hu,ht⟩ := h.terms m ‖z‖
  rw [neg_eq m f hz]
  exact (Summable.of_norm_bounded hu (fun i => ht i z hz le_rfl)).hasSum

theorem Ready.reflect_cont (h : Ready f) (m : ℕ) : Continuous (reflect m f) := by
  have hp : ContinuousOn (reflect m f) pos := h.smooth.continuousOn.congr (pos_eq m f)
  have hn : ContinuousOn (reflect m f) neg := by
    apply ContinuousOn.congr _ (neg_eq m f)
    intro z hz
    let R := ‖z‖ + 1
    have hR : z ∈ ball 0 R := by simp [R]
    obtain ⟨u,hu,ht⟩ := h.terms m R
    refine (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hR))).mp ?_
    have hi (i : Index) : ContinuousOn (term m f i) (neg ∩ ball 0 R) :=
      continuousOn_const.smul
        (h.smooth.continuousOn.comp (flip i).continuous.continuousOn
          (fun _ h => flip_pos i h.1))
    exact (continuousOn_tsum hi hu (fun i w hw =>
      ht i w hw.1 (by simpa [mem_ball] using
        (show dist w 0 ≤ R from (mem_ball.mp hw.2).le)))) _ ⟨hz,hR⟩
  have he : pos ∪ neg = univ := eq_univ_of_forall fun z => le_total 0 z.1
  have hc := hp.union_of_isClosed hn (isClosed_le continuous_const continuous_fst)
    (isClosed_le continuous_fst continuous_const)
  rwa [he,continuousOn_univ] at hc

def differential (m : ℕ) (f : Space → F) (z : Space) :=
  reflect (m+1) (part normal f) z + reflect m (part parallel f) z

def termD (m : ℕ) (f : Space → F) (i : Index) (z : Space) :=
  term (m+1) (part normal f) i z + term m (part parallel f) i z

omit [CompleteSpace F] in
theorem pos_differential (m : ℕ) (f : Space → F) {z : Space} (hz : z ∈ pos) :
    differential m f z = D f z := by
  rw [differential,pos_eq _ _ hz,pos_eq _ _ hz]
  apply ContinuousLinearMap.ext
  intro v
  change (D f z) (normal v) + (D f z) (parallel v) = D f z v
  rw [← map_add]
  change (D f z) ((v.1,0) + ((0,v.2) : Space)) = D f z v
  simp

omit [CompleteSpace F] in
theorem Ready.term_hderiv (h : Ready f) (m : ℕ) (i : Index) {z : Space} (hz : z ∈ lower) :
    HasFDerivAt (term m f i) (termD m f i z) z := by
  have hz' : 0 < (flip i z).1 := by
    rw [flip_apply]
    exact mul_pos_of_neg_of_neg (lt_of_le_of_lt (node_neg i) (by norm_num)) hz
  have hm : pos ∈ 𝓝 (flip i z) := continuous_fst.continuousAt (Ici_mem_nhds hz')
  have hd : HasFDerivAt f (D f (flip i z)) (flip i z) :=
    (h.smooth.differentiableOn (by simp) _ hz'.le).hasFDerivWithinAt.hasFDerivAt hm
  have he := (hd.comp z (flip i).hasFDerivAt).const_smul (coeff m i)
  have hb : termD m f i z = coeff m i • (D f (flip i z)).comp (flip i) := by
    apply ContinuousLinearMap.ext
    intro v
    change coeff (m+1) i • (D f (flip i z) (normal v)) +
      coeff m i • (D f (flip i z) (parallel v)) =
      coeff m i • (D f (flip i z) (node i • normal v + parallel v))
    rw [map_add,map_smul,smul_add,smul_smul,coeff,coeff,pow_succ,mul_assoc]
  rw [hb]
  exact he

omit [CompleteSpace F] in
theorem Ready.termD_bound (h : Ready f) (m : ℕ) (R : ℝ) :
    ∃ u : Index → ℝ, Summable u ∧ ∀ i, ∀ z ∈ neg, ‖z‖ ≤ R → ‖termD m f i z‖ ≤ u i := by
  obtain ⟨u,hu,h₁⟩ := (h.part normal).terms (m+1) R
  obtain ⟨v,hv,h₂⟩ := (h.part parallel).terms m R
  exact ⟨_,hu.add hv,fun i z hz hr =>
    (norm_add_le _ _).trans (add_le_add (h₁ i z hz hr) (h₂ i z hz hr))⟩

theorem Ready.negative (h : Ready f) (m : ℕ) {z : Space} (hz : z ∈ lower) :
    HasFDerivAt (reflect m f) (differential m f z) z := by
  let R := ‖z‖+1
  let s := lower ∩ ball (0:Space) R
  have hs : IsOpen s := lower_open.inter isOpen_ball
  have hc : IsPreconnected s := (lower_convex.inter (convex_ball 0 R)).isPreconnected
  have hz' : z ∈ s := ⟨hz,by simp [R]⟩
  have ht : z ∈ neg := (show z.1 < 0 from hz).le
  obtain ⟨u,hu,hm⟩ := h.termD_bound m R
  have hd := hasFDerivAt_tsum_of_isPreconnected (f := term m f) (f' := termD m f) hu hs hc
    (fun i _ hy => h.term_hderiv m i hy.1)
    (fun i y hy => hm i y (show y.1 < 0 from hy.1).le
      (by simpa using (mem_ball.mp hy.2).le))
    hz' (h.series m ht).summable hz'
  have he : HasSum (fun i => termD m f i z) (differential m f z) :=
    ((h.part normal).series (m+1) ht).add ((h.part parallel).series m ht)
  rw [he.tsum_eq] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [lower_open.mem_nhds hz] with y hy
  exact neg_eq m f (show y.1 < 0 from hy).le

theorem Ready.reflect_deriv (h : Ready f) (m : ℕ) (z : Space) :
    HasFDerivAt (reflect m f) (differential m f z) z := by
  have hc : Continuous (differential m f) :=
    ((h.part normal).reflect_cont (m+1)).add ((h.part parallel).reflect_cont m)
  have hd : DifferentiableOn ℝ (reflect m f) lower :=
    fun _ hy => (h.negative m hy).differentiableAt.differentiableWithinAt
  have ht : Tendsto (fderiv ℝ (reflect m f)) (𝓝[lower] z) (𝓝 (differential m f z)) := by
    apply (hc.continuousWithinAt (x := z) (s := lower)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (h.negative m hy).fderiv.symm
  have hn := hasFDerivWithinAt_closure_of_tendsto_fderiv hd lower_convex lower_open
    (fun _ _ => (h.reflect_cont m).continuousWithinAt) ht
  rw [lower_closure] at hn
  rcases lt_or_ge z.1 0 with hz|hz
  · exact h.negative m hz
  have hp : HasFDerivWithinAt (reflect m f) (differential m f z) pos z := by
    rw [pos_differential m f hz]
    exact ((h.smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt).congr
      (pos_eq m f) (pos_eq m f hz)
  have he : pos ∪ neg = univ := eq_univ_of_forall fun x => le_total 0 x.1
  exact hasFDerivWithinAt_univ.mp (he ▸ hp.union hn)

theorem reflect_smooth_aux (n : ℕ) :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {g : Space → V}, Ready g → ∀ m, ContDiff ℝ n (reflect m g) := by
  induction n with
  | zero =>
    intro V _ _ _ g h m
    exact contDiff_zero.mpr (h.reflect_cont m)
  | succ n ih =>
    intro V _ _ _ g h m
    have hd : fderiv ℝ (reflect m g) = differential m g :=
      funext fun z => (h.reflect_deriv m z).fderiv
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv,hd]
    exact ⟨fun z => (h.reflect_deriv m z).differentiableAt,by simp,
      (ih (h.part normal) (m+1)).add (ih (h.part parallel) m)⟩

theorem Ready.reflect_smooth (h : Ready f) (m : ℕ) : ContDiff ℝ ∞ (reflect m f) :=
  contDiff_infty.mpr fun n => reflect_smooth_aux n h m

/-- Seeley extension across the plane z.1 = 0. No compact support or
bounds at infinity are assumed on the given function. -/
theorem extend (h : ContDiffOn ℝ ∞ f pos) :
    ∃ w : Space → F, ContDiff ℝ ∞ w ∧ EqOn w f pos := by
  let g : Space → F := fun z => Real.smoothTransition (2-z.1) • f z
  have hr : Ready g := by
    refine ⟨(Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_fst)).contDiffOn.smul h,?_⟩
    intro z hz
    simp [g, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hz.le)]
  let w : Space → F := fun z => if z.1 ≤ 0 then reflect 0 g z else f z
  refine ⟨w,contDiff_iff_contDiffAt.mpr fun z => ?_,?_⟩
  · rcases le_or_gt z.1 0 with hz | hz
    · apply (hr.reflect_smooth 0).contDiffAt.congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt (Iio_mem_nhds
        (show z.1 < 1 by linarith))] with y hy
      dsimp only [w]
      split_ifs with a
      · rfl
      rw [pos_eq 0 g (le_of_not_ge a)]
      have h' : y.1 < 1 := hy
      simp [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-y.1)]
    · apply (h.contDiffAt (x := z) (continuous_fst.continuousAt (Ici_mem_nhds hz))).congr_of_eventuallyEq
      filter_upwards [continuous_fst.continuousAt (Ioi_mem_nhds hz)] with y hy
      exact ite_eq_right (show 0 < y.1 from hy).not_ge
  · intro z hz
    dsimp only [w]
    split_ifs with h₁
    · rw [pos_eq 0 g hz]
      simp [g, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2-z.1)]
    · rfl

end Submission.Lib.CliffordEven.Seeley
