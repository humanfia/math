import Submission.Obl.Clifford__gaussianProfile.Zoom

/-! # Selection of a cylinder at a fixed derivative scale -/
open Set Filter Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {u : Field E} {a R B : ℝ} {o p : E × ℝ}
open Submission.Obl.Clifford__displacementMixedBounds.Parabolic (dx dx_cut)

theorem mag_cont (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : E × ℝ => ‖iteratedFDeriv ℝ n (cut f p.2) p.1‖) := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact hf.continuous.norm
  | succ n ih =>
    let g := dx (fun _ : Unit => f) ()
    have hg : ContDiff ℝ ∞ g := (hf.fderiv_right (by simp)).clm_comp contDiff_const
    have he (s : ℝ) : cut g s = fderiv ℝ (cut f s) := by
      funext x
      exact dx_cut (u := fun _ : Unit => f) () (x,s) hf.contDiffAt
    simpa only [he,norm_iteratedFDeriv_fderiv] using ih hg

def size (u : Field E) (p : E × ℝ) := max (mag 2 u p) (Real.sqrt (mag 3 u p))

theorem size_nonneg (u : Field E) (p : E × ℝ) : 0 ≤ size u p :=
  le_max_of_le_left (norm_nonneg _)

theorem size_zoom (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : E × ℝ) :
    size (zoom o a u) p = a * size u (shrink o a p) := by
  rw [size,size,zoom_mag hu ha o p 1,zoom_mag hu ha o p 2,pow_one,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le,mul_max_of_nonneg _ _ ha.le]

omit [NormedSpace ℝ E] in
theorem mem_box : p ∈ box E R ↔ 0 ≤ p.2 ∧ ‖p‖ ≤ R := by
  change (p.1 ∈ closedBall 0 R ∧ p.2 ∈ Icc 0 R) ↔ _
  rw [mem_closedBall_zero_iff,mem_Icc,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₂,h₁,by linarith,h₃⟩
  · rintro ⟨h₁,h₂,_,h₃⟩
    exact ⟨h₂,h₁,h₃⟩

def score (R : ℝ) (u : Field E) (p : E × ℝ) := (R-‖p‖) * size u p

structure Peak (R : ℝ) (u : Field E) (C : ℝ) (o : E × ℝ) (a : ℝ) : Prop where
  inside : o ∈ box E R
  pos : 0 < a
  le : a ≤ 1
  small : C*a < R-‖o‖
  maps : MapsTo (shrink o a) (box E 1) (box E R)
  norm : size (zoom o a u) 0 = 1
  upper : ∀ p ∈ box E 1, size (zoom o a u) p ≤ 2

theorem select_peak [FiniteDimensional ℝ E] {C : ℝ} (hc : 2 ≤ C) (hr : R ≤ C)
    (hu : ContDiff ℝ ∞ u) (hp : p ∈ box E R) (hl : C < score R u p) :
    ∃ o a, Peak R u C o a := by
  have hcont : Continuous (score R u) :=
    (continuous_const.sub continuous_norm).mul ((mag_cont 2 hu).max (mag_cont 3 hu).sqrt)
  have hk : IsCompact (box E R) := (isCompact_closedBall ..).prod isCompact_Icc
  obtain ⟨o,ho,hm⟩ := hk.exists_isMaxOn ⟨p,hp⟩ hcont.continuousOn
  have he : C < (R-‖o‖) * size u o := hl.trans_le (hm hp)
  have hd : 0 < R-‖o‖ := by
    by_contra! hd
    linarith [mul_nonpos_of_nonpos_of_nonneg hd (size_nonneg u o)]
  have hq : 1 < size u o := by
    by_contra! hq
    linarith [mul_le_of_le_one_right hd.le hq,norm_nonneg o]
  let a := (size u o)⁻¹
  have hs := zero_lt_one.trans hq
  have ha : 0 < a := inv_pos.mpr hs
  have hle : a ≤ 1 := inv_le_one_of_one_le₀ hq.le
  have hab : C*a < R-‖o‖ := by rwa [show a = _ from rfl,← div_eq_mul_inv,div_lt_iff₀ hs]
  have h₂ : 2*a ≤ R-‖o‖ := (mul_le_mul_of_nonneg_right hc ha.le).trans hab.le
  have hh (x : E × ℝ) (hx : x ∈ box E 1) :
      R-‖o‖ ≤ 2*(R-‖shrink o a x‖) := by
    linarith [norm_le_norm_sub_add (shrink o a x) o,shrink_small ha hle o hx]
  have hmem : MapsTo (shrink o a) (box E 1) (box E R) := by
    intro x hx
    exact mem_box.mpr ⟨add_nonneg (mem_box.mp ho).1 (mul_nonneg (sq_nonneg _) hx.2.1),
      by linarith [hh x hx]⟩
  refine ⟨o,a,ho,ha,hle,hab,hmem,?_,?_⟩
  · rw [size_zoom hu ha,shrink_zero]
    exact inv_mul_cancel₀ hs.ne'
  intro x hx
  rw [size_zoom hu ha,show a = (size u o)⁻¹ from rfl,inv_mul_le_iff₀ hs]
  apply le_of_mul_le_mul_left _ hd
  have hm' : score R u (shrink o a x) ≤ score R u o := hm (hmem hx)
  unfold score at hm'
  linarith [mul_le_mul_of_nonneg_right (hh x hx) (size_nonneg u (shrink o a x))]

variable {I : Type} {q : Model E T} {t : I → T} {v : I → Field E} {b d : ℝ} {K : Set E}

theorem size_bounds {C : ℝ} (h₁ : ‖oneJet (cut u p.2) p.1‖ ≤ C) (h₂ : size u p ≤ d)
    (j : ℕ) (hj : j ≤ 3) : mag j u p ≤ max C (max d (d^2)) := by
  rw [Prod.norm_def,max_le_iff] at h₁
  rw [size,max_le_iff] at h₂
  have hh : mag 3 u p ≤ d^2 := (Real.sqrt_le_iff.mp h₂.2).2
  interval_cases j
  · rw [mag,norm_iteratedFDeriv_zero]
    exact h₁.1.trans (le_max_left _ _)
  · rw [mag,norm_iteratedFDeriv_one]
    exact h₁.2.trans (le_max_left _ _)
  · exact h₂.1.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem low_model (q : Model E T) :
    ∃ C : ℝ, ∀ z ∈ q.K, ‖z.2.2‖ ≤ C :=
  q.compact.exists_bound_of_continuousOn (f := fun z => z.2.2)
    (continuous_snd.snd.continuousOn)

theorem low_three (hs : ∀ i, Solves q R (t i) (v i))
    (hK : K ⊆ closedBall 0 R) (hb : b ≤ R)
    (hh : ∀ i, ∀ p ∈ box E R, size (v i) p ≤ d) :
    UJ K 3 (sections 0 b v) := by
  obtain ⟨C,hC⟩ := low_model q
  refine ⟨fun i x _ => (cut_smooth (hs i.1).sm i.2.val).contDiffAt (x := x),
    fun j hj => ⟨max C (max d (d^2)),le_max_of_le_right (le_max_of_le_right (sq_nonneg _)),?_⟩⟩
  intro i x hx
  have hp : (x,i.2.val) ∈ box E R := ⟨hK hx,i.2.property.1,i.2.property.2.trans hb⟩
  simp only [Pi.one_apply,mul_one]
  change mag j (v i.1) (x,i.2.val) ≤ _
  have h₀ := hC (state (t i.1) (v i.1) (x,i.2.val)) ((hs i.1).mem hp)
  exact size_bounds (p := (x,i.2.val)) (u := v i.1) (C := C) (d := d) h₀ (hh i.1 _ hp) j hj

variable [FiniteDimensional ℝ E]

def FlatAt (u : Field E) (ε : ℝ) :=
  ∀ x ∈ closedBall (0:E) 1, ‖fderiv ℝ (cut u 0) x - fderiv ℝ (cut u 0) 0‖ ≤ ε

theorem flat_limit {ε : ℕ → ℝ} {t : ℕ → T} {v : ℕ → Field E}
    (hs : ∀ i, Solves q 1 (t i) (v i))
    (hh : ∀ i, ∀ p ∈ box E 1, size (v i) p ≤ 2)
    (hε : Tendsto ε atTop (𝓝 0)) (hflat : ∀ i, FlatAt (v i) (ε i)) :
    ∃ i, size (v i) 0 < 1 := by
  let K := closedBall (0:E) (3/4)
  let L := closedBall (0:E) (1/2)
  have hk : IsCompact K := isCompact_closedBall ..
  have hl : IsCompact L := isCompact_closedBall ..
  have hK : K ⊆ ball (0:E) 1 := closedBall_subset_ball (by norm_num)
  have hL : L ⊆ closedBall (0:E) 1 := closedBall_subset_closedBall (by norm_num)
  have hi : L ⊆ interior K := (closedBall_subset_ball (by norm_num : (1:ℝ)/2 < 3/4)).trans
    (interior_maximal ball_subset_closedBall isOpen_ball)
  have h0 : (0:E) ∈ interior L :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by norm_num))
  have h3 := low_three hs (hK.trans ball_subset_closedBall) le_rfl hh
  have h4 : UJ L 4 (sections 0 0 v) :=
    boost zero_lt_one hs hk hK hl hi zero_lt_one le_rfl le_rfl h3
  let f (i : ℕ) := fderiv ℝ (cut (v i) 0)
  have hsm (i) : ContDiff ℝ ∞ (f i) :=
    (cut_smooth (hs i).sm 0).fderiv_right (by simp)
  have hmem (i : ℕ) : state (t i) (v i) 0 ∈ q.K := (hs i).mem (box_zero E zero_le_one)
  obtain ⟨z,_,k,hk',ht⟩ := q.compact.tendsto_subseq hmem
  have hv : Tendsto (fun i => f (k i) 0) atTop (𝓝 z.2.2.2) := ht.snd_nhds.snd_nhds.snd_nhds
  have he : TendstoUniformlyOn (f ∘ k) (fun _ => z.2.2.2) atTop L := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    have ht' := (hε.comp hk'.tendsto_atTop).add (hv.dist (tendsto_const_nhds (x := z.2.2.2)))
    filter_upwards [ht'.eventually (gt_mem_nhds (show 0 + dist z.2.2.2 z.2.2.2 < δ by simpa))]
      with i hi x hx
    rw [dist_comm]
    exact lt_of_le_of_lt ((dist_triangle _ (f (k i) 0) _).trans
      (add_le_add_left (show dist (f (k i) x) (f (k i) 0) ≤ ε (k i) by
        rw [dist_eq_norm]; exact hflat _ _ (hL hx)) _)) hi
  have hbd (j : ℕ) (hj : j ≤ 3) : ∃ C : ℝ, ∀ i, ∀ x ∈ L, ‖iteratedFDeriv ℝ j (f (k i)) x‖ ≤ C := by
    obtain ⟨C,_,h⟩ := UJ.bound h4 (j+1) (by omega)
    refine ⟨C,fun i x hx => ?_⟩
    unfold f
    rw [norm_iteratedFDeriv_fderiv]
    exact h (k i,⟨0,le_rfl,le_rfl⟩) x hx
  choose! M hM using hbd
  have hjet := Submission.Obl.Clifford__collocationCompactness.uniformJets
    hl (convex_closedBall ..) ⟨0,h0⟩ (Eventually.of_forall fun i => hsm (k i))
    contDiff_const he (m := 2) (M := M)
    (fun j hj => Eventually.of_forall fun i => hM j hj i)
  have hsmall (j : ℕ) (h : j = 1 ∨ j = 2) :
      Tendsto (fun i => mag (j+1) (v (k i)) 0) atTop (𝓝 0) := by
    have hv' := ((hjet j (by omega)).tendsto_at (interior_subset h0)).norm
    rw [iteratedFDeriv_const_of_ne (by omega : j ≠ 0),Pi.zero_apply,norm_zero] at hv'
    simp only [f,norm_iteratedFDeriv_fderiv] at hv'
    exact hv'
  have ht' : Tendsto (fun i => size (v (k i)) 0) atTop (𝓝 0) := by
    simpa only [size,Real.sqrt_zero,max_self] using!
      (hsmall 1 (Or.inl rfl)).max (hsmall 2 (Or.inr rfl)).sqrt
  obtain ⟨i,hi'⟩ := (ht'.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨k i,hi'⟩

theorem threshold (q : Model E T) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t u, Solves q 1 t u →
      (∀ p ∈ box E 1, size u p ≤ 2) → FlatAt u ε → size u 0 < 1 := by
  by_contra! h
  have he (i : ℕ) := h (1 / ((i:ℝ) + 1)) (by positivity)
  choose t v hs hh hf hp using he
  obtain ⟨i,hi⟩ := flat_limit hs hh tendsto_one_div_add_atTop_nhds_zero_nat hf
  exact hi.not_ge (hp i)

def Flat (R ε : ℝ) (u : Field E) : Prop :=
  ∀ x ∈ box E R, ∀ y ∈ box E R, x.2 = y.2 →
    ‖fderiv ℝ (cut u x.2) x.1 - fderiv ℝ (cut u y.2) y.1‖ ≤ ε

theorem size_estimate (q : Model E T) (hB : 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → ∀ (t : T) (u : Field E), Solves q R t u →
      (∀ x ∈ box E R, ‖fderiv ℝ u x‖ ≤ B) → Flat R ε u →
        ∀ x ∈ box E (R/2), size u x ≤ (max 2 R)/(R/2) := by
  obtain ⟨ε,he,hε⟩ := threshold (q.scaled B)
  refine ⟨ε,he,fun R hR t u hs hb hf p hp => ?_⟩
  have hp' : p ∈ box E R := mem_box.mpr
    ⟨(mem_box.mp hp).1,(mem_box.mp hp).2.trans (half_le_self hR.le)⟩
  rw [le_div_iff₀ (half_pos hR),mul_comm]
  have hd : R/2 ≤ R - ‖p‖ := by linarith [(mem_box.mp hp).2]
  refine (mul_le_mul_of_nonneg_right hd (size_nonneg u p)).trans ?_
  by_contra! h
  obtain ⟨o,a,hp⟩ := select_peak (le_max_left 2 R) (le_max_right 2 R) hs.sm hp' h
  have hz := hs.zoomed hp.pos hp.le hb hB hp.inside hp.maps
  suffices FlatAt (zoom o a u) ε from (hε _ _ hz hp.upper this).ne hp.norm
  intro x hx
  rw [dx_zoom hs.sm hp.pos]
  have hx' : (x,(0:ℝ)) ∈ box E 1 := ⟨hx,le_rfl,zero_le_one⟩
  have h0 := hp.maps (box_zero E zero_le_one)
  exact hf (shrink o a (x,0)) (hp.maps hx') (shrink o a 0) h0 rfl

omit [FiniteDimensional ℝ E] in
theorem Solves.mono {t : T} (h : Solves q R t u) (hR : b ≤ R) : Solves q b t u := by
  have hsub : box E b ⊆ box E R := fun _ hx =>
    mem_box.mpr ⟨(mem_box.mp hx).1,(mem_box.mp hx).2.trans hR⟩
  exact ⟨h.sm,h.mem.mono_left hsub,fun _ hx => h.pde _ (hsub hx)⟩

theorem all_spatial (hs : ∀ i, Solves q R (t i) (v i))
    (hh : ∀ i, ∀ p ∈ box E R, size (v i) p ≤ d)
    (hR : 0 < R) (j : ℕ) (hk : IsCompact K) (hK : K ⊆ ball 0 R) (hb : b < R) :
    UJ K j (sections 0 b v) := by
  induction j generalizing K b with
  | zero => exact (low_three hs (hK.trans ball_subset_closedBall) hb.le hh).mono (by decide)
  | succ j ih =>
    by_cases hj : j+1 ≤ 3
    · exact (low_three hs (hK.trans ball_subset_closedBall) hb.le hh).mono hj
    obtain ⟨L,hl,hkl,hL⟩ := exists_compact_between hk isOpen_ball hK
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    exact boost hR hs hl hL hk hkl ha ha'.le (by omega) (ih hl hL ha')

end Submission.Obl.Clifford__gaussianProfile.Regularity
