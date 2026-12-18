import Submission.Obl.Clifford__displacementSpatialBounds.Time

/-! # A one-sided interior estimate on a closed cylinder -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L : Set E} {a b d c : ℝ} {n : ℕ}
    {A : I × Icc a b → E → Symb E} {u : I → E × ℝ → ℝ}

def sections {F : Type} (a b : ℝ) (u : I → E × ℝ → F) (i : I × Icc a b) :=
  cut (u i.1) i.2

def views (I : Type) (a b : ℝ) (φ : E × ℝ → ℝ) (i : I × Icc a b) := cut φ i.2

theorem section_bounds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : I → E × ℝ → F} (hk : IsCompact K) (h : UJ (K ×ˢ Icc a b) n f) :
    UJ K n (sections a b f) := by
  have ht := UJ.param (I := I × Icc a b) K n isCompact_Icc
    (p := fun i => i.2.val) (fun i => i.2.property)
  have hx := UJ.fixed (I × Icc a b) n hk (p := id) (fun _ _ => contDiffAt_id)
  have hh : UJ (K ×ˢ Icc a b) n (fun i : I × Icc a b => f i.1) := by
    refine ⟨fun _ => h.sm _,fun j hj => ?_⟩
    obtain ⟨R,hR,hr⟩ := h.bd j hj
    exact ⟨R,hR,fun _ => hr _⟩
  have he := UJ.comp (hx.pair ht) hh (fun i _ hz => ⟨hz,i.2.property⟩)
  exact he

theorem localizer (hA : Uniform A K c) (hk : IsCompact K)
    {φ : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ φ) (hr : ∀ z, φ z ∈ Icc (0:ℝ) 1) :
    ∃ N : ℝ, Localizer A K (views I a b φ) (views I a b (change φ)) N := by
  obtain ⟨M,hM,hA'⟩ := hA.upper
  have hφ := section_bounds hk (UJ.fixed I 1 (hk.prod (isCompact_Icc (a := a) (b := b)))
    (p := φ) (fun _ _ => hf.contDiffAt))
  have hφ' := section_bounds hk (UJ.fixed I 2 (hk.prod (isCompact_Icc (a := a) (b := b)))
    (p := fun p => φ p * φ p) (fun _ _ => hf.contDiffAt.mul hf.contDiffAt))
  have hψ : ContDiff ℝ ∞ (change φ) :=
    (contDiff_const.mul hf).mul
      ((ContinuousLinearMap.apply ℝ ℝ (0,1)).contDiff.comp (hf.fderiv_right (by simp)))
  obtain ⟨R,hR,hr'⟩ := UJ.bound (hφ.diff le_rfl) 0 le_rfl
  obtain ⟨D,hD,hd⟩ := UJ.bound ((hφ'.diff le_rfl).diff le_rfl) 0 le_rfl
  obtain ⟨W,hW,hw⟩ := UJ.bound (UJ.fixed I 0 (hk.prod (isCompact_Icc (a := a) (b := b)))
    (p := change φ) (fun _ _ => hψ.contDiffAt)) 0 le_rfl
  refine ⟨R+M*D+W,⟨by positivity,hφ.sm,fun _ _ _ => hr _,?_,?_⟩⟩
  · intro i x hx
    have ht := hr' i x hx
    rw [norm_iteratedFDeriv_zero] at ht
    exact ht.trans (by nlinarith)
  intro i x hx
  have ht := hd i x hx
  rw [norm_iteratedFDeriv_zero] at ht
  have hb := hw i.1 (x,i.2.val) ⟨hx,i.2.property⟩
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at hb
  refine le_trans (b := -(M*D) + -W) (by linarith only [hR]) (add_le_add ?_
    (neg_le_of_abs_le hb))
  apply neg_le_of_abs_le
  have ht' := mul_le_mul (hA' i x hx) ht (norm_nonneg (dd (sections a b (fun _ : I => fun p => φ p * φ p) i) x)) hM
  exact ((A i x).le_opNorm _).trans ht'

theorem right_max {f : ℝ → ℝ} {x l : ℝ} (hd : HasDerivAt f l x)
    (hm : IsMaxOn f (Icc a b) x) (ha : a ≤ x) (hb : x < b) : l ≤ 0 := by
  apply le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE x))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb)] with y hy hy'
  rw [slope_def_field]
  have hh : f y ≤ f x := hm (show y ∈ Icc a b from ⟨ha.trans (le_of_lt hy),le_of_lt hy'⟩)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh) (sub_nonneg.mpr (le_of_lt hy))

def Regular (u : I → E × ℝ → ℝ) (K : Set E) (a b : ℝ) :=
  ∀ i, ∀ x ∈ K, ∀ s ∈ Icc a b, Germ (u i) x s

theorem max_le (hA : Uniform A K c) (hk : IsCompact K)
    (hu : Regular u K a b) {φ : E × ℝ → ℝ} (hf : ContDiff ℝ ∞ φ)
    (hφ : ∀ p ∉ interior (K ×ˢ Icc (a-1) b), φ p = 0)
    {T : Finset (Fin (n+1) → E)} {S : Finset (Fin n → E)} {t R e : ℝ}
    (hb : Barrier A K (sections a b u) (sections a b (fun i => dt (u i)))
      (views I a b φ) (views I a b (change φ)) T S t e R) :
    ∀ i, ∀ p ∈ K ×ˢ Icc a b, evaluate T S t φ (u i) p ≤ R := by
  intro i p hp
  let F := evaluate T S t φ (u i)
  have hs (w : E × ℝ) (hw : w ∈ K ×ˢ Icc a b) : ContDiffAt ℝ ∞ F w :=
    test_sm (hu i _ hw.1 _ hw.2) hf.contDiffAt T S t
  obtain ⟨⟨x,s⟩,hx,hm⟩ := (hk.prod isCompact_Icc).exists_isMaxOn ⟨p,hp⟩
    (f := F) (fun w hw => (hs w hw).continuousAt.continuousWithinAt)
  apply (show F p ≤ F (x,s) from hm hp).trans
  let j : I × Icc a b := (i,⟨s,hx.2⟩)
  apply hb.hi j x hx.1
  by_cases hi : (x,s) ∈ interior (K ×ˢ Icc (a-1) b)
  · right
    rw [interior_prod_eq,interior_Icc] at hi
    have hmx : IsMaxOn (cut F s) K x := fun _ hy => hm ⟨hy,hx.2⟩
    have hmt : IsMaxOn (fun r => F (x,r)) (Icc a b) s := fun _ hy => hm ⟨hx.1,hy⟩
    have ht := test_time (hu i x hx.1 s hx.2) hf.contDiffAt T S t
    have hl := max_dd (cut_sm (hs (x,s) hx)) (hmx.isLocalMax
      (mem_interior_iff_mem_nhds.mp hi.1))
    exact add_nonpos (hA.max j x hx.1 _ hl) (right_max ht hmt hx.2.1 hi.2.2)
  · exact Or.inl (hφ (x,s) hi)

set_option maxHeartbeats 550000 in
theorem gain [FiniteDimensional ℝ E] (hn : 4 ≤ n+1)
    (hk : IsCompact K) (hl : IsCompact L) (hlk : L ⊆ interior K) (hd : d < b)
    (hu : Regular u K a b) (hj : UJ K n (sections a b u))
    (hA : Uniform A K c) (ha : J K (n+1) (weight (sections a b u) (n+1)) A)
    (he : J K (n+1) (weight (sections a b u) (n+1)) (fun i =>
      heat (A i) (sections a b u i) (sections a b (fun l => dt (u l)) i))) :
    UJ L (n+1) (sections a d u) := by
  have hL : L ×ˢ Icc a d ⊆ interior (K ×ˢ Icc (a-1) b) := by
    rw [interior_prod_eq,interior_Icc]
    exact fun _ hz => ⟨hlk hz.1,by linarith [hz.2.1],hz.2.2.trans_lt hd⟩
  obtain ⟨φ,hφ,hr,h1,h0⟩ := bump (hl.prod isCompact_Icc) hL
  obtain ⟨N,hN⟩ := localizer hA hk hφ hr
  have h₁ : Near K (sections a b u) :=
    fun i x hx => (hu i.1 x hx i.2 i.2.property).cut_near
  have h₂ : Near K (sections a b (fun i => dt (u i))) :=
    fun i x hx => ((hu i.1 x hx i.2 i.2.property).diff _).cut_near
  obtain ⟨T,S,t,e,R,h⟩ := spatial_barrier hn h₁ h₂ hj hA ha he hN
  have hl' := hlk.trans interior_subset
  let j : I × Icc a d → I × Icc a b :=
    fun i => (i.1,⟨i.2.val,i.2.property.1,i.2.property.2.trans hd.le⟩)
  refine ⟨fun i x hx => hj.sm (j i) x (hl' hx),fun m hm => ?_⟩
  rcases Nat.eq_or_lt_of_le hm with rfl|h'
  · refine ⟨Real.sqrt (R/e),Real.sqrt_nonneg _,fun i x hx => ?_⟩
    have hi := max_le hA hk hu hφ h0 h i.1 (x,i.2.val) ⟨hl' hx,(j i).2.property⟩
    have ht := (h.lo (j i) x (hl' hx)).trans hi
    rw [show views I a b φ (j i) x = 1 from h1 _ ⟨hx,i.2.property⟩,one_mul,one_mul] at ht
    simp only [Pi.one_apply,mul_one]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ h.pos,mul_comm]
    exact ht
  · obtain ⟨R,hR,hb⟩ := hj.bd m (Nat.le_of_lt_succ h')
    exact ⟨R,hR,fun i x hx => hb (j i) x (hl' hx)⟩

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
