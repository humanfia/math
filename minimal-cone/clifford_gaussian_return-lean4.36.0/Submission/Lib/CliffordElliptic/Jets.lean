import Mathlib
import Submission.Lib.CliffordJacobi.Contact

/-! Uniform derivative estimates with weights for the last two orders. -/
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile
noncomputable section
namespace Submission.Lib.CliffordElliptic

variable {I E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

structure J (K : Set E) (n : ℕ) (w : ℕ → I → E → ℝ) (f : I → E → F) : Prop where
  sm : ∀ i, ∀ x ∈ K, ContDiffAt ℝ ∞ (f i) x
  bd : ∀ j ≤ n, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C * w j i x

abbrev UJ (K : Set E) (n : ℕ) (f : I → E → F) := J K n 1 f

variable {K : Set E} {m n : ℕ} {u v w : ℕ → I → E → ℝ} {f : I → E → F} {g : I → E → G}

theorem J.weaken (h : J K n v f) (hm : m ≤ n) (hw : ∀ j ≤ m, ∀ i, ∀ x ∈ K, v j i x ≤ w j i x) :
    J K m w f := by
  refine ⟨h.sm, fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bd j (hj.trans hm)
  exact ⟨C,hC,fun i x hx => (hb i x hx).trans (mul_le_mul_of_nonneg_left (hw j hj i x hx) hC)⟩

theorem J.mono (h : J K n w f) (hm : m ≤ n) : J K m w f :=
  h.weaken hm (fun _ _ _ _ _ => le_rfl)

theorem J.restrict (h : J K n w f) {L : Set E} (hl : L ⊆ K) : J L n w f := by
  refine ⟨fun i x hx => h.sm i x (hl hx), fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bd j hj
  exact ⟨C,hC,fun i x hx => hb i x (hl hx)⟩

theorem J.congr {f' : I → E → F} (h : J K n w f)
    (he : ∀ i, ∀ x ∈ K, f' i =ᶠ[𝓝 x] f i) : J K n w f' := by
  refine ⟨fun i x hx => (h.sm i x hx).congr_of_eventuallyEq (he i x hx), fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bd j hj
  refine ⟨C,hC,fun i x hx => ?_⟩
  rw [((he i x hx).iteratedFDeriv ℝ j).self_of_nhds]
  exact hb i x hx

theorem J.pair (h : J K n w f) (hg : J K n w g) :
    J K n w (fun i x => (f i x,g i x)) := by
  refine ⟨fun i x hx => (h.sm i x hx).prodMk (hg.sm i x hx), fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bd j hj
  obtain ⟨D,hD,hd⟩ := hg.bd j hj
  refine ⟨C+D,by positivity,fun i x hx => ?_⟩
  rw [iteratedFDeriv_prodMk (h.sm i x hx) (hg.sm i x hx) (by simp),
    ContinuousMultilinearMap.opNorm_prod,add_mul]
  exact max_le (le_add_of_le_of_nonneg (hb i x hx) ((norm_nonneg _).trans (hd i x hx)))
    (le_add_of_nonneg_of_le ((norm_nonneg _).trans (hb i x hx)) (hd i x hx))

theorem J.linear (h : J K n w f) (L : F →L[ℝ] G) :
    J K n w (fun i x => L (f i x)) := by
  refine ⟨fun i x hx => L.contDiff.contDiffAt.comp x (h.sm i x hx), fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bd j hj
  refine ⟨‖L‖*C,by positivity,fun i x hx => ?_⟩
  rw [mul_assoc]
  exact (L.norm_iteratedFDeriv_comp_left (h.sm i x hx) (by simp)).trans
    (mul_le_mul_of_nonneg_left (hb i x hx) (norm_nonneg _))

theorem J.sub {f' : I → E → F} (h : J K n w f) (hg : J K n w f') :
    J K n w (fun i x => f i x - f' i x) :=
  (h.pair hg).linear (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

theorem J.diff (h : J K n w f) (hm : m+1 ≤ n) :
    J K m (fun j => w (j+1)) (fun i => fderiv ℝ (f i)) := by
  refine ⟨fun i x hx => deriv_smooth (h.sm i x hx), fun j hj => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.bd (j+1) (by omega)
  exact ⟨C,hC,fun i x hx => by rw [norm_iteratedFDeriv_fderiv]; exact hb i x hx⟩

theorem J.dir (h : J K n w f) (hm : m+1 ≤ n) (z : E) :
    J K m (fun j => w (j+1)) (fun i x => fderiv ℝ (f i) x z) :=
  (h.diff hm).linear (ContinuousLinearMap.apply ℝ F z)

theorem UJ.bound (h : UJ K n f) (j : ℕ) (hj : j ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ C := by
  simpa using h.bd j hj

theorem UJ.fixed (I : Type) (n : ℕ) (hk : IsCompact K) {p : E → F}
    (hp : ∀ x ∈ K, ContDiffAt ℝ ∞ p x) : UJ K n (fun _ : I => p) := by
  refine ⟨fun _ => hp,fun j hj => ?_⟩
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j p)
    fun x hx => ((hp x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
  exact ⟨max C 0,le_max_right _ _,fun _ x hx => by simpa using (hC x hx).trans (le_max_left C 0)⟩

theorem UJ.param (K : Set E) (n : ℕ) {p : I → F} {S : Set F}
    (hs : IsCompact S) (hp : ∀ i, p i ∈ S) : UJ K n (fun i _ => p i) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  refine ⟨fun _ _ _ => contDiffAt_const,fun j hj => ⟨max C 0,le_max_right _ _,fun i x _ => ?_⟩⟩
  by_cases h : j = 0
  · subst j
    simpa using (hC _ (hp i)).trans (le_max_left C 0)
  · simp [iteratedFDeriv_const_of_ne h]

theorem bilin_at (B : F →L[ℝ] G →L[ℝ] H) {a : E → F} {b : E → G} {x : E}
    (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y => B (a y) (b y)) x‖ ≤ ‖B‖ *
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) *
        ‖iteratedFDeriv ℝ j a x‖ * ‖iteratedFDeriv ℝ (k-j) b x‖ := by
  obtain ⟨s,hs,ha'⟩ := ha.contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨t,ht,hb'⟩ := hb.contDiffOn (m := k) (by simp) (by simp)
  obtain ⟨q,hq,hqo,hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear
    (ha'.mono (hq.trans inter_subset_left)) (hb'.mono (hq.trans inter_subset_right))
    hqo.uniqueDiffOn hx (n := k) le_rfl
  have he {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : E → Y}
      (hc : ContDiffAt ℝ ∞ c x) (j : ℕ) :
      iteratedFDerivWithin ℝ j c q x = iteratedFDeriv ℝ j c x :=
    iteratedFDerivWithin_eq_iteratedFDeriv hqo.uniqueDiffOn (hc.of_le (by simp)) hx
  rw [he (c := fun y => B (a y) (b y)) ((B.contDiff.contDiffAt.comp x ha).clm_apply hb)] at h
  simpa only [he ha,he hb] using h

theorem J.bilin (B : F →L[ℝ] G →L[ℝ] H) (hf : J K n u f) (hg : J K n v g)
    (hw : ∀ a b, a+b ≤ n → ∀ i, ∀ x ∈ K, u a i x * v b i x ≤ w (a+b) i x) :
    J K n w (fun i x => B (f i x) (g i x)) := by
  refine ⟨fun i x hx => (B.contDiff.contDiffAt.comp x (hf.sm i x hx)).clm_apply
    (hg.sm i x hx), fun k hk => ?_⟩
  choose A hA ha using hf.bd
  choose D hD hd using hg.bd
  let C (j : ℕ) := if hj : j ≤ k then (k.choose j : ℝ) * A j (hj.trans hk) *
    D (k-j) (by omega) else 0
  have hC (j : ℕ) : 0 ≤ C j := by
    unfold C
    split
    · exact mul_nonneg (mul_nonneg (by positivity) (hA _ _)) (hD _ _)
    · exact le_rfl
  refine ⟨‖B‖ * ∑ j ∈ Finset.range (k+1), C j,
    mul_nonneg (norm_nonneg B) (Finset.sum_nonneg fun j _ => hC j),fun i x hx =>
      (bilin_at B (hf.sm i x hx) (hg.sm i x hx) k).trans ?_⟩
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg B)
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have h₁ := ha j (hj'.trans hk) i x hx
  have h₂ := hd (k-j) (by omega) i x hx
  have h₃ := hw j (k-j) (by omega) i x hx
  rw [Nat.add_sub_of_le hj'] at h₃
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂
    (by positivity) (mul_nonneg (by positivity) ((norm_nonneg _).trans h₁))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (hC j))
  simp only [C,dite_eq_left hj']
  exact le_of_eq (by ring)

theorem J.compose {S : Set F} {b : I → F → G} (hf : J K n w f)
    (hb : UJ S n b) (hs : ∀ i, MapsTo (f i) K S)
    (h0 : ∀ i, ∀ x ∈ K, 1 ≤ w 0 i x)
    (hw : ∀ a d, a+d ≤ n → ∀ i, ∀ x ∈ K, w a i x * w d i x ≤ w (a+d) i x) :
    J K n w (fun i => b i ∘ f i) := by
  have hsm (i) (x) (hx : x ∈ K) := (hb.sm i _ (hs i hx)).comp x (hf.sm i x hx)
  induction n generalizing G with
  | zero =>
    obtain ⟨C,hC,hb'⟩ := UJ.bound hb 0 le_rfl
    refine ⟨hsm,fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact ⟨C,hC,fun i x hx => (hb' i _ (hs i hx) |> fun h => by
      rw [norm_iteratedFDeriv_zero] at h ⊢
      exact h.trans (le_mul_of_one_le_right hC (h0 i x hx)))⟩
  | succ m ih =>
    have h1 := ih (hf.mono (Nat.le_succ m)) (b := fun i => fderiv ℝ (b i))
      (hb.diff le_rfl) (fun a d h => hw a d (by omega))
      (fun i x hx => (deriv_smooth (hb.sm i _ (hs i hx))).comp x (hf.sm i x hx))
    have h2 : J K m (fun j => w (j+1)) (fun i x =>
        (fderiv ℝ (b i) (f i x)).comp (fderiv ℝ (f i) x)) :=
      J.bilin (ContinuousLinearMap.compL ℝ E F G) h1 (hf.diff le_rfl)
        (fun a d h => hw a (d+1) (by omega))
    have h3 : J K m (fun j => w (j+1)) (fun i => fderiv ℝ (b i ∘ f i)) := by
      apply h2.congr
      intro i x hx
      filter_upwards [near_diff (hf.sm i x hx), (hf.sm i x hx).continuousAt.eventually
        (near_diff (hb.sm i _ (hs i hx)))] with y h hy using fderiv_comp y hy h
    refine ⟨hsm,fun j hj => ?_⟩
    cases j with
    | zero =>
      obtain ⟨C,hC,hb'⟩ := UJ.bound hb 0 (by omega)
      refine ⟨C,hC,fun i x hx => ?_⟩
      have h := hb' i _ (hs i hx)
      rw [norm_iteratedFDeriv_zero] at h ⊢
      exact h.trans (le_mul_of_one_le_right hC (h0 i x hx))
    | succ j =>
      obtain ⟨C,hC,hb'⟩ := h3.bd j (by omega)
      exact ⟨C,hC,fun i x hx => by rw [← norm_iteratedFDeriv_fderiv]; exact hb' i x hx⟩

theorem UJ.comp {S : Set F} {b : I → F → G} (hf : UJ K n f)
    (hb : UJ S n b) (hs : ∀ i, MapsTo (f i) K S) : UJ K n (fun i => b i ∘ f i) :=
  hf.compose hb hs (by simp) (by simp)

theorem UJ.mul {p q : I → E → ℝ} (hp : UJ K n p) (hq : UJ K n q) :
    UJ K n (fun i x => p i x * q i x) :=
  J.bilin (ContinuousLinearMap.mul ℝ ℝ) hp hq (by simp)

end Submission.Lib.CliffordElliptic
