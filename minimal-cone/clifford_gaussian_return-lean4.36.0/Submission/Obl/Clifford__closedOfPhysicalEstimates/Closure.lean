import Submission.Obl.Clifford__closedOfPhysicalEstimates.Transfer

/-! # Separating higher regularity from geometric compactness

The regularity hypothesis below concerns smooth approximation on actual
domains. It asks for no control of the extension away from the strip,
no upper or lower barriers there, and no matching with the anchor. -/
open Set Filter Metric
open scoped ContDiff Topology NNReal
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
open Transport (band_mono guard_shape)

variable {G : ℕ → Scalar} {C : ℕ → Endpoints} {g a f : Scalar}
    {L : ℝ≥0} {s δ B η t : ℝ} {u : ℕ → ℝ}

theorem cap_limit {m : ℕ} {P : Base → ℝ × Jets m} (hp : ContinuousOn P rect)
    (ht : TendstoUniformlyOn (fun n => record m (G n) (C n)) P atTop rect) :
    ∃ c : Endpoints, Converging C c := by
  let F := fun t : ℝ => (max 0 (min t 1),(0:ℝ))
  have hf : Continuous F := by unfold F; fun_prop
  have hm (t : ℝ) : F t ∈ rect :=
    ⟨⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩,by norm_num,zero_le_one⟩
  refine ⟨fun t => (P (F t)).1,(hp.comp_continuous hf hm).fst,?_⟩
  intro k hk r hr v hv hv'
  have ht' : TendstoUniformlyOn (fun n => record m (G (k n)) (C (k n))) P atTop rect :=
    fun V hV => hk.tendsto_atTop.eventually (ht V hV)
  have hu : Tendsto (fun n => (v n,(0:ℝ))) atTop (𝓝[rect] (r,0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv'.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun n => ⟨hv n,by norm_num,zero_le_one⟩⟩
  have hr' : (r,(0:ℝ)) ∈ rect := ⟨hr,by norm_num,zero_le_one⟩
  rw [show F r = (r,0) from Prod.ext (by simp [F,min_eq_left hr.2,max_eq_right hr.1]) rfl]
  exact (ht'.tendsto_comp (hp _ hr') hu).fst_nhds

theorem orient_subseq (hh : ∀ n, Shape (G n)) :
    ∃ (k : ℕ → ℕ) (s : ℝ), StrictMono k ∧ ∀ n, Oriented (G (k n)) s := by
  have hf : ∃ᶠ n in atTop, Oriented (G n) (-1) ∨ Oriented (G n) 1 := by
    apply Eventually.frequently
    filter_upwards with n
    rcases (hh n).center.lt_or_gt with he | he
    · left; exact ⟨hh n,by norm_num,by simpa⟩
    · right; exact ⟨hh n,abs_one,by simpa⟩
  rcases frequently_or_distrib.mp hf with h | h
  · obtain ⟨k,hk,hc⟩ := extraction_of_frequently_atTop h
    exact ⟨k,-1,hk,hc⟩
  · obtain ⟨k,hk,hc⟩ := extraction_of_frequently_atTop h
    exact ⟨k,1,hk,hc⟩

theorem band_bound (ha : Shape a) (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g, Band a η g → Bounded 3 g B := by
  have he (j : Fin 4) : ∃ b : ℝ, ∀ w ∈ domain a, ‖iteratedFDeriv ℝ j.val a w‖ ≤ b :=
    (Intrinsic.compact_domain ha).exists_bound_of_continuousOn
      (ha.smooth.continuous_iteratedFDeriv (by simp)).continuousOn
  choose M hM using he
  let R := Finset.univ.sup' Finset.univ_nonempty M
  refine ⟨η + max R 0,by positivity,fun g hg z hz j hj => ?_⟩
  obtain ⟨w,hw,_,hclose⟩ := hg.2.2 z hz
  let i : Fin 4 := ⟨j,by omega⟩
  have hle : M i ≤ R := Finset.le_sup' M (Finset.mem_univ i)
  exact (norm_le_norm_sub_add _ (iteratedFDeriv ℝ j a w)).trans
    (add_le_add (hclose j hj) ((hM i w hw).trans (hle.trans (le_max_left _ _))))

theorem frames (ho : Oriented g s) (hb : Bounded 3 g B) (hB : 0 ≤ B)
    (hδ : 0 < δ) (hd : Guard g δ) :
    ∃ c, Frame g c (Real.toNNReal ((B+1)/δ)) ∧ Data g s c ∧
      ∀ r ∈ Icc (0:ℝ) 1, δ ≤ speed g s r (c r) := by
  have hc : Control g s (B+1) δ := by
    apply ho.control hB hδ
    · intro z hz
      simpa only [norm_iteratedFDeriv_one] using hb _ hz 1 (by norm_num)
    · intro z hz he
      simpa only [he,sub_self,abs_zero,zero_add] using! (hd _ hz).2 s ho.sign
  obtain ⟨c,hh,he,hm,hl⟩ := hc.endpoints
  refine ⟨c,⟨ho.shape.smooth,hh.cont,hl,?_,he⟩,hh,fun r hr => (hm r hr).2⟩
  intro r hr
  exact ⟨hh.nonneg _ hr,by nlinarith [(hm r hr).1,hr.2]⟩

/-- The remaining regularity problem. In particular the comparison graph
need not solve the equation and its domain is left entirely unspecified. -/
def Upgrade : Prop :=
  ∀ (f : Scalar) (G : ℕ → Scalar) (u : ℕ → ℝ) (t s δ B : ℝ)
    (C : ℕ → Endpoints) (L : ℝ≥0) (P : Base → ℝ × Jets 2),
    SmoothOdd f → 0 < δ → Tendsto u atTop (𝓝 t) →
    (∀ n, u n ∈ Icc (0:ℝ) 1 ∧ Prescribed f (u n) (G n) ∧
      Guard (G n) δ ∧ Bounded 3 (G n) B ∧ Frame (G n) (C n) L ∧ Data (G n) s (C n)) →
    ContinuousOn P rect →
    TendstoUniformlyOn (fun n => record 2 (G n) (C n)) P atTop rect →
    ∃ (k : ℕ → ℕ) (g : Scalar), StrictMono k ∧ SmoothOdd g ∧ Tracks (G ∘ k) g

theorem limit_graph (hu : Upgrade) (hf : SmoothOdd f) (hδ : 0 < δ) (hB : 0 ≤ B)
    (ht : Tendsto u atTop (𝓝 t)) (ha : Shape a)
    (hh : ∀ n, u n ∈ Icc (0:ℝ) 1 ∧ Prescribed f (u n) (G n) ∧
      Guard (G n) δ ∧ Bounded 3 (G n) B ∧ Oriented (G n) s ∧ Band a ((1-u n)*η) (G n)) :
    ∃ g, Band a ((1-t)*η) g ∧ Prescribed f t g := by
  have h₁ (n : ℕ) := (hh n).2.2
  have h₂ (n : ℕ) := (h₁ n).2.2
  choose C hF hD hS using fun n => frames (h₂ n).1 (h₁ n).2.1 hB hδ (h₁ n).1
  obtain ⟨k,P,hk,hp,hconv⟩ := compact (m := 2) hF (fun n => (h₁ n).2.1)
  obtain ⟨c,hc⟩ := cap_limit hp hconv
  obtain ⟨i,g,hi,hg,hj⟩ := hu f (G ∘ k) (u ∘ k) t s δ B (C ∘ k) _ P hf hδ
    (ht.comp hk.tendsto_atTop) (fun n => ⟨(hh _).1,(hh _).2.1,(h₁ _).1,(h₁ _).2.1,
      hF (k n),hD (k n)⟩) hp hconv
  obtain ⟨b,hb⟩ := realization (hc.reindex hi) hδ (fun n => hD (k (i n)))
    (fun n => hF (k (i n))) (fun n => hS (k (i n))) hg hj
  have ht' := ht.comp (hk.comp hi).tendsto_atTop
  have hd := ((tendsto_const_nhds (x := (1:ℝ))).sub ht').mul (tendsto_const_nhds (x := η))
  exact ⟨b,⟨hb.odd,hb.left hd (fun n => (h₂ _).2.2.1),
    hb.right ha hd (fun n => (h₂ _).2.2.2)⟩,
    hb.prescribed hf.1.continuous ht' (fun n => (hh _).2.1)⟩

theorem closed (hu : Upgrade) (a f : Scalar) (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ)
    (ha : SmoothOdd a) (hf : SmoothOdd f) (hd : ∀ g, Band a η g → Guard g δ) :
    IsClosed {t : ℝ | t ∈ Icc (0:ℝ) 1 ∧ ∃ g, Band a ((1-t)*η) g ∧ Prescribed f t g} := by
  have haa : Covers a a η := by
    intro z hz
    exact ⟨z,hz,by simpa using hη.le,fun j _ => by simpa using hη.le⟩
  have hA := guard_shape (hd a ⟨ha,haa,haa⟩) hδ ha
  obtain ⟨B,hB,hb⟩ := band_bound hA hη
  rw [← isSeqClosed_iff_isClosed]
  intro u t hh ht
  have hm (n : ℕ) : u n ∈ Icc (0:ℝ) 1 := (hh n).1
  choose G hG hP using fun n => (hh n).2
  have hN (n : ℕ) : Band a η (G n) :=
    band_mono (hG n) (by nlinarith [(hm n).1])
  have hD (n : ℕ) := hd _ (hN n)
  obtain ⟨k,s,hk,ho⟩ := orient_subseq (G := G)
    (fun n => guard_shape (hD n) hδ (hN n).1)
  exact ⟨isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall hm),
    limit_graph (G := G ∘ k) (s := s) hu hf hδ hB (ht.comp hk.tendsto_atTop) hA
      (fun n => ⟨hm _,hP _,hD _,hb _ (hN _),ho n,hG _⟩)⟩

end Submission.Obl.Clifford__closedOfPhysicalEstimates.Patch
