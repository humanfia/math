-- Adapted from: here:o027
import Submission.Lib.MonopoleActionArcs.Coupling

/-! # Independence of the grading from its spectral-window certificate -/

namespace Submission.Lib.MonopoleActionArcs

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Filter
open scoped ContDiff Manifold Topology

private theorem sum_steps {n : ℕ} (f : Fin (n+1) → ℤ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  omega

/-- On the overlap of two subintervals, the rank increment is the same for either cut.
Projecting each pair of endpoints onto the other interval also handles disjoint intervals. -/
private theorem restricted_steps {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℝ → ℤ)
    (h : ∀ u v, u ≤ v → u ∈ Icc a b → v ∈ Icc a b → u ∈ Icc c d → v ∈ Icc c d →
      f v - f u = g v - g u) :
    f (max a (min b d)) - f (max a (min b c)) =
      g (max c (min d b)) - g (max c (min d a)) := by
  by_cases hbc : b < c
  · simp [min_eq_left (hbc.le.trans hcd), min_eq_left hbc.le, min_eq_right (hab.trans_lt hbc |>.le.trans hcd),
      max_eq_left (hab.trans hbc.le), min_eq_right (hbc.le.trans hcd), max_eq_left hbc.le]
  by_cases hda : d < a
  · simp [min_eq_right (hda.le.trans hab), min_eq_right (hcd.trans <| hda.le.trans hab),
      max_eq_left hda.le, max_eq_left (hcd.trans hda.le),
      min_eq_left (hda.le.trans hab), min_eq_left hda.le]
  have hbc' : c ≤ b := le_of_not_gt hbc
  have hda' : a ≤ d := le_of_not_gt hda
  have hu : max a c ≤ min b d := le_min (max_le hab hbc') (max_le hda' hcd)
  have he := h (max a c) (min b d) hu ⟨le_max_left .., hu.trans (min_le_left ..)⟩
    ⟨(le_max_left ..).trans hu, min_le_left ..⟩ ⟨le_max_right .., hu.trans (min_le_right ..)⟩
    ⟨(le_max_right ..).trans hu, min_le_right ..⟩
  simpa only [min_eq_right hbc', min_eq_right hda', max_eq_right (le_min hab hda'),
    max_eq_right (le_min hcd hbc'), max_eq_right (le_min hbc' hcd), max_comm c a, min_comm d b] using he

private theorem refined_step_sum {N K : ℕ}
    (s : Fin (N+1) → ℝ) (t : Fin (K+1) → ℝ)
    (hs : Monotone s) (ht : Monotone t) (h0 : s 0 = t 0)
    (h1 : s (Fin.last N) = t (Fin.last K)) (R : Fin N → ℝ → ℤ) (Q : Fin K → ℝ → ℤ)
    (hc : ∀ i j u v, u ≤ v →
      u ∈ Icc (s i.castSucc) (s i.succ) → v ∈ Icc (s i.castSucc) (s i.succ) →
      u ∈ Icc (t j.castSucc) (t j.succ) → v ∈ Icc (t j.castSucc) (t j.succ) →
      R i v - R i u = Q j v - Q j u) :
    ∑ i, (R i (s i.succ) - R i (s i.castSucc)) = ∑ j, (Q j (t j.succ) - Q j (t j.castSucc)) := by
  let cut {n k : ℕ} (a : Fin (n+1) → ℝ) (b : Fin (k+1) → ℝ) (i : Fin n) (j : Fin (k+1)) :=
    max (a i.castSucc) (min (a i.succ) (b j))
  have split {n k : ℕ} (a : Fin (n+1) → ℝ) (b : Fin (k+1) → ℝ)
      (ha : Monotone a) (hz : a 0 = b 0) (hl : a (Fin.last n) = b (Fin.last k))
      (i : Fin n) (f : ℝ → ℤ) :
      ∑ j : Fin k, (f (cut a b i j.succ) - f (cut a b i j.castSucc)) =
        f (a i.succ) - f (a i.castSucc) := by
    rw [sum_steps (fun j => f (cut a b i j))]
    simp only [cut, ← hz, ← hl, min_eq_right (ha (Fin.zero_le _)),
      min_eq_left (ha (Fin.le_last _)), max_eq_left (ha (Fin.zero_le _)),
      max_eq_right (ha (Fin.castSucc_le_succ i))]
  calc
    _ = ∑ i, ∑ j, (R i (cut s t i j.succ) - R i (cut s t i j.castSucc)) :=
      Finset.sum_congr rfl fun i _ => (split s t hs h0 h1 i _).symm
    _ = ∑ i, ∑ j, (Q j (cut t s j i.succ) - Q j (cut t s j i.castSucc)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        restricted_steps (hs (Fin.castSucc_le_succ _)) (ht (Fin.castSucc_le_succ _))
          (R i) (Q j) (hc i j)
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => split t s ht h0.symm h1.symm j _

/-- One subdivision and one set of positive cuts work over a neighborhood of the
second coordinate. The neighborhoods of the cuts may vary along the path. -/
theorem common_window_subdivision {P : ℝ → ℝ → ℝ → Prop} {y : ℝ}
    (hg : ∀ x ∈ Icc (0:ℝ) 1, ∃ w > 0, ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), P z.1 z.2 w) :
    ∃ (N : ℕ) (s : Fin (N+1) → ℝ) (w : Fin N → ℝ),
      s 0 = 0 ∧ s (Fin.last N) = 1 ∧ Monotone s ∧ (∀ i, 0 < w i) ∧
      ∀ᶠ b in 𝓝 y, ∀ i, ∀ t ∈ Icc (s i.castSucc) (s i.succ), P t b (w i) := by
  classical
  let J := Icc (0:ℝ) 1
  have loc (x : J) : ∃ (w : ℝ) (U V : Set ℝ), 0 < w ∧ IsOpen U ∧ ↑x ∈ U ∧
      IsOpen V ∧ y ∈ V ∧ ∀ t ∈ U, ∀ b ∈ V, P t b w := by
    obtain ⟨w, hw, h⟩ := hg x x.2
    obtain ⟨U, V, ho, hU, hp, hV, hsub⟩ := mem_nhds_prod_iff'.mp h
    exact ⟨w, U, V, hw, ho, hU, hp, hV, fun t ht b hb => hsub (show (t,b) ∈ U ×ˢ V from ⟨ht,hb⟩)⟩
  choose W U V hW hopen hU hopenV hV hrect using loc
  let C (x : J) : Set J := Subtype.val ⁻¹' U x
  have cover : univ ⊆ ⋃ x : J, C x := fun x _ => mem_iUnion.mpr ⟨x, hU x⟩
  obtain ⟨s, hs0, hmono, ⟨N, hend⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc zero_le_one
      (c := C) (fun x => (hopen x).preimage continuous_subtype_val) cover
  choose c hc using hsub
  refine ⟨N, fun i => (s i.val : ℝ), fun j => W (c j.val), hs0, hend N le_rfl,
    fun i j hij => hmono hij, fun _ => hW _, ?_⟩
  have hnear : ∀ᶠ b in 𝓝 y, ∀ i : Fin N, b ∈ V (c i.val) :=
    eventually_all.2 fun i => (hopenV _).mem_nhds (hV _)
  filter_upwards [hnear] with b hb i t ht
  have htJ : t ∈ J := ⟨(s i.val).2.1.trans ht.1, ht.2.trans (s (i.val+1)).2.2⟩
  exact hrect _ t (hc i.val (show (⟨t,htJ⟩ : J) ∈ Icc (s i.val) (s (i.val+1)) from ht)) b (hb i)

/-- If all admissible cuts have the same change of rank at a node, the changes at
interior nodes cancel. Only the endpoint changes contribute. -/
private theorem sum_eq_of_vertical_transport {N : ℕ} (s : Fin (N+1) → ℝ) (w : Fin N → ℝ)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last N) = 1) (F G : ℝ → ℝ → ℤ) (valid : ℝ → ℝ → Prop)
    (hadm : ∀ i, valid (s i.castSucc) (w i) ∧ valid (s i.succ) (w i))
    (hcmp : ∀ x a b, valid x a → valid x b → F x a - G x a = F x b - G x b)
    (hzero : ∀ k, F 0 k = G 0 k) (hone : ∃ k, valid 1 k ∧ F 1 k = G 1 k) :
    ∑ i, (F (s i.succ) (w i) - F (s i.castSucc) (w i)) =
      ∑ i, (G (s i.succ) (w i) - G (s i.castSucc) (w i)) := by
  classical
  let D (x : ℝ) := if h : ∃ k, valid x k then F x h.choose - G x h.choose else 0
  have hD {x k} (hk : valid x k) : D x = F x k - G x k := by
    dsimp only [D]
    rw [dite_eq_left (show ∃ l, valid x l from ⟨k,hk⟩)]
    exact hcmp _ _ _ (Classical.choose_spec _) hk
  have hD0 : D 0 = 0 := by simp [D, hzero]
  obtain ⟨l, hl, he⟩ := hone
  have hD1 : D 1 = 0 := by rw [hD hl, he, sub_self]
  have hdiff (i : Fin N) :
      (F (s i.succ) (w i) - F (s i.castSucc) (w i)) -
        (G (s i.succ) (w i) - G (s i.castSucc) (w i)) = D (s i.succ) - D (s i.castSucc) := by
    rw [hD (hadm i).2, hD (hadm i).1]; abel
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp_rw [hdiff]
  rw [sum_steps (fun i => D (s i)), hs0, hs1, hD0, hD1, sub_self]

private theorem eventually_uIcc {y : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ b in 𝓝 y, P b) :
    ∀ᶠ b in 𝓝 y, ∀ v ∈ uIcc y b, P v := by
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Metric.ball_mem_nhds y hδ] with b hb v hv
  apply h
  rw [Metric.mem_ball, dist_comm]
  exact (Real.dist_left_le_of_mem_uIcc hv).trans_lt (by simpa [Metric.mem_ball, dist_comm] using hb)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- Local symmetric spectral cuts and transport of the rank between positive cuts
in a continuous family of framed Hessians. -/
def SpectralWindows : Prop := ∀ (r : ℝ) (u : ℝ × ℝ → Configuration I M) (k : ℝ × ℝ → ℝ),
  (∀ z, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u z).spinor) →
  Continuous (fun z : (ℝ × ℝ) × M => g.frame.components (u z.1).potential z.2) →
  Continuous (fun z : (ℝ × ℝ) × M => (u z.1).spinor z.2) → Continuous k →
  (∀ z, ∃ w > 0, ∀ᶠ y in 𝓝 z, inGap g r (u y) (k y) w ∧ inGap g r (u y) (k y) (-w)) ∧
    ∀ (γ : ℝ → ℝ × ℝ) (s t l h : ℝ), Continuous γ → s ≤ t → 0 < l → 0 < h →
      (∀ x ∈ Icc s t, inGap g r (u (γ x)) (k (γ x)) l ∧ inGap g r (u (γ x)) (k (γ x)) h) →
      (windowRank g r (u (γ s)) (k (γ s)) h : ℤ) - windowRank g r (u (γ s)) (k (γ s)) l =
      (windowRank g r (u (γ t)) (k (γ t)) h : ℤ) - windowRank g r (u (γ t)) (k (γ t)) l

/-- Every smooth configuration has at most one certified straight-path grading. -/
theorem grading_unique (hwindows : SpectralWindows g) {r : ℝ} {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor)
    {d e : ℤ} (hd : HasGrading g r u d) (he : HasGrading g r u e) : d = e := by
  obtain ⟨n, s, w, hs0, hs1, hs, hw, rfl⟩ := hd
  obtain ⟨k, t, z, ht0, ht1, ht, hz, rfl⟩ := he
  have hc : Continuous (fun p : (ℝ × ℝ) × M => g.frame.components u.potential p.2) :=
    (continuous_pi fun j => (Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)).continuous).comp continuous_snd
  have hh := (hwindows r
    (fun _ => u) Prod.fst (fun _ => hu) hc (hu.continuous.comp continuous_snd) continuous_fst).2
  apply refined_step_sum s t hs ht (hs0.trans ht0.symm) (hs1.trans ht1.symm)
    (fun i x => (windowRank g r u x (w i) : ℤ)) (fun j x => (windowRank g r u x (z j) : ℤ))
  intro i j x y hxy hx hy hx' hy'
  have h := hh (fun s => (s, 0)) x y (w i) (z j) (continuous_id.prodMk continuous_const)
    hxy (hw i).1 (hz j).1 (fun b hb =>
      ⟨((hw i).2 b ⟨hx.1.trans hb.1, hb.2.trans hy.2⟩).1,
       ((hz j).2 b ⟨hx'.1.trans hb.1, hb.2.trans hy'.2⟩).1⟩)
  dsimp only at h
  omega

theorem rank_zero_of_low_gap {r t w : ℝ} {u : Configuration I M}
    (h : ∀ v ∈ Ico 0 w, inGap g r u t v) : windowRank g r u t w = 0 := by
  have hs : Submodule.span ℝ {v | ∃ e ∈ Ico 0 w, Eigen g r u t e v} = ⊥ := by
    apply eq_bot_iff.mpr
    refine Submodule.span_le.mpr ?_
    rintro v ⟨e, he, hv⟩
    exact h e he v hv
  delta windowRank
  rw [hs, finrank_bot]

theorem rank_at_reference (r : ℝ) (u v : Configuration I M) (w : ℝ) :
    windowRank g r u 0 w = windowRank g r v 0 w := by
  have hs : {a | ∃ e ∈ Ico 0 w, Eigen g r u 0 e a} =
      {a | ∃ e ∈ Ico 0 w, Eigen g r v 0 e a} := by
    ext a
    simp only [Set.mem_ofPred_eq, Eigen, hessian, zero_mul, zero_smul]
  delta windowRank
  rw [hs]

/-- Local constancy in a continuous family, given a uniform spectral gap at the
endpoint. The reference operator may have kernel. -/
theorem locally_constant_grading (hwindows : SpectralWindows g) {r y : ℝ} (u : ℝ → Configuration I M)
    (hu : ∀ b, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u b).spinor)
    (hpot : Continuous (fun z : ℝ × M => g.frame.components (u z.1).potential z.2))
    (hspin : Continuous (fun z : ℝ × M => (u z.1).spinor z.2))
    (hlow : ∃ l > 0, ∀ᶠ b in 𝓝 y, ∀ e ∈ Icc 0 l, inGap g r (u b) 1 e) :
    ∃ d : ℤ, ∀ᶠ b in 𝓝 y, ∀ j : ℤ, HasGrading g r (u b) j ↔ j = d := by
  classical
  let fam (z : ℝ × ℝ) := u z.2
  have hmap : Continuous (fun z : (ℝ × ℝ) × M => (z.1.2, z.2)) :=
    (continuous_snd.comp continuous_fst).prodMk continuous_snd
  obtain ⟨hgap,hmove⟩ := hwindows r
    fam Prod.fst (fun z => hu z.2) (hpot.comp hmap) (hspin.comp hmap) continuous_fst
  let P (t b w : ℝ) := inGap g r (u b) t w ∧ inGap g r (u b) t (-w)
  obtain ⟨N, s, w, hs0, hs1, hmono, hw, hstrip⟩ := common_window_subdivision
    (P := P) (y := y) (fun x _ => hgap (x,y))
  let R (b t k : ℝ) : ℤ := windowRank g r (u b) t k
  let D b := ∑ i, (R b (s i.succ) (w i) - R b (s i.castSucc) (w i))
  refine ⟨D y, ?_⟩
  obtain ⟨l, hl, hlow⟩ := hlow
  filter_upwards [eventually_uIcc (hstrip.and hlow)] with b hrect
  let good (t k : ℝ) := 0 < k ∧ ∀ x ∈ uIcc y b, inGap g r (u x) t k
  have hbound {t k l} (hk : good t k) (hl : good t l) :
      R b t k - R y t k = R b t l - R y t l := by
    have hm := hmove (fun x => (t,x)) (min y b) (max y b) k l
      (continuous_const.prodMk continuous_id) (min_le_max ..) hk.1 hl.1
      (fun x hx => ⟨hk.2 x hx, hl.2 x hx⟩)
    change R (min y b) t l - R (min y b) t k = R (max y b) t l - R (max y b) t k at hm
    rcases le_total y b with hy | hb
    · rw [min_eq_left hy, max_eq_right hy] at hm; omega
    · rw [min_eq_right hb, max_eq_left hb] at hm; omega
  have hg (i : Fin N) (t : ℝ) (ht : t ∈ Icc (s i.castSucc) (s i.succ)) : good t (w i) :=
    ⟨hw i, fun x hx => ((hrect x hx).1 i t ht).1⟩
  have hsmall (x : ℝ) (hx : x ∈ uIcc y b) : R x 1 l = 0 := by
    apply Int.ofNat_eq_zero.mpr
    exact rank_zero_of_low_gap g fun e he => (hrect x hx).2 e ⟨he.1, he.2.le⟩
  have hDb : D b = D y := sum_eq_of_vertical_transport s w hs0 hs1 (R b) (R y) good
    (fun i => ⟨hg i _ (left_mem_Icc.mpr (hmono (Fin.castSucc_le_succ i))),
      hg i _ (right_mem_Icc.mpr (hmono (Fin.castSucc_le_succ i)))⟩)
    (fun _ _ _ => hbound) (fun k => congrArg Int.ofNat (rank_at_reference g r (u b) (u y) k))
    ⟨l, ⟨hl, fun x hx => (hrect x hx).2 l ⟨hl.le, le_rfl⟩⟩,
      (hsmall b right_mem_uIcc).trans (hsmall y left_mem_uIcc).symm⟩
  have hcert : HasGrading g r (u b) (D y) :=
    ⟨N, s, w, hs0, hs1, hmono, fun i => ⟨hw i, (hrect b right_mem_uIcc).1 i⟩, hDb.symm⟩
  exact fun j => ⟨fun hj => grading_unique g hwindows (hu _) hj hcert, fun h => h ▸ hcert⟩

/-- Local constancy for a genuine branch in which the coupling varies. Scaling to
coupling one keeps the whole Hessian path fixed pointwise in the branch parameter. -/
theorem locally_constant_grading_coupling (hwindows : SpectralWindows g) {ρ : ℝ → ℝ} {y : ℝ} (hρ : Continuous ρ)
    (hy : 0 < ρ y) (u : ℝ → Configuration I M) (hu : ∀ b, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u b).spinor)
    (hpot : Continuous (fun z : ℝ × M => g.frame.components (u z.1).potential z.2))
    (hspin : Continuous (fun z : ℝ × M => (u z.1).spinor z.2))
    (hlow : ∃ l > 0, ∀ᶠ b in 𝓝 y, ∀ e ∈ Icc 0 l, inGap g (ρ b) (u b) 1 e) :
    ∃ d : ℤ, ∀ᶠ b in 𝓝 y, ∀ j : ℤ, HasGrading g (ρ b) (u b) j ↔ j = d := by
  let v (b : ℝ) := rescale (ρ b) 1 (u b)
  have hv (b : ℝ) : ContMDiff I 𝓘(ℝ,Spinor) ∞ (v b).spinor :=
    ((Real.sqrt (ρ b) / Real.sqrt 1) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp (hu b)
  have hc : Continuous (fun p : ℝ × M => (v p.1).spinor p.2) :=
    (((hρ.comp continuous_fst).sqrt).div_const (Real.sqrt 1)).smul hspin
  have hpos : ∀ᶠ b in 𝓝 y, 0 < ρ b := hρ.continuousAt.eventually (lt_mem_nhds hy)
  obtain ⟨l, hl, hlow⟩ := hlow
  have hlow' : ∀ᶠ b in 𝓝 y, ∀ e ∈ Icc 0 l, inGap g 1 (v b) 1 e := by
    filter_upwards [hpos, hlow] with b hb h e he
    exact (inGap_rescale g hb zero_lt_one _ _ _).mpr (h e he)
  obtain ⟨d, hd⟩ := locally_constant_grading g hwindows v hv hpot hc ⟨l, hl, hlow'⟩
  refine ⟨d, ?_⟩
  filter_upwards [hpos, hd] with b hb h j
  exact (hasGrading_rescale g hb zero_lt_one _ _).symm.trans (h j)

end Submission.Lib.MonopoleActionArcs
