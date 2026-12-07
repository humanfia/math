-- Adapted from: here:root
import Mathlib

/-!
A measurable set of positive reals split into two classes is conull if it contains almost
every positive reflection of two points in the same class. This is the real-line closure
lemma from section 9 of the supplied proof. We first find an interval in the set up to a
null set, using Steinhaus. To enlarge it, sample two missing points and test the reflection
rule on the lattice with those points two steps apart. For a run covering steps k through
4k, steps 2i and 2i+2 must have the same colour for k ≤ i < 2k. This contradicts the
opposite colours forced at steps 2k and 4k.
-/

open Set Filter MeasureTheory
open scoped Topology ENNReal Pointwise

namespace Submission.Lib.RealReflection

/-- Almost every positive reflection of two points in the same class stays in the set. -/
private def Reflects (s : Set ℝ) (c : ℝ → Bool) : Prop :=
  ∀ᵐ p ∂(volume : Measure ℝ).prod volume, p.1 ∈ s → p.2 ∈ s → c p.1 = c p.2 →
    0 < 2 * p.2 - p.1 → 2 * p.2 - p.1 ∈ s

private noncomputable abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

private noncomputable def site (p : ℝ × ℝ) (t : ℝ) := p.1 + t * (p.1 - p.2) / 2

private theorem site_pair_qmp {r t : ℝ} (hrt : r ≠ t) :
    QuasiMeasurePreserving (fun p => (site p r, site p t)) plane plane := by
  let a := LinearMap.fst ℝ ℝ ℝ
  let b := LinearMap.snd ℝ ℝ ℝ
  let ev (x : ℝ) := a + (x / 2) • (a - b)
  let f := (ev r).prod (ev t)
  have hs (x : ℝ) (p : ℝ × ℝ) : ev x p = site p x := by
    change p.1 + (x / 2) * (p.1 - p.2) = _
    unfold site
    ring
  have he (p : ℝ × ℝ) : f p = (site p r, site p t) := Prod.ext (hs r p) (hs t p)
  suffices f.det ≠ 0 from (Measure.LinearMap.quasiMeasurePreserving plane f this).congr
    (Eventually.of_forall fun p => he p)
  intro hzero
  apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero
  apply LinearMap.ker_eq_bot.mpr
  intro p q h
  rw [he, he, Prod.mk.injEq] at h
  simp only [site] at h
  have hm : (r - t) * ((p.1 - p.2) - (q.1 - q.2)) = 0 := by
    linear_combination 2 * h.1 - 2 * h.2
  have hd := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hrt))
  rw [hd] at h
  exact Prod.ext (by linarith [h.1]) (by linarith [h.1])

private theorem no_two_missing_reflections (c : ℕ → Bool) {k : ℕ}
    (hzero : ∀ i, k ≤ i → i ≤ 2*k → c (2*i) ≠ c i)
    (htwo : ∀ i, k ≤ i → i < 2*k → c (2*i+2) ≠ c i) : False := by
  have constancy (n : ℕ) (hn : k+n ≤ 2*k) : c (2*(k+n)) = c (2*k) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := hzero (k+n) (by omega) (by omega)
      have h2 := htwo (k+n) (by omega) (by omega)
      rw [show 2*(k+n.succ) = 2*(k+n)+2 by omega]
      apply Eq.trans _ (ih (by omega))
      have flip {x y z : Bool} (hx : x ≠ z) (hy : y ≠ z) : x = y := by
        cases x <;> cases y <;> cases z <;> simp_all
      exact flip h2 h1
  apply hzero (2*k) (by omega) le_rfl
  simpa [two_mul] using constancy k (by omega)

/-- Two missing points at the start of a lattice ray force a gap between steps k and 4k. -/
private theorem ae_gap_on_ray {s band : Set ℝ} {c : ℝ → Bool} (hr : Reflects s c)
    (hb : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ band → x ∈ s) :
    ∀ᵐ p ∂plane, 0 < p.1 → p.1 ∉ s → 0 < p.2 → p.2 ∉ s → ∀ k : ℕ, 0 < k →
      ¬ ∀ i : ℕ, k ≤ i → i ≤ 4*k → site p i ∈ band := by
  have hmem (i : ℕ) : ∀ᵐ p ∂plane, site p i ∈ band → site p i ∈ s :=
    (site_pair_qmp (show (i : ℝ) ≠ (i : ℝ) + 1 by linarith)).ae ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure ℝ))).ae hb)
  have htest (i j : ℕ) (hne : i ≠ j) : ∀ᵐ p ∂plane,
      site p i ∈ s → site p j ∈ s → c (site p i) = c (site p j) →
      0 < 2 * site p j - site p i → 2 * site p j - site p i ∈ s :=
    (site_pair_qmp (show (i : ℝ) ≠ j by exact_mod_cast hne)).ae hr
  have htest' (i j : ℕ) : ∀ᵐ p ∂plane, i ≠ j → site p i ∈ s → site p j ∈ s →
      c (site p i) = c (site p j) → 0 < 2 * site p j - site p i → 2 * site p j - site p i ∈ s := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (htest i j h).mono fun _ hp _ => hp
  filter_upwards [ae_all_iff.mpr hmem, ae_all_iff.mpr fun i => ae_all_iff.mpr (htest' i)]
    with p hmem hr ha hna hb hnb k hk hband
  have hm (i : ℕ) (hlo : k ≤ i) (hhi : i ≤ 4*k) := hmem i (hband i hlo hhi)
  apply no_two_missing_reflections (fun n => c (site p n)) (k := k)
  · intro i hlo hhi heq
    have h := hr (2*i) i (by omega) (hm _ (by omega) (by omega)) (hm _ hlo (by omega)) heq
    have he : 2 * site p i - site p (2*i : ℕ) = p.1 := by simp [site]; ring
    rw [he] at h
    exact hna (h ha)
  · intro i hlo hhi heq
    have h := hr (2*i+2) i (by omega) (hm _ (by omega) (by omega)) (hm _ hlo (by omega)) heq
    have he : 2 * site p i - site p (2*i+2 : ℕ) = p.2 := by simp [site]; ring
    rw [he] at h
    exact hnb (h hb)

private def posBand (m r : ℝ) := Ioi (0 : ℝ) ∩ Ioo (m-r) (m+r)

private theorem ladder_inside {m r a b : ℝ} (hm : 0 < m) (hr : 0 < r) (ha : 0 < a)
    (h : (m+r ≤ a ∧ a < b ∧ b < m + 17/16*r) ∨
      (m - 17/16*r < b ∧ b < a ∧ a ≤ m-r)) :
    ∃ k : ℕ, 0 < k ∧ ∀ i : ℕ, k ≤ i → i ≤ 4*k → site (a,b) i ∈ posBand m r := by
  let d := |a-b|/2
  have hne : a-b ≠ 0 := by rcases h with h | h <;> linarith [h.2.1]
  have hd : 0 < d := half_pos (abs_pos.mpr hne)
  have hsmall : d < r/16 := by
    dsimp [d]
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · rw [abs_of_neg (sub_neg.mpr h₂)]
      linarith
    · rw [abs_of_pos (sub_pos.mpr h₂)]
      linarith
  let k := ⌈(r / 8) / d⌉₊
  have ht : 0 < (r / 8) / d := by positivity
  refine ⟨k, Nat.ceil_pos.mpr ht, ?_⟩
  have hlo : r / 8 ≤ (k : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hhi : (k : ℝ)*d < r/8 + d := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one ht.le) hd
    rwa [add_mul, div_mul_cancel₀ _ hd.ne', one_mul] at this
  intro i hik hi4
  have hi : (k : ℝ) ≤ i := by exact_mod_cast hik
  have hi' : (i : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hi4
  have hlo' := hlo.trans (mul_le_mul_of_nonneg_right hi hd.le)
  have hhi' : (i : ℝ) * d < r := by nlinarith [mul_le_mul_of_nonneg_right hi' hd.le]
  change 0 < a + i*(a-b)/2 ∧ m-r < a + i*(a-b)/2 ∧ a+i*(a-b)/2 < m+r
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · have hd' : d = -(a-b)/2 := by simp [d, abs_of_neg (sub_neg.mpr h₂)]
    rw [hd'] at hlo' hhi'
    exact ⟨by linarith, by linarith, by linarith⟩
  · have hd' : d = (a-b)/2 := by simp [d, abs_of_pos (sub_pos.mpr h₂)]
    rw [hd'] at hlo' hhi'
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem null_of_no_pairs {e : Set ℝ}
    (h : ∀ᵐ p ∂plane, p.1 ∈ e → p.2 ∈ e → p.1 < p.2 → False) : volume e = 0 := by
  have hdiag : ∀ᵐ p ∂plane, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
    exact Eventually.of_forall fun x => ((volume : Measure ℝ).ae_ne x).mono fun _ hy => Ne.symm hy
  have hn : plane (e ×ˢ e) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [h, Measure.measurePreserving_swap.quasiMeasurePreserving.ae h, hdiag]
      with p hp hs hne ⟨h₁, h₂⟩
    exact hne.lt_or_gt.elim (hp h₁ h₂) (hs h₂ h₁)
  simpa [Measure.prod_prod] using hn

private theorem enlarge_posBand {s : Set ℝ} {c : ℝ → Bool} {m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hreflect : Reflects s c) (hband : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ posBand m r → x ∈ s) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ posBand m (17/16*r) → x ∈ s := by
  let right := {x : ℝ | 0 < x ∧ m+r ≤ x ∧ x < m+17/16*r ∧ x ∉ s}
  let left := {x : ℝ | 0 < x ∧ m-17/16*r < x ∧ x ≤ m-r ∧ x ∉ s}
  have hg := ae_gap_on_ray hreflect hband
  have hright : volume right = 0 := by
    apply null_of_no_pairs
    filter_upwards [hg] with p hp ha hb hab
    obtain ⟨k, hk, hgrid⟩ := ladder_inside hm hr ha.1 (Or.inl ⟨ha.2.1, hab, hb.2.2.1⟩)
    exact hp ha.1 ha.2.2.2 hb.1 hb.2.2.2 k hk hgrid
  have hleft : volume left = 0 := by
    apply null_of_no_pairs
    filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg] with p hp hb ha hba
    obtain ⟨k, hk, hgrid⟩ := ladder_inside hm hr ha.1 (Or.inr ⟨hb.2.1, hba, ha.2.2.1⟩)
    exact hp ha.1 ha.2.2.2 hb.1 hb.2.2.2 k hk hgrid
  filter_upwards [hband, measure_eq_zero_iff_ae_notMem.mp hright,
    measure_eq_zero_iff_ae_notMem.mp hleft] with x hx hr' hl' hbig
  by_contra hxs
  rcases lt_or_ge x (m+r) with hhi | hhi
  · rcases lt_or_ge (m-r) x with hlo | hlo
    · exact hxs (hx ⟨hbig.1, hlo, hhi⟩)
    · exact hl' ⟨hbig.1, hbig.2.1, hlo, hxs⟩
  · exact hr' ⟨hbig.1, hhi, hbig.2.2, hxs⟩

private theorem exists_reflection_fibre {A : Set ℝ} (hA : MeasurableSet A)
    (hApos : A ⊆ Ioi 0) (hAvol : volume A ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ volume {x : ℝ | x ∈ A ∧ (x+m)/2 ∈ A} ≠ 0 := by
  by_contra! hz
  have hn : ∀ᵐ p ∂plane, 0 < p.1 → p.2 ∈ A → (p.2+p.1)/2 ∉ A := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · refine Eventually.of_forall fun m => ?_
      by_cases hm : 0 < m
      · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hz m hm)] with x hx _ hxA hxM
        exact hx ⟨hxA, hxM⟩
      · exact Eventually.of_forall fun _ hpos => (hm hpos).elim
    · exact (measurable_fst (measurableSet_Ioi (a := (0 : ℝ)))).imp ((measurable_snd hA).imp
        (hA.preimage (by fun_prop : Measurable fun p : ℝ × ℝ => (p.2+p.1)/2)).compl)
  apply hAvol
  apply null_of_no_pairs
  filter_upwards [(site_pair_qmp (by norm_num : (-4 : ℝ) ≠ 0)).ae hn] with p hp hx hy hxy
  have he : site p (-4) = 2*p.2-p.1 := by unfold site; ring
  change 0 < site p (-4) → site p 0 ∈ A → (site p 0 + site p (-4))/2 ∉ A at hp
  rw [he, show site p 0 = p.1 by simp [site]] at hp
  have hxpos : 0 < p.1 := hApos hx
  have heq : (p.1 + (2*p.2-p.1))/2 = p.2 := by ring
  rw [heq] at hp
  exact hp (by linarith) hx hy

private theorem exists_posBand {s : Set ℝ} {c : ℝ → Bool} (hs : MeasurableSet s)
    (hpos : s ⊆ Ioi 0) (hvol : volume s ≠ 0) (hc : Measurable c) (hreflect : Reflects s c) :
    ∃ m r : ℝ, 0 < m ∧ 0 < r ∧ ∀ᵐ x ∂(volume : Measure ℝ), x ∈ posBand m r → x ∈ s := by
  classical
  let part (b : Bool) := {x ∈ s | c x = b}
  have hpart (b : Bool) : MeasurableSet (part b) := hs.inter (hc (measurableSet_singleton b))
  have hex : ∃ b, volume (part b) ≠ 0 := by
    by_contra! hz
    apply hvol
    have heq : s = part false ∪ part true := by
      ext x
      change x ∈ s ↔ (x ∈ s ∧ c x = false) ∨ (x ∈ s ∧ c x = true)
      cases c x <;> simp
    rw [heq, measure_union_null (hz false) (hz true)]
  obtain ⟨b, hb⟩ := hex
  obtain ⟨m, hm, hfibre⟩ := exists_reflection_fibre (hpart b) (fun x hx => hpos hx.1) hb
  refine ⟨m, ?_⟩
  by_contra! hfail
  have hmiss : ∀ᵐ z ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ), 0 < z → z ∉ s →
      x ∈ part b → (x+z)/2 ∉ part b := by
    apply Measure.ae_ae_of_ae_prod (p := fun p : ℝ × ℝ => 0 < p.1 → p.1 ∉ s →
      p.2 ∈ part b → (p.2+p.1)/2 ∉ part b)
    filter_upwards [(site_pair_qmp (by norm_num : (-2 : ℝ) ≠ -1)).ae hreflect] with p hp
    intro hp0 hpout hx hmid
    have he1 : site p (-2) = p.2 := by unfold site; ring
    have he2 : site p (-1) = (p.2+p.1)/2 := by unfold site; ring
    change site p (-2) ∈ s → site p (-1) ∈ s → c (site p (-2)) = c (site p (-1)) →
      0 < 2 * site p (-1) - site p (-2) → 2 * site p (-1) - site p (-2) ∈ s at hp
    rw [he1, he2] at hp
    have he3 : 2 * ((p.2+p.1)/2) - p.2 = p.1 := by ring
    rw [he3] at hp
    exact hpout (hp hx.1 hmid.1 (hx.2.trans hmid.2.symm) hp0)
  have hex (n : ℕ) : ∃ z : ℝ, |z-m| < 1 / (n + 1 : ℝ) ∧
      ∀ᵐ x ∂(volume : Measure ℝ), x ∈ part b → (x+z)/2 ∉ part b := by
    have hf := hfail (1 / (n + 1 : ℝ)) hm (by positivity)
    obtain ⟨x, ⟨hxband, hxs⟩, hx⟩ := (hf.and_eventually hmiss).exists
    have hnear : |x-m| < 1/(n+1 : ℝ) := abs_lt.mpr ⟨by linarith [hxband.2.1], by linarith [hxband.2.2]⟩
    exact ⟨x, hnear, hx.mono fun y hy => hy hxband.1 hxs⟩
  choose z hzNear hzBad using hex
  have hlim : Tendsto (fun n => m - z n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [Real.norm_eq_abs, abs_sub_comm m] using (hzNear n).le
  let F := {x : ℝ | x ∈ part b ∧ (x+m)/2 ∈ part b}
  have hF : MeasurableSet F := (hpart b).inter ((hpart b).preimage (by fun_prop))
  apply hfibre
  have hbad (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ F → (m-z n)+x ∉ F := by
    filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) (m-z n)).quasiMeasurePreserving.ae (hzBad n)]
      with x hx hxin hadd
    apply hx hadd.1
    simpa only [show m-z n+x+z n = x+m by ring] using hxin.2
  let G := F ∩ ⋂ n, (fun x : ℝ => (m-z n)+x) ⁻¹' Fᶜ
  have hmG : MeasurableSet G := hF.inter (MeasurableSet.iInter fun n =>
    hF.compl.preimage (measurable_const_add _))
  have heG : G =ᵐ[volume] F := by
    filter_upwards [ae_all_iff.mpr hbad] with x hx
    exact ⟨fun hg => hg.1, fun hf => ⟨hf, mem_iInter.mpr fun n => hx n hf⟩⟩
  by_contra hFpos
  have hGpos : 0 < volume G := pos_iff_ne_zero.mpr ((measure_congr heG).trans_ne hFpos)
  obtain ⟨n, w, hw, u, hu, hdiff⟩ := (hlim.eventually
    (Measure.sub_mem_nhds_zero_of_addHaar_pos volume G hmG hGpos)).exists
  have hu' : m-z n+u ∉ F := mem_iInter.mp hu.2 n
  exact hu' ((show m-z n+u = w by linarith [hdiff]).symm ▸ hw.1)

/-- If almost every positive reflection of a same-class pair belongs to a measurable set of
positive measure, the set covers almost the entire positive axis. -/
theorem ae_mem_of_ae_same_class_reflection {support : Set ℝ} {colour : ℝ → Bool}
    (hsupport : MeasurableSet support) (hpositive : support ⊆ Ioi 0) (hnonnull : volume support ≠ 0)
    (hcolour : Measurable colour)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ support → pair.2 ∈ support → colour pair.1 = colour pair.2 →
      0 < 2 * pair.2 - pair.1 → 2 * pair.2 - pair.1 ∈ support) :
    ∀ᵐ point ∂volume.restrict (Ioi (0 : ℝ)), point ∈ support := by
  obtain ⟨m, r, hm, hr, hseed⟩ := exists_posBand hsupport hpositive hnonnull hcolour hreflect
  let radii (n : ℕ) := (17/16 : ℝ)^n * r
  have hstep (n : ℕ) : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ posBand m (radii n) → x ∈ support := by
    induction n with
    | zero => simpa [radii] using hseed
    | succ n ih =>
      have h := enlarge_posBand hm (show 0 < radii n by dsimp [radii]; positivity) hreflect ih
      simpa [radii, pow_succ, mul_comm, mul_left_comm, mul_assoc] using h
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr hstep] with x hx hpos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|x-m| / r) (by norm_num : (1 : ℝ) < 17/16)
  have hh := abs_lt.mp ((div_lt_iff₀ hr).mp hn)
  exact hx n ⟨hpos, by dsimp [radii]; linarith [hh.1], by dsimp [radii]; linarith [hh.2]⟩

end Submission.Lib.RealReflection
