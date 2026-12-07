import Submission.Port.RealIrreducible
import Submission.Obl.gate_critical_phase_sweep.Basic

-- v4.36 port: noncomputable section
noncomputable section


open Filter Topology Set

namespace Submission.Obl.gate_critical_phase_sweep

lemma approximate_ivt {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {b : T → ℝ} {e v : ℝ}
    (hb : ∀ t, ∀ᶠ s in 𝓝 t, |b s - b t| < e)
    {x y : T} (hx : b x < v) (hy : v < b y) : ∃ t, |b t - v| ≤ e := by
  by_contra! hn
  have hneg (t : T) (ht : b t < v) : b t + e < v := by
    have h := hn t
    rw [abs_of_neg (sub_neg.mpr ht)] at h
    linarith
  have hpos (t : T) (ht : v < b t) : v + e < b t := by
    have h := hn t
    rw [abs_of_pos (sub_pos.mpr ht)] at h
    linarith
  have he : 0 < e := by
    have := mem_of_mem_nhds (hb x)
    simpa using this
  have hopen1 : IsOpen {t | b t < v} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [hb t] with s hs
    have := (abs_lt.mp hs).2
    have := hneg t ht
    linarith
  have hopen2 : IsOpen {t | v < b t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    filter_upwards [hb t] with s hs
    have := (abs_lt.mp hs).1
    have := hpos t ht
    linarith
  have hcover : (univ : Set T) ⊆ {t | b t < v} ∪ {t | v < b t} := by
    intro t _
    have hne : b t ≠ v := by intro ht; simpa [ht, he.le.not_gt] using hn t
    exact lt_or_gt_of_ne hne
  have hd : Disjoint {t | b t < v} {t | v < b t} := by
    rw [disjoint_left]
    intro t ht hs
    exact lt_asymm (show b t < v from ht) (show v < b t from hs)
  have hsub := isPreconnected_univ.subset_left_of_subset_union hopen1 hopen2 hd hcover
    ⟨x, mem_univ x, hx⟩
  exact lt_asymm (hsub (mem_univ y)) hy

def rectangle (a b L : ℝ) : Set ℂ := {w | a ≤ w.re ∧ w.re ≤ b ∧ |w.im| ≤ L}

lemma rectangle_compact (a b L : ℝ) : IsCompact (rectangle a b L) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im.abs continuous_const))
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨|a| + |b| + |L|, ?_⟩
    rintro w ⟨ha, hb, hL⟩
    have hre : |w.re| ≤ |a| + |b| := abs_le.mpr ⟨by
      have := neg_abs_le a
      have := abs_nonneg b
      linarith, by
      have := le_abs_self b
      have := abs_nonneg a
      linarith⟩
    calc
      ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      _ ≤ |a| + |b| + |L| := by linarith [le_abs_self L]

lemma holomorphic_injective_open {Ψ : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hd : DifferentiableOn ℂ Ψ D) (hi : InjOn Ψ D) {w : ℂ} (hw : w ∈ D)
    {V : Set ℂ} (hV : V ∈ 𝓝 w) : Ψ '' V ∈ 𝓝 (Ψ w) := by
  have hn : ¬ ∀ᶠ u in 𝓝 w, Ψ u = Ψ w := by
    intro he
    have hh : ({w} : Set ℂ) ∈ 𝓝 w := by
      filter_upwards [he, hD.mem_nhds hw] with u hu huD
      exact hi huD hw hu
    apply not_isOpen_singleton w
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    simpa only [mem_singleton_iff.mp hu] using hh
  exact ((hd.analyticOnNhd hD w hw).eventually_constant_or_nhds_le_map_nhds.resolve_left hn)
    (image_mem_map hV)

/-- A transit landing and its control of earlier visits to the enlarged window. -/
structure Landing (Ψ : ℂ → ℂ) (y : ℕ → ℂ) (B : ℂ) (x L e : ℝ) where
  n : ℕ
  ξ : ℂ
  lo : x ≤ ξ.re
  hi : ξ.re < x + 2
  height : |ξ.im| ≤ L
  hit : y n = Ψ ξ
  error : ‖ξ - (B + n)‖ < e
  visit : ∀ m, m ≤ n + 2 → ∀ u : ℂ,
    x - 1 ≤ u.re → u.re ≤ x + 3 → |u.im| ≤ L + 1 →
    y m = Ψ u → ‖u - (B + m)‖ < e

lemma Landing.no_early {Ψ : ℂ → ℂ} {y : ℕ → ℂ} {B : ℂ} {x L e : ℝ}
    (h : Landing Ψ y B x L e) (he : e < 1 / 2) {m : ℕ} (hm : m + 3 ≤ h.n) :
    y m ∉ Ψ '' rectangle x (x + 2) L := by
  rintro ⟨u, ⟨hu1, hu2, hu3⟩, hu⟩
  have hvisit := re_error (h.visit m (by omega) u (by linarith) (by linarith)
    (by linarith) hu.symm)
  have hland := re_error h.error
  simp only [Complex.add_re, Complex.natCast_re] at hvisit hland
  have hnm : (m : ℝ) + 3 ≤ h.n := by exact_mod_cast hm
  have hv := (abs_lt.mp hvisit).2
  have hl := (abs_lt.mp hland).1
  have := h.hi
  linarith

lemma landings_locally_close {T : Type*} [TopologicalSpace T]
    {Ψ : ℂ → ℂ} {y : ℕ → T → ℂ} {B : T → ℂ} {x L e : ℝ}
    (he : 0 < e) (he' : e < 1 / 2)
    (hc : ∀ n, Continuous (y n))
    (hΨ : ContinuousOn Ψ (rectangle x (x + 2) L))
    (ho : ∀ w ∈ rectangle x (x + 2) L, ∀ V ∈ 𝓝 w, Ψ '' V ∈ 𝓝 (Ψ w))
    (h : ∀ t, Landing Ψ (fun n => y n t) (B t) x L e) :
    ∀ t, ∀ᶠ s in 𝓝 t, |(B s).re - (B t).re| < 3 * e := by
  intro t
  let K := rectangle x (x + 2) L
  have hclosed : IsClosed (Ψ '' K) := ((rectangle_compact x (x + 2) L).image_of_continuousOn hΨ).isClosed
  have hearly : ∀ᶠ s in 𝓝 t, ∀ m ∈ Set.Iic (h t).n,
      m + 3 ≤ (h t).n → y m s ∉ Ψ '' K := by
    apply (Filter.eventually_all_finite (Set.finite_Iic (h t).n)).mpr
    intro m hm
    by_cases hm' : m + 3 ≤ (h t).n
    · have hmE : ∀ᶠ s in 𝓝 t, y m s ∉ Ψ '' K :=
        (hc m).continuousAt.preimage_mem_nhds
          (hclosed.isOpen_compl.mem_nhds ((h t).no_early he' hm'))
      exact hmE.mono (fun s hs _ => hs)
    · exact Filter.Eventually.of_forall (fun s => fun h' => (hm' h').elim)
  let ξ := (h t).ξ
  have hξ : ξ ∈ K := ⟨(h t).lo, (h t).hi.le, (h t).height⟩
  let V := {u : ℂ | dist u ξ < e ∧ x - 1 < u.re ∧ u.re < x + 3 ∧ |u.im| < L + 1}
  have hV : V ∈ 𝓝 ξ := by
    apply (isOpen_lt (continuous_id.dist continuous_const) continuous_const |>.inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt Complex.continuous_im.abs continuous_const)))).mem_nhds
    exact ⟨by simpa using he, by show x - 1 < (h t).ξ.re; linarith [(h t).lo],
      by show (h t).ξ.re < x + 3; linarith [(h t).hi],
      by show |(h t).ξ.im| < L + 1; linarith [(h t).height]⟩
  have hnear : ∀ᶠ s in 𝓝 t, y (h t).n s ∈ Ψ '' V := by
    apply (hc (h t).n).continuousAt.preimage_mem_nhds
    rw [(h t).hit]
    exact ho ξ hξ V hV
  filter_upwards [hearly, hnear] with s hs hvs
  have hn : (h t).n ≤ (h s).n + 2 := by
    by_contra hn
    have hm : (h s).n + 3 ≤ (h t).n := by omega
    apply hs (h s).n (by simp only [mem_Iic]; omega) hm
    exact ⟨(h s).ξ, ⟨(h s).lo, (h s).hi.le, (h s).height⟩, (h s).hit.symm⟩
  obtain ⟨u, hu, huy⟩ := hvs
  have hv := re_error ((h s).visit (h t).n hn u hu.2.1.le hu.2.2.1.le
    hu.2.2.2.le huy.symm)
  have ht := re_error (h t).error
  have hdiff := re_error (show ‖u - ξ‖ < e from (dist_eq_norm u ξ) ▸ hu.1)
  simp only [Complex.add_re, Complex.natCast_re] at hv ht
  dsimp [ξ] at hdiff
  rw [abs_lt] at hv ht hdiff ⊢
  constructor <;> linarith

end Submission.Obl.gate_critical_phase_sweep
