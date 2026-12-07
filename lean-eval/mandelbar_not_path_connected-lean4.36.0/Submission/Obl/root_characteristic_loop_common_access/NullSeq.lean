import Submission.Port.RealIrreducible
import Mathlib

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Null sequence of Fatou components from a strip-crossing lemma

If the frontier of a closed bounded set `K ⊆ ℂ` is uniformly locally connected (in the strong
form proved in o039), then for every `d > 0` only finitely many components of `interior K` have
diameter at least `d`. The planar input is `MiddleSep`: of three disjoint crossings of a
vertical strip ordered by their left endpoints, the middle one separates the outer two.
-/

open Set Filter Topology Metric

namespace Submission.Obl.root_characteristic_loop_common_access

/-- A crossing of the vertical strip `a ≤ re ≤ b` inside the disc of radius `M`. -/
structure StripCross (a b M : ℝ) (β : ℝ → ℂ) : Prop where
  cont : Continuous β
  left : (β 0).re = a
  right : (β 1).re = b
  mem : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ (β t).re ∧ (β t).re ≤ b ∧ ‖β t‖ ≤ M

/-- The middle of three disjoint strip crossings, ordered by their left endpoints, separates
the outer two inside the open strip. -/
def MiddleSep : Prop :=
  ∀ a b M : ℝ, a < b → ∀ β₁ β₂ β₃ : ℝ → ℂ, StripCross a b M β₁ → StripCross a b M β₂ →
    StripCross a b M β₃ → Disjoint (β₁ '' Icc 0 1) (β₂ '' Icc 0 1) →
    Disjoint (β₂ '' Icc 0 1) (β₃ '' Icc 0 1) → (β₁ 0).im < (β₂ 0).im → (β₂ 0).im < (β₃ 0).im →
    ∀ S : Set ℂ, IsPreconnected S → (∀ w ∈ S, a < w.re ∧ w.re < b ∧ ‖w‖ ≤ M) →
      Disjoint S (β₂ '' Icc 0 1) → (S ∩ β₁ '' Icc 0 1).Nonempty →
      (S ∩ β₃ '' Icc 0 1).Nonempty → False

/-- A preconnected set missing the frontier of a closed set and meeting a component of its
interior lies in that component. -/
lemma preconnected_subset_component {K : Set ℂ} (hK : IsClosed K) {w₀ : ℂ} {C : Set ℂ}
    (hC : IsPreconnected C) (hCJ : Disjoint C (frontier K))
    (hCW : (C ∩ connectedComponentIn (interior K) w₀).Nonempty) :
    C ⊆ connectedComponentIn (interior K) w₀ := by
  have hsub : C ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hxK : x ∈ K
    · left
      by_contra hxi
      exact Set.disjoint_left.mp hCJ hx (by rw [hK.frontier_eq]; exact ⟨hxK, hxi⟩)
    · right; exact hxK
  obtain ⟨x, hxC, hxW⟩ := hCW
  have hxi : x ∈ interior K := connectedComponentIn_subset _ _ hxW
  have hCi : C ⊆ interior K := hC.subset_left_of_subset_union isOpen_interior
    hK.isOpen_compl (Set.disjoint_left.mpr fun y hy hyK => hyK (interior_subset hy)) hsub
    ⟨x, hxC, hxi⟩
  have := hC.subset_connectedComponentIn hxC hCi
  rwa [← connectedComponentIn_eq hxW] at this

/-- Distinct components of an open set are disjoint. -/
lemma disjoint_of_connectedComponentIn_ne {F : Set ℂ} {x y : ℂ}
    (h : connectedComponentIn F x ≠ connectedComponentIn F y) :
    Disjoint (connectedComponentIn F x) (connectedComponentIn F y) := by
  rw [Set.disjoint_left]
  intro w hwx hwy
  exact h ((connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwy).symm)

/-- **Extracting a strip crossing.** A path-connected open set containing points on both
sides of the strip `a ≤ re (r w) ≤ b` contains a crossing of it. -/
lemma exists_crossing {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W) {r : ℂ}
    {a b M : ℝ} (hab : a < b) (hWM : ∀ w ∈ W, ‖r * w‖ ≤ M) {u v : ℂ} (hu : u ∈ W) (hv : v ∈ W)
    (hua : (r * u).re < a) (hvb : b < (r * v).re) :
    ∃ β : ℝ → ℂ, StripCross a b M (fun t => r * β t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, β t ∈ W := by
  have hWpc : IsPathConnected W :=
    (hWo.isConnected_iff_isPathConnected).mp ⟨⟨u, hu⟩, hWc⟩
  obtain ⟨γ, hγ⟩ := (hWpc.joinedIn u hu v hv)
  set g : ℝ → ℂ := fun t => γ.extend t with hgdef
  have hgc : Continuous g := γ.continuous_extend
  have hgW : ∀ t, g t ∈ W := fun t => by
    simp only [hgdef, Path.extend, ContinuousMap.coe_mk]
    exact hγ _
  have hg0 : g 0 = u := γ.extend_zero
  have hg1 : g 1 = v := γ.extend_one
  set h : ℝ → ℝ := fun t => (r * g t).re with hhdef
  have hhc : Continuous h := Complex.continuous_re.comp (continuous_const.mul hgc)
  -- first time reaching `b`
  set T₁ := Icc (0 : ℝ) 1 ∩ h ⁻¹' Ici b with hT₁
  have hT₁c : IsClosed T₁ := isClosed_Icc.inter (isClosed_Ici.preimage hhc)
  have hT₁n : T₁.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    show b ≤ h 1; simp only [hhdef, hg1]; exact hvb.le⟩
  set t₁ := sInf T₁ with ht₁def
  have hT₁bdd : BddBelow T₁ := ⟨0, fun t ht => ht.1.1⟩
  have ht₁ : t₁ ∈ T₁ := hT₁c.csInf_mem hT₁n hT₁bdd
  have hbefore : ∀ t, 0 ≤ t → t < t₁ → h t < b := by
    intro t ht0 hlt
    by_contra hge
    push Not at hge
    exact absurd (csInf_le hT₁bdd ⟨⟨ht0, by linarith [ht₁.1.2]⟩, hge⟩) (not_le.mpr hlt)
  have ht₁b : h t₁ = b := by
    apply le_antisymm _ ht₁.2
    by_contra hgt
    push Not at hgt
    have ht₁0 : 0 < t₁ := by
      rcases ht₁.1.1.lt_or_eq with h' | h'
      · exact h'
      · exfalso; rw [← h'] at hgt; simp only [hhdef, hg0] at hgt; linarith
    -- by continuity `h` is close to `h t₁` just before `t₁`
    have hlim : Tendsto h (𝓝[<] t₁) (𝓝 (h t₁)) := (hhc.tendsto t₁).mono_left nhdsWithin_le_nhds
    have hev := hlim.eventually (lt_mem_nhds hgt)
    obtain ⟨t, ht, hti⟩ := (hev.and (Ioo_mem_nhdsLT ht₁0)).exists
    exact absurd (hbefore t hti.1.le hti.2) (not_lt.mpr ht.le)
  -- last time at `a` before `t₁`
  set T₀ := Icc (0 : ℝ) t₁ ∩ h ⁻¹' Iic a with hT₀
  have hT₀c : IsClosed T₀ := isClosed_Icc.inter (isClosed_Iic.preimage hhc)
  have hT₀n : T₀.Nonempty := ⟨0, ⟨le_rfl, ht₁.1.1⟩, by
    show h 0 ≤ a; simp only [hhdef, hg0]; exact hua.le⟩
  have hT₀b : BddAbove T₀ := ⟨t₁, fun t ht => ht.1.2⟩
  set t₀ := sSup T₀ with ht₀def
  have ht₀ : t₀ ∈ T₀ := hT₀c.csSup_mem hT₀n hT₀b
  have hafter : ∀ t, t₀ < t → t ≤ t₁ → a < h t := by
    intro t hlt hle
    by_contra hle'
    push Not at hle'
    exact absurd (le_csSup hT₀b ⟨⟨by linarith [ht₀.1.1], hle⟩, hle'⟩) (not_le.mpr hlt)
  have ht₀t₁ : t₀ < t₁ := by
    rcases ht₀.1.2.lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have h1 : h t₀ ≤ a := ht₀.2
      rw [h', ht₁b] at h1
      linarith
  have ht₀a : h t₀ = a := by
    apply le_antisymm ht₀.2
    by_contra hlt
    push Not at hlt
    have hlim : Tendsto h (𝓝[>] t₀) (𝓝 (h t₀)) := (hhc.tendsto t₀).mono_left nhdsWithin_le_nhds
    have hev := hlim.eventually (gt_mem_nhds hlt)
    obtain ⟨t, ht, hti⟩ := (hev.and (Ioo_mem_nhdsGT ht₀t₁)).exists
    exact absurd (hafter t hti.1 hti.2.le) (not_lt.mpr ht.le)
  -- the rescaled crossing
  refine ⟨fun s => g (t₀ + s * (t₁ - t₀)), ⟨?_, ?_, ?_, ?_⟩, fun s _ => hgW _⟩
  · exact continuous_const.mul (hgc.comp (by fun_prop))
  · simp only [zero_mul, add_zero]; exact ht₀a
  · simp only [one_mul, add_sub_cancel]; exact ht₁b
  · intro s hs
    have hle : t₀ ≤ t₀ + s * (t₁ - t₀) := by nlinarith [hs.1]
    have hle' : t₀ + s * (t₁ - t₀) ≤ t₁ := by nlinarith [hs.2]
    show a ≤ h (t₀ + s * (t₁ - t₀)) ∧ h (t₀ + s * (t₁ - t₀)) ≤ b ∧
      ‖r * g (t₀ + s * (t₁ - t₀))‖ ≤ M
    refine ⟨?_, ?_, hWM _ (hgW _)⟩
    · rcases hle.lt_or_eq with h' | h'
      · exact (hafter _ h' hle').le
      · rw [← h']; exact ht₀a.ge
    · rcases hle'.lt_or_eq with h' | h'
      · exact (hbefore _ (by linarith [ht₀.1.1]) h').le
      · rw [h']; exact ht₁b.le


lemma disjoint_image_mul {r : ℂ} (hr : r ≠ 0) {A B : Set ℂ} (h : Disjoint A B) :
    Disjoint ((fun x => r * x) '' A) ((fun x => r * x) '' B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have : y = x := mul_left_cancel₀ hr hxy
  exact Set.disjoint_left.mp h hx (this ▸ hy)

lemma image_comp_mul (r : ℂ) (β : ℝ → ℂ) (A : Set ℝ) :
    (fun t => r * β t) '' A = (fun x => r * x) '' (β '' A) := by
  rw [Set.image_image]

/-- **Core of the null sequence.** An injective family of interior components of a closed
bounded set with strongly uniformly locally connected frontier cannot all cross the same
strip. -/
theorem null_core (hms : MiddleSep) {K : Set ℂ} (hK : IsClosed K) {M₀ : ℝ}
    (hKb : ∀ w ∈ K, ‖w‖ ≤ M₀)
    (hulc : ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ frontier K, ∃ Λ ⊆ frontier K, IsCompact Λ ∧
      IsPreconnected Λ ∧ frontier K ∩ closedBall g ρ ⊆ Λ ∧ Λ ⊆ closedBall g η)
    {r : ℂ} (hr : ‖r‖ = 1) {a b : ℝ} (hab : a < b)
    (w : ℕ → ℂ)
    (hne : ∀ k l, k ≠ l →
      connectedComponentIn (interior K) (w k) ≠ connectedComponentIn (interior K) (w l))
    (u v : ℕ → ℂ) (hu : ∀ k, u k ∈ connectedComponentIn (interior K) (w k))
    (hv : ∀ k, v k ∈ connectedComponentIn (interior K) (w k))
    (hua : ∀ k, (r * u k).re < a) (hvb : ∀ k, b < (r * v k).re) : False := by
  have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; exact zero_ne_one hr
  set W : ℕ → Set ℂ := fun k => connectedComponentIn (interior K) (w k) with hWdef
  have hWo : ∀ k, IsOpen (W k) := fun k => isOpen_interior.connectedComponentIn
  have hWc : ∀ k, IsPreconnected (W k) := fun k => isPreconnected_connectedComponentIn
  have hWi : ∀ k, W k ⊆ interior K := fun k => connectedComponentIn_subset _ _
  have hWK : ∀ k, W k ⊆ K := fun k => (hWi k).trans interior_subset
  have hdisj : ∀ k l, k ≠ l → Disjoint (W k) (W l) := fun k l h =>
    disjoint_of_connectedComponentIn_ne (hne k l h)
  have hWJ : ∀ k, Disjoint (W k) (frontier K) := fun k =>
    Set.disjoint_left.mpr fun x hx hxJ => hxJ.2 (hWi k hx)
  set M := M₀ + (b - a) with hMdef
  have hWM : ∀ k, ∀ x ∈ W k, ‖r * x‖ ≤ M := by
    intro k x hx
    rw [norm_mul, hr, one_mul]
    have := hKb x (hWK k hx)
    linarith
  have hcross : ∀ k, ∃ β : ℝ → ℂ, StripCross a b M (fun t => r * β t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, β t ∈ W k :=
    fun k => exists_crossing (hWo k) (hWc k) hab (hWM k) (hu k) (hv k) (hua k) (hvb k)
  choose β hβ hβW using hcross
  have hmid : ∀ k, ∃ s ∈ Icc (0:ℝ) 1, (r * β k s).re = (a + b) / 2 := by
    intro k
    have hc : ContinuousOn (fun t => (r * β k t).re) (Icc 0 1) :=
      (Complex.continuous_re.comp (hβ k).cont).continuousOn
    have hmem : (a + b) / 2 ∈ Icc ((r * β k 0).re) ((r * β k 1).re) := by
      rw [(hβ k).left, (hβ k).right]; constructor <;> linarith
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc zero_le_one hc hmem
    exact ⟨s, hs, hs'⟩
  choose s hs hsmid using hmid
  set y : ℕ → ℂ := fun k => β k (s k) with hydef
  have hyW : ∀ k, y k ∈ W k := fun k => hβW k _ (hs k)
  obtain ⟨y₀, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0:ℂ) M₀).tendsto_subseq
    (x := y) (fun k => mem_closedBall_zero_iff.mpr (hKb _ (hWK k (hyW k))))
  have hy₀re : (r * y₀).re = (a + b) / 2 := by
    have h1 : Tendsto (fun n => (r * (y ∘ φ) n).re) atTop (𝓝 ((r * y₀).re)) :=
      (Complex.continuous_re.tendsto _).comp ((tendsto_const_nhds.mul hlim))
    have h2 : (fun n => (r * (y ∘ φ) n).re) = fun _ => (a + b) / 2 :=
      funext fun n => hsmid (φ n)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hy₀K : y₀ ∈ K := hK.mem_of_tendsto hlim (Eventually.of_forall fun n => hWK _ (hyW _))
  have hy₀J : y₀ ∈ frontier K := by
    rw [hK.frontier_eq]
    refine ⟨hy₀K, fun hi => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hi
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (ball_mem_nhds y₀ hε))
    have hbJ : Disjoint (ball y₀ ε) (frontier K) :=
      Set.disjoint_left.mpr fun x hx hxJ => hxJ.2 (hball hx)
    have hb1 := preconnected_subset_component hK (convex_ball y₀ ε).isPreconnected hbJ
      ⟨_, hN N le_rfl, hyW (φ N)⟩
    have hb2 := preconnected_subset_component hK (convex_ball y₀ ε).isPreconnected hbJ
      ⟨_, hN (N + 1) (Nat.le_succ N), hyW (φ (N + 1))⟩
    have hne' : φ N ≠ φ (N + 1) := (hφ (Nat.lt_succ_self N)).ne
    exact Set.disjoint_left.mp (hdisj _ _ hne') (hb1 (mem_ball_self hε)) (hb2 (mem_ball_self hε))
  set η := (b - a) / 4 with hηdef
  have hη : 0 < η := by linarith
  obtain ⟨ρ, hρ, hΛ⟩ := hulc η hη
  obtain ⟨Λ, hΛJ, -, hΛpre, hΛball, hΛη⟩ := hΛ y₀ hy₀J
  set ρ' := min ρ η with hρ'def
  have hρ' : 0 < ρ' := lt_min hρ hη
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'η : ρ' ≤ η := min_le_right _ _
  -- the strip and norm bounds near the limit
  have hnear : ∀ x ∈ closedBall y₀ η, a < (r * x).re ∧ (r * x).re < b ∧ ‖r * x‖ ≤ M := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 : |(r * x).re - (r * y₀).re| ≤ η := by
      rw [← Complex.sub_re, ← mul_sub]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hr, one_mul]; exact hx)
    rw [hy₀re] at h1
    have h2 := abs_le.mp h1
    have h3 : ‖r * x‖ ≤ M := by
      rw [norm_mul, hr, one_mul]
      have h4 : ‖x‖ ≤ ‖y₀‖ + ‖x - y₀‖ := norm_le_norm_add_norm_sub' x y₀
      have h5 := hKb y₀ hy₀K
      linarith
    exact ⟨by linarith [h2.1], by linarith [h2.2], h3⟩
  -- the final contradiction for three ordered indices
  have final : ∀ k₁ k₂ k₃ : ℕ, k₁ ≠ k₂ → k₂ ≠ k₃ → k₁ ≠ k₃ →
      y k₁ ∈ ball y₀ (ρ' / 2) → y k₃ ∈ ball y₀ (ρ' / 2) →
      (r * β k₁ 0).im < (r * β k₂ 0).im → (r * β k₂ 0).im < (r * β k₃ 0).im → False := by
    intro k₁ k₂ k₃ h12 h23 h13 hy1 hy3 hlt1 hlt2
    set σ : ℝ → ℂ := fun t => y k₁ + (t : ℂ) * (y k₃ - y k₁) with hσdef
    have hσc : Continuous σ := by simp only [hσdef]; fun_prop
    have hσ0 : σ 0 = y k₁ := by simp [hσdef]
    have hσ1 : σ 1 = y k₃ := by simp [hσdef]
    have hσball : ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ ball y₀ (ρ' / 2) := by
      intro t ht
      have := (convex_ball y₀ (ρ' / 2)) hy1 hy3 (sub_nonneg.mpr ht.2) ht.1 (by ring)
      convert this using 1
      simp only [hσdef, Complex.real_smul]
      push_cast; ring
    have hσcl : ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ closedBall y₀ ρ := fun t ht =>
      ball_subset_closedBall (ball_subset_ball (by linarith) (hσball t ht))
    have hση : ∀ t ∈ Icc (0:ℝ) 1, σ t ∈ closedBall y₀ η := fun t ht =>
      ball_subset_closedBall (ball_subset_ball (by linarith) (hσball t ht))
    set T := Icc (0:ℝ) 1 ∩ σ ⁻¹' frontier K with hTdef
    have hTc : IsClosed T := isClosed_Icc.inter (isClosed_frontier.preimage hσc)
    have hTn : T.Nonempty := by
      by_contra hT
      have hdis : Disjoint (σ '' Icc 0 1) (frontier K) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hJ
        exact hT ⟨t, ht, hJ⟩
      have hseg := preconnected_subset_component hK (isPreconnected_Icc.image σ hσc.continuousOn)
        hdis ⟨σ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, by rw [hσ0]; exact hyW k₁⟩
      have h1 : σ 1 ∈ W k₁ := hseg ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      rw [hσ1] at h1
      exact Set.disjoint_left.mp (hdisj _ _ h13) h1 (hyW k₃)
    have hTbb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
    have hTba : BddAbove T := ⟨1, fun t ht => ht.1.2⟩
    set tp := sInf T with htpdef
    set tq := sSup T with htqdef
    have htp : tp ∈ T := hTc.csInf_mem hTn hTbb
    have htq : tq ∈ T := hTc.csSup_mem hTn hTba
    have hyJ1 : y k₁ ∉ frontier K := fun h => Set.disjoint_left.mp (hWJ k₁) (hyW k₁) h
    have hyJ3 : y k₃ ∉ frontier K := fun h => Set.disjoint_left.mp (hWJ k₃) (hyW k₃) h
    have htp0 : 0 < tp := by
      rcases htp.1.1.lt_or_eq with h | h
      · exact h
      · exfalso; apply hyJ1; rw [← hσ0, h]; exact htp.2
    have htq1 : tq < 1 := by
      rcases htq.1.2.lt_or_eq with h | h
      · exact h
      · exfalso; apply hyJ3; rw [← hσ1, ← h]; exact htq.2
    have hpre : σ '' Ico 0 tp ⊆ W k₁ := by
      apply preconnected_subset_component hK (isPreconnected_Ico.image σ hσc.continuousOn)
      · rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hJ
        exact absurd (csInf_le hTbb ⟨⟨ht.1, by linarith [ht.2, htp.1.2]⟩, hJ⟩) (not_le.mpr ht.2)
      · exact ⟨σ 0, ⟨0, ⟨le_rfl, htp0⟩, rfl⟩, by rw [hσ0]; exact hyW k₁⟩
    have hpost : σ '' Ioc tq 1 ⊆ W k₃ := by
      apply preconnected_subset_component hK (isPreconnected_Ioc.image σ hσc.continuousOn)
      · rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hJ
        exact absurd (le_csSup hTba ⟨⟨by linarith [ht.1, htq.1.1], ht.2⟩, hJ⟩) (not_le.mpr ht.1)
      · exact ⟨σ 1, ⟨1, ⟨htq1, le_rfl⟩, rfl⟩, by rw [hσ1]; exact hyW k₃⟩
    have hpΛ : σ tp ∈ Λ := hΛball ⟨htp.2, hσcl tp htp.1⟩
    have hqΛ : σ tq ∈ Λ := hΛball ⟨htq.2, hσcl tq htq.1⟩
    set S := σ '' Icc 0 tp ∪ Λ ∪ σ '' Icc tq 1 with hSdef
    have hSpre : IsPreconnected S := by
      have h1 : IsPreconnected (σ '' Icc 0 tp ∪ Λ) :=
        (isPreconnected_Icc.image σ hσc.continuousOn).union (σ tp)
          ⟨tp, ⟨htp.1.1, le_rfl⟩, rfl⟩ hpΛ hΛpre
      exact h1.union (σ tq) (Or.inr hqΛ) ⟨tq, ⟨le_rfl, htq.1.2⟩, rfl⟩
        (isPreconnected_Icc.image σ hσc.continuousOn)
    have hSη : S ⊆ closedBall y₀ η := by
      rintro x ((⟨t, ht, rfl⟩ | hx) | ⟨t, ht, rfl⟩)
      · exact hση t ⟨ht.1, ht.2.trans htp.1.2⟩
      · exact hΛη hx
      · exact hση t ⟨htq.1.1.trans ht.1, ht.2⟩
    have hSβ : Disjoint S (β k₂ '' Icc 0 1) := by
      rw [Set.disjoint_left]
      intro x hxS hxβ
      obtain ⟨t', ht', rfl⟩ := hxβ
      have hW2 : β k₂ t' ∈ W k₂ := hβW k₂ t' ht'
      rcases hxS with (⟨t, ht, hσt⟩ | hx) | ⟨t, ht, hσt⟩
      · rcases ht.2.lt_or_eq with h | h
        · exact Set.disjoint_left.mp (hdisj _ _ h12) (hpre ⟨t, ⟨ht.1, h⟩, rfl⟩) (hσt ▸ hW2)
        · rw [h] at hσt
          exact Set.disjoint_left.mp (hWJ k₂) hW2 (hσt ▸ htp.2)
      · exact Set.disjoint_left.mp (hWJ k₂) hW2 (hΛJ hx)
      · rcases ht.1.lt_or_eq with h | h
        · exact Set.disjoint_left.mp (hdisj _ _ h23.symm) (hpost ⟨t, ⟨h, ht.2⟩, rfl⟩) (hσt ▸ hW2)
        · rw [← h] at hσt
          exact Set.disjoint_left.mp (hWJ k₂) hW2 (hσt ▸ htq.2)
    have hS1 : y k₁ ∈ S := Or.inl (Or.inl ⟨0, ⟨le_rfl, htp.1.1⟩, hσ0⟩)
    have hS3 : y k₃ ∈ S := Or.inr ⟨1, ⟨htq.1.2, le_rfl⟩, hσ1⟩
    refine hms a b M hab (fun t => r * β k₁ t) (fun t => r * β k₂ t) (fun t => r * β k₃ t)
      (hβ k₁) (hβ k₂) (hβ k₃) ?_ ?_ hlt1 hlt2 ((fun x => r * x) '' S) ?_ ?_ ?_ ?_ ?_
    · rw [image_comp_mul, image_comp_mul]
      exact disjoint_image_mul hr0 (Set.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨t1, ht1, rfl⟩ := hx1
        obtain ⟨t2, ht2, h2⟩ := hx2
        exact Set.disjoint_left.mp (hdisj _ _ h12) (hβW k₁ t1 ht1) (h2 ▸ hβW k₂ t2 ht2))
    · rw [image_comp_mul, image_comp_mul]
      exact disjoint_image_mul hr0 (Set.disjoint_left.mpr fun x hx1 hx2 => by
        obtain ⟨t1, ht1, rfl⟩ := hx1
        obtain ⟨t2, ht2, h2⟩ := hx2
        exact Set.disjoint_left.mp (hdisj _ _ h23) (hβW k₂ t1 ht1) (h2 ▸ hβW k₃ t2 ht2))
    · exact hSpre.image _ (continuous_const.mul continuous_id).continuousOn
    · rintro _ ⟨x, hx, rfl⟩
      exact hnear x (hSη hx)
    · rw [image_comp_mul]; exact disjoint_image_mul hr0 hSβ
    · exact ⟨r * y k₁, ⟨y k₁, hS1, rfl⟩, ⟨s k₁, hs k₁, rfl⟩⟩
    · exact ⟨r * y k₃, ⟨y k₃, hS3, rfl⟩, ⟨s k₃, hs k₃, rfl⟩⟩
  -- three indices near the limit
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (ball_mem_nhds y₀ (half_pos hρ')))
  have hdistinct : ∀ k l, k ≠ l → (r * β k 0).im ≠ (r * β l 0).im := by
    intro k l hkl him
    have hre : (r * β k 0).re = (r * β l 0).re := by rw [(hβ k).left, (hβ l).left]
    have heq : r * β k 0 = r * β l 0 := Complex.ext hre him
    have heq' : β k 0 = β l 0 := mul_left_cancel₀ hr0 heq
    exact Set.disjoint_left.mp (hdisj _ _ hkl) (hβW k 0 ⟨le_rfl, zero_le_one⟩)
      (heq' ▸ hβW l 0 ⟨le_rfl, zero_le_one⟩)
  set k₁ := φ N
  set k₂ := φ (N + 1)
  set k₃ := φ (N + 2)
  have h12 : k₁ ≠ k₂ := (hφ (by omega : N < N + 1)).ne
  have h23 : k₂ ≠ k₃ := (hφ (by omega : N + 1 < N + 2)).ne
  have h13 : k₁ ≠ k₃ := (hφ (by omega : N < N + 2)).ne
  have hb1 : y k₁ ∈ ball y₀ (ρ' / 2) := hN N le_rfl
  have hb2 : y k₂ ∈ ball y₀ (ρ' / 2) := hN (N + 1) (by omega)
  have hb3 : y k₃ ∈ ball y₀ (ρ' / 2) := hN (N + 2) (by omega)
  rcases lt_or_gt_of_ne (hdistinct k₁ k₂ h12) with a12 | a12 <;>
  rcases lt_or_gt_of_ne (hdistinct k₂ k₃ h23) with a23 | a23 <;>
  rcases lt_or_gt_of_ne (hdistinct k₁ k₃ h13) with a13 | a13
  · exact final k₁ k₂ k₃ h12 h23 h13 hb1 hb3 a12 a23
  · linarith
  · exact final k₁ k₃ k₂ h13 h23.symm h12 hb1 hb2 a13 a23
  · exact final k₃ k₁ k₂ h13.symm h12 h23.symm hb3 hb2 a13 a12
  · exact final k₂ k₁ k₃ h12.symm h13 h23 hb2 hb3 a12 a13
  · exact final k₂ k₃ k₁ h23 h13.symm h12.symm hb2 hb1 a23 a13
  · linarith
  · exact final k₃ k₂ k₁ h23.symm h12.symm h13.symm hb3 hb1 a23 a12


/-- The rotation used for horizontal or vertical strips. -/
noncomputable def stripRot (o : Bool) : ℂ := if o then 1 else -Complex.I

lemma norm_stripRot (o : Bool) : ‖stripRot o‖ = 1 := by
  cases o <;> simp [stripRot]

/-- A large component crosses a grid strip in one of the two directions. -/
lemma exists_grid_crossing {U : Set ℂ} {d M₀ : ℝ} (hd : 0 < d) (hUb : ∀ w ∈ U, ‖w‖ ≤ M₀)
    (hdiam : d ≤ Metric.diam U) :
    ∃ (o : Bool) (j : ℤ) (u v : ℂ), u ∈ U ∧ v ∈ U ∧ |(j : ℝ)| ≤ M₀ / (d / 16) + 1 ∧
      (stripRot o * u).re < j * (d / 16) ∧ ((j : ℝ) + 1) * (d / 16) < (stripRot o * v).re := by
  set s := d / 16 with hsdef
  have hs : 0 < s := by positivity
  obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ U, ∃ v ∈ U, d / 2 < dist u v := by
    by_contra hcon
    push Not at hcon
    have := Metric.diam_le_of_forall_dist_le (by positivity) hcon
    linarith
  have hsplit : d / 4 < |u.re - v.re| ∨ d / 4 < |u.im - v.im| := by
    by_contra hcon
    push Not at hcon
    have h1 : ‖u - v‖ ≤ |(u - v).re| + |(u - v).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [← dist_eq_norm] at h1
    simp only [Complex.sub_re, Complex.sub_im] at h1
    linarith [hcon.1, hcon.2]
  -- a grid index between two real numbers at distance more than `4 s`
  have grid : ∀ x y : ℝ, |x| ≤ M₀ → 4 * s < y - x →
      ∃ j : ℤ, |(j : ℝ)| ≤ M₀ / s + 1 ∧ x < j * s ∧ ((j : ℝ) + 1) * s < y := by
    intro x y hx hxy
    refine ⟨⌊x / s⌋ + 1, ?_, ?_, ?_⟩
    · have h1 := Int.floor_le (x / s)
      have h2 := Int.lt_floor_add_one (x / s)
      have h3 : |x / s| ≤ M₀ / s := by
        rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right hx hs.le
      rw [abs_le] at h3 ⊢
      push_cast
      constructor <;> linarith [h3.1, h3.2]
    · have h2 := Int.lt_floor_add_one (x / s)
      push_cast
      have := (div_lt_iff₀ hs).mp h2
      linarith
    · have h1 := Int.floor_le (x / s)
      push_cast
      have := (le_div_iff₀ hs).mp h1
      nlinarith
  rcases hsplit with hre | him
  · -- horizontal strip
    have hu' := (Complex.abs_re_le_norm u).trans (hUb u hu)
    have hv' := (Complex.abs_re_le_norm v).trans (hUb v hv)
    rcases lt_or_ge u.re v.re with h | h
    · obtain ⟨j, hj, h1, h2⟩ := grid u.re v.re hu' (by rw [abs_sub_comm, abs_of_pos (by linarith)] at hre; linarith)
      exact ⟨true, j, u, v, hu, hv, hj, by simpa [stripRot] using h1, by simpa [stripRot] using h2⟩
    · obtain ⟨j, hj, h1, h2⟩ := grid v.re u.re hv' (by rw [abs_of_nonneg (by linarith)] at hre; linarith)
      exact ⟨true, j, v, u, hv, hu, hj, by simpa [stripRot] using h1, by simpa [stripRot] using h2⟩
  · -- vertical strip, rotated by `-i`
    have hu' := (Complex.abs_im_le_norm u).trans (hUb u hu)
    have hv' := (Complex.abs_im_le_norm v).trans (hUb v hv)
    have hrot : ∀ w : ℂ, (stripRot false * w).re = w.im := fun w => by simp [stripRot]
    rcases lt_or_ge u.im v.im with h | h
    · obtain ⟨j, hj, h1, h2⟩ := grid u.im v.im hu' (by rw [abs_sub_comm, abs_of_pos (by linarith)] at him; linarith)
      exact ⟨false, j, u, v, hu, hv, hj, by rw [hrot]; exact h1, by rw [hrot]; exact h2⟩
    · obtain ⟨j, hj, h1, h2⟩ := grid v.im u.im hv' (by rw [abs_of_nonneg (by linarith)] at him; linarith)
      exact ⟨false, j, v, u, hv, hu, hj, by rw [hrot]; exact h1, by rw [hrot]; exact h2⟩


/-- **Null sequence.** For a closed bounded set whose frontier is strongly uniformly locally
connected, only finitely many components of the interior have diameter at least `d`. -/
theorem null_of_middle_separates_general (hms : MiddleSep) {K : Set ℂ} (hK : IsClosed K)
    {M₀ : ℝ} (hKb : ∀ w ∈ K, ‖w‖ ≤ M₀)
    (hulc : ∀ η > (0:ℝ), ∃ ρ > (0:ℝ), ∀ g ∈ frontier K, ∃ Λ ⊆ frontier K, IsCompact Λ ∧
      IsPreconnected Λ ∧ frontier K ∩ closedBall g ρ ⊆ Λ ∧ Λ ⊆ closedBall g η)
    (d : ℝ) (hd : 0 < d) :
    {U : Set ℂ | (∃ w₀ ∈ interior K, U = connectedComponentIn (interior K) w₀) ∧
      d ≤ Metric.diam U}.Finite := by
  set S := {U : Set ℂ | (∃ w₀ ∈ interior K, U = connectedComponentIn (interior K) w₀) ∧
      d ≤ Metric.diam U} with hSdef
  by_contra hS
  set s := d / 16 with hsdef
  have hs : 0 < s := by positivity
  set N₀ : ℕ := ⌈M₀ / s + 1⌉₊ with hN₀def
  have hlab : ∀ U ∈ S, ∃ (o : Bool) (j : ℤ) (w₀ u v : ℂ), w₀ ∈ interior K ∧
      U = connectedComponentIn (interior K) w₀ ∧ u ∈ U ∧ v ∈ U ∧ |(j : ℝ)| ≤ M₀ / s + 1 ∧
      (stripRot o * u).re < j * s ∧ ((j : ℝ) + 1) * s < (stripRot o * v).re := by
    rintro U ⟨⟨w₀, hw₀, rfl⟩, hdiam⟩
    have hUb : ∀ w ∈ connectedComponentIn (interior K) w₀, ‖w‖ ≤ M₀ := fun w hw =>
      hKb w (interior_subset (connectedComponentIn_subset _ _ hw))
    obtain ⟨o, j, u, v, hu, hv, hj, h1, h2⟩ := exists_grid_crossing hd hUb hdiam
    exact ⟨o, j, w₀, u, v, hw₀, rfl, hu, hv, hj, h1, h2⟩
  choose! o j w₀ u v hw₀ hUeq hu hv hj h1 h2 using hlab
  set L : Set (Bool × ℤ) := univ ×ˢ Icc (-(N₀ : ℤ)) N₀ with hLdef
  have hL : L.Finite := finite_univ.prod (Set.finite_Icc _ _)
  have hlabL : ∀ U ∈ S, (o U, j U) ∈ L := by
    intro U hU
    refine ⟨mem_univ _, ?_⟩
    have hjU := abs_le.mp (hj U hU)
    have hN : M₀ / s + 1 ≤ (N₀ : ℝ) := Nat.le_ceil _
    constructor
    · have : (-(N₀ : ℝ)) ≤ (j U : ℝ) := by linarith [hjU.1]
      exact_mod_cast this
    · have : (j U : ℝ) ≤ (N₀ : ℝ) := by linarith [hjU.2]
      exact_mod_cast this
  obtain ⟨l₀, hl₀L, hinf⟩ : ∃ l ∈ L, {U | U ∈ S ∧ (o U, j U) = l}.Infinite := by
    by_contra hcon
    push Not at hcon
    apply hS
    refine (hL.biUnion fun l hl => hcon l hl).subset ?_
    intro U hU
    exact mem_biUnion (hlabL U hU) ⟨hU, rfl⟩
  let e := hinf.natEmbedding
  set W : ℕ → Set ℂ := fun k => (e k : Set ℂ) with hWdef
  have hWS : ∀ k, W k ∈ S ∧ (o (W k), j (W k)) = l₀ := fun k => (e k).2
  have hoj : ∀ k, o (W k) = l₀.1 ∧ j (W k) = l₀.2 := fun k => by
    rw [← (hWS k).2]; exact ⟨rfl, rfl⟩
  have hab : (l₀.2 : ℝ) * s < ((l₀.2 : ℝ) + 1) * s := by nlinarith
  refine null_core hms hK hKb hulc (norm_stripRot l₀.1) hab (fun k => w₀ (W k)) ?_
    (fun k => u (W k)) (fun k => v (W k)) ?_ ?_ ?_ ?_
  · intro k l hkl heq
    apply hkl
    have h1 : W k = W l := by
      rw [hUeq (W k) (hWS k).1, hUeq (W l) (hWS l).1]; exact heq
    exact e.injective (Subtype.ext h1)
  · intro k
    exact (hUeq (W k) (hWS k).1).le (hu (W k) (hWS k).1)
  · intro k
    exact (hUeq (W k) (hWS k).1).le (hv (W k) (hWS k).1)
  · intro k
    have := h1 (W k) (hWS k).1
    rwa [(hoj k).1, (hoj k).2] at this
  · intro k
    have := h2 (W k) (hWS k).1
    rwa [(hoj k).1, (hoj k).2] at this

end Submission.Obl.root_characteristic_loop_common_access
