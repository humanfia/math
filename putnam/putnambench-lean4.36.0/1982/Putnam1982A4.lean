import Mathlib

open Function Filter Topology

private lemma putnam_1982_a4_energy {f g : ℝ → ℝ}
    (hf0 : f 0 = 1) (hg0 : g 0 = 0)
    (hfcd : ContDiff ℝ 1 f) (hgcd : ContDiff ℝ 1 g)
    (hode : ∀ x : ℝ, deriv f x = -1 * (g x)^3 ∧ deriv g x = (f x)^3) :
    ∀ x : ℝ, f x ^ 4 + g x ^ 4 = 1 := by
  have hE_diff : Differentiable ℝ (fun t : ℝ => f t ^ 4 + g t ^ 4) := by
    fun_prop
  have hE_deriv : ∀ x : ℝ, deriv (fun t : ℝ => f t ^ 4 + g t ^ 4) x = 0 := by
    intro x
    have hfd : DifferentiableAt ℝ f x := (hfcd.differentiable (by norm_num)) x
    have hgd : DifferentiableAt ℝ g x := (hgcd.differentiable (by norm_num)) x
    change deriv (f ^ 4 + g ^ 4) x = 0
    rw [deriv_add (hfd.pow 4) (hgd.pow 4), deriv_pow hfd 4, deriv_pow hgd 4]
    rw [(hode x).1, (hode x).2]
    ring
  intro x
  have hconst := is_const_of_deriv_eq_zero hE_diff hE_deriv x 0
  simpa [hf0, hg0] using hconst

private lemma putnam_1982_a4_positive_on_nonneg_of_no_zero {f : ℝ → ℝ}
    (hfcont : Continuous f) (hf0 : f 0 = 1)
    (hnozero : ¬ ∃ a : ℝ, 0 < a ∧ f a = 0) :
    ∀ t : ℝ, 0 ≤ t → 0 < f t := by
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    simp [hf0]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_contra hnot
  have hle : f t ≤ 0 := le_of_not_gt hnot
  by_cases hft : f t = 0
  · exact hnozero ⟨t, htpos, hft⟩
  have hftneg : f t < 0 := lt_of_le_of_ne hle hft
  have hcontOn : ContinuousOn f (Set.Icc (0 : ℝ) t) := hfcont.continuousOn
  have htarget : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := by
    constructor
    · exact le_of_lt hftneg
    · rw [hf0]
      norm_num
  obtain ⟨a, haIcc, hfa⟩ := intermediate_value_Icc' ht hcontOn htarget
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    simp [hf0] at hfa
  have hapos : 0 < a := lt_of_le_of_ne haIcc.1 ha0.symm
  exact hnozero ⟨a, hapos, hfa⟩

private lemma putnam_1982_a4_exists_lt_half {f g : ℝ → ℝ}
    (hgcd : ContDiff ℝ 1 g) (hg0 : g 0 = 0)
    (hode : ∀ x : ℝ, deriv f x = -1 * (g x)^3 ∧ deriv g x = (f x)^3)
    (henergy : ∀ x : ℝ, f x ^ 4 + g x ^ 4 = 1) :
    (∃ t : ℝ, 0 < t ∧ f t < (1 / 2 : ℝ)) := by
  by_contra hnot
  push_neg at hnot
  have hg_ge : ∀ x ∈ interior (Set.Ici (0 : ℝ)), (1 / 8 : ℝ) ≤ deriv g x := by
    intro x hx
    rw [(hode x).2]
    have hxpos : 0 < x := by simpa using hx
    have hfx : (1 / 2 : ℝ) ≤ f x := hnot x hxpos
    nlinarith [mul_self_nonneg (f x - 1 / 2), hfx]
  have hgrow := (convex_Ici (0 : ℝ)).mul_sub_le_image_sub_of_le_deriv
    (f := g) hgcd.continuous.continuousOn
    ((hgcd.differentiable (by norm_num)).differentiableOn)
    hg_ge (0 : ℝ) (by simp) (16 : ℝ) (by norm_num) (by norm_num : (0 : ℝ) ≤ 16)
  have hg16ge : (2 : ℝ) ≤ g 16 := by
    rw [hg0] at hgrow
    norm_num at hgrow ⊢
    linarith
  have hg16le : g 16 ≤ 1 := by
    have hE := henergy 16
    have hnonneg : 0 ≤ g 16 := le_trans (by norm_num) hg16ge
    have hv4le : g 16 ^ 4 ≤ 1 := by
      nlinarith [sq_nonneg (f 16 ^ 2), sq_nonneg (g 16 ^ 2)]
    have hv1 : g 16 ^ 4 ≤ (1 : ℝ) ^ 4 := by simpa using hv4le
    exact (pow_le_pow_iff_left₀ hnonneg zero_le_one (by norm_num : (4 : ℕ) ≠ 0)).mp hv1
  nlinarith

private lemma putnam_1982_a4_no_zero_contradiction {f g : ℝ → ℝ}
    (hfcd : ContDiff ℝ 1 f) (hgcd : ContDiff ℝ 1 g)
    (hg0 : g 0 = 0)
    (hode : ∀ x : ℝ, deriv f x = -1 * (g x)^3 ∧ deriv g x = (f x)^3)
    (henergy : ∀ x : ℝ, f x ^ 4 + g x ^ 4 = 1)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 < f t)
    (hex : ∃ t : ℝ, 0 < t ∧ f t < (1 / 2 : ℝ)) : False := by
  obtain ⟨t1, ht1pos, hft1lt⟩ := hex
  have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hgcd.continuous.continuousOn
      ((hgcd.differentiable (by norm_num)).differentiableOn)
    intro x hx
    rw [(hode x).2]
    have hx0 : 0 ≤ x := by exact le_of_lt (by simpa using hx)
    exact pow_nonneg (le_of_lt (hpos x hx0)) 3
  have hg_t1_nonneg : 0 ≤ g t1 := by
    have hle := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
      (by exact le_of_lt ht1pos) ht1pos.le
    simpa [hg0] using hle
  have hft1pos : 0 < f t1 := hpos t1 ht1pos.le
  have hg_t1_gt : (1 / 2 : ℝ) < g t1 := by
    have hE := henergy t1
    have hf4lt : f t1 ^ 4 < (1 / 2 : ℝ) ^ 4 :=
      pow_lt_pow_left₀ hft1lt hft1pos.le (by norm_num : (4 : ℕ) ≠ 0)
    have hg4gt : (1 / 2 : ℝ) ^ 4 < g t1 ^ 4 := by
      nlinarith [sq_nonneg (f t1 ^ 2), sq_nonneg (g t1 ^ 2)]
    exact (pow_lt_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hg_t1_nonneg
      (by norm_num : (4 : ℕ) ≠ 0)).mp hg4gt
  let y : ℝ := t1 + 8
  have hyge : t1 ≤ y := by dsimp [y]; linarith
  have hf_deriv_le : ∀ x ∈ interior (Set.Ici t1), deriv f x ≤ (-1 / 8 : ℝ) := by
    intro x hx
    rw [(hode x).1]
    have hxt1 : t1 < x := by simpa using hx
    have hxge0 : x ∈ Set.Ici (0 : ℝ) := by
      exact le_trans ht1pos.le (le_of_lt hxt1)
    have hgt1x : g t1 ≤ g x :=
      hg_mono (by exact le_of_lt ht1pos) hxge0 (le_of_lt hxt1)
    have hgx_gt : (1 / 2 : ℝ) < g x := lt_of_lt_of_le hg_t1_gt hgt1x
    nlinarith [mul_self_nonneg (g x - 1 / 2), hgx_gt]
  have hdrop := (convex_Ici t1).image_sub_le_mul_sub_of_deriv_le
    (f := f) hfcd.continuous.continuousOn
    ((hfcd.differentiable (by norm_num)).differentiableOn)
    hf_deriv_le t1 (by simp) y (by exact hyge) hyge
  have hfy_le : f y < 0 := by
    dsimp [y] at hdrop ⊢
    norm_num at hdrop
    linarith
  have hfy_pos : 0 < f y := hpos y (by dsimp [y]; linarith)
  nlinarith

private lemma putnam_1982_a4_sign_of_fourth_eq_one {v : ℝ} (hv4 : v ^ 4 = 1) :
    v = 1 ∨ v = -1 := by
  have hfac : (v - 1) * (v + 1) * (v ^ 2 + 1) = 0 := by
    nlinarith [hv4]
  have hpos : v ^ 2 + 1 ≠ 0 := by positivity
  have hmul : (v - 1) * (v + 1) = 0 :=
    (mul_eq_zero.mp hfac).resolve_right hpos
  rcases mul_eq_zero.mp hmul with h | h
  · left
    linarith
  · right
    linarith

private lemma putnam_1982_a4_period_of_rot_pos {f g : ℝ → ℝ} {a : ℝ}
    (hfshift : ∀ x : ℝ, f (x + a) = -g x)
    (hgshift : ∀ x : ℝ, g (x + a) = f x) :
    Function.Periodic f (4 * a) ∧ Function.Periodic g (4 * a) := by
  constructor
  · intro x
    calc
      f (x + 4 * a) = f ((x + 3 * a) + a) := by congr 1; ring_nf
      _ = -g (x + 3 * a) := hfshift (x + 3 * a)
      _ = -g ((x + 2 * a) + a) := by congr 1; ring_nf
      _ = -f (x + 2 * a) := by rw [hgshift (x + 2 * a)]
      _ = -f ((x + a) + a) := by congr 1; ring_nf
      _ = -(-g (x + a)) := by rw [hfshift (x + a)]
      _ = g (x + a) := by ring_nf
      _ = f x := hgshift x
  · intro x
    calc
      g (x + 4 * a) = g ((x + 3 * a) + a) := by congr 1; ring_nf
      _ = f (x + 3 * a) := hgshift (x + 3 * a)
      _ = f ((x + 2 * a) + a) := by congr 1; ring_nf
      _ = -g (x + 2 * a) := by rw [hfshift (x + 2 * a)]
      _ = -g ((x + a) + a) := by congr 1; ring_nf
      _ = -f (x + a) := by rw [hgshift (x + a)]
      _ = -(-g x) := by rw [hfshift x]
      _ = g x := by ring_nf

private lemma putnam_1982_a4_period_of_rot_neg {f g : ℝ → ℝ} {a : ℝ}
    (hfshift : ∀ x : ℝ, f (x + a) = g x)
    (hgshift : ∀ x : ℝ, g (x + a) = -f x) :
    Function.Periodic f (4 * a) ∧ Function.Periodic g (4 * a) := by
  constructor
  · intro x
    calc
      f (x + 4 * a) = f ((x + 3 * a) + a) := by congr 1; ring_nf
      _ = g (x + 3 * a) := hfshift (x + 3 * a)
      _ = g ((x + 2 * a) + a) := by congr 1; ring_nf
      _ = -f (x + 2 * a) := by rw [hgshift (x + 2 * a)]
      _ = -f ((x + a) + a) := by congr 1; ring_nf
      _ = -g (x + a) := by rw [hfshift (x + a)]
      _ = -(-f x) := by rw [hgshift x]
      _ = f x := by ring_nf
  · intro x
    calc
      g (x + 4 * a) = g ((x + 3 * a) + a) := by congr 1; ring_nf
      _ = -f (x + 3 * a) := hgshift (x + 3 * a)
      _ = -f ((x + 2 * a) + a) := by congr 1; ring_nf
      _ = -g (x + 2 * a) := by rw [hfshift (x + 2 * a)]
      _ = -g ((x + a) + a) := by congr 1; ring_nf
      _ = -(-f (x + a)) := by rw [hgshift (x + a)]
      _ = f (x + a) := by ring_nf
      _ = g x := hfshift x

private lemma putnam_1982_a4_eq_of_unique
    {hdiffeq : (ℝ → ℝ) → (ℝ → ℝ) → Prop} {f g F G : ℝ → ℝ}
    (hFGsat : hdiffeq F G)
    (hfgonly : ¬(∃ f' g' : ℝ → ℝ, (f ≠ f' ∨ g ≠ g') ∧ hdiffeq f' g')) :
    f = F ∧ g = G := by
  have hsame : ¬(f ≠ F ∨ g ≠ G) := by
    intro hneq
    exact hfgonly ⟨F, G, hneq, hFGsat⟩
  constructor
  · by_contra hfne
    exact hsame (Or.inl hfne)
  · by_contra hgne
    exact hsame (Or.inr hgne)

/--
Assume that the system of simultaneous differentiable equations \[y' = -z^3, z' = y^3\] with the initial conditions $y(0) = 1, z(0) = 0$ has a unique solution $y = f(x), z = g(x)$ defined for all real $x$. Prove that there exists a positive constant $L$ such that for all real $x$, \[f(x) + L = f(x), g(x + L) = g(x).\]
-/
theorem putnam_1982_a4
    (hdiffeq : (ℝ → ℝ) → (ℝ → ℝ) → Prop)
    (hdiffeq_def : ∀ y z,
      hdiffeq y z ↔
        y 0 = 1 ∧ z 0 = 0 ∧
        ContDiff ℝ 1 y ∧ ContDiff ℝ 1 z ∧
        (∀ x : ℝ, deriv y x = -1 * (z x)^3 ∧ deriv z x = (y x)^3))
    (f g : ℝ → ℝ)
    (hfgsat : hdiffeq f g)
    (hfgonly : ¬(∃ f' g' : ℝ → ℝ, (f ≠ f' ∨ g ≠ g') ∧ hdiffeq f' g')) :
    ∃ L : ℝ, L > 0 ∧ Function.Periodic f L ∧ Function.Periodic g L :=
by
  classical
  rcases (hdiffeq_def f g).mp hfgsat with ⟨hf0, hg0, hfcd, hgcd, hode⟩
  have henergy : ∀ x : ℝ, f x ^ 4 + g x ^ 4 = 1 :=
    putnam_1982_a4_energy hf0 hg0 hfcd hgcd hode
  have hzero : ∃ a : ℝ, 0 < a ∧ f a = 0 := by
    by_contra hnozero
    have hpos : ∀ t : ℝ, 0 ≤ t → 0 < f t :=
      putnam_1982_a4_positive_on_nonneg_of_no_zero hfcd.continuous hf0 hnozero
    have hex : ∃ t : ℝ, 0 < t ∧ f t < (1 / 2 : ℝ) :=
      putnam_1982_a4_exists_lt_half hgcd hg0 hode henergy
    exact putnam_1982_a4_no_zero_contradiction hfcd hgcd hg0 hode henergy hpos hex
  obtain ⟨a, ha_pos, hfa⟩ := hzero
  have hga4 : g a ^ 4 = 1 := by
    simpa [hfa] using henergy a
  rcases putnam_1982_a4_sign_of_fourth_eq_one hga4 with hga | hga
  · let F : ℝ → ℝ := fun x => g (x + a)
    let G : ℝ → ℝ := fun x => -f (x + a)
    have hFGsat : hdiffeq F G := by
      rw [hdiffeq_def]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [F] using hga
      · simp [G, hfa]
      · dsimp [F]
        fun_prop
      · dsimp [G]
        fun_prop
      · intro x
        constructor
        · dsimp [F, G]
          rw [deriv_comp_add_const]
          rw [(hode (x + a)).2]
          ring
        · dsimp [F, G]
          change deriv (-(fun x : ℝ => f (x + a))) x = g (x + a) ^ 3
          rw [deriv.neg]
          rw [deriv_comp_add_const]
          rw [(hode (x + a)).1]
          ring
    obtain ⟨hf_eq, hg_eq⟩ :=
      putnam_1982_a4_eq_of_unique (f := f) (g := g) (F := F) (G := G) hFGsat hfgonly
    have hgshift : ∀ x : ℝ, g (x + a) = f x := by
      intro x
      exact (congrFun hf_eq x).symm
    have hfshift : ∀ x : ℝ, f (x + a) = -g x := by
      intro x
      have hx := congrFun hg_eq x
      dsimp [G] at hx
      linarith
    have hper := putnam_1982_a4_period_of_rot_pos hfshift hgshift
    refine ⟨4 * a, ?_, hper.1, hper.2⟩
    nlinarith
  · let F : ℝ → ℝ := fun x => -g (x + a)
    let G : ℝ → ℝ := fun x => f (x + a)
    have hFGsat : hdiffeq F G := by
      rw [hdiffeq_def]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [F, hga]
      · simpa [G] using hfa
      · dsimp [F]
        fun_prop
      · dsimp [G]
        fun_prop
      · intro x
        constructor
        · dsimp [F, G]
          change deriv (-(fun x : ℝ => g (x + a))) x = -1 * f (x + a) ^ 3
          rw [deriv.neg]
          rw [deriv_comp_add_const]
          rw [(hode (x + a)).2]
          ring
        · dsimp [F, G]
          rw [deriv_comp_add_const]
          rw [(hode (x + a)).1]
          ring
    obtain ⟨hf_eq, hg_eq⟩ :=
      putnam_1982_a4_eq_of_unique (f := f) (g := g) (F := F) (G := G) hFGsat hfgonly
    have hfshift : ∀ x : ℝ, f (x + a) = g x := by
      intro x
      exact (congrFun hg_eq x).symm
    have hgshift : ∀ x : ℝ, g (x + a) = -f x := by
      intro x
      have hx := congrFun hf_eq x
      dsimp [F] at hx
      linarith
    have hper := putnam_1982_a4_period_of_rot_neg hfshift hgshift
    refine ⟨4 * a, ?_, hper.1, hper.2⟩
    nlinarith
