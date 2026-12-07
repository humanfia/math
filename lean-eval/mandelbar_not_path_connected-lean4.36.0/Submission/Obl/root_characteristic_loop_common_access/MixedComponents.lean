import Submission.Port.RealIrreducible
import Mathlib

open Set Metric

namespace Submission.Obl.root_characteristic_loop_common_access

open Complex

/-- A continuous function whose exponential is constant on a preconnected set is
constant there. -/
lemma eq_on_of_exp_eq_one {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℂ} (hf : ContinuousOn f S)
    (h1 : ∀ x ∈ S, exp (f x) = 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hsub : f '' S ⊆ exp ⁻¹' {1} := by
    rintro _ ⟨t, ht, rfl⟩
    exact h1 t ht
  exact (Set.countable_singleton (1 : ℂ)).preimage_cexp.isTotallyDisconnected _ hsub
    (hS.image f hf) (mem_image_of_mem f hx) (mem_image_of_mem f hy)

/-- **Unicoherence of the plane.** If the plane is the union of two closed connected
sets, their intersection is connected. The proof lifts a circle-valued function through
the exponential covering map. -/
theorem isPreconnected_inter_of_union_eq_univ {A B : Set ℂ} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : A ∪ B = univ) (hAc : IsPreconnected A)
    (hBc : IsPreconnected B) : IsPreconnected (A ∩ B) := by
  rw [isPreconnected_closed_iff]
  intro P Q hP hQ hcover hPne hQne
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  set P' := A ∩ B ∩ P
  set Q' := A ∩ B ∩ Q
  have hP'c : IsClosed P' := (hA.inter hB).inter hP
  have hQ'c : IsClosed Q' := (hA.inter hB).inter hQ
  have hdisj : Disjoint P' Q' := by
    rw [Set.disjoint_iff_inter_eq_empty]
    rw [← hempty]
    ext x
    simp only [P', Q', mem_inter_iff]
    tauto
  obtain ⟨u, hu0, hu1, -⟩ := exists_continuous_zero_one_of_isClosed hP'c hQ'c hdisj
  let f₁ : ℂ → ℂ := fun x => exp (Real.pi * I * (u x : ℂ))
  let f₂ : ℂ → ℂ := fun x => exp (-(Real.pi * I * (u x : ℂ)))
  have hcu : Continuous fun x => (u x : ℂ) := continuous_ofReal.comp u.continuous
  have hf₁ : Continuous f₁ := by dsimp [f₁]; fun_prop
  have hf₂ : Continuous f₂ := by dsimp [f₂]; fun_prop
  have hAB' : ∀ x ∈ A ∩ B, f₁ x = f₂ x := by
    intro x hx
    rcases hcover hx with hxP | hxQ
    · have h0 : u x = 0 := hu0 ⟨hx, hxP⟩
      simp [f₁, f₂, h0]
    · have h1 : u x = 1 := hu1 ⟨hx, hxQ⟩
      simp only [f₁, f₂, h1, ofReal_one, mul_one]
      rw [exp_neg, exp_pi_mul_I]
      norm_num
  classical
  let h : ℂ → ℂ := A.piecewise f₁ f₂
  have hfront : ∀ x ∈ frontier A, f₁ x = f₂ x := by
    intro x hx
    refine hAB' x ⟨hA.frontier_subset hx, ?_⟩
    have hxc : x ∈ closure Aᶜ := (frontier_eq_closure_inter_closure.subset hx).2
    have hsub : Aᶜ ⊆ B := by
      intro y hy
      have : y ∈ A ∪ B := hAB ▸ mem_univ y
      rcases this with h | h
      · exact absurd h hy
      · exact h
    exact hB.closure_subset_iff.mpr hsub hxc
  have hh : Continuous h := hf₁.piecewise hfront hf₂
  have hne : ∀ x, h x ≠ 0 := by
    intro x
    by_cases hx : x ∈ A
    · simp only [h, Set.piecewise_eq_of_mem _ _ _ hx, f₁]
      exact exp_ne_zero _
    · simp only [h, Set.piecewise_eq_of_notMem _ _ _ hx, f₂]
      exact exp_ne_zero _
  let H : C(ℂ, ℂ) := ⟨h, hh⟩
  obtain ⟨θ, hθ, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts H
    (a₀ := 0) (e₀ := log (h 0)) (exp_log (hne 0)) (fun x => hne x)
  have hexp (x : ℂ) : exp (θ x) = h x := congrFun hθ.2 x
  obtain ⟨p, hp⟩ := hPne
  obtain ⟨q, hq⟩ := hQne
  have hpu : u p = 0 := hu0 ⟨hp.1, hp.2⟩
  have hqu : u q = 1 := hu1 ⟨hq.1, hq.2⟩
  have hpA : p ∈ A := hp.1.1
  have hpB : p ∈ B := hp.1.2
  have hqA : q ∈ A := hq.1.1
  have hqB : q ∈ B := hq.1.2
  -- on `A` the lift differs from `π i u` by a constant
  have hAconst := eq_on_of_exp_eq_one hAc (f := fun x => θ x - Real.pi * I * (u x : ℂ))
    (by fun_prop) (fun x hx => by
      simp only [exp_sub, hexp, h, Set.piecewise_eq_of_mem _ _ _ hx, f₁]
      exact div_self (exp_ne_zero _)) hpA hqA
  have hBconst := eq_on_of_exp_eq_one hBc (f := fun x => θ x + Real.pi * I * (u x : ℂ))
    (by fun_prop) (fun x hx => by
      have hfx : h x = f₂ x := by
        by_cases hxA : x ∈ A
        · simp only [h, Set.piecewise_eq_of_mem _ _ _ hxA]
          exact hAB' x ⟨hxA, hx⟩
        · simp only [h, Set.piecewise_eq_of_notMem _ _ _ hxA]
      rw [exp_add, hexp, hfx]
      simp only [f₂]
      rw [← exp_add, neg_add_cancel, exp_zero]) hpB hqB
  simp only [hpu, hqu, ofReal_zero, ofReal_one, mul_zero, mul_one, sub_zero,
    add_zero] at hAconst hBconst
  have : (2 : ℂ) * (Real.pi * I) = 0 := by linear_combination hAconst - hBconst
  simp [Real.pi_ne_zero, I_ne_zero] at this


/-- A preconnected set meeting a set and its complement meets its frontier. -/
lemma IsPreconnected.inter_frontier_nonempty' {X : Type*} [TopologicalSpace X] {s t : Set X}
    (ht : IsPreconnected t) (h1 : (t ∩ s).Nonempty) (h2 : (t \ s).Nonempty) :
    (t ∩ frontier s).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : t ⊆ interior s ∪ interior sᶜ := by
    intro x hx
    have hxf : x ∉ frontier s := fun hf => (hne ▸ (⟨hx, hf⟩ : x ∈ t ∩ frontier s) : x ∈ (∅ : Set X))
    by_cases hxs : x ∈ s
    · left
      by_contra hxi
      exact hxf ⟨subset_closure hxs, hxi⟩
    · right
      rw [interior_compl]
      intro hxc
      exact hxf ⟨hxc, fun hi => hxs (interior_subset hi)⟩
  have hdisj : t ∩ (interior s ∩ interior sᶜ) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    exact interior_subset h2 (interior_subset h1)
  rcases (isPreconnected_iff_subset_of_disjoint.mp ht) _ _ isOpen_interior isOpen_interior hsub
    hdisj with h | h
  · obtain ⟨x, hxt, hxs⟩ := h2
    exact hxs (interior_subset (h hxt))
  · obtain ⟨x, hxt, hxs⟩ := h1
    exact (interior_subset (h hxt)) hxs


/-- A frontier point of a component of an open set lies outside the open set. -/
lemma frontier_connectedComponentIn_disjoint {O : Set ℂ} (hO : IsOpen O) {x b : ℂ}
    (hb : b ∈ frontier (connectedComponentIn O x)) : b ∉ O := by
  intro hbO
  have hWo : IsOpen (connectedComponentIn O b) := hO.connectedComponentIn
  have hcl := frontier_subset_closure hb
  obtain ⟨w, hwb, hwx⟩ := mem_closure_iff.mp hcl _ hWo (mem_connectedComponentIn hbO)
  have h1 : connectedComponentIn O b = connectedComponentIn O w := connectedComponentIn_eq hwb
  have h2 : connectedComponentIn O x = connectedComponentIn O w := connectedComponentIn_eq hwx
  have hbx : b ∈ connectedComponentIn O x := by
    rw [h2, ← h1]
    exact mem_connectedComponentIn hbO
  rw [hO.connectedComponentIn.frontier_eq] at hb
  exact hb.2 hbx

/-- A point of a disjoint closed set near which a component accumulates forces that
component's closure to meet the second set: the segment to the point crosses its frontier. -/
lemma closure_component_meets_of_near {Ω D₁ D₂ : Set ℂ} (hΩ : IsOpen Ω)
    (hD₁ : IsClosed D₁) (hD₂ : IsClosed D₂) {y s : ℂ} {r : ℝ} (hball : ball y r ⊆ Ω)
    (hball₁ : Disjoint (ball y r) D₁) (hy : y ∈ D₂) (hs : s ∈ ball y r)
    (hsO : s ∈ Ω \ (D₁ ∪ D₂)) :
    (closure (connectedComponentIn (Ω \ (D₁ ∪ D₂)) s) ∩ D₂ ∩ Ω).Nonempty := by
  set O := Ω \ (D₁ ∪ D₂)
  have hOo : IsOpen O := hΩ.sdiff (hD₁.union hD₂)
  set W := connectedComponentIn O s
  have hseg : segment ℝ s y ⊆ ball y r := (convex_ball y r).segment_subset hs (mem_ball_self
    (pos_of_mem_ball hs))
  have hmeet := IsPreconnected.inter_frontier_nonempty' (s := W) (convex_segment s y).isPreconnected
    ⟨s, left_mem_segment ℝ s y, mem_connectedComponentIn hsO⟩
    ⟨y, right_mem_segment ℝ s y, fun hyW => (connectedComponentIn_subset O s hyW).2 (Or.inr hy)⟩
  obtain ⟨b, hbseg, hbf⟩ := hmeet
  have hbball := hseg hbseg
  have hbΩ := hball hbball
  have hbO := frontier_connectedComponentIn_disjoint hOo hbf
  have hbD : b ∈ D₁ ∪ D₂ := by
    by_contra h
    exact hbO ⟨hbΩ, h⟩
  rcases hbD with hb1 | hb2
  · exact absurd hb1 (Set.disjoint_left.mp hball₁ hbball)
  · exact ⟨b, ⟨frontier_subset_closure hbf, hb2⟩, hbΩ⟩


/-- **Mixed components.** If an open preconnected set `Ω` meets two disjoint closed sets,
some component of the rest of `Ω` has closure meeting both inside `Ω`. -/
theorem exists_mixed_component {Ω D₁ D₂ : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hD₁ : IsClosed D₁) (hD₂ : IsClosed D₂) (hdisj : Disjoint D₁ D₂)
    (h1 : (D₁ ∩ Ω).Nonempty) (h2 : (D₂ ∩ Ω).Nonempty) :
    ∃ x ∈ Ω \ (D₁ ∪ D₂),
      (closure (connectedComponentIn (Ω \ (D₁ ∪ D₂)) x) ∩ D₁ ∩ Ω).Nonempty ∧
      (closure (connectedComponentIn (Ω \ (D₁ ∪ D₂)) x) ∩ D₂ ∩ Ω).Nonempty := by
  set O := Ω \ (D₁ ∪ D₂) with hOdef
  have hOo : IsOpen O := hΩ.sdiff (hD₁.union hD₂)
  by_contra hpure
  push Not at hpure
  -- `hpure x hx : closure W ∩ D₁ ∩ Ω nonempty → closure W ∩ D₂ ∩ Ω = ∅`
  set S := (D₁ ∩ Ω) ∪ {x | x ∈ O ∧ closure (connectedComponentIn O x) ∩ D₂ ∩ Ω = ∅}
  set T := (D₂ ∩ Ω) ∪ {x | x ∈ O ∧ (closure (connectedComponentIn O x) ∩ D₂ ∩ Ω).Nonempty}
  have hcover : Ω ⊆ closure S ∪ closure T := by
    intro y hy
    by_cases hyO : y ∈ O
    · by_cases hc : closure (connectedComponentIn O y) ∩ D₂ ∩ Ω = ∅
      · exact Or.inl (subset_closure (Or.inr ⟨hyO, hc⟩))
      · exact Or.inr (subset_closure (Or.inr ⟨hyO, nonempty_iff_ne_empty.mpr hc⟩))
    · have hyD : y ∈ D₁ ∪ D₂ := by
        by_contra h
        exact hyO ⟨hy, h⟩
      rcases hyD with h | h
      · exact Or.inl (subset_closure (Or.inl ⟨h, hy⟩))
      · exact Or.inr (subset_closure (Or.inl ⟨h, hy⟩))
  -- the two closures meet inside `Ω` only at points of both sets
  have hSc : closure S ∩ Ω ⊆ S := by
    rintro y ⟨hyS, hy⟩
    by_cases hyO : y ∈ O
    · have hWo : IsOpen (connectedComponentIn O y) := hOo.connectedComponentIn
      obtain ⟨s, hsW, hsS⟩ := mem_closure_iff.mp hyS _ hWo (mem_connectedComponentIn hyO)
      have hsO : s ∈ O := connectedComponentIn_subset O y hsW
      have hWeq : connectedComponentIn O y = connectedComponentIn O s :=
        connectedComponentIn_eq hsW
      rcases hsS with hs1 | ⟨-, hs2⟩
      · exact absurd (Or.inl hs1.1) hsO.2
      · exact Or.inr ⟨hyO, hWeq ▸ hs2⟩
    · have hyD : y ∈ D₁ ∪ D₂ := by
        by_contra h
        exact hyO ⟨hy, h⟩
      rcases hyD with h | hy2
      · exact Or.inl ⟨h, hy⟩
      · exfalso
        have hy1 : y ∉ D₁ := Set.disjoint_right.mp hdisj hy2
        obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp (hΩ.sdiff hD₁) y ⟨hy, hy1⟩
        have hball : ball y r ⊆ Ω := fun w hw => (hrball hw).1
        have hball₁ : Disjoint (ball y r) D₁ :=
          Set.disjoint_left.mpr fun w hw => (hrball hw).2
        obtain ⟨s, hsb, hsS⟩ := mem_closure_iff.mp hyS _ isOpen_ball (mem_ball_self hr)
        rcases hsS with hs1 | ⟨hsO, hs2⟩
        · exact Set.disjoint_left.mp hball₁ hsb hs1.1
        · obtain ⟨b, hb⟩ := closure_component_meets_of_near hΩ hD₁ hD₂ hball hball₁ hy2 hsb hsO
          rw [hs2] at hb
          exact hb
  have hTc : closure T ∩ Ω ⊆ T := by
    rintro y ⟨hyT, hy⟩
    by_cases hyO : y ∈ O
    · have hWo : IsOpen (connectedComponentIn O y) := hOo.connectedComponentIn
      obtain ⟨t, htW, htT⟩ := mem_closure_iff.mp hyT _ hWo (mem_connectedComponentIn hyO)
      have htO : t ∈ O := connectedComponentIn_subset O y htW
      have hWeq : connectedComponentIn O y = connectedComponentIn O t :=
        connectedComponentIn_eq htW
      rcases htT with ht1 | ⟨-, ht2⟩
      · exact absurd (Or.inr ht1.1) htO.2
      · exact Or.inr ⟨hyO, hWeq ▸ ht2⟩
    · have hyD : y ∈ D₁ ∪ D₂ := by
        by_contra h
        exact hyO ⟨hy, h⟩
      rcases hyD with hy1 | h
      · exfalso
        have hy2 : y ∉ D₂ := Set.disjoint_left.mp hdisj hy1
        obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp (hΩ.sdiff hD₂) y ⟨hy, hy2⟩
        have hball : ball y r ⊆ Ω := fun w hw => (hrball hw).1
        have hball₂ : Disjoint (ball y r) D₂ :=
          Set.disjoint_left.mpr fun w hw => (hrball hw).2
        obtain ⟨t, htb, htT⟩ := mem_closure_iff.mp hyT _ isOpen_ball (mem_ball_self hr)
        rcases htT with ht1 | ⟨htO, ht2⟩
        · exact Set.disjoint_left.mp hball₂ htb ht1.1
        · -- the component reaches `D₂`, so by purity it avoids `D₁`
          have hpure' := hpure t htO
          have hOswap : Ω \ (D₂ ∪ D₁) = O := by rw [union_comm]
          have hsO' : t ∈ Ω \ (D₂ ∪ D₁) := hOswap ▸ htO
          obtain ⟨b, hb⟩ := closure_component_meets_of_near (D₁ := D₂) (D₂ := D₁) hΩ hD₂ hD₁
            hball hball₂ hy1 htb hsO'
          rw [hOswap] at hb
          by_cases hn : (closure (connectedComponentIn O t) ∩ D₁ ∩ Ω).Nonempty
          · rw [hpure' hn] at ht2
            exact (not_nonempty_empty ht2)
          · exact hn ⟨b, hb⟩
      · exact Or.inl ⟨h, hy⟩
  obtain ⟨p, hp⟩ := h1
  obtain ⟨q, hq⟩ := h2
  have hpS : p ∈ Ω ∩ closure S := ⟨hp.2, subset_closure (Or.inl hp)⟩
  have hqT : q ∈ Ω ∩ closure T := ⟨hq.2, subset_closure (Or.inl hq)⟩
  obtain ⟨y, hyΩ, hyS, hyT⟩ := (isPreconnected_closed_iff.mp hΩc) _ _ isClosed_closure
    isClosed_closure hcover ⟨p, hpS⟩ ⟨q, hqT⟩
  have hyS' := hSc ⟨hyS, hyΩ⟩
  have hyT' := hTc ⟨hyT, hyΩ⟩
  rcases hyS' with h1 | ⟨hyO, hy2⟩ <;> rcases hyT' with h2 | ⟨hyO', hy3⟩
  · exact Set.disjoint_left.mp hdisj h1.1 h2.1
  · exact absurd (Or.inl h1.1) hyO'.2
  · exact absurd (Or.inr h2.1) hyO.2
  · rw [hy2] at hy3
    exact not_nonempty_empty hy3


lemma isPreconnected_norm_gt {R : ℝ} (hR : 0 ≤ R) : IsPreconnected {w : ℂ | R < ‖w‖} := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)
  have hf : Continuous f := by fun_prop
  have he : f '' (Ioi R ×ˢ univ) = {w : ℂ | R < ‖w‖} := by
    ext w
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
      change R < r at hr
      simp only [mem_ofPred_eq, f, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hR.trans_lt hr)]
      exact hr
    · intro hw
      refine ⟨(‖w‖, arg w), ⟨hw, mem_univ _⟩, ?_⟩
      simp only [f]
      exact norm_mul_exp_arg_mul_I w
  rw [← he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image f hf.continuousOn

/-- **No holes.** A bounded component of the complement of the closure of an open set
whose points all lie in unbounded connected subsets has connected complement. -/
theorem isPreconnected_compl_of_bounded_component {E W : Set ℂ}
    (hunb : ∀ e ∈ E, ∃ L ⊆ E, IsPreconnected L ∧ e ∈ L ∧ ¬ Bornology.IsBounded L)
    {x : ℂ} (hW : W = connectedComponentIn (closure E)ᶜ x) (hWb : Bornology.IsBounded W) :
    IsPreconnected Wᶜ := by
  have hOo : IsOpen (closure E)ᶜ := isClosed_closure.isOpen_compl
  have hWo : IsOpen W := hW ▸ hOo.connectedComponentIn
  have hWE : Disjoint W E := by
    rw [Set.disjoint_left]
    intro w hw hwE
    exact (hW ▸ connectedComponentIn_subset _ x) hw (subset_closure hwE)
  have hfr : frontier W ⊆ closure E := by
    intro b hb
    by_contra hbE
    exact frontier_connectedComponentIn_disjoint hOo (hW ▸ hb) hbE
  rw [isPreconnected_closed_iff]
  intro P Q hP hQ hcov hPn hQn
  by_contra hPQ
  rw [not_nonempty_iff_eq_empty] at hPQ
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hWb
  -- the outside of a large ball lies in one of the two pieces
  set R' := max R 0
  set Out := {w : ℂ | R' < ‖w‖}
  have hOut : IsPreconnected Out := isPreconnected_norm_gt (le_max_right R 0)
  have hOutW : Out ⊆ Wᶜ := by
    intro w hw hwW
    have h1 := hR hwW
    rw [mem_closedBall, dist_zero_right] at h1
    have h2 : R' < ‖w‖ := hw
    have h3 : R ≤ R' := le_max_left R 0
    linarith
  -- WLOG the outside lies in `P`
  have key : ∀ {P Q : Set ℂ}, IsClosed P → IsClosed Q → Wᶜ ⊆ P ∪ Q → (Wᶜ ∩ Q).Nonempty →
      Wᶜ ∩ (P ∩ Q) = ∅ → Out ⊆ P → False := by
    intro P Q hP hQ hcov hQn hPQ hOutP
    set Q' := Wᶜ ∩ Q
    have hQ'c : IsClosed Q' := hWo.isClosed_compl.inter hQ
    have hQ'b : Bornology.IsBounded Q' := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset ?_
      rintro w ⟨hw1, hw2⟩
      rw [mem_closedBall, dist_zero_right]
      by_contra hlt
      push Not at hlt
      have hwP : w ∈ P := hOutP hlt
      have : w ∈ Wᶜ ∩ (P ∩ Q) := ⟨hw1, hwP, hw2⟩
      rw [hPQ] at this
      exact this
    -- every point of `E` lies in `P`
    have hEP : E ⊆ Wᶜ ∩ P := by
      intro e he
      obtain ⟨L, hLE, hLc, heL, hLu⟩ := hunb e he
      have hLW : L ⊆ Wᶜ := fun l hl hlW => Set.disjoint_left.mp hWE hlW (hLE hl)
      have hLsub : L ⊆ P ∪ Q := hLW.trans hcov
      have hLdisj : L ∩ (P ∩ Q) = ∅ := by
        ext l
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hl hlP hlQ
        have : l ∈ Wᶜ ∩ (P ∩ Q) := ⟨hLW hl, hlP, hlQ⟩
        rw [hPQ] at this
        exact this
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hLc) P Q hP hQ hLsub hLdisj
        with hLP | hLQ
      · exact ⟨hLW heL, hLP heL⟩
      · exact absurd (hQ'b.subset fun l hl => ⟨hLW hl, hLQ hl⟩) hLu
    have hclE : closure E ⊆ Wᶜ ∩ P :=
      closure_minimal hEP (hWo.isClosed_compl.inter hP)
    -- the bounded piece has a frontier point, which must lie on the frontier of `W`
    obtain ⟨q, hq⟩ := hQn
    have hQ'ne : Q'.Nonempty := ⟨q, hq⟩
    have hQ'u : Q' ≠ univ := by
      intro h
      apply NormedSpace.unbounded_univ ℝ ℂ
      rw [← h]
      exact hQ'b
    obtain ⟨y, hy⟩ : (frontier Q').Nonempty := by
      by_contra hfe
      rw [not_nonempty_iff_eq_empty] at hfe
      have hopen : IsOpen Q' := by
        have hsub : Q' ⊆ interior Q' := by
          intro w hw
          by_contra hwi
          have hwf : w ∈ frontier Q' := ⟨subset_closure hw, hwi⟩
          rw [hfe] at hwf
          exact hwf
        exact isOpen_iff_mem_nhds.mpr fun w hw => mem_interior_iff_mem_nhds.mp (hsub hw)
      have hclopen : IsClopen Q' := ⟨hQ'c, hopen⟩
      rcases isClopen_iff.mp hclopen with h | h
      · rw [h] at hQ'ne
        exact not_nonempty_empty hQ'ne
      · exact hQ'u h
    have hyQ' : y ∈ Q' := hQ'c.frontier_subset hy
    have hyW : y ∈ frontier W := by
      rw [hWo.frontier_eq]
      refine ⟨?_, hyQ'.1⟩
      by_contra hycl
      obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hycl
      have hbW : ball y r ⊆ Wᶜ := fun w hw hwW => hrb hw (subset_closure hwW)
      have hbsub : ball y r ⊆ P ∪ Q := hbW.trans hcov
      have hbdisj : ball y r ∩ (P ∩ Q) = ∅ := by
        ext l
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hl hlP hlQ
        have : l ∈ Wᶜ ∩ (P ∩ Q) := ⟨hbW hl, hlP, hlQ⟩
        rw [hPQ] at this
        exact this
      rcases (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_ball) P Q hP hQ
        hbsub hbdisj with hbP | hbQ
      · have : y ∈ Wᶜ ∩ (P ∩ Q) := ⟨hyQ'.1, hbP (mem_ball_self hr), hyQ'.2⟩
        rw [hPQ] at this
        exact this
      · have hint : y ∈ interior Q' :=
          mem_interior.mpr ⟨ball y r, fun w hw => ⟨hbW hw, hbQ hw⟩, isOpen_ball, mem_ball_self hr⟩
        exact hy.2 hint
    have hyP := (hclE (hfr hyW)).2
    have : y ∈ Wᶜ ∩ (P ∩ Q) := ⟨hyQ'.1, hyP, hyQ'.2⟩
    rw [hPQ] at this
    exact this
  have hOutPQ : Out ⊆ P ∪ Q := hOutW.trans hcov
  have hOutdisj : Out ∩ (P ∩ Q) = ∅ := by
    ext l
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hl hlP hlQ
    have : l ∈ Wᶜ ∩ (P ∩ Q) := ⟨hOutW hl, hlP, hlQ⟩
    rw [hPQ] at this
    exact this
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hOut) P Q hP hQ hOutPQ hOutdisj
    with hOP | hOQ
  · exact key hP hQ hcov hQn hPQ hOP
  · have hcov' : Wᶜ ⊆ Q ∪ P := by rw [union_comm]; exact hcov
    have hPQ' : Wᶜ ∩ (Q ∩ P) = ∅ := by rw [inter_comm Q P]; exact hPQ
    exact key hQ hP hcov' hPn hPQ' hOQ


/-- The frontier of a bounded component of the complement of `closure E` (all of whose
points lie in unbounded connected subsets) is preconnected. -/
theorem isPreconnected_frontier_of_bounded_component {E W : Set ℂ}
    (hunb : ∀ e ∈ E, ∃ L ⊆ E, IsPreconnected L ∧ e ∈ L ∧ ¬ Bornology.IsBounded L)
    {x : ℂ} (hW : W = connectedComponentIn (closure E)ᶜ x) (hWb : Bornology.IsBounded W) :
    IsPreconnected (frontier W) := by
  have hOo : IsOpen (closure E)ᶜ := isClosed_closure.isOpen_compl
  have hWo : IsOpen W := hW ▸ hOo.connectedComponentIn
  have hc : IsPreconnected (closure W) := (hW ▸ isPreconnected_connectedComponentIn).closure
  have hcompl := isPreconnected_compl_of_bounded_component hunb hW hWb
  have hu : closure W ∪ Wᶜ = univ := by
    ext w
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hw : w ∈ W
    · exact Or.inl (subset_closure hw)
    · exact Or.inr hw
  have := isPreconnected_inter_of_union_eq_univ isClosed_closure hWo.isClosed_compl hu hc hcompl
  rwa [hWo.frontier_eq, sdiff_eq]

/-- **Common closure from bounded mixed components.** Let `E = C₁ ∪ C₂` be open with all
points in unbounded connected subsets, and let `Ω` be an open preconnected set meeting both
`C₁` and `C₂`. If every component of `Ω \ closure E` whose closure meets both closures
inside `Ω` is bounded with closure inside `Ω`, then the closures of `C₁` and `C₂` meet. -/
theorem closure_inter_nonempty_of_mixed_bounded {E C₁ C₂ Ω : Set ℂ}
    (hunb : ∀ e ∈ E, ∃ L ⊆ E, IsPreconnected L ∧ e ∈ L ∧ ¬ Bornology.IsBounded L)
    (hEC : E = C₁ ∪ C₂) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (h1 : (C₁ ∩ Ω).Nonempty) (h2 : (C₂ ∩ Ω).Nonempty)
    (hmixed : ∀ x ∈ Ω \ (closure C₁ ∪ closure C₂),
      (closure (connectedComponentIn (Ω \ (closure C₁ ∪ closure C₂)) x) ∩ closure C₁ ∩ Ω).Nonempty →
      (closure (connectedComponentIn (Ω \ (closure C₁ ∪ closure C₂)) x) ∩ closure C₂ ∩ Ω).Nonempty →
      closure (connectedComponentIn (Ω \ (closure C₁ ∪ closure C₂)) x) ⊆ Ω ∧
        Bornology.IsBounded (connectedComponentIn (Ω \ (closure C₁ ∪ closure C₂)) x)) :
    (closure C₁ ∩ closure C₂).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hdisj : Disjoint (closure C₁) (closure C₂) := Set.disjoint_iff_inter_eq_empty.mpr hne
  have h1' : (closure C₁ ∩ Ω).Nonempty := h1.mono (inter_subset_inter_left _ subset_closure)
  have h2' : (closure C₂ ∩ Ω).Nonempty := h2.mono (inter_subset_inter_left _ subset_closure)
  obtain ⟨x, hx, hm1, hm2⟩ := exists_mixed_component hΩ hΩc isClosed_closure isClosed_closure
    hdisj h1' h2'
  obtain ⟨hclΩ, hbdd⟩ := hmixed x hx hm1 hm2
  set O := Ω \ (closure C₁ ∪ closure C₂)
  set W := connectedComponentIn O x
  have hOo : IsOpen O := hΩ.sdiff (isClosed_closure.union isClosed_closure)
  have hclE : closure E = closure C₁ ∪ closure C₂ := by rw [hEC, closure_union]
  -- `W` is also a component of the complement of `closure E`
  have hWeq : W = connectedComponentIn (closure E)ᶜ x := by
    have hxE : x ∈ (closure E)ᶜ := by rw [hclE]; exact hx.2
    apply subset_antisymm
    · exact (isPreconnected_connectedComponentIn).subset_connectedComponentIn
        (mem_connectedComponentIn hx) (fun w hw => by
          rw [hclE]; exact (connectedComponentIn_subset O x hw).2)
    · -- `W` is relatively clopen in the complement of `closure E`
      have hWo : IsOpen W := hOo.connectedComponentIn
      have hrel : closure W ∩ (closure E)ᶜ ⊆ W := by
        rintro y ⟨hyW, hyE⟩
        have hyO : y ∈ O := ⟨hclΩ hyW, by rw [hclE] at hyE; exact hyE⟩
        obtain ⟨w, hwy, hwW⟩ := mem_closure_iff.mp hyW _ hOo.connectedComponentIn
          (mem_connectedComponentIn hyO)
        have e1 : connectedComponentIn O x = connectedComponentIn O w := connectedComponentIn_eq hwW
        have e2 : connectedComponentIn O y = connectedComponentIn O w := connectedComponentIn_eq hwy
        change y ∈ connectedComponentIn O x
        rw [e1, ← e2]
        exact mem_connectedComponentIn hyO
      have hpc := (isPreconnected_connectedComponentIn (F := (closure E)ᶜ) (x := x))
      have hsub : connectedComponentIn (closure E)ᶜ x ⊆ W ∪ (closure W)ᶜ := by
        intro y hy
        by_cases hyW : y ∈ closure W
        · exact Or.inl (hrel ⟨hyW, connectedComponentIn_subset _ x hy⟩)
        · exact Or.inr hyW
      have hdisj' : connectedComponentIn (closure E)ᶜ x ∩ (W ∩ (closure W)ᶜ) = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
          not_not]
        intro _ hyW
        exact subset_closure hyW
      rcases (isPreconnected_iff_subset_of_disjoint.mp hpc) _ _ hWo isClosed_closure.isOpen_compl
        hsub hdisj' with h | h
      · exact h
      · exact absurd (subset_closure (mem_connectedComponentIn hx))
          (h (mem_connectedComponentIn hxE))
  have hfr := isPreconnected_frontier_of_bounded_component hunb hWeq hbdd
  have hWo : IsOpen W := hOo.connectedComponentIn
  have hfrsub : frontier W ⊆ closure C₁ ∪ closure C₂ := by
    intro b hb
    have hbE := frontier_connectedComponentIn_disjoint isClosed_closure.isOpen_compl
      (hWeq ▸ hb)
    rw [mem_compl_iff, not_not, hclE] at hbE
    exact hbE
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hfr) _ _ isClosed_closure
      isClosed_closure hfrsub (by rw [hne, inter_empty]) with h | h
  · obtain ⟨b, ⟨hbW, hb2⟩, -⟩ := hm2
    have hbfr : b ∈ frontier W := by
      rw [hWo.frontier_eq]
      exact ⟨hbW, fun hbW' => (connectedComponentIn_subset O x hbW').2 (Or.inr hb2)⟩
    exact Set.disjoint_left.mp hdisj (h hbfr) hb2
  · obtain ⟨b, ⟨hbW, hb1⟩, -⟩ := hm1
    have hbfr : b ∈ frontier W := by
      rw [hWo.frontier_eq]
      exact ⟨hbW, fun hbW' => (connectedComponentIn_subset O x hbW').2 (Or.inl hb1)⟩
    exact Set.disjoint_left.mp hdisj hb1 (h hbfr)

end Submission.Obl.root_characteristic_loop_common_access
