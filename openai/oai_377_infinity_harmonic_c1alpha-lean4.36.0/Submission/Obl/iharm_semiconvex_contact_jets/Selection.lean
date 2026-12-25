import Mathlib
import Submission.Seed.OAI360.Alexandrov

/-!
# Jensen selection at Alexandrov points of a separable semiconvex sum

Given the semiconvex Jensen selection (the hypothesis of the frozen statement), a separable
semiconvex sum `∑ j, g j (y j)` minus a semiconcave continuous test `Φ` with a local maximum at
`y₀` has, arbitrarily close to `y₀`, a point `y` where every factor `g j` has a two-sided
quadratic expansion and where `∑ j, g j - Φ` is touched from above by a paraboloid with a
small linear tilt.

The proof transports the product to a Euclidean model, applies the seed's Alexandrov theorem
to the convex part of the sum and the Jensen selection to the whole function.
-/

open Filter Topology MeasureTheory

namespace Submission.Obl.iharm_semiconvex_contact_jets

/-- The semiconvex Jensen selection, exactly as the frozen statement assumes it. -/
def JensenSelection : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℝ) (x₀ : E) (r η K : ℝ) (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure] (P : E → Prop), 0 < r → 0 < η → ContinuousOn f (Metric.closedBall x₀ r) → (∀ x ∈ Metric.closedBall x₀ r, f x ≤ f x₀) → ConvexOn ℝ (Metric.ball x₀ r) (fun x => f x + K / 2 * ‖x‖ ^ 2) → (∀ᵐ x ∂μ, P x) → ∃ z ∈ Metric.ball x₀ r, P z ∧ ∃ p : E, ‖p‖ ≤ 2 * η * r ∧ ∀ x ∈ Metric.closedBall x₀ r, f x ≤ f z + inner ℝ p (x - z) + η / 2 * ‖x - z‖ ^ 2

section Convexity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A finite sum of convex functions is convex. -/
lemma convexOn_finset_sum {ι : Type*} (t : Finset ι) {s : Set X} (hs : Convex ℝ s)
    {F : ι → X → ℝ} (hF : ∀ i ∈ t, ConvexOn ℝ s (F i)) :
    ConvexOn ℝ s (fun x => ∑ i ∈ t, F i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))

/-- The convexity defect of a bilinear form. -/
lemma bilin_convex_identity (B : X →L[ℝ] X →L[ℝ] ℝ) (x y : X) {a b : ℝ} (hab : a + b = 1) :
    a * B x x + b * B y y - B (a • x + b • y) (a • x + b • y) =
      a * b * B (x - y) (x - y) := by
  simp only [map_add, map_smul, map_sub, add_apply,
    smul_apply, sub_apply, smul_eq_mul]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- A positive semidefinite bilinear form is convex along the diagonal. -/
lemma convexOn_bilin {B : X →L[ℝ] X →L[ℝ] ℝ} (hB : ∀ v, 0 ≤ B v v) :
    ConvexOn ℝ Set.univ (fun x => B x x) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := bilin_convex_identity B x y hab
  have hn := mul_nonneg (mul_nonneg ha hb) (hB (x - y))
  simp only [smul_eq_mul]
  linarith

end Convexity

section Expansion

/-- A two-sided quadratic expansion of `f` at `x`, in the form of the frozen statement. -/
def HasQuadExp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → ℝ) (x : X)
    (a : X →L[ℝ] ℝ) (M : X →L[ℝ] X →L[ℝ] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : X, ‖h‖ < δ →
    |f (x + h) - (f x + a h + M h h / 2)| ≤ ε * ‖h‖ ^ 2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ}

/-- A seed expansion of a separable sum, transported by `S`, restricts to every factor. -/
lemma hasQuadExp_factor (S : E ≃L[ℝ] (Fin N → V)) (F : Fin N → V → ℝ) {z p : E}
    {A : E →L[ℝ] E}
    (hexp : Submission.Seed.OAI360.HasQuadraticExpansion
      (fun h => ∑ j, F j (S (z + h) j)) p A) (j : Fin N) :
    HasQuadExp (F j) (S z j)
      ((innerSL ℝ p).comp ((S.symm : (Fin N → V) →L[ℝ] E).comp
        (ContinuousLinearMap.single ℝ (fun _ => V) j)))
      (((innerSL ℝ).comp A).bilinearComp
        ((S.symm : (Fin N → V) →L[ℝ] E).comp (ContinuousLinearMap.single ℝ (fun _ => V) j))
        ((S.symm : (Fin N → V) →L[ℝ] E).comp
          (ContinuousLinearMap.single ℝ (fun _ => V) j))) := by
  classical
  set T : V →L[ℝ] E :=
    (S.symm : (Fin N → V) →L[ℝ] E).comp (ContinuousLinearMap.single ℝ (fun _ => V) j) with hT
  intro ε hε
  set w : ℝ := ε / (‖T‖ ^ 2 + 1) with hw
  have hw0 : 0 < w := by positivity
  obtain ⟨δ, hδ, hbound⟩ := hexp w hw0
  refine ⟨δ / (‖T‖ + 1), by positivity, ?_⟩
  intro h hh
  have hTh : ‖T h‖ ≤ ‖T‖ * ‖h‖ := T.le_opNorm h
  have hTlt : ‖T h‖ < δ := by
    have h1 : ‖T‖ * ‖h‖ ≤ (‖T‖ + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
    have h2 : (‖T‖ + 1) * ‖h‖ < δ := by
      rw [lt_div_iff₀ (by positivity)] at hh
      linarith
    linarith
  have hb := hbound (T h) hTlt
  -- the sum only changes in the `j`-th factor
  have hS : ∀ i, S (z + T h) i = S z i + (Pi.single j h : Fin N → V) i := by
    intro i
    simp [T, map_add]
  have hsum : (∑ i, F i (S (z + T h) i)) - ∑ i, F i (S (z + 0) i) =
      F j (S z j + h) - F j (S z j) := by
    simp only [hS, add_zero, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  have herr : w * ‖T h‖ ^ 2 ≤ ε * ‖h‖ ^ 2 := by
    have h1 : ‖T h‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖h‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hTh 2
    have h2 : w * (‖T‖ ^ 2 * ‖h‖ ^ 2) ≤ ε * ‖h‖ ^ 2 := by
      have : w * ‖T‖ ^ 2 ≤ ε := by
        rw [hw, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg ‖T‖]
      nlinarith [sq_nonneg ‖h‖]
    calc w * ‖T h‖ ^ 2 ≤ w * (‖T‖ ^ 2 * ‖h‖ ^ 2) := by gcongr
      _ ≤ ε * ‖h‖ ^ 2 := h2
  simp only [Submission.Seed.OAI360.quadraticTaylor] at hb
  have hkey : F j (S z j + h) - (F j (S z j) + (innerSL ℝ p).comp T h +
      ((innerSL ℝ).comp A).bilinearComp T T h h / 2) =
      (∑ i, F i (S (z + T h) i)) - ((∑ i, F i (S (z + 0) i)) + inner ℝ p (T h) +
        inner ℝ (A (T h)) (T h) / 2) := by
    have := hsum
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      ContinuousLinearMap.bilinearComp_apply]
    linarith
  rw [hkey]
  exact hb.trans herr

end Expansion

/-- Subtracting a quadratic form from an expansion. -/
lemma hasQuadExp_sub_quadratic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} (Q : X →L[ℝ] X →L[ℝ] ℝ) {x : X} {a : X →L[ℝ] ℝ} {M : X →L[ℝ] X →L[ℝ] ℝ}
    (h : HasQuadExp (fun v => g v + Q v v) x a M) :
    HasQuadExp g x (a - Q x - Q.flip x) (M - (2 : ℝ) • Q) := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := h ε hε
  refine ⟨δ, hδ, fun k hk => ?_⟩
  have heq : g (x + k) - (g x + (a - Q x - Q.flip x) k + (M - (2 : ℝ) • Q) k k / 2) =
      (g (x + k) + Q (x + k) (x + k)) - ((g x + Q x x) + a k + M k k / 2) := by
    simp only [map_add, add_apply, sub_apply, smul_apply, ContinuousLinearMap.flip_apply,
      smul_eq_mul]
    ring
  rw [heq]
  exact hb k hk

section Selection

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {N : ℕ}

omit [FiniteDimensional ℝ V] in
theorem exists_contact_point_of_equiv (hJ : JensenSelection)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (S : E ≃L[ℝ] (Fin N → V)) {U : Fin N → Set V} {g : Fin N → V → ℝ}
    (hU : ∀ j, IsOpen (U j)) (hg : ∀ j, ContinuousOn (g j) (U j))
    (hconv : ∀ j, ∃ Q : V →L[ℝ] V →L[ℝ] ℝ, ConvexOn ℝ (U j) (fun y => g j y + Q y y))
    {Φ : (Fin N → V) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∃ Q : (Fin N → V) →L[ℝ] (Fin N → V) →L[ℝ] ℝ,
      ConvexOn ℝ Set.univ (fun y => Q y y - Φ y))
    {y₀ : Fin N → V} (hy₀ : ∀ j, y₀ j ∈ U j)
    (hmax : ∀ᶠ y in 𝓝 y₀, ∑ j, g j (y j) - Φ y ≤ ∑ j, g j (y₀ j) - Φ y₀)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ y : Fin N → V, ‖y - y₀‖ < ρ ∧ (∀ j, y j ∈ U j) ∧
      (∀ j, ∃ (a : V →L[ℝ] ℝ) (M : V →L[ℝ] V →L[ℝ] ℝ), HasQuadExp (g j) (y j) a M) ∧
      ∃ ℓ : (Fin N → V) →L[ℝ] ℝ, ‖ℓ‖ ≤ η ∧
        ∀ᶠ y' in 𝓝 y, ∑ j, g j (y' j) - Φ y' ≤
          ∑ j, g j (y j) - Φ y + ℓ (y' - y) + η * ‖y' - y‖ ^ 2 := by
  classical
  obtain ⟨QΦ, hQΦ⟩ := hΦ
  choose Q hQ using hconv
  -- the open convex set where all coordinates lie in their domains
  set O : Set E := {e | ∀ j, S e j ∈ U j} with hO_def
  have hO : IsOpen O := by
    have : O = ⋂ j, (fun e => S e j) ⁻¹' U j := by ext e; simp [O]
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      (hU j).preimage ((continuous_apply j).comp S.continuous)
  have hOc : Convex ℝ O := by
    intro x hx y hy a b ha hb hab j
    have := (hQ j).1 (hx j) (hy j) ha hb hab
    simpa [O, map_add, map_smul] using this
  -- the convex part of the sum
  set F : Fin N → V → ℝ := fun j v => g j v + Q j v v with hF_def
  set F₁ : E → ℝ := fun e => ∑ j, F j (S e j) with hF₁_def
  have hF₁ : ConvexOn ℝ O F₁ := by
    apply convexOn_finset_sum Finset.univ hOc
    intro j _
    have h1 := (hQ j).comp_linearMap ((LinearMap.proj j).comp (S : E →ₗ[ℝ] (Fin N → V)))
    exact h1.subset (fun e he => he j) hOc
  -- the quadratic correction
  set L : Fin N → (E →L[ℝ] V) :=
    fun j => (ContinuousLinearMap.proj j).comp (S : E →L[ℝ] (Fin N → V)) with hL_def
  set β₀ : E →L[ℝ] E →L[ℝ] ℝ := (∑ j, (Q j).bilinearComp (L j) (L j)) +
    QΦ.bilinearComp (S : E →L[ℝ] (Fin N → V)) (S : E →L[ℝ] (Fin N → V)) with hβ₀_def
  have hβ₀ : ∀ e, β₀ e e = ∑ j, Q j (S e j) (S e j) + QΦ (S e) (S e) := by
    intro e
    simp [β₀, L, ContinuousLinearMap.bilinearComp_apply]
  set K : ℝ := 2 * ‖β₀‖ with hK_def
  let ι : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hι : ∀ v, ι v v = ‖v‖ ^ 2 := fun v => real_inner_self_eq_norm_sq v
  set β : E →L[ℝ] E →L[ℝ] ℝ := (K / 2) • ι - β₀ with hβ_def
  have hβ_apply : ∀ v, β v v = K / 2 * ‖v‖ ^ 2 - β₀ v v := by
    intro v
    simp only [β, sub_apply, smul_apply, smul_eq_mul, hι]
  have hβ : ∀ v, 0 ≤ β v v := by
    intro v
    rw [hβ_apply]
    have h2 : β₀ v v ≤ ‖β₀‖ * ‖v‖ * ‖v‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using β₀.le_opNorm₂ v v)
    rw [hK_def]
    nlinarith [norm_nonneg v]
  -- the function to which the selection is applied
  set f : E → ℝ := fun e => ∑ j, g j (S e j) - Φ (S e) with hf_def
  set x₀ : E := S.symm y₀ with hx₀_def
  have hSx₀ : S x₀ = y₀ := S.apply_symm_apply y₀
  have hx₀O : x₀ ∈ O := fun j => by rw [hSx₀]; exact hy₀ j
  have hW : S ⁻¹' {y | ∑ j, g j (y j) - Φ y ≤ ∑ j, g j (y₀ j) - Φ y₀} ∈ 𝓝 x₀ := by
    apply S.continuous.continuousAt.preimage_mem_nhds
    rw [hSx₀]
    exact hmax
  obtain ⟨r₁, hr₁, hr₁sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (hO.mem_nhds hx₀O) hW)
  set Sn : ℝ := ‖(S : E →L[ℝ] (Fin N → V))‖ with hSn
  set Sin : ℝ := ‖(S.symm : (Fin N → V) →L[ℝ] E)‖ with hSin
  have hSn0 : 0 ≤ Sn := norm_nonneg _
  have hSin0 : 0 ≤ Sin := norm_nonneg _
  set r : ℝ := min r₁ (min 1 (ρ / (Sn + 1))) with hr_def
  have hr : 0 < r := lt_min hr₁ (lt_min one_pos (div_pos hρ (by positivity)))
  have hr1 : r ≤ r₁ := min_le_left _ _
  have hr_one : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_ρ : r ≤ ρ / (Sn + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hcb := (Metric.closedBall_subset_closedBall hr1).trans hr₁sub
  have hcbO : Metric.closedBall x₀ r ⊆ O := fun e he => (hcb he).1
  have hbO : Metric.ball x₀ r ⊆ O := Metric.ball_subset_closedBall.trans hcbO
  set ηE : ℝ := η / (Sin ^ 2 + 1) with hηE_def
  have hηE : 0 < ηE := by positivity
  -- hypotheses of the selection
  have hcont : ContinuousOn f (Metric.closedBall x₀ r) := by
    apply ContinuousOn.sub
    · refine continuousOn_finsetSum (s := (Finset.univ : Finset (Fin N)))
        (f := fun j e => g j (S e j)) (t := Metric.closedBall x₀ r) ?_
      intro j _
      exact (hg j).comp ((continuous_apply j).comp S.continuous).continuousOn
        (fun e he => hcbO he j)
    · exact (hΦc.comp S.continuous).continuousOn
  have hfmax : ∀ x ∈ Metric.closedBall x₀ r, f x ≤ f x₀ := by
    intro x hx
    have := (hcb hx).2
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at this
    simp only [f, hSx₀]
    exact this
  have hconvex : ConvexOn ℝ (Metric.ball x₀ r) (fun x => f x + K / 2 * ‖x‖ ^ 2) := by
    have h1 : ConvexOn ℝ (Metric.ball x₀ r) F₁ := hF₁.subset hbO (convex_ball x₀ r)
    have h2 : ConvexOn ℝ (Metric.ball x₀ r) (fun e => QΦ (S e) (S e) - Φ (S e)) :=
      (hQΦ.comp_linearMap (S : E →ₗ[ℝ] (Fin N → V))).subset (by simp) (convex_ball x₀ r)
    have h3 : ConvexOn ℝ (Metric.ball x₀ r) (fun e => β e e) :=
      (convexOn_bilin hβ).subset (Set.subset_univ _) (convex_ball x₀ r)
    refine ((h1.add h2).add h3).congr ?_
    intro e _
    simp only [Pi.add_apply, hβ_apply, hβ₀, F₁, F, f, Finset.sum_add_distrib]
    ring
  -- Alexandrov points and the selection
  have hae := Submission.Seed.OAI360.ConvexProximal.ae_quadraticExpansion_convex_open hO hF₁
    (Measure.addHaar : Measure E)
  obtain ⟨z, hz, hPz, pJ, hpJ, hcontact⟩ :=
    hJ E f x₀ r ηE K (Measure.addHaar : Measure E) _ hr hηE hcont hfmax hconvex hae
  obtain ⟨p, A, -, hexp⟩ := hPz (hbO hz)
  refine ⟨S z, ?_, fun j => hbO hz j, ?_, ?_⟩
  · -- distance
    have hsub : S z - y₀ = S (z - x₀) := by rw [map_sub, hSx₀]
    rw [hsub]
    have h1 : ‖S (z - x₀)‖ ≤ Sn * ‖z - x₀‖ := (S : E →L[ℝ] (Fin N → V)).le_opNorm _
    have h2 : ‖z - x₀‖ < r := by simpa [dist_eq_norm] using hz
    calc ‖S (z - x₀)‖ ≤ Sn * ‖z - x₀‖ := h1
      _ ≤ Sn * r := by gcongr
      _ ≤ Sn * (ρ / (Sn + 1)) := by gcongr
      _ < ρ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  · -- factor expansions
    intro j
    exact ⟨_, _, hasQuadExp_sub_quadratic (Q j) (hasQuadExp_factor S F hexp j)⟩
  · -- tilt and contact
    refine ⟨(innerSL ℝ pJ).comp (S.symm : (Fin N → V) →L[ℝ] E), ?_, ?_⟩
    · have h2r : 2 * r * Sin ≤ Sin ^ 2 + 1 := by
        nlinarith [sq_nonneg (Sin - 1), mul_le_mul_of_nonneg_left hr_one hSin0]
      calc ‖(innerSL ℝ pJ).comp (S.symm : (Fin N → V) →L[ℝ] E)‖
          ≤ ‖innerSL ℝ pJ‖ * Sin := ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖pJ‖ * Sin := by rw [innerSL_apply_norm]
        _ ≤ 2 * ηE * r * Sin := by gcongr
        _ = η * (2 * r * Sin) / (Sin ^ 2 + 1) := by rw [hηE_def]; ring
        _ ≤ η := by
          rw [div_le_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left h2r hη.le
    · have hzS : S.symm (S z) = z := S.symm_apply_apply z
      have hev : ∀ᶠ y' in 𝓝 (S z), S.symm y' ∈ Metric.ball x₀ r := by
        apply S.symm.continuous.continuousAt.preimage_mem_nhds
        rw [hzS]
        exact Metric.isOpen_ball.mem_nhds hz
      filter_upwards [hev] with y' hy'
      have hc := hcontact (S.symm y') (Metric.ball_subset_closedBall hy')
      simp only [f, S.apply_symm_apply] at hc
      have hdiff : S.symm y' - z = S.symm (y' - S z) := by rw [map_sub, hzS]
      rw [hdiff] at hc
      have hn : ‖S.symm (y' - S z)‖ ≤ Sin * ‖y' - S z‖ :=
        (S.symm : (Fin N → V) →L[ℝ] E).le_opNorm _
      have hq : ηE / 2 * ‖S.symm (y' - S z)‖ ^ 2 ≤ η * ‖y' - S z‖ ^ 2 := by
        have h1 : ‖S.symm (y' - S z)‖ ^ 2 ≤ Sin ^ 2 * ‖y' - S z‖ ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) hn 2
        have h2 : ηE / 2 * Sin ^ 2 ≤ η := by
          rw [hηE_def, div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg Sin]
        calc ηE / 2 * ‖S.symm (y' - S z)‖ ^ 2 ≤ ηE / 2 * (Sin ^ 2 * ‖y' - S z‖ ^ 2) := by
              gcongr
          _ = (ηE / 2 * Sin ^ 2) * ‖y' - S z‖ ^ 2 := by ring
          _ ≤ η * ‖y' - S z‖ ^ 2 := by gcongr
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        ContinuousLinearEquiv.coe_coe]
      linarith

/-- Jensen selection at Alexandrov points: the interface used by the assembly. -/
theorem exists_contact_point (hJ : JensenSelection)
    {U : Fin N → Set V} {g : Fin N → V → ℝ}
    (hU : ∀ j, IsOpen (U j)) (hg : ∀ j, ContinuousOn (g j) (U j))
    (hconv : ∀ j, ∃ Q : V →L[ℝ] V →L[ℝ] ℝ, ConvexOn ℝ (U j) (fun y => g j y + Q y y))
    {Φ : (Fin N → V) → ℝ} (hΦc : Continuous Φ)
    (hΦ : ∃ Q : (Fin N → V) →L[ℝ] (Fin N → V) →L[ℝ] ℝ,
      ConvexOn ℝ Set.univ (fun y => Q y y - Φ y))
    {y₀ : Fin N → V} (hy₀ : ∀ j, y₀ j ∈ U j)
    (hmax : ∀ᶠ y in 𝓝 y₀, ∑ j, g j (y j) - Φ y ≤ ∑ j, g j (y₀ j) - Φ y₀)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) :
    ∃ y : Fin N → V, ‖y - y₀‖ < ρ ∧ (∀ j, y j ∈ U j) ∧
      (∀ j, ∃ (a : V →L[ℝ] ℝ) (M : V →L[ℝ] V →L[ℝ] ℝ), ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ h : V, ‖h‖ < δ → |g j (y j + h) - (g j (y j) + a h + M h h / 2)| ≤ ε * ‖h‖ ^ 2) ∧
      ∃ ℓ : (Fin N → V) →L[ℝ] ℝ, ‖ℓ‖ ≤ η ∧
        ∀ᶠ y' in 𝓝 y, ∑ j, g j (y' j) - Φ y' ≤
          ∑ j, g j (y j) - Φ y + ℓ (y' - y) + η * ‖y' - y‖ ^ 2 :=
  exists_contact_point_of_equiv hJ
    (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)
      (n := Module.finrank ℝ (Fin N → V))))
    hU hg hconv hΦc hΦ hy₀ hmax hρ hη

end Selection

end Submission.Obl.iharm_semiconvex_contact_jets
