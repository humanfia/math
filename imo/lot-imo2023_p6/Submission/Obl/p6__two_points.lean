import Mathlib
import ChallengeDeps
import Submission.Obl.p6coaxal__similarity
import Submission.Obl.p6coaxal__transfer
import Submission.Obl.p6coaxal__coordinates
import Submission.Obl.p6coaxal__angle
import Submission.Obl.p6coaxal__circles
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000

/-!
# `Submission.p6.two_points`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.p6__two_points`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/p6__two_points/`
belong to this obligation.
-/

open scoped RealInnerProductSpace Real
open EuclideanGeometry
open Affine

namespace Submission.Obl.p6__two_points

/-! ## The two-circles argument (abstract) -/

lemma power_sub_power_vadd_smul {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] (s₁ s₂ : Sphere P) (p : P) {v : V}
    (hv : ⟪v, s₂.center -ᵥ s₁.center⟫ = 0) (t : ℝ) :
    s₁.power (t • v +ᵥ p) - s₂.power (t • v +ᵥ p) = s₁.power p - s₂.power p := by
  have hinner : ⟪v, p -ᵥ s₁.center⟫ = ⟪v, p -ᵥ s₂.center⟫ := by
    have h := hv
    rw [← vsub_sub_vsub_cancel_left s₂.center s₁.center p] at h
    rw [inner_sub_right] at h
    linarith
  have h1 : (t • v +ᵥ p) -ᵥ s₁.center = t • v + (p -ᵥ s₁.center) := vadd_vsub_assoc ..
  have h2 : (t • v +ᵥ p) -ᵥ s₂.center = t • v + (p -ᵥ s₂.center) := vadd_vsub_assoc ..
  simp only [Sphere.power, dist_eq_norm_vsub, h1, h2]
  rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left, hinner]
  ring

lemma exists_two_roots_of_pos_neg {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    ∃ t₁ t₂ : ℝ, t₁ ≠ t₂ ∧ a * t₁ ^ 2 + b * t₁ + c = 0 ∧ a * t₂ ^ 2 + b * t₂ + c = 0 := by
  set D := b ^ 2 - 4 * a * c with hDdef
  have hD : 0 < D := by rw [hDdef]; nlinarith
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  refine ⟨(-b + Real.sqrt D) / (2*a), (-b - Real.sqrt D) / (2*a), ?_, ?_, ?_⟩
  · intro h
    have h2 : Real.sqrt D = 0 := by
      field_simp at h
      linarith
    linarith
  · have h2a : (2:ℝ)*a ≠ 0 := by positivity
    field_simp
    nlinarith [hsq]
  · have h2a : (2:ℝ)*a ≠ 0 := by positivity
    field_simp
    nlinarith [hsq]

/-- If two points of a sphere lie on opposite sides of another sphere, the two spheres
have two distinct common points (in dimension two). -/
theorem exists_two_points_of_power_signs {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (s₁ s₂ : Sphere P) {A A₁ : P} (hA : A ∈ s₁) (hA₁ : A₁ ∈ s₁) (hne : A ≠ A₁)
    (hs₂ : 0 ≤ s₂.radius)
    (hsign : s₂.power A * s₂.power A₁ < 0) :
    ∃ X Y : P, X ≠ Y ∧ X ∈ s₁ ∧ X ∈ s₂ ∧ Y ∈ s₁ ∧ Y ∈ s₂ := by
  classical
  have hfin : Module.finrank ℝ V = 2 := Fact.out
  haveI : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hr₁ : 0 ≤ s₁.radius := by rw [← mem_sphere.1 hA]; exact dist_nonneg
  have hcenters : s₁.center ≠ s₂.center := by
    intro hc
    have hpA : s₂.power A = s₂.power A₁ := by
      simp only [Sphere.power, ← hc]
      rw [mem_sphere.1 hA, mem_sphere.1 hA₁]
    rw [← hpA] at hsign
    linarith [sq_nonneg (s₂.power A)]
  have hperp : ∃ v : V, v ≠ 0 ∧ ⟪v, s₂.center -ᵥ s₁.center⟫ = 0 := by
    have hd : s₂.center -ᵥ s₁.center ≠ 0 := fun h => hcenters (vsub_eq_zero_iff_eq.1 h).symm
    have hK : Module.finrank ℝ (ℝ ∙ (s₂.center -ᵥ s₁.center)) = 1 := finrank_span_singleton hd
    have hK' : Module.finrank ℝ (ℝ ∙ (s₂.center -ᵥ s₁.center))ᗮ = 1 := by
      have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (s₂.center -ᵥ s₁.center))
      omega
    have hne : (ℝ ∙ (s₂.center -ᵥ s₁.center))ᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot] at hK'
      simp at hK'
    obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨v, hvne, ?_⟩
    have hmem := (Submodule.mem_orthogonal _ v).1 hv (s₂.center -ᵥ s₁.center)
      (Submodule.subset_span (Set.mem_singleton _))
    rwa [inner_eq_zero_symm] at hmem
  obtain ⟨v, hvne, hv⟩ := hperp
  set G : ℝ → ℝ := fun t => s₁.power (AffineMap.lineMap A A₁ t) - s₂.power (AffineMap.lineMap A A₁ t) with hG
  have hline : Continuous fun t : ℝ => (AffineMap.lineMap A A₁) t := by
    simp only [AffineMap.lineMap_apply]
    fun_prop
  have hG0 : G 0 = -s₂.power A := by
    simp only [hG, AffineMap.lineMap_apply, zero_smul, zero_vadd]
    rw [(Sphere.power_eq_zero_iff_mem_sphere (s := s₁) (p := A) hr₁).2 hA]
    ring
  have hG1 : G 1 = -s₂.power A₁ := by
    simp only [hG, AffineMap.lineMap_apply, one_smul, vsub_vadd]
    rw [(Sphere.power_eq_zero_iff_mem_sphere (s := s₁) (p := A₁) hr₁).2 hA₁]
    ring
  have hGcont : Continuous G := by
    simp only [hG, Sphere.power]
    apply Continuous.sub
    · apply Continuous.sub
      · exact (Continuous.dist hline continuous_const).pow 2
      · exact continuous_const
    · apply Continuous.sub
      · exact (Continuous.dist hline continuous_const).pow 2
      · exact continuous_const
  have hprod : G 0 * G 1 < 0 := by
    rw [hG0, hG1]; nlinarith [hsign]
  have hzeros : ∃ t₀ ∈ Set.Ioo (0:ℝ) 1, G t₀ = 0 := by
    rcases mul_neg_iff.1 hprod with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hsub := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) (f := G)
        hGcont.continuousOn
      have hmem : (0:ℝ) ∈ Set.Icc (G 1) (G 0) := ⟨le_of_lt h1, le_of_lt h0⟩
      obtain ⟨t₀, ht₀, hval⟩ := hsub hmem
      refine ⟨t₀, ⟨?_, ?_⟩, hval⟩
      · rcases lt_or_eq_of_le ht₀.1 with h | h
        · exact h
        · exfalso; rw [← h] at hval; linarith
      · rcases lt_or_eq_of_le ht₀.2 with h | h
        · exact h
        · exfalso; rw [h] at hval; linarith
    · have hsub := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) (f := G)
        hGcont.continuousOn
      have hmem : (0:ℝ) ∈ Set.Icc (G 0) (G 1) := ⟨le_of_lt h0, le_of_lt h1⟩
      obtain ⟨t₀, ht₀, hval⟩ := hsub hmem
      refine ⟨t₀, ⟨?_, ?_⟩, hval⟩
      · rcases lt_or_eq_of_le ht₀.1 with h | h
        · exact h
        · exfalso; rw [← h] at hval; linarith
      · rcases lt_or_eq_of_le ht₀.2 with h | h
        · exact h
        · exfalso; rw [h] at hval; linarith
  obtain ⟨t₀, ht₀, hval⟩ := hzeros
  set P₀ : P := AffineMap.lineMap A A₁ t₀ with hP₀
  have hP₀power : s₁.power P₀ = s₂.power P₀ := by
    have h := hval; simp only [hG] at h; linarith
  have hinside : dist P₀ s₁.center < s₁.radius := by
    have hline' : P₀ -ᵥ s₁.center = (1 - t₀) • (A -ᵥ s₁.center) + t₀ • (A₁ -ᵥ s₁.center) := by
      simp only [hP₀, AffineMap.lineMap_apply]
      rw [vadd_vsub_assoc, ← vsub_sub_vsub_cancel_right A₁ A s₁.center]
      module
    have hAeq : ‖A -ᵥ s₁.center‖ = s₁.radius := by rw [← dist_eq_norm_vsub]; exact mem_sphere.1 hA
    have hA₁eq : ‖A₁ -ᵥ s₁.center‖ = s₁.radius := by rw [← dist_eq_norm_vsub]; exact mem_sphere.1 hA₁
    have hne' : A -ᵥ s₁.center ≠ A₁ -ᵥ s₁.center := by
      intro h; exact hne (vsub_left_cancel h)
    have hinner : ⟪A -ᵥ s₁.center, A₁ -ᵥ s₁.center⟫
        = s₁.radius ^ 2 - ‖A₁ -ᵥ s₁.center - (A -ᵥ s₁.center)‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real, hAeq, hA₁eq, real_inner_comm (A₁ -ᵥ s₁.center) (A -ᵥ s₁.center)]
      ring
    have hpos : 0 < ‖A₁ -ᵥ s₁.center - (A -ᵥ s₁.center)‖ ^ 2 := by
      have hne2 : A₁ -ᵥ s₁.center - (A -ᵥ s₁.center) ≠ 0 := by
        intro h
        exact hne' (sub_eq_zero.1 h).symm
      exact pow_pos (norm_pos_iff.2 hne2) 2
    have hsq : ‖P₀ -ᵥ s₁.center‖ ^ 2 < s₁.radius ^ 2 := by
      rw [hline', norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos ht₀.1, abs_of_pos (sub_pos.2 ht₀.2), hAeq, hA₁eq,
        real_inner_smul_left, real_inner_smul_right, hinner]
      ring_nf
      have h1 : 0 < t₀ := ht₀.1
      have h2 : t₀ - 1 < 0 := by linarith [ht₀.2]
      have h3 : t₀ * (t₀ - 1) < 0 := mul_neg_of_pos_of_neg h1 h2
      have h4 : ‖A₁ -ᵥ s₁.center - (A -ᵥ s₁.center)‖ ^ 2 * (t₀ * (t₀ - 1)) < 0 :=
        mul_neg_of_pos_of_neg hpos h3
      nlinarith [h4]
    have hnn : 0 ≤ ‖P₀ -ᵥ s₁.center‖ := norm_nonneg _
    have h2 : ‖P₀ -ᵥ s₁.center‖ < s₁.radius := by nlinarith
    rwa [dist_eq_norm_vsub]
  set f : ℝ → ℝ := fun t => s₁.power (t • v +ᵥ P₀) with hf
  have hf0 : f 0 < 0 := by
    simp only [hf, zero_smul, zero_vadd, Sphere.power, dist_eq_norm_vsub]
    have h := hinside
    rw [dist_eq_norm_vsub] at h
    nlinarith [h, norm_nonneg (P₀ -ᵥ s₁.center), hr₁]
  have hexpand : ∀ t : ℝ, f t = ‖v‖^2 * t^2 + (2 * ⟪v, P₀ -ᵥ s₁.center⟫) * t
      + (‖P₀ -ᵥ s₁.center‖^2 - s₁.radius^2) := by
    intro t
    simp only [hf, Sphere.power, dist_eq_norm_vsub, vadd_vsub_assoc]
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
    ring
  have hv2 : 0 < ‖v‖^2 := by
    have := norm_pos_iff.2 hvne
    positivity
  obtain ⟨t₁, t₂, ht12, hroot1, hroot2⟩ :=
    exists_two_roots_of_pos_neg (a := ‖v‖^2) (b := 2 * ⟪v, P₀ -ᵥ s₁.center⟫)
      (c := ‖P₀ -ᵥ s₁.center‖^2 - s₁.radius^2) hv2 (by simpa only [hf, zero_smul, zero_vadd, Sphere.power, dist_eq_norm_vsub] using hf0)
  have hf1 : f t₁ = 0 := by rw [hexpand t₁]; exact hroot1
  have hf2 : f t₂ = 0 := by rw [hexpand t₂]; exact hroot2
  have hpow1 : s₁.power (t₁ • v +ᵥ P₀) = 0 := by simpa only [hf] using hf1
  have hpow2 : s₁.power (t₂ • v +ᵥ P₀) = 0 := by simpa only [hf] using hf2
  refine ⟨t₁ • v +ᵥ P₀, t₂ • v +ᵥ P₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hvt : t₁ • v = t₂ • v := by
      have hh := congrArg (fun x : P => x -ᵥ P₀) h
      simpa using hh
    have hsub : (t₁ - t₂) • v = 0 := by rw [sub_smul, hvt, sub_self]
    have hz : t₁ - t₂ = 0 := by
      rcases smul_eq_zero.1 hsub with h | h
      · exact h
      · exact absurd h hvne
    exact ht12 (sub_eq_zero.1 hz)
  · exact mem_sphere.1 ((Sphere.power_eq_zero_iff_mem_sphere (s := s₁) hr₁).1 hpow1)
  · refine mem_sphere.1 ((Sphere.power_eq_zero_iff_mem_sphere (s := s₂) hs₂).1 ?_)
    have hc := power_sub_power_vadd_smul (s₁ := s₁) (s₂ := s₂) (p := P₀) (v := v) hv t₁
    linarith [hpow1, hP₀power]
  · exact mem_sphere.1 ((Sphere.power_eq_zero_iff_mem_sphere (s := s₁) hr₁).1 hpow2)
  · refine mem_sphere.1 ((Sphere.power_eq_zero_iff_mem_sphere (s := s₂) hs₂).1 ?_)
    have hc := power_sub_power_vadd_smul (s₁ := s₁) (s₂ := s₂) (p := P₀) (v := v) hv t₂
    linarith [hpow2, hP₀power]

/-! ## Barycentric coordinates: distance and inner product formulas -/

lemma weightedVSubOfPoint_base_change {V P ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fintype ι]
    (w : ι → ℝ) (p : ι → P) (hw : ∑ i, w i = 0) (b₁ b₂ : P) :
    Finset.univ.weightedVSubOfPoint p b₁ w = Finset.univ.weightedVSubOfPoint p b₂ w := by
  rw [Finset.weightedVSubOfPoint_apply, Finset.weightedVSubOfPoint_apply]
  suffices h : ∀ i, w i • (p i -ᵥ b₁) - w i • (p i -ᵥ b₂) = w i • (b₂ -ᵥ b₁) by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp only [h]
    rw [← Finset.sum_smul, hw, zero_smul]
  intro i
  rw [← smul_sub, vsub_sub_vsub_cancel_left b₂ b₁ (p i)]

lemma dist_sq_eq_sum {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (b : AffineBasis (Fin 3) ℝ P) (s : ℝ)
    (h10 : ‖b 1 -ᵥ b 0‖ = s) (h20 : ‖b 2 -ᵥ b 0‖ = s) (h12 : ‖b 1 -ᵥ b 2‖ = s)
    (X Y : P) :
    dist X Y ^ 2 = s^2 / 2 * ∑ i, (b.coord i X - b.coord i Y) ^ 2 := by
  classical
  set w : Fin 3 → ℝ := fun i => b.coord i X - b.coord i Y with hwdef
  have hwsum : ∑ i : Fin 3, w i = 0 := by
    rw [hwdef, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one, b.sum_coord_apply_eq_one, sub_self]
  have hXY : X -ᵥ Y = ∑ i : Fin 3, w i • (b i -ᵥ b 0) := by
    have h1 : X -ᵥ Y = Finset.univ.weightedVSubOfPoint (⇑b) (b 0) w := by
      have hX : X = Finset.univ.affineCombination ℝ (⇑b) (fun i => b.coord i X) :=
        (b.affineCombination_coord_eq_self X).symm
      have hY : Y = Finset.univ.affineCombination ℝ (⇑b) (fun i => b.coord i Y) :=
        (b.affineCombination_coord_eq_self Y).symm
      rw [hX, hY]
      have hwv : ((fun i => b.coord i X) - (fun i => b.coord i Y)) = w := by
        ext i; simp [hwdef]
      conv_lhs => rw [Finset.affineCombination_vsub]
      rw [hwv, Finset.weightedVSub_apply, ← Finset.weightedVSubOfPoint_apply,
        weightedVSubOfPoint_base_change w (⇑b) hwsum _ (b 0), Finset.weightedVSubOfPoint_apply]
    rw [h1, Finset.weightedVSubOfPoint_apply]
  have hinner : ⟪b 1 -ᵥ b 0, b 2 -ᵥ b 0⟫ = s^2 / 2 := by
    have h := norm_sub_sq_real (b 1 -ᵥ b 0) (b 2 -ᵥ b 0)
    rw [show (b 1 -ᵥ b 0) - (b 2 -ᵥ b 0) = b 1 -ᵥ b 2 from by
      rw [vsub_sub_vsub_cancel_right]] at h
    rw [h12, h10, h20] at h
    linarith
  have hsq : ‖X -ᵥ Y‖ ^ 2 = s^2/2 * ∑ i, w i ^ 2 := by
    rw [hXY, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Fin.isValue, vsub_self, smul_zero, zero_add]
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, h10, h20, hinner]
    have h0 : w 0 = - (w 1 + w 2) := by
      have hh := hwsum; rw [Fin.sum_univ_three] at hh; linarith
    rw [h0]
    ring
  rw [dist_eq_norm_vsub, hsq]

/-- Inner product formula in barycentric coordinates. -/
lemma inner_eq_sum {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P]
    (b : AffineBasis (Fin 3) ℝ P) (s : ℝ)
    (h10 : ‖b 1 -ᵥ b 0‖ = s) (h20 : ‖b 2 -ᵥ b 0‖ = s) (h12 : ‖b 1 -ᵥ b 2‖ = s)
    (X Y Z : P) :
    ⟪X -ᵥ Z, Y -ᵥ Z⟫
      = s^2 / 2 * ∑ i, (b.coord i X - b.coord i Z) * (b.coord i Y - b.coord i Z) := by
  have hu := dist_sq_eq_sum b s h10 h20 h12 X Z
  have hv := dist_sq_eq_sum b s h10 h20 h12 Y Z
  have huv := dist_sq_eq_sum b s h10 h20 h12 X Y
  have hpol : ⟪X -ᵥ Z, Y -ᵥ Z⟫
      = (‖X -ᵥ Z‖^2 + ‖Y -ᵥ Z‖^2 - ‖(X -ᵥ Z) - (Y -ᵥ Z)‖^2)/2 := by
    rw [norm_sub_sq_real (X -ᵥ Z) (Y -ᵥ Z)]
    ring
  have hsub : (X -ᵥ Z) - (Y -ᵥ Z) = X -ᵥ Y := by rw [vsub_sub_vsub_cancel_right]
  have hsum : (∑ i, (b.coord i X - b.coord i Z)^2) + (∑ i, (b.coord i Y - b.coord i Z)^2)
      - (∑ i, (b.coord i X - b.coord i Y)^2)
      = 2 * ∑ i, (b.coord i X - b.coord i Z) * (b.coord i Y - b.coord i Z) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hpol, hsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, ← dist_eq_norm_vsub, hu, hv, huv]
  have hstep : s^2/2 * (∑ i, (b.coord i X - b.coord i Z)^2) + s^2/2 * (∑ i, (b.coord i Y - b.coord i Z)^2)
      - s^2/2 * (∑ i, (b.coord i X - b.coord i Y)^2)
      = s^2/2 * (2 * ∑ i, (b.coord i X - b.coord i Z) * (b.coord i Y - b.coord i Z)) := by
    rw [← hsum]; ring
  rw [hstep]; ring

end Submission.Obl.p6__two_points

theorem Submission.p6.two_points : ∀ {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (A B C A₁ B₁ C₁ A₂ B₂ C₂ : P) (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C]) (equilateral_ABC : (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).Equilateral) (A₁_mem_interior_ABC : A₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (B₁_mem_interior_ABC : B₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (C₁_mem_interior_ABC : C₁ ∈ (⟨![A, B, C], affineIndependent_ABC⟩ : Affine.Triangle ℝ P).interior) (BA₁_eq_A₁C : dist B A₁ = dist A₁ C) (CB₁_eq_B₁A : dist C B₁ = dist B₁ A) (AC₁_eq_C₁B : dist A C₁ = dist C₁ B) (angle_BA₁C_add_angle_CB₁A_add_angle_AC₁B : EuclideanGeometry.angle B A₁ C + EuclideanGeometry.angle C B₁ A + EuclideanGeometry.angle A C₁ B = 8 / 3 * Real.pi) (A₂_mem_inf_BC₁_CB₁ : A₂ ∈ affineSpan ℝ ({B, C₁} : Set P) ⊓ affineSpan ℝ ({C, B₁} : Set P)) (B₂_mem_inf_CA₁_AC₁ : B₂ ∈ affineSpan ℝ ({C, A₁} : Set P) ⊓ affineSpan ℝ ({A, C₁} : Set P)) (C₂_mem_inf_AB₁_BA₁ : C₂ ∈ affineSpan ℝ ({A, B₁} : Set P) ⊓ affineSpan ℝ ({B, A₁} : Set P)) (affineIndependent_A₁B₁C₁ : AffineIndependent ℝ ![A₁, B₁, C₁]) (scalene_A₁B₁C₁ : (⟨![A₁, B₁, C₁], affineIndependent_A₁B₁C₁⟩ : Affine.Triangle ℝ P).Scalene) (hA : AffineIndependent ℝ ![A, A₁, A₂]) (hB : AffineIndependent ℝ ![B, B₁, B₂]), ∃ X Y : P, X ≠ Y ∧ X ∈ (⟨![A, A₁, A₂], hA⟩ : Affine.Triangle ℝ P).circumsphere ∧ X ∈ (⟨![B, B₁, B₂], hB⟩ : Affine.Triangle ℝ P).circumsphere ∧ Y ∈ (⟨![A, A₁, A₂], hA⟩ : Affine.Triangle ℝ P).circumsphere ∧ Y ∈ (⟨![B, B₁, B₂], hB⟩ : Affine.Triangle ℝ P).circumsphere := by
  intro V P iVadd iVip iPmet iPtors hfin A B C A₁ B₁ C₁ A₂ B₂ C₂ hABC heq hA₁i hB₁i hC₁i hdA hdB hdC hang hA₂ hB₂ hC₂ hInd hSc hAi hBi
  -- the similarity to the model triangle (1, ω, ω²)
  obtain ⟨f, c, hc, hf, hfA, hfB, hfC⟩ := Submission.p6coaxal.similarity A B C hABC heq
  -- the model coordinates p, q, r and the explicit points A₂, B₂, C₂
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hrp, hfA₁, hfB₁, hfC₁, hfA₂, hfB₂, hfC₂⟩ :=
    Submission.p6coaxal.coordinates A B C A₁ B₁ C₁ A₂ B₂ C₂ hABC hA₁i hB₁i hC₁i hdA hdB hdC hA₂ hB₂ hC₂ hInd hSc f c hc hf hfA hfB hfC
  have hinj : Function.Injective f := by
    intro x y hxy
    have h0 : dist (f x) (f y) = 0 := by rw [hxy, dist_self]
    rw [hf x y] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (ne_of_gt hc)
    · exact dist_eq_zero.mp h
  -- the angle relation `p q r = p + q + r + 1`
  have hangmap := (Submission.p6coaxal.transfer f c hc hf).1
  have hm : EuclideanGeometry.angle (f B) (f A₁) (f C) +
      EuclideanGeometry.angle (f C) (f B₁) (f A) +
      EuclideanGeometry.angle (f A) (f C₁) (f B) = 8 / 3 * Real.pi := by
    rw [hangmap B A₁ C, hangmap C B₁ A, hangmap A C₁ B]
    exact hang
  have hm2 : EuclideanGeometry.angle (Complex.exp ((2 * Real.pi / 3) * Complex.I)) (p : Complex) ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) +
      EuclideanGeometry.angle ((Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) ((q : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I))) 1 +
      EuclideanGeometry.angle 1 ((r : Complex) * (Complex.exp ((2 * Real.pi / 3) * Complex.I)) ^ 2) (Complex.exp ((2 * Real.pi / 3) * Complex.I)) = 8 / 3 * Real.pi := by
    rw [hfB, hfA₁, hfC, hfB₁, hfA, hfC₁] at hm
    exact hm
  have hpqr : p * q * r = p + q + r + 1 :=
    Submission.p6coaxal.angle p q r hp hq hr hm2
  -- the signs of `p`, `r`
  have hqr_lt : q * r < 1 := by
    have hq_abs : |q| < 1 := abs_lt.2 ⟨by linarith [hq.1], hq.2⟩
    have hr_abs : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    have h : |q * r| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg r]
    linarith [le_abs_self (q * r)]
  have hqr_gt : -1 < q + r := by linarith [hq.1, hr.1]
  have hp_neg : p < 0 := by
    have h1 : p * (q*r - 1) = q + r + 1 := by linear_combination hpqr
    rcases lt_or_ge p 0 with h | h
    · exact h
    · exfalso
      have h2 : p * (q*r - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h (by linarith)
      linarith
  have hpr_lt : p * r < 1 := by
    have hp_abs : |p| < 1 := abs_lt.2 ⟨by linarith [hp.1], hp.2⟩
    have hr_abs : |r| < 1 := abs_lt.2 ⟨by linarith [hr.1], hr.2⟩
    have h : |p * r| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg p, abs_nonneg r]
    linarith [le_abs_self (p * r)]
  have hpr_gt : -1 < p + r := by linarith [hp.1, hr.1]
  have hr_neg : r < 0 := by
    have h1 : r * (p*q - 1) = p + q + 1 := by linear_combination hpqr
    rcases lt_or_ge r 0 with h | h
    · exact h
    · exfalso
      have h2 : p * q < 1 := by
        have hp_abs : |p| < 1 := abs_lt.2 ⟨by linarith [hp.1], hp.2⟩
        have hq_abs : |q| < 1 := abs_lt.2 ⟨by linarith [hq.1], hq.2⟩
        have h : |p * q| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg p, abs_nonneg q]
        linarith [le_abs_self (p * q)]
      have h3 : r * (p*q - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h (by linarith)
      have h4 : 0 < p + q + 1 := by linarith [hp.1, hq.1]
      linarith
  -- the denominators
  have hpr_ne : p - r ≠ 0 := sub_ne_zero.2 (Ne.symm hrp)
  have hdpr_ne : 1 - p*r ≠ 0 := by
    have h : 0 < 1 - p*r := by linarith [hpr_lt]
    linarith
  have hden_ne : (1 - p*r) * (p - r) ≠ 0 := mul_ne_zero hdpr_ne hpr_ne
  have hden2_pos : 0 < ((1 - p*r) * (p - r))^2 := by
    rw [← sq_abs]
    exact pow_pos (abs_pos.2 hden_ne) 2
  -- the two power identities
  have hEA : (1 + Submission.Obl.p6coaxal__circles.b2u p q r + q) * ((1-p*r)*(p-r))
      = (1+r+r^2)*(1+2*p)*(1-p) := by
    have hb2x_ne : Submission.Obl.p6coaxal__circles.b2x p r ≠ 0 := by
      rw [Submission.Obl.p6coaxal__circles.b2x, div_ne_zero_iff]; exact ⟨hpr_ne, hdpr_ne⟩
    have h1 : Submission.Obl.p6coaxal__circles.b2u p q r * Submission.Obl.p6coaxal__circles.b2x p r
        = (1+q)*Submission.Obl.p6coaxal__circles.b2y p r - q -
          (Submission.Obl.p6coaxal__circles.b2x p r^2 - Submission.Obl.p6coaxal__circles.b2x p r * Submission.Obl.p6coaxal__circles.b2y p r + Submission.Obl.p6coaxal__circles.b2y p r^2) := by
      rw [Submission.Obl.p6coaxal__circles.b2u]
      exact div_mul_cancel₀ _ hb2x_ne
    have e1 : Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r) = p - r := by
      rw [Submission.Obl.p6coaxal__circles.b2x]; exact div_mul_cancel₀ _ hdpr_ne
    have e2 : Submission.Obl.p6coaxal__circles.b2y p r * (1-p*r) = -(r*(1-p)) := by
      rw [Submission.Obl.p6coaxal__circles.b2y]; exact div_mul_cancel₀ _ hdpr_ne
    have hA' : ((1+q)*Submission.Obl.p6coaxal__circles.b2y p r - q - (Submission.Obl.p6coaxal__circles.b2x p r^2 - Submission.Obl.p6coaxal__circles.b2x p r * Submission.Obl.p6coaxal__circles.b2y p r + Submission.Obl.p6coaxal__circles.b2y p r^2)) * (1-p*r)^2
        = (1+q)*(-(r*(1-p)))*(1-p*r) - q*(1-p*r)^2 - ((p-r)^2 - (p-r)*(-(r*(1-p))) + (-(r*(1-p)))^2) := by
      have key : ((1+q)*Submission.Obl.p6coaxal__circles.b2y p r - q - (Submission.Obl.p6coaxal__circles.b2x p r^2 - Submission.Obl.p6coaxal__circles.b2x p r * Submission.Obl.p6coaxal__circles.b2y p r + Submission.Obl.p6coaxal__circles.b2y p r^2)) * (1-p*r)^2
          = (1+q)*((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))*(1-p*r) - q*((1-p*r)*(1-p*r))
            - (((Submission.Obl.p6coaxal__circles.b2x p r)*(1-p*r))*((Submission.Obl.p6coaxal__circles.b2x p r)*(1-p*r)) - ((Submission.Obl.p6coaxal__circles.b2x p r)*(1-p*r))*((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))
                + ((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))*((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))) := by ring
      rw [key, e1, e2]
      ring
    have h2 : (1-p*r)*(p-r) = Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r)^2 := by
      rw [show Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r)^2 = (Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r)) * (1-p*r) from by ring, e1]
      ring
    have hb2u_mul : Submission.Obl.p6coaxal__circles.b2u p q r * ((1-p*r)*(p-r))
        = (1+q)*(-(r*(1-p)))*(1-p*r) - q*(1-p*r)^2 - ((p-r)^2 - (p-r)*(-(r*(1-p))) + (-(r*(1-p)))^2) := by
      rw [h2, ← mul_assoc, h1, hA']
    calc (1 + Submission.Obl.p6coaxal__circles.b2u p q r + q) * ((1-p*r)*(p-r))
        = (1+q)*((1-p*r)*(p-r)) + Submission.Obl.p6coaxal__circles.b2u p q r * ((1-p*r)*(p-r)) := by ring
      _ = (1+q)*(1-p*r)*(p-r) +
          ((1+q)*(-(r*(1-p)))*(1-p*r) - q*(1-p*r)^2 - ((p-r)^2 - (p-r)*(-(r*(1-p))) + (-(r*(1-p)))^2)) := by
          rw [hb2u_mul]; ring
      _ = (1+r+r^2)*(1+2*p)*(1-p) := by
          linear_combination (1 + 2*r - p - 2*p*r) * hpqr
  have hEA1 : (p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q) * ((1-p*r)*(p-r))
      = r*(1+p+r)*(1-p)*(1+p+p^2) := by
    have hb2x_ne : Submission.Obl.p6coaxal__circles.b2x p r ≠ 0 := by
      rw [Submission.Obl.p6coaxal__circles.b2x, div_ne_zero_iff]; exact ⟨hpr_ne, hdpr_ne⟩
    have h1 : Submission.Obl.p6coaxal__circles.b2u p q r * Submission.Obl.p6coaxal__circles.b2x p r
        = (1+q)*Submission.Obl.p6coaxal__circles.b2y p r - q -
          (Submission.Obl.p6coaxal__circles.b2x p r^2 - Submission.Obl.p6coaxal__circles.b2x p r * Submission.Obl.p6coaxal__circles.b2y p r + Submission.Obl.p6coaxal__circles.b2y p r^2) := by
      rw [Submission.Obl.p6coaxal__circles.b2u]
      exact div_mul_cancel₀ _ hb2x_ne
    have e1 : Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r) = p - r := by
      rw [Submission.Obl.p6coaxal__circles.b2x]; exact div_mul_cancel₀ _ hdpr_ne
    have e2 : Submission.Obl.p6coaxal__circles.b2y p r * (1-p*r) = -(r*(1-p)) := by
      rw [Submission.Obl.p6coaxal__circles.b2y]; exact div_mul_cancel₀ _ hdpr_ne
    have hA' : ((1+q)*Submission.Obl.p6coaxal__circles.b2y p r - q - (Submission.Obl.p6coaxal__circles.b2x p r^2 - Submission.Obl.p6coaxal__circles.b2x p r * Submission.Obl.p6coaxal__circles.b2y p r + Submission.Obl.p6coaxal__circles.b2y p r^2)) * (1-p*r)^2
        = (1+q)*(-(r*(1-p)))*(1-p*r) - q*(1-p*r)^2 - ((p-r)^2 - (p-r)*(-(r*(1-p))) + (-(r*(1-p)))^2) := by
      have key : ((1+q)*Submission.Obl.p6coaxal__circles.b2y p r - q - (Submission.Obl.p6coaxal__circles.b2x p r^2 - Submission.Obl.p6coaxal__circles.b2x p r * Submission.Obl.p6coaxal__circles.b2y p r + Submission.Obl.p6coaxal__circles.b2y p r^2)) * (1-p*r)^2
          = (1+q)*((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))*(1-p*r) - q*((1-p*r)*(1-p*r))
            - (((Submission.Obl.p6coaxal__circles.b2x p r)*(1-p*r))*((Submission.Obl.p6coaxal__circles.b2x p r)*(1-p*r)) - ((Submission.Obl.p6coaxal__circles.b2x p r)*(1-p*r))*((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))
                + ((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))*((Submission.Obl.p6coaxal__circles.b2y p r)*(1-p*r))) := by ring
      rw [key, e1, e2]
      ring
    have h2 : (1-p*r)*(p-r) = Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r)^2 := by
      rw [show Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r)^2 = (Submission.Obl.p6coaxal__circles.b2x p r * (1-p*r)) * (1-p*r) from by ring, e1]
      ring
    have hb2u_mul : Submission.Obl.p6coaxal__circles.b2u p q r * ((1-p*r)*(p-r))
        = (1+q)*(-(r*(1-p)))*(1-p*r) - q*(1-p*r)^2 - ((p-r)^2 - (p-r)*(-(r*(1-p))) + (-(r*(1-p)))^2) := by
      rw [h2, ← mul_assoc, h1, hA']
    calc (p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q) * ((1-p*r)*(p-r))
        = (p^2+q)*((1-p*r)*(p-r)) + p * (Submission.Obl.p6coaxal__circles.b2u p q r * ((1-p*r)*(p-r))) := by ring
      _ = (p^2+q)*(1-p*r)*(p-r) +
          p*((1+q)*(-(r*(1-p)))*(1-p*r) - q*(1-p*r)^2 - ((p-r)^2 - (p-r)*(-(r*(1-p))) + (-(r*(1-p)))^2)) := by
          rw [hb2u_mul]; ring
      _ = r*(1+p+r)*(1-p)*(1+p+p^2) := by
          linear_combination (r*(1+p-2*p^2)) * hpqr
  -- the product of the two power values is negative
  have hprodN : ((1+r+r^2)*(1+2*p)*(1-p)) * (r*(1+p+r)*(1-p)*(1+p+p^2)) < 0 := by
    have h1 : 0 < 1 + r + r^2 := by nlinarith [sq_nonneg (r + 1/2)]
    have h2 : 0 < 1 + 2*p := by linarith [hp.1]
    have h3 : 0 < 1 - p := by linarith [hp.2]
    have h5 : 0 < 1 + p + r := by linarith [hp.1, hr.1]
    have h6 : 0 < 1 + p + p^2 := by nlinarith [sq_nonneg (p + 1/2)]
    have hposall : 0 < (1+r+r^2)*(1+2*p)*(1-p)*(1+p+r)*(1-p)*(1+p+p^2) :=
      mul_pos (mul_pos (mul_pos (mul_pos (mul_pos h1 h2) h3) h5) h3) h6
    calc ((1+r+r^2)*(1+2*p)*(1-p)) * (r*(1+p+r)*(1-p)*(1+p+p^2))
        = ((1+r+r^2)*(1+2*p)*(1-p)*(1+p+r)*(1-p)*(1+p+p^2)) * r := by ring
      _ < 0 := mul_neg_of_pos_of_neg hposall hr_neg
  have hmain : (1 + Submission.Obl.p6coaxal__circles.b2u p q r + q) *
      (p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q) < 0 := by
    have hkey : (1 + Submission.Obl.p6coaxal__circles.b2u p q r + q) *
        (p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q) * ((1-p*r)*(p-r))^2
        = ((1+r+r^2)*(1+2*p)*(1-p)) * (r*(1+p+r)*(1-p)*(1+p+p^2)) := by
      rw [← hEA, ← hEA1]; ring
    rcases lt_or_ge ((1 + Submission.Obl.p6coaxal__circles.b2u p q r + q) *
        (p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q)) 0 with h | h
    · exact h
    · exfalso
      have hle : 0 ≤ ((1 + Submission.Obl.p6coaxal__circles.b2u p q r + q) *
        (p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q)) * ((1-p*r)*(p-r))^2 :=
        mul_nonneg h (le_of_lt hden2_pos)
      linarith [hkey, hprodN]
    -- ### the model configuration in ℂ
  have eA' : (⇑f ∘ ![A, A₁, A₂]) = ![f A, f A₁, f A₂] := by
    funext i; fin_cases i <;> rfl
  have eB' : (⇑f ∘ ![B, B₁, B₂]) = ![f B, f B₁, f B₂] := by
    funext i; fin_cases i <;> rfl
  have hAcomp : AffineIndependent ℝ (⇑f ∘ ![A, A₁, A₂]) := hAi.map' f hinj
  have hBcomp : AffineIndependent ℝ (⇑f ∘ ![B, B₁, B₂]) := hBi.map' f hinj
  have hfB' : f B = Submission.Obl.p6coaxal__circles.ω := hfB
  have hfC' : f C = Submission.Obl.p6coaxal__circles.ω ^ 2 := hfC
  have hA'' : AffineIndependent ℝ ![1, (p : ℂ),
      ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω] := by
    have e : (⇑f ∘ ![A, A₁, A₂]) = ![1, (p : ℂ),
        ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω] := by
      funext i; fin_cases i <;> simp [hfA, hfA₁, hfA₂, Submission.Obl.p6coaxal__circles.ω,
        Submission.Obl.p6coaxal__circles.a2x, Submission.Obl.p6coaxal__circles.a2y]
    exact e ▸ hAcomp
  have hB'' : AffineIndependent ℝ ![Submission.Obl.p6coaxal__circles.ω, (q : ℂ) * Submission.Obl.p6coaxal__circles.ω,
      ((Submission.Obl.p6coaxal__circles.b2x p r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.b2y p r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω] := by
    have e : (⇑f ∘ ![B, B₁, B₂]) = ![Submission.Obl.p6coaxal__circles.ω, (q : ℂ) * Submission.Obl.p6coaxal__circles.ω,
        ((Submission.Obl.p6coaxal__circles.b2x p r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.b2y p r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω] := by
      funext i; fin_cases i <;> simp [hfB', hfB₁, hfB₂, Submission.Obl.p6coaxal__circles.ω,
        Submission.Obl.p6coaxal__circles.b2x, Submission.Obl.p6coaxal__circles.b2y]
    exact e ▸ hBcomp
  have hA' : AffineIndependent ℝ ![f A, f A₁, f A₂] := eA' ▸ hAcomp
  have hB' : AffineIndependent ℝ ![f B, f B₁, f B₂] := eB' ▸ hBcomp
  have hsimpA : (⟨![f A, f A₁, f A₂], hA'⟩ : Triangle ℝ ℂ) =
      (⟨![1, (p : ℂ),
      ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hA''⟩ : Triangle ℝ ℂ) := by
    ext i; fin_cases i <;> simp [hfA, hfA₁, hfA₂, Submission.Obl.p6coaxal__circles.a2x,
      Submission.Obl.p6coaxal__circles.a2y, Submission.Obl.p6coaxal__circles.ω]
  have hsimpB : (⟨![f B, f B₁, f B₂], hB'⟩ : Triangle ℝ ℂ) =
      (⟨![Submission.Obl.p6coaxal__circles.ω, (q : ℂ) * Submission.Obl.p6coaxal__circles.ω,
      ((Submission.Obl.p6coaxal__circles.b2x p r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.b2y p r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hB''⟩ : Triangle ℝ ℂ) := by
    ext i; fin_cases i <;> simp [hfB', hfB₁, hfB₂, Submission.Obl.p6coaxal__circles.b2x,
      Submission.Obl.p6coaxal__circles.b2y, Submission.Obl.p6coaxal__circles.ω]
  have hA' : AffineIndependent ℝ ![f A, f A₁, f A₂] := eA' ▸ hAcomp
  have hB' : AffineIndependent ℝ ![f B, f B₁, f B₂] := eB' ▸ hBcomp
  have hsimpA : (⟨![f A, f A₁, f A₂], hA'⟩ : Triangle ℝ ℂ) =
      (⟨![1, (p : ℂ),
      ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hA''⟩ : Triangle ℝ ℂ) := by
    ext i; fin_cases i <;> simp [hfA, hfA₁, hfA₂, Submission.Obl.p6coaxal__circles.a2x,
      Submission.Obl.p6coaxal__circles.a2y, Submission.Obl.p6coaxal__circles.ω]
  have hsimpB : (⟨![f B, f B₁, f B₂], hB'⟩ : Triangle ℝ ℂ) =
      (⟨![Submission.Obl.p6coaxal__circles.ω, (q : ℂ) * Submission.Obl.p6coaxal__circles.ω,
      ((Submission.Obl.p6coaxal__circles.b2x p r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.b2y p r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hB''⟩ : Triangle ℝ ℂ) := by
    ext i; fin_cases i <;> simp [hfB', hfB₁, hfB₂, Submission.Obl.p6coaxal__circles.b2x,
      Submission.Obl.p6coaxal__circles.b2y, Submission.Obl.p6coaxal__circles.ω]
  have hA' : AffineIndependent ℝ ![f A, f A₁, f A₂] := eA' ▸ hAcomp
  have hB' : AffineIndependent ℝ ![f B, f B₁, f B₂] := eB' ▸ hBcomp
  have hsimpA : (⟨![f A, f A₁, f A₂], hA'⟩ : Triangle ℝ ℂ) =
      (⟨![1, (p : ℂ),
      ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hA''⟩ : Triangle ℝ ℂ) := by
    ext i; fin_cases i <;> simp [hfA, hfA₁, hfA₂, Submission.Obl.p6coaxal__circles.a2x,
      Submission.Obl.p6coaxal__circles.a2y, Submission.Obl.p6coaxal__circles.ω]
  have hsimpB : (⟨![f B, f B₁, f B₂], hB'⟩ : Triangle ℝ ℂ) =
      (⟨![Submission.Obl.p6coaxal__circles.ω, (q : ℂ) * Submission.Obl.p6coaxal__circles.ω,
      ((Submission.Obl.p6coaxal__circles.b2x p r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.b2y p r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hB''⟩ : Triangle ℝ ℂ) := by
    ext i; fin_cases i <;> simp [hfB', hfB₁, hfB₂, Submission.Obl.p6coaxal__circles.b2x,
      Submission.Obl.p6coaxal__circles.b2y, Submission.Obl.p6coaxal__circles.ω]
  have hb2x_ne : Submission.Obl.p6coaxal__circles.b2x p r ≠ 0 := by
    rw [Submission.Obl.p6coaxal__circles.b2x, div_ne_zero_iff]; exact ⟨hpr_ne, hdpr_ne⟩
  have hR : 0 ≤ Complex.normSq (Submission.Obl.p6coaxal__circles.center (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q))) - q := by
    have h0 : Submission.Obl.p6coaxal__circles.quad Submission.Obl.p6coaxal__circles.ω
        (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)) q = 0 :=
      Submission.Obl.p6coaxal__circles.quad_ω p q r
    have h := Submission.Obl.p6coaxal__circles.quad_eq_normSq_sub Submission.Obl.p6coaxal__circles.ω
      (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)) q
    rw [h0] at h
    have h2 : Complex.normSq (Submission.Obl.p6coaxal__circles.ω -
        Submission.Obl.p6coaxal__circles.center (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)))
        = Complex.normSq (Submission.Obl.p6coaxal__circles.center (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q))) - q := by
      linarith
    rw [← h2]
    exact Complex.normSq_nonneg _
  set SB : Sphere ℂ := ⟨Submission.Obl.p6coaxal__circles.center (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)),
    Real.sqrt (Complex.normSq (Submission.Obl.p6coaxal__circles.center (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q))) - q)⟩ with hSBdef
  have hpowSB : ∀ z : ℂ, SB.power z = Submission.Obl.p6coaxal__circles.quad z
      (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)) q := by
    intro z
    rw [hSBdef, Sphere.power, Submission.Obl.p6coaxal__circles.quad_eq_normSq_sub, dist_eq_norm,
      Complex.sq_norm, Real.sq_sqrt hR]
  have hsignSB : SB.power (1 : ℂ) * SB.power ((p : ℝ) : ℂ) < 0 := by
    rw [hpowSB, hpowSB]
    have e1 : Submission.Obl.p6coaxal__circles.quad (1 : ℂ)
        (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)) q
        = 1 + Submission.Obl.p6coaxal__circles.b2u p q r + q := by
      simp only [Submission.Obl.p6coaxal__circles.quad, Submission.Obl.p6coaxal__circles.Q,
        Submission.Obl.p6coaxal__circles.cx, Submission.Obl.p6coaxal__circles.cy]
      norm_num
    have e2 : Submission.Obl.p6coaxal__circles.quad ((p : ℝ) : ℂ)
        (Submission.Obl.p6coaxal__circles.b2u p q r) (-(1+q)) q
        = p^2 + Submission.Obl.p6coaxal__circles.b2u p q r * p + q := by
      simp only [Submission.Obl.p6coaxal__circles.quad, Submission.Obl.p6coaxal__circles.Q,
        Submission.Obl.p6coaxal__circles.cx, Submission.Obl.p6coaxal__circles.cy]
      norm_num
    rw [e1, e2]
    exact hmain
  have hSB_eq : SB = (⟨![Submission.Obl.p6coaxal__circles.ω, (q : ℂ) * Submission.Obl.p6coaxal__circles.ω,
      ((Submission.Obl.p6coaxal__circles.b2x p r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.b2y p r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hB''⟩ : Triangle ℝ ℂ).circumsphere := by
    refine (Affine.Simplex.circumsphere_unique_dist_eq _).2 SB ⟨?_, ?_⟩
    · rw [Affine.Simplex.affineSpan_eq_top _ (by rw [Complex.finrank_real_complex])]
      simp
    · rintro x ⟨i, rfl⟩
      fin_cases i
      · exact (Submission.Obl.p6coaxal__circles.mem_sphere_iff_quad hR Submission.Obl.p6coaxal__circles.ω).2 (Submission.Obl.p6coaxal__circles.quad_ω p q r)
      · exact (Submission.Obl.p6coaxal__circles.mem_sphere_iff_quad hR ((q : ℂ) * Submission.Obl.p6coaxal__circles.ω)).2 (Submission.Obl.p6coaxal__circles.quad_qω p q r)
      · exact (Submission.Obl.p6coaxal__circles.mem_sphere_iff_quad hR _).2 (Submission.Obl.p6coaxal__circles.quad_B2 p q r hb2x_ne)
  have hmem1 : (1 : ℂ) ∈ (⟨![1, (p : ℂ),
      ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hA''⟩ : Triangle ℝ ℂ).circumsphere :=
    Affine.Simplex.mem_circumsphere _ 0
  have hmem2 : ((p : ℝ) : ℂ) ∈ (⟨![1, (p : ℂ),
      ((Submission.Obl.p6coaxal__circles.a2x q r : ℝ) : ℂ) + ((Submission.Obl.p6coaxal__circles.a2y q r : ℝ) : ℂ) * Submission.Obl.p6coaxal__circles.ω], hA''⟩ : Triangle ℝ ℂ).circumsphere :=
    Affine.Simplex.mem_circumsphere _ 1
  have hne1p : (1 : ℂ) ≠ ((p : ℝ) : ℂ) := by
    intro h
    have hp1 : p = 1 := by exact_mod_cast h.symm
    linarith [hp.2]
  haveI hfactC : Fact (Module.finrank ℝ ℂ = 2) := ⟨Complex.finrank_real_complex⟩
  obtain ⟨X', Y', hXY', hX'A, hX'B, hY'A, hY'B⟩ :=
    Submission.Obl.p6__two_points.exists_two_points_of_power_signs _ SB hmem1 hmem2 hne1p (Real.sqrt_nonneg _) hsignSB
  have hsurj : Function.Surjective f := by
    have hlin_inj : Function.Injective f.linear := by
      intro u v huv
      have h := Submission.Obl.p6coaxal__transfer.norm_linear_eq_mul f c hc hf (u - v)
      rw [map_sub, huv, sub_self, norm_zero] at h
      have hzero : ‖u - v‖ = 0 := by
        rcases mul_eq_zero.mp h.symm with hc' | h'
        · exact absurd hc' (ne_of_gt hc)
        · exact h'
      exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
    haveI : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
    have hfr : Module.finrank ℝ V = Module.finrank ℝ ℂ := by
      have hv2 : Module.finrank ℝ V = 2 := Fact.out
      rw [hv2, Complex.finrank_real_complex]
    have hlin_surj : Function.Surjective f.linear :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).1 hlin_inj
    intro z
    obtain ⟨v, hv⟩ := hlin_surj (z - f A)
    refine ⟨v +ᵥ A, ?_⟩
    rw [AffineMap.map_vadd, hv]
    simp [vsub_eq_sub]
  obtain ⟨X, hX⟩ := hsurj X'
  obtain ⟨Y, hY⟩ := hsurj Y'
  refine ⟨X, Y, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hXY'
    rw [← hX, ← hY, h]
  · refine ((Submission.p6coaxal.transfer f c hc hf).2 A A₁ A₂ hAi hA' X).mpr ?_
    rw [hX, hsimpA]
    exact hX'A
  · refine ((Submission.p6coaxal.transfer f c hc hf).2 B B₁ B₂ hBi hB' X).mpr ?_
    rw [hX, hsimpB, ← hSB_eq]
    exact hX'B
  · refine ((Submission.p6coaxal.transfer f c hc hf).2 A A₁ A₂ hAi hA' Y).mpr ?_
    rw [hY, hsimpA]
    exact hY'A
  · refine ((Submission.p6coaxal.transfer f c hc hf).2 B B₁ B₂ hBi hB' Y).mpr ?_
    rw [hY, hsimpB, ← hSB_eq]
    exact hY'B
