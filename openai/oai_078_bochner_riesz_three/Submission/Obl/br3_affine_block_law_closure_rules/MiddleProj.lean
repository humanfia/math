import Submission.Obl.br3_affine_block_law_closure_rules.ProjectionTest
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleClass

/-!
# Uniform projection tests and Frostman bounds from depth profiles

Written by session x0840 for o211 (Mathlib and this tree's own code only).

* `proj_uniform`: PROJ with one loss exponent for all point dimensions in
  `[ε₃, 2]`, paying `ε₃` in the conclusion (a finite grid of dimensions).
* `frostman_of_profile`: window bounds at the depths `j/J` between `jlo` and
  `jd`, with the profile `ρ^(γ j/J)`, give a Frostman bound of dimension `x+γ`
  at all radii between `ρ^(jd/J)` and one.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

/-- The exponent of PROJ. -/
noncomputable def projExp (d s : ℝ) : ℝ := min 1 (min d ((d + s) / 2))

theorem projExp_sub_le {d d' s e : ℝ} (hd : d' ≤ d) (hgap : d - d' ≤ e) :
    projExp d s - e ≤ projExp d' s := by
  unfold projExp
  rcases le_total 1 (min d' ((d' + s) / 2)) with h1 | h1
  · rw [min_eq_left h1]
    have : min 1 (min d ((d + s) / 2)) ≤ 1 := min_le_left _ _
    have he : 0 ≤ e := le_trans (by linarith) hgap
    linarith
  · rw [min_eq_right h1]
    rcases le_total d' ((d' + s) / 2) with h2 | h2
    · rw [min_eq_left h2]
      have : min 1 (min d ((d + s) / 2)) ≤ d := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    · rw [min_eq_right h2]
      have : min 1 (min d ((d + s) / 2)) ≤ (d + s) / 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith

/-- PROJ with one loss exponent `η₀` and one threshold `ρ₀` for all point
dimensions `d ∈ [ε₃, 2]`, at the cost `ε₃` in the exponent. -/
def UniformProj (η₀ ρ₀ ε₃ α s : ℝ) : Prop :=
  ∀ d : ℝ, ε₃ ≤ d → d ≤ 2 → ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      ∀ (Pt : Type) (Lb : Type) [Fintype Pt] [Fintype Lb]
        (ν x y : Pt → ℝ) (lam a : Lb → ℝ) (G : Pt → Lb → Prop)
        [∀ P θ, Decidable (G P θ)] (M : ℕ),
      (∀ P, 0 ≤ ν P) → ∑ P, ν P = 1 → (∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1) →
      (∀ θ, 0 ≤ lam θ) → ∑ θ, lam θ = 1 → (∀ θ, |a θ| ≤ 1) →
      (∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P ≤
          ρ ^ (-η₀) * r ^ d) →
      (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ θ ∈ univ.filter (fun θ => |a θ - t| ≤ r), lam θ ≤ ρ ^ (-η₀) * r ^ s) →
      ρ ^ η₀ ≤ ∑ P, ∑ θ, (if G P θ then ν P * lam θ else 0) →
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ P, G P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ) →
      ρ ^ (-projExp d s + ε₃ + α) ≤ (M : ℝ)

/-- PROJ with a single loss exponent on a compact range of point dimensions. -/
theorem proj_uniform (H : ProjectionHypothesis) {s α ε₃ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hα : 0 < α) (hε₃ : 0 < ε₃) :
    ∃ η₀ ρ₀ : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ UniformProj η₀ ρ₀ ε₃ α s := by
  classical
  set N₃ := ⌊2 / ε₃⌋₊ with hN₃
  have hgrid : ∀ i : Fin N₃, ∃ η ρ₁ : ℝ, 0 < η ∧ 0 < ρ₁ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₁ →
      ∀ (Pt : Type) (Lb : Type) [Fintype Pt] [Fintype Lb]
        (ν x y : Pt → ℝ) (lam a : Lb → ℝ) (G : Pt → Lb → Prop)
        [∀ P θ, Decidable (G P θ)] (M : ℕ),
      (∀ P, 0 ≤ ν P) → ∑ P, ν P = 1 → (∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1) →
      (∀ θ, 0 ≤ lam θ) → ∑ θ, lam θ = 1 → (∀ θ, |a θ| ≤ 1) →
      (∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P ≤
          ρ ^ (-η) * r ^ (((i : ℕ) + 1 : ℝ) * ε₃)) →
      (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        ∑ θ ∈ univ.filter (fun θ => |a θ - t| ≤ r), lam θ ≤ ρ ^ (-η) * r ^ s) →
      ρ ^ η ≤ ∑ P, ∑ θ, (if G P θ then ν P * lam θ else 0) →
      (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ P, G P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ) →
      ρ ^ (-(min 1 (min (((i : ℕ) + 1 : ℝ) * ε₃) (((((i : ℕ) + 1 : ℝ) * ε₃) + s) / 2))) + α) ≤
        (M : ℝ) := by
    intro i
    have hi : ((i : ℕ) + 1 : ℝ) * ε₃ ≤ 2 := by
      have h1 : (i : ℕ) + 1 ≤ N₃ := i.isLt
      have h2 : ((N₃ : ℕ) : ℝ) ≤ 2 / ε₃ := Nat.floor_le (by positivity)
      have h3 : ((i : ℕ) + 1 : ℝ) ≤ 2 / ε₃ := le_trans (by exact_mod_cast h1) h2
      calc ((i : ℕ) + 1 : ℝ) * ε₃ ≤ 2 / ε₃ * ε₃ := mul_le_mul_of_nonneg_right h3 hε₃.le
        _ = 2 := div_mul_cancel₀ _ hε₃.ne'
    exact projection_finite_types.{0, 0} H (by positivity) hi hs hs1 hα
  choose η ρ₁ hη hρ₁ hP using hgrid
  let η₀ : ℝ := ((univ : Finset (Fin N₃)).image η ∪ {1}).min' (by simp)
  let ρ₀ : ℝ := ((univ : Finset (Fin N₃)).image ρ₁ ∪ {1}).min' (by simp)
  have hη₀ : 0 < η₀ := by
    have := min'_mem ((univ : Finset (Fin N₃)).image η ∪ {1}) (by simp)
    rcases mem_union.mp this with h | h
    · obtain ⟨i, -, hi⟩ := mem_image.mp h
      change 0 < ((univ : Finset (Fin N₃)).image η ∪ {1}).min' _
      rw [← hi]; exact hη i
    · rw [mem_singleton] at h
      change 0 < ((univ : Finset (Fin N₃)).image η ∪ {1}).min' _
      rw [h]; exact one_pos
  have hρ₀ : 0 < ρ₀ := by
    have := min'_mem ((univ : Finset (Fin N₃)).image ρ₁ ∪ {1}) (by simp)
    rcases mem_union.mp this with h | h
    · obtain ⟨i, -, hi⟩ := mem_image.mp h
      change 0 < ((univ : Finset (Fin N₃)).image ρ₁ ∪ {1}).min' _
      rw [← hi]; exact hρ₁ i
    · rw [mem_singleton] at h
      change 0 < ((univ : Finset (Fin N₃)).image ρ₁ ∪ {1}).min' _
      rw [h]; exact one_pos
  have hη₀le : ∀ i, η₀ ≤ η i := fun i =>
    min'_le _ _ (mem_union_left _ (mem_image_of_mem η (mem_univ i)))
  have hρ₀le : ∀ i, ρ₀ ≤ ρ₁ i := fun i =>
    min'_le _ _ (mem_union_left _ (mem_image_of_mem ρ₁ (mem_univ i)))
  have hρ₀1 : ρ₀ ≤ 1 := min'_le _ _ (mem_union_right _ (mem_singleton_self 1))
  refine ⟨η₀, ρ₀, hη₀, hρ₀, ?_⟩
  intro d hd hd2 ρ hρ hρρ₀ Pt Lb _ _ ν x y lam a G _ M hν hν1 hxy hlam hlam1 ha hfx hfa hmass hcov
  have hρ1 : ρ < 1 := hρρ₀.trans_le hρ₀1
  -- the grid point below `d`
  set n := ⌊d / ε₃⌋₊ with hn
  have hn1 : 1 ≤ n := by
    rw [hn, Nat.one_le_floor_iff]; rw [le_div_iff₀ hε₃]; linarith
  have hnN : n ≤ N₃ := Nat.floor_le_floor (div_le_div_of_nonneg_right hd2 hε₃.le)
  set i : Fin N₃ := ⟨n - 1, by omega⟩ with hi
  have hival : ((i : ℕ) + 1 : ℝ) = n := by
    simp only [hi]; push_cast [Nat.cast_sub hn1]; ring
  have hgle : ((i : ℕ) + 1 : ℝ) * ε₃ ≤ d := by
    rw [hival]
    have := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ d) hε₃.le)
    rw [← hn] at this
    calc (n : ℝ) * ε₃ ≤ d / ε₃ * ε₃ := mul_le_mul_of_nonneg_right this hε₃.le
      _ = d := div_mul_cancel₀ _ hε₃.ne'
  have hggap : d - ((i : ℕ) + 1 : ℝ) * ε₃ ≤ ε₃ := by
    rw [hival]
    have := Nat.lt_floor_add_one (d / ε₃)
    rw [← hn] at this
    have h2 : d / ε₃ * ε₃ < ((n : ℝ) + 1) * ε₃ := mul_lt_mul_of_pos_right this hε₃
    rw [div_mul_cancel₀ _ hε₃.ne'] at h2
    linarith
  have hmono : ρ ^ (-η₀) ≤ ρ ^ (-η i) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith [hη₀le i])
  have hlow := hP i ρ hρ (hρρ₀.trans_le (hρ₀le i)) Pt Lb ν x y lam a G M hν hν1 hxy hlam
    hlam1 ha
    (fun z₀ z₁ r hr hr1 => by
      refine (hfx z₀ z₁ r hr hr1).trans ?_
      have hr0 : 0 < r := hρ.trans_le hr
      have hpow : r ^ d ≤ r ^ (((i : ℕ) + 1 : ℝ) * ε₃) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 hgle
      exact mul_le_mul hmono hpow (Real.rpow_nonneg hr0.le _) (Real.rpow_nonneg hρ.le _))
    (fun t r hr hr1 => (hfa t r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _)))
    (le_trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (hη₀le i)) hmass) hcov
  refine le_trans ?_ hlow
  apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
  have := projExp_sub_le (s := s) hgle hggap
  unfold projExp at this
  unfold projExp
  linarith

/-- A Frostman bound from window bounds at the depths of a profile. -/
theorem frostman_of_profile {ρ x γ C₀ : ℝ} {J jlo jd : ℕ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (hJ : 0 < J) (hjlo : 1 ≤ jlo) (hjlod : jlo ≤ jd) (hjd : jd ≤ J) (hx : 0 ≤ x)
    (hγ : 0 ≤ γ) (hC₀ : 0 ≤ C₀) (F : ℝ → ℝ) (hF1 : ∀ R, F R ≤ 1)
    (hF2 : ∀ j, jlo ≤ j → j ≤ jd → ∀ R, ρ ≤ R → R ≤ dscale ρ J j →
      F R ≤ C₀ * R ^ x * dscale ρ J j ^ γ) :
    ∀ R, dscale ρ J jd ≤ R → R ≤ 1 →
      F R ≤ max (ρ ^ (-((x + γ) * ((jlo : ℝ) / J)))) (C₀ * ρ ^ (-(γ / J))) * R ^ (x + γ) := by
  classical
  intro R hR hR1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hρR : ρ ≤ R := (le_dscale hρ hρ1 hJ hjd).trans hR
  have hR0 : 0 < R := hρ.trans_le hρR
  have hpos : 0 ≤ R ^ (x + γ) := Real.rpow_nonneg hR0.le _
  by_cases hcoarse : dscale ρ J jlo < R
  · -- coarse radii: the trivial bound
    refine (hF1 R).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    have hmono : dscale ρ J jlo ^ (x + γ) ≤ R ^ (x + γ) :=
      Real.rpow_le_rpow (dscale_pos hρ J jlo).le hcoarse.le (by linarith)
    have hpow : dscale ρ J jlo ^ (x + γ) = ρ ^ ((x + γ) * ((jlo : ℝ) / J)) := by
      unfold dscale; rw [← Real.rpow_mul hρ.le]; ring_nf
    rw [hpow] at hmono
    calc (1 : ℝ) = ρ ^ (-((x + γ) * ((jlo : ℝ) / J))) * ρ ^ ((x + γ) * ((jlo : ℝ) / J)) := by
          rw [← Real.rpow_add hρ]; simp
      _ ≤ ρ ^ (-((x + γ) * ((jlo : ℝ) / J))) * R ^ (x + γ) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hρ.le _)
  · push Not at hcoarse
    -- the finest depth whose scale still contains `R`
    set S := (Icc jlo jd).filter (fun j => R ≤ dscale ρ J j) with hS
    have hSne : S.Nonempty := ⟨jlo, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hjlod⟩, hcoarse⟩⟩
    set j := S.max' hSne with hj
    have hjS : j ∈ S := max'_mem S hSne
    obtain ⟨hjI, hRj⟩ := mem_filter.mp hjS
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hjI
    have hstep : dscale ρ J j ≤ R * ρ ^ (-(1 / (J : ℝ))) := by
      have hscale : dscale ρ J (j + 1) = dscale ρ J j * ρ ^ (1 / (J : ℝ)) := by
        unfold dscale
        rw [← Real.rpow_add hρ]; push_cast; ring_nf
      have hinv : ρ ^ (1 / (J : ℝ)) * ρ ^ (-(1 / (J : ℝ))) = 1 := by
        rw [← Real.rpow_add hρ]; simp
      rcases lt_or_eq_of_le hj2 with hlt | heq
      · have hnot : j + 1 ∉ S := by
          intro hmem
          have := le_max' S (j + 1) hmem
          rw [← hj] at this; omega
        have hR' : dscale ρ J (j + 1) < R := by
          by_contra hcon
          push Not at hcon
          exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hcon⟩)
        rw [hscale] at hR'
        have hp : 0 < ρ ^ (-(1 / (J : ℝ))) := Real.rpow_pos_of_pos hρ _
        calc dscale ρ J j = dscale ρ J j * ρ ^ (1 / (J : ℝ)) * ρ ^ (-(1 / (J : ℝ))) := by
              rw [mul_assoc, hinv, mul_one]
          _ ≤ R * ρ ^ (-(1 / (J : ℝ))) := mul_le_mul_of_nonneg_right hR'.le hp.le
      · rw [heq]
        have h1 : 1 ≤ ρ ^ (-(1 / (J : ℝ))) :=
          Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by
            have : 0 ≤ 1 / (J : ℝ) := by positivity
            linarith)
        calc dscale ρ J jd ≤ R := hR
          _ = R * 1 := (mul_one R).symm
          _ ≤ R * ρ ^ (-(1 / (J : ℝ))) := mul_le_mul_of_nonneg_left h1 hR0.le
    have hF := hF2 j hj1 hj2 R hρR hRj
    refine hF.trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos)
    have hγpow : dscale ρ J j ^ γ ≤ (R * ρ ^ (-(1 / (J : ℝ)))) ^ γ :=
      Real.rpow_le_rpow (dscale_pos hρ J j).le hstep hγ
    have hsplit : (R * ρ ^ (-(1 / (J : ℝ)))) ^ γ = R ^ γ * ρ ^ (-(γ / J)) := by
      rw [Real.mul_rpow hR0.le (Real.rpow_nonneg hρ.le _), ← Real.rpow_mul hρ.le]
      ring_nf
    rw [hsplit] at hγpow
    have hxγ : R ^ (x + γ) = R ^ x * R ^ γ := Real.rpow_add hR0 x γ
    rw [hxγ]
    have hRx : 0 ≤ R ^ x := Real.rpow_nonneg hR0.le _
    calc C₀ * R ^ x * dscale ρ J j ^ γ ≤ C₀ * R ^ x * (R ^ γ * ρ ^ (-(γ / J))) :=
          mul_le_mul_of_nonneg_left hγpow (mul_nonneg hC₀ hRx)
      _ = C₀ * ρ ^ (-(γ / J)) * (R ^ x * R ^ γ) := by ring

end Submission.Obl.br3_affine_block_law_closure_rules
