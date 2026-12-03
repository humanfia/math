-- Adapted from this tree, o005, branch x0114, commit 32fccdccc43250452e958faf49984435e4ec4412, Submission/Obl/br3_ren_wang/GeneralAffineGain.lean.
-- Original source attributions are retained below.
import Submission.Obl.br3_rw_epsilon_gain.GeneralCaseA
import Submission.Obl.br3_rw_epsilon_gain.GeneralPointPreparation
import Submission.Lib.BR3AffineGain.Affine.FiniteBush
import Submission.Lib.BR3AffineGain.Affine.EpsilonRanges
import Submission.Lib.BR3AffineGain.Affine.EpsilonConclusion

namespace Submission.Obl.br3_rw_epsilon_gain.GeneralAffine

open Submission.Lib.BR3Incidence
open Submission.Lib.BR3AffineGain.Affine.NormalChart
open Submission.Lib.BR3AffineGain.Furstenberg.Bush.wz_furstenberg_katz_tao_half
open scoped Classical

/-- A separated point net and its prepared directions turn a small global
sample into the exact failed configuration excluded by the bush theorem. -/
theorem NormalDirectionData.sample_lower_of_failure {ρ κ s θ M e η : ℝ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (b : NormalDirectionData ρ κ s M P T) (hρ : 0 < ρ)
    (hc : Configuration ρ η s θ M P T)
    (hfail : ∀ Q : Finset Plane, ∀ Ds : Finset (Plane × Plane),
      Submission.Obl.br3_rw_epsilon_gain.GeneralBush.Data (4 * ρ) s θ e κ Q Ds → False)
    {Q : Finset Plane} (hQP : Q ⊆ P) (hQ : Q.Nonempty)
    (hQsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 4 * ρ ≤ dist x y)
    (hQmass : (4 * ρ) ^ (κ - θ) ≤ (Q.card : ℝ))
    (hQcount : ∀ (z : Plane) (R : ℝ), 4 * ρ ≤ R →
      ((Q.filter (fun x => dist x z ≤ R)).card : ℝ) ≤
        (4 * ρ) ^ (-κ) * (R / (4 * ρ)) ^ θ) :
    (4 * ρ) ^ (-(2 * s) - e) ≤ (b.sample.card : ℝ) := by
  classical
  let V (x : Q) := b.directions ⟨x, hQP x.property⟩
  let Ds := pairs Q V
  have hbush (x : Q) : bushOf Ds x = V x := by
    ext v
    constructor
    · intro hv
      obtain ⟨hx, hv⟩ := mem_pairs.mp (mem_bushOf.mp hv)
      exact hv
    · intro hv
      exact mem_bushOf.mpr (mem_pairs.mpr ⟨x.property, hv⟩)
  by_contra hbad
  have hsmall : (b.sample.card : ℝ) < (4 * ρ) ^ (-(2 * s) - e) := lt_of_not_ge hbad
  apply hfail Q Ds
  refine { r_pos := by positivity
           P_ne := hQ
           P_norm := ?_
           P_sep := hQsep
           P_card := hQmass
           P_kt := hQcount
           D_mem := ?_
           D_card := ?_
           D_sep := ?_
           D_kt := ?_
           few_lines := ?_ }
  · intro x hx
    have hh : ‖x‖ ≤ |x 0| + |x 1| := by simpa using plane_dist_le x 0
    exact hh.trans (by linarith [(hc.point_bound x (hQP hx)).1, (hc.point_bound x (hQP hx)).2])
  · intro q hq
    obtain ⟨hqQ, hqv⟩ := mem_pairs.mp hq
    exact ⟨hqQ, b.unit ⟨q.1, hQP hqQ⟩ q.2 hqv⟩
  · intro x hx
    rw [hbush ⟨x, hx⟩]
    exact b.mass ⟨x, hQP hx⟩
  · intro x u v hu hv hne
    obtain ⟨hx, hu⟩ := mem_pairs.mp hu
    obtain ⟨hx', hv⟩ := mem_pairs.mp hv
    exact b.separated ⟨x, hQP hx⟩ u hu v hv hne
  · intro x hx u _ R hR
    rw [hbush ⟨x, hx⟩]
    exact b.count ⟨x, hQP hx⟩ u R hR
  · intro J hJD hJsep
    have hex : ∀ q ∈ J, ∃ l ∈ b.sample,
        q.2 = normal (l 0) ∧ |residual q.1 l| ≤ ρ := by
      intro q hq
      obtain ⟨hqQ, hqe⟩ := mem_pairs.mp (hJD hq)
      obtain ⟨l, hl, he⟩ := b.represented ⟨q.1, hQP hqQ⟩ q.2 hqe
      exact ⟨l, (Finset.mem_inter.mp hl).1, he,
        hc.incident q.1 (hQP hqQ) l (Finset.mem_inter.mp hl).2⟩
    let L (q : Plane × Plane) : Plane := if hq : q ∈ J then (hex q hq).choose else 0
    have hL (q : Plane × Plane) (hq : q ∈ J) :
        L q ∈ b.sample ∧ q.2 = normal (L q 0) ∧ |residual q.1 (L q)| ≤ ρ := by
      simpa only [L, dite_eq_left hq] using (hex q hq).choose_spec
    have hcard : J.card ≤ b.sample.card := card_le_line_union (by linarith : 2 * ρ < 4 * ρ)
      L (fun q hq => (hL q hq).1) (fun q hq => (hL q hq).2.1)
        (fun q hq => (hL q hq).2.2) hJsep
    exact (Nat.cast_le.mpr hcard).trans_lt hsmall

/-- Arbitrary point-dimensional unit-normal gain gives proportional-mass
incidence gain, using independent actual point and direction preparations. -/
theorem dimension_gain_of_failure {s θ : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hf : Submission.Obl.br3_rw_epsilon_gain.GeneralBush.FailureImpossible s θ) :
    ∃ e : ℝ, 0 < e ∧ DimensionGain s θ e := by
  classical
  obtain ⟨e, κ, R₀, he, hκ, hR₀, hfail⟩ := hf
  obtain ⟨DN, hDN, hnormal⟩ := prepare_normal_directions hs hs1 hκ
  obtain ⟨DP, hDP, hpoint⟩ := prepare_point_net hθ hθ1 hκ
  let c := (4 : ℝ) ^ (-(2 * s) - e) / 4
  refine ⟨e, he, κ / 256, min DN (min DP (R₀ / 4)), c, by positivity,
    lt_min hDN (lt_min hDP (by positivity)), by dsimp [c]; positivity, ?_⟩
  intro ρ hρ hsmall M P T hc
  by_cases hM : M ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by dsimp [c]; positivity) hM).trans (Nat.cast_nonneg _)
  have hMpos : 0 < M := lt_of_not_ge hM
  have hρN : ρ < DN := hsmall.trans_le (min_le_left _ _)
  have hρP : ρ < DP := hsmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρR : ρ < R₀ / 4 := hsmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨b⟩ := hnormal ρ (κ / 256) θ M hρ hρN (by positivity) (by linarith) hθ.le hMpos P T hc
  obtain ⟨Q, hQP, hQ, hQsep, hQmass, hQcount⟩ := hpoint ρ (κ / 256) hρ hρP
    (by positivity) (by linarith) P hc.nonempty hc.point_bound hc.point_sep hc.point_nc
  have hlow := b.sample_lower_of_failure hρ hc
    (hfail (4 * ρ) (by positivity) (by linarith)) hQP hQ hQsep hQmass hQcount
  let A := M * ρ ^ s / 4
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hinv : A * (4 * ρ ^ (-s) / M) = 1 := by
    have hid : ρ ^ s * ρ ^ (-s) = 1 := by
      rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
    calc
      _ = ρ ^ s * ρ ^ (-s) := by dsimp [A]; field_simp
      _ = 1 := hid
  have hid : ρ ^ s * ρ ^ (-(2 * s) - e) = ρ ^ (-s - e) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  calc
    c * ρ ^ (-s - e) * M = A * (4 * ρ) ^ (-(2 * s) - e) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le, ← hid]
      dsimp [c, A]
      ring
    _ ≤ A * (b.sample.card : ℝ) := mul_le_mul_of_nonneg_left hlow hA
    _ ≤ A * ((4 * ρ ^ (-s) / M) * (P.biUnion T).card) :=
      mul_le_mul_of_nonneg_left b.sample_card hA
    _ = ((P.biUnion T).card : ℝ) := by rw [← mul_assoc, hinv, one_mul]

/-- A fixed positive incidence gain at every `0<s<theta<=1`. -/
theorem dimension_gain {s θ : ℝ} (hs : 0 < s) (hsθ : s < θ) (hθ : θ ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ DimensionGain s θ e :=
  dimension_gain_of_failure hs (hsθ.trans_le hθ).le (hs.trans hsθ) hθ
    (Submission.Obl.br3_rw_epsilon_gain.GeneralBush.failure_impossible hs hsθ hθ)

/-- The exact fixed positive epsilon improvement in the regularly branching
middle range, with the original natural fiber population retained. -/
theorem epsilon_gain : ∀ s d : ℝ, 0 < s → s < 1 → s < d → d ≤ 2 - s → ∃ e η ρ₀ c : ℝ, 0 < e ∧ 0 < η ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card) → ∀ (m : ℕ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), 0 < m → (∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-s - e) * m ≤ ((P.biUnion T).card : ℝ) := by
  intro s d hs hs1 hsd _
  have hgain : ∃ e : ℝ, 0 < e ∧ DimensionGain s d e := by
    by_cases hd : d ≤ 1
    · exact dimension_gain hs hsd hd
    · exact Submission.Lib.BR3AffineGain.Affine.NormalChart.dimension_gain_ge_one hs hs1 (le_of_not_ge hd)
  obtain ⟨e, he, η, ρ₀, c, hη, hρ₀, hc, hest⟩ := hgain
  refine ⟨e, η, ρ₀, c, he, hη, hρ₀, hc, ?_⟩
  intro ρ hρ hsmall P hP hb hsep hNC m T _ hT
  apply hest ρ hρ hsmall (m : ℝ) P T
  refine ⟨hP, hb, hsep, hNC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [(hT x hx).1]
  · intro x hx
    rw [(hT x hx).1]
    nlinarith only [Nat.cast_nonneg (α := ℝ) m]
  · exact fun x hx => (hT x hx).2.1
  · exact fun x hx => (hT x hx).2.2.1
  · exact fun x hx => (hT x hx).2.2.2.1
  · exact fun x hx => (hT x hx).2.2.2.2

end Submission.Obl.br3_rw_epsilon_gain.GeneralAffine
