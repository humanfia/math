import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.HamiltonAlgebra
import Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay.CompactComparison

open Set Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Quantitative Hamilton gradient estimate. The scalar/tensor evolution and the
maximum property of their diffusion terms are explicit geometric inputs. -/
theorem hamilton_gradient_power
    (S U G H N lS lU lG P : ℝ → X → ℝ) {T C B p a b A d : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C) (hp : 0 ≤ p) (hp2 : p < 2)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hlarge : a + 6 * b ≤ A) (hd : 0 < d)
    (hcS : ContinuousOn (fun q : ℝ × X => S q.1 q.2) (Ico 0 T ×ˢ univ))
    (hcU : ContinuousOn (fun q : ℝ × X => U q.1 q.2) (Ico 0 T ×ˢ univ))
    (hcG : ContinuousOn (fun q : ℝ × X => G q.1 q.2) (Ico 0 T ×ˢ univ))
    (hS : ∀ t ∈ Ico 0 T, ∀ x, 1 ≤ S t x)
    (hU : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ U t x)
    (hH : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ H t x)
    (hNlow : ∀ t ∈ Ico 0 T, ∀ x, d * S t x ^ 2 ≤ N t x)
    (hNup : ∀ t ∈ Ico 0 T, ∀ x, N t x ≤ S t x ^ 2)
    (hbianchi : ∀ t ∈ Ico 0 T, ∀ x, G t x ≤ b * H t x)
    (hprod : ∀ t ∈ Ico 0 T, ∀ x, P t x ^ 2 ≤ 16 * G t x * U t x * H t x)
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x, U t x ≤ B * S t x ^ p)
    (hevolution : ∀ t ∈ Ioo 0 T, ∀ x, ∃ dS dU dG : ℝ,
      HasDerivAt (fun s => S s x) dS t ∧
      HasDerivAt (fun s => U s x) dU t ∧
      HasDerivAt (fun s => G s x) dG t ∧
      dS - lS t x = 2 * N t x ∧
      dU - lU t x ≤ C * S t x * U t x - 2 * H t x ∧
      dG - lG t x ≤ a * S t x * H t x)
    (hdiffusion : ∀ K η : ℝ, 0 ≤ K → 0 < η → η ≤ 1 →
      ∀ t ∈ Ioo 0 T, ∀ x,
      (∀ y, G t y + A * (S t y + K) * U t y - η * S t y ^ 3 ≤
        G t x + A * (S t x + K) * U t x - η * S t x ^ 3) →
      lG t x + A * ((S t x + K) * lU t x + U t x * lS t x + P t x) -
        η * (3 * S t x ^ 2 * lS t x + 6 * S t x * G t x) ≤ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ t ∈ Ico 0 T, ∀ x,
      G t x ≤ D * S t x ^ (3 - 3 * (2 - p) / 4) := by
  let Ω : Set (ℝ × X) := Ico 0 T ×ˢ univ
  let SS : Ω → ℝ := fun q => S q.1.1 q.1.2
  let UU : Ω → ℝ := fun q => U q.1.1 q.1.2
  have hSS : ∀ q : Ω, 1 ≤ SS q := fun q => hS _ q.2.1 _
  have hUU : ∀ q : Ω, 0 ≤ UU q := fun q => hU _ q.2.1 _
  have hpin : ∀ q : Ω, UU q ≤ B * SS q ^ p := fun q => hpinch _ q.2.1 _
  obtain ⟨K, hK, hshift⟩ := hamilton_shift_of_power SS UU hp hp2 hb
    (fun q => le_trans zero_le_one (hSS q)) hpin
  obtain ⟨D, hD, hreact⟩ := hamilton_reaction_bound_of_power SS UU
    (L := A * (C + 2)) (a := 6 * d) (by positivity) hK (by positivity)
    hp hp2 hSS hUU hpin
  let r : ℝ := (p + 2) / (2 - p)
  have hr : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have hbase : Continuous (fun x => G 0 x + A * (S 0 x + K) * U 0 x) := by
    have hcont : ContinuousOn (fun q : ℝ × X => G q.1 q.2 + A * (S q.1 q.2 + K) * U q.1 q.2) Ω :=
      hcG.add ((continuousOn_const.mul (hcS.add continuousOn_const)).mul hcU)
    have h := hcont.comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := (univ : Set X)))
      (fun x _ => show ((0 : ℝ), x) ∈ Ω from ⟨⟨le_rfl, hT⟩, mem_univ _⟩)
    exact continuousOn_univ.mp h
  obtain ⟨A₀, hA₀⟩ := isCompact_univ.bddAbove_image hbase.continuousOn
  have hinit : ∀ x, G 0 x + A * (S 0 x + K) * U 0 x ≤ A₀ :=
    fun x => hA₀ ⟨x, mem_univ _, rfl⟩
  let B₀ : ℝ := max 0 A₀ + D * T
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hparameter : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ q : Ω,
      G q.1.1 q.1.2 ≤ ε * SS q ^ (3 : ℕ) + B₀ * ε ^ (-r) := by
    intro ε hε hε1 q
    obtain ⟨⟨t, x⟩, htx⟩ := q
    have ht := htx.1
    let F : ℝ → X → ℝ := fun s y => G s y + A * (S s y + K) * U s y - ε * S s y ^ 3
    have hcF : ContinuousOn (fun q : ℝ × X => F q.1 q.2) Ω :=
      (hcG.add ((continuousOn_const.mul (hcS.add continuousOn_const)).mul hcU)).sub
        (continuousOn_const.mul (hcS.pow 3))
    have hsub : Icc 0 t ×ˢ (univ : Set X) ⊆ Ω := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨⟨hs.1, hs.2.trans_lt ht.2⟩, hy⟩
    have hF : F t x ≤ A₀ + D * ε ^ (-r) * t := by
      have h := compact_linear_upper F ht.1 (hcF.mono hsub)
        (c := -(D * ε ^ (-r))) (A := A₀) ?_ ?_ x
      · simpa only [neg_mul, sub_zero, sub_neg_eq_add] using h
      · intro s hs y hmax
        have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt ht.2⟩
        have hsT' : s ∈ Ico 0 T := ⟨hs.1.le, hsT.2⟩
        obtain ⟨dS, dU, dG, hdS, hdU, hdG, heS, heU, heG⟩ := hevolution s hsT y
        refine ⟨dG + A * ((S s y + K) * dU + U s y * dS) - ε * (3 * S s y ^ 2 * dS), ?_, ?_⟩
        · have hder : HasDerivAt (fun z => F z y)
              (dG + A * ((S s y + K) * dU + U s y * dS) - ε * (3 * S s y ^ 2 * dS)) s := by
            convert (hdG.add (((hdS.add_const K).mul hdU).const_mul A)).sub
              ((hdS.pow 3).const_mul ε) using 1 <;>
              first | (ext z; dsimp [F]; ring) | (dsimp [F]; ring)
          exact hder.hasDerivWithinAt
        · have he := hamilton_pointwise_evolution (hS := le_trans zero_le_one (hS s hsT' y))
            (hU s hsT' y) (hH s hsT' y) hK hb hA hlarge hε.le hε1
            (hNlow s hsT' y) (hNup s hsT' y) (hbianchi s hsT' y)
            (hshift ⟨(s, y), ⟨hsT', mem_univ _⟩⟩) (hprod s hsT' y) heS heU heG
          have hdiff := hdiffusion K ε hK hε hε1 s hsT y hmax
          have hR := hreact ε hε ⟨(s, y), ⟨hsT', mem_univ _⟩⟩
          have hrw : -(p + 2) / (2 - p) = -r := by dsimp [r]; ring
          rw [hrw] at hR
          dsimp [SS, UU] at hR
          simp only [neg_neg]
          nlinarith
      · intro y
        have hyS : 0 ≤ S 0 y := le_trans zero_le_one (hS 0 ⟨le_rfl, hT⟩ y)
        dsimp [F]
        exact (sub_le_self _ (by positivity)).trans (hinit y)
    have hgood : 0 ≤ A * (S t x + K) * U t x := by
      have := hS t ht x
      have := hU t ht x
      positivity
    have hpone : 1 ≤ ε ^ (-r) := by
      have h := Real.rpow_le_rpow_of_exponent_ge hε hε1 (show -r ≤ 0 by linarith)
      simpa only [Real.rpow_zero] using h
    have hconst := mul_le_mul_of_nonneg_left hpone (le_max_left (0 : ℝ) A₀)
    have htime := mul_le_mul_of_nonneg_left ht.2.le (show 0 ≤ D * ε ^ (-r) by positivity)
    dsimp [SS, F, B₀] at *
    nlinarith [le_max_right (0 : ℝ) A₀]
  have hopt := subcubic_of_parameter_bound SS (fun q : Ω => G q.1.1 q.1.2) hB₀ hr hSS hparameter
  refine ⟨1 + B₀, by linarith, ?_⟩
  intro t ht x
  have h := hopt ⟨(t, x), ⟨ht, mem_univ _⟩⟩
  have hexp : 3 - 3 / (r + 1) = 3 - 3 * (2 - p) / 4 := by
    dsimp [r]
    have : 2 - p ≠ 0 := by linarith
    field_simp
    <;> ring
  rw [hexp] at h
  exact h

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
