import Submission.Obl.br3_regular_dilate_tree_spread.Interfaces
import Submission.Obl.br3_regular_dilate_tree_spread.Marginals
import Submission.Obl.br3_regular_dilate_tree_spread.Counting

namespace Submission.Obl.br3_regular_dilate_tree_spread

open scoped BigOperators

/-- Marginal averaging and finite counting assemble the two independent inputs. -/
theorem assemble (scaleCover : ScaleCoverInput) (affineCapture : AffineCaptureInput) : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ σ h : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < h ∧ ∃ K R : ℕ, 0 < K ∧ 0 < R ∧ ∀ r : ℕ, R ≤ r → ∃ m₀ : ℕ, ∀ m : ℕ, 0 < m → m₀ ≤ m → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ B C : Finset ℝ, B.Nonempty → C.Nonempty → (∀ U ∈ ({B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B, (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*x⌋)).card = (B.filter (fun z => ⌊(2 : ℝ)^(r*k)*z⌋ = ⌊(2 : ℝ)^(r*k)*y⌋)).card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((B.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^b*B.card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((C.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^g*C.card) → ∃ c₀ ∈ C, ∃ c : Fin K → ℝ, (∀ i, c i ∈ C) ∧ ∀ ν : ℤ → ℝ, (∀ z : ℤ, ν z = ((Finset.univ.filter (fun y : Fin K → ↥B => (∑ i : Fin K, ⌊(c i-c₀)*(y i : ℝ)/δ⌋) = z)).card : ℝ) / (B.card : ℝ)^K) → ∀ l : ℕ, 10*((K : ℝ)+1) ≤ δ*(2 : ℝ)^(m*l) → δ*(2 : ℝ)^(m*(l-1)) < 10*((K : ℝ)+1) → ∀ T : Finset ℤ, ∀ s : ℤ, ∀ J : Finset ℕ, J ⊆ Finset.range l → (2 : ℝ)^((1-σ)*m*J.card) ≤ δ^(-a) → (∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ, (((T.filter (fun y => (y+s) / (2 : ℤ) ^ (m*(l-j)) = z)).image (fun y => (y+s) / (2 : ℤ) ^ (m*(l-(j+1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ*m)) → (∑ z ∈ T, ν z) < (2 : ℝ)^(-σ*(m*l)) := by
  classical
  intro a b g hb hba ha hgap hg
  obtain ⟨β, ε, η, h, hβ, hε, hη, hη1, hh, K, R, hK, hR, hcover⟩ :=
    scaleCover a b g hb hba ha hgap hg
  have ha0 : 0 < a := hb.trans_le hba
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have he : 0 < ε/(4*(K : ℝ)) := div_pos hε (by positivity)
  obtain ⟨τ, hτ, hτ1, hcapture⟩ :=
    affineCapture β η (ε/(4*(K : ℝ))) hβ hη hη1 he
  obtain ⟨σ, hσ, hσ1, hστ, hmargin⟩ := choose_sigma ha0 hε hτ hτ1
  refine ⟨σ, h, hσ, hσ1, hh, K, R, hK, hR, ?_⟩
  intro r hr
  have hr0 : 0 < r := hR.trans_le hr
  obtain ⟨m₀, hm₀⟩ := hcapture r hr0
  refine ⟨m₀, ?_⟩
  intro m hm hmm₀
  obtain ⟨l₀, hl₀, hcaptureM⟩ := hm₀ m hm hmm₀
  obtain ⟨D₀, hD₀, hcoverD⟩ := hcover r hr m hm
  let D : ℝ := min D₀ (1/(2 : ℝ)^(m*l₀))
  have hD : 0 < D := lt_min hD₀ (by positivity)
  refine ⟨D, hD, ?_⟩
  intro δ hδ hδD B C hB hC hgeom hreg hBF hCF
  have hδD₀ : δ < min D₀ 1 := lt_min
    ((hδD.trans_le (min_le_left _ _)).trans_le (min_le_left _ _))
    (hδD.trans_le (min_le_right _ _))
  have hδsmall : δ < 1/(2 : ℝ)^(m*l₀) :=
    (hδD.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  obtain ⟨c₀, hc₀, c, hc, hbits⟩ := hcoverD δ hδ hδD₀ B C hB hC hgeom hBF hCF
  refine ⟨c₀, hc₀, c, hc, ?_⟩
  intro ν hν l hl hlprev T s J hJ hsize hatom
  have hscale : 1 ≤ δ*(2 : ℝ)^(m*l) := by
    have hconst : (1 : ℝ) ≤ 10*((K : ℝ)+1) := by
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
      linarith
    exact hconst.trans hl
  have hdepth : l₀ ≤ l := depth_lower_bound hδ hδsmall hscale
  have hl0 : 0 < l := hl₀.trans_le hdepth
  have hnpos : (0 : ℝ) < (m*l : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hm hl0)
  obtain ⟨W, p, hW, hheavy, hp, hlarge⟩ := hbits l hl hlprev
  by_contra hsmall
  have hmass : (2 : ℝ)^(-σ*(m*l)) ≤ ∑ z ∈ T, ν z := le_of_not_gt hsmall
  have hBbox : ∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1 :=
    (hgeom B (by simp)).1
  have hmiss (i : Fin K) :
      ((((W.image (fun k => k+p i)) ∩ Finset.range (m*l)) \
        (J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1))))).card : ℝ) ≤
          (ε/(4*(K : ℝ)))*(m*l) := by
    obtain ⟨t, ht⟩ := exists_translate_of_sum_law B hB
      (fun i y => ⌊(c i-c₀)*y/δ⌋) ν hν T i ((2 : ℝ)^(-σ*(m*l))) hmass
    exact hcaptureM σ hσ hστ l hdepth δ hδ B hB hBbox hreg
      W hW hheavy (p i) (c i-c₀) (hp i).1 (hp i).2 T s J hJ hatom t ht
  have hupper := union_card_le_full_add
    (fun i : Fin K => (W.image (fun k => k+p i)) ∩ Finset.range (m*l))
    (J.biUnion (fun j => Finset.Ico (m*j) (m*(j+1))))
    ((ε/(4*(K : ℝ)))*(m*l)) hmiss
  have hfull := full_bits_card_le m J
  have hlevels := level_budget ha0.le hδ hscale hsize
  have hsave : (K : ℝ)*((ε/(4*(K : ℝ)))*(m*l)) = (ε/4)*(m*l) := by
    field_simp
  rw [hsave] at hupper
  have hlevelBound : (m : ℝ)*J.card ≤ (a+ε/2)*(m*l) := by
    have hmul : (1-σ)*((m : ℝ)*J.card) ≤
        (1-σ)*((a+ε/2)*(m*l)) := by
      have hw := mul_le_mul_of_nonneg_right hmargin.le hnpos.le
      push_cast at hw
      nlinarith only [hlevels, hw]
    exact (mul_le_mul_iff_right₀ (by linarith : 0 < 1-σ)).mp hmul
  push_cast at hnpos hlarge hupper hlevels hlevelBound
  nlinarith only [hlarge, hupper, hfull, hlevelBound, mul_pos hε hnpos]


end Submission.Obl.br3_regular_dilate_tree_spread
