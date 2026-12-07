import Submission.Obl.br3_heavy_bits_actual_slope_cover.Interfaces
import Submission.Obl.br3_heavy_bits_actual_slope_cover.ProfileCover
import Submission.Obl.br3_heavy_bits_actual_slope_cover.Canonical

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ABCEnergy

/-- Positive powers at a positive coarse width cross any threshold above the initial root. -/
theorem exists_canonical_depth {δ Q : ℝ} (hδ : 0 < δ) {m : ℕ}
    (hm : 0 < m) (hδQ : δ < Q) :
    ∃ l : ℕ, Q ≤ δ * (2 : ℝ) ^ (m * l) ∧
      δ * (2 : ℝ) ^ (m * (l - 1)) < Q := by
  have hbase : (1 : ℝ) < 2 ^ m := one_lt_pow₀ (by norm_num) (by omega)
  have hex : ∃ l : ℕ, Q ≤ δ * (2 : ℝ) ^ (m * l) := by
    obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (Q / δ) hbase
    refine ⟨l, ?_⟩
    rw [pow_mul]
    simpa only [mul_comm] using ((div_lt_iff₀ hδ).mp hl).le
  let l := Nat.find hex
  have hl : Q ≤ δ * (2 : ℝ) ^ (m * l) := Nat.find_spec hex
  have hlpos : 0 < l := by
    by_contra h
    have hz : l = 0 := by omega
    simp only [hz, mul_zero, pow_zero, mul_one] at hl
    linarith
  refine ⟨l, hl, ?_⟩
  apply lt_of_not_ge
  exact Nat.find_min hex (show l - 1 < l by omega)

/-- At resolutions below one, increasing the Frostman loss weakens the bound. -/
theorem frostman_weaken {δ h h' s : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hhh' : h ≤ h') (A : Finset ℝ)
    (hF : ∀ z t : ℝ, δ ≤ t → t ≤ 1 →
      ((A.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^s*A.card) :
    ∀ z t : ℝ, δ ≤ t → t ≤ 1 →
      ((A.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h')*t^s*A.card := by
  intro z t hδt ht1
  apply (hF z t hδt ht1).trans
  have hp : δ^(-h) ≤ δ^(-h') :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hhh')
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (hδ.le.trans hδt) _))
    (Nat.cast_nonneg A.card)

/-- Assembly from independent physical heavy-bit and actual-direction prefix preparations. -/
theorem assemble (hMann : SharpMann) (heavy : HeavyPrefixes)
    (direction : DirectionPrefixes) : ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a-b < g → g ≤ 1 → ∃ β ε η h : ℝ, 0 < β ∧ 0 < ε ∧ 0 < η ∧ η ≤ 1 ∧ 0 < h ∧ ∃ K R : ℕ, 0 < K ∧ 0 < R ∧ ∀ r : ℕ, R ≤ r → ∀ m : ℕ, 0 < m → ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ < min D 1 → ∀ B C : Finset ℝ, B.Nonempty → C.Nonempty → (∀ U ∈ ({B, C} : Finset (Finset ℝ)), (∀ x ∈ U, x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x ∈ U, ∀ y ∈ U, x ≠ y → δ ≤ |x-y|)) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((B.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^b*B.card) → (∀ z t : ℝ, δ ≤ t → t ≤ 1 → ((C.filter (fun y => |y-z| ≤ t)).card : ℝ) ≤ δ^(-h)*t^g*C.card) → ∃ c₀ ∈ C, ∃ c : Fin K → ℝ, (∀ i, c i ∈ C) ∧ ∀ l : ℕ, 10*((K : ℝ)+1) ≤ δ*(2 : ℝ)^(m*l) → δ*(2 : ℝ)^(m*(l-1)) < 10*((K : ℝ)+1) → ∃ (W : Finset ℕ) (p : Fin K → ℕ), W ⊆ Finset.range (m*l) ∧ (∀ k ∈ W, (2 : ℝ)^(β*(r : ℝ)) * ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤ ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) ∧ (∀ i, η*(δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p i+1) ≤ |c i-c₀| ∧ |c i-c₀| ≤ (δ*(2 : ℝ)^(m*l))/(2 : ℝ)^(p i)) ∧ (a+ε)*(m*l) < ((Finset.univ.biUnion (fun i : Fin K => (W.image (fun k => k+p i)) ∩ Finset.range (m*l))).card : ℝ) := by
  classical
  intro a b g hb hba ha habg hg1
  have hg : 0 < g := by linarith
  have hb1 : b ≤ 1 := by linarith
  obtain ⟨β, hβ, hβsmall⟩ := exists_between
    (show (0 : ℝ) < min b (b+g-a) by exact lt_min hb (by linarith))
  have hβb : β < b := hβsmall.trans_le (min_le_left _ _)
  have hβgap : β < b+g-a := hβsmall.trans_le (min_le_right _ _)
  have hα : 0 < b-β := sub_pos.mpr hβb
  have hgap : a < min 1 ((b-β)+g) := lt_min ha (by linarith)
  obtain ⟨ε, e, hε, he, K, R, N, hK, hR, hN, hcover⟩ :=
    exists_prefix_profile_cover_constants hMann a (b-β) g hα hg hgap
  obtain ⟨hB, hhB, heavyB⟩ := heavy b β e hb hb1 hβ he
  obtain ⟨η, hC, hη, hη1, hhC, directionC⟩ := direction g e hg hg1 he
  let h := min hB hC
  have hh : 0 < h := lt_min hhB hhC
  refine ⟨β, ε, η, h, hβ, hε, hη, hη1, hh, K, R, hK, hR, ?_⟩
  intro r hr m hm
  have hrpos : 0 < r := hR.trans_le hr
  let Q₀ : ℝ := 10*((K : ℝ)+1)
  let Q : ℝ := Q₀*(2 : ℝ)^m
  have hQ₀ : 1 ≤ Q₀ := by dsimp only [Q₀]; nlinarith [show (0 : ℝ) ≤ (K : ℝ) from Nat.cast_nonneg K]
  have hQ : 1 ≤ Q := by
    have hpow : (1 : ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    dsimp only [Q]
    nlinarith
  obtain ⟨DB, hDB, heavyB⟩ := heavyB Q hQ r hrpos
  obtain ⟨DC, hDC, directionC⟩ := directionC Q hQ
  let D := min DB (min DC (1/(2 : ℝ)^N))
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D, hD, ?_⟩
  intro δ hδ hδD B C hBne hCne hsets hFB hFC
  have hδ1 : δ < 1 := hδD.trans_le (min_le_right _ _)
  have hδD' : δ < D := hδD.trans_le (min_le_left _ _)
  have hδDB : δ < min DB 1 := lt_min
    (hδD'.trans_le (min_le_left _ _)) hδ1
  have hδDC : δ < min DC 1 := lt_min
    (hδD'.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hδ1
  have hδN : δ < 1/(2 : ℝ)^N :=
    hδD'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hBbox : ∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1 :=
    (hsets B (by simp)).1
  have hCbox : ∀ x ∈ C, x ∈ Set.Icc (0 : ℝ) 1 :=
    (hsets C (by simp)).1
  have hFB' := frostman_weaken hδ hδ1.le (min_le_left hB hC) B hFB
  have hFC' := frostman_weaken hδ hδ1.le (min_le_right hB hC) C hFC
  obtain ⟨l₀, hl₀, hl₀prev⟩ := exists_canonical_depth hδ hm (show δ < Q₀ by linarith)
  have hroot : 1 ≤ δ*(2 : ℝ)^(m*l₀) := hQ₀.trans hl₀
  have hrootQ : δ*(2 : ℝ)^(m*l₀) ≤ Q :=
    (canonical_root_upper hδ1 hQ₀ m l₀ hl₀ hl₀prev).le
  have hnN : N ≤ m*l₀ := (inverse_depth_large hδ (m*l₀) N hδN hroot).le
  obtain ⟨H, hH, hHheavy, hHprefix⟩ :=
    heavyB δ hδ hδDB (m*l₀) hroot hrootQ B hBne hBbox hFB'
  obtain ⟨c₀, hc₀, P, hP, hPrange, hPprefix, hpartners⟩ :=
    directionC δ hδ hδDC (m*l₀) hroot hrootQ C hCne hCbox hFC'
  obtain ⟨p, hp, hcard⟩ := hcover r (m*l₀) hr hnN H P hH hP
    (fun p hp => (Finset.mem_range.mp (hPrange hp)).le)
    (by simpa only [positivePrefix, blockBits] using hHprefix)
    (by simpa only [positivePrefix] using hPprefix)
  choose c hc hdist using fun i : Fin K => hpartners (p i) (hp i)
  refine ⟨c₀, hc₀, c, hc, ?_⟩
  intro l hl hlprev
  have hleq := canonical_depth_unique hδ m l l₀ hl hlprev hl₀ hl₀prev
  subst l
  refine ⟨blockBits r H, p, ?_, ?_, hdist, ?_⟩
  · intro k hk
    obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
    have hjr := Finset.mem_range.mp (hH hj)
    have hkhi := (Finset.mem_Ico.mp hk).2
    have hle : r*(j+1) ≤ m*l₀ :=
      (Nat.mul_le_mul_left r (by omega : j+1 ≤ (m*l₀)/r)).trans (Nat.mul_div_le _ _)
    exact Finset.mem_range.mpr (hkhi.trans_le hle)
  · exact hHheavy
  · simpa only [Nat.cast_mul] using hcard

end Submission.Obl.br3_heavy_bits_actual_slope_cover
