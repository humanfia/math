import Mathlib.Analysis.SumIntegralComparisons
import Submission.GCDGraph
import Submission.LargePrimeCounting

open Set

open scoped BigOperators

namespace Submission.GCDGraph

noncomputable section

def terminalQualityConstant : ℝ := 2 * Real.exp 620

def gcdGraphSmallLoss : ℝ := 1 / 10 ^ (10 ^ 3000)

def firstAlternativeEdgeConstant : ℝ :=
  terminalQualityConstant * 10 ^ 50 / gcdGraphSmallLoss

def secondAlternativeEdgeConstant : ℝ :=
  4 * terminalQualityConstant * 479001600 / gcdGraphSmallLoss

def exceptionalEdgeConstant : ℝ :=
  9 / 4 + firstAlternativeEdgeConstant + secondAlternativeEdgeConstant

private lemma pseries_neg_thirtyOne_thirtieth_sum_le (s : Finset ℕ) :
    (∑ n ∈ s, (n : ℝ) ^ (-31 / 30 : ℝ)) ≤ 31 := by
  let f : ℝ → ℝ := fun x => x ^ (-31 / 30 : ℝ)
  have hsummable : Summable (fun n : ℕ => f n) := by
    simpa [f] using
      (Real.summable_nat_rpow.mpr (by norm_num : (-31 / 30 : ℝ) < -1))
  have hfinite : (∑ n ∈ s, f n) ≤ ∑' n : ℕ, f n :=
    hsummable.sum_le_tsum s fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hanti : AntitoneOn f (Set.Ici (1 : ℝ)) := by
    exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num)).mono (by grind)
  have hintegrable : MeasureTheory.IntegrableOn f (Set.Ioi (1 : ℝ)) := by
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hnonneg : ∀ x ∈ Set.Ioi (1 : ℝ), 0 ≤ f x := by
    intro x hx
    exact Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) (Set.mem_Ioi.mp hx).le) _
  have htail : (∑' n : ℕ, f (n + 1 + 1 : ℕ)) ≤ 30 := by
    calc
      (∑' n : ℕ, f (n + 1 + 1 : ℕ)) ≤ ∫ x in Set.Ioi (1 : ℝ), f x := by
        simpa using (AntitoneOn.tsum_comp_add_le_integral (f := f) 1
          (by simpa using hanti) (by simpa using hintegrable) (by simpa using hnonneg))
      _ = 30 := by
        simp only [f]
        rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
        norm_num
  have hsplit := hsummable.sum_add_tsum_nat_add 2
  have htail' : (∑' n : ℕ, f (n + 2 : ℕ)) ≤ 30 := by
    simpa [Nat.add_assoc] using htail
  have htotal : (∑' n : ℕ, f n) ≤ 31 := by
    calc
      (∑' n : ℕ, f n) = 1 + ∑' n : ℕ, f (n + 2 : ℕ) := by
        rw [← hsplit]
        norm_num [f]
      _ ≤ 1 + 30 := by linarith
      _ = 31 := by norm_num
  exact hfinite.trans htotal

private lemma tailFactor_le_exp {p : ℕ} (hp : p.Prime) :
    1 / (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 ≤
      Real.exp (20 * ((p : ℝ) ^ (-31 / 30 : ℝ))) := by
  let x : ℝ := 1 / (p : ℝ) ^ (31 / 30 : ℝ)
  have hpReal : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpPos : (0 : ℝ) < p := lt_of_lt_of_le (by norm_num) hpReal
  have hpowPos : 0 < (p : ℝ) ^ (31 / 30 : ℝ) := Real.rpow_pos_of_pos hpPos _
  have hpowGe : (p : ℝ) ≤ (p : ℝ) ^ (31 / 30 : ℝ) := by
    calc
      (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ (31 / 30 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [hpReal]) (by norm_num)
  have hxPos : 0 < x := one_div_pos.mpr hpowPos
  have hxHalf : x ≤ 1 / 2 := by
    dsimp only [x]
    exact one_div_le_one_div_of_le (by norm_num) (hpReal.trans hpowGe)
  have hsubPos : 0 < 1 - x := by linarith
  have hinv : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ hsubPos]
    nlinarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * x)
  calc
    1 / (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10 = (1 / (1 - x)) ^ 10 := by
      simp only [x, one_div, inv_pow]
    _ ≤ (1 + 2 * x) ^ 10 := pow_le_pow_left₀ (by positivity) hinv 10
    _ ≤ (Real.exp (2 * x)) ^ 10 := pow_le_pow_left₀ (by positivity) hexp 10
    _ = Real.exp (20 * ((p : ℝ) ^ (-31 / 30 : ℝ))) := by
      rw [← Real.exp_nat_mul]
      rw [show x = (p : ℝ) ^ (-31 / 30 : ℝ) by
        dsimp only [x]
        rw [show (-31 / 30 : ℝ) = -(31 / 30 : ℝ) by norm_num,
          Real.rpow_neg hpPos.le]
        simp only [one_div]]
      congr 1
      ring

private lemma tailProduct_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, 1 / (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10) ≤
      Real.exp 620 := by
  have hsum : (∑ p ∈ s, (p : ℝ) ^ (-31 / 30 : ℝ)) ≤ 31 :=
    pseries_neg_thirtyOne_thirtieth_sum_le s
  calc
    (∏ p ∈ s, 1 / (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10) ≤
        ∏ p ∈ s, Real.exp (20 * ((p : ℝ) ^ (-31 / 30 : ℝ))) := by
      apply Finset.prod_le_prod₀
      · intro p _
        positivity
      · intro p hp
        exact tailFactor_le_exp (hs p hp)
    _ = Real.exp (20 * ∑ p ∈ s, (p : ℝ) ^ (-31 / 30 : ℝ)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.mul_sum]
    _ ≤ Real.exp 620 := by
      apply Real.exp_le_exp.mpr
      nlinarith

private lemma totient_ratio_eq_primeFactors (n : ℕ) (hn : n ≠ 0) :
    (n.totient : ℝ) / n = ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hq := Nat.totient_eq_mul_prod_factors n
  have hr : (n.totient : ℝ) =
      n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    have hr := congrArg (fun x : ℚ => (x : ℝ)) hq
    simpa [one_div] using hr
  rw [hr]
  field_simp

private lemma totient_ratio_le_of_dvd {a n : ℕ}
    (ha : a ≠ 0) (hn : n ≠ 0) (han : a ∣ n) :
    (n.totient : ℝ) / n ≤ (a.totient : ℝ) / a := by
  rw [totient_ratio_eq_primeFactors n hn, totient_ratio_eq_primeFactors a ha]
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono han hn)
  · intro p hp
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    have hpReal : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    have : 1 / (p : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by simpa using hpReal)
    linarith
  · intro p hp _
    have hpPrime := (Nat.mem_primeFactors.mp hp).1
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith

private lemma paperWeight_le_psi_mul_totientRatio {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) {a n : ℕ}
    (ha : a ≠ 0) (hn : n ≠ 0) (han : a ∣ n) :
    ReducedFractions.paperWeight ε n ≤
      ReducedFractions.ψ ε n * ((a.totient : ℝ) / a) := by
  have hψNonneg : 0 ≤ ReducedFractions.ψ ε n := by
    exact mul_nonneg (Nat.cast_nonneg _) (hε n)
  calc
    ReducedFractions.paperWeight ε n =
        ReducedFractions.ψ ε n * ((n.totient : ℝ) / n) := by
      rw [ReducedFractions.paperWeight, ReducedFractions.ψ]
      field_simp
    _ ≤ ReducedFractions.ψ ε n * ((a.totient : ℝ) / a) :=
      mul_le_mul_of_nonneg_left (totient_ratio_le_of_dvd ha hn han) hψNonneg

private lemma card_le_div_of_dvd_of_le {s : Finset ℕ} {a M : ℕ}
    (ha : 0 < a) (hnonzero : ∀ n ∈ s, n ≠ 0)
    (hdvd : ∀ n ∈ s, a ∣ n) (hle : ∀ n ∈ s, n ≤ M) :
    s.card ≤ M / a := by
  let quotients := s.image fun n => n / a
  have hinjective : Set.InjOn (fun n => n / a) s := by
    intro x hx y hy hxy
    calc
      x = a * (x / a) := (Nat.mul_div_cancel' (hdvd x hx)).symm
      _ = a * (y / a) := by
        change x / a = y / a at hxy
        rw [hxy]
      _ = y := Nat.mul_div_cancel' (hdvd y hy)
  have hcard : quotients.card = s.card := Finset.card_image_iff.mpr hinjective
  have hsubset : quotients ⊆ Finset.Icc 1 (M / a) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have han : a ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (hnonzero n hn)) (hdvd n hn)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Nat.div_pos han ha)), Nat.div_le_div_right (hle n hn)⟩
  calc
    s.card = quotients.card := hcard.symm
    _ ≤ (Finset.Icc 1 (M / a)).card := Finset.card_le_card hsubset
    _ = M / a := by simp

private lemma card_rare_quotients_le {s : Finset ℕ} {a M T : ℕ}
    (ha : 0 < a) (hT : 8 ≤ T)
    (hnonzero : ∀ n ∈ s, n ≠ 0) (hdvd : ∀ n ∈ s, a ∣ n)
    (hle : ∀ n ∈ s, n ≤ M)
    (hrare : ∀ n ∈ s,
      2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (n / a)) :
    (s.card : ℝ) ≤ (M / a : ℕ) * Real.exp (-(T : ℝ)) := by
  let quotients := s.image fun n => n / a
  have hinjective : Set.InjOn (fun n => n / a) s := by
    intro x hx y hy hxy
    change x / a = y / a at hxy
    calc
      x = a * (x / a) := (Nat.mul_div_cancel' (hdvd x hx)).symm
      _ = a * (y / a) := by rw [hxy]
      _ = y := Nat.mul_div_cancel' (hdvd y hy)
  have hcard : quotients.card = s.card := Finset.card_image_iff.mpr hinjective
  have hsubset : quotients ⊆ Overlap.exceptionalCofactors T (M / a) := by
    intro q hq
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
    have han : a ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (hnonzero n hn)) (hdvd n hn)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr
      (Nat.ne_of_gt (Nat.div_pos han ha)), Nat.div_le_div_right (hle n hn)⟩,
      hrare n hn⟩
  calc
    (s.card : ℝ) = (quotients.card : ℝ) := by rw [hcard]
    _ ≤ ((Overlap.exceptionalCofactors T (M / a)).card : ℕ) := by
      exact_mod_cast Finset.card_le_card hsubset
    _ ≤ (M / a : ℕ) * Real.exp (-(T : ℝ)) :=
      Overlap.exceptionalCofactors_card_le T (M / a) hT

namespace WeightedGraph

def maxRightNeighbor (G : WeightedGraph) (v : ℕ) : ℕ :=
  let neighbors := G.right.filter fun w => (v, w) ∈ G.edges
  if h : neighbors.Nonempty then neighbors.max' h else 0

def maxLeftNeighbor (G : WeightedGraph) (w : ℕ) : ℕ :=
  let neighbors := G.left.filter fun v => (v, w) ∈ G.edges
  if h : neighbors.Nonempty then neighbors.max' h else 0

def maxRightVertex (G : WeightedGraph) : ℕ :=
  if h : G.right.Nonempty then G.right.max' h else 0

lemma maxRightNeighbor_mem (G : WeightedGraph) {v : ℕ}
    (h : (G.right.filter fun w => (v, w) ∈ G.edges).Nonempty) :
    G.maxRightNeighbor v ∈ G.right.filter fun w => (v, w) ∈ G.edges := by
  simp only [maxRightNeighbor, dif_pos h]
  exact Finset.max'_mem _ h

lemma le_maxRightNeighbor (G : WeightedGraph) {v w : ℕ}
    (hw : w ∈ G.right.filter fun w => (v, w) ∈ G.edges) :
    w ≤ G.maxRightNeighbor v := by
  have h : (G.right.filter fun w => (v, w) ∈ G.edges).Nonempty := ⟨w, hw⟩
  simp only [maxRightNeighbor, dif_pos h]
  exact Finset.le_max' _ _ hw

lemma maxLeftNeighbor_mem (G : WeightedGraph) {w : ℕ}
    (h : (G.left.filter fun v => (v, w) ∈ G.edges).Nonempty) :
    G.maxLeftNeighbor w ∈ G.left.filter fun v => (v, w) ∈ G.edges := by
  simp only [maxLeftNeighbor, dif_pos h]
  exact Finset.max'_mem _ h

lemma le_maxLeftNeighbor (G : WeightedGraph) {v w : ℕ}
    (hv : v ∈ G.left.filter fun v => (v, w) ∈ G.edges) :
    v ≤ G.maxLeftNeighbor w := by
  have h : (G.left.filter fun v => (v, w) ∈ G.edges).Nonempty := ⟨v, hv⟩
  simp only [maxLeftNeighbor, dif_pos h]
  exact Finset.le_max' _ _ hv

lemma maxRightVertex_mem (G : WeightedGraph) (h : G.right.Nonempty) :
    G.maxRightVertex ∈ G.right := by
  simp only [maxRightVertex, dif_pos h]
  exact Finset.max'_mem _ h

lemma le_maxRightVertex (G : WeightedGraph) {w : ℕ} (hw : w ∈ G.right) :
    w ≤ G.maxRightVertex := by
  have h : G.right.Nonempty := ⟨w, hw⟩
  simp only [maxRightVertex, dif_pos h]
  exact Finset.le_max' _ _ hw

def anchorLeftVertices (G : WeightedGraph) : Finset ℕ :=
  G.left.filter fun v => (v, G.maxRightVertex) ∈ G.edges

def anchorSlice (G : WeightedGraph) : WeightedGraph :=
  G.induced G.anchorLeftVertices G.right

lemma anchorSlice_edgeMass_lower (G : WeightedGraph)
    (hedge : 0 < G.edgeMass)
    (hleftDegree : ∀ v ∈ G.left,
      (9 / 10 : ℝ) * G.density * G.rightMass ≤ G.leftDegreeMass v)
    (hrightDegree : ∀ w ∈ G.right,
      (9 / 10 : ℝ) * G.density * G.leftMass ≤ G.rightDegreeMass w) :
    G.density * G.edgeMass / 2 ≤ G.anchorSlice.edgeMass := by
  have hproduct : 0 < G.leftMass * G.rightMass :=
    lt_of_lt_of_le hedge G.edgeMass_le_leftMass_mul_rightMass
  have hleftMass : 0 < G.leftMass :=
    pos_of_mul_pos_left hproduct G.rightMass_nonneg
  have hrightMass : 0 < G.rightMass :=
    pos_of_mul_pos_right hproduct G.leftMass_nonneg
  have hdensity : 0 < G.density := div_pos hedge hproduct
  have hrightNonempty : G.right.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hmassZero : G.rightMass = 0 := by simp [rightMass, hempty]
    linarith
  have hw0mem := G.maxRightVertex_mem hrightNonempty
  have hslice : G.anchorSlice.edgeMass =
      ∑ v ∈ G.anchorLeftVertices, G.weight v * G.leftDegreeMass v := by
    rw [anchorSlice, induced_left_edgeMass_eq]
    have hsubset : G.anchorLeftVertices ⊆ G.left := Finset.filter_subset _ _
    rw [Finset.inter_eq_right.mpr hsubset]
  rw [hslice]
  have hsumLower :
      (9 / 10 : ℝ) * G.density * G.rightMass *
          (∑ v ∈ G.anchorLeftVertices, G.weight v) ≤
        ∑ v ∈ G.anchorLeftVertices, G.weight v * G.leftDegreeMass v := by
    calc
      (9 / 10 : ℝ) * G.density * G.rightMass *
          (∑ v ∈ G.anchorLeftVertices, G.weight v) =
        ∑ v ∈ G.anchorLeftVertices,
          G.weight v * ((9 / 10 : ℝ) * G.density * G.rightMass) := by
            rw [show (9 / 10 : ℝ) * G.density * G.rightMass *
                (∑ v ∈ G.anchorLeftVertices, G.weight v) =
              (∑ v ∈ G.anchorLeftVertices, G.weight v) *
                ((9 / 10 : ℝ) * G.density * G.rightMass) by ring,
              Finset.sum_mul]
      _ ≤ ∑ v ∈ G.anchorLeftVertices, G.weight v * G.leftDegreeMass v := by
        apply Finset.sum_le_sum
        intro v hv
        have hvleft := (Finset.mem_filter.mp hv).1
        exact mul_le_mul_of_nonneg_left (hleftDegree v hvleft) (G.weight_nonneg v)
  have hanchorMass : (∑ v ∈ G.anchorLeftVertices, G.weight v) =
      G.rightDegreeMass G.maxRightVertex := rfl
  rw [hanchorMass] at hsumLower
  have hrightLower := hrightDegree G.maxRightVertex hw0mem
  have hcoeffNonneg : 0 ≤ (9 / 10 : ℝ) * G.density * G.rightMass := by positivity
  have hcombined :
      ((9 / 10 : ℝ) * G.density * G.rightMass) *
          ((9 / 10 : ℝ) * G.density * G.leftMass) ≤
        ∑ v ∈ G.anchorLeftVertices, G.weight v * G.leftDegreeMass v :=
    (mul_le_mul_of_nonneg_left hrightLower hcoeffNonneg).trans hsumLower
  have hedgeEq := G.density_mul_masses hproduct.ne'
  nlinarith [G.density_nonneg, G.edgeMass_nonneg, G.leftMass_nonneg,
    G.rightMass_nonneg]

lemma rightNeighbors_nonempty_of_degree (G : WeightedGraph)
    (hedge : 0 < G.edgeMass)
    (hrightDegree : ∀ w ∈ G.right,
      (9 / 10 : ℝ) * G.density * G.leftMass ≤ G.rightDegreeMass w) :
    ∀ w ∈ G.right, (G.left.filter fun v => (v, w) ∈ G.edges).Nonempty := by
  have hproduct : 0 < G.leftMass * G.rightMass :=
    lt_of_lt_of_le hedge G.edgeMass_le_leftMass_mul_rightMass
  have hleftMass : 0 < G.leftMass :=
    pos_of_mul_pos_left hproduct G.rightMass_nonneg
  have hdensity : 0 < G.density := div_pos hedge hproduct
  intro w hw
  have hdegreePos : 0 < G.rightDegreeMass w :=
    lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hdensity) hleftMass)
      (hrightDegree w hw)
  by_contra h
  have hempty := Finset.not_nonempty_iff_eq_empty.mp h
  have hdegreeZero : G.rightDegreeMass w = 0 := by
    simp [rightDegreeMass, hempty]
  linarith

lemma sum_inv_maxNeighbors_le {G : WeightedGraph} {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hleftNonzero : ∀ v ∈ G.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.right, w ≠ 0)
    (hleftDvd : ∀ v ∈ G.left, a ∣ v)
    (hrightDvd : ∀ w ∈ G.right, b ∣ w)
    (hrightNonempty : G.right.Nonempty)
    (hneighbors : ∀ w ∈ G.right,
      (G.left.filter fun v => (v, w) ∈ G.edges).Nonempty) :
    (∑ e ∈ G.edges,
      1 / ((G.maxLeftNeighbor e.2 : ℝ) * G.maxRightVertex)) ≤
        1 / ((a : ℝ) * b) := by
  have hedgeSubset : G.edges ⊆ G.left ×ˢ G.right := by
    intro e he
    exact Finset.mem_product.mpr ⟨G.edge_fst_mem e he, G.edge_snd_mem e he⟩
  have hsum : (∑ e ∈ G.edges,
      1 / ((G.maxLeftNeighbor e.2 : ℝ) * G.maxRightVertex)) =
      ∑ w ∈ G.right,
        ((G.left.filter fun v => (v, w) ∈ G.edges).card : ℝ) /
          ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) := by
    calc
      _ = ∑ e ∈ G.left ×ˢ G.right,
          if e ∈ G.edges then
            1 / ((G.maxLeftNeighbor e.2 : ℝ) * G.maxRightVertex) else 0 := by
        apply Finset.sum_subset_zero_on_sdiff hedgeSubset
        · intro e he
          have hnot := (Finset.mem_sdiff.mp he).2
          simp [hnot]
        · intro e he
          simp [he]
      _ = ∑ v ∈ G.left, ∑ w ∈ G.right,
          if (v, w) ∈ G.edges then
            1 / ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ w ∈ G.right, ∑ v ∈ G.left,
          if (v, w) ∈ G.edges then
            1 / ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) else 0 := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [hsum]
  have hw0mem := G.maxRightVertex_mem hrightNonempty
  have hw0pos : 0 < G.maxRightVertex :=
    Nat.pos_of_ne_zero (hrightNonzero _ hw0mem)
  have hrightCard : G.right.card ≤ G.maxRightVertex / b :=
    card_le_div_of_dvd_of_le hb (fun w hw => hrightNonzero w hw)
      (fun w hw => hrightDvd w hw) (fun w hw => G.le_maxRightVertex hw)
  calc
    (∑ w ∈ G.right,
        ((G.left.filter fun v => (v, w) ∈ G.edges).card : ℝ) /
          ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex)) ≤
        ∑ w ∈ G.right, 1 / ((a : ℝ) * G.maxRightVertex) := by
      apply Finset.sum_le_sum
      intro w hw
      let neighbors := G.left.filter fun v => (v, w) ∈ G.edges
      have hn := hneighbors w hw
      have hvmaxMem : G.maxLeftNeighbor w ∈ neighbors := G.maxLeftNeighbor_mem hn
      have hvmaxLeft : G.maxLeftNeighbor w ∈ G.left :=
        (Finset.mem_filter.mp hvmaxMem).1
      have hvmaxPos : 0 < G.maxLeftNeighbor w :=
        Nat.pos_of_ne_zero (hleftNonzero _ hvmaxLeft)
      have hvmaxDvd : a ∣ G.maxLeftNeighbor w := hleftDvd _ hvmaxLeft
      have hcard : neighbors.card ≤ G.maxLeftNeighbor w / a :=
        card_le_div_of_dvd_of_le ha
          (fun v hv => hleftNonzero v (Finset.mem_filter.mp hv).1)
          (fun v hv => hleftDvd v (Finset.mem_filter.mp hv).1)
          (fun v hv => G.le_maxLeftNeighbor hv)
      have hdenPos : (0 : ℝ) < G.maxLeftNeighbor w * G.maxRightVertex := by
        positivity
      calc
        (neighbors.card : ℝ) /
            ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) ≤
          (G.maxLeftNeighbor w / a : ℕ) /
            ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hdenPos.le
        _ = 1 / ((a : ℝ) * G.maxRightVertex) := by
          have hmul : (a : ℝ) * (G.maxLeftNeighbor w / a : ℕ) =
              G.maxLeftNeighbor w := by
            exact_mod_cast Nat.mul_div_cancel' hvmaxDvd
          field_simp
          simpa only [mul_comm] using hmul
    _ = (G.right.card : ℝ) * (1 / ((a : ℝ) * G.maxRightVertex)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (G.maxRightVertex / b : ℕ) *
        (1 / ((a : ℝ) * G.maxRightVertex)) := by
      gcongr
    _ = 1 / ((a : ℝ) * b) := by
      have hmul : (b : ℝ) * (G.maxRightVertex / b : ℕ) =
          G.maxRightVertex := by
        exact_mod_cast Nat.mul_div_cancel' (hrightDvd _ hw0mem)
      field_simp
      simpa only [mul_comm] using hmul

lemma sum_inv_maxNeighbors_le_of_cofactorAlternative {G : WeightedGraph}
    {a b T : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hT : 8 ≤ T)
    (hleftNonzero : ∀ v ∈ G.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.right, w ≠ 0)
    (hleftDvd : ∀ v ∈ G.left, a ∣ v)
    (hrightDvd : ∀ w ∈ G.right, b ∣ w)
    (hrightNonempty : G.right.Nonempty)
    (hneighbors : ∀ w ∈ G.right,
      (G.left.filter fun v => (v, w) ∈ G.edges).Nonempty)
    (halternative : ∀ e ∈ G.edges,
      2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (e.1 / a) ∨
        2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (e.2 / b)) :
    (∑ e ∈ G.edges,
      1 / ((G.maxLeftNeighbor e.2 : ℝ) * G.maxRightVertex)) ≤
        2 * Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by
  classical
  let leftRare : ℕ → Prop := fun v =>
    2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (v / a)
  let rightRare : ℕ → Prop := fun w =>
    2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (w / b)
  let reciprocal : ℕ × ℕ → ℝ := fun e =>
    1 / ((G.maxLeftNeighbor e.2 : ℝ) * G.maxRightVertex)
  let leftSum := ∑ e ∈ G.edges, if leftRare e.1 then reciprocal e else 0
  let rightSum := ∑ e ∈ G.edges, if rightRare e.2 then reciprocal e else 0
  have hedgeSubset : G.edges ⊆ G.left ×ˢ G.right := by
    intro e he
    exact Finset.mem_product.mpr ⟨G.edge_fst_mem e he, G.edge_snd_mem e he⟩
  have hw0mem := G.maxRightVertex_mem hrightNonempty
  have hw0pos : 0 < G.maxRightVertex :=
    Nat.pos_of_ne_zero (hrightNonzero _ hw0mem)
  have hleftSplit : (∑ e ∈ G.edges, reciprocal e) ≤ leftSum + rightSum := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e he
    rcases halternative e he with hleft | hright
    · have hleft' : leftRare e.1 := hleft
      by_cases hright' : rightRare e.2 <;> simp [hleft', hright']
      positivity
    · have hright' : rightRare e.2 := hright
      by_cases hleft' : leftRare e.1 <;> simp [hleft', hright']
      positivity
  have hleftGroup : leftSum = ∑ w ∈ G.right,
      (((G.left.filter fun v => (v, w) ∈ G.edges).filter leftRare).card : ℝ) /
        ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) := by
    dsimp only [leftSum]
    calc
      _ = ∑ e ∈ G.left ×ˢ G.right,
          if e ∈ G.edges then
            (if leftRare e.1 then reciprocal e else 0) else 0 := by
        apply Finset.sum_subset_zero_on_sdiff hedgeSubset
        · intro e he
          have hnot := (Finset.mem_sdiff.mp he).2
          simp [hnot]
        · intro e he
          simp [he]
      _ = ∑ v ∈ G.left, ∑ w ∈ G.right,
          if (v, w) ∈ G.edges then
            (if leftRare v then reciprocal (v, w) else 0) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ w ∈ G.right, ∑ v ∈ G.left,
          if (v, w) ∈ G.edges then
            (if leftRare v then reciprocal (v, w) else 0) else 0 := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, reciprocal]
        ring
  have hleftBound : leftSum ≤
      Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by
    rw [hleftGroup]
    calc
      (∑ w ∈ G.right,
          (((G.left.filter fun v => (v, w) ∈ G.edges).filter leftRare).card : ℝ) /
            ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex)) ≤
          ∑ w ∈ G.right,
            Real.exp (-(T : ℝ)) / ((a : ℝ) * G.maxRightVertex) := by
        apply Finset.sum_le_sum
        intro w hw
        let neighbors := G.left.filter fun v => (v, w) ∈ G.edges
        let rareNeighbors := neighbors.filter leftRare
        have hn := hneighbors w hw
        have hvmaxMem : G.maxLeftNeighbor w ∈ neighbors := G.maxLeftNeighbor_mem hn
        have hvmaxLeft : G.maxLeftNeighbor w ∈ G.left :=
          (Finset.mem_filter.mp hvmaxMem).1
        have hvmaxPos : 0 < G.maxLeftNeighbor w :=
          Nat.pos_of_ne_zero (hleftNonzero _ hvmaxLeft)
        have hcard : (rareNeighbors.card : ℝ) ≤
            (G.maxLeftNeighbor w / a : ℕ) * Real.exp (-(T : ℝ)) := by
          apply card_rare_quotients_le ha hT
          · intro v hv
            exact hleftNonzero v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          · intro v hv
            exact hleftDvd v (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          · intro v hv
            exact G.le_maxLeftNeighbor (Finset.mem_filter.mp hv).1
          · intro v hv
            exact (Finset.mem_filter.mp hv).2
        have hdenPos : (0 : ℝ) < G.maxLeftNeighbor w * G.maxRightVertex := by
          positivity
        calc
          (rareNeighbors.card : ℝ) /
              ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) ≤
            ((G.maxLeftNeighbor w / a : ℕ) * Real.exp (-(T : ℝ))) /
              ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) :=
            div_le_div_of_nonneg_right hcard hdenPos.le
          _ = Real.exp (-(T : ℝ)) /
              ((a : ℝ) * G.maxRightVertex) := by
            have hmul : (a : ℝ) * (G.maxLeftNeighbor w / a : ℕ) =
                G.maxLeftNeighbor w := by
              exact_mod_cast Nat.mul_div_cancel' (hleftDvd _ hvmaxLeft)
            field_simp
            nlinarith
      _ = (G.right.card : ℝ) *
          (Real.exp (-(T : ℝ)) / ((a : ℝ) * G.maxRightVertex)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.maxRightVertex / b : ℕ) *
          (Real.exp (-(T : ℝ)) / ((a : ℝ) * G.maxRightVertex)) := by
        apply mul_le_mul_of_nonneg_right
        · exact_mod_cast card_le_div_of_dvd_of_le hb
            (fun w hw => hrightNonzero w hw) (fun w hw => hrightDvd w hw)
            (fun w hw => G.le_maxRightVertex hw)
        · positivity
      _ = Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by
        have hmul : (b : ℝ) * (G.maxRightVertex / b : ℕ) =
            G.maxRightVertex := by
          exact_mod_cast Nat.mul_div_cancel' (hrightDvd _ hw0mem)
        field_simp
        nlinarith
  have hrightGroup : rightSum = ∑ w ∈ G.right,
      if rightRare w then
        ((G.left.filter fun v => (v, w) ∈ G.edges).card : ℝ) /
          ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) else 0 := by
    dsimp only [rightSum]
    calc
      _ = ∑ e ∈ G.left ×ˢ G.right,
          if e ∈ G.edges then
            (if rightRare e.2 then reciprocal e else 0) else 0 := by
        apply Finset.sum_subset_zero_on_sdiff hedgeSubset
        · intro e he
          have hnot := (Finset.mem_sdiff.mp he).2
          simp [hnot]
        · intro e he
          simp [he]
      _ = ∑ v ∈ G.left, ∑ w ∈ G.right,
          if (v, w) ∈ G.edges then
            (if rightRare w then reciprocal (v, w) else 0) else 0 := by
        rw [Finset.sum_product]
      _ = ∑ w ∈ G.right, ∑ v ∈ G.left,
          if (v, w) ∈ G.edges then
            (if rightRare w then reciprocal (v, w) else 0) else 0 := by
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro w hw
        by_cases hrare : rightRare w
        · simp only [hrare, if_true]
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, reciprocal]
          ring
        · simp [hrare]
  have hrightBound : rightSum ≤
      Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by
    let rareRight := G.right.filter rightRare
    have hpoint : ∀ w ∈ G.right,
        (if rightRare w then
          ((G.left.filter fun v => (v, w) ∈ G.edges).card : ℝ) /
            ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) else 0) ≤
          if rightRare w then 1 / ((a : ℝ) * G.maxRightVertex) else 0 := by
      intro w hw
      by_cases hrare : rightRare w
      · simp only [hrare, if_true]
        let neighbors := G.left.filter fun v => (v, w) ∈ G.edges
        have hn := hneighbors w hw
        have hvmaxMem : G.maxLeftNeighbor w ∈ neighbors := G.maxLeftNeighbor_mem hn
        have hvmaxLeft : G.maxLeftNeighbor w ∈ G.left :=
          (Finset.mem_filter.mp hvmaxMem).1
        have hvmaxPos : 0 < G.maxLeftNeighbor w :=
          Nat.pos_of_ne_zero (hleftNonzero _ hvmaxLeft)
        have hcard : neighbors.card ≤ G.maxLeftNeighbor w / a :=
          card_le_div_of_dvd_of_le ha
            (fun v hv => hleftNonzero v (Finset.mem_filter.mp hv).1)
            (fun v hv => hleftDvd v (Finset.mem_filter.mp hv).1)
            (fun v hv => G.le_maxLeftNeighbor hv)
        have hdenPos : (0 : ℝ) < G.maxLeftNeighbor w * G.maxRightVertex := by
          positivity
        calc
          (neighbors.card : ℝ) /
              ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) ≤
            (G.maxLeftNeighbor w / a : ℕ) /
              ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hcard) hdenPos.le
          _ = 1 / ((a : ℝ) * G.maxRightVertex) := by
            have hmul : (a : ℝ) * (G.maxLeftNeighbor w / a : ℕ) =
                G.maxLeftNeighbor w := by
              exact_mod_cast Nat.mul_div_cancel' (hleftDvd _ hvmaxLeft)
            field_simp
            simpa only [mul_comm] using hmul
      · simp [hrare]
    rw [hrightGroup]
    calc
      (∑ w ∈ G.right,
          if rightRare w then
            ((G.left.filter fun v => (v, w) ∈ G.edges).card : ℝ) /
              ((G.maxLeftNeighbor w : ℝ) * G.maxRightVertex) else 0) ≤
          ∑ w ∈ G.right,
            if rightRare w then 1 / ((a : ℝ) * G.maxRightVertex) else 0 := by
        exact Finset.sum_le_sum fun w hw => hpoint w hw
      _ = (rareRight.card : ℝ) *
          (1 / ((a : ℝ) * G.maxRightVertex)) := by
        rw [← Finset.sum_filter]
        simp only [rareRight, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((G.maxRightVertex / b : ℕ) * Real.exp (-(T : ℝ))) *
          (1 / ((a : ℝ) * G.maxRightVertex)) := by
        apply mul_le_mul_of_nonneg_right
        · apply card_rare_quotients_le hb hT
          · intro w hw
            exact hrightNonzero w (Finset.mem_filter.mp hw).1
          · intro w hw
            exact hrightDvd w (Finset.mem_filter.mp hw).1
          · intro w hw
            exact G.le_maxRightVertex (Finset.mem_filter.mp hw).1
          · intro w hw
            exact (Finset.mem_filter.mp hw).2
        · positivity
      _ = Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by
        have hmul : (b : ℝ) * (G.maxRightVertex / b : ℕ) =
            G.maxRightVertex := by
          exact_mod_cast Nat.mul_div_cancel' (hrightDvd _ hw0mem)
        field_simp
        nlinarith
  calc
    (∑ e ∈ G.edges,
        1 / ((G.maxLeftNeighbor e.2 : ℝ) * G.maxRightVertex)) =
        ∑ e ∈ G.edges, reciprocal e := rfl
    _ ≤ leftSum + rightSum := hleftSplit
    _ ≤ Real.exp (-(T : ℝ)) / ((a : ℝ) * b) +
        Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := add_le_add hleftBound hrightBound
    _ = 2 * Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by ring

end WeightedGraph

namespace GraphData

def storedDifferencePart (G : GraphData) : ℕ :=
  ∏ p ∈ G.primes,
    p ^ Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)

lemma storedDifferencePart_pos (G : GraphData) : 0 < G.storedDifferencePart := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (G.primes_prime p hp).pos _

lemma padicValNat_storedDifferencePart (G : GraphData) {p : ℕ}
    (hp : p ∈ G.primes) :
    multiplicity p G.storedDifferencePart =
      Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p) := by
  have hpPrime := G.primes_prime p hp
  rw [← Nat.factorization_def G.storedDifferencePart hpPrime]
  rw [storedDifferencePart, Nat.factorization_prod_apply]
  · rw [Finset.sum_eq_single p]
    · simp [hpPrime.factorization_pow]
    · intro q hq hqp
      have hqPrime := G.primes_prime q hq
      rw [hqPrime.factorization_pow]
      simp [hqp]
    · simp [hp]
  · intro q hq
    exact pow_ne_zero _ (G.primes_prime q hq).ne_zero

lemma padicValNat_storedDifferencePart_eq_zero (G : GraphData) {p : ℕ}
    (hpPrime : p.Prime) (hp : p ∉ G.primes) :
    multiplicity p G.storedDifferencePart = 0 := by
  rw [← Nat.factorization_def G.storedDifferencePart hpPrime]
  rw [storedDifferencePart, Nat.factorization_prod_apply]
  · apply Finset.sum_eq_zero
    intro q hq
    have hqPrime := G.primes_prime q hq
    have hqp : q ≠ p := by
      intro heq
      subst q
      exact hp hq
    rw [hqPrime.factorization_pow]
    simp [hqp]
  · intro q hq
    exact pow_ne_zero _ (G.primes_prime q hq).ne_zero

lemma storedDifferencePart_mul_gcd_sq (G : GraphData) :
    G.storedDifferencePart * (G.leftStoredPart.gcd G.rightStoredPart) ^ 2 =
      G.leftStoredPart * G.rightStoredPart := by
  apply Nat.eq_of_factorization_eq
      (mul_ne_zero G.storedDifferencePart_pos.ne'
        (pow_ne_zero 2 (Nat.gcd_ne_zero_left G.leftStoredPart_pos.ne')))
      (mul_ne_zero G.leftStoredPart_pos.ne' G.rightStoredPart_pos.ne')
  intro p
  by_cases hpPrime : p.Prime
  · rw [Nat.factorization_def _ hpPrime, Nat.factorization_def _ hpPrime]
    letI : Fact p.Prime := ⟨hpPrime⟩
    rw [padicValNat.mul G.storedDifferencePart_pos.ne'
        (pow_ne_zero 2 (Nat.gcd_ne_zero_left G.leftStoredPart_pos.ne')),
      padicValNat.pow,
      padicValNat_gcd p hpPrime G.leftStoredPart_pos.ne' G.rightStoredPart_pos.ne',
      padicValNat.mul G.leftStoredPart_pos.ne' G.rightStoredPart_pos.ne']
    by_cases hpStored : p ∈ G.primes
    · rw [G.padicValNat_storedDifferencePart hpStored,
        G.padicValNat_leftStoredPart hpStored,
        G.padicValNat_rightStoredPart hpStored]
      omega
    · rw [G.padicValNat_storedDifferencePart_eq_zero hpPrime hpStored,
        G.padicValNat_leftStoredPart_eq_zero hpPrime hpStored,
        G.padicValNat_rightStoredPart_eq_zero hpPrime hpStored]
      simp
  · simp [Nat.factorization_eq_zero_of_not_prime, hpPrime]

lemma storedDifferenceProduct_mul_gcd_sq (G : GraphData) :
    (∏ p ∈ G.primes,
      (p : ℝ) ^ Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)) *
        (G.leftStoredPart.gcd G.rightStoredPart : ℝ) ^ 2 =
      (G.leftStoredPart : ℝ) * G.rightStoredPart := by
  rw [show (∏ p ∈ G.primes,
      (p : ℝ) ^ Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)) =
      (G.storedDifferencePart : ℝ) by simp [storedDifferencePart]]
  exact_mod_cast G.storedDifferencePart_mul_gcd_sq

lemma leftStoredPart_primeFactors (G : GraphData) :
    G.leftStoredPart.primeFactors =
      G.primes.filter fun p => 1 ≤ G.leftExponent p := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hpPrime, hpDvd, _⟩
    have hpVal : multiplicity p G.leftStoredPart ≠ 0 := by
      letI : Fact p.Prime := ⟨hpPrime⟩
      exact (dvd_iff_padicValNat_ne_zero G.leftStoredPart_pos.ne').mp hpDvd
    have hpStored : p ∈ G.primes := by
      by_contra hpNotStored
      exact hpVal (G.padicValNat_leftStoredPart_eq_zero hpPrime hpNotStored)
    exact Finset.mem_filter.mpr ⟨hpStored, by
      rw [G.padicValNat_leftStoredPart hpStored] at hpVal
      omega⟩
  · intro hp
    obtain ⟨hpStored, hpExponent⟩ := Finset.mem_filter.mp hp
    have hpPrime := G.primes_prime p hpStored
    have hpVal : multiplicity p G.leftStoredPart ≠ 0 := by
      rw [G.padicValNat_leftStoredPart hpStored]
      omega
    letI : Fact p.Prime := ⟨hpPrime⟩
    exact ⟨hpPrime, (dvd_iff_padicValNat_ne_zero G.leftStoredPart_pos.ne').mpr hpVal,
      G.leftStoredPart_pos.ne'⟩

lemma rightStoredPart_primeFactors (G : GraphData) :
    G.rightStoredPart.primeFactors =
      G.primes.filter fun p => 1 ≤ G.rightExponent p := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hpPrime, hpDvd, _⟩
    have hpVal : multiplicity p G.rightStoredPart ≠ 0 := by
      letI : Fact p.Prime := ⟨hpPrime⟩
      exact (dvd_iff_padicValNat_ne_zero G.rightStoredPart_pos.ne').mp hpDvd
    have hpStored : p ∈ G.primes := by
      by_contra hpNotStored
      exact hpVal (G.padicValNat_rightStoredPart_eq_zero hpPrime hpNotStored)
    exact Finset.mem_filter.mpr ⟨hpStored, by
      rw [G.padicValNat_rightStoredPart hpStored] at hpVal
      omega⟩
  · intro hp
    obtain ⟨hpStored, hpExponent⟩ := Finset.mem_filter.mp hp
    have hpPrime := G.primes_prime p hpStored
    have hpVal : multiplicity p G.rightStoredPart ≠ 0 := by
      rw [G.padicValNat_rightStoredPart hpStored]
      omega
    letI : Fact p.Prime := ⟨hpPrime⟩
    exact ⟨hpPrime, (dvd_iff_padicValNat_ne_zero G.rightStoredPart_pos.ne').mpr hpVal,
      G.rightStoredPart_pos.ne'⟩

lemma left_totient_ratio (G : GraphData) :
    (G.leftStoredPart.totient : ℝ) / G.leftStoredPart =
      ∏ p ∈ G.primes,
        if 1 ≤ G.leftExponent p then 1 - 1 / (p : ℝ) else 1 := by
  rw [totient_ratio_eq_primeFactors _ G.leftStoredPart_pos.ne',
    G.leftStoredPart_primeFactors]
  rw [Finset.prod_filter]

lemma right_totient_ratio (G : GraphData) :
    (G.rightStoredPart.totient : ℝ) / G.rightStoredPart =
      ∏ p ∈ G.primes,
        if 1 ≤ G.rightExponent p then 1 - 1 / (p : ℝ) else 1 := by
  rw [totient_ratio_eq_primeFactors _ G.rightStoredPart_pos.ne',
    G.rightStoredPart_primeFactors]
  rw [Finset.prod_filter]

lemma totientRatioProduct_le_firstDenominatorProduct (G : GraphData) :
    ((G.leftStoredPart.totient : ℝ) / G.leftStoredPart) *
        ((G.rightStoredPart.totient : ℝ) / G.rightStoredPart) ≤
      ∏ p ∈ G.primes,
        (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
          then 1 / (p : ℝ) else 0)) ^ 2 := by
  rw [G.left_totient_ratio, G.right_totient_ratio, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hpReal : (1 : ℝ) < p := by exact_mod_cast (G.primes_prime p hp).one_lt
    have hzNonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by simpa using hpReal)
      linarith
    apply mul_nonneg <;> split_ifs
    · exact hzNonneg
    · norm_num
    · exact hzNonneg
    · norm_num
  · intro p hp
    have hpReal : (1 : ℝ) < p := by exact_mod_cast (G.primes_prime p hp).one_lt
    have hzNonneg : 0 ≤ 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) < 1 :=
        (div_lt_one (by positivity)).mpr (by simpa using hpReal)
      linarith
    have hdivNonneg : 0 ≤ 1 / (p : ℝ) := by positivity
    have hzLe : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
    have hzz : (1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ≤ 1 := by
      simpa only [pow_two] using (sq_le_one_iff₀ hzNonneg).2 hzLe
    by_cases hleft : 1 ≤ G.leftExponent p
    · by_cases hright : 1 ≤ G.rightExponent p
      · by_cases heq : G.leftExponent p = G.rightExponent p
        · have hcommon : G.leftExponent p = G.rightExponent p ∧
              1 ≤ G.leftExponent p := ⟨heq, hleft⟩
          simpa only [if_pos hleft, if_pos hright, if_pos hcommon, pow_two]
            using (le_refl ((1 - 1 / (p : ℝ)) * (1 - 1 / (p : ℝ))))
        · have hcommon : ¬(G.leftExponent p = G.rightExponent p ∧
              1 ≤ G.leftExponent p) := by simp [heq]
          simpa only [if_pos hleft, if_pos hright, if_neg hcommon, sub_zero,
            pow_two, one_mul] using hzz
      · have hcommon : ¬(G.leftExponent p = G.rightExponent p ∧
            1 ≤ G.leftExponent p) := by
          intro h
          exact hright (h.1 ▸ hleft)
        simpa only [if_pos hleft, if_neg hright, if_neg hcommon, sub_zero,
          pow_two, mul_one, one_mul] using hzLe
    · by_cases hright : 1 ≤ G.rightExponent p
      · have hcommon : ¬(G.leftExponent p = G.rightExponent p ∧
            1 ≤ G.leftExponent p) := by simp [hleft]
        simpa only [if_neg hleft, if_pos hright, if_neg hcommon, sub_zero,
          pow_two, one_mul, mul_one] using hzLe
      · have hcommon : ¬(G.leftExponent p = G.rightExponent p ∧
            1 ≤ G.leftExponent p) := by simp [hleft]
        norm_num [hleft, hright, hcommon]

def mainPrimeFactor (G : GraphData) (p : ℕ) : ℝ :=
  (p : ℝ) ^ (Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)) /
    (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
      then 1 / (p : ℝ) else 0)) ^ 2

def tailPrimeFactor (p : ℕ) : ℝ :=
  1 / (1 - 1 / (p : ℝ) ^ (31 / 30 : ℝ)) ^ 10

lemma primeFactor_eq_main_mul_tail (G : GraphData) (p : ℕ) :
    G.primeFactor p = G.mainPrimeFactor p * tailPrimeFactor p := by
  rw [primeFactor, mainPrimeFactor, tailPrimeFactor]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma mainPrimeFactor_pos (G : GraphData) {p : ℕ} (hp : p.Prime) :
    0 < G.mainPrimeFactor p := by
  have hpReal : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpPos : (0 : ℝ) < p := zero_lt_one.trans hpReal
  have hfirst : 0 <
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2 := by
    split_ifs
    · apply pow_pos
      apply sub_pos.mpr
      exact (div_lt_one hpPos).mpr (by simpa using hpReal)
    · norm_num
  exact div_pos (pow_pos hpPos _) hfirst

lemma primeFactorProduct_le (G : GraphData) :
    (∏ p ∈ G.primes, G.primeFactor p) ≤
      Real.exp 620 * ∏ p ∈ G.primes, G.mainPrimeFactor p := by
  rw [show (∏ p ∈ G.primes, G.primeFactor p) =
      (∏ p ∈ G.primes, G.mainPrimeFactor p) *
        ∏ p ∈ G.primes, tailPrimeFactor p by
    simp_rw [G.primeFactor_eq_main_mul_tail]
    exact Finset.prod_mul_distrib]
  have htail := tailProduct_le G.primes G.primes_prime
  have hmainNonneg : 0 ≤ ∏ p ∈ G.primes, G.mainPrimeFactor p :=
    (Finset.prod_pos fun p hp => G.mainPrimeFactor_pos (G.primes_prime p hp)).le
  calc
    (∏ p ∈ G.primes, G.mainPrimeFactor p) *
        ∏ p ∈ G.primes, tailPrimeFactor p ≤
      (∏ p ∈ G.primes, G.mainPrimeFactor p) * Real.exp 620 :=
        mul_le_mul_of_nonneg_left htail hmainNonneg
    _ = Real.exp 620 * ∏ p ∈ G.primes, G.mainPrimeFactor p := by ring

lemma mainPrimeFactorProduct_eq (G : GraphData) :
    (∏ p ∈ G.primes, G.mainPrimeFactor p) =
      (∏ p ∈ G.primes,
        (p : ℝ) ^ Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)) /
      (∏ p ∈ G.primes,
        (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
          then 1 / (p : ℝ) else 0)) ^ 2) := by
  simp_rw [mainPrimeFactor]
  exact Finset.prod_div_distrib
    (fun p : ℕ => (p : ℝ) ^
      Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p))
    (fun p : ℕ =>
      (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
        then 1 / (p : ℝ) else 0)) ^ 2)

lemma terminalArithmeticProduct_le_one (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hrightDegree : ∀ w ∈ G.toWeightedGraph.right,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass ≤
        G.toWeightedGraph.rightDegreeMass w) :
    (((G.leftStoredPart.totient : ℝ) / G.leftStoredPart) *
        ((G.rightStoredPart.totient : ℝ) / G.rightStoredPart)) *
      (G.leftStoredPart.gcd G.rightStoredPart : ℝ) ^ 2 *
      (∑ e ∈ G.toWeightedGraph.edges,
        1 / ((G.toWeightedGraph.maxLeftNeighbor e.2 : ℝ) *
          G.toWeightedGraph.maxRightVertex)) *
      (∏ p ∈ G.primes, G.mainPrimeFactor p) ≤ 1 := by
  let W := G.toWeightedGraph
  let a := G.leftStoredPart
  let b := G.rightStoredPart
  let g := a.gcd b
  let ratio := ((a.totient : ℝ) / a) * ((b.totient : ℝ) / b)
  let numerator := ∏ p ∈ G.primes,
    (p : ℝ) ^ Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)
  let denominator := ∏ p ∈ G.primes,
    (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
      then 1 / (p : ℝ) else 0)) ^ 2
  let reciprocalSum := ∑ e ∈ W.edges,
    1 / ((W.maxLeftNeighbor e.2 : ℝ) * W.maxRightVertex)
  have ha : 0 < a := G.leftStoredPart_pos
  have hb : 0 < b := G.rightStoredPart_pos
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hproduct : 0 < W.leftMass * W.rightMass :=
    lt_of_lt_of_le hedge W.edgeMass_le_leftMass_mul_rightMass
  have hrightMass : 0 < W.rightMass :=
    pos_of_mul_pos_right hproduct W.leftMass_nonneg
  have hrightNonempty : W.right.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hmassZero : W.rightMass = 0 := by simp [WeightedGraph.rightMass, hempty]
    linarith
  have hneighbors := W.rightNeighbors_nonempty_of_degree hedge hrightDegree
  have hcount : reciprocalSum ≤ 1 / ((a : ℝ) * b) := by
    exact W.sum_inv_maxNeighbors_le ha hb hleftNonzero hrightNonzero
      (fun v hv => G.leftStoredPart_dvd hv)
      (fun w hw => G.rightStoredPart_dvd hw) hrightNonempty hneighbors
  have hEuler : ratio ≤ denominator := by
    simpa only [a, b, ratio, denominator] using
      G.totientRatioProduct_le_firstDenominatorProduct
  have hdenominatorPos : 0 < denominator := by
    apply Finset.prod_pos
    intro p hp
    have hpPrime := G.primes_prime p hp
    have hpReal : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    split_ifs
    · apply pow_pos
      apply sub_pos.mpr
      exact (div_lt_one (by positivity)).mpr (by simpa using hpReal)
    · norm_num
  have hratioNonneg : 0 ≤ ratio := by
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hreciprocalNonneg : 0 ≤ reciprocalSum := by
    exact Finset.sum_nonneg fun e _ => by positivity
  have hstored : numerator * (g : ℝ) ^ 2 = (a : ℝ) * b := by
    simpa only [a, b, g, numerator] using G.storedDifferenceProduct_mul_gcd_sq
  have habPos : 0 < (a : ℝ) * b := by positivity
  have hratioDiv : ratio / denominator ≤ 1 :=
    (div_le_one₀ hdenominatorPos).2 hEuler
  have hsumProduct : ((a : ℝ) * b) * reciprocalSum ≤ 1 := by
    have h := (le_div_iff₀ habPos).mp hcount
    simpa only [mul_comm] using h
  have hrearrange :
      ratio * (g : ℝ) ^ 2 * reciprocalSum * (numerator / denominator) =
        (ratio / denominator) * ((numerator * (g : ℝ) ^ 2) * reciprocalSum) := by
    ring
  rw [G.mainPrimeFactorProduct_eq]
  change ratio * (g : ℝ) ^ 2 * reciprocalSum * (numerator / denominator) ≤ 1
  rw [hrearrange, hstored]
  exact (mul_le_mul hratioDiv hsumProduct
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hreciprocalNonneg) (by norm_num)).trans_eq (by ring)

lemma terminalArithmeticProduct_le_two_mul_exp_neg (G : GraphData) (T : ℕ)
    (hT : 8 ≤ T)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hrightDegree : ∀ w ∈ G.toWeightedGraph.right,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass ≤
        G.toWeightedGraph.rightDegreeMass w)
    (halternative : ∀ e ∈ G.toWeightedGraph.edges,
      2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (G.leftCofactor e.1) ∨
        2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (G.rightCofactor e.2)) :
    (((G.leftStoredPart.totient : ℝ) / G.leftStoredPart) *
        ((G.rightStoredPart.totient : ℝ) / G.rightStoredPart)) *
      (G.leftStoredPart.gcd G.rightStoredPart : ℝ) ^ 2 *
      (∑ e ∈ G.toWeightedGraph.edges,
        1 / ((G.toWeightedGraph.maxLeftNeighbor e.2 : ℝ) *
          G.toWeightedGraph.maxRightVertex)) *
      (∏ p ∈ G.primes, G.mainPrimeFactor p) ≤
        2 * Real.exp (-(T : ℝ)) := by
  let W := G.toWeightedGraph
  let a := G.leftStoredPart
  let b := G.rightStoredPart
  let g := a.gcd b
  let ratio := ((a.totient : ℝ) / a) * ((b.totient : ℝ) / b)
  let numerator := ∏ p ∈ G.primes,
    (p : ℝ) ^ Int.natAbs ((G.leftExponent p : ℤ) - G.rightExponent p)
  let denominator := ∏ p ∈ G.primes,
    (1 - (if G.leftExponent p = G.rightExponent p ∧ 1 ≤ G.leftExponent p
      then 1 / (p : ℝ) else 0)) ^ 2
  let reciprocalSum := ∑ e ∈ W.edges,
    1 / ((W.maxLeftNeighbor e.2 : ℝ) * W.maxRightVertex)
  have ha : 0 < a := G.leftStoredPart_pos
  have hb : 0 < b := G.rightStoredPart_pos
  have hproduct : 0 < W.leftMass * W.rightMass :=
    lt_of_lt_of_le hedge W.edgeMass_le_leftMass_mul_rightMass
  have hrightMass : 0 < W.rightMass :=
    pos_of_mul_pos_right hproduct W.leftMass_nonneg
  have hrightNonempty : W.right.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hmassZero : W.rightMass = 0 := by simp [WeightedGraph.rightMass, hempty]
    linarith
  have hneighbors := W.rightNeighbors_nonempty_of_degree hedge hrightDegree
  have hcount : reciprocalSum ≤
      2 * Real.exp (-(T : ℝ)) / ((a : ℝ) * b) := by
    exact W.sum_inv_maxNeighbors_le_of_cofactorAlternative ha hb hT hleftNonzero
      hrightNonzero (fun v hv => G.leftStoredPart_dvd hv)
      (fun w hw => G.rightStoredPart_dvd hw) hrightNonempty hneighbors
      (by simpa only [a, b, W, leftCofactor, rightCofactor] using halternative)
  have hEuler : ratio ≤ denominator := by
    simpa only [a, b, ratio, denominator] using
      G.totientRatioProduct_le_firstDenominatorProduct
  have hdenominatorPos : 0 < denominator := by
    apply Finset.prod_pos
    intro p hp
    have hpPrime := G.primes_prime p hp
    have hpReal : (1 : ℝ) < p := by exact_mod_cast hpPrime.one_lt
    split_ifs
    · apply pow_pos
      apply sub_pos.mpr
      exact (div_lt_one (by positivity)).mpr (by simpa using hpReal)
    · norm_num
  have hratioNonneg : 0 ≤ ratio := by
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hreciprocalNonneg : 0 ≤ reciprocalSum := by
    exact Finset.sum_nonneg fun e _ => by positivity
  have hstored : numerator * (g : ℝ) ^ 2 = (a : ℝ) * b := by
    simpa only [a, b, g, numerator] using G.storedDifferenceProduct_mul_gcd_sq
  have habPos : 0 < (a : ℝ) * b := by positivity
  have hratioDiv : ratio / denominator ≤ 1 :=
    (div_le_one₀ hdenominatorPos).2 hEuler
  have hsumProduct : ((a : ℝ) * b) * reciprocalSum ≤
      2 * Real.exp (-(T : ℝ)) := by
    have h := (le_div_iff₀ habPos).mp hcount
    simpa only [mul_comm] using h
  have hrearrange :
      ratio * (g : ℝ) ^ 2 * reciprocalSum * (numerator / denominator) =
        (ratio / denominator) * ((numerator * (g : ℝ) ^ 2) * reciprocalSum) := by
    ring
  rw [G.mainPrimeFactorProduct_eq]
  change ratio * (g : ℝ) ^ 2 * reciprocalSum * (numerator / denominator) ≤
    2 * Real.exp (-(T : ℝ))
  rw [hrearrange, hstored]
  calc
    (ratio / denominator) * ((a : ℝ) * b * reciprocalSum) ≤
        1 * (2 * Real.exp (-(T : ℝ))) := by
      apply mul_le_mul hratioDiv hsumProduct
      · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          hreciprocalNonneg
      · norm_num
    _ = 2 * Real.exp (-(T : ℝ)) := by ring

lemma anchorSlice_edgeMass_le (G : GraphData) {ε : ℕ → ℝ}
    (hε : ∀ n, 0 ≤ ε n) (T : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hterminal : G.residualPrimes = ∅)
    (hweight : G.toWeightedGraph.weight = ReducedFractions.paperWeight ε)
    (hoverlap : ∀ e ∈ G.toWeightedGraph.edges,
      Overlap.overlapScale ε e.1 e.2 ≤ (T : ℝ) * e.1.gcd e.2)
    (hrightDegree : ∀ w ∈ G.toWeightedGraph.right,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass ≤
        G.toWeightedGraph.rightDegreeMass w) :
    G.toWeightedGraph.anchorSlice.edgeMass ≤
      (T : ℝ) ^ 2 *
        (((G.leftStoredPart.totient : ℝ) / G.leftStoredPart) *
          ((G.rightStoredPart.totient : ℝ) / G.rightStoredPart)) *
        (G.leftStoredPart.gcd G.rightStoredPart : ℝ) ^ 2 *
        (∑ e ∈ G.toWeightedGraph.edges,
          1 / ((G.toWeightedGraph.maxLeftNeighbor e.2 : ℝ) *
            G.toWeightedGraph.maxRightVertex)) := by
  let W := G.toWeightedGraph
  let a := G.leftStoredPart
  let b := G.rightStoredPart
  let g := a.gcd b
  let leftRatio := (a.totient : ℝ) / a
  let rightRatio := (b.totient : ℝ) / b
  let coefficient := (T : ℝ) ^ 2 * (leftRatio * rightRatio) * (g : ℝ) ^ 2
  let reciprocal : ℕ × ℕ → ℝ := fun e =>
    1 / ((W.maxLeftNeighbor e.2 : ℝ) * W.maxRightVertex)
  have ha : 0 < a := G.leftStoredPart_pos
  have hb : 0 < b := G.rightStoredPart_pos
  have hleftRatioNonneg : 0 ≤ leftRatio := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrightRatioNonneg : 0 ≤ rightRatio := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hproduct : 0 < W.leftMass * W.rightMass :=
    lt_of_lt_of_le hedge W.edgeMass_le_leftMass_mul_rightMass
  have hrightMass : 0 < W.rightMass :=
    pos_of_mul_pos_right hproduct W.leftMass_nonneg
  have hrightNonempty : W.right.Nonempty := by
    by_contra h
    have hempty := Finset.not_nonempty_iff_eq_empty.mp h
    have hmassZero : W.rightMass = 0 := by simp [WeightedGraph.rightMass, hempty]
    linarith
  have hw0mem := W.maxRightVertex_mem hrightNonempty
  have hw0pos : 0 < W.maxRightVertex :=
    Nat.pos_of_ne_zero (hrightNonzero _ hw0mem)
  have hneighbors := W.rightNeighbors_nonempty_of_degree hedge hrightDegree
  have hpoint : ∀ e ∈ W.anchorSlice.edges,
      W.weight e.1 * W.weight e.2 ≤ coefficient * reciprocal e := by
    intro e he
    have he' : e ∈ W.edges.filter fun e =>
        e.1 ∈ W.anchorLeftVertices ∧ e.2 ∈ W.right := by
      simpa only [WeightedGraph.anchorSlice, WeightedGraph.induced] using he
    obtain ⟨heOriginal, heAnchorLeft, heRight⟩ := Finset.mem_filter.mp he'
    have heLeft : e.1 ∈ W.left := W.edge_fst_mem e heOriginal
    have heAnchor : (e.1, W.maxRightVertex) ∈ W.edges :=
      (Finset.mem_filter.mp heAnchorLeft).2
    have hmaxNeighbor := hneighbors e.2 heRight
    have hvmaxMem := W.maxLeftNeighbor_mem hmaxNeighbor
    have hvmaxLeft : W.maxLeftNeighbor e.2 ∈ W.left :=
      (Finset.mem_filter.mp hvmaxMem).1
    have hvmaxEdge : (W.maxLeftNeighbor e.2, e.2) ∈ W.edges :=
      (Finset.mem_filter.mp hvmaxMem).2
    have hvmaxPos : 0 < W.maxLeftNeighbor e.2 :=
      Nat.pos_of_ne_zero (hleftNonzero _ hvmaxLeft)
    have hanchorGcd := G.gcd_eq_gcd_storedParts_of_residualPrimes_empty hterminal
      heAnchor (hleftNonzero _ heLeft) (hrightNonzero _ hw0mem)
    have hvmaxGcd := G.gcd_eq_gcd_storedParts_of_residualPrimes_empty hterminal
      hvmaxEdge (hleftNonzero _ hvmaxLeft) (hrightNonzero _ heRight)
    have hleftMul : (W.maxRightVertex : ℝ) * ReducedFractions.ψ ε e.1 ≤
        (T : ℝ) * (g : ℝ) := by
      calc
        (W.maxRightVertex : ℝ) * ReducedFractions.ψ ε e.1 ≤
            Overlap.overlapScale ε e.1 W.maxRightVertex := le_max_left _ _
        _ ≤ (T : ℝ) * (e.1.gcd W.maxRightVertex : ℕ) :=
          hoverlap (e.1, W.maxRightVertex) heAnchor
        _ = (T : ℝ) * (g : ℝ) := by simp only [g, a, b, hanchorGcd]
    have hrightMul : (W.maxLeftNeighbor e.2 : ℝ) * ReducedFractions.ψ ε e.2 ≤
        (T : ℝ) * (g : ℝ) := by
      calc
        (W.maxLeftNeighbor e.2 : ℝ) * ReducedFractions.ψ ε e.2 ≤
            Overlap.overlapScale ε (W.maxLeftNeighbor e.2) e.2 := le_max_right _ _
        _ ≤ (T : ℝ) * ((W.maxLeftNeighbor e.2).gcd e.2 : ℕ) :=
          hoverlap (W.maxLeftNeighbor e.2, e.2) hvmaxEdge
        _ = (T : ℝ) * (g : ℝ) := by simp only [g, a, b, hvmaxGcd]
    have hleftPsi : ReducedFractions.ψ ε e.1 ≤
        (T : ℝ) * (g : ℝ) / W.maxRightVertex :=
      (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hleftMul)
    have hrightPsi : ReducedFractions.ψ ε e.2 ≤
        (T : ℝ) * (g : ℝ) / W.maxLeftNeighbor e.2 :=
      (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using hrightMul)
    have hleftWeight : W.weight e.1 ≤ ReducedFractions.ψ ε e.1 * leftRatio := by
      rw [hweight]
      exact paperWeight_le_psi_mul_totientRatio hε ha.ne'
        (hleftNonzero _ heLeft) (G.leftStoredPart_dvd heLeft)
    have hrightWeight : W.weight e.2 ≤ ReducedFractions.ψ ε e.2 * rightRatio := by
      rw [hweight]
      exact paperWeight_le_psi_mul_totientRatio hε hb.ne'
        (hrightNonzero _ heRight) (G.rightStoredPart_dvd heRight)
    have hleftPsiNonneg : 0 ≤ ReducedFractions.ψ ε e.1 := by
      exact mul_nonneg (Nat.cast_nonneg _) (hε e.1)
    have hrightPsiNonneg : 0 ≤ ReducedFractions.ψ ε e.2 := by
      exact mul_nonneg (Nat.cast_nonneg _) (hε e.2)
    calc
      W.weight e.1 * W.weight e.2 ≤
          (ReducedFractions.ψ ε e.1 * leftRatio) *
            (ReducedFractions.ψ ε e.2 * rightRatio) :=
        mul_le_mul hleftWeight hrightWeight (W.weight_nonneg e.2)
          (mul_nonneg hleftPsiNonneg hleftRatioNonneg)
      _ ≤ (((T : ℝ) * (g : ℝ) / W.maxRightVertex) * leftRatio) *
          (((T : ℝ) * (g : ℝ) / W.maxLeftNeighbor e.2) * rightRatio) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hleftPsi hleftRatioNonneg
        · exact mul_le_mul_of_nonneg_right hrightPsi hrightRatioNonneg
        · exact mul_nonneg hrightPsiNonneg hrightRatioNonneg
        · exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hleftRatioNonneg
      _ = coefficient * reciprocal e := by
        dsimp only [coefficient, reciprocal]
        field_simp
  have hsliceSubset : W.anchorSlice.edges ⊆ W.edges := by
    intro e he
    have he' : e ∈ W.edges.filter fun e =>
        e.1 ∈ W.anchorLeftVertices ∧ e.2 ∈ W.right := by
      simpa only [WeightedGraph.anchorSlice, WeightedGraph.induced] using he
    exact (Finset.mem_filter.mp he').1
  calc
    W.anchorSlice.edgeMass =
        ∑ e ∈ W.anchorSlice.edges, W.weight e.1 * W.weight e.2 := rfl
    _ ≤ ∑ e ∈ W.anchorSlice.edges, coefficient * reciprocal e := by
      exact Finset.sum_le_sum fun e he => hpoint e he
    _ = coefficient * ∑ e ∈ W.anchorSlice.edges, reciprocal e := by
      rw [Finset.mul_sum]
    _ ≤ coefficient * ∑ e ∈ W.edges, reciprocal e := by
      apply mul_le_mul_of_nonneg_left
      · apply Finset.sum_le_sum_of_subset_of_nonneg hsliceSubset
        intro e _ _
        positivity
      · dsimp only [coefficient]
        positivity
    _ = (T : ℝ) ^ 2 * (leftRatio * rightRatio) * (g : ℝ) ^ 2 *
        (∑ e ∈ W.edges, reciprocal e) := rfl

lemma quality_le_two_mul_anchorSlice_mul_primeFactorProduct (G : GraphData)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftDegree : ∀ v ∈ G.toWeightedGraph.left,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.rightMass ≤
        G.toWeightedGraph.leftDegreeMass v)
    (hrightDegree : ∀ w ∈ G.toWeightedGraph.right,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass ≤
        G.toWeightedGraph.rightDegreeMass w) :
    G.quality ≤ 2 * G.toWeightedGraph.anchorSlice.edgeMass *
      ∏ p ∈ G.primes, G.primeFactor p := by
  let W := G.toWeightedGraph
  have hproduct : 0 < W.leftMass * W.rightMass :=
    lt_of_lt_of_le hedge W.edgeMass_le_leftMass_mul_rightMass
  have hdensity : 0 < W.density := div_pos hedge hproduct
  have hdensityOne : W.density ≤ 1 := W.density_le_one_of_edgeMass_pos hedge
  have hslice := W.anchorSlice_edgeMass_lower hedge hleftDegree hrightDegree
  have hfactorPos := G.primeFactorProduct_pos
  have hedgeEq := W.density_mul_masses hproduct.ne'
  have hdensityPow : W.density ^ 8 ≤ 1 := pow_le_one₀ hdensity.le hdensityOne
  rw [quality]
  calc
    W.density ^ 10 * W.leftMass * W.rightMass *
        (∏ p ∈ G.primes, G.primeFactor p) =
      W.density ^ 9 * W.edgeMass *
        (∏ p ∈ G.primes, G.primeFactor p) := by rw [← hedgeEq]; ring
    _ = W.density ^ 8 * (W.density * W.edgeMass) *
        (∏ p ∈ G.primes, G.primeFactor p) := by ring
    _ ≤ 1 * (2 * W.anchorSlice.edgeMass) *
        (∏ p ∈ G.primes, G.primeFactor p) := by
      have hdeltaEdge : W.density * W.edgeMass ≤ 2 * W.anchorSlice.edgeMass := by
        linarith
      have hbase : W.density ^ 8 * (W.density * W.edgeMass) ≤
          1 * (2 * W.anchorSlice.edgeMass) :=
        mul_le_mul hdensityPow hdeltaEdge
          (mul_nonneg W.density_nonneg W.edgeMass_nonneg) (by norm_num)
      exact mul_le_mul_of_nonneg_right hbase hfactorPos.le
    _ = 2 * W.anchorSlice.edgeMass *
        ∏ p ∈ G.primes, G.primeFactor p := by ring

theorem quality_le_terminalQualityConstant_mul_sq (G : GraphData)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (T : ℕ)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hterminal : G.residualPrimes = ∅)
    (hweight : G.toWeightedGraph.weight = ReducedFractions.paperWeight ε)
    (hoverlap : ∀ e ∈ G.toWeightedGraph.edges,
      Overlap.overlapScale ε e.1 e.2 ≤ (T : ℝ) * e.1.gcd e.2)
    (hleftDegree : ∀ v ∈ G.toWeightedGraph.left,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.rightMass ≤
        G.toWeightedGraph.leftDegreeMass v)
    (hrightDegree : ∀ w ∈ G.toWeightedGraph.right,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass ≤
        G.toWeightedGraph.rightDegreeMass w) :
    G.quality ≤ terminalQualityConstant * (T : ℝ) ^ 2 := by
  let ratio := ((G.leftStoredPart.totient : ℝ) / G.leftStoredPart) *
    ((G.rightStoredPart.totient : ℝ) / G.rightStoredPart)
  let gcdSq := (G.leftStoredPart.gcd G.rightStoredPart : ℝ) ^ 2
  let reciprocalSum := ∑ e ∈ G.toWeightedGraph.edges,
    1 / ((G.toWeightedGraph.maxLeftNeighbor e.2 : ℝ) *
      G.toWeightedGraph.maxRightVertex)
  let mainProduct := ∏ p ∈ G.primes, G.mainPrimeFactor p
  have hquality := G.quality_le_two_mul_anchorSlice_mul_primeFactorProduct
    hedge hleftDegree hrightDegree
  have hslice := G.anchorSlice_edgeMass_le hε T hedge hleftNonzero hrightNonzero
    hterminal hweight hoverlap hrightDegree
  have hprime := G.primeFactorProduct_le
  have harithmetic : ratio * gcdSq * reciprocalSum * mainProduct ≤ 1 := by
    simpa only [ratio, gcdSq, reciprocalSum, mainProduct] using
      G.terminalArithmeticProduct_le_one hedge hleftNonzero hrightNonzero hrightDegree
  have hratioNonneg : 0 ≤ ratio := by
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  have hreciprocalNonneg : 0 ≤ reciprocalSum :=
    Finset.sum_nonneg fun e _ => by positivity
  have hmainNonneg : 0 ≤ mainProduct :=
    (Finset.prod_pos fun p hp => G.mainPrimeFactor_pos (G.primes_prime p hp)).le
  have hbaseNonneg : 0 ≤ (T : ℝ) ^ 2 * ratio * gcdSq * reciprocalSum := by
    positivity
  calc
    G.quality ≤ 2 * G.toWeightedGraph.anchorSlice.edgeMass *
        ∏ p ∈ G.primes, G.primeFactor p := hquality
    _ ≤ 2 * ((T : ℝ) ^ 2 * ratio * gcdSq * reciprocalSum) *
        (Real.exp 620 * mainProduct) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by
          simpa only [ratio, gcdSq, reciprocalSum] using hslice) (by norm_num)
      · exact hprime
      · exact G.primeFactorProduct_pos.le
      · exact mul_nonneg (by norm_num) hbaseNonneg
    _ = terminalQualityConstant * (T : ℝ) ^ 2 *
        (ratio * gcdSq * reciprocalSum * mainProduct) := by
      rw [terminalQualityConstant]
      ring
    _ ≤ terminalQualityConstant * (T : ℝ) ^ 2 * 1 := by
      apply mul_le_mul_of_nonneg_left harithmetic
      rw [terminalQualityConstant]
      positivity
    _ = terminalQualityConstant * (T : ℝ) ^ 2 := by ring

theorem quality_le_two_mul_terminalQualityConstant_mul_sq_mul_exp_neg
    (G : GraphData) {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (T : ℕ)
    (hT : 8 ≤ T)
    (hedge : 0 < G.toWeightedGraph.edgeMass)
    (hleftNonzero : ∀ v ∈ G.toWeightedGraph.left, v ≠ 0)
    (hrightNonzero : ∀ w ∈ G.toWeightedGraph.right, w ≠ 0)
    (hterminal : G.residualPrimes = ∅)
    (hweight : G.toWeightedGraph.weight = ReducedFractions.paperWeight ε)
    (hoverlap : ∀ e ∈ G.toWeightedGraph.edges,
      Overlap.overlapScale ε e.1 e.2 ≤ (T : ℝ) * e.1.gcd e.2)
    (hleftDegree : ∀ v ∈ G.toWeightedGraph.left,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.rightMass ≤
        G.toWeightedGraph.leftDegreeMass v)
    (hrightDegree : ∀ w ∈ G.toWeightedGraph.right,
      (9 / 10 : ℝ) * G.toWeightedGraph.density * G.toWeightedGraph.leftMass ≤
        G.toWeightedGraph.rightDegreeMass w)
    (hlarge : ∀ e ∈ G.toWeightedGraph.edges,
      4 ≤ Overlap.largePrimeSum (T : ℝ)
        (G.leftCofactor e.1) (G.rightCofactor e.2)) :
    G.quality ≤ 2 * terminalQualityConstant * (T : ℝ) ^ 2 *
      Real.exp (-(T : ℝ)) := by
  let ratio := ((G.leftStoredPart.totient : ℝ) / G.leftStoredPart) *
    ((G.rightStoredPart.totient : ℝ) / G.rightStoredPart)
  let gcdSq := (G.leftStoredPart.gcd G.rightStoredPart : ℝ) ^ 2
  let reciprocalSum := ∑ e ∈ G.toWeightedGraph.edges,
    1 / ((G.toWeightedGraph.maxLeftNeighbor e.2 : ℝ) *
      G.toWeightedGraph.maxRightVertex)
  let mainProduct := ∏ p ∈ G.primes, G.mainPrimeFactor p
  have halternative : ∀ e ∈ G.toWeightedGraph.edges,
      2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (G.leftCofactor e.1) ∨
        2 ≤ Overlap.largePrimeDivisorSum (T : ℝ) (G.rightCofactor e.2) := by
    intro e he
    have heLeft := G.toWeightedGraph.edge_fst_mem e he
    have heRight := G.toWeightedGraph.edge_snd_mem e he
    have hleftCofactor := G.leftCofactor_ne_zero heLeft (hleftNonzero _ heLeft)
    have hrightCofactor := G.rightCofactor_ne_zero heRight (hrightNonzero _ heRight)
    have hsplit := Overlap.largePrimeSum_le_divisorSums (T := (T : ℝ))
      hleftCofactor hrightCofactor
    have hedgeLarge := hlarge e he
    by_contra h
    push Not at h
    linarith
  have hquality := G.quality_le_two_mul_anchorSlice_mul_primeFactorProduct
    hedge hleftDegree hrightDegree
  have hslice := G.anchorSlice_edgeMass_le hε T hedge hleftNonzero hrightNonzero
    hterminal hweight hoverlap hrightDegree
  have hprime := G.primeFactorProduct_le
  have harithmetic : ratio * gcdSq * reciprocalSum * mainProduct ≤
      2 * Real.exp (-(T : ℝ)) := by
    simpa only [ratio, gcdSq, reciprocalSum, mainProduct] using
      G.terminalArithmeticProduct_le_two_mul_exp_neg T hT hedge hleftNonzero
        hrightNonzero hrightDegree halternative
  have hfactorPos := G.primeFactorProduct_pos
  have hbaseNonneg : 0 ≤ (T : ℝ) ^ 2 * ratio * gcdSq * reciprocalSum := by
    dsimp only [ratio, gcdSq, reciprocalSum]
    positivity
  calc
    G.quality ≤ 2 * G.toWeightedGraph.anchorSlice.edgeMass *
        ∏ p ∈ G.primes, G.primeFactor p := hquality
    _ ≤ 2 * ((T : ℝ) ^ 2 * ratio * gcdSq * reciprocalSum) *
        (Real.exp 620 * mainProduct) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (by
          simpa only [ratio, gcdSq, reciprocalSum] using hslice) (by norm_num)
      · exact hprime
      · exact hfactorPos.le
      · exact mul_nonneg (by norm_num) hbaseNonneg
    _ = terminalQualityConstant * (T : ℝ) ^ 2 *
        (ratio * gcdSq * reciprocalSum * mainProduct) := by
      rw [terminalQualityConstant]
      ring
    _ ≤ terminalQualityConstant * (T : ℝ) ^ 2 *
        (2 * Real.exp (-(T : ℝ))) := by
      apply mul_le_mul_of_nonneg_left harithmetic
      rw [terminalQualityConstant]
      positivity
    _ = 2 * terminalQualityConstant * (T : ℝ) ^ 2 *
        Real.exp (-(T : ℝ)) := by ring

lemma quality_eq_density_pow_nine_mul_edgeMass_of_primes_empty (G : GraphData)
    (hprimes : G.primes = ∅) (hedge : 0 < G.toWeightedGraph.edgeMass) :
    G.quality = G.toWeightedGraph.density ^ 9 * G.toWeightedGraph.edgeMass := by
  have hproduct : 0 <
      G.toWeightedGraph.leftMass * G.toWeightedGraph.rightMass :=
    lt_of_lt_of_le hedge G.toWeightedGraph.edgeMass_le_leftMass_mul_rightMass
  have hedgeEq := G.toWeightedGraph.density_mul_masses hproduct.ne'
  rw [quality, hprimes]
  simp only [Finset.prod_empty, mul_one]
  rw [← hedgeEq]
  ring

attribute [local irreducible] gcdGraphSmallLoss in
theorem exceptionalGraphData_edgeMass_le_of_firstAlternative
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (T : ℕ)
    (hTlarge : 10 ^ 2000 < T)
    (hedge : 0 < (exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass)
    (hdensity : 1 / (T : ℝ) ≤
      (exceptionalGraphData ε hε S T).toWeightedGraph.density)
    (L : GraphData)
    (hLG : IsGCDSubgraph L (exceptionalGraphData ε hε S T))
    (hterminal : L.residualPrimes = ∅)
    (hLedge : 0 < L.toWeightedGraph.edgeMass)
    (hLleft : ∀ v ∈ L.toWeightedGraph.left, v ≠ 0)
    (hLright : ∀ w ∈ L.toWeightedGraph.right, w ≠ 0)
    (hLleftDegree : ∀ v ∈ L.toWeightedGraph.left,
      (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.rightMass ≤
        L.toWeightedGraph.leftDegreeMass v)
    (hLrightDegree : ∀ w ∈ L.toWeightedGraph.right,
      (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.leftMass ≤
        L.toWeightedGraph.rightDegreeMass w)
    (hfirst : ((T : ℝ) / 10) ^ 50 *
      (exceptionalGraphData ε hε S T).toWeightedGraph.density *
      gcdGraphSmallLoss * (exceptionalGraphData ε hε S T).quality ≤ L.quality) :
    (exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass ≤
      firstAlternativeEdgeConstant / T := by
  let E := exceptionalGraphData ε hε S T
  let density := E.toWeightedGraph.density
  let edgeMass := E.toWeightedGraph.edgeMass
  let x : ℝ := T
  have hT : 1 ≤ T := by omega
  have hx : 0 < x := by positivity
  have hxOne : 1 ≤ x := by
    simpa only [x] using (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT)
  have hsmallLoss : 0 < gcdGraphSmallLoss := by
    rw [gcdGraphSmallLoss]
    positivity
  have hweight : L.toWeightedGraph.weight = ReducedFractions.paperWeight ε := by
    calc
      L.toWeightedGraph.weight = E.toWeightedGraph.weight := hLG.weight_eq
      _ = ReducedFractions.paperWeight ε := rfl
  have hoverlap : ∀ e ∈ L.toWeightedGraph.edges,
      Overlap.overlapScale ε e.1 e.2 ≤ (T : ℝ) * e.1.gcd e.2 := by
    intro e he
    have heE := hLG.edges_subset he
    have heExceptional := (mem_exceptionalGraphData_edges ε hε S T e.1 e.2).mp heE
    exact (heExceptional.2.2.1).le
  have hLquality : L.quality ≤ terminalQualityConstant * x ^ 2 := by
    simpa only [x] using L.quality_le_terminalQualityConstant_mul_sq hε T hLedge
      hLleft hLright hterminal hweight hoverlap hLleftDegree hLrightDegree
  have hEquality : E.quality = density ^ 9 * edgeMass := by
    exact E.quality_eq_density_pow_nine_mul_edgeMass_of_primes_empty rfl hedge
  have hgain : (x / 10) ^ 50 * gcdGraphSmallLoss * density ^ 10 * edgeMass ≤
      L.quality := by
    calc
      (x / 10) ^ 50 * gcdGraphSmallLoss * density ^ 10 * edgeMass =
          (x / 10) ^ 50 * density * gcdGraphSmallLoss * E.quality := by
        rw [hEquality]
        ring
      _ ≤ L.quality := by simpa only [x, E, density] using hfirst
  have hgainUpper : (x / 10) ^ 50 * gcdGraphSmallLoss * density ^ 10 * edgeMass ≤
      terminalQualityConstant * x ^ 2 := hgain.trans hLquality
  have hdensityPow : (1 / x) ^ 10 ≤ density ^ 10 := by
    exact pow_le_pow_left₀ (by positivity) (by simpa only [x, density, E] using hdensity) 10
  have hscale : x ^ 40 / 10 ^ 50 ≤ (x / 10) ^ 50 * density ^ 10 := by
    calc
      x ^ 40 / 10 ^ 50 = (x / 10) ^ 50 * (1 / x) ^ 10 := by
        field_simp
      _ ≤ (x / 10) ^ 50 * density ^ 10 :=
        mul_le_mul_of_nonneg_left hdensityPow (pow_nonneg (div_nonneg hx.le (by norm_num)) _)
  have hmain : (x ^ 40 / 10 ^ 50) * gcdGraphSmallLoss * edgeMass ≤
      terminalQualityConstant * x ^ 2 := by
    calc
      (x ^ 40 / 10 ^ 50) * gcdGraphSmallLoss * edgeMass ≤
          ((x / 10) ^ 50 * density ^ 10) * gcdGraphSmallLoss * edgeMass := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hscale hsmallLoss.le)
          (by exact E.toWeightedGraph.edgeMass_nonneg)
      _ = (x / 10) ^ 50 * gcdGraphSmallLoss * density ^ 10 * edgeMass := by ring
      _ ≤ terminalQualityConstant * x ^ 2 := hgainUpper
  have hcoefficientPos : 0 < (x ^ 40 / 10 ^ 50) * gcdGraphSmallLoss := by
    positivity
  have hedgeBound : edgeMass ≤
      (terminalQualityConstant * x ^ 2) /
        ((x ^ 40 / 10 ^ 50) * gcdGraphSmallLoss) := by
    rw [le_div_iff₀ hcoefficientPos]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hconstantNonneg : 0 ≤ firstAlternativeEdgeConstant := by
    rw [firstAlternativeEdgeConstant, terminalQualityConstant]
    positivity
  calc
    edgeMass ≤ (terminalQualityConstant * x ^ 2) /
        ((x ^ 40 / 10 ^ 50) * gcdGraphSmallLoss) := hedgeBound
    _ = firstAlternativeEdgeConstant / x ^ 38 := by
      rw [firstAlternativeEdgeConstant]
      field_simp
    _ ≤ firstAlternativeEdgeConstant / x := by
      have hxpow : x ≤ x ^ 38 := le_self_pow₀ hxOne (by norm_num)
      exact div_le_div_of_nonneg_left hconstantNonneg hx hxpow
    _ = firstAlternativeEdgeConstant / T := rfl

private lemma pow_twelve_mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) :
    x ^ 12 * Real.exp (-x) ≤ 479001600 := by
  have hseries := Real.pow_div_factorial_le_exp x hx 12
  have hfactorial : (0 : ℝ) < 479001600 := by norm_num
  have hpow : x ^ 12 ≤ 479001600 * Real.exp x := by
    have h := (div_le_iff₀ hfactorial).mp (by norm_num at hseries ⊢; exact hseries)
    nlinarith
  calc
    x ^ 12 * Real.exp (-x) ≤
        (479001600 * Real.exp x) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = 479001600 := by
      rw [mul_assoc, ← Real.exp_add]
      norm_num

attribute [local irreducible] gcdGraphSmallLoss in
theorem exceptionalGraphData_edgeMass_le_of_secondAlternative
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (T : ℕ)
    (hTlarge : 10 ^ 2000 < T)
    (hedge : 0 < (exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass)
    (hdensity : 1 / (T : ℝ) ≤
      (exceptionalGraphData ε hε S T).toWeightedGraph.density)
    (L : GraphData)
    (hLG : IsGCDSubgraph L (exceptionalGraphData ε hε S T))
    (hterminal : L.residualPrimes = ∅)
    (hLedge : 0 < L.toWeightedGraph.edgeMass)
    (hLleft : ∀ v ∈ L.toWeightedGraph.left, v ≠ 0)
    (hLright : ∀ w ∈ L.toWeightedGraph.right, w ≠ 0)
    (hLleftDegree : ∀ v ∈ L.toWeightedGraph.left,
      (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.rightMass ≤
        L.toWeightedGraph.leftDegreeMass v)
    (hLrightDegree : ∀ w ∈ L.toWeightedGraph.right,
      (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.leftMass ≤
        L.toWeightedGraph.rightDegreeMass w)
    (hsecond : gcdGraphSmallLoss / 2 *
      (exceptionalGraphData ε hε S T).quality ≤ L.quality)
    (hlarge : ∀ e ∈ L.toWeightedGraph.edges,
      4 ≤ Overlap.largePrimeSum (T : ℝ)
        (L.leftCofactor e.1) (L.rightCofactor e.2)) :
    (exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass ≤
      secondAlternativeEdgeConstant / T := by
  let E := exceptionalGraphData ε hε S T
  let density := E.toWeightedGraph.density
  let edgeMass := E.toWeightedGraph.edgeMass
  let x : ℝ := T
  have hT : 8 ≤ T := by omega
  have hx : 0 < x := by positivity
  have hsmallLoss : 0 < gcdGraphSmallLoss := by
    rw [gcdGraphSmallLoss]
    positivity
  have hweight : L.toWeightedGraph.weight = ReducedFractions.paperWeight ε := by
    calc
      L.toWeightedGraph.weight = E.toWeightedGraph.weight := hLG.weight_eq
      _ = ReducedFractions.paperWeight ε := rfl
  have hoverlap : ∀ e ∈ L.toWeightedGraph.edges,
      Overlap.overlapScale ε e.1 e.2 ≤ (T : ℝ) * e.1.gcd e.2 := by
    intro e he
    have heE := hLG.edges_subset he
    have heExceptional := (mem_exceptionalGraphData_edges ε hε S T e.1 e.2).mp heE
    exact (heExceptional.2.2.1).le
  have hLquality : L.quality ≤
      2 * terminalQualityConstant * x ^ 2 * Real.exp (-x) := by
    simpa only [x] using
      L.quality_le_two_mul_terminalQualityConstant_mul_sq_mul_exp_neg
        hε T hT hLedge hLleft hLright hterminal hweight hoverlap
        hLleftDegree hLrightDegree hlarge
  have hEquality : E.quality = density ^ 9 * edgeMass := by
    exact E.quality_eq_density_pow_nine_mul_edgeMass_of_primes_empty rfl hedge
  have hgain : gcdGraphSmallLoss / 2 * density ^ 9 * edgeMass ≤ L.quality := by
    calc
      gcdGraphSmallLoss / 2 * density ^ 9 * edgeMass =
          gcdGraphSmallLoss / 2 * E.quality := by rw [hEquality]; ring
      _ ≤ L.quality := by simpa only [E] using hsecond
  have hgainUpper : gcdGraphSmallLoss / 2 * density ^ 9 * edgeMass ≤
      2 * terminalQualityConstant * x ^ 2 * Real.exp (-x) :=
    hgain.trans hLquality
  have hdensityPow : (1 / x) ^ 9 ≤ density ^ 9 := by
    exact pow_le_pow_left₀ (by positivity)
      (by simpa only [x, density, E] using hdensity) 9
  have hmain : gcdGraphSmallLoss / 2 * (1 / x) ^ 9 * edgeMass ≤
      2 * terminalQualityConstant * x ^ 2 * Real.exp (-x) := by
    calc
      gcdGraphSmallLoss / 2 * (1 / x) ^ 9 * edgeMass ≤
          gcdGraphSmallLoss / 2 * density ^ 9 * edgeMass := by
        apply mul_le_mul_of_nonneg_right
        · apply mul_le_mul_of_nonneg_left hdensityPow
          positivity
        · exact E.toWeightedGraph.edgeMass_nonneg
      _ ≤ 2 * terminalQualityConstant * x ^ 2 * Real.exp (-x) := hgainUpper
  have hcoefficientPos : 0 < gcdGraphSmallLoss / 2 * (1 / x) ^ 9 := by
    positivity
  have hedgeBound : edgeMass ≤
      (2 * terminalQualityConstant * x ^ 2 * Real.exp (-x)) /
        (gcdGraphSmallLoss / 2 * (1 / x) ^ 9) := by
    rw [le_div_iff₀ hcoefficientPos]
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hmain
  have hdecay : x ^ 11 * Real.exp (-x) ≤ 479001600 / x := by
    apply (le_div_iff₀ hx).2
    calc
      x ^ 11 * Real.exp (-x) * x = x ^ 12 * Real.exp (-x) := by ring
      _ ≤ 479001600 := pow_twelve_mul_exp_neg_le x hx.le
  have hconstantNonneg : 0 ≤ 4 * terminalQualityConstant / gcdGraphSmallLoss := by
    rw [terminalQualityConstant]
    positivity
  calc
    edgeMass ≤
        (2 * terminalQualityConstant * x ^ 2 * Real.exp (-x)) /
          (gcdGraphSmallLoss / 2 * (1 / x) ^ 9) := hedgeBound
    _ = (4 * terminalQualityConstant / gcdGraphSmallLoss) *
        (x ^ 11 * Real.exp (-x)) := by
      field_simp
      ring
    _ ≤ (4 * terminalQualityConstant / gcdGraphSmallLoss) * (479001600 / x) :=
      mul_le_mul_of_nonneg_left hdecay hconstantNonneg
    _ = secondAlternativeEdgeConstant / x := by
      rw [secondAlternativeEdgeConstant]
      ring
    _ = secondAlternativeEdgeConstant / T := rfl

theorem exists_goodGCDSubgraph_with_firstAlternativeEdgeBound
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (T : ℕ)
    (hS : ∀ q ∈ S, 1 ≤ q)
    (hTlarge : 10 ^ 2000 < T)
    (hedge : 0 < (exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass)
    (hdensity : 1 / (T : ℝ) ≤
      (exceptionalGraphData ε hε S T).toWeightedGraph.density) :
    ∃ L : GraphData,
      IsGCDSubgraph L (exceptionalGraphData ε hε S T) ∧
      L.residualPrimes = ∅ ∧
      0 < L.toWeightedGraph.edgeMass ∧
      (∀ v ∈ L.toWeightedGraph.left, v ≠ 0) ∧
      (∀ w ∈ L.toWeightedGraph.right, w ≠ 0) ∧
      (∀ v ∈ L.toWeightedGraph.left,
        (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.rightMass ≤
          L.toWeightedGraph.leftDegreeMass v) ∧
      (∀ w ∈ L.toWeightedGraph.right,
        (9 / 10 : ℝ) * L.toWeightedGraph.density * L.toWeightedGraph.leftMass ≤
          L.toWeightedGraph.rightDegreeMass w) ∧
      ((exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass ≤
          firstAlternativeEdgeConstant / T ∨
        (gcdGraphSmallLoss / 2 * (exceptionalGraphData ε hε S T).quality ≤ L.quality ∧
          ∀ e ∈ L.toWeightedGraph.edges,
            4 ≤ Overlap.largePrimeSum (T : ℝ)
              (L.leftCofactor e.1) (L.rightCofactor e.2))) := by
  let E := exceptionalGraphData ε hε S T
  have hleftNonzero := exceptionalGraphData_left_nonzero ε hε S T hS
  have hrightNonzero := exceptionalGraphData_right_nonzero ε hε S T hS
  have hlarge : ∀ e ∈ E.toWeightedGraph.edges,
      exceptionalPrimeThreshold ≤ Overlap.largePrimeSum (T : ℝ) e.1 e.2 := by
    intro e he
    exact ((mem_exceptionalGraphData_edges ε hε S T e.1 e.2).mp he).2.2.2
  obtain ⟨L, hLE, hterminal, hLedge, hLleft, hLright,
      hLleftDegree, hLrightDegree, hcase⟩ :=
    E.exists_goodGCDSubgraph T rfl hedge hleftNonzero hrightNonzero hTlarge hlarge
  refine ⟨L, hLE, hterminal, hLedge, hLleft, hLright,
    hLleftDegree, hLrightDegree, ?_⟩
  rcases hcase with hfirst | hsecond
  · apply Or.inl
    apply exceptionalGraphData_edgeMass_le_of_firstAlternative hε S T hTlarge hedge
      hdensity L hLE hterminal hLedge hLleft hLright hLleftDegree hLrightDegree
    simpa only [gcdGraphSmallLoss] using hfirst
  · apply Or.inr
    simpa only [gcdGraphSmallLoss] using hsecond

theorem exceptionalGraphData_edgeMass_le
    {ε : ℕ → ℝ} (hε : ∀ n, 0 ≤ ε n) (S : Finset ℕ) (T : ℕ)
    (hS : ∀ q ∈ S, 1 ≤ q)
    (hTlarge : 10 ^ 2000 < T)
    (hleftMass : (exceptionalGraphData ε hε S T).toWeightedGraph.leftMass ≤ 3 / 2)
    (hrightMass : (exceptionalGraphData ε hε S T).toWeightedGraph.rightMass ≤ 3 / 2) :
    (exceptionalGraphData ε hε S T).toWeightedGraph.edgeMass ≤
      exceptionalEdgeConstant / T := by
  let E := exceptionalGraphData ε hε S T
  let W := E.toWeightedGraph
  let x : ℝ := T
  have hx : 0 < x := by
    simpa only [x] using (show (0 : ℝ) < (T : ℝ) by exact_mod_cast (show 0 < T by omega))
  have hfirstNonneg : 0 ≤ firstAlternativeEdgeConstant := by
    rw [firstAlternativeEdgeConstant, terminalQualityConstant, gcdGraphSmallLoss]
    positivity
  have hsecondNonneg : 0 ≤ secondAlternativeEdgeConstant := by
    rw [secondAlternativeEdgeConstant, terminalQualityConstant, gcdGraphSmallLoss]
    positivity
  have htotalNonneg : 0 ≤ exceptionalEdgeConstant := by
    rw [exceptionalEdgeConstant]
    positivity
  have hbaseLe : (9 / 4 : ℝ) ≤ exceptionalEdgeConstant := by
    rw [exceptionalEdgeConstant]
    linarith
  have hfirstLe : firstAlternativeEdgeConstant ≤ exceptionalEdgeConstant := by
    rw [exceptionalEdgeConstant]
    linarith
  have hsecondLe : secondAlternativeEdgeConstant ≤ exceptionalEdgeConstant := by
    rw [exceptionalEdgeConstant]
    linarith
  by_cases hedgeZero : W.edgeMass = 0
  · rw [hedgeZero]
    exact div_nonneg htotalNonneg hx.le
  have hedge : 0 < W.edgeMass := lt_of_le_of_ne W.edgeMass_nonneg (Ne.symm hedgeZero)
  by_cases hdensity : 1 / x ≤ W.density
  · obtain ⟨L, hLE, hterminal, hLedge, hLleft, hLright,
        hLleftDegree, hLrightDegree, hcase⟩ :=
      exists_goodGCDSubgraph_with_firstAlternativeEdgeBound hε S T hS hTlarge
        (by simpa only [W, E] using hedge)
        (by simpa only [x, W, E] using hdensity)
    rcases hcase with hfirst | hsecond
    · calc
        W.edgeMass ≤ firstAlternativeEdgeConstant / T := by
          simpa only [W, E] using hfirst
        _ ≤ exceptionalEdgeConstant / T :=
          div_le_div_of_nonneg_right hfirstLe hx.le
    · have hbound := exceptionalGraphData_edgeMass_le_of_secondAlternative
          hε S T hTlarge (by simpa only [W, E] using hedge)
          (by simpa only [x, W, E] using hdensity) L hLE hterminal hLedge
          hLleft hLright hLleftDegree hLrightDegree hsecond.1 hsecond.2
      calc
        W.edgeMass ≤ secondAlternativeEdgeConstant / T := by
          simpa only [W, E] using hbound
        _ ≤ exceptionalEdgeConstant / T :=
          div_le_div_of_nonneg_right hsecondLe hx.le
  · have hdensity' : W.density ≤ 1 / x := (lt_of_not_ge hdensity).le
    have hproduct : 0 < W.leftMass * W.rightMass :=
      lt_of_lt_of_le hedge W.edgeMass_le_leftMass_mul_rightMass
    have hmasses : W.leftMass * W.rightMass ≤ 9 / 4 := by
      have hleftNonneg := W.leftMass_nonneg
      have hrightNonneg := W.rightMass_nonneg
      have hleftMass' : W.leftMass ≤ 3 / 2 := by simpa only [W, E] using hleftMass
      have hrightMass' : W.rightMass ≤ 3 / 2 := by simpa only [W, E] using hrightMass
      calc
        W.leftMass * W.rightMass ≤ (3 / 2 : ℝ) * (3 / 2 : ℝ) :=
          mul_le_mul hleftMass' hrightMass' hrightNonneg (by norm_num)
        _ = 9 / 4 := by norm_num
    have hedgeEq := W.density_mul_masses hproduct.ne'
    calc
      W.edgeMass = W.density * (W.leftMass * W.rightMass) := by
        rw [← hedgeEq]
        ring
      _ ≤ (1 / x) * (9 / 4) := by
        apply mul_le_mul hdensity' hmasses
        · exact mul_nonneg W.leftMass_nonneg W.rightMass_nonneg
        · positivity
      _ = (9 / 4) / x := by ring
      _ ≤ exceptionalEdgeConstant / x := by
        exact div_le_div_of_nonneg_right hbaseLe hx.le
      _ = exceptionalEdgeConstant / T := rfl

end GraphData

end

end Submission.GCDGraph
