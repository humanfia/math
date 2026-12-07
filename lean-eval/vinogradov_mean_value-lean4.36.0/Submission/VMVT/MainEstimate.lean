import Submission.VMVT.Padic.Iteration

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Submission.VMVT

open Padic
open LeanEval.NumberTheory.VinogradovMeanValue

def monomialSystem (k : ℕ) : Fin k → Polynomial ℤ :=
  fun j => Polynomial.X ^ (j.1 + 1)

lemma monomialSystem_spaced (p c k : ℕ) [Fact p.Prime] :
    SpacedSystem p c k (monomialSystem k) := by
  intro j
  simp [monomialSystem, Polynomial.map_pow]

def intervalSupport (X : ℕ) : Finset ℤ :=
  (Finset.Icc 1 X).map Nat.castEmbedding

def intervalCoeff (X : ℕ) : Coeff :=
  Finsupp.onFinset (intervalSupport X)
    (fun n => if n ∈ intervalSupport X then 1 else 0) (by simp)

lemma intervalCoeff_apply (X : ℕ) (n : ℤ) :
    intervalCoeff X n = if n ∈ intervalSupport X then 1 else 0 := by
  rfl

lemma intervalCoeff_support (X : ℕ) :
    (intervalCoeff X).support = intervalSupport X := by
  ext n
  simp [intervalCoeff_apply]

lemma intervalCoeff_massSq (X : ℕ) : massSq (intervalCoeff X) = X := by
  rw [massSq, intervalCoeff_support]
  simp only [intervalSupport, Finset.sum_map,
    Nat.castEmbedding_apply, intervalCoeff_apply]
  calc
    (∑ x ∈ Finset.Icc 1 X,
      ‖if (x : ℤ) ∈ intervalSupport X then (1 : ℂ) else (0 : ℂ)‖ ^ 2) =
        ∑ _x ∈ Finset.Icc 1 X, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : 1 ≤ x ∧ x ≤ X := Finset.mem_Icc.mp hx
      simp [intervalSupport, hx']
    _ = X := by simp [Nat.card_Icc]

lemma intervalSupport_eq_of_cast_eq (p H X : ℕ) [Fact p.Prime]
    (hX : X < p ^ H) {n m : ℤ} (hn : n ∈ intervalSupport X)
    (hm : m ∈ intervalSupport X) (hcast : (n : ZMod (p ^ H)) = m) : n = m := by
  rcases Finset.mem_map.mp hn with ⟨x, hx, rfl⟩
  rcases Finset.mem_map.mp hm with ⟨y, hy, rfl⟩
  have hxy := Padic.eq_of_modEq_of_mem_Icc p H X x y hx hy hX (by simpa using hcast)
  exact congrArg (fun z : ℕ => (z : ℤ)) hxy

lemma intervalCoeff_residueMassSq (p H X : ℕ) [Fact p.Prime]
    (hX : X < p ^ H) (ξ : ZMod (p ^ H)) {n : ℤ}
    (hn : n ∈ intervalSupport X) (hnξ : (n : ZMod (p ^ H)) = ξ) :
    residueMassSq p H (intervalCoeff X) ξ = 1 := by
  have hfilter : (intervalCoeff X).support.filter
      (fun m : ℤ => (m : ZMod (p ^ H)) = ξ) = {n} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hmξ⟩
      exact intervalSupport_eq_of_cast_eq p H X hX
        (intervalCoeff_support X ▸ hm) hn (hmξ.trans hnξ.symm)
    · rintro rfl
      exact ⟨intervalCoeff_support X ▸ hn, hnξ⟩
  rw [residueMassSq, hfilter]
  simp [intervalCoeff_apply, hn]

lemma intervalCoeff_residueTerm (p B H s k X : ℕ) [Fact p.Prime]
    (hX : X < p ^ H) (ξ : ZMod (p ^ H)) :
    residueMassSq p H (intervalCoeff X) ξ *
        padicAverage p B k (fun α =>
          ‖normalizedResidueSum p B H k (intervalCoeff X)
            (monomialSystem k) α ξ‖ ^ (2 * s)) =
      residueMassSq p H (intervalCoeff X) ξ := by
  by_cases hzero : residueMassSq p H (intervalCoeff X) ξ = 0
  · simp [hzero]
  have hfilter : ((intervalCoeff X).support.filter
      (fun n : ℤ => (n : ZMod (p ^ H)) = ξ)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [residueMassSq, hempty] at hzero
    simp at hzero
  obtain ⟨n, hnFilter⟩ := hfilter
  obtain ⟨hn, hnξ⟩ := Finset.mem_filter.mp hnFilter
  have hnSupport : n ∈ intervalSupport X := intervalCoeff_support X ▸ hn
  have hmass : residueMassSq p H (intervalCoeff X) ξ = 1 :=
    intervalCoeff_residueMassSq p H X hX ξ hnSupport hnξ
  rw [hmass]
  have hfilterEq : (intervalCoeff X).support.filter
      (fun m : ℤ => (m : ZMod (p ^ H)) = ξ) = {n} := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hm, hmξ⟩
      exact intervalSupport_eq_of_cast_eq p H X hX
        (intervalCoeff_support X ▸ hm) hnSupport (hmξ.trans hnξ.symm)
    · rintro rfl
      exact ⟨hn, hnξ⟩
  simp only [one_mul]
  have hnorm : ∀ α : Fin k → ZMod (p ^ B),
      ‖normalizedResidueSum p B H k (intervalCoeff X)
        (monomialSystem k) α ξ‖ = 1 := by
    intro α
    rw [normalizedResidueSum, if_neg (by rw [hmass]; norm_num),
      residueNumerator, hfilterEq]
    simp [intervalCoeff_apply, hnSupport, hmass, phaseChar]
  simp [padicAverage, hnorm]

lemma intervalCoeff_Ures_eq_one (p H s k X : ℕ) [Fact p.Prime]
    (hXpos : 0 < X) (hX : X < p ^ H) :
    Ures p (k * H) H s k (intervalCoeff X) (monomialSystem k) = 1 := by
  rw [Ures, if_neg]
  · rw [intervalCoeff_massSq]
    simp_rw [intervalCoeff_residueTerm p (k * H) H s k X hX]
    rw [sum_residueMassSq, intervalCoeff_massSq]
    field_simp
  · rw [intervalCoeff_massSq]
    exact_mod_cast hXpos.ne'


noncomputable def leastPowerAbove (p X : ℕ) [Fact p.Prime] : ℕ :=
  Nat.find (pow_unbounded_of_one_lt X (Fact.out : p.Prime).one_lt)

theorem leastPowerAbove_spec (p X : ℕ) [Fact p.Prime] :
    X < p ^ leastPowerAbove p X ∧
      (0 < leastPowerAbove p X → p ^ (leastPowerAbove p X - 1) ≤ X) := by
  let hexists : ∃ h : ℕ, X < p ^ h :=
    pow_unbounded_of_one_lt X (Fact.out : p.Prime).one_lt
  have hfind : leastPowerAbove p X = Nat.find hexists := by
    rfl
  constructor
  · rw [hfind]
    exact Nat.find_spec hexists
  · intro hpos
    rw [hfind] at hpos ⊢
    exact le_of_not_gt (Nat.find_min hexists (by omega))

def singletonScale (p k B₀ X : ℕ) [Fact p.Prime] : ℕ :=
  max (leastPowerAbove p X) (Nat.ceil (B₀ / (k : ℝ)))

def transferDepth (k H : ℕ) : ℕ :=
  k * H

theorem transferDepth_ge (p k B₀ X : ℕ) [Fact p.Prime] (hk : 0 < k) :
    B₀ ≤ transferDepth k (singletonScale p k B₀ X) := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hceil : (B₀ : ℝ) / k ≤ Nat.ceil (B₀ / (k : ℝ)) := Nat.le_ceil _
  have hthresholdReal : (B₀ : ℝ) ≤ k * Nat.ceil (B₀ / (k : ℝ)) := by
    simpa [mul_comm] using (div_le_iff₀ hkreal).mp hceil
  have hthreshold : B₀ ≤ k * Nat.ceil (B₀ / (k : ℝ)) := by
    exact_mod_cast hthresholdReal
  exact hthreshold.trans (Nat.mul_le_mul_left k (le_max_right _ _))

theorem ceil_transferDepth_div (k H : ℕ) (hk : 0 < k) :
    Nat.ceil (transferDepth k H / (k : ℝ)) = H := by
  have hkreal : (0 : ℝ) < k := by exact_mod_cast hk
  have hquotient : ((transferDepth k H : ℕ) : ℝ) / k = H := by
    dsimp [transferDepth]
    push_cast
    field_simp
  rw [hquotient]
  exact Nat.ceil_natCast H

theorem pow_singletonScale_gt (p k B₀ X : ℕ) [Fact p.Prime] :
    X < p ^ singletonScale p k B₀ X := by
  have hleast := (leastPowerAbove_spec p X).1
  exact hleast.trans_le
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_max_left _ _))

theorem pow_singletonScale_le_const_mul (p k B₀ : ℕ) [Fact p.Prime] :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ X : ℕ, 1 ≤ X →
      (p ^ singletonScale p k B₀ X : ℕ) ≤ C₀ * X := by
  let thresholdScale := Nat.ceil (B₀ / (k : ℝ))
  let C₀ : ℝ := p ^ (thresholdScale + 1)
  refine ⟨C₀, by positivity, ?_⟩
  intro X hX
  let h := leastPowerAbove p X
  have hspec := leastPowerAbove_spec p X
  have hspecH : X < p ^ h ∧ (0 < h → p ^ (h - 1) ≤ X) := by
    simpa only [h] using hspec
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hnatural : p ^ singletonScale p k B₀ X ≤ p ^ (thresholdScale + 1) * X := by
    rcases le_total h thresholdScale with hle | hge
    · rw [show singletonScale p k B₀ X = thresholdScale by
        exact max_eq_right hle]
      have hpow : p ^ thresholdScale ≤ p ^ (thresholdScale + 1) :=
        Nat.pow_le_pow_right hp (by omega)
      exact hpow.trans (Nat.le_mul_of_pos_right _ hX)
    · rw [show singletonScale p k B₀ X = h by
        exact max_eq_left hge]
      have hhpos : 0 < h := by
        by_contra hzero
        have : h = 0 := Nat.eq_zero_of_not_pos hzero
        rw [this] at hspecH
        simp at hspecH
        omega
      have hpred : p ^ (h - 1) ≤ X := hspecH.2 hhpos
      have hpThreshold : p ≤ p ^ (thresholdScale + 1) := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right hp (show 1 ≤ thresholdScale + 1 by omega)
      calc
        p ^ h = p ^ (h - 1) * p := (Nat.pow_pred_mul hhpos).symm
        _ ≤ X * p := Nat.mul_le_mul_right p hpred
        _ ≤ X * p ^ (thresholdScale + 1) := Nat.mul_le_mul_left X hpThreshold
        _ = p ^ (thresholdScale + 1) * X := Nat.mul_comm _ _
  dsimp [C₀]
  exact_mod_cast hnatural

noncomputable def intervalSupportEmbedding (X : ℕ) :
    Finset.Icc 1 X ↪ (intervalCoeff X).support where
  toFun x := ⟨(x.1 : ℤ), by
    rw [intervalCoeff_support]
    simp only [intervalSupport, Finset.mem_map, Nat.castEmbedding_apply]
    exact ⟨x.1, x.2, rfl⟩⟩
  inj' := by
    intro x y hxy
    apply Subtype.ext
    have hxyInt := congrArg Subtype.val hxy
    change (x.1 : ℤ) = (y.1 : ℤ) at hxyInt
    exact Int.ofNat_injective hxyInt

noncomputable def intervalTupleEmbedding (s X : ℕ) :
    ((Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X)) ↪
      ((Fin s → (intervalCoeff X).support) ×
        (Fin s → (intervalCoeff X).support)) where
  toFun q :=
    (fun i => intervalSupportEmbedding X (q.1 i),
      fun i => intervalSupportEmbedding X (q.2 i))
  inj' := by
    intro q r hqr
    apply Prod.ext
    · funext i
      exact (intervalSupportEmbedding X).injective
        (congrFun (congrArg Prod.fst hqr) i)
    · funext i
      exact (intervalSupportEmbedding X).injective
        (congrFun (congrArg Prod.snd hqr) i)

lemma polyEvalMod_monomialSystem (p B k : ℕ) [Fact p.Prime]
    (j : Fin k) (n : ℕ) :
    polyEvalMod (p ^ B) (monomialSystem k j) n =
      ((n ^ (j.1 + 1) : ℕ) : ZMod (p ^ B)) := by
  simp [polyEvalMod, monomialSystem]

theorem exactSolution_is_modular (p B s k X : ℕ) [Fact p.Prime]
    (q : (Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X))
    (hq : ∀ j ≤ k, ∑ i, (q.1 i).1 ^ j = ∑ i, (q.2 i).1 ^ j) :
    modularFrequency p B s k (intervalCoeff X) (monomialSystem k)
      (intervalTupleEmbedding s X q).1 (intervalTupleEmbedding s X q).2 = 0 := by
  funext j
  simp only [modularFrequency, Pi.zero_apply, sub_eq_zero]
  change (∑ i, polyEvalMod (p ^ B) (monomialSystem k j) ((q.1 i).1 : ℤ)) =
    ∑ i, polyEvalMod (p ^ B) (monomialSystem k j) ((q.2 i).1 : ℤ)
  simp_rw [polyEvalMod_monomialSystem]
  simpa using congrArg (fun n : ℕ => (n : ZMod (p ^ B)))
    (hq (j.1 + 1) (by omega))

def intervalModularSolutions (p B s k X : ℕ) [Fact p.Prime] :
    Finset ((Fin s → (intervalCoeff X).support) ×
      (Fin s → (intervalCoeff X).support)) :=
  Finset.univ.filter fun q =>
    modularFrequency p B s k (intervalCoeff X) (monomialSystem k) q.1 q.2 = 0

theorem solutionCount_le_intervalModularSolutions_card
    (p B s k X : ℕ) [Fact p.Prime] :
    solutionCount s k X ≤ (intervalModularSolutions p B s k X).card := by
  let exactSolutions : Finset
      ((Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X)) :=
    {(x, y) : (Fin s → Finset.Icc 1 X) × (Fin s → Finset.Icc 1 X) |
      ∀ j ≤ k, ∑ i, (x i).1 ^ j = ∑ i, (y i).1 ^ j}
  have hsubset : exactSolutions.map (intervalTupleEmbedding s X) ⊆
      intervalModularSolutions p B s k X := by
    intro q hq
    rcases Finset.mem_map.mp hq with ⟨r, hr, rfl⟩
    unfold intervalModularSolutions
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, exactSolution_is_modular p B s k X r (by
      simpa only [exactSolutions, Finset.mem_filter, Finset.mem_univ, true_and] using hr)⟩
  calc
    solutionCount s k X = exactSolutions.card := rfl
    _ = (exactSolutions.map (intervalTupleEmbedding s X)).card :=
      (Finset.card_map _).symm
    _ ≤ (intervalModularSolutions p B s k X).card :=
      Finset.card_le_card hsubset

lemma intervalCoeff_solution_weight (s X : ℕ)
    (q : (Fin s → (intervalCoeff X).support) ×
      (Fin s → (intervalCoeff X).support)) :
    (∏ i, intervalCoeff X (q.1 i).1) *
      conj (∏ i, intervalCoeff X (q.2 i).1) = 1 := by
  have hcoeff : ∀ n : (intervalCoeff X).support, intervalCoeff X n.1 = 1 := by
    intro n
    have hn : n.1 ∈ intervalSupport X := intervalCoeff_support X ▸ n.2
    simp [intervalCoeff_apply, hn]
  simp_rw [hcoeff]
  simp

theorem intervalCoeff_weightedSolutionSum
    (p B s k X : ℕ) [Fact p.Prime] :
    weightedSolutionSum p B s k (intervalCoeff X) (monomialSystem k) =
      (((X : ℝ)⁻¹ ^ s * (intervalModularSolutions p B s k X).card : ℝ) : ℂ) := by
  unfold weightedSolutionSum
  rw [intervalCoeff_massSq]
  have hsum :
      (∑ x : Fin s → (intervalCoeff X).support,
        ∑ y : Fin s → (intervalCoeff X).support,
          if modularFrequency p B s k (intervalCoeff X) (monomialSystem k) x y = 0 then
            (∏ i, intervalCoeff X (x i).1) * conj (∏ i, intervalCoeff X (y i).1)
          else 0) =
        ((intervalModularSolutions p B s k X).card : ℂ) := by
    simp_rw [show ∀ x : Fin s → (intervalCoeff X).support,
        ∀ y : Fin s → (intervalCoeff X).support,
        (∏ i, intervalCoeff X (x i).1) * conj (∏ i, intervalCoeff X (y i).1) = 1
      from fun x y => intervalCoeff_solution_weight s X (x, y)]
    rw [← Fintype.sum_prod_type']
    simp [intervalModularSolutions] at *
  rw [hsum]
  push_cast
  rfl

theorem intervalCoeff_U_eq_card (p B s k X : ℕ) [Fact p.Prime] :
    U p B s k (intervalCoeff X) (monomialSystem k) =
      (X : ℝ)⁻¹ ^ s * (intervalModularSolutions p B s k X).card := by
  apply Complex.ofReal_injective
  rw [Padic.U_eq_weightedSolutionSum]
  exact intervalCoeff_weightedSolutionSum p B s k X

theorem solutionCount_le_pow_mul_U
    (p B s k X : ℕ) [Fact p.Prime] (hX : 1 ≤ X) :
    (solutionCount s k X : ℝ) ≤
      (X : ℝ) ^ s * U p B s k (intervalCoeff X) (monomialSystem k) := by
  rw [intervalCoeff_U_eq_card]
  have hcard := solutionCount_le_intervalModularSolutions_card p B s k X
  have hcardReal : (solutionCount s k X : ℝ) ≤
      (intervalModularSolutions p B s k X).card := by
    exact_mod_cast hcard
  calc
    (solutionCount s k X : ℝ) ≤
        (intervalModularSolutions p B s k X).card := hcardReal
    _ = (X : ℝ) ^ s *
        ((X : ℝ)⁻¹ ^ s * (intervalModularSolutions p B s k X).card) := by
      have hXne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
      rw [← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero s hXne), one_mul]

theorem J_le_pow_mul_U
    (p B s k X : ℕ) [Fact p.Prime] (hX : 1 ≤ X) :
    J s k X ≤
      (X : ℝ) ^ s * U p B s k (intervalCoeff X) (monomialSystem k) := by
  rw [← solutionCount_cast]
  exact solutionCount_le_pow_mul_U p B s k X hX

theorem critical_estimate (k : ℕ) (ε : ℝ) (hk : 0 < k) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      J (criticalIndex k) k X ≤ C * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) := by
  obtain ⟨p, hp, hkp⟩ := exists_prime_gt k
  letI : Fact p.Prime := ⟨hp⟩
  have hkReal : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C₁, B₀, hC₁, hconcentration⟩ :=
    Padic.critical_concentration p k hk hkp
      (ε / (k : ℝ)) 1 (div_pos hε hkReal) zero_lt_one
  obtain ⟨C₀, hC₀, hscale⟩ := pow_singletonScale_le_const_mul p k B₀
  refine ⟨C₁ * C₀ ^ ε,
    mul_nonneg hC₁ (Real.rpow_nonneg hC₀ ε), ?_⟩
  intro X hX
  let H := singletonScale p k B₀ X
  let B := transferDepth k H
  let c := Nat.ceil ((1 : ℝ) * B)
  have hXpos : 0 < X := by omega
  have hXlt : X < p ^ H := by
    simpa only [H] using pow_singletonScale_gt p k B₀ X
  have hcoeff : intervalCoeff X ≠ 0 := by
    intro hzero
    have happly := congrArg (fun γ : Coeff => γ 1) hzero
    simp [intervalCoeff_apply, intervalSupport, hX] at happly
  have hadmissible : BaseAdmissible p c k (intervalCoeff X) (monomialSystem k) := {
    degree_pos := hk
    degree_lt_prime := hkp
    spaced := monomialSystem_spaced p c k
    coeff_ne_zero := hcoeff }
  have hB : B₀ ≤ B := by
    simpa only [B, H] using transferDepth_ge p k B₀ X hk
  have hspacing : Nat.ceil ((1 : ℝ) * B) ≤ c := by
    exact le_rfl
  have hU := hconcentration B c (intervalCoeff X) (monomialSystem k)
    hB hspacing hadmissible
  have hceil : Nat.ceil (B / (k : ℝ)) = H := by
    simpa only [B] using ceil_transferDepth_div k H hk
  have hUres : Ures p B (Nat.ceil (B / (k : ℝ))) (criticalIndex k) k
      (intervalCoeff X) (monomialSystem k) = 1 := by
    rw [hceil]
    simpa only [B, transferDepth] using
      intervalCoeff_Ures_eq_one p H (criticalIndex k) k X hXpos hXlt
  have hscaleX : ((p ^ H : ℕ) : ℝ) ≤ C₀ * X := by
    simpa only [H] using hscale X hX
  have hscalePow : (((p ^ H : ℕ) : ℝ) ^ ε) ≤ C₀ ^ ε * (X : ℝ) ^ ε := by
    have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (p ^ H : ℕ))
      hscaleX hε.le
    rw [Real.mul_rpow hC₀ (by positivity)] at hpow
    exact hpow
  have hexponent : (B : ℝ) * (ε / (k : ℝ)) = (H : ℝ) * ε := by
    dsimp [B, transferDepth]
    push_cast
    field_simp
  have hpower : (p : ℝ) ^ ((B : ℝ) * (ε / (k : ℝ))) =
      (((p ^ H : ℕ) : ℝ) ^ ε) := by
    rw [hexponent, Real.rpow_mul (by positivity), Real.rpow_natCast]
    norm_cast
  calc
    J (criticalIndex k) k X ≤
        (X : ℝ) ^ criticalIndex k *
          U p B (criticalIndex k) k (intervalCoeff X) (monomialSystem k) :=
      J_le_pow_mul_U p B (criticalIndex k) k X hX
    _ ≤ (X : ℝ) ^ criticalIndex k *
        (C₁ * (p : ℝ) ^ ((B : ℝ) * (ε / (k : ℝ))) *
          Ures p B (Nat.ceil (B / (k : ℝ))) (criticalIndex k) k
            (intervalCoeff X) (monomialSystem k)) :=
      mul_le_mul_of_nonneg_left hU (by positivity)
    _ = (X : ℝ) ^ criticalIndex k *
        (C₁ * (((p ^ H : ℕ) : ℝ) ^ ε)) := by
      rw [hUres, mul_one, hpower]
    _ ≤ (X : ℝ) ^ criticalIndex k *
        (C₁ * (C₀ ^ ε * (X : ℝ) ^ ε)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hscalePow hC₁) (by positivity)
    _ = (C₁ * C₀ ^ ε) * (X : ℝ) ^ ((criticalIndex k : ℝ) + ε) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast]
      ring

end Submission.VMVT
