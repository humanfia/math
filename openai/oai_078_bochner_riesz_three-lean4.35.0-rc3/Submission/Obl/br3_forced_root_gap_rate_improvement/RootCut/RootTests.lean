import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.Winner
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.Mixture
import Submission.Obl.br3_forced_root_gap_rate_improvement.Global.Basic

/-!
# Coefficient-root tests on root localizers

* the single-cell test of a localizer (one aperture of depths `b*, b*` around the cell),
  whose score is the localizer's norm option plus `b* ℓ`;
* raising the depths of a test supported in one cell to at least `b*` (the cell fits in
  every rectangle of half-width `ε^b*`; the weight only increases);
* a test of the original system near the root level of the restricted and rescaled
  system, with depths at least `b*`;
* the mixture of tests of disjoint cells, with score `H(p) + Σ p_j score_j`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate

variable {S : PacketSystem} {B : ClassBounds}

theorem apWeight_mono {γ b a b' a' : ℝ} (hγ0 : -1 ≤ γ) (hγ1 : γ ≤ 1) (hb : b ≤ b')
    (ha : a ≤ a') : apWeight γ b a ≤ apWeight γ b' a' := by
  unfold apWeight
  nlinarith

theorem apWeight_self (γ b : ℝ) : apWeight γ b b = 2 * b := by
  unfold apWeight; ring

theorem eps_rpow_le_of_le (hS : S.InClass B) {x y : ℝ} (hxy : x ≤ y) :
    S.ε ^ y ≤ S.ε ^ x :=
  Real.rpow_le_rpow_of_exponent_ge hS.1 hS.2.1.le hxy

theorem eps_rpow_max (hS : S.InClass B) (x y : ℝ) :
    S.ε ^ max x y = min (S.ε ^ x) (S.ε ^ y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_right (eps_rpow_le_of_le hS h)]
  · rw [max_eq_left h, min_eq_left (eps_rpow_le_of_le hS h)]

/-! ## The single-cell test -/

/-- The single-cell test of the localizer `κ`: one label, depths `b*, b*`, rows
proportional to `|co|²` on the cell. -/
noncomputable def cellTest (S : PacketSystem) (bstar : ℝ) (κ : Key) : RootTest S where
  k := 1
  q := fun i _ => if i ∈ cellAtoms S (S.ε ^ bstar) κ then
    ‖S.co i‖ ^ 2 / ∑ i' ∈ cellAtoms S (S.ε ^ bstar) κ, ‖S.co i'‖ ^ 2 else 0
  U := fun _ => LinearIsometry.id
  z := fun _ => cellCenter (S.ε ^ bstar) κ.1
  w := fun _ => cellCenter (S.ε ^ bstar) κ.2
  b := fun _ => bstar
  a := fun _ => bstar

theorem cellTest_valid (hS : S.InClass B) {bstar : ℝ} (hb0 : 0 ≤ bstar)
    (hbH : bstar ≤ S.HP / 2) {κ : Key}
    (hZ : 0 < ∑ i' ∈ cellAtoms S (S.ε ^ bstar) κ, ‖S.co i'‖ ^ 2) :
    (cellTest S bstar κ).Valid := by
  set A := cellAtoms S (S.ε ^ bstar) κ with hA
  set Z := ∑ i' ∈ A, ‖S.co i'‖ ^ 2 with hZdef
  have hh : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos hS.1 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [cellTest]
    split_ifs
    · positivity
    · exact le_rfl
  · change (∑ i : Fin S.n, ∑ _j : Fin 1, (if i ∈ A then ‖S.co i‖ ^ 2 / Z else 0)) = 1
    simp only [Fin.sum_univ_one]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      div_self hZ.ne']
  · intro j
    exact ⟨hb0, le_rfl, hbH⟩
  · intro i j hpos
    simp only [cellTest] at hpos ⊢
    split_ifs at hpos with hi
    · have hco : S.co i ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hpos
        simp at hpos
      have hkey := mem_cellAtoms.mp hi
      refine ⟨hco, ?_, ?_⟩
      · have := inRect_cellCenter hh LinearIsometry.id (S.V i)
        have hk : cellIdx (S.ε ^ bstar) (S.V i) = κ.1 := by
          rw [← hkey]; rfl
        rwa [hk] at this
      · have := inRect_cellCenter hh LinearIsometry.id (S.X i)
        have hk : cellIdx (S.ε ^ bstar) (S.X i) = κ.2 := by
          rw [← hkey]; rfl
        rwa [hk] at this
    · exact absurd hpos (lt_irrefl 0)

theorem cellTest_support {bstar : ℝ} {κ : Key} {i : Fin S.n} {j : Fin 1}
    (h : 0 < (cellTest S bstar κ).q i j) : i ∈ cellAtoms S (S.ε ^ bstar) κ := by
  simp only [cellTest] at h
  split_ifs at h with hi
  · exact hi
  · exact absurd h (lt_irrefl 0)

/-- The single-cell test scores the norm option of the cell plus `b* ℓ`. -/
theorem cellTest_score {bstar : ℝ} {κ : Key} (γ : ℝ)
    (hZ : 0 < ∑ i' ∈ cellAtoms S (S.ε ^ bstar) κ, ‖S.co i'‖ ^ 2) :
    (cellTest S bstar κ).score γ =
      (3 / 2 : ℝ) * Real.log (∑ i' ∈ cellAtoms S (S.ε ^ bstar) κ, ‖S.co i'‖ ^ 2) +
        bstar * S.ℓ := by
  set A := cellAtoms S (S.ε ^ bstar) κ with hA
  set Z := ∑ i' ∈ A, ‖S.co i'‖ ^ 2 with hZdef
  set q : Fin S.n → ℝ := fun i => if i ∈ A then ‖S.co i‖ ^ 2 / Z else 0 with hqdef
  have hq0 : ∀ i, 0 ≤ q i := by
    intro i; simp only [hqdef]; split_ifs
    · positivity
    · exact le_rfl
  have hqsum : ∑ i, q i = 1 := by
    simp only [hqdef]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_div,
      div_self hZ.ne']
  have hterm : ∀ i, Real.negMulLog (q i) + 1 / 2 * (q i * Real.log (1 / q i)) +
      3 / 2 * (q i * Real.log (‖S.co i‖ ^ 2)) = 3 / 2 * (q i * Real.log Z) := by
    intro i
    by_cases hi : i ∈ A
    · by_cases hc : S.co i = 0
      · have : q i = 0 := by simp [hqdef, hi, hc]
        rw [this]; simp
      · have hn : 0 < ‖S.co i‖ ^ 2 := by
          have := norm_pos_iff.mpr hc; positivity
        have hqi : q i = ‖S.co i‖ ^ 2 / Z := by simp [hqdef, hi]
        have hqpos : 0 < q i := by rw [hqi]; positivity
        have hlog : Real.log (‖S.co i‖ ^ 2) = Real.log (q i) + Real.log Z := by
          rw [← Real.log_mul hqpos.ne' hZ.ne', hqi, div_mul_cancel₀ _ hZ.ne']
        have hinv : Real.log (1 / q i) = -Real.log (q i) := by
          rw [one_div, Real.log_inv]
        rw [Real.negMulLog, hinv, hlog]
        ring
    · have : q i = 0 := by simp [hqdef, hi]
      rw [this]; simp
  unfold RootTest.score rootScoreNat
  change (∑ i, Real.negMulLog (∑ _j : Fin 1, q i)) +
      1 / 2 * (∑ i, ∑ _j : Fin 1, q i * Real.log ((∑ l, q l) / q i)) +
      3 / 2 * (∑ i, ∑ _j : Fin 1, q i * Real.log (‖S.co i‖ ^ 2)) +
      S.ℓ / 2 * (∑ i, ∑ _j : Fin 1, q i * apWeight γ bstar bstar) = _
  simp only [Fin.sum_univ_one, apWeight_self]
  rw [hqsum]
  have hsum : (∑ i, Real.negMulLog (q i)) + 1 / 2 * (∑ i, q i * Real.log (1 / q i)) +
      3 / 2 * (∑ i, q i * Real.log (‖S.co i‖ ^ 2)) = 3 / 2 * Real.log Z := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← Finset.sum_mul, hqsum, one_mul]
  have hw : S.ℓ / 2 * (∑ i, q i * (2 * bstar)) = bstar * S.ℓ := by
    rw [← Finset.sum_mul, hqsum]; ring
  linarith

/-! ## Raising the depths inside one cell -/

theorem inRect_coords {U : E2 →ₗᵢ[ℝ] E2} {z v : E2} {w₀ w₁ : ℝ}
    (h : InRect U z w₀ w₁ v) : |(U v) 0 - (U z) 0| ≤ w₀ ∧ |(U v) 1 - (U z) 1| ≤ w₁ := by
  unfold InRect at h
  rw [map_sub] at h
  exact h

theorem inRect_of_coords {U : E2 →ₗᵢ[ℝ] E2} {z v : E2} {w₀ w₁ : ℝ}
    (h0 : |(U v) 0 - (U z) 0| ≤ w₀) (h1 : |(U v) 1 - (U z) 1| ≤ w₁) : InRect U z w₀ w₁ v := by
  unfold InRect
  rw [map_sub]
  exact ⟨h0, h1⟩

/-- The recentred rectangle: in each axis of the frame, keep the old center if its
half-width is at most `h`, and otherwise use the cell center with half-width `h`. -/
theorem inRect_raise (hS : S.InClass B) {U : E2 →ₗᵢ[ℝ] E2} {z c z' v : E2} {b a bstar : ℝ}
    (hold : InRect U z (S.ε ^ b) (S.ε ^ a) v)
    (hcell : InRect U c (S.ε ^ bstar) (S.ε ^ bstar) v)
    (hz' : U z' = WithLp.toLp 2 ![if b < bstar then (U c) 0 else (U z) 0,
      if a < bstar then (U c) 1 else (U z) 1]) :
    InRect U z' (S.ε ^ max b bstar) (S.ε ^ max a bstar) v := by
  obtain ⟨o0, o1⟩ := inRect_coords hold
  obtain ⟨c0, c1⟩ := inRect_coords hcell
  have e0 : (U z') 0 = if b < bstar then (U c) 0 else (U z) 0 := by rw [hz']; rfl
  have e1 : (U z') 1 = if a < bstar then (U c) 1 else (U z) 1 := by rw [hz']; rfl
  apply inRect_of_coords
  · rw [e0, eps_rpow_max hS]
    by_cases hb : b < bstar
    · rw [if_pos hb, min_eq_right (eps_rpow_le_of_le hS hb.le)]; exact c0
    · rw [if_neg hb, min_eq_left (eps_rpow_le_of_le hS (not_lt.mp hb))]; exact o0
  · rw [e1, eps_rpow_max hS]
    by_cases ha : a < bstar
    · rw [if_pos ha, min_eq_right (eps_rpow_le_of_le hS ha.le)]; exact c1
    · rw [if_neg ha, min_eq_left (eps_rpow_le_of_le hS (not_lt.mp ha))]; exact o1


/-- A test supported in one cell of mesh `ε^b*` can be given depths at least `b*`
without changing its table and without lowering its score. -/
theorem exists_raised_test (hS : S.InClass B) {γ : ℝ} (hγ0 : -1 ≤ γ) (hγ1 : γ ≤ 1)
    {bstar : ℝ} (hbH : bstar ≤ S.HP / 2) {κ : Key} (Q : RootTest S) (hQ : Q.Valid)
    (hcell : ∀ i j, 0 < Q.q i j → i ∈ cellAtoms S (S.ε ^ bstar) κ) :
    ∃ Q' : RootTest S, Q'.Valid ∧ Q'.WidthsGe bstar ∧ Q'.k = Q.k ∧
      (∀ i j, 0 < Q'.q i j → i ∈ cellAtoms S (S.ε ^ bstar) κ) ∧
      Q.score γ ≤ Q'.score γ := by
  classical
  set h := S.ε ^ bstar with hhdef
  have hh : 0 < h := Real.rpow_pos_of_pos hS.1 _
  have hsurj : ∀ j, Function.Surjective (Q.U j) := fun j =>
    (LinearMap.injective_iff_surjective (f := (Q.U j).toLinearMap)).mp (Q.U j).injective
  -- the new centers, coordinatewise in the frame of `U j`
  let cz : Fin Q.k → E2 := fun j => WithLp.toLp 2
    ![if Q.b j < bstar then (Q.U j (cellCenter h κ.1)) 0 else (Q.U j (Q.z j)) 0,
      if Q.a j < bstar then (Q.U j (cellCenter h κ.1)) 1 else (Q.U j (Q.z j)) 1]
  let cw : Fin Q.k → E2 := fun j => WithLp.toLp 2
    ![if Q.b j < bstar then (Q.U j (cellCenter h κ.2)) 0 else (Q.U j (Q.w j)) 0,
      if Q.a j < bstar then (Q.U j (cellCenter h κ.2)) 1 else (Q.U j (Q.w j)) 1]
  choose z' hz' using fun j => hsurj j (cz j)
  choose w' hw' using fun j => hsurj j (cw j)
  refine ⟨⟨Q.k, Q.q, Q.U, z', w', fun j => max (Q.b j) bstar, fun j => max (Q.a j) bstar⟩,
    ?_, ?_, rfl, hcell, ?_⟩
  · obtain ⟨hq, hsum, hdep, hsupp⟩ := hQ
    refine ⟨hq, hsum, ?_, ?_⟩
    · intro j
      obtain ⟨hb0, hba, haH⟩ := hdep j
      exact ⟨le_max_of_le_left hb0, max_le_max hba le_rfl, max_le haH hbH⟩
    · intro i j hpos
      obtain ⟨hco, hV, hX⟩ := hsupp i j hpos
      have hi := mem_cellAtoms.mp (hcell i j hpos)
      have hVc : InRect (Q.U j) (cellCenter h κ.1) h h (S.V i) := by
        have := inRect_cellCenter hh (Q.U j) (S.V i)
        have hk : cellIdx h (S.V i) = κ.1 := by rw [← hi]; rfl
        rwa [hk] at this
      have hXc : InRect (Q.U j) (cellCenter h κ.2) h h (S.X i) := by
        have := inRect_cellCenter hh (Q.U j) (S.X i)
        have hk : cellIdx h (S.X i) = κ.2 := by rw [← hi]; rfl
        rwa [hk] at this
      exact ⟨hco, inRect_raise hS hV hVc (hz' j), inRect_raise hS hX hXc (hw' j)⟩
  · intro i j _
    exact le_max_right _ _
  · unfold RootTest.score rootScoreNat
    simp only
    have hℓ : 0 ≤ S.ℓ := (PacketSystem.ell_pos hS).le
    have hw : (∑ i, ∑ j, Q.q i j * apWeight γ (Q.b j) (Q.a j)) ≤
        ∑ i, ∑ j, Q.q i j * apWeight γ (max (Q.b j) bstar) (max (Q.a j) bstar) := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      exact mul_le_mul_of_nonneg_left
        (apWeight_mono hγ0 hγ1 (le_max_left _ _) (le_max_left _ _)) (hQ.1 i j)
    have := mul_le_mul_of_nonneg_left hw (show 0 ≤ S.ℓ / 2 by positivity)
    linarith

/-! ## A test near the root level of a restricted and rescaled cell -/

theorem log_eps_third_sq (hS : S.InClass B) (bstar : ℝ) :
    (3 / 2 : ℝ) * Real.log ((S.ε ^ (bstar / 3)) ^ 2) = -(bstar * S.ℓ) := by
  rw [Real.log_pow, Real.log_rpow hS.1, PacketSystem.log_eps_eq hS]
  push_cast
  ring

/-- For an occupied cell, a test of the original system supported in the cell, with
depths at least `b*`, scoring at least `(L + b* - R') ℓ` where `L` is the root level of
the cell's restricted system with coefficients multiplied by `ε^(b*/3)`. -/
theorem exists_cell_root_test (hS : S.InClass B) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {bstar : ℝ} (hb0 : 0 ≤ bstar) (hbH : bstar ≤ S.HP / 2) {κ : Key}
    (hocc : ∃ i ∈ cellAtoms S (S.ε ^ bstar) κ, S.co i ≠ 0) {R' : ℝ} (hR' : 0 < R') :
    ∃ Q : RootTest S, Q.Valid ∧ Q.WidthsGe bstar ∧
      (∀ i j, 0 < Q.q i j → i ∈ cellAtoms S (S.ε ^ bstar) κ) ∧
      (PacketSystem.rootLevel (restrictScale S (cellAtoms S (S.ε ^ bstar) κ)
          (S.ε ^ (bstar / 3))) γ + bstar - R') * S.ℓ ≤ Q.score γ := by
  classical
  set A := cellAtoms S (S.ε ^ bstar) κ with hA
  set θ := S.ε ^ (bstar / 3) with hθdef
  set S' := restrictScale S A θ with hS'def
  set L := PacketSystem.rootLevel S' γ with hLdef
  have hℓ : 0 < S.ℓ := PacketSystem.ell_pos hS
  have hθ : θ ≠ 0 := (Real.rpow_pos_of_pos hS.1 _).ne'
  have hlogθ := log_eps_third_sq hS bstar
  obtain ⟨i₀, hi₀, hc₀⟩ := hocc
  have hZ : 0 < ∑ i ∈ A, ‖S.co i‖ ^ 2 := by
    have h1 : 0 < ‖S.co i₀‖ ^ 2 := by have := norm_pos_iff.mpr hc₀; positivity
    exact h1.trans_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖S.co i‖) hi₀)
  by_cases hnorm : (L - R') * S.ℓ < (3 / 2 : ℝ) * Real.log (∑ i, ‖S'.co i‖ ^ 2)
  · refine ⟨cellTest S bstar κ, cellTest_valid hS hb0 hbH hZ, fun _ _ _ => le_rfl,
      fun i j h => cellTest_support h, ?_⟩
    rw [cellTest_score γ hZ]
    have hn : Real.log (∑ i, ‖S'.co i‖ ^ 2) =
        Real.log (θ ^ 2) + Real.log (∑ i ∈ A, ‖S.co i‖ ^ 2) :=
      log_norm_option_scale S.co A θ hθ hZ
    rw [hn] at hnorm
    nlinarith
  · push Not at hnorm
    have hex : ∃ (k : ℕ) (q : Fin S.n → Fin k → ℝ) (U : Fin k → (E2 →ₗᵢ[ℝ] E2))
        (z w : Fin k → E2) (b a : Fin k → ℝ),
        (∀ i j, 0 ≤ q i j) ∧ (∑ i, ∑ j, q i j) = 1 ∧
        (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ S.HP / 2) ∧
        (∀ i j, 0 < q i j → S'.co i ≠ 0 ∧
          InRect (U j) (z j) (S.ε ^ b j) (S.ε ^ a j) (S.V i) ∧
          InRect (U j) (w j) (S.ε ^ b j) (S.ε ^ a j) (S.X i)) ∧
        (L - R') * S.ℓ < rootScoreNat q S'.co γ S.ℓ b a := by
      by_contra hcon
      push Not at hcon
      have hbd : S'.RootBoundedS γ (L - R') := by
        refine ⟨?_, hnorm⟩
        intro k q U z w b a hq hsum hdep hsupp
        exact hcon k q U z w b a hq hsum hdep hsupp
      have := PacketSystem.rootLevel_le (S := S') hℓ hbd
      linarith
    obtain ⟨k, q, U, z, w, b, a, hq, hsum, hdep, hsupp, hscore⟩ := hex
    have hsuppA : ∀ i j, 0 < q i j → i ∈ A ∧ S.co i ≠ 0 := by
      intro i j hpos
      have h : (if i ∈ A then (θ : ℂ) * S.co i else 0) ≠ 0 := (hsupp i j hpos).1
      split_ifs at h with hi
      · exact ⟨hi, fun h0 => h (by rw [h0, mul_zero])⟩
      · exact absurd rfl h
    let Q₀ : RootTest S := ⟨k, q, U, z, w, b, a⟩
    have hQ₀ : Q₀.Valid := ⟨hq, hsum, hdep, fun i j hpos =>
      ⟨(hsuppA i j hpos).2, (hsupp i j hpos).2.1, (hsupp i j hpos).2.2⟩⟩
    have hshift : rootScoreNat q S'.co γ S.ℓ b a =
        rootScoreNat q S.co γ S.ℓ b a + (3 / 2 : ℝ) * Real.log (θ ^ 2) := by
      apply rootScoreNat_scale q S.co S'.co γ S.ℓ θ b a hθ hq hsum
      intro i j hpos
      refine ⟨?_, (hsuppA i j hpos).2⟩
      show (if i ∈ A then (θ : ℂ) * S.co i else 0) = (θ : ℂ) * S.co i
      rw [if_pos (hsuppA i j hpos).1]
    obtain ⟨Q', hQ', hW, -, hcell', hle⟩ :=
      exists_raised_test hS (by linarith) hγ1 hbH Q₀ hQ₀ (fun i j h => (hsuppA i j h).1)
    refine ⟨Q', hQ', hW, hcell', ?_⟩
    have h0 : Q₀.score γ = rootScoreNat q S.co γ S.ℓ b a := rfl
    nlinarith

/-! ## Mixing cell tests -/

/-- The mixture of valid tests of disjoint cells, with weights `p`, is a valid test
with score `H(p) + Σ p_j score_j`; it keeps a common lower bound on the depths. -/
theorem exists_mixed_root_test {nJ : ℕ} (cell : Fin S.n → Fin nJ) (p : Fin nJ → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1) (Q : Fin nJ → RootTest S)
    (hQ : ∀ j, (Q j).Valid) (hsupp : ∀ j i l, 0 < (Q j).q i l → cell i = j) {b₀ : ℝ}
    (hW : ∀ j, (Q j).WidthsGe b₀) (γ : ℝ) :
    ∃ Qm : RootTest S, Qm.Valid ∧ Qm.WidthsGe b₀ ∧
      Qm.score γ = (∑ j, Real.negMulLog (p j)) + ∑ j, p j * (Q j).score γ := by
  classical
  let e := finSigmaFinEquiv (m := nJ) (n := fun j => (Q j).k)
  let Qm : RootTest S :=
    { k := ∑ j, (Q j).k
      q := fun i l => mixTable p (fun j => (Q j).q) i (e.symm l)
      U := fun l => (Q (e.symm l).1).U (e.symm l).2
      z := fun l => (Q (e.symm l).1).z (e.symm l).2
      w := fun l => (Q (e.symm l).1).w (e.symm l).2
      b := fun l => (Q (e.symm l).1).b (e.symm l).2
      a := fun l => (Q (e.symm l).1).a (e.symm l).2 }
  have hmix0 : ∀ i σ, 0 ≤ mixTable p (fun j => (Q j).q) i σ := fun i σ =>
    mul_nonneg (hp σ.1) ((hQ σ.1).1 i σ.2)
  have hmixpos : ∀ i σ, 0 < mixTable p (fun j => (Q j).q) i σ →
      0 < p σ.1 ∧ 0 < (Q σ.1).q i σ.2 := by
    intro i σ h
    unfold mixTable at h
    rcases (hp σ.1).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h; exact absurd h (lt_irrefl 0)
    · exact ⟨h0, pos_of_mul_pos_right h h0.le⟩
  have hsumσ : ∀ i, (∑ l, mixTable p (fun j => (Q j).q) i (e.symm l)) =
      ∑ σ, mixTable p (fun j => (Q j).q) i σ := fun i =>
    e.symm.sum_comp (fun σ => mixTable p (fun j => (Q j).q) i σ)
  refine ⟨Qm, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i l; exact hmix0 i _
  · show (∑ i, ∑ l, mixTable p (fun j => (Q j).q) i (e.symm l)) = 1
    simp_rw [hsumσ]
    unfold mixTable
    simp_rw [Fintype.sum_sigma]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ j, p j * ∑ i, ∑ l, (Q j).q i l = p j := fun j => by rw [(hQ j).2.1, mul_one]
    simp_rw [this, hpsum]
  · intro l; exact (hQ _).2.2.1 _
  · intro i l h
    obtain ⟨-, hq⟩ := hmixpos i _ h
    exact (hQ _).2.2.2 i _ hq
  · intro i l h
    obtain ⟨-, hq⟩ := hmixpos i _ h
    exact hW _ i _ hq
  · show rootScoreNat (fun i l => mixTable p (fun j => (Q j).q) i (e.symm l)) S.co γ S.ℓ
      (fun l => (Q (e.symm l).1).b (e.symm l).2) (fun l => (Q (e.symm l).1).a (e.symm l).2) = _
    rw [rootScoreNat_as_tablePacketScore]
    rw [tablePacketScore_reindex e (mixTable p (fun j => (Q j).q)) (fun i => ‖S.co i‖ ^ 2)
      (fun σ => apWeight γ ((Q σ.1).b σ.2) ((Q σ.1).a σ.2)) S.ℓ]
    rw [tablePacketScore_mixture cell p (fun j => (Q j).q) (fun i => ‖S.co i‖ ^ 2)
      (fun j l => apWeight γ ((Q j).b l) ((Q j).a l)) S.ℓ (fun j => (hQ j).1)
      (fun j _ => (hQ j).2.1)
      (fun j i l h => hsupp j i l (lt_of_le_of_ne ((hQ j).1 i l) (Ne.symm h)))]
    rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut
