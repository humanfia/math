/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/MI/ControlledFamily.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Mathlib
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ControlledB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.WindowB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.FrozenR
import Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.API

/-!
# A controlled B estimate uniform over an interval of dimensions

The controlled form of B (`B.controlled_estimate`) hides its prefix allowance.
Here it is derived from a B family whose allowance and tolerance are fixed, and
the allowance is kept: the proofs of `remove_regularity_of_family` and
`controlled_estimate_of_family` are those of `B.remove_regularity` and
`B.controlled_estimate_real` (`RegularB.lean`, `ControlledB.lean`) with the
allowance displayed. A finite grid of dimensions then gives one estimate for
every dimension of an interval: nonconcentration passes to a lower grid
dimension for free, and binary prefixes of a separated set pass to it at a cost
of twice the grid spacing in the allowance.
-/

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

open Submission.Lib.BR3Incidence (Plane Configuration Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)

/-- `B.remove_regularity`, with the prefix allowance of the B family kept. -/
theorem remove_regularity_of_family {s d b ψ ηB : ℝ} (hψ : 0 < ψ) (hηB : 0 < ηB)
    (hB : ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ BAt s d b ψ ηB N D c)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → (P.card : ℝ) ≤ ρ ^ (-d - η) →
        (m : ℝ) ≤ ρ ^ (-s - η) → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let ε := min (ηB / 4) (ζ / 2)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε ≤ ηB / 4 := min_le_left _ _
  have hεζ : ε ≤ ζ / 2 := min_le_right _ _
  obtain ⟨N, hN, Dreg, hDreg, hreg⟩ := Submission.br3_rw_regularize ε hε
  obtain ⟨DB, c, hDB, hc, hbound⟩ := hB N hN
  refine ⟨ηB / 2, min DB Dreg, c, by positivity,
    lt_min hDB hDreg, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hPcard hmcard hprefix
  obtain ⟨n, hfine, hprev, hr⟩ := hreg ρ hρ (hρD.trans_le (min_le_right _ _))
  obtain ⟨Q, U, m', hQP, hQ, hQret, hm', hU, hQreg, hUreg⟩ :=
    hr (blockGrid N) (fun _ _ _ => rfl) P T hcfg.1 hcfg.2.1 hcfg.2.2.1 (by
      intro x hx
      obtain ⟨hcard, hbox, hsep, _⟩ := hcfg.2.2.2.2.2 x hx
      refine ⟨Finset.card_pos.mp (by rw [hcard]; exact hcfg.2.2.2.2.1), ?_, hbox, hsep⟩
      intro y hy
      rw [hcard, (hcfg.2.2.2.2.2 y hy).1]
      omega)
  have hcfg' : Cfg ρ ηB s d Q m' U :=
    (hcfg.prune hρ hQP hQ hQret hm' hU).shift_dimensions hρ
      (by linarith) (by linarith) (by linarith)
  have hm'm : m' ≤ m := by
    obtain ⟨x, hx⟩ := hQ
    have hh := Finset.card_le_card (hU x hx).1
    rwa [(hU x hx).2.1, (hcfg.2.2.2.2.2 x (hQP hx)).1] at hh
  have hmret : ρ ^ ε * (m : ℝ) ≤ m' := by
    obtain ⟨x, hx⟩ := hQ
    simpa only [(hcfg.2.2.2.2.2 x (hQP hx)).1] using (hU x hx).2.2
  have hi : ProfileInput ρ ψ ηB s d N n (blockGrid N) Q m' U := by
    refine ⟨hcfg', ?_, ?_, hQreg, hUreg, ?_⟩
    · exact (Nat.cast_le.mpr (Finset.card_le_card hQP)).trans
        (hPcard.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)))
    · exact (Nat.cast_le.mpr hm'm).trans
        (hmcard.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)))
    · intro k _
      have hq : blockGrid 1 (N * k) = blockGrid N k := by
        funext x i
        simp only [blockGrid, Nat.one_mul]
      have hp : ((P.image (blockGrid N k)).card : ℝ) ≤
          ρ ^ (-ψ) * ((2 : ℝ) ^ (N * k)) ^ d := by
        simpa only [hq] using hprefix (N * k)
      exact (Nat.cast_le.mpr (Finset.card_le_card
        (Finset.image_subset_image (f := blockGrid N k) hQP))).trans hp
  have hgain := hbound ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
    n hfine hprev (blockGrid N) (fun _ _ _ => rfl) Q m' U hi
  have hsub : Q.biUnion U ⊆ P.biUnion T := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨x, hQP hx, (hU x hx).1 hl⟩
  calc
    c * ρ ^ (-b + ζ) * m ≤ c * ρ ^ (-b + ε) * m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)) hc.le)
        (Nat.cast_nonneg _)
    _ = (c * ρ ^ (-b)) * (ρ ^ ε * m) := by rw [Real.rpow_add hρ]; ring
    _ ≤ c * ρ ^ (-b) * m' := mul_le_mul_of_nonneg_left hmret (by positivity)
    _ ≤ ((Q.biUnion U).card : ℝ) := hgain
    _ ≤ ((P.biUnion T).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)

/-- `B.controlled_estimate_real`, with the prefix allowance of the B family kept. -/
theorem controlled_estimate_real_of_family {s d b ψ ηF : ℝ} (hψ : 0 < ψ) (hηF : 0 < ηF)
    (hF : ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ BAt s d b ψ ηF N D c)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        Configuration ρ η s d M P T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * M ≤ ((P.biUnion T).card : ℝ) := by
  classical
  obtain ⟨ηB, DB, c, hηB, hDB, hc, hB⟩ :=
    remove_regularity_of_family hψ hηF hF (show 0 < ζ / 2 by positivity)
  obtain ⟨η, DS, hη, hDS, hsample⟩ :=
    Submission.Lib.BR3AffineGain.SamplingCore.sparse_normalization_real
      s d ηB (ζ / 2) hs hs2 hd hd2 hηB (by positivity)
  refine ⟨η, min DB DS, c, hη, lt_min hDB hDS, hc, ?_⟩
  intro ρ hρ hρD hρ1 P M T hM hcfg hprefix
  obtain ⟨Q, U, m', hQP, hQ, hm', hU, hQsize, hmsize, hQnc, hUnc, hratio⟩ :=
    hsample ρ hρ (hρD.trans_le (min_le_right _ _))
      P hcfg.nonempty hcfg.point_bound hcfg.point_sep hcfg.point_nc M T hM
      (fun x hx => ⟨hcfg.card_lower x hx, hcfg.card_upper x hx,
        hcfg.line_bound x hx, hcfg.line_sep x hx, hcfg.line_nc x hx⟩)
  have hcfg' : Cfg ρ ηB s d Q m' U := by
    refine ⟨hQ, fun x hx => hcfg.point_bound x (hQP hx),
      fun x hx y hy hxy => hcfg.point_sep x (hQP hx) y (hQP hy) hxy,
      hQnc, hm', ?_⟩
    intro x hx
    exact ⟨(hU x hx).2,
      fun l hl => hcfg.line_bound x (hQP hx) l ((hU x hx).1 hl),
      fun l hl l' hl' hll' => hcfg.line_sep x (hQP hx) l ((hU x hx).1 hl)
        l' ((hU x hx).1 hl') hll',
      hUnc x hx, fun l hl => hcfg.incident x (hQP hx) l ((hU x hx).1 hl)⟩
  have hprefix' : BinaryPrefixes ρ ψ d Q := by
    intro k
    exact (Nat.cast_le.mpr (Finset.card_le_card
      (Finset.image_subset_image (f := blockGrid 1 k) hQP))).trans (hprefix k)
  have hgain := hB ρ hρ (hρD.trans_le (min_le_left _ _)) hρ1
    Q m' U hcfg' hQsize hmsize hprefix'
  have hp : 0 < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hpower : ρ ^ (-b + ζ / 2) * ρ ^ (ζ / 2) = ρ ^ (-b + ζ) := by
    rw [← Real.rpow_add hρ]
    congr 1
    ring
  have hinverse : ρ ^ (ζ / 2) * ρ ^ (-(ζ / 2)) = 1 := by
    rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero]
  apply (mul_le_mul_iff_left₀ hp).mp
  calc
    c * ρ ^ (-b + ζ) * M * m' =
        (ρ ^ (ζ / 2) * M) * (c * ρ ^ (-b + ζ / 2) * m') := by
      rw [← hpower]
      ring
    _ ≤ (ρ ^ (ζ / 2) * M) * ((Q.biUnion U).card : ℝ) :=
      mul_le_mul_of_nonneg_left hgain (by positivity)
    _ = ρ ^ (ζ / 2) * (((Q.biUnion U).card : ℝ) * M) := by ring
    _ ≤ ρ ^ (ζ / 2) *
        (ρ ^ (-(ζ / 2)) * ((P.biUnion T).card : ℝ) * m') :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = ((P.biUnion T).card : ℝ) * m' := by
      calc
        _ = (ρ ^ (ζ / 2) * ρ ^ (-(ζ / 2))) *
            (((P.biUnion T).card : ℝ) * m') := by ring
        _ = _ := by rw [hinverse, one_mul]

/-- `B.controlled_estimate`, with the prefix allowance of the B family kept. -/
theorem controlled_estimate_of_family {s d b ψ ηF : ℝ} (hψ : 0 < ψ) (hηF : 0 < ηF)
    (hF : ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧ BAt s d b ψ ηF N D c)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T → BinaryPrefixes ρ ψ d P →
        c * ρ ^ (-b + ζ) * m ≤ ((P.biUnion T).card : ℝ) := by
  obtain ⟨η, D, c, hη, hD, hc, hbound⟩ :=
    controlled_estimate_real_of_family hψ hηF hF hs hs2 hd hd2 hζ
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD hρ1 P m T hcfg hprefix
  exact hbound ρ hρ hρD hρ1 P m T (Nat.cast_pos.mpr hcfg.2.2.2.2.1)
    hcfg.configuration hprefix

/-- Beyond the separation scale the binary grid map is injective. -/
theorem blockGrid_injOn_of_sep {ρ : ℝ} {Q : Finset Plane} (hρ : 0 < ρ)
    (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y) {j : ℕ}
    (hj : 2 / ρ ≤ (2 : ℝ) ^ j) : Set.InjOn (blockGrid 1 j) Q := by
  intro x hx y hy hxy
  by_contra hne
  have hd := hsep x hx y hy hne
  have h2j : 0 < (2 : ℝ) ^ j := by positivity
  have hstep : 1 / (2 : ℝ) ^ j ≤ ρ / 2 := by
    rw [div_le_div_iff₀ h2j (by norm_num)]
    have := (div_le_iff₀ hρ).mp hj
    linarith
  have hcoord : ∀ i : Fin 2, |x i - y i| < ρ / 2 := by
    intro i
    have h1 := congrFun hxy i
    simp only [blockGrid, one_mul] at h1
    have hlt : |(2 : ℝ) ^ j * x i - (2 : ℝ) ^ j * y i| < 1 :=
      Int.abs_sub_lt_one_of_floor_eq_floor h1
    rw [← mul_sub, abs_mul, abs_of_pos h2j] at hlt
    calc |x i - y i| < 1 / (2 : ℝ) ^ j := by
          rw [lt_div_iff₀ h2j]; linarith
      _ ≤ ρ / 2 := hstep
  have hdist : dist x y < ρ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hρ]
    simp only [Real.dist_eq]
    have h0 := hcoord 0
    have h1 := hcoord 1
    have a0 : |x 0 - y 0| ^ 2 < (ρ / 2) ^ 2 := by
      nlinarith [abs_nonneg (x 0 - y 0)]
    have a1 : |x 1 - y 1| ^ 2 < (ρ / 2) ^ 2 := by
      nlinarith [abs_nonneg (x 1 - y 1)]
    nlinarith
  linarith

/-- Binary prefixes of a separated set at a dimension `v` give prefixes at a
lower dimension `v'` within `h` of it, at the cost `2h` in the allowance. -/
theorem binaryPrefixes_lower {ρ ψ v v' h : ℝ} {Q : Finset Plane}
    (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 4) (hh : 0 ≤ h) (hv' : 0 ≤ v') (hvv : v' ≤ v)
    (hvh : v ≤ v' + h)
    (hsep : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ρ ≤ dist x y)
    (hpre : BinaryPrefixes ρ ψ v Q) : BinaryPrefixes ρ (ψ + 2 * h) v' Q := by
  classical
  obtain ⟨n, hn1, hn⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 / ρ by
    rw [le_div_iff₀ hρ]; linarith) (show (1 : ℝ) < 2 by norm_num)
  have hj₀lo : 2 / ρ ≤ (2 : ℝ) ^ (n + 1) := hn.le
  have hj₀hi : (2 : ℝ) ^ (n + 1) ≤ 4 / ρ := by
    rw [pow_succ, show (4 : ℝ) / ρ = 2 / ρ * 2 by ring]
    exact mul_le_mul_of_nonneg_right hn1 (by norm_num)
  have hcost : (4 / ρ) ^ h ≤ ρ ^ (-(2 * h)) := by
    have hbase : 4 / ρ ≤ ρ ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hρ.le, Real.rpow_two, le_inv_comm₀ (by positivity) (by positivity)]
      rw [inv_div]
      nlinarith
    calc (4 / ρ) ^ h ≤ (ρ ^ (-2 : ℝ)) ^ h := Real.rpow_le_rpow (by positivity) hbase hh
      _ = ρ ^ (-(2 * h)) := by rw [← Real.rpow_mul hρ.le]; ring_nf
  have hlow : ∀ j : ℕ, (2 : ℝ) ^ j ≤ 4 / ρ →
      ((2 : ℝ) ^ j) ^ v ≤ ρ ^ (-(2 * h)) * ((2 : ℝ) ^ j) ^ v' := by
    intro j hj
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hsplit : ((2 : ℝ) ^ j) ^ v = ((2 : ℝ) ^ j) ^ v' * ((2 : ℝ) ^ j) ^ (v - v') := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    have hexp : ((2 : ℝ) ^ j) ^ (v - v') ≤ ((2 : ℝ) ^ j) ^ h :=
      Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
    have hbase : ((2 : ℝ) ^ j) ^ h ≤ (4 / ρ) ^ h := Real.rpow_le_rpow (by positivity) hj hh
    rw [hsplit, mul_comm (ρ ^ (-(2 * h)))]
    exact mul_le_mul_of_nonneg_left (hexp.trans (hbase.trans hcost)) (by positivity)
  have hψ : ρ ^ (-(ψ + 2 * h)) = ρ ^ (-ψ) * ρ ^ (-(2 * h)) := by
    rw [← Real.rpow_add hρ]; ring_nf
  intro j
  by_cases hj : j ≤ n + 1
  · have hjle : (2 : ℝ) ^ j ≤ 4 / ρ :=
      (pow_le_pow_right₀ (by norm_num) hj).trans hj₀hi
    calc ((Q.image (blockGrid 1 j)).card : ℝ) ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ j) ^ v := hpre j
      _ ≤ ρ ^ (-ψ) * (ρ ^ (-(2 * h)) * ((2 : ℝ) ^ j) ^ v') :=
        mul_le_mul_of_nonneg_left (hlow j hjle) (by positivity)
      _ = _ := by rw [hψ]; ring
  · push_neg at hj
    have hinj := blockGrid_injOn_of_sep hρ hsep hj₀lo
    have hcard : (Q.image (blockGrid 1 (n + 1))).card = Q.card :=
      Finset.card_image_of_injOn hinj
    have hle : (Q.image (blockGrid 1 j)).card ≤ Q.card := Finset.card_image_le
    have hpow : ((2 : ℝ) ^ (n + 1)) ^ v' ≤ ((2 : ℝ) ^ j) ^ v' :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) hj.le) hv'
    calc ((Q.image (blockGrid 1 j)).card : ℝ) ≤ Q.card := by exact_mod_cast hle
      _ = ((Q.image (blockGrid 1 (n + 1))).card : ℝ) := by rw [hcard]
      _ ≤ ρ ^ (-ψ) * ((2 : ℝ) ^ (n + 1)) ^ v := hpre (n + 1)
      _ ≤ ρ ^ (-ψ) * (ρ ^ (-(2 * h)) * ((2 : ℝ) ^ (n + 1)) ^ v') :=
        mul_le_mul_of_nonneg_left (hlow (n + 1) hj₀hi) (by positivity)
      _ ≤ ρ ^ (-ψ) * (ρ ^ (-(2 * h)) * ((2 : ℝ) ^ j) ^ v') := by gcongr
      _ = _ := by rw [hψ]; ring

/-- Common constants of finitely many controlled estimates at one output loss. -/
theorem exists_common_controlled (J : ℕ) {s ψ ζ : ℝ} (v b : ℕ → ℝ)
    (hj : ∀ j < J, ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s (v j) P m T → BinaryPrefixes ρ ψ (v j) P →
        c * ρ ^ (-b j + ζ) * m ≤ ((P.biUnion T).card : ℝ)) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ D ≤ 1 ∧ 0 < c ∧ ∀ j < J, ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s (v j) P m T → BinaryPrefixes ρ ψ (v j) P →
        c * ρ ^ (-b j + ζ) * m ≤ ((P.biUnion T).card : ℝ) := by
  induction J with
  | zero =>
    exact ⟨1, 1, 1, one_pos, one_pos, le_rfl, one_pos,
      fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ J ih =>
    obtain ⟨η₁, D₁, c₁, hη₁, hD₁, hD₁1, hc₁, h₁⟩ := ih (fun j hj' => hj j (by omega))
    obtain ⟨η₂, D₂, c₂, hη₂, hD₂, hc₂, h₂⟩ := hj J (by omega)
    refine ⟨min η₁ η₂, min (min D₁ D₂) 1, min c₁ c₂, lt_min hη₁ hη₂,
      lt_min (lt_min hD₁ hD₂) one_pos, min_le_right _ _, lt_min hc₁ hc₂, ?_⟩
    intro j hjJ ρ hρ hρD P m T hcfg hpre
    have hρ1 : ρ < 1 := hρD.trans_le (min_le_right _ _)
    have hρD₁ : ρ < D₁ := hρD.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hρD₂ : ρ < D₂ := hρD.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hcoef : ∀ c' : ℝ, min c₁ c₂ ≤ c' → min c₁ c₂ * ρ ^ (-b j + ζ) * m ≤
        c' * ρ ^ (-b j + ζ) * m := fun c' hc' =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc'
        (Real.rpow_pos_of_pos hρ _).le) (Nat.cast_nonneg _)
    have hm1 := min_le_left η₁ η₂
    have hm2 := min_le_right η₁ η₂
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjJ with hjJ' | hjJ'
    · exact (hcoef c₁ (min_le_left _ _)).trans (h₁ j hjJ' ρ hρ hρD₁ P m T
        (hcfg.shift_dimensions hρ hm1 (by linarith) (by linarith)) hpre)
    · subst hjJ'
      exact (hcoef c₂ (min_le_right _ _)).trans (h₂ ρ hρ hρD₂ hρ1 P m T
        (hcfg.shift_dimensions hρ hm2 (by linarith) (by linarith)) hpre)

/-- A B family with common allowance and tolerance on an interval of dimensions
gives one controlled estimate for all of them. The grid spacing `h` costs `2h`
in the prefix allowance and `h/2` in the output exponent. -/
theorem uniform_controlled_B_interval {s lo hi ψ ηF β₀ : ℝ}
    (hs : 0 < s) (hs2 : s ≤ 2) (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhi : hi ≤ 2)
    (hψ : 0 < ψ) (hηF : 0 < ηF)
    (hfam : ∀ N : ℕ, 0 < N → ∃ D c : ℝ, 0 < D ∧ 0 < c ∧
      ∀ v : ℝ, lo ≤ v → v ≤ hi → BAt s v ((v + s) / 2 + β₀) ψ ηF N D c)
    {h ζ : ℝ} (hh : 0 < h) (hζ : 0 < ζ) :
    ∃ η D c : ℝ, 0 < η ∧ 0 < D ∧ 0 < c ∧
      ∀ v : ℝ, lo ≤ v → v ≤ hi → ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s v P m T → BinaryPrefixes ρ (ψ - 2 * h) v P →
        c * ρ ^ (-((v + s) / 2 + β₀) + (h / 2 + ζ)) * m ≤ ((P.biUnion T).card : ℝ) := by
  classical
  let J : ℕ := ⌊(hi - lo) / h⌋₊ + 1
  let vg : ℕ → ℝ := fun j => lo + h * j
  have hvg : ∀ j < J, lo ≤ vg j ∧ vg j ≤ hi := by
    intro j hj
    have hj' : (j : ℝ) ≤ (hi - lo) / h := by
      have h1 : j ≤ ⌊(hi - lo) / h⌋₊ := Nat.lt_succ_iff.mp hj
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (div_nonneg (by linarith) hh.le))
    have h2 : h * j ≤ hi - lo := by
      rw [le_div_iff₀ hh] at hj'
      linarith
    exact ⟨by dsimp [vg]; nlinarith [Nat.cast_nonneg (α := ℝ) j], by dsimp [vg]; linarith⟩
  obtain ⟨η, D₀, c, hη, hD₀, hD₀1, hc, hgrid⟩ := exists_common_controlled J
    (s := s) (ψ := ψ) (ζ := ζ) vg (fun j => (vg j + s) / 2 + β₀) (by
      intro j hj
      obtain ⟨hlo', hhi'⟩ := hvg j hj
      exact controlled_estimate_of_family hψ hηF
        (fun N hN => by
          obtain ⟨D, c, hD, hc, hB⟩ := hfam N hN
          exact ⟨D, c, hD, hc, hB (vg j) hlo' hhi'⟩)
        hs hs2 (hlo.trans_le hlo') (hhi'.trans hhi) hζ)
  refine ⟨η, min D₀ (1 / 4), c, hη, lt_min hD₀ (by norm_num), hc, ?_⟩
  intro v hv hvhi ρ hρ hρD hρ1 P m T hcfg hpre
  have hρD₀ : ρ < D₀ := hρD.trans_le (min_le_left _ _)
  have hρs : ρ ≤ 1 / 4 := (hρD.trans_le (min_le_right _ _)).le
  let j : ℕ := ⌊(v - lo) / h⌋₊
  have hq : 0 ≤ (v - lo) / h := div_nonneg (by linarith) hh.le
  have hjle : (j : ℝ) ≤ (v - lo) / h := Nat.floor_le hq
  have hjgt : (v - lo) / h < j + 1 := Nat.lt_floor_add_one _
  have hvgj : vg j ≤ v := by
    dsimp [vg]
    rw [le_div_iff₀ hh] at hjle
    linarith
  have hvgj' : v ≤ vg j + h := by
    dsimp [vg]
    rw [div_lt_iff₀ hh] at hjgt
    linarith
  have hjJ : j < J := by
    apply Nat.lt_succ_of_le
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hh.le)
  have hvg0 : 0 ≤ vg j := hlo.le.trans (hvg j hjJ).1
  have hcfg' : Cfg ρ η s (vg j) P m T :=
    hcfg.shift_dimensions hρ le_rfl (by linarith) (by linarith)
  have hpre' : BinaryPrefixes ρ ψ (vg j) P := by
    have := binaryPrefixes_lower hρ hρs hh.le hvg0 hvgj hvgj' hcfg.2.2.1 hpre
    simpa only [sub_add_cancel] using this
  have hbound := hgrid j hjJ ρ hρ hρD₀ P m T hcfg' hpre'
  refine le_trans ?_ hbound
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
  linarith

/-- The frozen `R` predicate gives the longitudinal incidence bound. -/
theorem incidenceBound_of_rfrozen {s d b : ℝ} (h : RFrozen s d b) :
    Submission.Obl.br3_rw_small_slope_preprojection_extraction.Longitudinal.IncidenceBound
      s d b := by
  intro α hα
  obtain ⟨η, D, c, hη, hD, hc, hR⟩ := h α hα
  refine ⟨η, D, c, hη, hD, hc, ?_⟩
  intro ρ hρ hρD P m T hm hcfg
  refine hR ρ hρ hρD P m T ⟨hcfg.nonempty, hcfg.point_bound, hcfg.point_sep,
    (nonconcentrated_iff _ _ _ _).mp hcfg.point_nc, hm, fun x hx => ?_⟩
  refine ⟨hcfg.card_eq x hx, hcfg.line_bound x hx, hcfg.line_sep x hx, ?_,
    hcfg.incident x hx⟩
  exact (nonconcentrated_iff _ _ _ _).mp (hcfg.line_nc x hx)

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
