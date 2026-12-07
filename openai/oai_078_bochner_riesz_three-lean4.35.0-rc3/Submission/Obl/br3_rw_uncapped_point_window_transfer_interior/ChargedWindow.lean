/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/ChargedWindow.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.LocalCoverB
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.ChargedLift
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointPrefixes

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow

open Finset
open Submission.Lib.BR3Incidence (Plane Nonconcentrated)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion
  (cell cell_subset cell_nonempty mem_cell mesh mesh_pos mesh_mono mesh_window_factor)

/-- Express a charged population inequality in actual occupied counts.
Both counts belong to the same original pencil; root cells are included. -/
theorem charge_in_prefix_counts (N k l : ℕ) (S : Finset Plane) (hne : S.Nonempty)
    (f : ℕ → ℕ)
    (hk : ∀ z ∈ S, (cell S (blockGrid N k) z).card = f k)
    (hl : ∀ z ∈ S, (cell S (blockGrid N l) z).card = f l)
    {G Q : ℝ} (hcharge : G * (f l : ℝ) ≤ Q * (f k : ℝ)) :
    G * ((S.image (blockGrid N k)).card : ℝ) ≤
      Q * ((S.image (blockGrid N l)).card : ℝ) := by
  classical
  obtain ⟨z, hz⟩ := hne
  have hmul (j : ℕ) (hj : ∀ y ∈ S, (cell S (blockGrid N j) y).card = f j) :
      ((S.image (blockGrid N j)).card : ℝ) * f j = S.card := by
    have hh := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
      S (blockGrid N j) z hz (fun y hy => (hj y hy).trans (hj z hz).symm)
    rw [hj z hz] at hh
    exact_mod_cast hh.symm
  have hfl : 0 < (f l : ℝ) := by
    rw [← hl z hz]
    exact Nat.cast_pos.mpr (card_pos.mpr (cell_nonempty hz))
  apply (mul_le_mul_iff_left₀ hfl).mp
  calc
    G * ((S.image (blockGrid N k)).card : ℝ) * f l =
        (G * f l) * ((S.image (blockGrid N k)).card : ℝ) := by ring
    _ ≤ (Q * f k) * ((S.image (blockGrid N k)).card : ℝ) :=
      mul_le_mul_of_nonneg_right hcharge (Nat.cast_nonneg _)
    _ = Q * (S.card : ℝ) := by rw [mul_right_comm, mul_assoc, hmul k hk]
    _ = Q * ((S.image (blockGrid N l)).card : ℝ) * f l := by
      rw [mul_assoc, hmul l hl]

/-- A lower occupied-count ratio gives the upper population ratio needed
for the point ball bound in the actual chart. -/
theorem population_upper_of_prefix_lower (N a k : ℕ) (P : Finset Plane)
    (hne : P.Nonempty) (p : ℕ → ℕ)
    (ha : ∀ z ∈ P, (cell P (blockGrid N a) z).card = p a)
    (hk : ∀ z ∈ P, (cell P (blockGrid N k) z).card = p k)
    {C : ℝ}
    (hcount : ((P.image (blockGrid N a)).card : ℝ) ≤
      C * ((P.image (blockGrid N k)).card : ℝ)) :
    (p k : ℝ) ≤ C * p a := by
  classical
  obtain ⟨z, hz⟩ := hne
  have hmul (j : ℕ) (hj : ∀ y ∈ P, (cell P (blockGrid N j) y).card = p j) :
      ((P.image (blockGrid N j)).card : ℝ) * p j = P.card := by
    have hh := Submission.Obl.br3_rw_multiscale_of_expansion.card_eq_cells_mul_population
      P (blockGrid N j) z hz (fun y hy => (hj y hy).trans (hj z hz).symm)
    rw [hj z hz] at hh
    exact_mod_cast hh.symm
  have hHk : 0 < ((P.image (blockGrid N k)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨blockGrid N k z, mem_image_of_mem _ hz⟩)
  apply (mul_le_mul_iff_right₀ hHk).mp
  calc
    ((P.image (blockGrid N k)).card : ℝ) * p k =
        ((P.image (blockGrid N a)).card : ℝ) * p a := (hmul k hk).trans (hmul a ha).symm
    _ ≤ (C * ((P.image (blockGrid N k)).card : ℝ)) * p a :=
      mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
    _ = ((P.image (blockGrid N k)).card : ℝ) * (C * p a) := by ring

/-- The actual parent corner bounds every point of its cell coordinatewise. -/
theorem pointOrigin_cell_coordinates (N a : ℕ) (P : Finset Plane)
    (x y : Plane) (hy : y ∈ cell P (blockGrid N a) x) (i : Fin 2) :
    0 ≤ y i - pointOrigin N a x i ∧
      y i - pointOrigin N a x i ≤ mesh N a := by
  have hlabel := congrFun (mem_cell.mp hy).2 i
  have hlow := Int.floor_le ((2 : ℝ) ^ (N * a) * y i)
  have hupp := Int.lt_floor_add_one ((2 : ℝ) ^ (N * a) * y i)
  change blockGrid N a y i = blockGrid N a x i at hlabel
  change ((blockGrid N a y i : ℤ) : ℝ) ≤ _ at hlow
  change _ < ((blockGrid N a y i : ℤ) : ℝ) + 1 at hupp
  rw [hlabel] at hlow hupp
  have hpow : 0 < (2 : ℝ) ^ (N * a) := by positivity
  rw [pointOrigin_apply]
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hpow).mpr (by nlinarith))
  · rw [mesh]
    apply (le_div_iff₀ hpow).mpr
    have hcancel : ((blockGrid N a x i : ℝ) / (2 : ℝ) ^ (N * a)) *
        (2 : ℝ) ^ (N * a) = blockGrid N a x i := div_mul_cancel₀ _ hpow.ne'
    nlinarith

/-- A bounded point has a bounded dyadic parent corner, including negative
coordinates on the boundary of the original square. -/
theorem pointOrigin_coordinate_bound (N a : ℕ) (x : Plane) (i : Fin 2)
    (hx : |x i| ≤ 1) : |pointOrigin N a x i| ≤ 1 := by
  have hpow : 0 < (2 : ℝ) ^ (N * a) := by positivity
  have hlo : -((2 : ℤ) ^ (N * a)) ≤ blockGrid N a x i := by
    apply Int.le_floor.mpr
    simp only [Int.cast_neg, Int.cast_pow, Int.cast_ofNat]
    nlinarith [(abs_le.mp hx).1]
  have hhi := Int.floor_le ((2 : ℝ) ^ (N * a) * x i)
  change ((blockGrid N a x i : ℤ) : ℝ) ≤ _ at hhi
  have hlo' : -((2 : ℝ) ^ (N * a)) ≤ (blockGrid N a x i : ℝ) := by
    exact_mod_cast hlo
  rw [pointOrigin_apply, abs_le]
  constructor
  · apply (le_div_iff₀ hpow).mpr
    linarith
  · apply (div_le_iff₀ hpow).mpr
    nlinarith [(abs_le.mp hx).2]

/-- A point window with controlled original population ratios and point
prefixes gives a lower bound for the original line union. The two actual
pencil populations at `b` and `b-a` are retained explicitly. -/
theorem profile_charged_window_bound (N a b J : ℕ) (hN : 0 < N) (hab : a ≤ b)
    {s d₀ v β ψ ψ' ηB DB cB ρ η K A : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hv : 0 < v) (hv2 : v ≤ 2)
    (hB : ∀ δ : ℝ, 0 < δ → δ < DB →
      ∀ (Q : Finset Plane) (m' : ℕ) (U : Plane → Finset Plane),
        Cfg δ ηB s v Q m' U → BinaryPrefixes δ ψ v Q →
        cB * δ ^ (-β) * m' ≤ ((Q.biUnion U).card : ℝ))
    (hcB : 0 ≤ cB) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η)
    (hρmesh : ρ ≤ mesh N b) (hDB : 3 * mesh N (b - a) < DB)
    (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hpA : 9 * K * (4 * (2 : ℝ) ^ N) ^ v ≤ A)
    (hlA : ρ ^ (-η) * (6 : ℝ) ^ s ≤ A)
    (hJ : 1 ≤ J)
    (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * mesh N (b - a)) ^ (-ηB))
    (hbudget : (3 * mesh N (b - a)) ^ (-ψ') * ((2 : ℝ) ^ N) ^ v ≤
      (3 * mesh N (b - a)) ^ (-ψ))
    (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
    (hcfg : Cfg ρ η s d₀ P m T) (hPsize : P.card < 2 ^ J) (hmsize : m < 2 ^ J)
    (p f : ℕ → ℕ)
    (hpointpop : ∀ k, k ≤ b → ∀ x ∈ P,
      (cell P (blockGrid N k) x).card = p k)
    (hlinepop : ∀ k, k ≤ b → ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun l' => blockGrid N k l' = blockGrid N k l)).card = f k)
    (hlower : ∀ k, a ≤ k → k ≤ b →
      (p k : ℝ) ≤ K * (mesh N k / mesh N a) ^ v * p a)
    (hupper : ∀ k, k ≤ b - a → ((P.image (blockGrid N (a + k))).card : ℝ) ≤
      ((3 * mesh N (b - a)) ^ (-ψ') * ((2 : ℝ) ^ (N * k)) ^ v) *
        (P.image (blockGrid N a)).card) :
    cB * (3 * mesh N (b - a)) ^ (-β) * m * (f b : ℝ) ≤
      (379456 * J * (f (b - a) : ℝ)) * ((P.biUnion T).card : ℝ) := by
  classical
  have hrpos := mesh_pos N a
  have hhpos := mesh_pos N (b - a)
  obtain ⟨x, hx⟩ := hcfg.1
  let S := cell P (blockGrid N a) x
  let o := pointOrigin N a x
  have hm : 0 < m := hcfg.2.2.2.2.1
  have hTx : (T x).Nonempty := by
    rw [← card_pos, (hcfg.2.2.2.2.2 x hx).1]
    exact hm
  obtain ⟨l, hl⟩ := hTx
  have hfpos : 0 < f (b - a) := by
    rw [← hlinepop (b - a) (Nat.sub_le b a) x hx l hl]
    exact card_pos.mpr ⟨l, mem_filter.mpr ⟨hl, rfl⟩⟩
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1.le (by linarith)
  have hρr : ρ ≤ mesh N a := hρmesh.trans (mesh_mono N hab)
  have hρh : ρ ≤ mesh N (b - a) :=
    hρmesh.trans (mesh_mono N (Nat.sub_le b a))
  have hincscale : ρ / (4 * mesh N a) ≤ mesh N (b - a) := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * mesh N a)).mpr
    have hmul := mesh_window_factor N a b hab
    nlinarith [mesh_pos N b]
  have hpoint : Nonconcentrated (mesh N (b - a)) v A
      (S.image (pointChart (mesh N a) o)) := by
    apply (pointChart_window_nonconcentrated N a b hab P p hpointpop hv.le hK
      hlower hx o (by nlinarith [mesh_pos N (b - a)])).mono_constant
        (mesh_pos N (b - a)) hpA
  have hprefix : ∀ Q : Finset Plane, Q ⊆ S.image (pointChart (mesh N a) o) →
      (∀ y ∈ Q, ∀ z ∈ Q, y ≠ z → 3 * mesh N (b - a) ≤ dist y z) →
      BinaryPrefixes (3 * mesh N (b - a)) ψ v Q := by
    intro Q hQ hsep
    apply pointChart_window_binary_prefixes N a (b - a) hN P hx
      (fun k hk y hy z hz => (hpointpop k (by omega) y hy).trans
        (hpointpop k (by omega) z hz).symm)
      (by positivity) hv.le hbudget hupper Q hQ
    intro y hy z hz hyz
    have hh : 2 * mesh N (b - a) ≤ dist y z := by
      linarith [hsep y hy z hz hyz]
    simpa only [mesh, mul_one_div] using hh
  have hlocal := chart_covering_bound N (b - a) (f (b - a)) m J
    hs hs1 hv hv2 hB hcB (mesh_pos N a) hρ hρr rfl hρh hincscale hDB
    hA hC hlA hfpos hm hJ hloss S T o (cell_nonempty hx)
    ((card_le_card (cell_subset P (blockGrid N a) x)).trans_lt hPsize) hmsize
    (fun y hy i => pointOrigin_cell_coordinates N a P x y hy i)
    (fun y hy => (hcfg.2.1 y ((cell_subset P (blockGrid N a) x) hy)).1)
    (by
      intro y hy
      have hyP := (cell_subset P (blockGrid N a) x) hy
      obtain ⟨hcard, hbox, hsep, hnc, hinc⟩ := hcfg.2.2.2.2.2 y hyP
      exact ⟨hcard, fun l hl => (hbox l hl).1, hnc, hinc,
        fun l hl => (hlinepop (b - a) (Nat.sub_le b a) y hyP l hl).le⟩)
    hpoint hprefix
  have hcharged := charged_chart_lift N a b hab o
    (pointOrigin_coordinate_bound N a x 0 (hcfg.2.1 x hx).1)
    P S T (cell_subset P (blockGrid N a) x) (Nat.cast_nonneg (f b))
    (fun y hy l hl => (by
      rw [hlinepop b le_rfl y hy l hl])) hlocal
  have hden : 0 < 7744 * (J : ℝ) * (f (b - a) : ℝ) := by
    have : 0 < (f (b - a) : ℝ) := Nat.cast_pos.mpr hfpos
    have : 0 < (J : ℝ) := Nat.cast_pos.mpr (by omega : 0 < J)
    positivity
  rw [div_mul_eq_mul_div] at hcharged
  have h := (div_le_iff₀ hden).mp hcharged
  change cB * (3 * mesh N (b - a)) ^ (-β) * m * (f b : ℝ) ≤
    (49 * ((P.biUnion T).card : ℝ)) * (7744 * J * (f (b - a) : ℝ)) at h
  convert h using 1 <;> ring

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow
