-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/WindowSource.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CutoffEnergy
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.WindowCounts
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.BallChart

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/WindowSource.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open Finset
open Submission.Lib.BR3Incidence

/-- Pull back a normalized law under an injective similarity. Radii whose
images exceed one use the total population, so no large-radius law is needed. -/
theorem nonconcentrated_of_similarity_image
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [DecidableEq F]
    {S : Finset E} {e : E → F} {δ M D C : ℝ}
    (hδ : 0 < δ) (hM : 0 < M) (hD : 0 ≤ D) (hC : 1 ≤ C)
    (he : Function.Injective e) (hdist : ∀ x y, dist (e x) (e y) = M * dist x y)
    (hNC : Nonconcentrated δ D C (S.image e)) :
    Nonconcentrated (δ / M) D (C * M ^ D) S := by
  classical
  have hScard : (S.image e).card = S.card := card_image_of_injective _ he
  intro z r hr hr1
  have hr0 : 0 < r := (div_pos hδ hM).trans_le hr
  have hδMr : δ ≤ M * r := by
    have hh := (div_le_iff₀ hM).mp hr
    linarith
  have hcount : ((S.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
      C * (M * r) ^ D * S.card := by
    by_cases hsmall : M * r ≤ 1
    · have hcard : ((S.image e).filter (fun y => dist y (e z) ≤ M * r)).card =
          (S.filter (fun x => dist x z ≤ r)).card := by
        rw [filter_image]
        simp_rw [hdist, mul_le_mul_iff_right₀ hM]
        exact card_image_of_injective _ he
      have hh := hNC (e z) (M * r) hδMr hsmall
      rwa [hcard, hScard] at hh
    · have hpower : 1 ≤ (M * r) ^ D := Real.one_le_rpow (le_of_lt (lt_of_not_ge hsmall)) hD
      calc
        _ ≤ (S.card : ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
        _ ≤ C * (M * r) ^ D * S.card :=
          le_mul_of_one_le_left (Nat.cast_nonneg _)
            (one_le_mul_of_one_le_of_one_le hC hpower)
  exact hcount.trans_eq (by rw [Real.mul_rpow hM.le hr0.le]; ring)

/-- Prefix growth starting at an arbitrary physical mesh gives the actual
point law at that mesh. Rescaling pays exactly `M^D`, a fixed chart factor. -/
theorem point_nc_of_shifted_prefix_levels {S : Finset Plane}
    {q : ℕ → Plane → Fin 2 → ℤ} {N k : ℕ} {M D B : ℝ}
    (hN : 0 < N) (hM : 0 < M)
    (hq : ∀ j x i, q j x i = ⌊M * (2 : ℝ) ^ (N * j) * x i⌋)
    (hreg : ∀ j ≤ k, ∀ x ∈ S, ∀ y ∈ S,
      (S.filter (fun z => q j z = q j x)).card = (S.filter (fun z => q j z = q j y)).card)
    (hS : S.Nonempty) (hD : 0 ≤ D) (hD2 : D ≤ 2) (hB : 1 ≤ B)
    (hcount : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ D ≤ B * (S.image (q j)).card) :
    Nonconcentrated (6 / (M * (2 : ℝ) ^ (N * k))) D
      ((36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) * M ^ D) S := by
  classical
  let e : Plane → Plane := fun x => M • x
  let q' : ℕ → Plane → Fin 2 → ℤ := fun j x i => ⌊(2 : ℝ) ^ (N * j) * x i⌋
  let S' := S.image e
  have he : Function.Injective e := by
    intro x y hxy
    have hh := congrArg (fun z : Plane => M⁻¹ • z) hxy
    simpa only [e, smul_smul, inv_mul_cancel₀ hM.ne', one_smul] using hh
  have hdist (x y : Plane) : dist (e x) (e y) = M * dist x y := by
    simp only [e, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hM]
  have hgrid (j : ℕ) (x : Plane) : q' j (e x) = q j x := by
    funext i
    rw [hq]
    change ⌊(2 : ℝ) ^ (N * j) * (M * x i)⌋ = ⌊M * (2 : ℝ) ^ (N * j) * x i⌋
    congr 1
    ring
  have hfiber (j : ℕ) (x : Plane) :
      (S'.filter (fun z => q' j z = q' j (e x))).card =
        (S.filter (fun z => q j z = q j x)).card := by
    dsimp only [S']
    rw [filter_image]
    simp_rw [hgrid]
    exact card_image_of_injective _ he
  have hprefix (j : ℕ) : (S'.image (q' j)).card = (S.image (q j)).card := by
    dsimp only [S']
    rw [image_image]
    congr 1
    exact image_congr (fun x _ => hgrid j x)
  have hreg' : ∀ j ≤ k, ∀ x ∈ S', ∀ y ∈ S',
      (S'.filter (fun z => q' j z = q' j x)).card =
        (S'.filter (fun z => q' j z = q' j y)).card := by
    intro j hj z hz u hu
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ S, e x = z := mem_image.mp hz
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ S, e y = u := mem_image.mp hu
    rw [hfiber, hfiber]
    exact hreg j hj x hx y hy
  have hNC : Nonconcentrated (6 / (2 : ℝ) ^ (N * k)) D
      (36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) S' := by
    apply point_nc_of_prefix_levels hN (fun _ _ _ => rfl) hreg'
      (hS.image e) hD hD2 hB
    intro j hj
    rw [hprefix]
    exact hcount j hj
  have hconstant : 1 ≤ 36 * B * (2 : ℝ) ^ ((N : ℝ) * D) := by
    have hp : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * D) := Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hh := nonconcentrated_of_similarity_image (by positivity) hM hD hconstant he hdist hNC
  have hmesh : 6 / (M * (2 : ℝ) ^ (N * k)) = (6 / (2 : ℝ) ^ (N * k)) / M := by
    field_simp
  rw [hmesh]
  exact hh

/-- Actual window counts, rather than a normalized law incorrectly
inherited from the whole point set, supply NC inside every occupied parent. -/
theorem point_cell_nc_of_window_counts {P : Finset Plane}
    {q : ℕ → Plane → Fin 2 → ℤ} {N a k : ℕ} {D B : ℝ}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hreg : ∀ j ≤ a + k, ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card)
    (hD : 0 ≤ D) (hD2 : D ≤ 2) (hB : 1 ≤ B)
    (hcount : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ D * (P.image (q a)).card ≤
      B * (P.image (q (a + j))).card)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    Nonconcentrated (6 / (2 : ℝ) ^ (N * (a + k))) D
      ((36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) * ((2 : ℝ) ^ (N * a)) ^ D)
      (P.filter (fun z => q a z = q a x₀)) := by
  classical
  let S := P.filter (fun z => q a z = q a x₀)
  have hS : S.Nonempty := ⟨x₀, mem_filter.mpr ⟨hx₀, rfl⟩⟩
  have href (j : ℕ) : ∀ x ∈ P, ∀ y ∈ P,
      q (a + j) x = q (a + j) y → q a x = q a y := by
    intro x _ y _ hxy
    exact Coarse.level_nest hq (Nat.le_add_right a j) hxy
  have hfiber (j : ℕ) (x : Plane) (hx : x ∈ S) :
      (S.filter (fun z => q (a + j) z = q (a + j) x)).card =
        (P.filter (fun z => q (a + j) z = q (a + j) x)).card := by
    exact congrArg Finset.card
      (Submission.Obl.br3_rw_multiscale_of_expansion.cell_of_refinement (href j) hx₀ hx)
  have hregS : ∀ j ≤ k, ∀ x ∈ S, ∀ y ∈ S,
      (S.filter (fun z => q (a + j) z = q (a + j) x)).card =
        (S.filter (fun z => q (a + j) z = q (a + j) y)).card := by
    intro j hj x hx y hy
    rw [hfiber j x hx, hfiber j y hy]
    exact hreg (a + j) (Nat.add_le_add_left hj a) x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  have hHa : (0 : ℝ) < (P.image (q a)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨q a x₀, mem_image_of_mem _ hx₀⟩)
  have hgrowth : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ D ≤
      B * (S.image (q (a + j))).card := by
    intro j hj
    have hbranch := regular_children_mul_roots P (q a) (q (a + j)) (href j)
      (hreg a (Nat.le_add_right a k)) (hreg (a + j) (Nat.add_le_add_left hj a)) hx₀
    have hbranch' : ((S.image (q (a + j))).card : ℝ) * (P.image (q a)).card =
        (P.image (q (a + j))).card := by exact_mod_cast hbranch
    apply (mul_le_mul_iff_of_pos_right hHa).mp
    calc
      _ ≤ B * (P.image (q (a + j))).card := hcount j hj
      _ = _ := by rw [← hbranch']; ring
  have hshift : ∀ j x i, q (a + j) x i =
      ⌊(2 : ℝ) ^ (N * a) * (2 : ℝ) ^ (N * j) * x i⌋ := by
    intro j x i
    rw [hq, Nat.mul_add, pow_add]
  have hh := point_nc_of_shifted_prefix_levels hN (by positivity)
    hshift hregS hS hD hD2 hB hgrowth
  simpa only [Nat.mul_add, pow_add] using hh

/-- The point chart uses the actual conditional spatial law, including its
normalization constant. There is no selection or change in population. -/
theorem ballPoint_nonconcentrated {ρ R D C : ℝ} {S : Finset Plane}
    (hρ : 0 < ρ) (hR : 0 < R) (hD : 0 ≤ D) (hC : 1 ≤ C)
    (hNC : Nonconcentrated ρ D C S) (a : Plane) :
    Nonconcentrated (ρ / (4 * R)) D (C * (4 * R) ^ D) (S.image (ballPoint R a)) := by
  classical
  have hinv : Function.Injective (unballPoint R a) :=
    Function.LeftInverse.injective (ballPoint_unballPoint hR a)
  have hdist (u v : Plane) :
      dist (unballPoint R a u) (unballPoint R a v) = (4 * R) * dist u v := by
    have hh := ballPoint_dist hR a (unballPoint R a u) (unballPoint R a v)
    rw [ballPoint_unballPoint hR, ballPoint_unballPoint hR] at hh
    have h4 : 4 * R ≠ 0 := by positivity
    exact ((eq_div_iff h4).mp hh).symm.trans (mul_comm _ _)
  have hpop : (S.image (ballPoint R a)).image (unballPoint R a) = S := by
    rw [image_image]
    have hf : unballPoint R a ∘ ballPoint R a = id :=
      funext (fun x => unballPoint_ballPoint hR a x)
    rw [hf, image_id]
  apply nonconcentrated_of_similarity_image hρ (by positivity) hD hC hinv hdist
  rwa [hpop]

/-- A verified conditional point law supplies the local configuration.
The original FULL pencil rows are kept; no pencil regularity is inferred
after selecting an incidence subgraph. -/
theorem ballChart_toFullyRaw_of_point_nc {ρ R η η' s d β C : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hη' : 0 ≤ η') (hs : 0 ≤ s)
    (hρR : ρ ≤ R) (hR1 : R ≤ 1) (hβ : 0 ≤ β) (hC : 1 ≤ C)
    {P A : Finset Plane} {m : ℕ} {T : Plane → Finset Plane} {a : Plane}
    (cfg : FullyRawConfiguration ρ η s d P m T) (hAP : A ⊆ P) (ha : a ∈ A)
    (hrad : ∀ x ∈ A, dist x a ≤ R) (hNC : Nonconcentrated ρ β C A)
    (hpointfactor : C * (4 * R) ^ β ≤ (ρ / (4 * R)) ^ (-η'))
    (hlinefactor : ρ ^ (-η) * (8 : ℝ) ^ s ≤ (ρ / (4 * R)) ^ (-η')) :
    FullyRawConfiguration (ρ / (4 * R)) η' s β
      (A.image (ballPoint R a)) m (ballFamily R a T) := by
  classical
  have hR : 0 < R := hρ.trans_le hρR
  have hδ : 0 < ρ / (4 * R) := by positivity
  have hδ1 : ρ / (4 * R) ≤ 1 := by
    rw [div_le_one (by positivity : 0 < 4 * R)]
    linarith
  have hone : 1 ≤ (ρ / (4 * R)) ^ (-η') :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (neg_nonpos.mpr hη')
  have cfg0 := ballChart_toFullyRaw (β := 0) hρ hρ1 hη hs hρR hR1 cfg hAP ha hrad
    (fun z r _ => by
      simpa only [Real.rpow_zero, one_mul] using
        (Nat.cast_le.mpr (card_filter_le A (fun x => dist x z ≤ r)) :
          ((A.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ A.card))
    (by simpa only [Real.rpow_zero] using hone) hlinefactor
  exact ⟨cfg0.nonempty, cfg0.point_box,
    (ballPoint_nonconcentrated hρ hR hβ hC hNC a).mono_constant hδ hpointfactor,
    cfg0.mass_pos, cfg0.fiber⟩

/-- A cutoff at most twice the requested mesh costs only `2^D` in the
original normalized counting law. Separation is not required. -/
theorem nonconcentrated_of_comparable_cutoff {E : Type*} [PseudoMetricSpace E]
    {S : Finset E} {ρ δ D C : ℝ} (hρ : 0 < ρ) (hδ : δ ≤ 2 * ρ)
    (hD : 0 ≤ D) (hC : 1 ≤ C) (hNC : Nonconcentrated δ D C S) :
    Nonconcentrated ρ D (C * (2 : ℝ) ^ D) S := by
  classical
  intro z r hr hr1
  have hr0 : 0 < r := hρ.trans_le hr
  have hlarge : max δ r ≤ 2 * r := max_le (by linarith) (by linarith)
  have hsub : S.filter (fun x => dist x z ≤ r) ⊆ S.filter (fun x => dist x z ≤ max δ r) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans (le_max_right _ _)⟩
  calc
    _ ≤ ((S.filter (fun x => dist x z ≤ max δ r)).card : ℝ) :=
      Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ C * (max δ r) ^ D * S.card := hNC.count_le hC hD z _ (le_max_left _ _)
    _ ≤ C * (2 * r) ^ D * S.card :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hr0.le.trans (le_max_right _ _)) hlarge hD) (by linarith))
          (Nat.cast_nonneg _)
    _ = _ := by rw [Real.mul_rpow (by norm_num) hr0.le]; ring

/-- The frozen terminal grid is fine enough to give the conditional law at
the ORIGINAL mesh. Its extra factor four is independent of the depth. -/
theorem point_cell_nc_of_window_counts_at_mesh {ρ D B : ℝ} {P : Finset Plane}
    {q : ℕ → Plane → Fin 2 → ℤ} {N a n : ℕ}
    (hρ : 0 < ρ) (hN : 0 < N) (ha : a ≤ n)
    (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hreg : ∀ j ≤ n, ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card)
    (hD : 0 ≤ D) (hD2 : D ≤ 2) (hB : 1 ≤ B)
    (hterminal : 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4)
    (hcount : ∀ j ≤ n - a, ((2 : ℝ) ^ (N * j)) ^ D * (P.image (q a)).card ≤
      B * (P.image (q (a + j))).card)
    {x₀ : Plane} (hx₀ : x₀ ∈ P) :
    Nonconcentrated ρ D
      ((144 * B * (2 : ℝ) ^ ((N : ℝ) * D)) * ((2 : ℝ) ^ (N * a)) ^ D)
      (P.filter (fun z => q a z = q a x₀)) := by
  have hreg' : ∀ j ≤ a + (n - a), ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card := by
    simpa only [Nat.add_sub_of_le ha] using hreg
  have hNC := point_cell_nc_of_window_counts hN hq hreg' hD hD2 hB hcount hx₀
  rw [Nat.add_sub_of_le ha] at hNC
  have hcutoff : 6 / (2 : ℝ) ^ (N * n) ≤ 2 * ρ := by
    have hh := mul_le_mul_of_nonneg_left hterminal (by norm_num : (0 : ℝ) ≤ 6)
    have hh' : 6 / (2 : ℝ) ^ (N * n) ≤ (3 / 2 : ℝ) * ρ := by
      convert hh using 1 <;> ring
    linarith
  have hNpower : 1 ≤ (2 : ℝ) ^ ((N : ℝ) * D) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hMpower : 1 ≤ ((2 : ℝ) ^ (N * a)) ^ D :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) hD
  have hC : 1 ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) * ((2 : ℝ) ^ (N * a)) ^ D := by
    have hh := one_le_mul_of_one_le_of_one_le hB hNpower
    have hh' := one_le_mul_of_one_le_of_one_le hh hMpower
    nlinarith
  have h2 : (2 : ℝ) ^ D ≤ 4 := by
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hD2).trans_eq (by norm_num)
  apply (nonconcentrated_of_comparable_cutoff hρ hcutoff hD hC hNC).mono_constant hρ
  have hh := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ (36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) * ((2 : ℝ) ^ (N * a)) ^ D by positivity)
  exact hh.trans_eq (by ring)

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
