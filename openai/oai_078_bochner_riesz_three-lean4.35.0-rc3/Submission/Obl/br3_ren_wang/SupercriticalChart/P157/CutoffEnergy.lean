-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/CutoffEnergy.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.NearFar
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CoarseTransfer
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.StripCells

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/CutoffEnergy.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence

/-- An energy can use a stronger point dimension only above a coarse
cutoff. All collisions below that cutoff are charged to their ACTUAL
point population, rather than to a false fine-scale Frostman law. -/
theorem subset_clipped_energy_of_coarse_nc {E : Type*} [PseudoMetricSpace E]
    {ρ h D C θ s B p : ℝ} {P Q : Finset E}
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hh1 : h ≤ 1) (hC : 1 ≤ C)
    (hNC : Nonconcentrated h D C P) (hQP : Q ⊆ P)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s) (hsD : s < D * θ)
    (hB : 0 ≤ B) (hQB : (Q.card : ℝ) ≤ B) (x : E)
    (hp : ((P.filter (fun y => dist x y ≤ h)).card : ℝ) ≤ p) :
    ∑ y ∈ Q, (clippedDistance ρ x y) ^ (-s) ≤
      ρ ^ (-s) * p + ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (D * θ) s := by
  classical
  have hh : 0 < h := hρ.trans_le hρh
  have hρ1 : ρ ≤ 1 := hρh.trans hh1
  have hpoint (y : E) : (clippedDistance ρ x y) ^ (-s) ≤
      (if dist x y ≤ h then ρ ^ (-s) else 0) + (clippedDistance h x y) ^ (-s) := by
    by_cases hy : dist x y ≤ h
    · rw [ite_eq_left hy]
      have hc : (clippedDistance ρ x y) ^ (-s) ≤ ρ ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos hρ (clippedDistance_bounds hρ1 x y).1 (neg_nonpos.mpr hs)
      exact hc.trans (le_add_of_nonneg_right (Real.rpow_nonneg (hh.le.trans
        (clippedDistance_bounds hh1 x y).1) _))
    · rw [ite_eq_right hy, zero_add]
      have hmin : h ≤ min 1 (dist x y) := le_min hh1 (le_of_lt (lt_of_not_ge hy))
      simp only [clippedDistance, max_eq_right (hρh.trans hmin), max_eq_right hmin, le_refl]
  have hlocal : ((Q.filter (fun y => dist x y ≤ h)).card : ℝ) ≤ p := by
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hQP))).trans hp
  have he := subset_clipped_energy hh hh1 hC hNC hQP hθ hθ1 hs hsD hB hQB x
  calc
    _ ≤ ∑ y ∈ Q, ((if dist x y ≤ h then ρ ^ (-s) else 0) +
        (clippedDistance h x y) ^ (-s)) := sum_le_sum (fun y _ => hpoint y)
    _ = ρ ^ (-s) * (Q.filter (fun y => dist x y ≤ h)).card +
        ∑ y ∈ Q, (clippedDistance h x y) ^ (-s) := by
      rw [sum_add_distrib, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlocal (by positivity)) he

/-- Exact prefix populations transfer the proved occupied-cell ball law
back to ALL original points above the cutoff. The constant depends on the
fixed block length; no point representatives or fine separation are needed. -/
theorem point_nc_of_prefix_levels {S : Finset Plane} {q : ℕ → Plane → Fin 2 → ℤ}
    {N k : ℕ} {D B : ℝ}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hreg : ∀ j ≤ k, ∀ x ∈ S, ∀ y ∈ S,
      (S.filter (fun z => q j z = q j x)).card = (S.filter (fun z => q j z = q j y)).card)
    (hS : S.Nonempty) (hD : 0 ≤ D) (hD2 : D ≤ 2) (hB : 1 ≤ B)
    (hcount : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ D ≤ B * (S.image (q j)).card) :
    Nonconcentrated (6 / (2 : ℝ) ^ (N * k)) D
      (36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) S := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  let μ := (S.filter (fun y => q k y = q k x₀)).card
  have hμ : ∀ x ∈ S, (S.filter (fun y => q k y = q k x)).card = μ :=
    fun x hx => hreg k le_rfl x hx x₀ hx₀
  have hmass := Coarse.card_eq_cells_mul hμ
  intro z r hr hr1
  let A := (S.image (q k)).filter (fun c => ∃ x ∈ S, q k x = c ∧ dist x z ≤ r)
  have hsub : S.filter (fun x => dist x z ≤ r) ⊆ S.filter (fun x => q k x ∈ A) := by
    intro x hx
    obtain ⟨hxS, hxr⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS, mem_filter.mpr
      ⟨mem_image_of_mem _ hxS, x, hxS, rfl, hxr⟩⟩
  have hc := Coarse.cells_ball_of_levels hN hq hreg ⟨x₀, hx₀⟩ hD hD2 hB hcount z r hr
  have hpop : (S.card : ℝ) = (S.image (q k)).card * μ := by exact_mod_cast hmass
  calc
    _ ≤ ((S.filter (fun x => q k x ∈ A)).card : ℝ) := Nat.cast_le.mpr (card_le_card hsub)
    _ ≤ (A.card : ℝ) * μ := by exact_mod_cast Coarse.card_filter_mem_le hμ A
    _ ≤ ((36 * B * (2 : ℝ) ^ ((N : ℝ) * D)) * r ^ D * (S.image (q k)).card) * μ :=
      mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ = _ := by rw [hpop]; ring

/-- A ball at the cutoff contains only a fixed number of grid cells.
The estimate keeps the full common fine population of each cell. -/
theorem prefix_ball_population_le {M : ℝ} {S : Finset Plane}
    {g : Plane → Fin 2 → ℤ} {μ : ℕ}
    (hM : 0 < M) (hg : ∀ x i, g x i = ⌊M * x i⌋)
    (hμ : ∀ x ∈ S, (S.filter (fun y => g y = g x)).card = μ) (z : Plane) :
    ((S.filter (fun x => dist x z ≤ 6 / M)).card : ℝ) ≤ 13454 * μ := by
  classical
  have hgeq : g = fun x i => ⌊M * x i⌋ := funext (fun x => funext (hg x))
  have hpop : ∀ c ∈ S.image (fun x i => (⌊M * x i⌋ : ℤ)),
      (S.filter (fun x => (fun i => (⌊M * x i⌋ : ℤ)) = c)).card ≤ μ := by
    intro c _
    have hh := Coarse.fiber_card_le hμ c
    rw [hgeq] at hh
    exact hh
  have hwidth : M * (6 / M) ≤ (6 : ℝ) := by
    rw [mul_div_cancel₀ _ hM.ne']
  have hstrip := strip_population_le (M := M) (L := 6 / M) (w := 6 / M)
    (B := 6) (a := 0) hM (div_nonneg (by norm_num) hM.le)
    (by norm_num : (0 : ℝ) ≤ 6) hwidth (by norm_num : |(0 : ℝ)| ≤ 1) S z μ hpop
  have hsub : S.filter (fun x => dist x z ≤ 6 / M) ⊆
      S.filter (fun x => |x 0 - z 0| ≤ 6 / M ∧
        |x 1 - z 1 - (0 : ℝ) * (x 0 - z 0)| ≤ 6 / M) := by
    intro x hx
    obtain ⟨hxS, hxz⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS, (Coarse.abs_coord_le_dist x z 0).trans hxz,
      by simpa only [zero_mul, sub_zero] using (Coarse.abs_coord_le_dist x z 1).trans hxz⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans (hstrip.trans_eq ?_)
  congr 1
  field_simp
  ring

/-- Nearby original collisions with coarse point dimension `D`. The
ambient configuration contributes only its original pencil law here. -/
theorem nearby_collision_bound_of_coarse_nc {ρ η s d M h D C θ B p : ℝ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (cfg : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hh1 : h ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (hNC : Nonconcentrated h D C P)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsD : s < D * θ) (hB : 0 ≤ B)
    (Q : Plane → Finset Plane)
    (hQP : ∀ x ∈ P, Q x ⊆ P) (hQB : ∀ x ∈ P, ((Q x).card : ℝ) ≤ B)
    (hp : ∀ x ∈ P, ((P.filter (fun y => dist x y ≤ h)).card : ℝ) ≤ p) :
    (∑ x ∈ P, ∑ y ∈ Q x, (((T x) ∩ (T y)).card : ℝ)) ≤
      (64 * ρ ^ (-η) * ρ ^ s *
        (ρ ^ (-s) * p + ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (D * θ) s)) *
        P.card * M := by
  classical
  have hM : 0 ≤ M := cfg.mass_nonneg
  have hρ1 : ρ ≤ 1 := hρh.trans hh1
  have hrow (x : Plane) (hx : x ∈ P) :
      (∑ y ∈ Q x, (((T x) ∩ (T y)).card : ℝ)) ≤
        (64 * ρ ^ (-η) * ρ ^ s * M) *
          (ρ ^ (-s) * p + ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (D * θ) s) := by
    have he := subset_clipped_energy_of_coarse_nc hρ hρh hh1 hC hNC
      (hQP x hx) hθ hθ1 hs hsD hB (hQB x hx) x (hp x hx)
    calc _ ≤ ∑ y ∈ Q x,
          (64 * ρ ^ (-η) * ρ ^ s * M) * (clippedDistance ρ x y) ^ (-s) := by
            apply sum_le_sum
            intro y hy
            have hh := cfg.inter_card_le hρ hρ1 hη hs le_rfl hs1 hx (hQP x hx hy)
            convert hh using 1
            ring
      _ = (64 * ρ ^ (-η) * ρ ^ s * M) *
          ∑ y ∈ Q x, (clippedDistance ρ x y) ^ (-s) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc _ ≤ ∑ _x ∈ P,
        (64 * ρ ^ (-η) * ρ ^ s * M) *
          (ρ ^ (-s) * p + ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (D * θ) s) :=
      sum_le_sum hrow
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- A collision bound for retained incidences yields a bound on the original
union. This is the Cauchy step only; the preceding lemmas supply its energy. -/
theorem union_bound_of_original_collision_energy {X Y : Type*} [DecidableEq Y]
    {P : Finset X} {T W : X → Finset Y} {ζ M K : ℝ}
    (hP : P.Nonempty) (hM : 0 < M) (hζ : 0 ≤ ζ)
    (hW : ∀ x ∈ P, W x ⊆ T x)
    (hmass : ζ * (P.card : ℝ) * M ≤ ∑ x ∈ P, ((W x).card : ℝ))
    (hE : (∑ x ∈ P, ∑ y ∈ P, (((W x) ∩ (W y)).card : ℝ)) ≤ K * P.card * M) :
    ζ ^ 2 * P.card * M ≤ K * ((P.biUnion T).card : ℝ) := by
  classical
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.card_pos
  have hU : ((P.biUnion W).card : ℝ) ≤ (P.biUnion T).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hx, hW x hx hl⟩
  apply (mul_le_mul_iff_of_pos_right (mul_pos hPpos hM)).mp
  calc (ζ ^ 2 * P.card * M) * ((P.card : ℝ) * M) =
        (ζ * P.card * M) ^ 2 := by ring
    _ ≤ (∑ x ∈ P, ((W x).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmass 2
    _ ≤ ((P.biUnion W).card : ℝ) *
        (∑ x ∈ P, ∑ y ∈ P, (((W x) ∩ (W y)).card : ℝ)) := incidence_cauchy P W
    _ ≤ ((P.biUnion T).card : ℝ) * (K * P.card * M) :=
      mul_le_mul hU hE (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Near/far collision control using a stronger spatial law only above its
valid cutoff. Original tag pencils remain the reference for distant pairs. -/
theorem near_far_union_coarse_cutoff {J : Type*} [DecidableEq J]
    {ρ η s d M h D C θ B p b H ζ : ℝ}
    {P : Finset Plane} {T W : Plane → Finset Plane}
    (cfg : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρh : ρ ≤ h) (hh1 : h ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (hNC : Nonconcentrated h D C P)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsD : s < D * θ)
    (hB : 0 ≤ B) (hb : 0 ≤ b) (hM : 0 < M) (hζ : 0 ≤ ζ)
    (tag : Plane → J) (Near : Plane → Plane → Prop) [DecidableRel Near]
    (hW : ∀ x ∈ P, W x ⊆ T x)
    (hmass : ζ * (P.card : ℝ) * M ≤ ∑ x ∈ P, ((W x).card : ℝ))
    (hnear : ∀ x ∈ P, ((P.filter (Near x)).card : ℝ) ≤ B)
    (hp : ∀ x ∈ P, ((P.filter (fun y => dist x y ≤ h)).card : ℝ) ≤ p)
    (hdegree : ∀ c ∈ (P.biUnion T).image tag,
      ((P.filter (fun y => c ∈ (W y).image tag)).card : ℝ) ≤ H)
    (hpair : ∀ c ∈ (P.biUnion T).image tag, ∀ x ∈ P, ∀ y ∈ P,
      ¬ Near x y →
      ((((W x).filter (fun l => tag l = c)) ∩
        ((W y).filter (fun l => tag l = c))).card : ℝ) ≤
          b * ((T x).filter (fun l => tag l = c)).card) :
    ζ ^ 2 * P.card * M ≤
      (64 * ρ ^ (-η) * ρ ^ s *
        (ρ ^ (-s) * p + ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (D * θ) s) +
        2 * b * H) * ((P.biUnion T).card : ℝ) := by
  classical
  let A := 64 * ρ ^ (-η) * ρ ^ s *
    (ρ ^ (-s) * p + ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (D * θ) s)
  have hH : 0 ≤ H := by
    obtain ⟨x, hx⟩ := cfg.nonempty
    obtain ⟨l, hl⟩ := cfg.fiber_nonempty hM hx
    exact (Nat.cast_nonneg _).trans (hdegree (tag l)
      (mem_image_of_mem tag (mem_biUnion.mpr ⟨x, hx, hl⟩)))
  have hN : (∑ x ∈ P, ∑ y ∈ P.filter (Near x), (((W x) ∩ (W y)).card : ℝ)) ≤
      A * P.card * M := by
    refine le_trans ?_ (nearby_collision_bound_of_coarse_nc cfg hρ hρh hh1 hη
      hs hs1 hC hNC hθ hθ1 hsD hB
      (fun x => P.filter (Near x)) (fun _ _ => filter_subset _ _) hnear hp)
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    exact Nat.cast_le.mpr (card_le_card (inter_subset_inter (hW x hx)
      (hW y (mem_filter.mp hy).1)))
  have hF : (∑ x ∈ P, ∑ y ∈ P.filter (fun y => ¬ Near x y),
      (((W x) ∩ (W y)).card : ℝ)) ≤ 2 * b * H * P.card * M := by
    have hh := far_collision_bound P T W tag Near hb hW hdegree hpair
    have hrows : (∑ x ∈ P, ((T x).card : ℝ)) ≤ P.card * (2 * M) := by
      calc _ ≤ ∑ _x ∈ P, 2 * M := sum_le_sum (fun x hx => cfg.card_upper x hx)
        _ = _ := by simp only [sum_const, nsmul_eq_mul]
    exact hh.trans ((mul_le_mul_of_nonneg_left hrows (mul_nonneg hb hH)).trans_eq (by ring))
  apply union_bound_of_original_collision_energy cfg.nonempty hM hζ hW hmass
  have hsplit : (∑ x ∈ P, ∑ y ∈ P, (((W x) ∩ (W y)).card : ℝ)) =
      (∑ x ∈ P, ∑ y ∈ P.filter (Near x), (((W x) ∩ (W y)).card : ℝ)) +
      (∑ x ∈ P, ∑ y ∈ P.filter (fun y => ¬ Near x y),
        (((W x) ∩ (W y)).card : ℝ)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    exact (sum_filter_add_sum_filter_not P (Near x) _).symm
  rw [hsplit]
  exact (add_le_add hN hF).trans_eq (by dsimp [A]; ring)

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
