-- Adapted from this LOT tree, o209/x0827, commit 9ca2fda9cac9c90cebae657884229f32d27b9a88.
-- Source: Submission/Obl/br3_rw_point_excess_supercritical_window_gain_narrow/P157/NearFar.lean.
-- Existing provenance is retained; only the owned module/namespace prefix changes.
import Submission.Lib.BR3CloudSelection.CoarseExcess
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.Model
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.CollisionCounts
import Submission.Obl.br3_ren_wang.SupercriticalChart.P157.TubeKaufman

/-
Ported to o209 by session x0827 from this LOT tree, o157 (parent of o209),
branch x0781 at commit c56162101101, file
Submission/Obl/br3_rw_point_excess_supercritical_window_gain/NearFar.lean.
Only the module and namespace prefix is renamed (to ...window_gain_narrow.P157);
all original attribution comments below are kept unchanged.
-/
/-!
Collision bounds with the original point law and the original attached pencils.
A small nearby point population is used as a second counting bound, rather than
being declared to satisfy the original normalized nonconcentration law.
-/

namespace Submission.Obl.br3_ren_wang.SupercriticalChart.P157

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence

/-- A subset need not have its own normalized Frostman law. Its original
ambient counting law and its actual cardinality interpolate directly in energy. -/
theorem subset_clipped_energy {E : Type*} [PseudoMetricSpace E]
    {ρ d C θ s B : ℝ} {P Q : Finset E}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 1 ≤ C)
    (hNC : Nonconcentrated ρ d C P) (hQP : Q ⊆ P)
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 ≤ s) (hsd : s < d * θ)
    (hB : 0 ≤ B) (hQB : (Q.card : ℝ) ≤ B) (x : E) :
    ∑ y ∈ Q, (clippedDistance ρ x y) ^ (-s) ≤
      ((C * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s := by
  classical
  have hd : 0 ≤ d := by
    by_contra hn
    have hd' : d < 0 := lt_of_not_ge hn
    have : d * θ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd'.le hθ
    linarith
  have hcount (r : ℝ) (hr : 0 < r) :
      ((univ.filter (fun y : Q => clippedDistance ρ x y ≤ r)).card : ℝ) ≤
        ((C * P.card) ^ θ * B ^ (1 - θ)) * r ^ (d * θ) := by
    let f : Q → P := fun y => ⟨y, hQP y.property⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun y : P => (y : E)) hab
    have hcnt : ((univ.filter (fun y : Q => clippedDistance ρ x y ≤ r)).card : ℝ) ≤
        C * P.card * r ^ d := by
      have hsub : (univ.filter (fun y : Q => clippedDistance ρ x y ≤ r)).card ≤
          (univ.filter (fun y : P => clippedDistance ρ x y ≤ r)).card :=
        card_le_card_of_injOn f
          (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
          (fun _ _ _ _ hab => hf hab)
      exact (Nat.cast_le.mpr hsub).trans (hNC.clipped_count hρ hC hd x r hr)
    have hcap : ((univ.filter (fun y : Q => clippedDistance ρ x y ≤ r)).card : ℝ) ≤ B := by
      calc _ ≤ (Q.card : ℝ) := by
              simpa using (Nat.cast_le (α := ℝ)).mpr
                (card_le_card (filter_subset (fun y : Q => clippedDistance ρ x y ≤ r) univ))
        _ ≤ B := hQB
    have hh := Submission.Lib.BR3CloudSelection.pair_bound_interpolation
      (Nat.cast_nonneg (α := ℝ) _) hθ hθ1 hcnt hcap
    calc _ ≤ (C * P.card * r ^ d) ^ θ * B ^ (1 - θ) := hh
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
          ← Real.rpow_mul hr.le]
        ring
  have he := sum_rpow_neg_le_of_count (fun y : Q => clippedDistance ρ x y)
    (A := (C * P.card) ^ θ * B ^ (1 - θ)) (by positivity) hs hsd
    (fun y => ⟨hρ.trans_le (clippedDistance_bounds hρ1 x y).1,
      (clippedDistance_bounds hρ1 x y).2⟩) hcount
  rw [← sum_coe_sort Q (fun y => (clippedDistance ρ x y) ^ (-s))]
  simpa only [energyConstant, mul_div_assoc] using he

/-- The nearby part of the full original collision energy. Nearby clouds
are allowed to depend on the pin and need only satisfy an actual size cap. -/
theorem nearby_collision_bound {ρ η s d M θ B : ℝ}
    {P : Finset Plane} {T : Plane → Finset Plane}
    (cfg : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsd : s < d * θ) (hB : 0 ≤ B)
    (Q : Plane → Finset Plane)
    (hQP : ∀ x ∈ P, Q x ⊆ P) (hQB : ∀ x ∈ P, ((Q x).card : ℝ) ≤ B) :
    (∑ x ∈ P, ∑ y ∈ Q x, (((T x) ∩ (T y)).card : ℝ)) ≤
      (64 * ρ ^ (-η) * ρ ^ s *
        ((ρ ^ (-η) * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s) *
        P.card * M := by
  classical
  have hM : 0 ≤ M := cfg.mass_nonneg
  have hC : 1 ≤ ρ ^ (-η) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (neg_nonpos.mpr hη)
  have hrow (x : Plane) (hx : x ∈ P) :
      (∑ y ∈ Q x, (((T x) ∩ (T y)).card : ℝ)) ≤
        (64 * ρ ^ (-η) * ρ ^ s * M) *
          (((ρ ^ (-η) * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s) := by
    have he := subset_clipped_energy hρ hρ1 hC cfg.point_nc
      (hQP x hx) hθ hθ1 hs hsd hB (hQB x hx) x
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
          (((ρ ^ (-η) * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s) :=
      sum_le_sum hrow
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Partition a collision by its actual line tags. -/
theorem intersection_card_by_tags {Y J : Type*} [DecidableEq Y] [DecidableEq J]
    (A B : Finset Y) (tag : Y → J) (K : Finset J)
    (hK : ∀ l ∈ A, tag l ∈ K) :
    ((A ∩ B).card : ℝ) = ∑ c ∈ K,
      (((A.filter (fun l => tag l = c)) ∩ (B.filter (fun l => tag l = c))).card : ℝ) := by
  have hh := card_eq_sum_card_fiberwise (f := tag) (s := A ∩ B) (t := K)
    (fun l hl => hK l (mem_inter.mp hl).1)
  have heq (c : J) : (A ∩ B).filter (fun l => tag l = c) =
      A.filter (fun l => tag l = c) ∩ B.filter (fun l => tag l = c) := by
    ext l
    simp only [mem_filter, mem_inter]
    tauto
  simp_rw [heq] at hh
  exact_mod_cast hh

/-- Distant collisions pay the degree of the actual coarse tube support.
The reference pencil rows may be larger than the retained rows; uniform
cell populations or normalized nonconcentration of retained pencils are
not assumed. -/
theorem far_collision_bound {X Y J : Type*} [DecidableEq Y] [DecidableEq J]
    (P : Finset X) (T W : X → Finset Y) (tag : Y → J)
    (Near : X → X → Prop) [DecidableRel Near]
    {b H : ℝ} (hb : 0 ≤ b)
    (hW : ∀ x ∈ P, W x ⊆ T x)
    (hdegree : ∀ c ∈ (P.biUnion T).image tag,
      ((P.filter (fun y => c ∈ (W y).image tag)).card : ℝ) ≤ H)
    (hpair : ∀ c ∈ (P.biUnion T).image tag, ∀ x ∈ P, ∀ y ∈ P,
      ¬ Near x y →
      ((((W x).filter (fun l => tag l = c)) ∩
        ((W y).filter (fun l => tag l = c))).card : ℝ) ≤
          b * ((T x).filter (fun l => tag l = c)).card) :
    (∑ x ∈ P, ∑ y ∈ P.filter (fun y => ¬ Near x y),
      (((W x) ∩ (W y)).card : ℝ)) ≤
        (b * H) * ∑ x ∈ P, ((T x).card : ℝ) := by
  classical
  let K := (P.biUnion T).image tag
  have hlabels (x : X) (hx : x ∈ P) : ∀ l ∈ T x, tag l ∈ K :=
    fun l hl => mem_image_of_mem tag (mem_biUnion.mpr ⟨x, hx, hl⟩)
  have hrow (x : X) (hx : x ∈ P) :
      (∑ y ∈ P.filter (fun y => ¬ Near x y), (((W x) ∩ (W y)).card : ℝ)) ≤
        (b * H) * (T x).card := by
    have hfiber (c : J) (hc : c ∈ K) :
        (∑ y ∈ P.filter (fun y => ¬ Near x y),
          ((((W x).filter (fun l => tag l = c)) ∩
            ((W y).filter (fun l => tag l = c))).card : ℝ)) ≤
              (b * H) * ((T x).filter (fun l => tag l = c)).card := by
      let μ : ℝ := ((T x).filter (fun l => tag l = c)).card
      have hμ : 0 ≤ μ := Nat.cast_nonneg _
      have hpoint (y : X) (hy : y ∈ P.filter (fun y => ¬ Near x y)) :
          ((((W x).filter (fun l => tag l = c)) ∩
            ((W y).filter (fun l => tag l = c))).card : ℝ) ≤
              if c ∈ (W y).image tag then b * μ else 0 := by
        obtain ⟨hyP, hfar⟩ := mem_filter.mp hy
        split_ifs with hcy
        · exact hpair c hc x hx y hyP hfar
        · have hnil : (W y).filter (fun l => tag l = c) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro l hl
            obtain ⟨hlW, hlc⟩ := mem_filter.mp hl
            exact hcy (mem_image.mpr ⟨l, hlW, hlc⟩)
          simp only [hnil, inter_empty, card_empty, Nat.cast_zero, le_refl]
      calc _ ≤ ∑ y ∈ P.filter (fun y => ¬ Near x y),
            if c ∈ (W y).image tag then b * μ else 0 := sum_le_sum hpoint
        _ ≤ ∑ y ∈ P, if c ∈ (W y).image tag then b * μ else 0 := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro y _ _
          split_ifs <;> positivity
        _ = ((P.filter (fun y => c ∈ (W y).image tag)).card : ℝ) * (b * μ) := by
          rw [← sum_filter]
          simp only [sum_const, nsmul_eq_mul]
        _ ≤ H * (b * μ) := mul_le_mul_of_nonneg_right (hdegree c hc) (by positivity)
        _ = _ := by dsimp [μ]; ring
    calc _ = ∑ y ∈ P.filter (fun y => ¬ Near x y), ∑ c ∈ K,
          ((((W x).filter (fun l => tag l = c)) ∩
            ((W y).filter (fun l => tag l = c))).card : ℝ) := by
            apply sum_congr rfl
            intro y _
            exact intersection_card_by_tags (W x) (W y) tag K
              (fun l hl => hlabels x hx l (hW x hx hl))
      _ = ∑ c ∈ K, ∑ y ∈ P.filter (fun y => ¬ Near x y),
          ((((W x).filter (fun l => tag l = c)) ∩
            ((W y).filter (fun l => tag l = c))).card : ℝ) := sum_comm
      _ ≤ ∑ c ∈ K, (b * H) * ((T x).filter (fun l => tag l = c)).card :=
        sum_le_sum hfiber
      _ = (b * H) * ∑ c ∈ K, (((T x).filter (fun l => tag l = c)).card : ℝ) :=
        (mul_sum _ _ _).symm
      _ = _ := by
        congr 1
        exact_mod_cast (card_eq_sum_card_fiberwise (f := tag) (s := T x) (t := K)
          (fun l hl => hlabels x hx l hl)).symm
  calc _ ≤ ∑ x ∈ P, (b * H) * (T x).card := sum_le_sum hrow
    _ = _ := (mul_sum _ _ _).symm

/-- Conditional slope nonconcentration controls a distant pair, even
when its retained line families do not themselves have normalized laws. -/
theorem far_pair_of_slope_bound {ρ w R σ Cs : ℝ}
    {x y : Plane} {A B V : Finset Plane}
    (hρ : 0 < ρ) (hw : 0 < w) (hρR : 4 * ρ ≤ R)
    (hσ : 0 ≤ σ) (hCs : 0 ≤ Cs)
    (hx : |x 0| ≤ 1) (hy : |y 0| ≤ 1)
    (hAV : A ⊆ V) (hbox : ∀ l ∈ A, |l 0| ≤ 1)
    (hincA : ∀ l ∈ A, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hincB : ∀ l ∈ B, |y 1 - l 0 * y 0 - l 1| ≤ ρ)
    (hslope : ∀ a r : ℝ, ρ ≤ r →
      ((V.filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
        Cs * (r / w) ^ σ * V.card)
    (hfar : R ≤ dist x y) :
    ((A ∩ B).card : ℝ) ≤ Cs * (8 * ρ / (w * R)) ^ σ * V.card := by
  classical
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 4 * ρ) hρR
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨l, hl⟩ := hne
    obtain ⟨hlA, hlB⟩ := mem_inter.mp hl
    have hvert := incident_vertical_bound (hbox l hlA) (hincA l hlA) (hincB l hlB)
    have hdist := plane_dist_le x y
    have hdx : R / 4 ≤ |x 0 - y 0| := by linarith
    have hdx0 : 0 < |x 0 - y 0| := (by positivity : 0 < R / 4).trans_le hdx
    have hxy : x 0 ≠ y 0 := sub_ne_zero.mp (abs_pos.mp hdx0)
    have hdx2 : |x 0 - y 0| ≤ 2 := by linarith [abs_sub (x 0) (y 0)]
    let a := (x 1 - y 1) / (x 0 - y 0)
    have hsub : A ∩ B ⊆ V.filter (fun l => |l 0 - a| ≤ 2 * ρ / |x 0 - y 0|) := by
      intro l hl
      obtain ⟨hlA, hlB⟩ := mem_inter.mp hl
      exact mem_filter.mpr ⟨hAV hlA,
        Kaufman.common_slope_close (hincA l hlA) (hincB l hlB) hxy⟩
    have hr : ρ ≤ 2 * ρ / |x 0 - y 0| := by
      rw [le_div_iff₀ hdx0]
      nlinarith
    have hh := (Nat.cast_le.mpr (card_le_card hsub)).trans
      (hslope a (2 * ρ / |x 0 - y 0|) hr)
    have heq : 2 * ρ / |x 0 - y 0| / w = 2 * ρ / (w * |x 0 - y 0|) := by
      field_simp
    rw [heq] at hh
    have hscale : 2 * ρ / (w * |x 0 - y 0|) ≤ 8 * ρ / (w * R) := by
      calc _ ≤ 2 * ρ / (w * (R / 4)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hdx hw.le)
        _ = _ := by field_simp; ring
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hscale hσ) hCs)
        (Nat.cast_nonneg _))
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity

/-- A near/far estimate on a mass-retaining actual incidence subgraph.
The degree cap applies only to its retained coarse supports. Its pencils
keep their original reference populations in the far-pair estimate. -/
theorem near_far_union_bound {J : Type*} [DecidableEq J]
    {ρ η s d M θ B b H ζ : ℝ}
    {P : Finset Plane} {T W : Plane → Finset Plane}
    (cfg : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsd : s < d * θ) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hM : 0 < M) (hζ : 0 ≤ ζ)
    (tag : Plane → J) (Near : Plane → Plane → Prop) [DecidableRel Near]
    (hW : ∀ x ∈ P, W x ⊆ T x)
    (hmass : ζ * (P.card : ℝ) * M ≤ ∑ x ∈ P, ((W x).card : ℝ))
    (hnear : ∀ x ∈ P, ((P.filter (Near x)).card : ℝ) ≤ B)
    (hdegree : ∀ c ∈ (P.biUnion T).image tag,
      ((P.filter (fun y => c ∈ (W y).image tag)).card : ℝ) ≤ H)
    (hpair : ∀ c ∈ (P.biUnion T).image tag, ∀ x ∈ P, ∀ y ∈ P,
      ¬ Near x y →
      ((((W x).filter (fun l => tag l = c)) ∩
        ((W y).filter (fun l => tag l = c))).card : ℝ) ≤
          b * ((T x).filter (fun l => tag l = c)).card) :
    ζ ^ 2 * P.card * M ≤
      (64 * ρ ^ (-η) * ρ ^ s *
        ((ρ ^ (-η) * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s +
        2 * b * H) * ((P.biUnion T).card : ℝ) := by
  classical
  let A := 64 * ρ ^ (-η) * ρ ^ s *
    ((ρ ^ (-η) * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s
  have hP : (0 : ℝ) < P.card := Nat.cast_pos.mpr cfg.nonempty.card_pos
  have hH : 0 ≤ H := by
    obtain ⟨x, hx⟩ := cfg.nonempty
    obtain ⟨l, hl⟩ := cfg.fiber_nonempty hM hx
    exact (Nat.cast_nonneg _).trans (hdegree (tag l)
      (mem_image_of_mem tag (mem_biUnion.mpr ⟨x, hx, hl⟩)))
  have hN : (∑ x ∈ P, ∑ y ∈ P.filter (Near x), (((W x) ∩ (W y)).card : ℝ)) ≤
      A * P.card * M := by
    refine le_trans ?_ (nearby_collision_bound cfg hρ hρ1 hη hs hs1 hθ hθ1 hsd hB
      (fun x => P.filter (Near x)) (fun _ _ => filter_subset _ _) hnear)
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
  have hE : (∑ x ∈ P, ∑ y ∈ P, (((W x) ∩ (W y)).card : ℝ)) ≤
      (A + 2 * b * H) * P.card * M := by
    have hsplit : (∑ x ∈ P, ∑ y ∈ P, (((W x) ∩ (W y)).card : ℝ)) =
        (∑ x ∈ P, ∑ y ∈ P.filter (Near x), (((W x) ∩ (W y)).card : ℝ)) +
        (∑ x ∈ P, ∑ y ∈ P.filter (fun y => ¬ Near x y),
          (((W x) ∩ (W y)).card : ℝ)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      exact (sum_filter_add_sum_filter_not P (Near x) _).symm
    rw [hsplit]
    exact (add_le_add hN hF).trans_eq (by ring)
  have hU : ((P.biUnion W).card : ℝ) ≤ (P.biUnion T).card := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨x, hx, hW x hx hl⟩
  apply (mul_le_mul_iff_of_pos_right (mul_pos hP hM)).mp
  calc (ζ ^ 2 * P.card * M) * ((P.card : ℝ) * M) =
        (ζ * P.card * M) ^ 2 := by ring
    _ ≤ (∑ x ∈ P, ((W x).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmass 2
    _ ≤ ((P.biUnion W).card : ℝ) *
        (∑ x ∈ P, ∑ y ∈ P, (((W x) ∩ (W y)).card : ℝ)) := incidence_cauchy P W
    _ ≤ ((P.biUnion T).card : ℝ) * ((A + 2 * b * H) * P.card * M) :=
      mul_le_mul hU hE (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _)
        (Nat.cast_nonneg _)
    _ = _ := by dsimp [A]; ring

/-- The geometric near/far bound with conditional slope laws kept on
the original tag pencils, before any degree pruning. -/
theorem near_far_union_of_slopes {J : Type*} [DecidableEq J]
    {ρ η s d M θ B w R σ Cs H ζ : ℝ}
    {P : Finset Plane} {T W : Plane → Finset Plane}
    (cfg : Configuration ρ η s d M P T)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hsd : s < d * θ) (hB : 0 ≤ B)
    (hw : 0 < w) (hρR : 4 * ρ ≤ R) (hσ : 0 ≤ σ) (hCs : 0 ≤ Cs)
    (hM : 0 < M) (hζ : 0 ≤ ζ) (tag : Plane → J)
    (hW : ∀ x ∈ P, W x ⊆ T x)
    (hmass : ζ * (P.card : ℝ) * M ≤ ∑ x ∈ P, ((W x).card : ℝ))
    (hnear : ∀ x ∈ P, ((P.filter (fun y => dist x y ≤ R)).card : ℝ) ≤ B)
    (hdegree : ∀ c ∈ (P.biUnion T).image tag,
      ((P.filter (fun y => c ∈ (W y).image tag)).card : ℝ) ≤ H)
    (hslope : ∀ c ∈ (P.biUnion T).image tag, ∀ x ∈ P, ∀ a r : ℝ, ρ ≤ r →
      ((((T x).filter (fun l => tag l = c)).filter
        (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
          Cs * (r / w) ^ σ * ((T x).filter (fun l => tag l = c)).card) :
    ζ ^ 2 * P.card * M ≤
      (64 * ρ ^ (-η) * ρ ^ s *
        ((ρ ^ (-η) * P.card) ^ θ * B ^ (1 - θ)) * energyConstant (d * θ) s +
        2 * Cs * (8 * ρ / (w * R)) ^ σ * H) * ((P.biUnion T).card : ℝ) := by
  classical
  have hR : 0 < R := lt_of_lt_of_le (by positivity : 0 < 4 * ρ) hρR
  have hb : 0 ≤ Cs * (8 * ρ / (w * R)) ^ σ := by positivity
  convert near_far_union_bound cfg hρ hρ1 hη hs hs1 hθ hθ1 hsd hB hb hM hζ
    tag (fun x y => dist x y ≤ R) hW hmass hnear hdegree ?_ using 1
  · ring
  intro c hc x hx y hy hfar
  apply far_pair_of_slope_bound hρ hw hρR hσ hCs
    (cfg.point_bound x hx).1 (cfg.point_bound y hy).1
  · exact filter_subset_filter _ (hW x hx)
  · intro l hl
    exact (cfg.line_bound x hx l (hW x hx (mem_filter.mp hl).1)).1
  · intro l hl
    exact cfg.incident x hx l (hW x hx (mem_filter.mp hl).1)
  · intro l hl
    exact cfg.incident y hy l (hW y hy (mem_filter.mp hl).1)
  · exact hslope c hc x hx
  · exact (lt_of_not_ge hfar).le

end Submission.Obl.br3_ren_wang.SupercriticalChart.P157
