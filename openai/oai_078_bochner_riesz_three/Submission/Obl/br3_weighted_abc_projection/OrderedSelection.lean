import Submission.Obl.br3_weighted_abc_projection.Prefix
import Submission.Obl.br3_weighted_graph_separation.Cells
import Submission.Obl.br3_weighted_graph_separation.Graph
import Submission.Obl.br3_weighted_graph_separation.Grid
import Submission.Lib.BR3Transport

namespace Submission.Obl.br3_weighted_abc_projection

open Finset

namespace Ordered

open Submission.Obl.br3_weighted_graph_separation

variable {ι : Type*} [LinearOrder ι]

/-- A bin of cumulative mass has at most one bin-width plus one atom of mass. -/
lemma cumulative_cell_mass_le (S : Finset ι) (μ : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hAtom : ∀ x ∈ S, μ x ≤ q⁻¹) (i : ℤ) :
    ∑ x ∈ S.filter (fun x => scalarCell q⁻¹ (leftMass S μ x) = i), μ x ≤ 2 / q := by
  classical
  let T := S.filter (fun x => scalarCell q⁻¹ (leftMass S μ x) = i)
  change ∑ x ∈ T, μ x ≤ _
  have hTS : T ⊆ S := filter_subset _ _
  by_cases hT : T.Nonempty
  · obtain ⟨x, hx, hxmin⟩ := exists_min_image T id hT
    obtain ⟨y, hy, hymax⟩ := exists_max_image T id hT
    have hspan := mass_le_prefix_span S T μ hTS hμ (hxmin y hy) (hTS hy)
      (fun z hz => ⟨hxmin z hz, hymax z hz⟩)
    simp only [id_eq] at hspan
    have hcell : scalarCell q⁻¹ (leftMass S μ x) =
        scalarCell q⁻¹ (leftMass S μ y) :=
      (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have hc := scalarCell_close (inv_pos.mpr hq) hcell
    have ha := hAtom y (hTS hy)
    have hc' := (abs_lt.mp hc).1
    rw [div_eq_mul_inv]
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hT]
    simp only [sum_empty]
    positivity

/-- Maximum-score representatives in cumulative-mass cells, followed by a
parity selection, preserve a fixed fraction of any weighted scalar score. -/
theorem select (S : Finset ι) (μ score : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hAtom : ∀ x ∈ S, μ x ≤ q⁻¹)
    (hscore : ∀ x ∈ S, 0 ≤ score x) :
    ∃ J : Finset ι, J ⊆ S ∧
      (∀ x ∈ J, ∀ y ∈ J, x ≠ y → q⁻¹ ≤ |leftMass S μ x - leftMass S μ y|) ∧
      q * (∑ x ∈ S, μ x * score x) ≤ 4 * ∑ x ∈ J, score x := by
  classical
  let cell := fun x => scalarCell q⁻¹ (leftMass S μ x)
  obtain ⟨P, hPS, hPinj, hPcover, hPscore⟩ := select_cells S cell μ score hμ
  have hbound : (∑ x ∈ S, μ x * score x) ≤ (2 / q) * ∑ x ∈ P, score x := by
    refine hPscore.trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_right _ (hscore x (hPS hx))
    exact cumulative_cell_mass_le S μ hq hμ hAtom (cell x)
  let color := fun x => slopeColor q⁻¹ (leftMass S μ x)
  obtain ⟨c, hc⟩ := select_color P color score
  let J := P.filter (fun x => color x = c)
  have hJP : J ⊆ P := filter_subset _ _
  have hJS : J ⊆ S := hJP.trans hPS
  have hc' : (∑ x ∈ P, score x) ≤ 2 * ∑ x ∈ J, score x := by
    simpa only [ZMod.card, Nat.cast_ofNat] using hc
  refine ⟨J, hJS, ?_, ?_⟩
  · intro x hx y hy hxy
    apply scalarCell_separated (inv_pos.mpr hq)
    · exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    · intro hcell
      exact hxy (hPinj (hJP hx) (hJP hy) hcell)
  · have hh := hbound.trans (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ 2 / q))
    have hh' := (le_div_iff₀ hq).mp (show (∑ x ∈ S, μ x * score x) ≤
      (4 * ∑ x ∈ J, score x) / q by convert hh using 1 <;> ring)
    nlinarith only [hh']

/-- A prefix-separated sample has controlled counts in every order-convex
subpopulation, even when the original atoms have arbitrary multiplicities. -/
lemma card_le_mass (S T J : Finset ι) (μ : ι → ℝ) {q : ℝ} (hq : 0 < q)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hTS : T ⊆ S) (hJT : J ⊆ T)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ S, x ≤ z → z < y → z ∈ T)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → q⁻¹ ≤ |leftMass S μ x - leftMass S μ y|) :
    (J.card : ℝ) ≤ q * (∑ x ∈ T, μ x) + 1 := by
  classical
  have hmass : 0 ≤ ∑ x ∈ T, μ x := sum_nonneg fun x hx => hμ x (hTS hx)
  by_cases hJ : J.Nonempty
  · obtain ⟨x, hx, hxmin⟩ := exists_min_image J id hJ
    let f : ι → ℝ := fun y => leftMass S μ y - leftMass S μ x
    have hf : Set.InjOn f (J : Set ι) := by
      intro y hy z hz hyz
      by_contra hne
      have hs := hsep y hy z hz hne
      have heq : leftMass S μ y = leftMass S μ z := by
        change leftMass S μ y - leftMass S μ x = leftMass S μ z - leftMass S μ x at hyz
        linarith
      rw [heq, sub_self, abs_zero] at hs
      exact (not_le_of_gt (inv_pos.mpr hq)) hs
    have hbound := Submission.Lib.BR3Transport.separated_interval_card_le
      (J.image f) (inv_pos.mpr hq) hmass
      (fun z hz => by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
        exact ⟨sub_nonneg.mpr (leftMass_mono S μ hμ (hxmin y hy)),
          prefix_span_le_mass S T μ hμ hTS hconv (hJT hx) (hJT hy) (hxmin y hy)⟩)
      (fun y hy z hz hyz => by
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
        have huv : u ≠ v := fun h => hyz (congrArg f h)
        simpa only [f, sub_sub_sub_cancel_right] using hsep u hu v hv huv)
    rw [card_image_of_injOn hf] at hbound
    simpa only [div_inv_eq_mul, mul_comm] using hbound
  · rw [not_nonempty_iff_eq_empty.mp hJ]
    simp only [card_empty, Nat.cast_zero]
    positivity

lemma ball_order_convex (S : Finset ι) (loc : ι → ℝ) (hloc : Monotone loc) (z r : ℝ) :
    ∀ x ∈ S.filter (fun x => |loc x - z| ≤ r),
    ∀ y ∈ S.filter (fun x => |loc x - z| ≤ r), ∀ t ∈ S,
      x ≤ t → t < y → t ∈ S.filter (fun x => |loc x - z| ≤ r) := by
  intro x hx y hy t ht hxt hty
  apply mem_filter.mpr
  refine ⟨ht, abs_le.mpr ?_⟩
  have hx' := abs_le.mp (mem_filter.mp hx).2
  have hy' := abs_le.mp (mem_filter.mp hy).2
  have h1 := hloc hxt
  have h2 := hloc hty.le
  constructor <;> linarith

lemma abs_prefix_sub_le_ball_mass (S : Finset ι) (μ loc : ι → ℝ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hloc : Monotone loc)
    {x y : ι} {z r : ℝ} (hx : x ∈ S) (hy : y ∈ S)
    (hxball : |loc x - z| ≤ r) (hyball : |loc y - z| ≤ r) :
    |leftMass S μ x - leftMass S μ y| ≤
      ∑ t ∈ S.filter (fun t => |loc t - z| ≤ r), μ t := by
  have hxT : x ∈ S.filter (fun t => |loc t - z| ≤ r) := mem_filter.mpr ⟨hx, hxball⟩
  have hyT : y ∈ S.filter (fun t => |loc t - z| ≤ r) := mem_filter.mpr ⟨hy, hyball⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (leftMass_mono S μ hμ hxy)), neg_sub]
    exact prefix_span_le_mass S _ μ hμ (filter_subset _ _)
      (ball_order_convex S loc hloc z r) hxT hyT hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (leftMass_mono S μ hμ hyx))]
    exact prefix_span_le_mass S _ μ hμ (filter_subset _ _)
      (ball_order_convex S loc hloc z r) hyT hxT hyx

/-- Prefix separation becomes spatial separation when every small ball carries
less mass than one prefix mesh. -/
lemma spatial_separated (S J : Finset ι) (μ loc : ι → ℝ)
    {q δ : ℝ} (hq : 0 < q) (hδ : 0 < δ)
    (hμ : ∀ x ∈ S, 0 ≤ μ x) (hloc : Monotone loc) (hJS : J ⊆ S)
    (hball : ∀ z : ℝ, (∑ t ∈ S.filter (fun t => |loc t - z| ≤ δ), μ t) < q⁻¹)
    (hsep : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → q⁻¹ ≤ |leftMass S μ x - leftMass S μ y|) :
    ∀ x ∈ J, ∀ y ∈ J, x ≠ y → δ ≤ |loc x - loc y| := by
  intro x hx y hy hxy
  by_contra h
  have hclose : |loc x - loc y| < δ := lt_of_not_ge h
  have hh := abs_prefix_sub_le_ball_mass S μ loc hμ hloc (hJS hx) (hJS hy)
    (by simpa using hδ.le : |loc x - loc x| ≤ δ)
    (by simpa only [abs_sub_comm] using hclose.le : |loc y - loc x| ≤ δ)
  exact (not_lt_of_ge ((hsep x hx y hy hxy).trans hh)) (hball (loc x))

end Ordered

end Submission.Obl.br3_weighted_abc_projection
