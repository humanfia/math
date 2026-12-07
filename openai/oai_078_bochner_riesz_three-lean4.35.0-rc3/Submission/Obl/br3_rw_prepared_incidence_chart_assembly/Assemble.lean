import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Marginals
import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Selection
import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Budgets

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

open Finset
attribute [local instance] Classical.propDecidable

lemma chart_of_retained {s d a b g h ε θ η ξ r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hε : 0 < ε) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hgs : g ≤ s) (hεθ : ε ≤ θ) (hεh : ε ≤ h)
    (P : Finset Plane) (m : ℕ) (T V W : Plane → Finset Plane)
    (hC : Source (r * r) η s d P m T)
    (htag : (((P.biUnion T).image (fun l => ⌊l 0 / (r * r)⌋)).card : ℝ) ≤
      (r * r) ^ (-s - ξ))
    (hV : ∀ x ∈ P, Angles s ε r (T x) (V x))
    (hW : Lines b ε r P m T W)
    (t : Retained a d ε θ r P m T V W)
    (hprod : 30000000 * (r * r) ^ (θ - η - ξ) ≤ 1)
    (hcoef : 1800000 * (r * r) ^ (-ε) ≤ (r * r) ^ (-h)) :
    ∃ (X : Finset Plane) (μ : Plane → ℝ) (B : Finset ℕ) (w ω : ℕ → ℝ)
      (F : ℕ → Finset Plane), Chart a b g h θ r X μ B w ω F ∧ NC s d θ r X μ B w ω := by
  classical
  rcases hC with ⟨hPne, hbox, hsep, hupper, hm, hT⟩
  have hPpos : (0 : ℝ) < P.card := Nat.cast_pos.mpr hPne.card_pos
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hδ : 0 < r * r := mul_pos hr hr
  have hδ1 : r * r ≤ 1 := by nlinarith
  let L := P.biUnion T
  let B := L.image (tag (r * r))
  let X := t.Q.image (vertex t.σ)
  let μ := fun _ : Plane => (1 : ℝ) / t.Q.card
  let J := fun k => t.J.filter (fun l => tag (r * r) l = k)
  let G := fun k => (J k).biUnion t.S
  let F := fun k => (G k).image (vertex t.σ)
  let N := ∑ x ∈ P, ((V x).card : ℝ)
  let ω := fun k => raw P V (tag (r * r)) k / N
  have hQpos := t.point.card_pos hPne
  have hQsub := t.point.1
  have hNup : N ≤ (P.card : ℝ) * m := by
    calc
      _ ≤ ∑ _x ∈ P, (m : ℝ) := sum_le_sum fun x hx => by
        exact_mod_cast (card_le_card (hV x hx).1).trans_eq (hT x hx).1
      _ = _ := by simp
  have hNpos : 0 < N := by
    have hh : (99 / 100 : ℝ) * P.card * m ≤ N := by
      calc
        _ = ∑ _x ∈ P, ((99 / 100 : ℝ) * m) := by simp; ring
        _ ≤ _ := sum_le_sum fun x hx => by
          have hh := (hV x hx).2.1
          rwa [(hT x hx).1] at hh
    exact lt_of_lt_of_le (by positivity) hh
  have hB (x : Plane) (hx : x ∈ P) (l : Plane) (hl : l ∈ V x) : tag (r * r) l ∈ B :=
    mem_image_of_mem _ (mem_biUnion.mpr ⟨x, hx, (hV x hx).1 hl⟩)
  obtain ⟨hω, hωsum, hωglobal, hωcond⟩ := angular_law P T V B hB hV hNpos rfl
  have hpoint := t.point.transport hPne t.sign hbox
  have hinj := vertex_injective t.sign
  have hGsub (k : ℕ) : G k ⊆ t.Q := by
    intro x hx
    obtain ⟨l, hl, hxS⟩ := mem_biUnion.mp hx
    exact t.subset l (mem_filter.mp hl).1 hxS
  have hFsub (k : ℕ) : F k ⊆ X := image_subset_image (hGsub k)
  have hFcard (k : ℕ) : (F k).card = (G k).card := card_image_of_injective _ hinj
  have hFmass (k : ℕ) : (∑ x ∈ F k, μ x) = (G k).card / (t.Q.card : ℝ) := by
    simp only [μ, sum_const, nsmul_eq_mul, mul_one_div, hFcard]
  have hfilter (k : ℕ) (p : Plane → Prop) [DecidablePred p] :
      ((F k).filter p).card = ((G k).filter (fun x => p (vertex t.σ x))).card := by
    dsimp only [F]
    rw [filter_image, card_image_of_injective _ hinj]
  have hmult (k : ℕ) (x : Plane) (hx : x ∈ G k) :
      (((J k).filter (fun l => x ∈ t.S l)).card : ℝ) ≤ 1000 := by
    have hxP : x ∈ P := hQsub (hGsub k hx)
    have hs : (J k).filter (fun l => x ∈ t.S l) ⊆
        (T x).filter (fun l => tag (r * r) l = k) := by
      intro l hl
      have hj := mem_filter.mp (mem_filter.mp hl).1
      exact mem_filter.mpr ⟨(hV x hxP).1 (t.pencil l hj.1 x (mem_filter.mp hl).2).1, hj.2⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      (pencil_tag_card hδ x (T x) (hbox x hxP).1 (hT x hxP).2.2.1
        (hT x hxP).2.2.2.2 k)
  let e := fun k => ∑ l ∈ J k, ((t.S l).card : ℝ)
  have hec (k : ℕ) : e k ≤ raw P V (tag (r * r)) k := by
    dsimp only [e, raw]
    rw [sum_sets_on P (J k) t.S (fun l hl =>
      (t.subset l (mem_filter.mp hl).1).trans hQsub)]
    apply sum_le_sum
    intro x hx
    apply Nat.cast_le.mpr
    apply card_le_card
    intro l hl
    have hj := mem_filter.mp (mem_filter.mp hl).1
    exact mem_filter.mpr ⟨(t.pencil l hj.1 x (mem_filter.mp hl).2).1, hj.2⟩
  have hef (k : ℕ) : e k ≤ 1000 * (G k).card := by
    have hh := Submission.Lib.BR3ABCTools.sum_fiber_mass_le_of_multiplicity
      (J k) t.S (fun _ => (1 : ℝ)) (fun x hx => zero_le_one) (hmult k)
    simpa only [sum_const, nsmul_eq_mul, mul_one] using hh
  have hesum : (P.card : ℝ) * m / 100 ≤ ∑ k ∈ B, e k := by
    have heq : (∑ k ∈ B, e k) = ∑ l ∈ t.J, ((t.S l).card : ℝ) := by
      exact sum_fiberwise_of_maps_to (fun l hl => mem_image_of_mem _ (t.lines hl)) _
    rw [heq]
    exact t.total
  have hgraph : (m : ℝ) ≤ 10000000 * B.card * (∑ k ∈ B, ω k * (∑ x ∈ F k, μ x)) := by
    have hh := graph_mass_estimate B e (raw P V (tag (r * r))) (fun k => ((G k).card : ℝ))
      hPpos hQpos hmpos hNpos (Nat.cast_le.mpr (card_le_card hQsub)) hNup
      (fun k hk => sum_nonneg fun l hl => Nat.cast_nonneg _)
      (fun k hk => raw_nonneg _ _ _ _) (fun k hk => Nat.cast_nonneg _)
      (fun k hk => hec k) (fun k hk => hef k) hesum
    simpa only [hFmass] using hh
  have hBcard : (B.card : ℝ) ≤ 3 * (r * r) ^ (-s - ξ) :=
    (folded_support_card hδ L).trans (mul_le_mul_of_nonneg_left htag (by norm_num))
  have hmlower : (r * r) ^ (η - s) ≤ (m : ℝ) := by
    obtain ⟨x, hx⟩ := hPne
    have hn : (T x).Nonempty := card_pos.mp (by rwa [(hT x hx).1])
    have hu : Submission.Lib.BR3Incidence.Nonconcentrated (r * r) s ((r * r) ^ (-η)) (T x) :=
      (hT x hx).2.2.2.1
    simpa only [(hT x hx).1] using hu.card_lower hδ hδ1 hn
  have hmass : (r * r) ^ θ ≤ ∑ k ∈ B, ω k * (∑ x ∈ F k, μ x) :=
    product_budget hδ
      (sum_nonneg fun k hk => mul_nonneg (hω k) (sum_nonneg fun x hx => by positivity))
      hmlower hBcard hgraph hprod
  have hfine (k : ℕ) : (((F k).image (fun x =>
      ⌊(x 1 - slope (r * r) k * x 0) / (r * r)⌋)).card : ℝ) ≤ (r * r) ^ (-a - θ) := by
    rcases (J k).eq_empty_or_nonempty with hempty | ⟨l₀, hl₀⟩
    · have he : F k = ∅ := by simp [F, G, hempty]
      rw [he, image_empty, card_empty, Nat.cast_zero]
      positivity
    · have hcap := t.good l₀ (mem_filter.mp hl₀).1
      rw [(mem_filter.mp hl₀).2] at hcap
      have hsub : (F k).image (fun x => ⌊(x 1 - slope (r * r) k * x 0) / (r * r)⌋) ⊆
          (J k).biUnion (fun l => (t.S l).image (fun x =>
            ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / (r * r)⌋)) := by
        intro n hn
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨l, hl, hx⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨l, hl, mem_image_of_mem _ hx⟩
      calc
        _ ≤ (((J k).biUnion (fun l => (t.S l).image (fun x =>
            ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / (r * r)⌋))).card : ℝ) :=
          Nat.cast_le.mpr (card_le_card hsub)
        _ ≤ ∑ l ∈ J k, (((t.S l).image (fun x =>
            ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / (r * r)⌋)).card : ℝ) := by
          exact_mod_cast card_biUnion_le
        _ ≤ ∑ _l ∈ J k, (9 : ℝ) := by
          apply sum_le_sum
          intro l hl
          have hj := mem_filter.mp hl
          have hh := line_bins hδ le_rfl t.sign l (t.S l) (t.slope_sign l hj.1)
            (fun x hx => (hbox x (hQsub (t.subset l hj.1 hx))).1)
            (fun x hx => (hT x (hQsub (t.subset l hj.1 hx))).2.2.2.2 l
              ((hV x (hQsub (t.subset l hj.1 hx))).1 (t.pencil l hj.1 x hx).1))
          simpa only [hj.2] using hh
        _ = 9 * (J k).card := by simp [mul_comm]
        _ ≤ 9 * (L.filter (fun l => tag (r * r) l = k)).card := by
          gcongr
          exact filter_subset_filter _ t.lines
        _ ≤ _ := hcap
  have hlong (k : ℕ) (i : ℤ) (z R : ℝ) (hrR : r ≤ R) (hR1 : R ≤ 1) :
      (∑ x ∈ (F k).filter (fun x => ⌊(x 1 - slope (r * r) k * x 0) / r⌋ = i ∧
        |x 0 - z| ≤ R), μ x) ≤ (r * r) ^ (-h) * R ^ b *
      (∑ x ∈ (F k).filter (fun x => ⌊(x 1 - slope (r * r) k * x 0) / r⌋ = i), μ x) := by
    have hR : 0 ≤ R := hr.le.trans hrR
    have hs (l : Plane) (hl : l ∈ J k) (x : Plane) (hx : x ∈ t.S l) :
        ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / r⌋ = t.strip l := by
      have hh := t.in_strip l (mem_filter.mp hl).1 x hx
      simpa only [(mem_filter.mp hl).2] using hh
    have hn (l : Plane) (hl : l ∈ J k) (z R : ℝ) (hrR : r ≤ R) (hR1 : R ≤ 1) :
        (((t.S l).filter (fun x => |vertex t.σ x 0 - z| ≤ R)).card : ℝ) ≤
          (1800 * (r * r) ^ (-ε)) * R ^ b * (t.S l).card := by
      apply longitudinal_line hW hr hr1 hε hb hb1 t.sign l (t.S l)
        (fun x hx => mem_filter.mpr ⟨hQsub (t.subset l (mem_filter.mp hl).1 hx),
          (t.pencil l (mem_filter.mp hl).1 x hx).2⟩)
        (t.rich l (mem_filter.mp hl).1) z R hrR hR1
    have hh := Submission.Lib.BR3ABCTools.cell_supported_union_interval_nc
      (J k) t.S (fun x => ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / r⌋)
      t.strip (fun x => vertex t.σ x 0) hr (by positivity : (0 : ℝ) ≤ 1800 * (r * r) ^ (-ε))
      hs (hmult k) hn i (z := z) hrR hR1
    simp only [μ, sum_const, nsmul_eq_mul, mul_one_div, hfilter]
    have hbnd := (div_le_div_of_nonneg_right hh hQpos.le)
    calc
      _ ≤ (1000 * (1800 * (r * r) ^ (-ε))) * R ^ b *
          (((G k).filter (fun x =>
            ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / r⌋ = i)).card : ℝ) /
          t.Q.card := hbnd
      _ = (1800000 * (r * r) ^ (-ε)) * R ^ b *
          ((((G k).filter (fun x =>
            ⌊(vertex t.σ x 1 - slope (r * r) k * vertex t.σ x 0) / r⌋ = i)).card : ℝ) /
          t.Q.card) := by ring
      _ ≤ _ := by gcongr
  have hpowθ : (r * r) ^ (-ε) ≤ (r * r) ^ (-θ) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hpowh : (r * r) ^ (-ε) ≤ (r * r) ^ (-h) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  refine ⟨X, μ, B, slope (r * r), ω, F, ?_, ?_⟩
  · refine ⟨hpoint.1, hpoint.2.1, ?_, hωsum, hmass, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hk
      obtain ⟨x, hx, hl⟩ := mem_biUnion.mp hl
      exact ⟨hω _, slope_unit hδ ((hT x hx).2.1 l hl).1, hFsub _⟩
    · intro k hk hkpos
      exact hfine k
    · intro k hk hkpos i z R hrR hR1
      exact hlong k i z R hrR hR1
    · intro i z R hδR hRr
      have hR : 0 < R := hδ.trans_le hδR
      have hp : (R / r) ^ s ≤ (R / r) ^ g :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hR hr) ((div_le_one hr).mpr hRr) hgs
      have hc : (r * r) ^ (-ε) * (R / r) ^ s ≤ (r * r) ^ (-h) * (R / r) ^ g :=
        mul_le_mul hpowh hp (by positivity) (by positivity)
      exact (hωcond i z R hδR hRr).trans
        (mul_le_mul_of_nonneg_right hc (sum_nonneg fun k hk => hω k))
  · refine ⟨?_, ?_, ?_⟩
    · intro z R hrR hR1
      exact (hpoint.2.2.1 z R hrR hR1).trans
        (mul_le_mul_of_nonneg_right hpowθ (Real.rpow_nonneg (hr.le.trans hrR) d))
    · intro i z R hδR hRr
      have hR : 0 ≤ R := hδ.le.trans hδR
      exact (hpoint.2.2.2 i z R hδR hRr).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpowθ (Real.rpow_nonneg (div_nonneg hR hr.le) d))
          (sum_nonneg fun x hx => by positivity))
    · intro z R hrR hR1
      exact (hωglobal z R hrR hR1).trans
        (mul_le_mul_of_nonneg_right hpowθ (Real.rpow_nonneg (hr.le.trans hrR) s))

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
