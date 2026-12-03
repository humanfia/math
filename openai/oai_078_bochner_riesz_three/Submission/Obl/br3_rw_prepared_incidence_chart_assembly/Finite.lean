import Submission.Obl.br3_rw_prepared_incidence_chart_assembly.Definitions
import Submission.Obl.br3_bourgain_subset_projection.SumProduct02
import Submission.Obl.br3_rw_regularize.Combinatorics
import Submission.Obl.br3_weighted_graph_separation.Graph
import Submission.Lib.BR3ABCTools.FiberMass
import Submission.Lib.BR3ABCTools.FiberUnion

namespace Submission.Obl.br3_rw_prepared_incidence_chart_assembly

open Finset

attribute [local instance] Classical.propDecidable

noncomputable def pins {X Y : Type*} [DecidableEq Y] (P : Finset X) (U : X → Finset Y) (l : Y) : Finset X := by
  classical exact P.filter (fun x => l ∈ U x)

lemma sum_pins {X Y : Type*} [DecidableEq Y] (P : Finset X) (L : Finset Y)
    (U : X → Finset Y) (hU : ∀ x ∈ P, U x ⊆ L) :
    (∑ l ∈ L, ((pins P U l).card : ℝ)) = ∑ x ∈ P, ((U x).card : ℝ) := by
  classical
  have he := br3_bourgain_subset_projection.SP.sum_finite_relation_card P L
    (fun x l => l ∈ U x)
  have hf (x : X) (hx : x ∈ P) : L.filter (fun l => l ∈ U x) = U x := by
    ext l
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hU x hx h, h⟩⟩
  calc
    _ = ∑ x ∈ P, ((L.filter (fun l => l ∈ U x)).card : ℝ) := by
      dsimp only [pins]
      convert! he.symm using 1 <;> congr! 4
    _ = _ := sum_congr rfl (fun x hx => congrArg (fun A : Finset Y => (A.card : ℝ)) (hf x hx))

lemma sum_sets_on {X Y : Type*} [DecidableEq X]
    (P : Finset X) (L : Finset Y) (H : Y → Finset X)
    (hH : ∀ l ∈ L, H l ⊆ P) :
    (∑ l ∈ L, ((H l).card : ℝ)) =
      ∑ x ∈ P, ((L.filter (fun l => x ∈ H l)).card : ℝ) := by
  classical
  have he := br3_bourgain_subset_projection.SP.sum_finite_relation_card P L
    (fun x l => x ∈ H l)
  calc
    _ = ∑ l ∈ L, ((P.filter (fun x => x ∈ H l)).card : ℝ) := by
      apply sum_congr rfl
      intro l hl
      apply congrArg (fun A : Finset X => (A.card : ℝ))
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨hH l hl h, h⟩, fun h => h.2⟩
    _ = _ := by
      convert! he.symm using 1 <;> congr! 4

lemma restrict_pins_loss {X Y : Type*} [DecidableEq X]
    (P Q : Finset X) (L : Finset Y) (H : Y → Finset X) (m : ℝ)
    (hH : ∀ l ∈ L, H l ⊆ P)
    (hrow : ∀ x ∈ P, ((L.filter (fun l => x ∈ H l)).card : ℝ) ≤ m) :
    (∑ l ∈ L, ((H l).card : ℝ)) ≤
      (∑ l ∈ L, ((H l ∩ Q).card : ℝ)) + (P \ Q).card * m := by
  classical
  have hsplit : (∑ l ∈ L, ((H l).card : ℝ)) =
      (∑ l ∈ L, ((H l ∩ Q).card : ℝ)) + ∑ l ∈ L, ((H l \ Q).card : ℝ) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro l hl
    exact_mod_cast (card_inter_add_card_sdiff (H l) Q).symm
  have hfilter (l : Y) (hl : l ∈ L) :
      (P \ Q).filter (fun x => x ∈ H l) = H l \ Q := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hH l hl h.1, h.2⟩, h.1⟩⟩
  have hd := br3_bourgain_subset_projection.SP.sum_finite_relation_card (P \ Q) L
    (fun x l => x ∈ H l)
  have he : (∑ l ∈ L, ((H l \ Q).card : ℝ)) =
      ∑ x ∈ P \ Q, ((L.filter (fun l => x ∈ H l)).card : ℝ) := by
    calc
      _ = ∑ l ∈ L, (((P \ Q).filter (fun x => x ∈ H l)).card : ℝ) := by
        apply sum_congr rfl
        intro l hl
        rw [hfilter l hl]
      _ = _ := by
        convert! hd.symm using 1 <;> congr! 4
  rw [hsplit, he]
  gcongr
  calc
    _ ≤ ∑ _x ∈ P \ Q, m := sum_le_sum fun x hx => hrow x (mem_sdiff.mp hx).1
    _ = _ := by simp

lemma choose_sign (L : Finset Plane) (q : Plane → ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ S ⊆ L, (∑ l ∈ L, q l) ≤ 2 * ∑ l ∈ S, q l ∧
        ∀ l ∈ S, σ * l 0 = |l 0| := by
  classical
  obtain ⟨c, hc⟩ := br3_weighted_graph_separation.select_color L
    (fun l => decide (0 ≤ l 0)) q
  cases c
  · refine ⟨-1, Or.inr rfl, L.filter (fun l => decide (0 ≤ l 0) = false), filter_subset _ _, ?_, ?_⟩
    · simpa using hc
    · intro l hl
      have hn : ¬0 ≤ l 0 := by simpa using (mem_filter.mp hl).2
      rw [neg_one_mul, abs_of_neg (not_le.mp hn)]
  · refine ⟨1, Or.inl rfl, L.filter (fun l => decide (0 ≤ l 0) = true), filter_subset _ _, ?_, ?_⟩
    · simpa using hc
    · intro l hl
      have hp : 0 ≤ l 0 := by simpa using (mem_filter.mp hl).2
      rw [one_mul, abs_of_nonneg hp]

lemma choose_strip {X : Type*} [DecidableEq X] (H : Finset X) (f : X → ℤ)
    (hf : ((H.image f).card : ℝ) ≤ 9) :
    ∃ i : ℤ, (H.card : ℝ) ≤ 9 * (H.filter (fun x => f x = i)).card := by
  classical
  rcases H.eq_empty_or_nonempty with he | hn
  · exact ⟨0, by simp [he]⟩
  · obtain ⟨a, ha, h⟩ := br3_rw_regularize.large_fiber H f hn
    refine ⟨f a, ?_⟩
    have hh : (H.card : ℝ) ≤ (H.image f).card *
        ((H.filter (fun x => f x = f a)).card : ℝ) := by exact_mod_cast h
    exact hh.trans (mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _))

noncomputable def raw {X Y B : Type*} [DecidableEq B] (P : Finset X) (V : X → Finset Y)
    (f : Y → B) (k : B) : ℝ := by
  classical exact ∑ x ∈ P, (((V x).filter (fun l => f l = k)).card : ℝ)

lemma raw_nonneg {X Y B : Type*} [DecidableEq B] (P : Finset X) (V : X → Finset Y)
    (f : Y → B) (k : B) : 0 ≤ raw P V f k := by
  classical exact sum_nonneg fun x hx => Nat.cast_nonneg _

lemma sum_raw_filter {X Y B : Type*} [DecidableEq B]
    (P : Finset X) (V : X → Finset Y) (f : Y → B) (B₀ : Finset B)
    (hB : ∀ x ∈ P, ∀ l ∈ V x, f l ∈ B₀) (p : B → Prop) [DecidablePred p] :
    (∑ k ∈ B₀.filter p, raw P V f k) =
      ∑ x ∈ P, (((V x).filter (fun l => p (f l))).card : ℝ) := by
  classical
  unfold raw
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have hs := sum_fiberwise_of_maps_to
    (s := (V x).filter (fun l => p (f l))) (t := B₀.filter p)
    (g := f) (fun l hl => mem_filter.mpr ⟨hB x hx l (mem_filter.mp hl).1,
      (mem_filter.mp hl).2⟩) (fun _ => (1 : ℝ))
  have he (k : B) (hk : k ∈ B₀.filter p) :
      ((V x).filter (fun l => p (f l))).filter (fun l => f l = k) =
        (V x).filter (fun l => f l = k) := by
    ext l
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, h.2 ▸ (mem_filter.mp hk).2⟩, h.2⟩
  simp only [sum_const, nsmul_eq_mul, mul_one] at hs
  calc
    _ = ∑ k ∈ B₀.filter p,
        ((((V x).filter (fun l => p (f l))).filter (fun l => f l = k)).card : ℝ) := by
      apply sum_congr rfl
      intro k hk
      rw [he k hk]
    _ = _ := by simpa only [filter_congr_decidable] using hs

lemma sum_raw {X Y B : Type*} [DecidableEq B]
    (P : Finset X) (V : X → Finset Y) (f : Y → B) (B₀ : Finset B)
    (hB : ∀ x ∈ P, ∀ l ∈ V x, f l ∈ B₀) :
    (∑ k ∈ B₀, raw P V f k) = ∑ x ∈ P, ((V x).card : ℝ) := by
  classical
  simpa using sum_raw_filter P V f B₀ hB (fun _ => True)

/-- A retained table converts total incidence mass into mass for its fixed marginals. -/
lemma graph_mass_estimate {I : Type*} (B : Finset I) (e c f : I → ℝ)
    {P Q m N : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hm : 0 < m) (hN : 0 < N)
    (hQP : Q ≤ P) (hNup : N ≤ P * m)
    (he : ∀ k ∈ B, 0 ≤ e k) (hc : ∀ k ∈ B, 0 ≤ c k)
    (hf : ∀ k ∈ B, 0 ≤ f k)
    (hec : ∀ k ∈ B, e k ≤ c k) (hef : ∀ k ∈ B, e k ≤ 1000 * f k)
    (hmass : P * m / 100 ≤ ∑ k ∈ B, e k) :
    m ≤ 10000000 * B.card * (∑ k ∈ B, (c k / N) * (f k / Q)) := by
  have hcs := sq_sum_le_card_mul_sum_sq (s := B) (f := e)
  have hsq : (∑ k ∈ B, e k ^ 2) ≤ 1000 * ∑ k ∈ B, c k * f k := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    have hh := mul_le_mul (hec k hk) (hef k hk) (he k hk) (hc k hk)
    nlinarith only [hh]
  let Z := ∑ k ∈ B, (c k / N) * (f k / Q)
  have hZ : 0 ≤ Z := sum_nonneg fun k hk =>
    mul_nonneg (div_nonneg (hc k hk) hN.le) (div_nonneg (hf k hk) hQ.le)
  have heq : (∑ k ∈ B, c k * f k) = N * Q * Z := by
    dsimp only [Z]
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    field_simp
  have hu : (∑ k ∈ B, e k) ^ 2 ≤
      (B.card : ℝ) * 1000 * (P * m) * P * Z := by
    calc
      _ ≤ (B.card : ℝ) * ∑ k ∈ B, e k ^ 2 := hcs
      _ ≤ (B.card : ℝ) * (1000 * ∑ k ∈ B, c k * f k) :=
        mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
      _ = (B.card : ℝ) * 1000 * N * Q * Z := by rw [heq]; ring
      _ ≤ _ := by gcongr
  have hlo : (P * m / 100) ^ 2 ≤ (∑ k ∈ B, e k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmass 2
  have hp : 0 < P * P * m := by positivity
  apply (mul_le_mul_iff_left₀ hp).mp
  nlinarith only [hlo.trans hu]

end Submission.Obl.br3_rw_prepared_incidence_chart_assembly
