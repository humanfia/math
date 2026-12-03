/-
Adapted from this LOT tree, o164, integrated origin/x0774 commit 6b0cf09c5e847b2040d26728e5280abfa0753319.
Source: Submission/Obl/br3_rw_uncapped_point_window_transfer/WeightedCharts.lean.
This includes x0608's strict-interior proof and the peer helpers it imports.
Existing attribution comments are retained; only the local module and namespace
prefixes are changed for o207.
-/
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PencilChart

set_option autoImplicit false

namespace Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow.Weighted

open Finset
open Submission.Lib.BR3Incidence (Plane)

/-- Grouping a finite weighted image does not change the mass of a predicate. -/
theorem sum_pushforward_filter {A B : Type*} [DecidableEq B]
    (S : Finset A) (V : Finset B) (f : A → B) (w : A → ℝ)
    (hV : ∀ a ∈ S, f a ∈ V) (p : B → Prop) [DecidablePred p] :
    (∑ b ∈ V.filter p, ∑ a ∈ S.filter (fun a => f a = b), w a) =
      ∑ a ∈ S.filter (fun a => p (f a)), w a := by
  classical
  calc
    _ = ∑ a ∈ S, ∑ b ∈ V.filter p, if f a = b then w a else 0 := by
      simp only [sum_filter (p := fun a => f a = _)]
      rw [sum_comm]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a ha
      simp [hV a ha]


/-- Forming a mixture commutes with grouping the output labels. -/
theorem sum_mixture_pushforward_filter {A B I : Type*} [DecidableEq B]
    (P : Finset I) (T : I → Finset A) (V : Finset B)
    (μ : I → ℝ) (f : I → A → B) (w : I → A → ℝ)
    (hV : ∀ x ∈ P, ∀ a ∈ T x, f x a ∈ V)
    (p : B → Prop) [DecidablePred p] :
    (∑ b ∈ V.filter p, ∑ x ∈ P, μ x *
      (∑ a ∈ (T x).filter (fun a => f x a = b), w x a)) =
      ∑ x ∈ P, μ x * (∑ a ∈ (T x).filter (fun a => p (f x a)), w x a) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  rw [← mul_sum, sum_pushforward_filter _ _ _ _ (hV x hx) p]

/-- A normalized Frostman bound extends beyond the unit radius. -/
theorem ball_mass_le {ρ s C M : ℝ} (_hρ : 0 < ρ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (L : Finset Plane) (w : Plane → ℝ) (hw : ∀ l ∈ L, 0 ≤ w l)
    (hmass : ∑ l ∈ L, w l ≤ M)
    (hNC : ∀ z R, ρ ≤ R → R ≤ 1 →
      (∑ l ∈ L.filter (fun l => dist l z ≤ R), w l) ≤ C * R ^ s * M)
    (z : Plane) {R : ℝ} (hρR : ρ ≤ R) :
    (∑ l ∈ L.filter (fun l => dist l z ≤ R), w l) ≤ C * R ^ s * M := by
  by_cases hR : R ≤ 1
  · exact hNC z R hρR hR
  · have hwhole : (∑ l ∈ L.filter (fun l => dist l z ≤ R), w l) ≤ M :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun l hl _ => hw l hl)).trans hmass
    have hp : 1 ≤ R ^ s := Real.one_le_rpow (by linarith) hs
    have hM : 0 ≤ M := (sum_nonneg hw).trans hmass
    have hf : 1 ≤ C * R ^ s := one_le_mul_of_one_le_of_one_le hC hp
    exact hwhole.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hf hM)

/-- Rounding an actual chart pencil by at most the output cutoff preserves
its weighted Frostman estimate with a fixed constant, independent of the
point-cell side length. The output map need not be injective. -/
theorem pencil_chart_ball_mass {ρ δ s C M : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (r : ℝ) (o x : Plane) (L : Finset Plane)
    (w : Plane → ℝ) (f : Plane → Plane)
    (hx : |x 0| ≤ 1) (hw : ∀ l ∈ L, 0 ≤ w l)
    (hmass : ∑ l ∈ L, w l ≤ M)
    (hinc : ∀ l ∈ L, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hNC : ∀ z R, ρ ≤ R → R ≤ 1 →
      (∑ l ∈ L.filter (fun l => dist l z ≤ R), w l) ≤ C * R ^ s * M)
    (hclose : ∀ l ∈ L, dist (f l) (pencilChart r o l) ≤ δ)
    (z : Plane) {t : ℝ} (hδt : δ ≤ t) :
    (∑ l ∈ L.filter (fun l => dist (f l) z ≤ t), w l) ≤
      (C * (12 : ℝ) ^ s) * t ^ s * M := by
  classical
  let V := L.filter (fun l => dist (f l) z ≤ t)
  have ht : 0 < t := hρ.trans_le (hρδ.trans hδt)
  by_cases hV : V.Nonempty
  · obtain ⟨l₀, hl₀⟩ := hV
    have hnear : ∀ l ∈ V, dist (pencilChart r o l) z ≤ 2 * t := by
      intro l hl
      obtain ⟨hlL, hfl⟩ := mem_filter.mp hl
      calc
        _ ≤ dist (pencilChart r o l) (f l) + dist (f l) z := dist_triangle _ _ _
        _ ≤ δ + t := add_le_add (by simpa only [dist_comm] using hclose l hlL) hfl
        _ ≤ 2 * t := by linarith
    have hsub : V ⊆ L.filter (fun l => dist l l₀ ≤ 12 * t) := by
      intro l hl
      refine mem_filter.mpr ⟨(mem_filter.mp hl).1, ?_⟩
      have hh := pencil_ball_preimage o x l l₀ z hx
        (by linarith : ρ ≤ 2 * t)
        (hinc l (mem_filter.mp hl).1) (hinc l₀ (mem_filter.mp hl₀).1)
        (hnear l hl) (hnear l₀ hl₀)
      linarith
    calc
      _ ≤ ∑ l ∈ L.filter (fun l => dist l l₀ ≤ 12 * t), w l :=
        sum_le_sum_of_subset_of_nonneg hsub (fun l hl _ => hw l (mem_filter.mp hl).1)
      _ ≤ C * (12 * t) ^ s * M :=
        ball_mass_le hρ hs hC L w hw hmass hNC l₀ (by linarith)
      _ = _ := by rw [Real.mul_rpow (by norm_num) ht.le]; ring
  · change (∑ l ∈ V, w l) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hV, sum_empty]
    have hM : 0 ≤ M := (sum_nonneg hw).trans hmass
    have hC0 : 0 ≤ C := by linarith
    positivity

/-- Mixtures of rounded chart pencils retain the same s-dimensional
weighted ball bound. Both the original pencils and the chart origins may
vary with the point being mixed. -/
theorem pencil_chart_mixture_mass {ρ δ s C : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (μ M : Plane → ℝ) (w : Plane → Plane → ℝ)
    (r : Plane → ℝ) (o : Plane → Plane) (f : Plane → Plane → Plane)
    (hμ : ∀ x ∈ P, 0 ≤ μ x)
    (hx : ∀ x ∈ P, |x 0| ≤ 1)
    (hw : ∀ x ∈ P, ∀ l ∈ T x, 0 ≤ w x l)
    (hmass : ∀ x ∈ P, ∑ l ∈ T x, w x l ≤ M x)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hNC : ∀ x ∈ P, ∀ z R, ρ ≤ R → R ≤ 1 →
      (∑ l ∈ (T x).filter (fun l => dist l z ≤ R), w x l) ≤ C * R ^ s * M x)
    (hclose : ∀ x ∈ P, ∀ l ∈ T x,
      dist (f x l) (pencilChart (r x) (o x) l) ≤ δ)
    (z : Plane) {t : ℝ} (hδt : δ ≤ t) :
    (∑ x ∈ P, μ x * (∑ l ∈ (T x).filter (fun l => dist (f x l) z ≤ t), w x l)) ≤
      (C * (12 : ℝ) ^ s) * t ^ s * (∑ x ∈ P, μ x * M x) := by
  calc
    _ ≤ ∑ x ∈ P, μ x * ((C * (12 : ℝ) ^ s) * t ^ s * M x) := by
      apply sum_le_sum
      intro x hxP
      exact mul_le_mul_of_nonneg_left
        (pencil_chart_ball_mass hρ hρδ hs hC (r x) (o x) x (T x)
          (w x) (f x) (hx x hxP) (hw x hxP) (hmass x hxP)
          (hinc x hxP) (hNC x hxP) (hclose x hxP) z hδt) (hμ x hxP)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hxP
      ring

/-- The ball-count form of the mixture estimate on the actual output
support. Arbitrarily many original lines may receive the same label. -/
theorem pencil_chart_mixture {ρ δ s C : ℝ}
    (hρ : 0 < ρ) (hρδ : ρ ≤ δ) (hs : 0 ≤ s) (hC : 1 ≤ C)
    (P V : Finset Plane) (T : Plane → Finset Plane)
    (μ M : Plane → ℝ) (w : Plane → Plane → ℝ) (ν : Plane → ℝ)
    (r : Plane → ℝ) (o : Plane → Plane) (f : Plane → Plane → Plane)
    (hμ : ∀ x ∈ P, 0 ≤ μ x)
    (hx : ∀ x ∈ P, |x 0| ≤ 1)
    (hw : ∀ x ∈ P, ∀ l ∈ T x, 0 ≤ w x l)
    (hmass : ∀ x ∈ P, ∑ l ∈ T x, w x l ≤ M x)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)
    (hNC : ∀ x ∈ P, ∀ z R, ρ ≤ R → R ≤ 1 →
      (∑ l ∈ (T x).filter (fun l => dist l z ≤ R), w x l) ≤ C * R ^ s * M x)
    (hclose : ∀ x ∈ P, ∀ l ∈ T x,
      dist (f x l) (pencilChart (r x) (o x) l) ≤ δ)
    (hV : ∀ x ∈ P, ∀ l ∈ T x, f x l ∈ V)
    (hν : ∀ v ∈ V, ν v = ∑ x ∈ P, μ x *
      (∑ l ∈ (T x).filter (fun l => f x l = v), w x l))
    (z : Plane) {t : ℝ} (hδt : δ ≤ t) :
    (∑ v ∈ V.filter (fun v => dist v z ≤ t), ν v) ≤
      (C * (12 : ℝ) ^ s) * t ^ s * (∑ x ∈ P, μ x * M x) := by
  classical
  calc
    _ = ∑ v ∈ V.filter (fun v => dist v z ≤ t), ∑ x ∈ P, μ x *
        (∑ l ∈ (T x).filter (fun l => f x l = v), w x l) := by
      apply sum_congr rfl
      intro v hv
      exact hν v (mem_filter.mp hv).1
    _ = ∑ x ∈ P, μ x *
        (∑ l ∈ (T x).filter (fun l => dist (f x l) z ≤ t), w x l) :=
      sum_mixture_pushforward_filter P T V μ f w hV _
    _ ≤ _ := pencil_chart_mixture_mass hρ hρδ hs hC P T μ M w r o f
      hμ hx hw hmass hinc hNC hclose z hδt

end Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.PointWindow.Weighted
