import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolytopeCuts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothApproximation

open Set Function LeanEval.KnotTheory
open scoped NNReal ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

protected theorem AffineFormulasOn.mono {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S T : Set R3} {f : R3 → E} (h : AffineFormulasOn f T) (hs : S ⊆ T) : AffineFormulasOn f S :=
  let ⟨F,hF⟩ := h
  ⟨F,fun x hx => hF x (hs hx)⟩

private theorem transfer_lipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f g : X → Y} {S : Set X} {k : ℝ≥0} (h : LipschitzOnWith k f S) (e : EqOn g f S) :
    LipschitzOnWith k g S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [e hx,e hy]
  exact h.dist_le_mul x hx y hy

/-- Approximations control both the position and the Lipschitz constant of
the error, including at interfaces between smooth formulas. -/
def CanApproximateOn (f : R3 → R3) (B : Set R3) : Prop :=
  ∀ δ : ℝ≥0, 0 < δ → ∃ p : R3 → R3, AffineFormulasOn p B ∧
    (∀ x ∈ B, dist (p x) (f x) ≤ δ) ∧ LipschitzOnWith δ (fun x => p x - f x) B

private theorem extend_correction {C : Set R3} (V : Finset R3) (hC : convexHull ℝ (V : Set R3) = C)
    (a : R3 → R3) (fa : AffineFormulasOn a C) {k : ℝ≥0} (la : LipschitzOnWith k a C)
    (bound : ∀ x ∈ C, ‖a x‖ ≤ k) :
    ∃ e : R3 → R3, AffineFormulasOn e univ ∧ EqOn e a C ∧ LipschitzWith k e ∧ ∀ x, ‖e x‖ ≤ k := by
  classical
  by_cases hV : V.Nonempty
  · obtain ⟨p,F,lp,hp,ep,fp⟩ := polytope_projection V hV
    have hpC : ∀ x, p x ∈ C := fun x => hC ▸ hp x
    refine ⟨a ∘ p,fa.comp ⟨F,fun x _ => fp x⟩ (fun x _ => hpC x),
      fun x hx => congrArg a (ep (hC.symm ▸ hx)),?_,fun x => bound _ (hpC x)⟩
    simpa only [mul_one] using lipschitzOnWith_univ.mp
      (la.comp (s := univ) lp.lipschitzOnWith (fun x _ => hpC x))
  · have empty : C = ∅ := by simpa [Finset.not_nonempty_iff_eq_empty.mp hV] using hC.symm
    exact ⟨0,AffineFormulasOn.single (0 : R3 →ᵃ[ℝ] R3) univ,empty ▸ eqOn_empty ..,
      (LipschitzWith.const (0:R3)).weaken zero_le,fun _ => by simp⟩

/-- Glue two independent approximations across a planar section. Projection
to the section extends their discrepancy without increasing its Lipschitz
constant. This also handles sections of dimension zero or one. -/
theorem approximate_across_plane {f : R3 → R3} {B : Set R3} (cv : Convex ℝ B)
    (L : R3 →ᵃ[ℝ] ℝ) (left : CanApproximateOn f (B ∩ {x | L x ≤ 0}))
    (right : CanApproximateOn f (B ∩ {x | 0 ≤ L x}))
    (V : Finset R3) (hV : convexHull ℝ (V : Set R3) = (B ∩ {x | L x ≤ 0}) ∩ {x | 0 ≤ L x}) :
    CanApproximateOn f B := by
  classical
  intro δ hd
  let C := (B ∩ {x | L x ≤ 0}) ∩ {x | 0 ≤ L x}
  let J := B ∩ {x | L x ≤ 0}
  let K := B ∩ {x | 0 ≤ L x}
  have cJ : C ⊆ J := inter_subset_left
  have cK : C ⊆ K := fun _ hx => ⟨hx.1.1,hx.2⟩
  let γ := δ/3
  have pos : 0 < γ := by dsimp [γ]; positivity
  obtain ⟨p,fp,bp,lp⟩ := left γ pos
  obtain ⟨q,fq,bq,lq⟩ := right γ pos
  let a (x : R3) := p x - q x
  have la : LipschitzOnWith (γ+γ) a C := by
    simpa only [a,sub_sub_sub_cancel_right] using (lp.mono cJ).sub (lq.mono cK)
  have ba (x : R3) (hx : x ∈ C) : ‖a x‖ ≤ γ+γ := by
    have h := dist_triangle_right (p x) (q x) (f x)
    exact h.trans (add_le_add (bp x (cJ hx)) (bq x (cK hx)))
  obtain ⟨e,fe,ee,le',be⟩ := extend_correction V hV a ((fp.mono cJ).sub (fq.mono cK)) la ba
  let w (x : R3) := if L x ≤ 0 then p x else q x + e x
  have wJ : EqOn w p J := fun x hx => ite_eq_left hx.2
  have wK : EqOn w (fun x => q x + e x) K := by
    intro x hx
    by_cases h : L x ≤ 0
    · change (if L x ≤ 0 then p x else q x + e x) = q x + e x
      rw [ite_eq_left h,ee (show x ∈ C from ⟨⟨hx.1,h⟩,hx.2⟩)]
      simp [a]
    · exact ite_eq_right h
  have small : γ + (γ+γ) = δ := by dsimp [γ]; ring
  have leδ : γ ≤ δ := by rw [← small]; exact le_add_of_nonneg_right zero_le
  have lr : LipschitzOnWith δ (fun x => w x - f x) K := by
    rw [← small]
    apply transfer_lipschitz (lq.add le'.lipschitzOnWith)
    intro x hx
    change w x - f x = q x - f x + e x
    rw [wK hx]
    simp only [sub_eq_add_neg,add_right_comm]
  have fr := fq.add (fe.mono (subset_univ K))
  obtain ⟨F,hF⟩ := fp
  obtain ⟨G,hG⟩ := fr
  refine ⟨w,⟨F ∪ G,fun x hx => ?_⟩,fun x hx => ?_,lipschitz_across_plane cv L
    (transfer_lipschitz (lp.weaken leδ) (fun x hx => congrArg (· - f x) (wJ hx))) lr⟩
  · rcases le_total (L x) 0 with h | h
    · obtain ⟨A,hA,e⟩ := hF x ⟨hx,h⟩
      exact ⟨A,Finset.mem_union_left _ hA,(wJ ⟨hx,h⟩).trans e⟩
    · obtain ⟨A,hA,e⟩ := hG x ⟨hx,h⟩
      exact ⟨A,Finset.mem_union_right _ hA,(wK ⟨hx,h⟩).trans e⟩
  · rcases le_total (L x) 0 with h | h
    · rw [wJ ⟨hx,h⟩]
      exact (bp x ⟨hx,h⟩).trans leδ
    · rw [wK ⟨hx,h⟩, ← small]
      calc
        dist (q x + e x) (f x) ≤ dist (q x + e x) (q x) + dist (q x) (f x) := dist_triangle ..
        _ ≤ (γ+γ:ℝ≥0) + γ := by
          simpa only [dist_eq_norm,add_sub_cancel_left] using add_le_add (be x) (bq x ⟨hx,h⟩)
        _ = _ := by push_cast; ring

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
