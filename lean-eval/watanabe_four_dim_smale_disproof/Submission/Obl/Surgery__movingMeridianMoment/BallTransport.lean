-- Adapted from o012/x0027, Surgery__nonzeroClutchedTetrahedronIntegral/BallTransport.lean, in this LOT tree.
-- Adapted from o005/x0068, commit 3f67366, Submission/Obl/Disk__framedTetrahedronPeriod/BallTransport.lean.
import Submission.Obl.Surgery__movingMeridianMoment.BallMotion

/-!
# Transport along a compact family of paths

A common finite subdivision gives an ambient isotopy over the parameter
space. It translates the marked ball exactly and fixes points outside
the prescribed neighborhood of the track.
-/

namespace Submission.Obl.Surgery__movingMeridianMoment.BallMotion

open Set Metric
open scoped ContDiff unitInterval

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ}

namespace Step

variable (S : Step E r)

/-- A short step starting at the center `a`. -/
def atCenter (a d : E) : Equiv.Perm E where
  toFun x := a + S.perm d (x - a)
  invFun x := a + (S.perm d).symm (x - a)
  left_inv x := by simp
  right_inv x := by simp

/-- Apply the first `n` moves along a sequence of centers, in order. -/
def transport (c : ℕ → E) : ℕ → Equiv.Perm E
  | 0 => Equiv.refl E
  | n+1 => (transport c n).trans (S.atCenter (c n) (c (n+1) - c n))

theorem translate_ball (c : ℕ → E) (h : ∀ i, ‖c (i+1) - c i‖ ≤ S.size)
    (n : ℕ) (v : E) (hv : ‖v‖ ≤ r) :
    S.transport c n (c 0 + v) = c n + v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c n + S.perm _ (S.transport c n (c 0 + v) - c n) = _
    rw [ih, add_sub_cancel_left, S.inside _ _ (h n) hv]
    abel

theorem fixed_outside (c : ℕ → E) (x : E) (h : ∀ i, 2*r ≤ ‖x - c i‖)
    (n : ℕ) : S.transport c n x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change c n + S.perm _ (S.transport c n x - c n) = x
    rw [ih, S.outside _ _ (h n)]
    abel

theorem transport_const (a : E) (n : ℕ) : S.transport (fun _ ↦ a) n = Equiv.refl E := by
  ext x
  induction n with
  | zero => rfl
  | succ n ih =>
    change a + S.perm (a - a) (S.transport (fun _ ↦ a) n x - a) = x
    rw [sub_self, S.zero, ih]
    change a + (x - a) = x
    abel

theorem continuous_apply {Z : Type*} [TopologicalSpace Z] (c : ℕ → Z → E)
    (hc : ∀ i, Continuous (c i)) (n : ℕ) {x : Z → E} (hx : Continuous x) :
    Continuous fun z ↦ S.transport (fun i ↦ c i z) n (x z) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (hc n).add (S.smooth.continuous.comp
      (((hc (n+1)).sub (hc n)).prodMk (ih.sub (hc n))))

theorem continuous_symm_apply {Z : Type*} [TopologicalSpace Z] (c : ℕ → Z → E)
    (hc : ∀ i, Continuous (c i)) (n : ℕ) {x : Z → E} (hx : Continuous x) :
    Continuous fun z ↦ (S.transport (fun i ↦ c i z) n).symm (x z) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact ih ((hc n).add (S.smooth_inv.continuous.comp
      (((hc (n+1)).sub (hc n)).prodMk (hx.sub (hc n)))))

theorem contDiff_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℕ → Z → E) (hc : ∀ i, ContDiff ℝ ∞ (c i)) (n : ℕ)
    {x : Z → E} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun z ↦ S.transport (fun i ↦ c i z) n (x z) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    exact (hc n).add (S.smooth.comp (((hc (n+1)).sub (hc n)).prodMk (ih.sub (hc n))))

theorem contDiff_symm_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (c : ℕ → Z → E) (hc : ∀ i, ContDiff ℝ ∞ (c i)) (n : ℕ)
    {x : Z → E} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ fun z ↦ (S.transport (fun i ↦ c i z) n).symm (x z) := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    exact ih ((hc n).add (S.smooth_inv.comp
      (((hc (n+1)).sub (hc n)).prodMk (hx.sub (hc n)))))

end Step

/-- An ambient motion following `c`, with exact translations on the
marked ball and fixed exterior outside twice its radius. -/
structure Lift {P : Type*} [TopologicalSpace P] (c : P × I → E) (r : ℝ) where
  move : P × I → Equiv.Perm E
  continuous : Continuous (fun z : (P × I) × E ↦ move z.1 z.2)
  continuous_inv : Continuous (fun z : (P × I) × E ↦ (move z.1).symm z.2)
  smooth : ∀ u, ContDiff ℝ ∞ (move u)
  smooth_inv : ∀ u, ContDiff ℝ ∞ (move u).symm
  start : ∀ p, move (p, 0) = Equiv.refl E
  translate : ∀ p t v, ‖v‖ ≤ r → move (p,t) (c (p,0) + v) = c (p,t) + v
  outside : ∀ p t x, (∀ s, 2*r ≤ ‖x - c (p,s)‖) → move (p,t) x = x
  subdivision : ∃ (S : Step E r) (a : ℕ → I) (N : ℕ),
    (∀ u : P × I, move u = S.transport (fun i ↦ c (u.1, u.2 * a i)) N) ∧
    a 0 = 0 ∧ a N = 1 ∧ ∀ (u : P × I) i,
      ‖c (u.1,u.2 * a (i+1)) - c (u.1,u.2 * a i)‖ ≤ S.size / 2
  stationary : ∀ p, (∀ s, c (p,s) = c (p,0)) → ∀ t, move (p,t) = Equiv.refl E

namespace Lift
variable {P : Type*} [TopologicalSpace P] {c : P × I → E} (F : Lift c r)

/-- Identical paths of centers have exactly the same ambient lift, even when
they occur on different parameter faces. -/
theorem congr_track {p q : P} (h : ∀ s, c (p,s) = c (q,s)) (t : I) :
    F.move (p,t) = F.move (q,t) := by
  obtain ⟨S,a,N,eq,-⟩ := F.subdivision
  simp only [eq, h]

/-- Spatial evaluation preserves smoothness in the parameters whenever the
sampled centers vary smoothly, also on a constant parameter face. -/
theorem smooth_family {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (b : Z → P × I) (hb : ∀ s, ContDiff ℝ ∞ fun z ↦ c ((b z).1,(b z).2 * s))
    {x : Z → E} (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun z ↦ F.move (b z) (x z)) ∧
    ContDiff ℝ ∞ (fun z ↦ (F.move (b z)).symm (x z)) := by
  obtain ⟨S,a,N,eq,-⟩ := F.subdivision
  simp only [eq]
  exact ⟨S.contDiff_apply _ (fun i ↦ hb (a i)) N hx,
    S.contDiff_symm_apply _ (fun i ↦ hb (a i)) N hx⟩

end Lift

theorem exists_lift {P E : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {c : P × I → E} (hc : Continuous c) (hr : 0 < r) : Nonempty (Lift c r) := by
  obtain ⟨S⟩ := exists_step (E := E) hr
  let g : C(I,C(P,E)) := (⟨c ∘ Prod.swap, hc.comp continuous_swap⟩ : C(I × P,E)).curry
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) _ (half_pos S.size_pos)
  let d := δ / 2
  have hd : 0 < d := half_pos hδ
  let a : ℕ → I := Set.Icc.addNSMul zero_le_one d
  have h0 : a 0 = 0 := Subtype.ext (Set.Icc.addNSMul_zero zero_le_one)
  obtain ⟨N, hN'⟩ := Set.Icc.addNSMul_eq_right (zero_le_one : (0 : ℝ) ≤ 1) hd
  have hN : a N = 1 := Subtype.ext (hN' N le_rfl)
  let nodes (u : P × I) (i : ℕ) := c (u.1, u.2 * a i)
  have hnodes (i : ℕ) : Continuous (fun u ↦ nodes u i) :=
    hc.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))
  have steps (u : P × I) (i : ℕ) : ‖nodes u (i+1) - nodes u i‖ ≤ S.size / 2 := by
    rw [← dist_eq_norm]
    apply (ContinuousMap.dist_apply_le_dist (f := g (u.2 * a (i+1))) (g := g (u.2 * a i)) u.1).trans
    apply le_of_lt (hclose ?_)
    change |(u.2 : ℝ) * (a (i+1) : ℝ) - (u.2 : ℝ) * (a i : ℝ)| < δ
    rw [← mul_sub, abs_mul, abs_of_nonneg u.2.2.1]
    have ha : |(a (i+1) : ℝ) - (a i : ℝ)| ≤ d :=
      Set.Icc.abs_sub_addNSMul_le zero_le_one hd.le i
        ⟨Set.Icc.monotone_addNSMul zero_le_one hd.le (Nat.le_succ i), le_rfl⟩
    calc
      _ ≤ 1 * |(a (i+1) : ℝ) - (a i : ℝ)| := mul_le_mul_of_nonneg_right u.2.2.2 (abs_nonneg _)
      _ ≤ d := by simpa only [one_mul] using ha
      _ < δ := half_lt_self hδ
  refine ⟨{ move := fun u ↦ S.transport (nodes u) N
            continuous := S.continuous_apply _ (fun i ↦ (hnodes i).comp continuous_fst) N continuous_snd
            continuous_inv := S.continuous_symm_apply _ (fun i ↦ (hnodes i).comp continuous_fst) N continuous_snd
            smooth := fun u ↦ S.contDiff_apply (fun i (_ : E) ↦ nodes u i) (fun _ ↦ contDiff_const) N contDiff_id
            smooth_inv := fun u ↦ S.contDiff_symm_apply (fun i (_ : E) ↦ nodes u i) (fun _ ↦ contDiff_const) N contDiff_id
            start := ?_
            translate := ?_
            outside := ?_
            subdivision := ⟨S,a,N,fun _ ↦ rfl,h0,hN,steps⟩
            stationary := ?_ }⟩
  · intro p
    simp [nodes, S.transport_const]
  · intro p t v hv
    simpa [nodes, h0, hN] using S.translate_ball (nodes (p,t))
      (fun i ↦ (steps (p,t) i).trans (half_le_self S.size_pos.le)) N v hv
  · intro p t x hx
    exact S.fixed_outside _ x (fun i ↦ hx (t * a i)) N
  · intro p hp t
    simp only [nodes, hp]
    exact S.transport_const _ _

end
end Submission.Obl.Surgery__movingMeridianMoment.BallMotion
