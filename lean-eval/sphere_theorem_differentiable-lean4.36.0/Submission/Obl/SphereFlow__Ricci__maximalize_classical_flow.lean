import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Ricci.maximalize_classical_flow`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__Ricci__maximalize_classical_flow/`
belong to this obligation.

## Proof

Zorn's lemma on partial flows. A partial flow from `g₀` is a positive lifetime `L` together
with `g, c, R` satisfying the flow conditions `Flow L g c R` and `g 0 = g₀`; it is below
another one when its lifetime is smaller and the metrics agree on its time domain `[0, L)`.
Every nonempty chain is bounded: its union (lifetime the supremum, data at time `t` taken from
a member whose domain contains `t`) is again a flow, because each flow condition is local in
time (`flow_of_local`). A maximal element is the required maximal flow.
-/

namespace Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

open Bundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]

/-- The time domain `[0, L)` of a flow with lifetime `L`. -/
def Dom (L : WithTop ℝ) : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}

theorem isOpen_coe_lt (L : WithTop ℝ) : IsOpen {s : ℝ | (s : WithTop ℝ) < L} := by
  induction L with
  | top => simp
  | coe r =>
    simp only [WithTop.coe_lt_coe]
    exact isOpen_Iio

variable (I M) in
/-- The classical Ricci flow conditions of the frozen statement, with lifetime `L`. -/
def Flow (L : WithTop ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) : Prop :=
  ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))

/-- The flow conditions are local in time: a family that agrees near each time of its domain
with some flow (the metric on that flow's whole domain, connection and curvature at that time)
is a flow. -/
theorem flow_of_local {L : WithTop ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
    {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
    {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
    (h : ∀ t ∈ Dom L, ∃ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E),
      Flow I M L' g' c' R' ∧ t ∈ Dom L' ∧ L' ≤ L ∧ (∀ s ∈ Dom L', g s = g' s) ∧
        c t = c' t ∧ R t = R' t) :
    Flow I M L g c R := by
  refine ⟨?_, ?_⟩
  · apply contMDiffOn_of_locally_contMDiffOn
    rintro ⟨t, x⟩ ⟨ht, -⟩
    obtain ⟨L', g', c', R', hF, ht', hle, hg, -, -⟩ := h t ht
    refine ⟨{p : ℝ × M | (p.1 : WithTop ℝ) < L'}, (isOpen_coe_lt L').preimage continuous_fst,
      ht'.2, ?_⟩
    refine (hF.1.mono ?_).congr ?_
    · rintro ⟨s, y⟩ ⟨⟨hs, -⟩, hs'⟩
      exact ⟨⟨hs.1, hs'⟩, trivial⟩
    · rintro ⟨s, y⟩ ⟨⟨hs, -⟩, hs'⟩
      simp only
      rw [hg s ⟨hs.1, hs'⟩]
  · intro t ht
    obtain ⟨L', g', c', R', hF, ht', hle, hg, hc, hR⟩ := h t ht
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF.2 t ht'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hc]; exact h1
    · rw [hc]; exact h2
    · rw [hg t ht', hc]; exact h3
    · intro X Y Z hX hY hZ x
      rw [hR, hc]
      exact h4 X Y Z hX hY hZ x
    · intro x v
      rw [hR]
      have h6 := (h5 x v).congr_of_mem (f₁ := fun s => (g s).inner x v v)
        (fun s hs => by simp only [hg s hs]) ht'
      refine h6.mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨{s : ℝ | (s : WithTop ℝ) < L'}, isOpen_coe_lt L', ht'.2, ?_⟩
      rintro s ⟨hs1, hs2⟩
      exact ⟨hs2.1, hs1⟩

/-- A partial flow from `g₀`. -/
structure FlowData (g₀ : RiemannianMetric (TangentSpace I : M → Type _)) where
  /-- The lifetime. -/
  L : WithTop ℝ
  /-- The metrics. -/
  g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)
  /-- The connections. -/
  c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)
  /-- The curvature tensors. -/
  R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E
  pos : 0 < L
  init : g 0 = g₀
  flow : Flow I M L g c R

/-- `a` is extended by `b`: a longer lifetime and the same metric on the domain of `a`. -/
def Ext {g₀ : RiemannianMetric (TangentSpace I : M → Type _)} (a b : FlowData g₀) : Prop :=
  a.L ≤ b.L ∧ ∀ t ∈ Dom a.L, b.g t = a.g t

theorem Ext.trans {g₀ : RiemannianMetric (TangentSpace I : M → Type _)} {a b d : FlowData g₀}
    (hab : Ext a b) (hbd : Ext b d) : Ext a d :=
  ⟨hab.1.trans hbd.1, fun t ht => (hbd.2 t ⟨ht.1, ht.2.trans_le hab.1⟩).trans (hab.2 t ht)⟩

/-- Every nonempty chain of partial flows has an upper bound: its union. -/
theorem chain_bound {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    (C : Set (FlowData g₀)) (hC : IsChain Ext C) (hne : C.Nonempty) :
    ∃ ub : FlowData g₀, ∀ a ∈ C, Ext a ub := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  have cons : ∀ p ∈ C, ∀ q ∈ C, ∀ s ∈ Dom p.L, s ∈ Dom q.L → p.g s = q.g s := by
    intro p hp q hq s hsp hsq
    by_cases hpq : p = q
    · rw [hpq]
    · rcases hC hp hq hpq with h | h
      · exact (h.2 s hsp).symm
      · exact h.2 s hsq
  have hLs : IsLUB (FlowData.L '' C) (sSup (FlowData.L '' C)) :=
    WithTop.isLUB_sSup' ⟨a₀.L, a₀, ha₀, rfl⟩
  let q : ℝ → FlowData g₀ := fun t =>
    if h : ∃ p ∈ C, t ∈ Dom p.L then Classical.choose h else a₀
  have hqC : ∀ t, q t ∈ C := by
    intro t
    simp only [q]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact ha₀
  have hqD : ∀ t, ∀ p ∈ C, t ∈ Dom p.L → t ∈ Dom (q t).L := by
    intro t p hp ht
    have h : ∃ p ∈ C, t ∈ Dom p.L := ⟨p, hp, ht⟩
    simp only [q, h, ↓reduceDIte]
    exact (Classical.choose_spec h).2
  have hle : ∀ p ∈ C, p.L ≤ sSup (FlowData.L '' C) := fun p hp => hLs.1 ⟨p, hp, rfl⟩
  have hagree : ∀ p ∈ C, ∀ s ∈ Dom p.L, (q s).g s = p.g s := fun p hp s hs =>
    cons (q s) (hqC s) p hp s (hqD s p hp hs) hs
  refine ⟨⟨sSup (FlowData.L '' C), fun t => (q t).g t, fun t => (q t).c t, fun t => (q t).R t,
    lt_of_lt_of_le a₀.pos (hle a₀ ha₀), (q 0).init, ?_⟩, ?_⟩
  · apply flow_of_local
    intro t ht
    obtain ⟨_, ⟨p, hp, rfl⟩, htp⟩ := (lt_isLUB_iff hLs).1 ht.2
    have htq := hqD t p hp ⟨ht.1, htp⟩
    exact ⟨(q t).L, (q t).g, (q t).c, (q t).R, (q t).flow, htq, hle _ (hqC t),
      fun s hs => hagree (q t) (hqC t) s hs, rfl, rfl⟩
  · intro a ha
    exact ⟨hle a ha, fun t ht => hagree a ha t ht⟩

/-- Maximalization of a classical flow, stated with `Flow`. -/
theorem exists_maximal_flow {g₀ : RiemannianMetric (TangentSpace I : M → Type _)}
    (h : ∃ (T : ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), 0 < T ∧ g 0 = g₀ ∧ Flow I M T g c R) :
    ∃ (L : WithTop ℝ) (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
      (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
      (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), 0 < L ∧ g 0 = g₀ ∧ Flow I M L g c R ∧
      (∀ (L' : WithTop ℝ) (g' : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
        (c' : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
        (R' : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E), L < L' → Flow I M L' g' c' R' →
        (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, g' t = g t) → False) := by
  obtain ⟨T, g, c, R, hT, hg, hF⟩ := h
  have : Nonempty (FlowData g₀) := ⟨⟨T, g, c, R, WithTop.coe_pos.2 hT, hg, hF⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun a b : FlowData g₀ => Ext a b)
    (fun C hC hne => chain_bound C hC hne) (fun hab hbd => Ext.trans hab hbd)
  refine ⟨m.L, m.g, m.c, m.R, m.pos, m.init, m.flow, ?_⟩
  intro L' g' c' R' hlt hF' hagree
  have h0 : (0 : ℝ) ∈ Dom m.L := ⟨le_rfl, by simpa using m.pos⟩
  let a : FlowData g₀ := ⟨L', g', c', R', m.pos.trans hlt, (hagree 0 h0).trans m.init, hF'⟩
  exact absurd (hm a ⟨hlt.le, hagree⟩).1 (not_le.2 hlt)

end

end Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

theorem Submission.SphereFlow.Ricci.maximalize_classical_flow : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M], (fun (flow : WithTop ℝ → (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)) → (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)) → (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) → Prop) => ∀ g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _), (∃ (T : ℝ) (g : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), 0 < T ∧ g 0 = g₀ ∧ flow T g c R) → ∃ (L : WithTop ℝ) (g : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), 0 < L ∧ g 0 = g₀ ∧ flow L g c R ∧ (∀ (L' : WithTop ℝ) (g' : (ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))) (c' : (ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))) (R' : (ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)), L < L' → flow L' g' c' R' → (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, g' t = g t) → False)) (fun L g c R => ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun p : ℝ × M => @Bundle.TotalSpace.mk' M (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Set.prod ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) Set.univ) ∧ (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t) ∧ (∀ X Y Z : (x : M) → TangentSpace I x, ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞) (fun x => Bundle.TotalSpace.mk' E x (Z x)) → ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧ (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v) (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < L}) t))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ _ g₀ h
  exact Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow.exists_maximal_flow h
