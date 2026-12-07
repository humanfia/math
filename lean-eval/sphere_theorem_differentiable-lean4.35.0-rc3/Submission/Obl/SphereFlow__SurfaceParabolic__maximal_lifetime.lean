import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow

/-!
# Maximal lifetime for the scalar surface equation

Overlap uniqueness allows us to glue every positive-lifetime solution at once.
The supremum of their lifetimes is positive and the glued function locally agrees
with a solution on its whole spatial slice. Continuity, smoothness, and the scalar
equation therefore hold up to the supremum.
-/

namespace Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

open scoped Topology

/-- A predicate closed under local agreement in time has a greatest positive
lifetime, provided it has one solution and solutions agree on overlaps. -/
theorem maximal_of_local {M : Type*}
    (P : WithTop ℝ → (ℝ → M → ℝ) → Prop)
    (hlocal : ∀ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T →
      (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
        ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ),
          P S v ∧ (t : WithTop ℝ) < S ∧
            ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < S → w s = v s) → P T w)
    (hex : ∃ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T ∧ P T w)
    (huniq : ∀ (T₁ T₂ : WithTop ℝ) (w₁ w₂ : ℝ → M → ℝ),
      0 < T₁ → 0 < T₂ → P T₁ w₁ → P T₂ w₂ →
      ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ →
        ∀ x : M, w₁ t x = w₂ t x) :
    ∃ (T : WithTop ℝ) (w : ℝ → M → ℝ),
      0 < T ∧ P T w ∧
        ∀ (S : WithTop ℝ) (v : ℝ → M → ℝ), T < S → P S v → False := by
  classical
  obtain ⟨T₀, w₀, hT₀, hw₀⟩ := hex
  let A := {p : WithTop ℝ × (ℝ → M → ℝ) // 0 < p.1 ∧ P p.1 p.2}
  let a₀ : A := ⟨⟨T₀, w₀⟩, hT₀, hw₀⟩
  let lifetimes : Set (WithTop ℝ) := Set.range (fun a : A => a.1.1)
  let T : WithTop ℝ := sSup lifetimes
  have hsup : IsLUB lifetimes T := WithTop.isLUB_sSup' ⟨T₀, a₀, rfl⟩
  have hle (a : A) : a.1.1 ≤ T := hsup.1 ⟨a, rfl⟩
  have hT : 0 < T := hT₀.trans_le (hle a₀)
  let q : ℝ → A := fun t =>
    if h : ∃ a : A, (t : WithTop ℝ) < a.1.1 then h.choose else a₀
  have hq (t : ℝ) (a : A) (ht : (t : WithTop ℝ) < a.1.1) :
      (t : WithTop ℝ) < (q t).1.1 := by
    have h : ∃ a : A, (t : WithTop ℝ) < a.1.1 := ⟨a, ht⟩
    simpa only [q, dite_eq_left h] using h.choose_spec
  let w : ℝ → M → ℝ := fun t => (q t).1.2 t
  have hagree (a : A) (t : ℝ) (ht : 0 ≤ t) (htA : (t : WithTop ℝ) < a.1.1) :
      w t = a.1.2 t := by
    funext x
    exact huniq (q t).1.1 a.1.1 (q t).1.2 a.1.2
      (q t).2.1 a.2.1 (q t).2.2 a.2.2 t ht (hq t a htA) htA x
  refine ⟨T, w, hT, hlocal T w hT ?_, ?_⟩
  · intro t ht htT
    obtain ⟨S, ⟨a, rfl⟩, htS⟩ := (lt_isLUB_iff hsup).1 htT
    exact ⟨a.1.1, a.1.2, a.2.2, htS, hagree a⟩
  · intro S v hTS hv
    let a : A := ⟨⟨S, v⟩, hT.trans hTS, hv⟩
    exact (not_lt_of_ge (hle a)) hTS

section ScalarEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]

/-- The exact scalar solution conditions, including the initial profile. -/
def Solution (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ) (phi : M → ℝ) (T : WithTop ℝ) (w : ℝ → M → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧
  ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p : ℝ × M => w p.1 p.2)
      {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧
  (∀ x : M, w 0 x = phi x) ∧
  (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T →
    ∀ (X Y : (x : M) → TangentSpace I x),
      ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' E x (X x)) →
      ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) →
      ∀ x : M, g₀.inner x (X x) (X x) = (1 : ℝ) →
        g₀.inner x (Y x) (Y x) = (1 : ℝ) →
        g₀.inner x (X x) (Y x) = (0 : ℝ) →
        HasDerivAt (fun s : ℝ => w s x)
          (k + Real.exp (-2 * w t x) *
            (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) -
                mvfderiv I (w t) x (cov X x (X x))) +
              (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) -
                mvfderiv I (w t) x (cov Y x (Y x)))) -
              g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)

/-- All solution conditions pass to a function agreeing with solutions on local
half-open time intervals. At positive times this gives a full neighborhood. -/
theorem solution_of_local
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (k : ℝ) (phi : M → ℝ) (T : WithTop ℝ) (w : ℝ → M → ℝ) (hT : 0 < T)
    (h : ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T →
      ∃ (S : WithTop ℝ) (v : ℝ → M → ℝ),
        Solution g₀ cov k phi S v ∧ (t : WithTop ℝ) < S ∧
          ∀ s : ℝ, 0 ≤ s → (s : WithTop ℝ) < S → w s = v s) :
    Solution g₀ cov k phi T w := by
  have hopen := Submission.Obl.SphereFlow__Ricci__maximalize_classical_flow.isOpen_coe_lt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply continuousOn_of_locally_continuousOn
    rintro ⟨t, x⟩ ⟨ht, htT⟩
    obtain ⟨S, v, hv, htS, heq⟩ := h t ht htT
    refine ⟨{p : ℝ × M | (p.1 : WithTop ℝ) < S},
      (hopen S).preimage continuous_fst, htS, ?_⟩
    refine (hv.1.mono ?_).congr ?_
    · rintro ⟨s, y⟩ ⟨hs, hsS⟩
      exact ⟨hs.1, hsS⟩
    · rintro ⟨s, y⟩ ⟨hs, hsS⟩
      exact congrFun (heq s hs.1 hsS) y
  · apply contMDiffOn_of_locally_contMDiffOn
    rintro ⟨t, x⟩ ⟨ht, htT⟩
    obtain ⟨S, v, hv, htS, heq⟩ := h t ht.le htT
    refine ⟨{p : ℝ × M | (p.1 : WithTop ℝ) < S},
      (hopen S).preimage continuous_fst, htS, ?_⟩
    refine (hv.2.1.mono ?_).congr ?_
    · rintro ⟨s, y⟩ ⟨hs, hsS⟩
      exact ⟨hs.1, hsS⟩
    · rintro ⟨s, y⟩ ⟨hs, hsS⟩
      exact congrFun (heq s hs.1.le hsS) y
  · obtain ⟨S, v, hv, h0S, heq⟩ := h 0 le_rfl (by simpa using hT)
    intro x
    exact (congrFun (heq 0 le_rfl h0S) x).trans (hv.2.2.1 x)
  · intro t ht htT X Y hX hY x hXX hYY hXY
    obtain ⟨S, v, hv, htS, heq⟩ := h t ht.le htT
    have htime : (fun s : ℝ => w s x) =ᶠ[𝓝 t] (fun s : ℝ => v s x) := by
      filter_upwards [Ioi_mem_nhds ht, (hopen S).mem_nhds htS] with s hs hsS
      exact congrFun (heq s hs.le hsS) x
    have hd := (hv.2.2.2 t ht htS X Y hX hY x hXX hYY hXY).congr_of_eventuallyEq htime
    simpa only [heq t ht.le htS] using hd

end ScalarEquation

end Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime

theorem Submission.SphereFlow.SurfaceParabolic.maximal_lifetime : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (k : ℝ) (phi : M → ℝ), (fun (P : WithTop ℝ → (ℝ → M → ℝ) → Prop) => (∃ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T ∧ P T w) → (∀ (T₁ T₂ : WithTop ℝ) (w₁ w₂ : ℝ → M → ℝ), 0 < T₁ → 0 < T₂ → P T₁ w₁ → P T₂ w₂ → ∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T₁ → (t : WithTop ℝ) < T₂ → ∀ x : M, w₁ t x = w₂ t x) → ∃ (T : WithTop ℝ) (w : ℝ → M → ℝ), 0 < T ∧ P T w ∧ (∀ (S : WithTop ℝ) (v : ℝ → M → ℝ), T < S → P S v → False)) (fun (T : WithTop ℝ) (w : ℝ → M → ℝ) => ContinuousOn (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I) (modelWithCornersSelf ℝ ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × M => w p.1 p.2) {p : ℝ × M | 0 < p.1 ∧ (p.1 : WithTop ℝ) < T} ∧ (∀ x : M, w 0 x = phi x) ∧ (∀ t : ℝ, 0 < t → (t : WithTop ℝ) < T → ∀ (X Y : (x : M) → TangentSpace I x), ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I (ModelWithCorners.tangent I) ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : M => Bundle.TotalSpace.mk' E x (Y x)) → ∀ (x : M), g₀.inner x (X x) (X x) = (1 : ℝ) → g₀.inner x (Y x) (Y x) = (1 : ℝ) → g₀.inner x (X x) (Y x) = (0 : ℝ) → HasDerivAt (fun s : ℝ => w s x) (k + Real.exp (-2 * w t x) * (((mvfderiv I (fun y : M => mvfderiv I (w t) y (X y)) x (X x) - mvfderiv I (w t) x (cov X x (X x))) + (mvfderiv I (fun y : M => mvfderiv I (w t) y (Y y)) x (Y x) - mvfderiv I (w t) x (cov Y x (Y x)))) - g₀.inner x (LeanEval.Geometry.SphereTheorem.curv cov X Y Y x) (X x))) t)) := by
  intro E _ _ _ _ H _ I M _ _ _ g₀ cov k phi hex huniq
  exact Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime.maximal_of_local
    (Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime.Solution g₀ cov k phi)
    (Submission.Obl.SphereFlow__SurfaceParabolic__maximal_lifetime.solution_of_local g₀ cov k phi)
    hex huniq
