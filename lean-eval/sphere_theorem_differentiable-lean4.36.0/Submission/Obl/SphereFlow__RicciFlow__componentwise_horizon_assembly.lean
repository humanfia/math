import Submission.Obl.SphereFlow__RicciFlow__componentwise_horizon_assembly.Smooth
set_option linter.unusedVariables false

/-!
# Finite-horizon flows on finitely many open components

Use the connected oracle on each compact component and choose its least horizon.
The metric is glued pointwise. At time zero the connection is the given one;
curvature locality identifies it with the restricted component connections.
-/

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__RicciFlow__componentwise_horizon_assembly

open Submission.Obl.SphereFlow__connected_rounding_assembly

theorem _root_.Submission.SphereFlow.RicciFlow.componentwise_horizon_assembly : ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [I.Boundaryless] [T2Space M] [CompactSpace M], (fun (conclusion : ∀ (N : Type _) [TopologicalSpace N] [ChartedSpace H N] [IsManifold I (⊤ : ℕ∞) N] [T2Space N] [CompactSpace N], Prop) => (∀ (s : Set M) [ChartedSpace H s] [IsManifold I (⊤ : ℕ∞) s] [CompactSpace s] [ConnectedSpace s], conclusion s) → conclusion M) (fun N _ _ _ _ _ => ∀ (g₀ : Bundle.RiemannianMetric (TangentSpace I : N → Type _)), ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g₀.inner x)) → ∀ cov₀ : CovariantDerivative I E (TangentSpace I : N → Type _), cov₀.ContMDiffCovariantDerivative (⊤ : ℕ∞) → cov₀.torsion = 0 → @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I N _ _ _ (Bundle.RiemannianBundle.mk g₀) cov₀ → ∀ L : ℝ, 0 < L → ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ ∃ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : N → Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : N → Type _)), g 0 = g₀ ∧ D 0 = cov₀ ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I N _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x : N) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × N => (g p.1).inner p.2 (X p.2) (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : N) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : N) → TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : N, (∀ i j, (g t).inner x (e i x) (e j x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑ i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 : ℝ) T) t) ∧ (T < L → (∀ K : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) T, ∃ x : N, ∃ X Y : (x : N) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (X x)) ∧ ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : N => Bundle.TotalSpace.mk' E x (Y x)) ∧ (g t).inner x (X x) (X x) = 1 ∧ (g t).inner x (Y x) (Y x) = 1 ∧ (g t).inner x (X x) (Y x) = 0 ∧ K < |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) X Y Y x) (X x)|))) := by
  intro E _ _ _ _ H _ I M _ _ _ _ _ _ hflow g₀ hg₀ cov₀ hc₀ ht₀ hm₀ L hL
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · let := hM
    refine ⟨L, hL, le_rfl, fun _ ↦ g₀, fun _ ↦ cov₀, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact ⟨ht₀, hm₀⟩
    · intro X Y hX hY p hp
      exact isEmptyElim p.2
    · intro t ht X Y hX hY e he x
      exact isEmptyElim x
    · intro h
      exact (lt_irrefl L h).elim
  let := hM
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let (c : ConnectedComponents M) : CompactSpace (componentOpen c) := componentOpen_compact c
  let (c : ConnectedComponents M) : ConnectedSpace (componentOpen c) := componentOpen_connected c
  have hcomp (c : ConnectedComponents M) :
      ∃ T : ℝ, 0 < T ∧ T ≤ L ∧ ∃ (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : (componentOpen c) →
        Type _)) (D : ℝ → CovariantDerivative I E (TangentSpace I : (componentOpen c) → Type _)), g 0 =
        (restrictMetric (componentOpen c) g₀) ∧ D 0 = (restrictCov (componentOpen c) cov₀) ∧ (∀ t ∈
        Set.Ico (0 : ℝ) T, (D t).torsion = 0 ∧ @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _
        H _ I (componentOpen c) _ _ _ (Bundle.RiemannianBundle.mk (g t)) (D t)) ∧ (∀ X Y : (x :
        (componentOpen c)) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c)
        => Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c)
        => Bundle.TotalSpace.mk' E x (Y x)) → ContMDiffOn ((modelWithCornersSelf ℝ ℝ).prod I)
        (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) (fun p : ℝ × (componentOpen c) => (g p.1).inner p.2 (X p.2)
        (Y p.2)) (Set.Ico (0 : ℝ) T ×ˢ Set.univ)) ∧ (∀ t ∈ Set.Ico (0 : ℝ) T, ∀ X Y : (x : (componentOpen
        c)) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c) =>
        Bundle.TotalSpace.mk' E x (X x)) → ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c) =>
        Bundle.TotalSpace.mk' E x (Y x)) → ∀ e : Fin (Module.finrank ℝ E) → (x : (componentOpen c)) →
        TangentSpace I x, (∀ i, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c) =>
        Bundle.TotalSpace.mk' E x (e i x))) → ∀ x : (componentOpen c), (∀ i j, (g t).inner x (e i x) (e j
        x) = if i = j then 1 else 0) → HasDerivWithinAt (fun s : ℝ => (g s).inner x (X x) (Y x)) (-2 * ∑
        i, (g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) (Set.Ico (0 :
        ℝ) T) t) ∧ (T < L → (∀ K : ℝ, ∃ t ∈ Set.Ico (0 : ℝ) T, ∃ x : (componentOpen c), ∃ X Y : (x :
        (componentOpen c)) → TangentSpace I x, ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c)
        => Bundle.TotalSpace.mk' E x (X x)) ∧ ContMDiff I I.tangent (⊤ : ℕ∞) (fun x : (componentOpen c)
        => Bundle.TotalSpace.mk' E x (Y x)) ∧ (g t).inner x (X x) (X x) = 1 ∧ (g t).inner x (Y x) (Y x) =
        1 ∧ (g t).inner x (X x) (Y x) = 0 ∧ K < |(g t).inner x (LeanEval.Geometry.SphereTheorem.curv (D
        t) X Y Y x) (X x)|)) := by
    let U := componentOpen c
    let g := restrictMetric U g₀
    let d := restrictCov U cov₀
    have hg := restrictMetric_smooth U (componentOpen_closed c) g₀ hg₀
    have hdt := restrictCov_torsion U cov₀ ht₀
    have hdm := restrictCov_compatible U (componentOpen_closed c) g₀ hg₀ cov₀ hm₀
    have hdc := Submission.SphereFlow.connection_regularity g hg d hdt hdm
    exact @hflow (U : Set M) (inferInstanceAs (ChartedSpace H U))
      (inferInstanceAs (IsManifold I ∞ U)) (inferInstanceAs (CompactSpace U))
      (inferInstanceAs (ConnectedSpace U)) g hg d hdc hdt hdm L hL
  choose τ hτ hτL G C hG₀ hC₀ hgeom hpair hevolve hblow using hcomp
  -- Compactness and local connectedness make the set of components finite.
  obtain ⟨c₀, _, hmin⟩ := Set.exists_min_image (univ : Set (ConnectedComponents M)) τ
    Set.finite_univ Set.univ_nonempty
  let T := τ c₀
  have hTC (c : ConnectedComponents M) : T ≤ τ c := hmin c (mem_univ c)
  have htime {t : ℝ} (ht : t ∈ Ico 0 T) (c : ConnectedComponents M) :
      t ∈ Ico 0 (τ c) := ⟨ht.1, ht.2.trans_le (hTC c)⟩
  let g : ℝ → RiemannianMetric (TangentSpace I : M → Type _) :=
    fun t ↦ glueMetric (fun c ↦ G c t)
  -- Preserve the connection representative on all fields at time zero.
  let D : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _) :=
    fun t ↦ if t = 0 then cov₀ else glueCov (fun c ↦ C c t)
  have hgzero : g 0 = g₀ := by
    apply metric_ext
    funext x
    change (G (ConnectedComponents.mk x) 0).inner (componentPoint x) = g₀.inner x
    rw [hG₀]
    rfl
  have hDzero : D 0 = cov₀ := by simp [D]
  have hinner (t : ℝ) (c : ConnectedComponents M) (x : componentOpen c) :
      (g t).inner x.val = (G c t).inner x := glueMetric_inner (fun c ↦ G c t) c x
  have hvalue (t : ℝ) (c : ConnectedComponents M) (x : componentOpen c) (v w : E) :
      (g t).inner x.val v w = (G c t).inner x v w :=
    congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B v w) (hinner t c x)
  have hcurv (t : ℝ) (c : ConnectedComponents M)
      (X Y Z : (x : M) → TangentSpace I x)
      (hX : ContMDiff I I.tangent ∞ (T% X))
      (hY : ContMDiff I I.tangent ∞ (T% Y))
      (hZ : ContMDiff I I.tangent ∞ (T% Z)) (x : componentOpen c) :
      LeanEval.Geometry.SphereTheorem.curv (D t) X Y Z x.val =
        LeanEval.Geometry.SphereTheorem.curv (C c t)
          (fun y ↦ X y.val) (fun y ↦ Y y.val) (fun y ↦ Z y.val) x := by
    by_cases ht : t = 0
    · subst t
      rw [hDzero, hC₀]
      exact (restrictCov_curv (componentOpen c) cov₀ hc₀ X Y Z hX hY hZ x).symm
    · simpa only [D, ite_eq_right ht] using
        glueCov_curv (fun c ↦ C c t) c X Y Z x
          ((hX x.val).mdifferentiableAt (by simp))
          ((hY x.val).mdifferentiableAt (by simp))
  have hGs (t : ℝ) (ht : t ∈ Ico 0 T) (c : ConnectedComponents M) :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x ((G c t).inner x)) := by
    apply Submission.SphereFlow.metric_regularity
    intro X Y hX hY
    apply contMDiffOn_univ.mp
    exact (hpair c X Y hX hY).comp
      (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun x _ ↦ ⟨htime ht c, mem_univ x⟩)
  refine ⟨T, hτ c₀, hτL c₀, g, D, hgzero, hDzero, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases hz : t = 0
    · subst t
      rw [hDzero, hgzero]
      exact ⟨ht₀, hm₀⟩
    · change (if t = 0 then cov₀ else glueCov (fun c ↦ C c t)).torsion = 0 ∧ _
      simp only [D, ite_eq_right hz]
      exact ⟨glueCov_torsion (fun c ↦ C c t) (fun c ↦ (hgeom c t (htime ht c)).1),
        glueCov_compatible (fun c ↦ G c t) (fun c ↦ C c t) (hGs t ht)
          (fun c ↦ (hgeom c t (htime ht c)).2)⟩
  · intro X Y hX hY
    apply contMDiffOn_of_components
    intro c
    have hXc : ContMDiff I I.tangent ∞
        (fun y : componentOpen c ↦ TotalSpace.mk' E (E := TangentSpace I) y (X y.val)) :=
      fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) X y).mpr (hX y.val)
    have hYc : ContMDiff I I.tangent ∞
        (fun y : componentOpen c ↦ TotalSpace.mk' E (E := TangentSpace I) y (Y y.val)) :=
      fun y ↦ (contMDiffAt_restrict_iff (componentOpen c) Y y).mpr (hY y.val)
    have hh := (hpair c (fun y ↦ X y.val) (fun y ↦ Y y.val) hXc hYc).mono
      (show Ico 0 T ×ˢ (univ : Set (componentOpen c)) ⊆ Ico 0 (τ c) ×ˢ univ from
        fun p hp ↦ ⟨htime hp.1 c, hp.2⟩)
    have hp : (fun p : ℝ × componentOpen c ↦
        (g p.1).inner p.2.val (X p.2.val) (Y p.2.val)) =
        (fun p ↦ (G c p.1).inner p.2 (X p.2.val) (Y p.2.val)) := by
      funext p
      exact congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ ↦ B (X p.2.val) (Y p.2.val))
        (hinner p.1 c p.2)
    rw [hp]
    exact hh
  · intro t ht X Y hX hY e he x heorth
    let c := ConnectedComponents.mk x
    let y := componentPoint x
    have hXc : ContMDiff I I.tangent ∞
        (fun z : componentOpen c ↦ TotalSpace.mk' E (E := TangentSpace I) z (X z.val)) :=
      fun z ↦ (contMDiffAt_restrict_iff (componentOpen c) X z).mpr (hX z.val)
    have hYc : ContMDiff I I.tangent ∞
        (fun z : componentOpen c ↦ TotalSpace.mk' E (E := TangentSpace I) z (Y z.val)) :=
      fun z ↦ (contMDiffAt_restrict_iff (componentOpen c) Y z).mpr (hY z.val)
    have hec (i) : ContMDiff I I.tangent ∞
        (fun z : componentOpen c ↦ TotalSpace.mk' E (E := TangentSpace I) z (e i z.val)) :=
      fun z ↦ (contMDiffAt_restrict_iff (componentOpen c) (e i) z).mpr (he i z.val)
    have horth : ∀ i j, (G c t).inner y (e i x) (e j x) = if i = j then 1 else 0 :=
      heorth
    have hh := hevolve c t (htime ht c) (fun z ↦ X z.val) (fun z ↦ Y z.val)
      hXc hYc (fun i z ↦ e i z.val) hec y horth
    have hsum : (∑ i, (g t).inner x
        (LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x) (e i x)) =
        ∑ i, (G c t).inner y
          (LeanEval.Geometry.SphereTheorem.curv (C c t)
            (fun z ↦ e i z.val) (fun z ↦ X z.val) (fun z ↦ Y z.val) y) (e i x) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show LeanEval.Geometry.SphereTheorem.curv (D t) (e i) X Y x = _ from
        hcurv t c (e i) X Y (he i) hX hY y]
      rfl
    rw [hsum]
    exact hh.mono (fun s hs ↦ htime hs c)
  · intro hTL K
    obtain ⟨t, ht, x, X, Y, hX, hY, hXX, hYY, hXY, hK⟩ := hblow c₀ hTL K
    let X' := extendField (componentOpen c₀) X
    let Y' := extendField (componentOpen c₀) Y
    have hX' := contMDiff_extendField (componentOpen c₀) (componentOpen_closed c₀) X hX
    have hY' := contMDiff_extendField (componentOpen c₀) (componentOpen_closed c₀) Y hY
    refine ⟨t, ht, x.val, X', Y', hX', hY', ?_, ?_, ?_, ?_⟩
    · simp only [X', extendField_val]
      exact (hvalue t c₀ x (X x) (X x)).trans hXX
    · simp only [Y', extendField_val]
      exact (hvalue t c₀ x (Y x) (Y x)).trans hYY
    · simp only [X', Y', extendField_val]
      exact (hvalue t c₀ x (X x) (Y x)).trans hXY
    · have hc := hcurv t c₀ X' Y' Y' hX' hY' hY' x
      simp only [X', Y', extendField_val] at hc
      have hs := (congrArg₂ (fun v w : E ↦ (g t).inner x.val v w) hc
        (show X' x.val = X x from extendField_val (componentOpen c₀) X x)).trans
        (hvalue t c₀ x (LeanEval.Geometry.SphereTheorem.curv (C c₀ t) X Y Y x) (X x))
      exact lt_of_lt_of_eq hK (congrArg abs hs.symm)

end Submission.Obl.SphereFlow__RicciFlow__componentwise_horizon_assembly
