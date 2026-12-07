-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/InwardPushComposition.lean, DifferentialGeometry/Topology/PiecewiseLinear/InwardPushStages.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.TaperedInwardPush

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/InwardPushComposition.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Continuity

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]

theorem IsPLOn.continuousOn {f : M → N} {s : Set M} (hf : IsPLOn n m f s) : ContinuousOn f s :=
  fun x hx => (hf x hx).continuousWithinAt

end Continuity

section Composition

variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [MetricSpace M₂]

theorem exists_isPLOn_injOn_leftInvOn_dist_lt_of_comp {K : Set M₁} {h : M₁ → M₂}
    {ψ₁ ψ₂ ψ : M₁ → ℝ} {p₁ q₁ p₂ q₂ : M₁ → M₁} {W₁ W₂ : Set M₁} (hW₁ : IsOpen W₁)
    (hW₁K : W₁ ⊆ interior K) (hp₁W : MapsTo p₁ K W₁) (hp₁ : IsPLOn n n p₁ K)
    (hp₁inj : InjOn p₁ K) (hq₁ : IsPLOn n n q₁ W₁) (hq₁K : MapsTo q₁ W₁ K)
    (hinv₁ : LeftInvOn q₁ p₁ K) (hd₁ : ∀ x ∈ K, dist (h (p₁ x)) (h x) < ψ₁ x)
    (hW₂ : IsOpen W₂) (hW₂K : W₂ ⊆ interior K) (hp₂W : MapsTo p₂ K W₂)
    (hp₂ : IsPLOn n n p₂ K) (hp₂inj : InjOn p₂ K) (hq₂ : IsPLOn n n q₂ W₂)
    (hinv₂ : LeftInvOn q₂ p₂ K)
    (hd₂ : ∀ x ∈ K, dist (h (p₂ x)) (h x) < ψ₂ x)
    (hψ : ∀ x ∈ K, ψ₁ x + ψ₂ (p₁ x) ≤ ψ x) :
    ∃ W : Set M₁, IsOpen W ∧ W ⊆ interior K ∧ MapsTo (p₂ ∘ p₁) K W ∧
      IsPLOn n n (p₂ ∘ p₁) K ∧ InjOn (p₂ ∘ p₁) K ∧ IsPLOn n n (q₁ ∘ q₂) W ∧
      MapsTo (q₁ ∘ q₂) W K ∧ LeftInvOn (q₁ ∘ q₂) (p₂ ∘ p₁) K ∧
      ∀ x ∈ K, dist (h ((p₂ ∘ p₁) x)) (h x) < ψ x := by
  have hp₁int : MapsTo p₁ K (interior K) := fun x hx => hW₁K (hp₁W hx)
  have hp₁K : MapsTo p₁ K K := fun x hx => interior_subset (hp₁int hx)
  have hWopen : IsOpen (W₂ ∩ q₂ ⁻¹' W₁) := hq₂.continuousOn.isOpen_inter_preimage hW₂ hW₁
  have hWmap : MapsTo q₂ (W₂ ∩ q₂ ⁻¹' W₁) W₁ := fun _ hx => hx.2
  refine ⟨W₂ ∩ q₂ ⁻¹' W₁, hWopen, inter_subset_left.trans hW₂K, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hp₂W (hp₁K hx), ?_⟩
    change q₂ (p₂ (p₁ x)) ∈ W₁
    rw [hinv₂ (hp₁K hx)]
    exact hp₁W hx
  · exact (hp₂.mono_of_isOpen isOpen_interior interior_subset).comp_of_isOpen isOpen_interior
      hp₁ hp₁int
  · exact hp₂inj.comp hp₁inj hp₁K
  · exact hq₁.comp_of_isOpen hW₁
      (hq₂.mono_of_isOpen hWopen inter_subset_left) hWmap
  · exact hq₁K.comp hWmap
  · intro x hx
    change q₁ (q₂ (p₂ (p₁ x))) = x
    rw [hinv₂ (hp₁K hx)]
    exact hinv₁ hx
  · intro x hx
    have hstep : dist (h (p₂ (p₁ x))) (h (p₁ x)) < ψ₂ (p₁ x) := hd₂ (p₁ x) (hp₁K hx)
    have hbase : dist (h (p₁ x)) (h x) < ψ₁ x := hd₁ x hx
    have htri : dist (h (p₂ (p₁ x))) (h x) ≤
        dist (h (p₂ (p₁ x))) (h (p₁ x)) + dist (h (p₁ x)) (h x) := dist_triangle _ _ _
    have hsum := hψ x hx
    change dist (h (p₂ (p₁ x))) (h x) < ψ x
    linarith

end Composition

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/InwardPushComposition.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/InwardPushStages.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Composition

variable {n m p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]

theorem IsPLWithinAt.comp {f : M → N} {g : N → P} {s : Set M} {t : Set N} {x : M}
    (hg : IsPLWithinAt m p g t (f x)) (hf : IsPLWithinAt n m f s x) (hst : MapsTo f s t) :
    IsPLWithinAt n p (g ∘ f) s x := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  let e' := chartAt (EuclideanSpace ℝ (Fin m)) (f x)
  let e'' := chartAt (EuclideanSpace ℝ (Fin p)) (g (f x))
  have hx : x ∈ e.source := mem_chart_source _ _
  have hfx : f x ∈ e'.source := mem_chart_source _ _
  have hpre : f ⁻¹' e'.source ∈ 𝓝[s] x :=
    hf.continuousWithinAt.preimage_mem_nhdsWithin (e'.open_source.mem_nhds hfx)
  refine (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_inter' hpre).mp ?_
  have hsub : s ∩ f ⁻¹' e'.source ⊆ s := inter_subset_left
  have hnb : s ∩ f ⁻¹' e'.source ∈ 𝓝[s] x := Filter.inter_mem self_mem_nhdsWithin hpre
  have hf' : IsPLWithinAt n m f (s ∩ f ⁻¹' e'.source) x := hf.mono_of_mem_nhdsWithin hsub hnb
  refine ⟨hg.continuousWithinAt.comp hf'.continuousWithinAt (hst.mono_left hsub), ?_⟩
  have hgcoord : IsPiecewiseAffineWithinAt (e'' ∘ g ∘ e'.symm) (e'.symm ⁻¹' t) (e' (f x)) :=
    hg.prop
  have hpoint : (e' ∘ f ∘ e.symm) (e x) = e' (f x) := by
    change e' (f (e.symm (e x))) = e' (f x)
    rw [e.left_inv hx]
  rw [← hpoint] at hgcoord
  have hcomp := hgcoord.comp hf'.prop
  have hset : e.symm ⁻¹' (s ∩ f ⁻¹' e'.source) ∩
      (e' ∘ f ∘ e.symm) ⁻¹' (e'.symm ⁻¹' t) = e.symm ⁻¹' (s ∩ f ⁻¹' e'.source) := by
    refine inter_eq_left.mpr fun z hz => ?_
    change e'.symm (e' (f (e.symm z))) ∈ t
    rw [e'.left_inv hz.2]
    exact hst hz.1
  rw [hset] at hcomp
  refine piecewiseAffineProperty_localInvariantProp.congr_nhdsWithin ?_ ?_ hcomp
  · filter_upwards [self_mem_nhdsWithin] with z hz
    change e'' (g (e'.symm (e' (f (e.symm z))))) = e'' (g (f (e.symm z)))
    rw [e'.left_inv hz.2]
  · change e'' (g (e'.symm (e' (f (e.symm (e x)))))) = e'' (g (f (e.symm (e x))))
    rw [e.left_inv hx, e'.left_inv hfx]

theorem IsPLOn.comp_of_mapsTo {f : M → N} {g : N → P} {s : Set M} {t : Set N}
    (hg : IsPLOn m p g t) (hf : IsPLOn n m f s) (hst : MapsTo f s t) : IsPLOn n p (g ∘ f) s :=
  fun x hx => IsPLWithinAt.comp (hg (f x) (hst hx)) (hf x hx) hst

end Composition

section Glue

variable {X Y : Type*}

theorem exists_forall_eqOn_of_forall_le {A : ℕ → Set X} (F : ℕ → X → Y)
    (hF : ∀ i j, i ≤ j → EqOn (F j) (F i) (A i)) : ∃ G : X → Y, ∀ i, EqOn G (F i) (A i) := by
  classical
  refine ⟨fun x => if hx : ∃ i, x ∈ A i then F (Nat.find hx) x else F 0 x, fun i x hx => ?_⟩
  have hex : ∃ j, x ∈ A j := ⟨i, hx⟩
  simp only [dite_eq_left hex]
  exact (hF (Nat.find hex) i (Nat.find_min' hex hx) (Nat.find_spec hex)).symm

end Glue

section Stages

variable {n : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁] [MetricSpace M₂]

theorem exists_isPLOn_injOn_leftInvOn_dist_lt_of_stages {K : Set M₁} {h : M₁ → M₂}
    {ψ : M₁ → ℝ} {N G : ℕ → Set M₁} {P Q : ℕ → M₁ → M₁} {p q : M₁ → M₁}
    (hNmono : Monotone N) (hNK : ∀ i, N i ⊆ K) (hNcover : ∀ x ∈ K, ∃ i, x ∈ N i)
    (hNnhds : ∀ i, ∀ x ∈ N i, N (i + 1) ∈ 𝓝[K] x) (hGopen : ∀ i, IsOpen (G i))
    (hGint : ∀ i, G i ⊆ interior K) (hPG : ∀ i, MapsTo (P i) (N i) (G i))
    (hPpl : ∀ i, IsPLOn n n (P i) K) (hPinj : ∀ i, InjOn (P i) K)
    (hQpl : ∀ i, IsPLOn n n (Q i) (G i)) (hQK : ∀ i, MapsTo (Q i) (G i) K)
    (hQP : ∀ i, LeftInvOn (Q i) (P i) K)
    (hdist : ∀ i, ∀ x ∈ N i, dist (h (P i x)) (h x) < ψ x)
    (hp : ∀ i, EqOn p (P i) (N i)) (hq : ∀ i, EqOn q (Q i) (G i)) :
    ∃ W : Set M₁, IsOpen W ∧ W ⊆ interior K ∧ MapsTo p K W ∧
      IsPLOn n n p K ∧ InjOn p K ∧ IsPLOn n n q W ∧ MapsTo q W K ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < ψ x := by
  refine ⟨⋃ i, G i, isOpen_iUnion hGopen, iUnion_subset hGint, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hNcover x hx
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [hp i hi]
    exact hPG i hi
  · intro x hx
    obtain ⟨i, hi⟩ := hNcover x hx
    have hmem : x ∈ N (i + 1) := hNmono (Nat.le_succ i) hi
    have hnb : N (i + 1) ∈ 𝓝[K] x := hNnhds i x hi
    have hbase : IsPLWithinAt n n (P (i + 1)) (N (i + 1)) x :=
      IsPLWithinAt.mono_of_mem_nhdsWithin (hPpl (i + 1) x hx) (hNK (i + 1)) hnb
    have hcongr : IsPLWithinAt n n p (N (i + 1)) x :=
      piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem hbase
        (fun y hy => hp (i + 1) hy) hmem
    refine (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_inter' hnb).mp ?_
    rw [inter_eq_right.mpr (hNK (i + 1))]
    exact hcongr
  · intro x hx y hy hxy
    obtain ⟨i, hi⟩ := hNcover x hx
    obtain ⟨j, hj⟩ := hNcover y hy
    have hi' : x ∈ N (max i j) := hNmono (le_max_left i j) hi
    have hj' : y ∈ N (max i j) := hNmono (le_max_right i j) hj
    refine hPinj (max i j) hx hy ?_
    rw [← hp (max i j) hi', ← hp (max i j) hj']
    exact hxy
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    have hcongr : IsPLWithinAt n n q (G i) y :=
      piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem (hQpl i y hi)
        (fun z hz => hq i hz) hi
    have hset : (fun z => z ∈ G i) =ᶠ[𝓝 y] (fun z => z ∈ ⋃ j, G j) := by
      filter_upwards [(hGopen i).mem_nhds hi] with z hz
      apply propext
      exact ⟨fun _ => mem_iUnion.mpr ⟨i, hz⟩, fun _ => hz⟩
    exact (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_set (Filter.eventuallyEqSet_iff'.2 hset)).mp hcongr
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [hq i hi]
    exact hQK i hi
  · intro x hx
    obtain ⟨i, hi⟩ := hNcover x hx
    rw [hp i hi, hq i (hPG i hi)]
    exact hQP i hx
  · intro x hx
    obtain ⟨i, hi⟩ := hNcover x hx
    rw [hp i hi]
    exact hdist i x hi

theorem exists_isPLOn_injOn_leftInvOn_dist_lt_of_stage_family {K : Set M₁} {h : M₁ → M₂}
    {ψ : M₁ → ℝ} {N G : ℕ → Set M₁} {P Q : ℕ → M₁ → M₁}
    (hNmono : Monotone N) (hNK : ∀ i, N i ⊆ K) (hNcover : ∀ x ∈ K, ∃ i, x ∈ N i)
    (hNnhds : ∀ i, ∀ x ∈ N i, N (i + 1) ∈ 𝓝[K] x) (hGopen : ∀ i, IsOpen (G i))
    (hGint : ∀ i, G i ⊆ interior K) (hPG : ∀ i, MapsTo (P i) (N i) (G i))
    (hPpl : ∀ i, IsPLOn n n (P i) K) (hPinj : ∀ i, InjOn (P i) K)
    (hQpl : ∀ i, IsPLOn n n (Q i) (G i)) (hQK : ∀ i, MapsTo (Q i) (G i) K)
    (hQP : ∀ i, LeftInvOn (Q i) (P i) K)
    (hdist : ∀ i, ∀ x ∈ N i, dist (h (P i x)) (h x) < ψ x)
    (hPstab : ∀ i j, i ≤ j → EqOn (P j) (P i) (N i))
    (hQstab : ∀ i j, i ≤ j → EqOn (Q j) (Q i) (G i)) :
    ∃ p q : M₁ → M₁, ∃ W : Set M₁, IsOpen W ∧ W ⊆ interior K ∧ MapsTo p K W ∧
      IsPLOn n n p K ∧ InjOn p K ∧ IsPLOn n n q W ∧ MapsTo q W K ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < ψ x := by
  obtain ⟨p, hp⟩ := exists_forall_eqOn_of_forall_le (A := N) P hPstab
  obtain ⟨q, hq⟩ := exists_forall_eqOn_of_forall_le (A := G) Q hQstab
  obtain ⟨W, hW⟩ := exists_isPLOn_injOn_leftInvOn_dist_lt_of_stages hNmono hNK hNcover hNnhds
    hGopen hGint hPG hPpl hPinj hQpl hQK hQP hdist hp hq
  exact ⟨p, q, W, hW⟩

end Stages

section Witness

variable {M₁ M₂ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [MetricSpace M₂]

theorem exists_isPLOn_injOn_leftInvOn_dist_lt_of_one_stage {K : Set M₁}
    (hK : IsPolyhedralManifoldWithBoundary (n := 3) 3 K) {h : M₁ → M₂} (hh : ContinuousOn h K)
    {ψ : M₁ → ℝ} (hψ : ContinuousOn ψ K) (hψpos : ∀ x ∈ K, 0 < ψ x) :
    ∃ p q : M₁ → M₁, ∃ W : Set M₁, IsOpen W ∧ W ⊆ interior K ∧ MapsTo p K W ∧
      IsPLOn 3 3 p K ∧ InjOn p K ∧ IsPLOn 3 3 q W ∧ MapsTo q W K ∧ LeftInvOn q p K ∧
      ∀ x ∈ K, dist (h (p x)) (h x) < ψ x := by
  obtain ⟨p, q, W, hWopen, hWK, hpW, hppl, hpinj, hqpl, hqK, hinv, hpdist⟩ :=
    hK.exists_isPLOn_injOn_leftInvOn_dist_lt hh hψ hψpos
  exact exists_isPLOn_injOn_leftInvOn_dist_lt_of_stage_family (N := fun _ => K)
    (G := fun _ => W) (P := fun _ => p) (Q := fun _ => q) monotone_const (fun _ => Subset.rfl)
    (fun x hx => ⟨0, hx⟩) (fun _ x _ => self_mem_nhdsWithin) (fun _ => hWopen) (fun _ => hWK)
    (fun _ => hpW) (fun _ => hppl) (fun _ => hpinj) (fun _ => hqpl) (fun _ => hqK)
    (fun _ => hinv) (fun _ x hx => hpdist x hx) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

end Witness

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/InwardPushStages.lean ======
