import Submission.Obl.hs304_finite_cw_no_edges_loops.RadialDisk
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.ProperSpace.Real

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

noncomputable section

open Set Metric

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X] [T2Space X]

/-- Descend radial motion through a disk attachment on a compact annulus. -/
theorem annulus_deformation (Φ : E → X) (A : Set X) (r : ℝ) (hr : 0 < r)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hA : IsClosed A)
    (hinj : InjOn Φ (ball 0 1)) (hboundary : Φ '' sphere 0 1 ⊆ A)
    (hdisj : Disjoint (Φ '' ball 0 1) A) :
    ∃ F : C(unitInterval × ↥(A ∪ Φ '' {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}), X),
      (∀ z, F (0, z) = (z : X)) ∧
      (∀ z, F (1, z) ∈ A) ∧
      (∀ t (z : ↥(A ∪ Φ '' {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1})),
        (z : X) ∈ A → F (t, z) = (z : X)) ∧
      (∀ t (x : E) (hx : r ≤ ‖x‖ ∧ ‖x‖ ≤ 1),
        F (t, ⟨Φ x, Or.inr ⟨x, hx, rfl⟩⟩) = Φ (radialPoint t x)) := by
  let K : Set E := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let S : Set X := A ∪ Φ '' K
  have hKdisk : K ⊆ closedBall 0 1 := fun x hx => mem_closedBall_zero_iff.mpr hx.2
  have hKne (x : K) : (x : E) ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le x.2.1)
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) hKdisk
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have boundary_of_mem (x : K) (hx : Φ x ∈ A) : ‖(x : E)‖ = 1 := by
    apply le_antisymm x.2.2
    apply le_of_not_gt
    intro hlt
    exact hdisj.notMem_of_mem_left ⟨x, mem_ball_zero_iff.mpr hlt, rfl⟩ hx
  have fixed_of_mem (t : unitInterval) (x : K) (hx : Φ x ∈ A) :
      Φ (radialPoint t (x : E)) = Φ x := by
    rw [radialPoint_fixed t (boundary_of_mem x hx)]
  have radial_factors (t : unitInterval) (x y : K) (hxy : Φ x = Φ y) :
      Φ (radialPoint t (x : E)) = Φ (radialPoint t (y : E)) := by
    by_cases hx : Φ x ∈ A
    · rw [fixed_of_mem t x hx, fixed_of_mem t y (hxy ▸ hx), hxy]
    · have xb : (x : E) ∈ ball 0 1 := by
        apply mem_ball_zero_iff.mpr
        apply lt_of_le_of_ne x.2.2
        intro heq
        exact hx (hboundary ⟨x, mem_sphere_zero_iff_norm.mpr heq, rfl⟩)
      have yb : (y : E) ∈ ball 0 1 := by
        apply mem_ball_zero_iff.mpr
        apply lt_of_le_of_ne y.2.2
        intro heq
        exact hx (hxy ▸ hboundary ⟨y, mem_sphere_zero_iff_norm.mpr heq, rfl⟩)
      rw [hinj xb yb hxy]
  let iA : C(A, S) :=
    ⟨fun a => ⟨a, Or.inl a.2⟩, continuous_subtype_val.subtype_mk _⟩
  let iK : C(K, S) :=
    ⟨fun x => ⟨Φ x, Or.inr ⟨x, x.2, rfl⟩⟩,
      ((hΦ.mono hKdisk).domRestrict).subtype_mk _⟩
  have hiA : Topology.IsClosedEmbedding iA :=
    .of_continuous_injective_isClosedMap iA.continuous
      (fun a b h => Subtype.ext (congrArg (fun z : S => (z : X)) h))
      (hA.isClosedMap_subtype_val.subtype_mk _)
  let q : C((unitInterval × A) ⊕ (unitInterval × K), unitInterval × S) :=
    ⟨Sum.elim (Prod.map id iA) (Prod.map id iK),
      (continuous_id.prodMap iA.continuous).sumElim (continuous_id.prodMap iK.continuous)⟩
  have hqc : IsClosedMap q :=
    (Topology.IsClosedEmbedding.id.prodMap hiA).isClosedMap.sumElim
      (continuous_id.prodMap iK.continuous).isClosedMap
  have hqs : Function.Surjective q := by
    rintro ⟨t, z⟩
    rcases z.2 with ha | ⟨x, hx, heq⟩
    · exact ⟨Sum.inl (t, ⟨z, ha⟩), rfl⟩
    · exact ⟨Sum.inr (t, ⟨x, hx⟩), Prod.ext rfl (Subtype.ext heq)⟩
  have hq := hqc.isQuotientMap q.continuous hqs
  have hrad : Continuous (fun p : unitInterval × K => radialPoint p.1 p.2.1) :=
    continuous_radialPoint.comp
      (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk
        (fun p => hKne p.2)))
  let gK : C(unitInterval × K, X) :=
    ⟨fun p => Φ (radialPoint p.1 p.2.1), hΦ.comp_continuous hrad
      (fun p => mem_closedBall_zero_iff.mpr
        (norm_radialPoint_le p.1 (hKne p.2) p.2.2.2))⟩
  let g : C((unitInterval × A) ⊕ (unitInterval × K), X) :=
    ⟨Sum.elim (fun p => (p.2 : X)) gK,
      (continuous_subtype_val.comp continuous_snd).sumElim gK.continuous⟩
  have hfactor : Function.FactorsThrough g q := by
    intro u v huv
    cases u with
    | inl u =>
      cases v with
      | inl v => exact congrArg (fun z : unitInterval × S => (z.2 : X)) huv
      | inr v =>
        have heq : (u.2 : X) = Φ v.2 :=
          congrArg (fun z : unitInterval × S => (z.2 : X)) huv
        change (u.2 : X) = Φ (radialPoint v.1 v.2.1)
        rw [fixed_of_mem v.1 v.2 (heq ▸ u.2.2)]
        exact heq
    | inr u =>
      cases v with
      | inl v =>
        have heq : Φ u.2 = (v.2 : X) :=
          congrArg (fun z : unitInterval × S => (z.2 : X)) huv
        change Φ (radialPoint u.1 u.2.1) = (v.2 : X)
        rw [fixed_of_mem u.1 u.2 (heq.symm ▸ v.2.2)]
        exact heq
      | inr v =>
        have ht : u.1 = v.1 := congrArg (fun z : unitInterval × S => z.1) huv
        have heq : Φ u.2 = Φ v.2 :=
          congrArg (fun z : unitInterval × S => (z.2 : X)) huv
        change Φ (radialPoint u.1 u.2.1) = Φ (radialPoint v.1 v.2.1)
        rw [ht]
        exact radial_factors v.1 u.2 v.2 heq
  let F := hq.lift g hfactor
  have hF (u : (unitInterval × A) ⊕ (unitInterval × K)) : F (q u) = g u :=
    congrArg (fun k : C((unitInterval × A) ⊕ (unitInterval × K), X) => k u)
      (hq.lift_comp g hfactor)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro z
    rcases z.2 with ha | ⟨x, hx, heq⟩
    · exact hF (Sum.inl (0, ⟨z, ha⟩))
    · have hz : iK ⟨x, hx⟩ = z := Subtype.ext heq
      have hf : F (0, z) = Φ x := by
        simpa only [q, ContinuousMap.coe_mk, Sum.elim_inr, Prod.map_apply, id_eq, hz,
          g, gK, radialPoint_zero] using hF (Sum.inr (0, ⟨x, hx⟩))
      exact hf.trans heq
  · intro z
    rcases z.2 with ha | ⟨x, hx, heq⟩
    · exact (hF (Sum.inl (1, ⟨z, ha⟩))).symm ▸ ha
    · have hz : iK ⟨x, hx⟩ = z := Subtype.ext heq
      have hf : F (1, z) = Φ (radialPoint 1 x) := by
        simpa only [q, ContinuousMap.coe_mk, Sum.elim_inr, Prod.map_apply, id_eq, hz,
          g, gK] using hF (Sum.inr (1, ⟨x, hx⟩))
      rw [hf]
      apply hboundary
      exact ⟨radialPoint 1 x, mem_sphere_zero_iff_norm.mpr
        (by simpa using norm_radialPoint (1 : unitInterval) (hKne ⟨x, hx⟩)), rfl⟩
  · intro t z hz
    exact hF (Sum.inl (t, ⟨z, hz⟩))
  · intro t x hx
    exact hF (Sum.inr (t, ⟨x, hx⟩))

/-- A path in a compact attaching collar can be moved into the base, fixing its endpoints. -/
theorem annulus_path_to_base (Φ : E → X) (A : Set X) (r : ℝ) (hr : 0 < r)
    (hΦ : ContinuousOn Φ (closedBall 0 1)) (hA : IsClosed A)
    (hinj : InjOn Φ (ball 0 1)) (hboundary : Φ '' sphere 0 1 ⊆ A)
    (hdisj : Disjoint (Φ '' ball 0 1) A)
    {a b : X} (ha : a ∈ A) (hb : b ∈ A) (p : Path a b)
    (hp : ∀ t, p t ∈ A ∪ Φ '' {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}) :
    ∃ q : Path a b, (∀ t, q t ∈ A) ∧ p.Homotopic q := by
  obtain ⟨F, hzero, hone, hfix, _⟩ :=
    annulus_deformation Φ A r hr hΦ hA hinj hboundary hdisj
  let S : Set X := A ∪ Φ '' {x : E | r ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  let lift : C(unitInterval, S) := ⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩
  let q : Path a b :=
    { toFun t := F (1, lift t)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk lift.continuous)
      source' := (hfix 1 (lift 0) (by simpa [lift] using ha)).trans p.source
      target' := (hfix 1 (lift 1) (by simpa [lift] using hb)).trans p.target }
  refine ⟨q, fun t => hone (lift t), ⟨?_⟩⟩
  refine
    { toFun ts := F (ts.1, lift ts.2)
      continuous_toFun := F.continuous.comp
        (continuous_fst.prodMk (lift.continuous.comp continuous_snd))
      map_zero_left := fun t => hzero (lift t)
      map_one_left := fun _ => rfl
      prop' := ?_ }
  intro t s hs
  simp only [mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with rfl | rfl
  · exact hfix t (lift 0) (by simpa [lift] using ha)
  · exact hfix t (lift 1) (by simpa [lift] using hb)

end

end Submission.Obl.hs304_finite_cw_no_edges_loops
