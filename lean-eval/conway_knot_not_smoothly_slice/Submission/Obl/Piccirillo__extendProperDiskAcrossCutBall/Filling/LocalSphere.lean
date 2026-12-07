-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/LocalSphere.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.CollarPatching
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.NormalSides
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.SphereFilling
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.SphereLoops

/-! Pointwise flat charts suffice for a sphere to bound a ball in the torus shell. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Set Metric Function Topology LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

theorem shrink_flat_chart {O : Set (ℂ × ℝ)} (ho : IsOpen O) {z : ℂ} (hz : (z,0) ∈ O) :
    ∃ v : (ℂ × ℝ) → ℂ × ℝ, IsOpenEmbedding v ∧ v 0 = (z,0) ∧ range v ⊆ O ∧
      ∀ q, ∃ a : ℝ, 0 < a ∧ (v q).2 = a*q.2 := by
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp ho (z,0) hz
  let e : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight (z,0))
  let ballChart : (ℂ × ℝ) ≃ₜ ball (0 : ℂ × ℝ) 1 := Homeomorph.unitBall
  let v (q : ℂ × ℝ) := e (ballChart q).val
  have formula (q : ℂ × ℝ) : v q = r • (Homeomorph.unitBall q : ℂ × ℝ) + (z,0) := rfl
  refine ⟨v,e.isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp
    Homeomorph.unitBall.isOpenEmbedding),by rw [formula]; simp,?_,?_⟩
  · rintro _ ⟨q,rfl⟩
    apply hin
    rw [mem_ball,dist_eq_norm,formula,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hr.le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (mem_ball_zero_iff.mp (Homeomorph.unitBall q).property) hr
  · intro q
    refine ⟨r * (Real.sqrt (1+‖q‖^2))⁻¹,by positivity,?_⟩
    rw [formula,Homeomorph.unitBall_apply_coe,OpenPartialHomeomorph.univUnitBall_apply]
    change r * ((Real.sqrt (1+‖q‖^2))⁻¹ * q.2) + 0 = _
    ring

private def vertical_sign (b : Bool) : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) :=
  (Homeomorph.refl ℂ).prodCongr (if b then Homeomorph.refl ℝ else Homeomorph.neg ℝ)

private theorem flat_oriented {S Q : Set R3} (c : NormalSides.FlatChart S) {b : Bool} {x : S}
    {W : Set R3} (hW : IsOpen W) (hx : x.val ∈ W) (hin : W ⊆ range c.map)
    (hside : ∀ y ∈ W, y ∈ Q ↔ y ∈ c.side b) :
    ∃ f : C(ℂ × ℝ,R3), IsOpenEmbedding f ∧ f (0,0) = x ∧
      (∀ q, f q ∈ S ↔ q.2 = 0) ∧ (∀ q, f q ∈ Q ↔ 0 < q.2) := by
  obtain ⟨⟨z,t⟩,hz⟩ := hin hx
  have ht : t = 0 := (c.surface_iff (z,t)).mp (hz.symm ▸ x.property)
  subst t
  obtain ⟨v,hv,hv0,hvW,hvt⟩ := shrink_flat_chart (hW.preimage c.map.continuous) (hz.symm ▸ hx)
  let k := vertical_sign b
  let f : C(ℂ × ℝ,R3) := ⟨c.map ∘ v ∘ k,c.map.continuous.comp (hv.continuous.comp k.continuous)⟩
  have hflip (q : ℂ × ℝ) : (k q).2 = if b then q.2 else -q.2 := by cases b <;> rfl
  have k0 : k (0,0) = 0 := by cases b <;> simp [k,vertical_sign]
  refine ⟨f,c.embedding.comp (hv.comp k.isOpenEmbedding),?_,?_,?_⟩
  · change c.map (v (k (0,0))) = x.val
    rw [k0,hv0,hz]
  · intro q
    obtain ⟨a,ha,ht⟩ := hvt (k q)
    change c.map (v (k q)) ∈ S ↔ _
    rw [c.surface_iff,ht,hflip]
    cases b <;> simp [ha.ne']
  · intro q
    obtain ⟨a,ha,ht⟩ := hvt (k q)
    change c.map (v (k q)) ∈ Q ↔ _
    rw [hside _ (hvW (mem_range_self (k q)))]
    change c.map (v (k q)) ∈ c.map '' NormalSides.FlatChart.half b ↔ _
    rw [c.embedding.injective.mem_set_image]
    cases b <;> simp [NormalSides.FlatChart.half,ht,hflip,ha]

/-- A locally flat embedded two-sphere has a global bicollar. -/
theorem bicollar_of_flat_sphere {S : Set R3} (e : S ≃ₜ CellSphere R3)
    (hflat : ∀ x : S, ∃ c : C(ℂ × ℝ,R3), IsOpenEmbedding c ∧ c (0,0) = x ∧
      ∀ q, c q ∈ S ↔ q.2 = 0) :
    ∃ c : C(S × ℝ,R3), IsOpenEmbedding c ∧ ∀ x : S, c (x,0) = x := by
  let : SimplyConnectedSpace (CellSphere R3) := SphereLoops.simply_connected_sphere 0
  let := e.toHomotopyEquiv.simplyConnectedSpace
  let : Fact (Module.finrank ℝ R3 = 2+1) := ⟨by simp⟩
  let : LocallyPathConnectedSpace (CellSphere R3) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  let := e.symm.locallyPathConnectedSpace
  let := e.symm.surjective.compactSpace e.symm.continuous
  choose g hg hg0 hgs using hflat
  let C (i : S) : NormalSides.FlatChart S := ⟨g i,hg i,hgs i⟩
  have hcover (x : S) : ∃ i : S, x ∈ (C i).base := ⟨x,⟨(0,0),hg0 x⟩⟩
  obtain ⟨Q,_,hdis,hloc⟩ := NormalSides.coherent_ambient_sides C hcover (Classical.arbitrary S) univ
    isCompact_univ
  have patch (x : S) : ∃ f : C(ℂ × ℝ,R3), IsOpenEmbedding f ∧ f (0,0) = x.val ∧
      (∀ q, f q ∈ S ↔ q.2 = 0) ∧ (∀ q, f q ∈ Q ↔ 0 < q.2) := by
    obtain ⟨i,b,W,hW,hx,hin,hs⟩ := hloc x (mem_univ _)
    exact flat_oriented (C i) hW hx hin hs
  have hK : CollarPatching.LocallyCollared S (Q ∪ S) := by
    intro x
    obtain ⟨f,hf,hf0,hs,hq⟩ := patch x
    refine ⟨⟨f,hf,hs,fun q => ?_⟩,hf0⟩
    rw [mem_union,hq,hs]
    exact ⟨fun h => h.elim le_of_lt (fun e => e.ge),fun h => h.lt_or_eq.imp_right Eq.symm⟩
  have hL : CollarPatching.LocallyCollared S Qᶜ := by
    intro x
    obtain ⟨f,hf,hf0,hs,hq⟩ := patch x
    let k := vertical_sign false
    let F : C(ℂ × ℝ,R3) := ⟨f ∘ k,f.continuous.comp k.continuous⟩
    refine ⟨⟨F,hf.comp k.isOpenEmbedding,fun p => ?_,fun p => ?_⟩,?_⟩
    · change f (k p) ∈ S ↔ _
      simpa [k,vertical_sign] using hs (k p)
    · change f (k p) ∉ Q ↔ _
      rw [hq]
      change (¬0 < -p.2) ↔ _
      simp
    · simpa [F,k,vertical_sign] using hf0
  exact CollarPatching.exists_bicollar (isCompact_iff_compactSpace.mpr inferInstance)
    subset_union_right (fun _ h => disjoint_left.mp hdis.symm h) (fun _ h => h.1.resolve_left h.2) hK hL

/-- A sphere assembled from locally flat pieces bounds a ball in the open shell. -/
theorem flat_sphere_shell_filling {P S : Set R3} (hp : IsPreconnected P) (hcore : core ⊆ P)
    (hS : S ⊆ interior tube \ P) (e : S ≃ₜ CellSphere R3)
    (hflat : ∀ x : S, ∃ c : C(ℂ × ℝ,R3), IsOpenEmbedding c ∧ c (0,0) = x ∧
      ∀ q, c q ∈ S ↔ q.2 = 0) :
    ∃ B : Set R3, IsOpen B ∧ frontier B = S ∧ interior (closure B) = B ∧ closure B ⊆ interior tube \ P ∧
      ∃ H : CellDisk R3 ≃ₜ closure B, ∀ u : CellSphere R3,
        (H ⟨u.val,sphere_subset_closedBall u.property⟩).val = (e.symm u).val := by
  obtain ⟨c,hc,hc0⟩ := bicollar_of_flat_sphere e hflat
  exact shell_sphere_filling hp hcore hS e c hc hc0

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
