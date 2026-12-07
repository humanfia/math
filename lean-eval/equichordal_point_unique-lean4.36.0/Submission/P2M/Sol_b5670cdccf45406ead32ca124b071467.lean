import Submission.P2M.Context_c23d68566c064bd991064e2d8a58817d
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Mathlib.Tactic
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
                                                               
                     
                                                                            

open Geometry.Equichordal Topology Set

theorem _root_.P2M_Sol_b5670cdccf45406ead32ca124b071467.solution (b : ℂ) (n : ℕ) :
    CompactSpace (CartesianProjectiveHistory b n) ∧
    T2Space (CartesianProjectiveHistory b n) ∧
    SecondCountableTopology (CartesianProjectiveHistory b n) ∧
    (∀ i : Fin (n + 1),
      IsProperMap (fun h : CartesianProjectiveHistory b n => h.val i)) ∧
    IsCompact {pq : CP2 × CP2 | ∃ h : CartesianProjectiveHistory b n,
      h.val 0 = pq.1 ∧ h.val (Fin.last n) = pq.2} ∧
    IsClosed {pq : CP2 × CP2 | ∃ h : CartesianProjectiveHistory b n,
      h.val 0 = pq.1 ∧ h.val (Fin.last n) = pq.2} := by
  obtain ⟨hcompact, ht2, hcountable, -⟩ := complexProjective_compact_hausdorff 2
  let : CompactSpace CP2 := hcompact
  let : T2Space CP2 := ht2
  let : SecondCountableTopology CP2 := hcountable
  have hucompact : CompactSpace (UnitVector 2) := by
    change CompactSpace {v : Fin 3 → ℂ // ‖v‖ = 1}
    have hset : {v : Fin 3 → ℂ | ‖v‖ = 1} = Metric.sphere (0 : Fin 3 → ℂ) 1 := by
      ext v
      simp
    let e : {v : Fin 3 → ℂ // ‖v‖ = 1} ≃ₜ Metric.sphere (0 : Fin 3 → ℂ) 1 :=
      Homeomorph.setCongr hset
    let : CompactSpace (Metric.sphere (0 : Fin 3 → ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact e.symm.compactSpace
  let : CompactSpace (UnitVector 2) := hucompact
  let S : Set (UnitVector 2 × UnitVector 2) :=
    {uv | CartesianHomogeneousEquationsOn b uv.1.val uv.2.val}
  have hcoord (i : Fin 3) : Continuous (fun v : UnitVector 2 => v.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have hx (i : Fin 3) : Continuous (fun uv : UnitVector 2 × UnitVector 2 => uv.1.val i) :=
    (hcoord i).comp continuous_fst
  have hy (i : Fin 3) : Continuous (fun uv : UnitVector 2 × UnitVector 2 => uv.2.val i) :=
    (hcoord i).comp continuous_snd
  have hS : IsClosed S := by
    change IsClosed {uv : UnitVector 2 × UnitVector 2 |
      cartesianCircleForm uv.1.val uv.2.val = 0 ∧
      cartesianCrossForm b uv.1.val uv.2.val = 0}
    rw [Set.setOf_and]
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      dsimp [cartesianCircleForm]
      exact ((((hx 0).mul (hy 2)).add ((hy 0).mul (hx 2))).pow 2).add
        ((((hx 1).mul (hy 2)).add ((hy 1).mul (hx 2))).pow 2) |>.sub
        (((hx 2).mul (hy 2)).pow 2)
    · apply isClosed_eq _ continuous_const
      dsimp [cartesianCrossForm]
      exact (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).sub
        (continuous_const.mul (((hx 1).mul (hy 2)).add ((hy 1).mul (hx 2))))
  let q : UnitVector 2 × UnitVector 2 → CP2 × CP2 := fun uv =>
    (Quotient.mk (unitComplexOrbitRel 2) uv.1,
      Quotient.mk (unitComplexOrbitRel 2) uv.2)
  have hquot := (complexProjective_compact_hausdorff 2).2.2.2.continuous
  have hq : Continuous q :=
    (hquot.comp continuous_fst).prodMk (hquot.comp continuous_snd)
  have himage : q '' S = {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} := by
    ext pq
    constructor
    · rintro ⟨⟨u,v⟩, h, rfl⟩
      exact ⟨u, v, rfl, rfl, h⟩
    · rintro ⟨u, v, hu, hv, h⟩
      exact ⟨(u,v), h, Prod.ext hu hv⟩
  have hR : IsClosed {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} := by
    rw [← himage]
    exact (hS.isCompact.image hq).isClosed
  have hH : IsClosed {h : Fin (n + 1) → CP2 |
      ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    have hmap : Continuous (fun h : Fin (n + 1) → CP2 => (h i.castSucc,h i.succ)) :=
      (continuous_apply i.castSucc).prodMk (continuous_apply i.succ)
    exact hR.preimage hmap
  have hc : CompactSpace (CartesianProjectiveHistory b n) :=
    isCompact_iff_compactSpace.mp hH.isCompact
  let : CompactSpace (CartesianProjectiveHistory b n) := hc
  have hphase : ∀ i : Fin (n + 1),
      Continuous (fun h : CartesianProjectiveHistory b n => h.val i) :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  let ep : CartesianProjectiveHistory b n → CP2 × CP2 :=
    fun h => (h.val 0, h.val (Fin.last n))
  have he : Continuous ep := (hphase 0).prodMk (hphase (Fin.last n))
  have hr : Set.range ep = {pq : CP2 × CP2 | ∃ h : CartesianProjectiveHistory b n,
      h.val 0 = pq.1 ∧ h.val (Fin.last n) = pq.2} := by
    ext pq
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨h,rfl,rfl⟩
    · rintro ⟨h,hi,hj⟩
      exact ⟨h,Prod.ext hi hj⟩
  have hk : IsCompact {pq : CP2 × CP2 | ∃ h : CartesianProjectiveHistory b n,
      h.val 0 = pq.1 ∧ h.val (Fin.last n) = pq.2} := by
    rw [← hr]
    exact isCompact_range he
  have ht : T2Space (CartesianProjectiveHistory b n) := by
    change T2Space {h : Fin (n + 1) → CP2 //
      ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)}
    infer_instance
  have hs : SecondCountableTopology (CartesianProjectiveHistory b n) :=
    (Topology.IsInducing.subtypeVal (t := {h : Fin (n + 1) → CP2 |
      ∀ i : Fin n, CartesianProjectiveRelation b (h i.castSucc) (h i.succ)})).secondCountableTopology
  exact ⟨hc, ht, hs, fun i => (hphase i).isProperMap, hk, hk.isClosed⟩

