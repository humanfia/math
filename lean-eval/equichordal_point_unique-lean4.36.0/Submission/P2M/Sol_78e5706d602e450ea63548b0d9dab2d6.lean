import Submission.P2M.Context_f423d6cbd2624ec0b06f3b399826da19
import Submission.Definitions.Def_Geometry_Equichordal_ProjectiveCartesian
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_compact_hausdorff
                                                               
                                                                            

open Geometry.Equichordal Topology Set

theorem _root_.P2M_Sol_78e5706d602e450ea63548b0d9dab2d6.solution (b : ℂ) :
    IsCompact {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} ∧
    IsClosed {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} ∧
    CompactSpace (CartesianProjectiveArrow b) ∧
    T2Space (CartesianProjectiveArrow b) ∧
    SecondCountableTopology (CartesianProjectiveArrow b) ∧
    IsProperMap (fun a : CartesianProjectiveArrow b => a.val.1) ∧
    IsProperMap (fun a : CartesianProjectiveArrow b => a.val.2) := by
  obtain ⟨hcompact, ht2, hcountable, hquot⟩ := complexProjective_compact_hausdorff 2
  let : CompactSpace CP2 := hcompact
  let : T2Space CP2 := ht2
  let : SecondCountableTopology CP2 := hcountable
  have hu : CompactSpace (UnitVector 2) := by
    change CompactSpace {v : Fin 3 → ℂ // ‖v‖ = 1}
    have hset : {v : Fin 3 → ℂ | ‖v‖ = 1} = Metric.sphere (0 : Fin 3 → ℂ) 1 := by
      ext v
      simp
    let e : {v : Fin 3 → ℂ // ‖v‖ = 1} ≃ₜ Metric.sphere (0 : Fin 3 → ℂ) 1 :=
      Homeomorph.setCongr hset
    let : CompactSpace (Metric.sphere (0 : Fin 3 → ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    exact e.symm.compactSpace
  let : CompactSpace (UnitVector 2) := hu
  let S : Set (UnitVector 2 × UnitVector 2) :=
    {uv | CartesianHomogeneousEquationsOn b uv.1.val uv.2.val}
  have hcoord₁ (i : Fin 3) : Continuous (fun uv : UnitVector 2 × UnitVector 2 => uv.1.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have hcoord₂ (i : Fin 3) : Continuous (fun uv : UnitVector 2 × UnitVector 2 => uv.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hS : IsClosed S := by
    change IsClosed {uv : UnitVector 2 × UnitVector 2 |
      cartesianCircleForm uv.1.val uv.2.val = 0 ∧
      cartesianCrossForm b uv.1.val uv.2.val = 0}
    rw [Set.setOf_and]
    apply IsClosed.inter
    · apply isClosed_eq _ continuous_const
      unfold cartesianCircleForm
      exact (((hcoord₁ 0).mul (hcoord₂ 2)).add ((hcoord₂ 0).mul (hcoord₁ 2))).pow 2 |>.add
        ((((hcoord₁ 1).mul (hcoord₂ 2)).add ((hcoord₂ 1).mul (hcoord₁ 2))).pow 2) |>.sub
        (((hcoord₁ 2).mul (hcoord₂ 2)).pow 2)
    · apply isClosed_eq _ continuous_const
      unfold cartesianCrossForm
      exact ((hcoord₁ 0).mul (hcoord₂ 1)).sub ((hcoord₁ 1).mul (hcoord₂ 0)) |>.sub
        (continuous_const.mul (((hcoord₁ 1).mul (hcoord₂ 2)).add ((hcoord₂ 1).mul (hcoord₁ 2))))
  let q : UnitVector 2 → CP2 := Quotient.mk (unitComplexOrbitRel 2)
  have hq : Continuous q := hquot.continuous
  have hrange : (Prod.map q q) '' S =
      {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} := by
    ext pq
    constructor
    · rintro ⟨⟨u,v⟩, h, rfl⟩
      exact ⟨u,v,rfl,rfl,h⟩
    · rintro ⟨u,v,hu,hv,h⟩
      exact ⟨(u,v),h,Prod.ext hu hv⟩
  have hc : IsCompact {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2} := by
    rw [← hrange]
    exact hS.isCompact.image (hq.prodMap hq)
  have ha : CompactSpace (CartesianProjectiveArrow b) := isCompact_iff_compactSpace.mp hc
  let : CompactSpace (CartesianProjectiveArrow b) := ha
  have ht : T2Space (CartesianProjectiveArrow b) := by
    change T2Space {pq : CP2 × CP2 // CartesianProjectiveRelation b pq.1 pq.2}
    infer_instance
  have hs : SecondCountableTopology (CartesianProjectiveArrow b) := by
    exact (Topology.IsInducing.subtypeVal
      (t := {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2})).secondCountableTopology
  refine ⟨hc, hc.isClosed, ha, ht, hs, ?_, ?_⟩
  · apply Continuous.isProperMap
    exact continuous_fst.comp continuous_subtype_val
  · apply Continuous.isProperMap
    exact continuous_snd.comp continuous_subtype_val

