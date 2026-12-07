-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/EssentialLongitude.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.AnnulusDegree
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CompressionDisk

/-! Recovery of the longitudinal class after embedded-disk descent. The
boundary can move anywhere in the annular window and keeps unit winding. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Metric Topology LeanEval.KnotTheory

theorem roundRim_closedEmbedding : IsClosedEmbedding roundRim := by
  have cu : Continuous (fun u : Circle => (u:ℂ)) := continuous_subtype_val
  have cr : Continuous roundRim := cu.subtype_mk _
  exact cr.isClosedEmbedding (fun _ _ h => Subtype.ext (congrArg (fun x : RoundDisk => x.val) h))

/-- A simple circle in a real interval times the circle has nonzero unit
angular degree whenever it admits no disk extension there. -/
theorem essential_cylinder_degree {I : Set ℝ} [OrdConnected I] (c : C(Circle,Circle × I))
    (hi : Injective c) (essential : ¬ ∃ f : C(RoundDisk,Circle × I), ∀ z, f (roundRim z) = c z) :
    ∃ (k : ℤˣ) (L : C(Circle,ℝ)), ∀ z, (c z).1 = z ^ (k:ℤ) * Circle.exp (L z) := by
  let u := ContinuousMap.fst.comp c
  let t : C(Circle,ℝ) := ⟨fun z => (c z).2.val,continuous_subtype_val.comp c.continuous.snd⟩
  let r : C(Circle,ℝ) := ⟨fun z => Real.exp (t z),Real.continuous_exp.comp t.continuous⟩
  have ih : Injective (fun z => (u z,r z)) := by
    intro x y h
    have eu : u x = u y := congrArg (fun a : Circle × ℝ => a.1) h
    have er : r x = r y := congrArg (fun a : Circle × ℝ => a.2) h
    exact hi (Prod.ext eu (Subtype.ext (Real.exp_injective er)))
  obtain ⟨n,L,hn⟩ := circle_power_log u
  rcases primitive_angular_degree u r (fun _ => Real.exp_pos _) ih L hn with zero | ⟨k,rfl⟩
  · subst n
    obtain ⟨E,hE⟩ := L.exists_extension' roundRim_closedEmbedding
    obtain ⟨V,into,hV⟩ := t.exists_extension_forall_mem_of_isClosedEmbedding
      (fun z => (c z).2.property) ⟨_,(c 1).2.property⟩ roundRim_closedEmbedding
    let b : C(RoundDisk,I) := ⟨fun w => ⟨V w,into w⟩,V.continuous.subtype_mk _⟩
    exfalso
    refine essential ⟨(Circle.exp.comp E).prodMk b,fun z => Prod.ext ?_ (Subtype.ext (congr_fun hV z))⟩
    change Circle.exp (E (roundRim z)) = u z
    rw [show E (roundRim z) = L z from congr_fun hE z,hn]
    simp
  · exact ⟨k,L,hn⟩

/-- An embedded essential disk returned in the smaller open set has a rim
that winds exactly once, up to orientation, in its annular window. -/
theorem embedded_disk_longitude_degree {O S : Set R3} {I : Set ℝ} [OrdConnected I]
    (A : C(Circle × I,R3)) (hA : IsEmbedding A) (window : O ∩ S = range A)
    (d : C(RoundDisk,R3)) (hd : Injective d) (isIn : range d ⊆ O)
    (rim : ∀ z, d (roundRim z) ∈ S)
    (essential : ¬ ∃ f : C(RoundDisk,S), ∀ w, ‖w.val‖ = 1 → (f w).val = d w) :
    ∃ (c : C(Circle,Circle × I)) (k : ℤˣ) (L : C(Circle,ℝ)), Injective c ∧
      (∀ z, A (c z) = d (roundRim z)) ∧ ∀ z, (c z).1 = z ^ (k:ℤ) * Circle.exp (L z) := by
  let g (z : Circle) : range A := ⟨d (roundRim z),window ▸ ⟨isIn (mem_range_self _),rim z⟩⟩
  let e := hA.toHomeomorph
  let c : C(Circle,Circle × I) := ⟨fun z => e.symm (g z),e.symm.continuous.comp
    ((d.continuous.comp roundRim_closedEmbedding.continuous).subtype_mk _)⟩
  have val (z : Circle) : A (c z) = d (roundRim z) := congrArg Subtype.val (e.apply_symm_apply (g z))
  have ci : Injective c := fun x y h => roundRim_closedEmbedding.injective
    (hd ((val x).symm.trans ((congrArg A h).trans (val y))))
  have ess : ¬ ∃ f : C(RoundDisk,Circle × I), ∀ z, f (roundRim z) = c z := by
    rintro ⟨f,hf⟩
    have level (a : Circle × I) : A a ∈ S := (show A a ∈ O ∩ S from window.symm ▸ mem_range_self a).2
    refine essential ⟨⟨fun w => ⟨A (f w),level _⟩,(A.continuous.comp f.continuous).subtype_mk _⟩,?_⟩
    intro w hw
    let z : Circle := ⟨w.val,mem_sphere_zero_iff_norm.mpr hw⟩
    exact (congrArg A (hf z)).trans (val z)
  obtain ⟨k,L,result⟩ := essential_cylinder_degree c ci ess
  exact ⟨c,k,L,ci,val,result⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
