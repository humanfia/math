-- Adapted from o004 x0003, 7507224.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfigurationCover
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.UnboundedStrands

open LeanEval.KnotTheory Set Function
open scoped Topology unitInterval

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.DiskMeridians

private theorem marked_ext {n : ℕ} {p q : ConfPoints.Marked n}
    (hb : ConfPoints.forget p = ConfPoints.forget q) (hc : ConfPoints.coord p = ConfPoints.coord q) :
    p = q := Subtype.ext (Prod.ext hb hc)

private theorem label_family {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] {n : ℕ} (G : C(A,Conf n)) (a₀ : A) :
    ∃ F : Fin n → C(A,ConfPoints.Marked n), (∀ i, ConfPoints.forget ∘ F i = G) ∧
      (∀ a, Injective (fun i => ConfPoints.coord (F i a))) ∧
      ∀ a, range (fun i => ConfPoints.coord (F i a)) = ((G a).val : Set ℂ) := by
  classical
  let E := (G a₀).property.some
  let p (i : Fin n) : ConfPoints.Marked n := ⟨(G a₀,(E i).val),(E i).property⟩
  choose F init covers using fun i =>
    (ConfPoints.covering.existsUnique_continuousMap_lifts G a₀ (p i) rfl).exists
  have base (i : Fin n) (a : A) : ConfPoints.forget (F i a) = G a := congrFun (covers i) a
  have inj (a : A) : Injective (fun i => ConfPoints.coord (F i a)) := by
    intro i j h
    have e := ConfPoints.covering.eq_of_comp_eq (F i).continuous (F j).continuous
      ((covers i).trans (covers j).symm) a (marked_ext ((base i a).trans (base j a).symm) h)
    have start := (init i).symm.trans ((congrFun e a₀).trans (init j))
    exact E.injective (Subtype.ext (congrArg ConfPoints.coord start))
  refine ⟨F,covers,inj,fun a => ?_⟩
  have mem (i : Fin n) : ConfPoints.coord (F i a) ∈ ((G a).val : Set ℂ) := by
    rw [← base i a]
    exact (F i a).property
  let L (i : Fin n) : ((G a).val : Set ℂ) := ⟨ConfPoints.coord (F i a),mem i⟩
  have hi : Injective L := fun i j h => inj a (congrArg Subtype.val h)
  let e := (G a).property.some
  have surj := Finite.surjective_of_injective (e.symm.injective.comp hi)
  refine range_subset_iff.mpr mem |>.antisymm (fun z hz => ?_)
  obtain ⟨i,h⟩ := surj (e.symm ⟨z,hz⟩)
  exact ⟨i,congrArg Subtype.val (e.symm.injective h)⟩

theorem pageAngle_add_one (t : ℝ) : pageAngle (t+1) = pageAngle t := by
  apply Subtype.ext
  rw [pageAngle_val,pageAngle_val]
  exact (phase_eq_iff _ _).mpr ⟨1,by norm_num⟩

/-- A cylindrical configuration homotopy can be continuously listed on its
universal strip. The same permutation relates the ends of every angular turn. -/
theorem label_cylindrical_homotopy {n : ℕ} (H : C(unitInterval × Circle,Conf n)) :
    ∃ (v : unitInterval → ℝ → Fin n → ℂ) (e : Equiv.Perm (Fin n)),
      (∀ i, Continuous (fun p : unitInterval × ℝ => v p.1 p.2 i)) ∧
      (∀ s t i, v s (t+1) i = v s t (e i)) ∧ (∀ s t, Injective (v s t)) ∧
      ∀ s t, range (v s t) = ((H (s,pageAngle t)).val : Set ℂ) := by
  classical
  let _ : ContractibleSpace unitInterval := (convex_Icc (𝕜 := ℝ) 0 1).contractibleSpace
    (nonempty_Icc.mpr zero_le_one)
  let _ : LocallyPathConnectedSpace unitInterval := (convex_Icc (𝕜 := ℝ) 0 1).locallyPathConnectedSpace
  let G : C(unitInterval × ℝ,Conf n) := ⟨fun a => H (a.1,pageAngle a.2),
    H.continuous.comp (continuous_fst.prodMk (quotient_angle.continuous.comp continuous_snd))⟩
  let a₀ : unitInterval × ℝ := (0,0)
  let shift (a : unitInterval × ℝ) := (a.1,a.2+1)
  have cs : Continuous shift := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have seam (a : unitInterval × ℝ) : G (shift a) = G a := by
    change H (_,pageAngle (_+1)) = H (_,pageAngle _)
    rw [pageAngle_add_one]
  obtain ⟨F,covers,hi,hr⟩ := label_family G a₀
  let v (a : unitInterval × ℝ) (i : Fin n) := ConfPoints.coord (F i a)
  have back (i : Fin n) : ∃ j, v a₀ j = v (shift a₀) i := by
    change v (shift a₀) i ∈ range (fun j => ConfPoints.coord (F j a₀))
    rw [hr,← seam a₀,← hr]
    exact mem_range_self i
  choose k hk using back
  have ik : Injective k := by
    intro i j eq
    exact hi (shift a₀) ((hk i).symm.trans ((congrArg (v a₀) eq).trans (hk j)))
  let e := Equiv.ofBijective k ⟨ik,Finite.surjective_of_injective ik⟩
  have mon (i : Fin n) : (fun a => F i (shift a)) = (F (e i) : unitInterval × ℝ → _) := by
    apply ConfPoints.covering.eq_of_comp_eq ((F i).continuous.comp cs) (F (e i)).continuous _ a₀
    · apply marked_ext
      · exact (congrFun (covers i) (shift a₀)).trans ((seam a₀).trans (congrFun (covers (e i)) a₀).symm)
      · exact (hk i).symm
    · funext a
      exact (congrFun (covers i) (shift a)).trans ((seam a).trans (congrFun (covers (e i)) a).symm)
  exact ⟨fun s t => v (s,t),e,fun i => ConfPoints.continuous_coord.comp (F i).continuous,
    fun s t i => congrArg ConfPoints.coord (congrFun (mon i) (s,t)),fun s t => hi (s,t),fun s t => hr (s,t)⟩

/-- A free homotopy of unordered plane configurations whose two endpoints
lie in the unit disk gives an ambient isotopy matching their spatial
closed-braid traces at each angle. -/
theorem ambient_of_configuration_homotopy {n : ℕ} (H : C(unitInterval × Circle,Conf n))
    (h0 : ∀ z, ∀ w ∈ ((H (0,z)).val : Set ℂ), ‖w‖ ≤ 1)
    (h1 : ∀ z, ∀ w ∈ ((H (1,z)).val : Set ℂ), ‖w‖ ≤ 1) :
    ∃ Φ : TopAmbientIsotopy, ∀ z : Circle,
      Φ.H 1 '' (tubePoint z '' ((H (0,z)).val : Set ℂ)) = tubePoint z '' ((H (1,z)).val : Set ℂ) := by
  obtain ⟨v,e,hc,hs,hi,hr⟩ := label_cylindrical_homotopy H
  have mem (s t i) : v s t i ∈ ((H (s,pageAngle t)).val : Set ℂ) :=
    hr s t ▸ mem_range_self i
  obtain ⟨Φ,hΦ⟩ := ambient_of_unbounded_strand_homotopy v hc e hs hi
    (fun t i => h0 _ _ (mem 0 t i)) (fun t i => h1 _ _ (mem 1 t i))
  refine ⟨Φ,fun z => ?_⟩
  obtain ⟨t,rfl⟩ := quotient_angle.surjective z
  rw [← hr 0 t,← hr 1 t,pageAngle_val]
  simp only [← range_comp]
  exact congrArg range (funext (hΦ t))

end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
