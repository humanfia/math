
import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_pi1_endomorphism_map
section
variable {C Y : Type*} [TopologicalSpace C] [T2Space C] [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_pi1_endomorphism_map.nullhomotopic_of_parametrizing_loop, obligation o044, Submission/Obl/hs_surface_pi1_endomorphism_map/CircleNullhomotopy.lean:16-58, lib 73afa41051ce.
/-- Triviality of the image of the parametrizing loop gives a free nullhomotopy
of the whole circle map. -/
theorem nullhomotopic_of_parametrizing_loop {c : C} (q : Path c c)
    (hq : Function.Surjective q)
    (hfib : ∀ s t : unitInterval, q s = q t →
      s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)
    (f : ContinuousMap C Y)
    (h : FundamentalGroup.map f c
      (FundamentalGroup.fromPath (.mk q)) = 1) :
    f.Homotopic (ContinuousMap.const C (f c)) := by
  have hloop : (q.map f.continuous).Homotopic (Path.refl (f c)) := by
    apply Path.Homotopic.Quotient.exact
    exact congrArg FundamentalGroup.toPath h
  obtain ⟨H⟩ := hloop
  let Q : ContinuousMap (unitInterval × unitInterval) (unitInterval × C) :=
    (ContinuousMap.id unitInterval).prodMap q.toContinuousMap
  have hQsurj : Function.Surjective Q := by
    rintro ⟨s, z⟩
    obtain ⟨t, rfl⟩ := hq z
    exact ⟨(s, t), rfl⟩
  have hQ : Topology.IsQuotientMap Q := .of_surjective_continuous hQsurj Q.continuous
  have hrespect : ∀ a b, Q a = Q b → H a = H b := by
    rintro ⟨s, u⟩ ⟨t, v⟩ heq
    have hst : s = t := congrArg Prod.fst heq
    have huv : q u = q v := congrArg Prod.snd heq
    subst t
    rcases hfib u v huv with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simp
    · simp
  let K := hQ.lift H.toContinuousMap hrespect
  have hK (s t : unitInterval) : K (s, q t) = H (s, t) :=
    ContinuousMap.congr_fun (hQ.lift_comp H.toContinuousMap hrespect) (s, t)
  refine ⟨{
    toContinuousMap := K
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro z
    obtain ⟨t, rfl⟩ := hq z
    exact (hK 0 t).trans (H.apply_zero t)
  · intro z
    obtain ⟨t, rfl⟩ := hq z
    exact (hK 1 t).trans (H.apply_one t)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_pi1_endomorphism_map
end

end
