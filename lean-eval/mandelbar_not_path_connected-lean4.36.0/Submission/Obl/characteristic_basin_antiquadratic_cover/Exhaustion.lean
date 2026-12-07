import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_basin_antiquadratic_cover.Preimages

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.characteristic_basin_antiquadratic_cover

open parabolic_characteristic_component_properties

theorem component_preimage_component {F : ℂ → ℂ} {S : Set ℂ} {x : ℂ}
    (hF : Continuous F) (hx : F x ∈ S) :
    connectedComponentIn (F ⁻¹' S) x =
      connectedComponentIn (F ⁻¹' connectedComponentIn S (F x)) x := by
  have hxpre : x ∈ F ⁻¹' S := hx
  apply subset_antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxpre)
    have hconn : IsPreconnected (F '' connectedComponentIn (F ⁻¹' S) x) :=
      isPreconnected_connectedComponentIn.image F hF.continuousOn
    have hh := hconn.subset_connectedComponentIn
      (mem_image_of_mem F (mem_connectedComponentIn hxpre))
      (image_subset_iff.mpr (connectedComponentIn_subset (F ⁻¹' S) x))
    exact fun w hw => hh ⟨w, hw, rfl⟩
  · exact connectedComponentIn_mono _ (preimage_mono (connectedComponentIn_subset _ _))

theorem component_preimage_ne_univ {F : ℂ → ℂ} {S : Set ℂ} (hF : Surjective F)
    (hS : S ≠ univ) (x : ℂ) : connectedComponentIn (F ⁻¹' S) x ≠ univ := by
  intro he
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem S).mp hS
  obtain ⟨w, hw⟩ := hF y
  apply hy
  rw [← hw]
  exact connectedComponentIn_subset (F ⁻¹' S) x (he.symm ▸ mem_univ w)

theorem simplyConnected_iterated_preimage_component {c : ℂ} {P : Set ℂ}
    (hP : IsOpen P) (hsc : IsSimplyConnected P) (hne : P ≠ univ)
    (n : ℕ) (x : ℂ) (hx : (Tantibar c)^[n] x ∈ P) :
    IsSimplyConnected (connectedComponentIn (((Tantibar c)^[n]) ⁻¹' P) x) := by
  induction n generalizing x with
  | zero =>
      change IsSimplyConnected (connectedComponentIn P x)
      change x ∈ P at hx
      rwa [hsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx]
  | succ n ih =>
      change IsSimplyConnected
        (connectedComponentIn ((Tantibar c) ⁻¹' (((Tantibar c)^[n]) ⁻¹' P)) x)
      rw [component_preimage_component (continuous_tantibar c) hx]
      apply simplyConnected_preimage_component
        (hP.preimage ((continuous_tantibar c).iterate n)).connectedComponentIn
        (ih _ hx)
        (component_preimage_ne_univ ((tantibar_surjective c).iterate n) hne _)
        (mem_connectedComponentIn hx)

/-- Compact loops in an increasing open exhaustion lie in one simply connected stage. -/
theorem simplyConnected_of_open_exhaustion {U : Set ℂ} {V : ℕ → Set ℂ}
    (hU : IsPathConnected U) (ho : ∀ n, IsOpen (V n)) (hm : Monotone V)
    (hs : ∀ n, IsSimplyConnected (V n)) (hsub : ∀ n, V n ⊆ U)
    (hcover : U ⊆ ⋃ n, V n) : IsSimplyConnected U := by
  rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
  refine ⟨hU, ?_⟩
  intro x p hp
  obtain ⟨n, hn⟩ := (isCompact_range p.continuous).elim_directed_cover V ho
    (by rintro _ ⟨t, rfl⟩; exact hcover (hp t)) hm.directed_le
  obtain ⟨H, hH⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp (hs n)).2
    x p (fun t => hn (mem_range_self t))
  exact ⟨H, fun t => hsub n (hH t)⟩

/-- An absorbing simply connected petal exhausts its immediate basin by simply connected
components of polynomial preimages. -/
theorem basin_simplyConnected_of_absorbing_petal {c z : ℂ} {U P : Set ℂ}
    (hU : U = connectedComponentIn (interior (basin (returnMap c) z)) c)
    (hUo : IsOpen U) (hUc : IsConnected U) (hne : U ≠ univ)
    (hP : IsOpen P) (hsc : IsSimplyConnected P) (hPU : P ⊆ U)
    (hm : MapsTo (returnMap c) P P)
    (habs : ∀ w ∈ U, ∃ n : ℕ, (returnMap c)^[n] w ∈ P) : IsSimplyConnected U := by
  obtain ⟨a, ha⟩ := hsc.nonempty
  let S : ℕ → Set ℂ := fun n => (returnMap c)^[n] ⁻¹' P
  let V : ℕ → Set ℂ := fun n => connectedComponentIn (S n) a
  have hSmono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n w hw
    change (returnMap c)^[n + 1] w ∈ P
    rw [Function.iterate_succ_apply']
    exact hm hw
  have hSo : ∀ n, IsOpen (S n) := fun n =>
    hP.preimage ((continuous_returnMap c).iterate n)
  have haS : ∀ n, a ∈ S n := fun n => hm.iterate n ha
  have hVmono : Monotone V := fun _ _ h => connectedComponentIn_mono a (hSmono h)
  have hVo : ∀ n, IsOpen (V n) := fun n => (hSo n).connectedComponentIn
  have hPS : P ⊆ interior (basin (returnMap c) z) := by
    rw [hU] at hPU
    exact hPU.trans (connectedComponentIn_subset _ _)
  have hVS : ∀ n, V n ⊆ U := by
    intro n
    have hback : S n ⊆ interior (basin (returnMap c) z) := fun w hw =>
      mem_interior_basin_of_iterate (continuous_returnMap c) n (hPS hw)
    have haU : a ∈ connectedComponentIn (interior (basin (returnMap c) z)) c := hU ▸ hPU ha
    rw [hU, connectedComponentIn_eq haU]
    exact connectedComponentIn_mono a hback
  have hPne : P ≠ univ := by
    intro he
    apply hne
    exact Set.eq_univ_of_univ_subset (he ▸ hPU)
  have hVsc : ∀ n, IsSimplyConnected (V n) := by
    intro n
    dsimp only [V, S]
    rw [returnMap_iterate]
    exact simplyConnected_iterated_preimage_component hP hsc hPne (10 * n) a
      (by rw [← returnMap_iterate]; exact hm.iterate n ha)
  have hpath : IsPathConnected U := hUo.isConnected_iff_isPathConnected.mp hUc
  have hcoverS : U ⊆ ⋃ n, S n := by
    intro w hw
    obtain ⟨n, hn⟩ := habs w hw
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hcoverV : U ⊆ ⋃ n, V n := by
    intro w hw
    obtain ⟨p, hp⟩ := hpath.joinedIn a (hPU ha) w hw
    obtain ⟨n, hn⟩ := (isCompact_range p.continuous).elim_directed_cover S hSo
      (by rintro _ ⟨t, rfl⟩; exact hcoverS (hp t)) hSmono.directed_le
    have hr : Set.range p ⊆ V n :=
      (isPreconnected_range p.continuous).subset_connectedComponentIn
        (by exact ⟨0, p.source⟩) hn
    exact mem_iUnion.mpr ⟨n, hr ⟨1, p.target⟩⟩
  exact simplyConnected_of_open_exhaustion hpath hVo hVmono hVsc hVS hcoverV

end Submission.Obl.characteristic_basin_antiquadratic_cover
