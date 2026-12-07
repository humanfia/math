import Submission.P2M.Context_36f40ee184d44164af816fced495230a
import Submission.Definitions.Def_Geometry_Equichordal_ParametrizedImageGerms
import Mathlib.Topology.Maps.Basic
                                                                  
                                  

open Geometry.Equichordal Set Filter Topology Function

theorem _root_.P2M_Sol_363b848f81204f5584031031299b7f55.solution {X M N A B : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    (P : M → A) (Q : N → B) (π : X → M × N)
    (hP : ∀ a, ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ InjOn P U)
    (hQ : ∀ b, ∃ V : Set N, IsOpen V ∧ b ∈ V ∧ InjOn Q V)
    (hPg : Injective (pointedImageGerm P))
    (hQg : Injective (pointedImageGerm Q))
    (hπ : Continuous π)
    (hπlocal : ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ InjOn π U)
    (hπg : Injective (pointedImageGerm π))
    (hfst : IsOpenMap (fun x => (π x).1))
    (hsnd : IsOpenMap (fun x => (π x).2)) :
    (∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      InjOn (fun x => (P (π x).1, Q (π x).2)) U) ∧
    Injective (pointedImageGerm (fun x => (P (π x).1, Q (π x).2))) := by
  let R : X → A × B := fun x => (P (π x).1, Q (π x).2)
  have hprod (z : M × N) : ∃ W : Set (M × N), IsOpen W ∧ z ∈ W ∧
      InjOn (Prod.map P Q) W := by
    obtain ⟨U, hU, hzU, hiU⟩ := hP z.1
    obtain ⟨V, hV, hzV, hiV⟩ := hQ z.2
    refine ⟨U ×ˢ V, hU.prod hV, ⟨hzU, hzV⟩, ?_⟩
    intro a ha b hb he
    exact Prod.ext (hiU ha.1 hb.1 (congrArg Prod.fst he))
      (hiV ha.2 hb.2 (congrArg Prod.snd he))
  constructor
  · intro x
    obtain ⟨U, hU, hxU, hiU⟩ := hπlocal x
    obtain ⟨W, hW, hxW, hiW⟩ := hprod (π x)
    refine ⟨U ∩ π ⁻¹' W, hU.inter (hW.preimage hπ), ⟨hxU, hxW⟩, ?_⟩
    intro a ha b hb he
    exact hiU ha.1 hb.1 (hiW ha.2 hb.2 he)
  · intro x y h
    have hv : R x = R y := congrArg Prod.fst h
    have hg : map R (𝓝 x) = map R (𝓝 y) := congrArg Prod.snd h
    have hmapP (x) : map P (𝓝 (π x).1) = map (fun z => P (π z).1) (𝓝 x) := by
      rw [← hfst.map_nhds_eq hπ.fst.continuousAt, map_map]
      rfl
    have hmapQ (x) : map Q (𝓝 (π x).2) = map (fun z => Q (π z).2) (𝓝 x) := by
      rw [← hsnd.map_nhds_eq hπ.snd.continuousAt, map_map]
      rfl
    have hp : (π x).1 = (π y).1 := by
      apply hPg
      apply Prod.ext
      · exact congrArg (fun z : A × B => z.1) hv
      change map P (𝓝 (π x).1) = map P (𝓝 (π y).1)
      rw [hmapP, hmapP]
      simpa only [map_map, Function.comp_def, R] using congrArg (map Prod.fst) hg
    have hq : (π x).2 = (π y).2 := by
      apply hQg
      apply Prod.ext
      · exact congrArg (fun z : A × B => z.2) hv
      change map Q (𝓝 (π x).2) = map Q (𝓝 (π y).2)
      rw [hmapQ, hmapQ]
      simpa only [map_map, Function.comp_def, R] using congrArg (map Prod.snd) hg
    have hxy : π x = π y := Prod.ext hp hq
    obtain ⟨W, hW, hxW, hiW⟩ := hprod (π x)
    have hxmem : W ∈ map π (𝓝 x) := hπ.continuousAt (hW.mem_nhds hxW)
    have hymem : W ∈ map π (𝓝 y) := hπ.continuousAt (hW.mem_nhds (hxy ▸ hxW))
    apply hπg
    apply Prod.ext
    · exact hxy
    change map π (𝓝 x) = map π (𝓝 y)
    apply (map_eq_map_iff_of_injOn hxmem hymem hiW).mp
    simpa only [map_map, Function.comp_def, Prod.map, R] using hg

