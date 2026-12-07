import Submission.P2M.Context_14a41f10a0664ace8fcf0ecba19f0811
import Mathlib.Topology.SeparatedMap
                                    

open Set Filter Topology

theorem _root_.P2M_Sol_cf3f93f3308d449c8e10adbe9b8f62f9.solution {X M N E : Type*}
    [TopologicalSpace X] [TopologicalSpace M] [TopologicalSpace N]
    (f : M → E) (g : N → E) (P : X → M × N)
    (hP : Continuous P) (hopen : IsOpenMap (fun x => (P x).1))
    (hg : IsLocallyInjective g) (hrel : ∀ x, f (P x).1 = g (P x).2) :
    IsOpenMap (rangeFactorization P) := by
  intro O hO
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hxV, hiV⟩ := hg (P x).2
  let A : Set X := O ∩ (fun z => (P z).2) ⁻¹' V
  have hA : IsOpen A := hO.inter (hV.preimage hP.snd)
  let B : Set (range P) := {p | p.val.1 ∈ (fun z => (P z).1) '' A ∧ p.val.2 ∈ V}
  have hB : IsOpen B :=
    ((hopen A hA).prod hV).preimage continuous_subtype_val
  have hxB : rangeFactorization P x ∈ B := ⟨⟨x, ⟨hx, hxV⟩, rfl⟩, hxV⟩
  apply mem_of_superset (hB.mem_nhds hxB)
  rintro p ⟨⟨z, hz, he⟩, hpV⟩
  obtain ⟨y, hy⟩ := p.property
  have hzy : (P z).1 = (P y).1 := he.trans (congrArg Prod.fst hy.symm)
  have hzy₂ : (P z).2 = (P y).2 := hiV hz.2
    (by simpa only [hy] using hpV) ((hrel z).symm.trans ((congrArg f hzy).trans (hrel y)))
  exact ⟨z, hz.1, Subtype.ext ((Prod.ext hzy hzy₂).trans hy)⟩

